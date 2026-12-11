#!/usr/bin/env python3
"""Production Arb-certified Reverse Facet Stratification & Multi-Shell Deeb certifier.

Implements 100% zero-Monte-Carlo, zero-external-covering-radius-theorem local optimality
certification for Track 1A lattices (Lambda22, Lambda23*, Lambda22*) using:

  1. Exact integer Gram / automorphism / commutant verification via unmodified `check_local.py`.
  2. Exact 400-bit Arb pair bound via unmodified `check_pair.py` + `count_norms.c`.
  3. Exact Fincke-Pohst vector enumeration (`enumerate_shells.exe`, cross-checked against
     unmodified `count_norms.c` counts) + exact integer BFS shell transitivity under <gens, -I>.
  4. Exact np.int64 sparse-complement incidence matmuls for AA, AAA, AB, and aab histograms,
     asserting exact combinatorial identities:
       sum(AA_h) == comb(nA, 2), sum(AAA_h) == comb(nA, 3),
       sum(AB_h) == nA * nB,     sum(aab_h) == comb(nA, 2) * nB.
  5. Rigorous python-flint Arb/Acb spherical cap intersection measures (cap1, cap2, cap3):
       - cap2: canonical sort t1^2 <= t2^2, exact rational g > t2 tail & containment logic
         (zero +1e-12 slop), exact closed-form polar formula + independent x1-slice quadrature
         helper with phi_hi = pi/2.
       - cap3: all 6 permutations searched for exact rational disk guard
         (g12 <= t2, g13 <= t3, g13^2 + g23^2 - 2*g12*g13*g23 <= t3^2*(1 - g12^2)),
         unconditional sound fallback min(cap2(1,2), cap2(1,3), cap2(2,3)), exact root splitting
         on (x1_lo, x1_hi) without endpoint clipping, skipping empty subintervals L2_m >= x2_hi_m,
         analytic-checked acb.integral with sound eval_limit/depth_limit fallback, and exact
         rational-key memoization.
  6. Downward-truncated certified lower bounds and exact Arb inequality G_ub.upper() < RHS_lb.lower().
"""

from __future__ import annotations

import argparse
import json
import math
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from flint import acb, arb, ctx, fmpq
from scipy import sparse

THIS_DIR = Path(__file__).resolve().parent
MULTISHELL_DIR = THIS_DIR.parent
RESULTS_DIR = MULTISHELL_DIR / "results"

if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import build_certificates
import check_local
import check_pair

# ---------------------------------------------------------------------------
# Exact Arb / formatting helpers (Fix #5: downward truncation, never rounded up)
# ---------------------------------------------------------------------------


def arb_q(x: Fraction | int) -> arb:
    """Convert exact int or Fraction to a python-flint Arb ball."""
    q = Fraction(x)
    return arb(fmpq(q.numerator, q.denominator))


def truncate_down_str(x: arb, digits: int = 7) -> str:
    """Certifiably downward-truncated decimal representation of x.lower()."""
    scale = 10**digits
    lo = x.lower()
    # Compute integer floor(lo * 10^digits) rigorously in Arb
    scaled = arb(lo) * arb(scale)
    # floor_val <= scaled.lower() <= lo * 10^digits
    n_floor = math.floor(float(scaled.lower()))
    while bool(arb(n_floor) > scaled.lower()):
        n_floor -= 1
    while bool(arb(n_floor + 1) <= scaled.lower()):
        n_floor += 1
    sign = "-" if n_floor < 0 else ""
    abs_n = abs(n_floor)
    int_part, frac_part = divmod(abs_n, scale)
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


def truncate_up_str(x: arb, digits: int = 7) -> str:
    """Certifiably upward-rounded decimal representation of x.upper()."""
    scale = 10**digits
    hi = x.upper()
    scaled = arb(hi) * arb(scale)
    n_ceil = math.ceil(float(scaled.upper()))
    while bool(arb(n_ceil) < scaled.upper()):
        n_ceil += 1
    while bool(arb(n_ceil - 1) >= scaled.upper()):
        n_ceil -= 1
    sign = "-" if n_ceil < 0 else ""
    abs_n = abs(n_ceil)
    int_part, frac_part = divmod(abs_n, scale)
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


# ---------------------------------------------------------------------------
# Elementary unlisted-vector lower bound d_unlisted^2(a; r, S)
# ---------------------------------------------------------------------------


def d_unlisted_sq(a: Fraction, r: Fraction, S: Fraction) -> Fraction:
    """Exact sharp minimum of d_w^2 over all unlisted vectors w with ||w||^2 = a >= S, ||w-z||^2 >= S.

    Proven via d/db [d_w^2(a, b)] = a*r*(a+b-r)*(r+b-a) / (4*a*r - (a-b+r)^2)^2:
      - Strictly increasing for b > a - r, strictly decreasing for b < a - r.
      - Minimum on b >= S is at b* = max(S, a - r):
          * S <= a < S + r: r*(a + S - r)^2 / (4*(4*a*r - (a - S + r)^2))
          * a >= S + r:     (a - r) / 4
    Strictly increasing in a >= S. Requires 2*S > r.
    """
    if a < S:
        raise ValueError(f"Unlisted norm a={a} must be >= S={S}")
    if 2 * S <= r:
        raise ValueError(f"Require 2*S > r, got S={S}, r={r}")
    if a >= S + r:
        return (a - r) / 4
    num = r * (a + S - r) ** 2
    den = 4 * (4 * a * r - (a - S + r) ** 2)
    if den <= 0:
        raise ValueError(f"Degenerate denominator in d_unlisted_sq(a={a}, r={r}, S={S})")
    return num / den


# ---------------------------------------------------------------------------
# Analytic-checked Acb primitives & exact cap1 / cap2 / cap3 (Fixes #2, #3, #4)
# ---------------------------------------------------------------------------


def _acb_atan(z: acb, analytic: bool) -> acb:
    """Principal atan(z), rigorously checking maximal holomorphy domain C \\ (i(-inf,-1] U i[1,inf))."""
    if analytic and z.real.contains(0) and not bool(abs(z.imag) < 1):
        return acb(arb("nan"))
    return z.atan()


def _J_from_L(
    m: int,
    R1: acb,
    L: acb,
    L_other: acb,
    sq_negQ: acb,
    neg_branch: bool,
    analytic: bool,
) -> acb:
    """Zero-bloat analytic closed-form J_m(t, theta_0) where:
        t = L / R1 in (0, 1), D = sqrt(R1^2 - L^2) > 0,
        u0 = sin(theta_0) = L_other / D, c0 = cos(theta_0) = sq_negQ / D >= 0.
    Works identically for odd and even m >= 2 with zero branch-cut violations when analytic=True.
    """
    one = acb(1)
    R1_sq = R1 * R1
    L_sq = L * L
    D_sq = R1_sq - L_sq
    D = D_sq.sqrt(analytic=analytic)
    t = L / R1
    om_t2 = D_sq / R1_sq
    u0 = L_other / D
    c0 = sq_negQ / D

    if m % 2 == 1:
        k = (m - 1) // 2
        rho = (L_sq + L_other * L_other).sqrt(analytic=analytic)
        if not neg_branch:
            term1 = 2 * _acb_atan((L * sq_negQ) / (rho * D + R1 * L_other), analytic)
            I_j = 2 * _acb_atan(sq_negQ / (D + L_other), analytic)
        else:
            term1 = acb.pi() - 2 * _acb_atan((L * sq_negQ) / (rho * D - R1 * L_other), analytic)
            I_j = acb.pi() - 2 * _acb_atan(sq_negQ / (D - L_other), analytic)
        pow_om = one
        pow_c = c0
        c0_sq = (sq_negQ * sq_negQ) / D_sq
        s_sum = pow_om * I_j
        for j in range(1, k):
            I_j = ((2 * j - 1) * I_j - u0 * pow_c) / (2 * j)
            pow_om = pow_om * om_t2
            pow_c = pow_c * c0_sq
            s_sum = s_sum + pow_om * I_j
        return term1 - t * s_sum
    else:
        k = m // 2
        ac_t = 2 * _acb_atan(D / (R1 + L), analytic)
        # (sqrt(1-t^2) / t) * u0 = (D / L) * (L_other / D) = L_other / L
        term1 = ac_t - _acb_atan(L_other / L, analytic)
        if k == 1:
            return term1
        K_j = one - u0
        pow_om = D / R1
        pow_u = one
        om_u02 = (sq_negQ * sq_negQ) / D_sq
        s_sum = pow_om * K_j
        for j in range(1, k - 1):
            pow_u = pow_u * om_u02
            K_j = (2 * j * K_j - u0 * pow_u) / (2 * j + 1)
            pow_om = pow_om * om_t2
            s_sum = s_sum + pow_om * K_j
        return term1 - t * s_sum


def _cap1_elem_acb(m: int, t: acb, rt: acb, analytic: bool) -> acb:
    """Analytic closed-form cap1(m, t) given t in (-1, 1) and rt = sqrt(1 - t^2) >= 0."""
    one = acb(1)
    om = rt * rt
    if m % 2 == 1:
        k = (m - 1) // 2
        coeff = one
        pow_om = one
        s = one
        for j in range(1, k):
            coeff = coeff * (2 * j - 1) / (2 * j)
            pow_om = pow_om * om
            s = s + coeff * pow_om
        return (one - t * s) / 2
    else:
        k = m // 2
        # acos(t) = 2*atan(rt/(1+t)) when Re(t) >= 0, pi - 2*atan(rt/(1-t)) when Re(t) < 0
        if bool(t.real >= 0):
            ac = 2 * _acb_atan(rt / (one + t), analytic)
        elif bool(t.real <= 0):
            ac = acb.pi() - 2 * _acb_atan(rt / (one - t), analytic)
        else:
            ac = acb.pi() / 2 - _acb_atan(t / rt, analytic)
        if k == 1:
            return ac / acb.pi()
        coeff = one
        pow_om = rt
        s = rt
        for j in range(1, k - 1):
            coeff = coeff * (2 * j) / (2 * j + 1)
            pow_om = pow_om * om
            s = s + coeff * pow_om
        return (ac - t * s) / acb.pi()


def _arb_nonneg_sqrt(x: arb) -> arb:
    """Rigorous Arb enclosure of sqrt(max(x, 0)) without negative-endpoint NaN from x.max(0)."""
    if not x.is_finite():
        return arb("nan")
    if bool(x <= 0):
        return arb(0)
    if bool(x > 0):
        return x.sqrt()
    # x straddles 0: max(x, 0) in [0, x.upper()], so sqrt in [0, sqrt(x.upper())]
    return arb(0).union(arb(x.upper()).sqrt())


def cap1_arb(d: int, t: arb) -> arb:
    """Exact normalized surface measure of spherical cap {x in S^{d-1} : <x, u> > t}."""
    if not t.is_finite():
        return arb("nan")
    if bool(t >= 1):
        return arb(0)
    if bool(t <= -1):
        return arb(1)
    if bool(t == 0):
        return arb(1) / 2
    if bool(t > 0) and bool(t < 1):
        half = arb(1) / 2
        if bool(t <= half):
            # Use complementary beta I_{t^2}(1/2, (d-1)/2) so 1 - t^2 never straddles 1 for tiny t > 0
            z = t * t
            return (arb(1) - z.beta_lower(half, arb(d - 1) / 2, regularized=1)) / 2
        if bool(t >= half):
            z = (arb(1) - t) * (arb(1) + t)
            if bool(z > 0) and bool(z < 1):
                return z.beta_lower(arb(d - 1) / 2, half, regularized=1) / 2
        # Wide ball straddling 1/2 (or radius causes z to touch 0/1): split monotonically by exact endpoints
        return cap1_arb(d, arb(t.upper())).union(cap1_arb(d, arb(t.lower())))
    if bool(t < 0) and bool(t > -1):
        return arb(1) - cap1_arb(d, -t)
    # Ball t straddles -1, 0, or +1: cap1(d, .) is strictly decreasing on [-1, 1],
    # so [cap1(d, t.upper()), cap1(d, t.lower())] encloses all values rigorously.
    return cap1_arb(d, arb(t.upper())).union(cap1_arb(d, arb(t.lower())))


def cap1_from_sq(d: int, t_sq: Fraction) -> arb:
    """Exact cap1(d, sqrt(t_sq)) from exact rational t_sq >= 0."""
    if t_sq >= 1:
        return arb(0)
    if t_sq <= 0:
        return arb(1) / 2
    half = arb(1) / 2
    if t_sq <= Fraction(1, 2):
        # Avoid arb_q(1 - t_sq) straddling 1 for tiny rational t_sq > 0
        return (arb(1) - arb_q(t_sq).beta_lower(half, arb(d - 1) / 2, regularized=1)) / 2
    z = arb_q(Fraction(1) - t_sq)
    return z.beta_lower(arb(d - 1) / 2, half, regularized=1) / 2


def cap2_exact_rational(
    d: int,
    t1_sq: Fraction,
    t2_sq: Fraction,
    g_sq: Fraction,
    g_sgn: int,
    t1_t2_g: Fraction,
) -> arb:
    """Exact closed-form cap2(d, t1, t2, g) with 100% exact rational branch decisions (Fix #2).

    Inputs (all exact Rationals, zero radical ambiguity):
      - t1_sq = t1^2 >= 0, t2_sq = t2^2 >= 0
      - g_sq = g^2 in [0, 1], g_sgn in {-1, 0, +1}
      - t1_t2_g = t1 * t2 * g (exact rational whenever t_i = (a_i - c_i) / (2*rho*sqrt(dp_i)))
    """
    if t1_sq < 0 or t2_sq < 0:
        raise ValueError(f"Negative squared cap threshold: t1_sq={t1_sq}, t2_sq={t2_sq}")
    if t1_sq >= 1 or t2_sq >= 1:
        return arb(0)
    # Canonical sort: t1_sq <= t2_sq
    if t1_sq > t2_sq:
        t1_sq, t2_sq = t2_sq, t1_sq
    if g_sq == 1:
        return cap1_from_sq(d, t2_sq) if g_sgn > 0 else arb(0)

    # Exact rational ||P||^2 = (t1^2 + t2^2 - 2*t1*t2*g) / (1 - g^2)
    om_g2 = Fraction(1) - g_sq
    p_norm_sq = (t1_sq + t2_sq - 2 * t1_t2_g) / om_g2

    # Handle t1_sq == 0 (hemisphere cap) explicitly so t1^2 <= t1*t2*g cannot misfire for g < 0
    if t1_sq == 0:
        g = arb_q(g_sq).sqrt() * g_sgn if g_sgn != 0 else arb(0)
        if t2_sq == 0:
            return arb(1) / 2 - g.acos() / (2 * arb.pi())
        if p_norm_sq >= 1:
            return cap1_from_sq(d, t2_sq) if g_sgn > 0 else arb(0)
        return cap2_x1_slice_quad(d, arb(0), arb_q(t2_sq).sqrt(), g)

    if p_norm_sq >= 1:
        # Either t1 <= x_lo (E2 subset E1), or t1 >= x_hi (E1 subset E2 iff g > t2, else disjoint)
        if t1_sq <= t1_t2_g:
            return cap1_from_sq(d, t2_sq)
        if g_sgn > 0 and g_sq > t2_sq:
            return cap1_from_sq(d, t1_sq)
        return arb(0)

    # Strict interior intersection: x_lo < t1 < x_hi (||P||^2 < 1)
    t1 = arb_q(t1_sq).sqrt()
    t2 = arb_q(t2_sq).sqrt()
    g = arb_q(g_sq).sqrt() * g_sgn if g_sgn != 0 else arb(0)
    s = arb_q(om_g2).sqrt()
    L_12 = (t2 - g * t1) / s
    L_21 = (t1 - g * t2) / s
    sq_negQ = arb_q(Fraction(1) - p_norm_sq).sqrt()
    # Exact signs of L_12 = (t2 - g*t1)/s and L_21 = (t1 - g*t2)/s:
    # t2*(t2 - g*t1) = t2^2 - t1*t2*g, t1*(t1 - g*t2) = t1^2 - t1*t2*g
    neg12 = t2_sq < t1_t2_g
    neg21 = t1_sq < t1_t2_g
    j1 = _J_from_L(d, acb(1), acb(t1), acb(L_12), acb(sq_negQ), neg12, False).real
    j2 = _J_from_L(d, acb(1), acb(t2), acb(L_21), acb(sq_negQ), neg21, False).real
    return (j1 + j2) / (2 * arb.pi())


def cap2_arb(d: int, t1: arb, t2: arb, g: arb) -> arb:
    """General Arb cap2(d, t1, t2, g) for t1, t2 in [0, 1), g in [-1, 1] (Fix #2)."""
    if bool(t1 >= 1) or bool(t2 >= 1):
        return arb(0)
    if bool(t1 > t2):
        t1, t2 = t2, t1
    if bool(g >= 1):
        return cap1_arb(d, t2)
    if bool(g <= -1):
        return arb(0)
    s = (arb(1) - g * g).sqrt()
    rt2 = (arb(1) - t2 * t2).sqrt()
    x_lo = g * t2 - s * rt2
    x_hi = g * t2 + s * rt2
    if bool(t1 <= x_lo):
        return cap1_arb(d, t2)
    if bool(t1 >= x_hi):
        if bool(g > t2):
            return cap1_arb(d, t1)
        return arb(0)
    if not (bool(t1 > 0) and bool(t1 > x_lo) and bool(t1 < x_hi)):
        # Boundary overlap (e.g. non-dyadic t1 == x_lo or t1 == x_hi) or t1 == 0: use slice quadrature
        return cap2_x1_slice_quad(d, t1, t2, g)
    L_12 = (t2 - g * t1) / s
    L_21 = (t1 - g * t2) / s
    negQ_sq = arb(1) - t1 * t1 - L_12 * L_12
    if not bool(negQ_sq > 0):
        return cap2_x1_slice_quad(d, t1, t2, g)
    sq_negQ = negQ_sq.sqrt()
    j1 = _J_from_L(d, acb(1), acb(t1), acb(L_12), acb(sq_negQ), bool(L_12 < 0), False).real
    j2 = _J_from_L(d, acb(1), acb(t2), acb(L_21), acb(sq_negQ), bool(L_21 < 0), False).real
    return (j1 + j2) / (2 * arb.pi())


def cap2_x1_slice_quad(d: int, t1: arb, t2: arb, g: arb) -> arb:
    """Independent x1-slice quadrature for cap2 with exact Fix #2 guards (cross-verification).

    Enforces:
      - Canonical sort t1 <= t2
      - Exact g > t2 tail: + cap1(d, max(t1, g*t2 + s*rt2))
      - Exact boundary check `if bool(t1 > x_lo_c)` (NO +1e-12 slop)
      - Exact phi_hi = arb.pi() / 2 when x_hi == 1 (g == t2)
    """
    if bool(t1 >= 1) or bool(t2 >= 1):
        return arb(0)
    if bool(t1 > t2):
        t1, t2 = t2, t1
    if bool(g >= 1):
        return cap1_arb(d, t2)
    if bool(g <= -1):
        return arb(0)
    s = (arb(1) - g * g).sqrt()
    rt2 = (arb(1) - t2 * t2).sqrt()
    x_lo_c = g * t2 - s * rt2
    x_hi = g * t2 + s * rt2

    if bool(t1 <= x_lo_c):
        return cap1_arb(d, t2)

    tail = arb(0)
    if bool(g > t2):
        tail = cap1_arb(d, t1.max(x_hi))

    if bool(t1 >= x_hi):
        return tail

    x_start = t1 if bool(t1 > x_lo_c) else t1.max(x_lo_c)
    c_d = (arb(d) / 2).gamma() / (arb.pi().sqrt() * (arb(d - 1) / 2).gamma())
    c_d_c = acb(c_d)
    t2_c, g_c, s_c = acb(t2), acb(g), acb(s)
    x_lo_cc = acb(x_lo_c)

    if bool(x_hi < 1):
        # Strictly interior upper endpoint x_hi < 1:
        # Put x1 = x_lo_c + L * sin^2(psi), psi in [psi_lo, pi/2], where L = x_hi - x_lo_c.
        # This eliminates BOTH sqrt(x_hi - x1) and sqrt(x1 - x_lo_c) branch points simultaneously,
        # so even t1 = x_lo_c + 1e-13 converges to 45+ digits in a single analytic panel.
        L_span = x_hi - x_lo_c
        L_c = acb(L_span)
        psi_hi = arb.pi() / 2

        def f_slice(psi: acb, analytic: bool) -> acb:
            sp = psi.sin()
            cp = psi.cos()
            x1 = x_lo_cc + L_c * sp * sp
            dx1 = 2 * L_c * sp * cp
            omx = acb(1) - x1 * x1
            r1 = omx.sqrt(analytic=analytic)
            u = (t2_c - g_c * x1) / (s_c * r1)
            # Exact: sqrt((x_hi - x1)*(x1 - x_lo_c)) = L * sin(psi) * cos(psi)
            rt_u = (L_c * sp * cp) / (s_c * r1)
            omx_pow = (omx ** ((d - 3) // 2)) if d % 2 == 1 else ((omx ** ((d - 4) // 2)) * r1)
            return dx1 * c_d_c * omx_pow * _cap1_elem_acb(d - 1, u, rt_u, analytic)

        # Compute rigorous enclosure for psi_lo = asin(sqrt(clamp((x_start - x_lo_c)/L_span, 0, 1)))
        # without triggering negative-lower-endpoint NaN from arb.max(0).sqrt().
        ratio = (x_start - x_lo_c) / L_span
        if bool(ratio > 0) and bool(ratio < 1):
            psi_lo = ratio.sqrt().asin()
            val = acb.integral(
                f_slice, acb(psi_lo), acb(psi_hi), rel_tol=2**-45, abs_tol=2**-60, eval_limit=4000
            )
            return val.real + tail

        # Boundary overlap at x_start ~= x_lo_c or x_start ~= x_hi:
        # Integral over [psi, pi/2] is monotonically decreasing in psi in [0, pi/2].
        r_lo_pt = arb(ratio.lower())
        r_hi_pt = arb(ratio.upper())
        psi_lo_min = arb(0) if bool(r_lo_pt <= 0) else (psi_hi if bool(r_lo_pt >= 1) else r_lo_pt.sqrt().asin())
        psi_lo_max = arb(0) if bool(r_hi_pt <= 0) else (psi_hi if bool(r_hi_pt >= 1) else r_hi_pt.sqrt().asin())

        val_ub = (
            arb(0)
            if bool(psi_lo_min >= psi_hi)
            else acb.integral(
                f_slice, acb(psi_lo_min), acb(psi_hi), rel_tol=2**-45, abs_tol=2**-60, eval_limit=4000
            ).real
        )
        val_lb = (
            arb(0)
            if bool(psi_lo_max >= psi_hi)
            else acb.integral(
                f_slice, acb(psi_lo_max), acb(psi_hi), rel_tol=2**-45, abs_tol=2**-60, eval_limit=4000
            ).real
        )
        return val_lb.union(val_ub) + tail

    # Tangent case x_hi contains 1 (e.g. g == t2 where non-dyadic Arb balls cannot prove ==):
    # Split off the tiny pole tip [x_cut, 1] and bound it rigorously by [0, cap1(d, x_cut)].
    x_cut = arb(1) - arb("1e-20")
    tip_ub = cap1_arb(d, x_start.max(x_cut)).upper()
    tip_ball = arb(0).union(arb(tip_ub))
    if bool(x_start >= x_cut):
        return tail + tip_ball
    if not bool(x_start < x_cut):
        return tail + tip_ball

    phi_lo = x_start.asin()
    phi_hi = x_cut.asin()
    mid_c = acb((phi_lo + phi_hi) / 2)
    half_c = acb((phi_hi - phi_lo) / 2)

    def f_slice_tan(th: acb, analytic: bool) -> acb:
        phi = mid_c - half_c * th.cos()
        dphi = half_c * th.sin()
        sinp = phi.sin()
        cosp = phi.cos()
        u = (t2_c - g_c * sinp) / (s_c * cosp)
        rt_u = (acb(1) - u * u).sqrt(analytic=analytic)
        return dphi * c_d_c * (cosp ** (d - 2)) * _cap1_elem_acb(d - 1, u, rt_u, analytic)

    val = acb.integral(
        f_slice_tan, acb(0), acb.pi(), rel_tol=2**-45, abs_tol=2**-60, eval_limit=4000
    )
    return val.real + tail + tip_ball


def cap3_arb_rational(
    d: int,
    t_sq: tuple[Fraction, Fraction, Fraction],
    g_sq: tuple[Fraction, Fraction, Fraction],
    g_sgn: tuple[int, int, int],
    t_prod_g: tuple[Fraction, Fraction, Fraction],
    g_triple_prod: Fraction,
    eval_limit: int = 4000,
    depth_limit: int = 60,
    rel_tol: float = 2**-32,
    abs_tol: float = 2**-55,
) -> tuple[arb, str]:
    """Rigorous Arb upper bound on cap3(d, t1, t2, t3, g12, g13, g23) with Fixes #3 & #4.

    Inputs (100% exact Rationals):
      - t_sq = (t1^2, t2^2, t3^2)
      - g_sq = (g12^2, g13^2, g23^2), g_sgn = (sgn(g12), sgn(g13), sgn(g23))
      - t_prod_g = (t1*t2*g12, t1*t3*g13, t2*t3*g23)
      - g_triple_prod = g12 * g13 * g23

    Returns (val_arb, mode_tag), where val_arb.upper() is ALWAYS a rigorous upper bound on cap3.
    """
    c12 = cap2_exact_rational(d, t_sq[0], t_sq[1], g_sq[0], g_sgn[0], t_prod_g[0])
    c13 = cap2_exact_rational(d, t_sq[0], t_sq[2], g_sq[1], g_sgn[1], t_prod_g[1])
    c23 = cap2_exact_rational(d, t_sq[1], t_sq[2], g_sq[2], g_sgn[2], t_prod_g[2])
    if bool(c12 == 0) or bool(c13 == 0) or bool(c23 == 0):
        return arb(0), "pair_zero"
    fb = min((c12, c13, c23), key=lambda v: v.upper())

    # Exact rational 3x3 Gram determinant det3 = 1 - g12^2 - g13^2 - g23^2 + 2*g12*g13*g23
    det3_q = Fraction(1) - g_sq[0] - g_sq[1] - g_sq[2] + 2 * g_triple_prod
    if det3_q <= 0:
        return fb, "coplanar_fallback"

    # Symmetric lookup tables for exact rational disk guard over all 6 permutations
    gsq_mat = [
        [Fraction(1), g_sq[0], g_sq[1]],
        [g_sq[0], Fraction(1), g_sq[2]],
        [g_sq[1], g_sq[2], Fraction(1)],
    ]
    gsgn_mat = [
        [1, g_sgn[0], g_sgn[1]],
        [g_sgn[0], 1, g_sgn[2]],
        [g_sgn[1], g_sgn[2], 1],
    ]
    tpg_mat = [
        [t_sq[0], t_prod_g[0], t_prod_g[1]],
        [t_prod_g[0], t_sq[1], t_prod_g[2]],
        [t_prod_g[1], t_prod_g[2], t_sq[2]],
    ]

    # Fix #3: search ALL 6 permutations for exact rational disk guard
    perms = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
    chosen = None
    for p in perms:
        i, j, k = p
        gij_sq, gij_s = gsq_mat[i][j], gsgn_mat[i][j]
        gik_sq, gik_s = gsq_mat[i][k], gsgn_mat[i][k]
        gjk_sq = gsq_mat[j][k]
        tj_sq, tk_sq = t_sq[j], t_sq[k]
        if gij_sq < 1 and gik_sq < 1:
            cond1 = (gij_s <= 0) or (gij_sq <= tj_sq)
            cond2 = (gik_s <= 0) or (gik_sq <= tk_sq)
            # Exact rational check: g_ik^2 + g_jk^2 - 2*g_ij*g_ik*g_jk <= t_k^2 * (1 - g_ij^2)
            cond3 = (gik_sq + gjk_sq - 2 * g_triple_prod) <= tk_sq * (Fraction(1) - gij_sq)
            if cond1 and cond2 and cond3:
                chosen = p
                break
    if chosen is None:
        return fb, "no_safe_perm_fallback"

    i, j, k = chosen

    # Exact rational ||P_{jk}||^2 = (t_j^2 + t_k^2 - 2*t_j*t_k*g_{jk}) / (1 - g_{jk}^2).
    # Since det3 > 0 => g_{jk}^2 < 1, and min_{x1} Q(x1) = ||P_{jk}||^2 - 1, we have:
    #   - ||P_{jk}||^2 >= 1: boundaries of E_j, E_k never cross (and c_{jk} > 0), so one contains
    #     the other and cap3 == min(c12, c13, c23) == fb identically with zero integration!
    #   - ||P_{jk}||^2 < 1: disc = 4 * A * (1 - ||P_{jk}||^2) > 0 strictly, zero cancellation!
    p23_norm_sq = (t_sq[j] + t_sq[k] - 2 * tpg_mat[j][k]) / (Fraction(1) - gsq_mat[j][k])
    if p23_norm_sq >= 1:
        return fb, "p23_exact_containment"

    t1 = arb_q(t_sq[i]).sqrt()
    t2 = arb_q(t_sq[j]).sqrt()
    t3 = arb_q(t_sq[k]).sqrt()
    g12 = arb_q(gsq_mat[i][j]).sqrt() * gsgn_mat[i][j] if gsgn_mat[i][j] != 0 else arb(0)
    g13 = arb_q(gsq_mat[i][k]).sqrt() * gsgn_mat[i][k] if gsgn_mat[i][k] != 0 else arb(0)
    g23 = arb_q(gsq_mat[j][k]).sqrt() * gsgn_mat[j][k] if gsgn_mat[j][k] != 0 else arb(0)

    s12 = arb_q(Fraction(1) - gsq_mat[i][j]).sqrt()
    s13 = arb_q(Fraction(1) - gsq_mat[i][k]).sqrt()
    c2 = (g23 - g12 * g13) / s12
    s3 = arb_q(det3_q / (Fraction(1) - gsq_mat[i][j])).sqrt()
    g23_t = c2 / s13
    s23_t = s3 / s13

    rt2 = arb_q(Fraction(1) - t_sq[j]).sqrt()
    rt3 = arb_q(Fraction(1) - t_sq[k]).sqrt()
    x1_lo_12 = g12 * t2 - s12 * rt2
    x1_lo_13 = g13 * t3 - s13 * rt3
    x1_hi_12 = g12 * t2 + s12 * rt2
    x1_hi_13 = g13 * t3 + s13 * rt3

    eq_12_13 = (
        t_sq[j] == t_sq[k]
        and gsq_mat[i][j] == gsq_mat[i][k]
        and gsgn_mat[i][j] == gsgn_mat[i][k]
    )
    if eq_12_13:
        x1_lo = t1.max(x1_lo_13)
        lo_tag = "lo13" if bool(x1_lo_13 > t1) else "lo"
        if lo_tag == "lo13":
            x1_lo = x1_lo_13
        x1_hi = x1_hi_13
        hi_tag = "hi13"
    else:
        x1_lo = t1.max(x1_lo_12).max(x1_lo_13)
        lo_tag = "lo13" if (bool(x1_lo_13 > t1) and bool(x1_lo_13 > x1_lo_12)) else "lo"
        if lo_tag == "lo13":
            x1_lo = x1_lo_13
        x1_hi = x1_hi_12.min(x1_hi_13)
        hi_tag = "hi13" if bool(x1_hi_13 < x1_hi_12) else "hi"
        if hi_tag == "hi13":
            x1_hi = x1_hi_13

    # Sound interval-arithmetic emptiness check: ONLY return 0 when x1_lo >= x1_hi is PROVEN!
    if bool(x1_lo >= x1_hi):
        return arb(0), "empty_x1"
    if not bool(x1_lo < x1_hi):
        return fb, "x1_overlap_fallback"

    # Linear functions of x1: L2(x), L3t(x), L23(x) = L3(x, L2(x)), L32(x)
    a2, b2 = -g12 / s12, t2 / s12
    a3t, b3t = -g13 / s13, t3 / s13
    a23, b23 = (a3t - g23_t * a2) / s23_t, (b3t - g23_t * b2) / s23_t
    a32, b32 = (a2 - g23_t * a3t) / s23_t, (b2 - g23_t * b3t) / s23_t

    # Quadratic Q(x1) = x1^2 + L2(x1)^2 + L23(x1)^2 - 1 = A*x1^2 + B*x1 + C
    # Exact identity: B^2 - 4*A*C = 4 * A * (1 - ||P_{jk}||^2) > 0 (zero cancellation!)
    A = arb(1) + a2 * a2 + a23 * a23
    B = 2 * (a2 * b2 + a23 * b23)
    C = b2 * b2 + b23 * b23 - arb(1)
    disc = 4 * A * arb_q(Fraction(1) - p23_norm_sq)
    if not bool(disc > 0):
        return fb, "disc_ambiguous_fallback"

    # Fix #4: split at EVERY root strictly inside (x1_lo, x1_hi) — ZERO eps=1e-5 clipping,
    # and NEVER silently drop a root whose Arb ball overlaps x1_lo or x1_hi!
    sd = disc.sqrt()
    r_minus = (-B - sd) / (2 * A)
    r_plus = (-B + sd) / (2 * A)
    if not bool(r_minus < r_plus):
        return fb, "root_overlap_fallback"

    pts: list[tuple[arb, str]] = [(x1_lo, lo_tag), (x1_hi, hi_tag)]
    for r_val, r_tag in ((r_minus, "rm"), (r_plus, "rp")):
        if bool(r_val <= x1_lo) or bool(r_val >= x1_hi):
            continue
        if bool(r_val > x1_lo) and bool(r_val < x1_hi):
            pts.append((r_val, r_tag))
        else:
            return fb, "root_boundary_ambiguous_fallback"
    pts.sort(key=lambda pair: float(pair[0].mid()))

    # Linear zeros of L23, L32, L2, L3t so branch signs remain constant on each subsegment
    lin_zeros: list[arb] = []
    for aa, bb in ((a23, b23), (a32, b32), (a2, b2), (a3t, b3t)):
        if not aa.contains(0):
            lin_zeros.append(-bb / aa)

    c_d = (arb(d) / 2).gamma() / (arb.pi().sqrt() * (arb(d - 1) / 2).gamma())
    c_d_c = acb(c_d)
    two_pi_c = 2 * acb.pi()
    a2_c, b2_c = acb(a2), acb(b2)
    a3t_c, b3t_c = acb(a3t), acb(b3t)
    a23_c, b23_c = acb(a23), acb(b23)
    a32_c, b32_c = acb(a32), acb(b32)
    s13_c = acb(s13)
    x1_lo_13_c = acb(x1_lo_13)
    x1_hi_13_c = acb(x1_hi_13)
    A_c = acb(A)
    rm_c = acb(r_minus)
    rp_c = acb(r_plus)

    def _omx_pow(omx: acb, analytic: bool) -> acb:
        if d % 2 == 1:
            return omx ** ((d - 3) // 2)
        return (omx ** ((d - 4) // 2)) * omx.sqrt(analytic=analytic)

    total = arb(0)
    for idx in range(len(pts) - 1):
        (xa, tag_a), (xb, tag_b) = pts[idx], pts[idx + 1]
        if bool(xa >= xb):
            continue
        if not bool(xa < xb):
            return fb, "overlapping_split_fallback"
        xm = (xa + xb) / 2
        R1_m = (arb(1) - xm * xm).sqrt()
        L2_m = a2 * xm + b2
        L3t_m = a3t * xm + b3t
        t3_m = L3t_m / R1_m
        x2_mid = g23_t * L3t_m
        x2_rad = R1_m * s23_t * _arb_nonneg_sqrt(arb(1) - t3_m * t3_m)
        x2_hi_m = x2_mid + x2_rad
        x2_lo_m = x2_mid - x2_rad
        Qm = A * xm * xm + B * xm + C

        # Fix #4: skip subintervals where L2_m > x2_hi_m (proven disjoint on (xa, xb))
        if bool(Qm > 0) and bool(L2_m > x2_hi_m):
            continue
        elif bool(Qm > 0) and bool(L2_m < x2_lo_m):
            # E3 subset E2 on (xa, xb): integrate cap1(d-1, L3t / R1).
            # Factor omx - L3t^2 = (x1_hi_13 - x)*(x - x1_lo_13) / s13^2 to eliminate
            # endpoint square-root branch points when xa == x1_lo_13 or xb == x1_hi_13.
            mid_c = acb((xa + xb) / 2)
            half_c = acb((xb - xa) / 2)
            span_rt = acb((xb - xa).sqrt())

            def f_sub(
                th: acb,
                analytic: bool,
                tag_a: str = tag_a,
                tag_b: str = tag_b,
                mid_c: acb = mid_c,
                half_c: acb = half_c,
                span_rt: acb = span_rt,
            ) -> acb:
                x = mid_c - half_c * th.cos()
                dx = half_c * th.sin()
                omx = acb(1) - x * x
                r1 = omx.sqrt(analytic=analytic)
                L3t = a3t_c * x + b3t_c
                tt3 = L3t / r1
                sq_l13 = (
                    span_rt * (th / 2).sin()
                    if tag_a == "lo13"
                    else (x - x1_lo_13_c).sqrt(analytic=analytic)
                )
                sq_r13 = (
                    span_rt * (th / 2).cos()
                    if tag_b == "hi13"
                    else (x1_hi_13_c - x).sqrt(analytic=analytic)
                )
                rt3 = (sq_l13 * sq_r13) / (s13_c * r1)
                return dx * c_d_c * _omx_pow(omx, analytic) * _cap1_elem_acb(
                    d - 1, tt3, rt3, analytic
                )

            vseg = acb.integral(
                f_sub,
                acb(0),
                acb.pi(),
                rel_tol=rel_tol,
                abs_tol=abs_tol,
                eval_limit=eval_limit,
                depth_limit=depth_limit,
            )
            if not vseg.real.is_finite():
                return fb, "nonfinite_fallback"
            total += vseg.real
        elif bool(Qm < 0):
            # Split at exact zero-radius midpoints of linear zeros inside (xa, xb)
            # so adjacent split points are strictly ordered with zero ball overlap.
            split_mids: list[arb] = []
            for lz in lin_zeros:
                c_mid = arb(lz.mid())
                if bool(c_mid > xa) and bool(c_mid < xb):
                    split_mids.append(c_mid)
            split_mids.sort(key=lambda v: float(v.mid()))
            sub_pts: list[tuple[arb, str]] = [(xa, tag_a)]
            for c_mid in split_mids:
                if bool(c_mid > sub_pts[-1][0]) and bool(c_mid < xb):
                    sub_pts.append((c_mid, "lz"))
            sub_pts.append((xb, tag_b))

            for sidx in range(len(sub_pts) - 1):
                (sa, ta), (sb, tb) = sub_pts[sidx], sub_pts[sidx + 1]
                if bool(sa >= sb):
                    continue
                if not bool(sa < sb):
                    return fb, "overlapping_split_fallback"
                sm = (sa + sb) / 2
                neg2 = bool((a23 * sm + b23) < 0)
                neg3 = bool((a32 * sm + b32) < 0)
                mid_c = acb((sa + sb) / 2)
                half_c = acb((sb - sa) / 2)
                span_rt = acb((sb - sa).sqrt())
                sqrt_A = A_c.sqrt()

                def f_int(
                    th: acb,
                    analytic: bool,
                    ta: str = ta,
                    tb: str = tb,
                    mid_c: acb = mid_c,
                    half_c: acb = half_c,
                    span_rt: acb = span_rt,
                    sqrt_A: acb = sqrt_A,
                    neg2: bool = neg2,
                    neg3: bool = neg3,
                ) -> acb:
                    x = mid_c - half_c * th.cos()
                    dx = half_c * th.sin()
                    omx = acb(1) - x * x
                    r1 = omx.sqrt(analytic=analytic)
                    L2 = a2_c * x + b2_c
                    L3t = a3t_c * x + b3t_c
                    L23 = a23_c * x + b23_c
                    L32 = a32_c * x + b32_c
                    sq_l = (
                        span_rt * (th / 2).sin()
                        if ta == "rm"
                        else (x - rm_c).sqrt(analytic=analytic)
                    )
                    sq_r = (
                        span_rt * (th / 2).cos()
                        if tb == "rp"
                        else (rp_c - x).sqrt(analytic=analytic)
                    )
                    sq_negQ = sqrt_A * sq_l * sq_r
                    j2 = _J_from_L(d - 1, r1, L2, L23, sq_negQ, neg2, analytic)
                    j3 = _J_from_L(d - 1, r1, L3t, L32, sq_negQ, neg3, analytic)
                    return dx * c_d_c * _omx_pow(omx, analytic) * (j2 + j3) / two_pi_c

                vseg = acb.integral(
                    f_int,
                    acb(0),
                    acb.pi(),
                    rel_tol=rel_tol,
                    abs_tol=abs_tol,
                    eval_limit=eval_limit,
                    depth_limit=depth_limit,
                )
                if not vseg.real.is_finite():
                    return fb, "nonfinite_fallback"
                total += vseg.real
        else:
            # Ambiguous sign at midpoint (tiny ball straddling 0): sound fallback
            return fb, "ambiguous_sign_fallback"

    if not total.is_finite() or bool(total.upper() > fb.upper()):
        return fb, "fb_tighter"
    return total, "exact_arb"


# ---------------------------------------------------------------------------
# Exact np.int64 sparse-complement triple histogrammer (Fix #1)
# ---------------------------------------------------------------------------


def count_triples_exact_int64(
    cls_A: np.ndarray,
    G_AA: np.ndarray,
    cls_B: np.ndarray,
    G_AB: np.ndarray,
) -> tuple[Counter, Counter, Counter, Counter, dict[str, int]]:
    """Compute exact AA, AAA, AB, and aab histograms via np.int64 sparse-complement matmuls.

    Never uses float32/float64 for any incidence product or accumulation.
    Asserts exact combinatorial totals:
      sum(AA_h)  == comb(nA, 2)
      sum(AAA_h) == comb(nA, 3)
      sum(AB_h)  == nA * nB
      sum(aab_h) == comb(nA, 2) * nB
    """
    nA = len(cls_A)
    nB = len(cls_B)
    iu, ju = np.triu_indices(nA, 1)
    c1_u = cls_A[iu]
    c2_u = cls_A[ju]
    g12_u = G_AA[iu, ju]

    edge_keys: dict[tuple[int, int, int], int] = {}
    edge_id = np.empty(len(iu), dtype=np.int64)
    for k_idx, (c1, c2, g) in enumerate(zip(c1_u.tolist(), c2_u.tolist(), g12_u.tolist())):
        key = (c1, c2, g)
        eid = edge_keys.get(key)
        if eid is None:
            eid = len(edge_keys)
            edge_keys[key] = eid
        edge_id[k_idx] = eid
    n_edges = len(edge_keys)
    inv_edge: list[tuple[int, int, int]] = [(0, 0, 0)] * n_edges
    for k, eid in edge_keys.items():
        inv_edge[eid] = k

    edge_counts = np.bincount(edge_id, minlength=n_edges).astype(np.int64)
    AA_h: Counter[tuple[int, int, int]] = Counter()
    for eid, cnt in enumerate(edge_counts.tolist()):
        c1, c2, g = inv_edge[eid]
        if c1 > c2:
            c1, c2 = c2, c1
        AA_h[(c1, c2, g)] += cnt
    if sum(AA_h.values()) != math.comb(nA, 2):
        raise RuntimeError(f"AA_h sum mismatch: {sum(AA_h.values())} != {math.comb(nA, 2)}")

    AB_h: Counter[tuple[int, int, int]] = Counter()
    if nB > 0:
        for cA_val in np.unique(cls_A).tolist():
            r_mask = np.flatnonzero(cls_A == cA_val)
            for cB_val in np.unique(cls_B).tolist():
                c_mask = np.flatnonzero(cls_B == cB_val)
                sub = G_AB[np.ix_(r_mask, c_mask)]
                vals, cnts = np.unique(sub, return_counts=True)
                for v, cnt in zip(vals.tolist(), cnts.tolist()):
                    AB_h[(cA_val, cB_val, v)] += cnt
    if sum(AB_h.values()) != nA * nB:
        raise RuntimeError(f"AB_h sum mismatch: {sum(AB_h.values())} != {nA * nB}")

    edge_pos = [np.flatnonzero(edge_id == eid) for eid in range(n_edges)]
    edge_iu = [iu[pos] for pos in edge_pos]
    edge_ju = [ju[pos] for pos in edge_pos]

    def _canon_triple(c1: int, c2: int, c3: int, g12: int, g13: int, g23: int) -> tuple[int, ...]:
        cs = (c1, c2, c3)
        G3 = ((0, g12, g13), (g12, 0, g23), (g13, g23, 0))
        best: tuple[int, ...] | None = None
        for p in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)):
            key = (
                cs[p[0]],
                cs[p[1]],
                cs[p[2]],
                G3[p[0]][p[1]],
                G3[p[0]][p[2]],
                G3[p[1]][p[2]],
            )
            if best is None or key < best:
                best = key
        assert best is not None
        return best

    def _canon_aab(c1: int, c2: int, cb: int, g12: int, g1b: int, g2b: int) -> tuple[int, ...]:
        if (c1, g1b) <= (c2, g2b):
            return (c1, c2, cb, g12, g1b, g2b)
        return (c2, c1, cb, g12, g2b, g1b)

    max_raw_entry = 0

    def _accum_exact(
        C_dense: np.ndarray,
        c3: int,
        v13: int,
        v23: int,
        counter: Counter[tuple[int, ...]],
        canon_fn: Any,
    ) -> None:
        nonlocal max_raw_entry
        for eid in range(n_edges):
            s = int(np.sum(C_dense[edge_iu[eid], edge_ju[eid]], dtype=np.int64))
            if s != 0:
                max_raw_entry = max(max_raw_entry, s)
                c1, c2, g12 = inv_edge[eid]
                counter[canon_fn(c1, c2, c3, g12, v13, v23)] += s

    # --- AAA_h ---
    AAA_ordered: Counter[tuple[int, ...]] = Counter()
    for c3 in np.unique(cls_A).tolist():
        cols = np.flatnonzero(cls_A == c3)
        n_c3 = len(cols)
        sub = G_AA[:, cols].copy()
        sentinel = int(G_AA.min()) - 10**9
        for loc_j, glob_k in enumerate(cols.tolist()):
            sub[glob_k, loc_j] = sentinel
        uvals, ucnts = np.unique(sub[sub != sentinel], return_counts=True)
        if len(uvals) == 0:
            continue
        v_dense = int(uvals[int(np.argmax(ucnts))])
        sparse_vals = [int(v) for v in uvals.tolist() if int(v) != v_dense]
        mats: dict[int, sparse.csr_matrix] = {}
        rsums: dict[int, np.ndarray] = {}
        for v in sparse_vals:
            M = sparse.csr_matrix((sub == v).astype(np.int64))
            mats[v] = M
            rsums[v] = np.asarray(M.sum(axis=1), dtype=np.int64).ravel()

        in_c3 = (cls_A == c3).astype(np.int64)
        sum_Mv_RT = np.zeros((nA, nA), dtype=np.int64)
        sum_all_sparse = np.zeros((nA, nA), dtype=np.int64)
        for idx1, v1 in enumerate(sparse_vals):
            M1 = mats[v1]
            m1_ij = ((G_AA == v1) & (cls_A[None, :] == c3)).astype(np.int64)
            np.fill_diagonal(m1_ij, 0)
            sum_Mv_RT += rsums[v1][:, None] - m1_ij
            for idx2 in range(idx1, len(sparse_vals)):
                v2 = sparse_vals[idx2]
                C12 = (M1 @ mats[v2].T).toarray().astype(np.int64, copy=False)
                _accum_exact(C12, c3, v1, v2, AAA_ordered, _canon_triple)
                if idx2 != idx1:
                    _accum_exact(C12.T, c3, v2, v1, AAA_ordered, _canon_triple)
                    sum_all_sparse += C12 + C12.T
                else:
                    sum_all_sparse += C12

        M_sp_tot = (
            sum(mats.values())
            if sparse_vals
            else sparse.csr_matrix((nA, n_c3), dtype=np.int64)
        )
        for v1 in sparse_vals:
            m1_ij = ((G_AA == v1) & (cls_A[None, :] == c3)).astype(np.int64)
            np.fill_diagonal(m1_ij, 0)
            M1_RT = rsums[v1][:, None] - m1_ij
            C_1_tot = (mats[v1] @ M_sp_tot.T).toarray().astype(np.int64, copy=False)
            C_1_dense = M1_RT - C_1_tot
            _accum_exact(C_1_dense, c3, v1, v_dense, AAA_ordered, _canon_triple)
            _accum_exact(C_1_dense.T, c3, v_dense, v1, AAA_ordered, _canon_triple)

        R_RT = n_c3 - in_c3[:, None] - in_c3[None, :]
        C_dd = R_RT - sum_Mv_RT - sum_Mv_RT.T + sum_all_sparse
        _accum_exact(C_dd, c3, v_dense, v_dense, AAA_ordered, _canon_triple)

    AAA_h: Counter[tuple[int, ...]] = Counter()
    for k, cnt in AAA_ordered.items():
        if cnt % 3 != 0:
            raise RuntimeError(f"Ordered AAA count not divisible by 3 for {k}: {cnt}")
        AAA_h[k] = cnt // 3
    if sum(AAA_h.values()) != math.comb(nA, 3):
        raise RuntimeError(f"AAA_h sum mismatch: {sum(AAA_h.values())} != {math.comb(nA, 3)}")

    # --- aab_h ---
    aab_h: Counter[tuple[int, ...]] = Counter()
    if nB > 0:
        for cb in np.unique(cls_B).tolist():
            cols = np.flatnonzero(cls_B == cb)
            n_cb = len(cols)
            sub = G_AB[:, cols]
            uvals, ucnts = np.unique(sub, return_counts=True)
            v_dense = int(uvals[int(np.argmax(ucnts))])
            sparse_vals = [int(v) for v in uvals.tolist() if int(v) != v_dense]
            mats_b: dict[int, sparse.csr_matrix] = {}
            rsums_b: dict[int, np.ndarray] = {}
            for v in sparse_vals:
                M = sparse.csr_matrix((sub == v).astype(np.int64))
                mats_b[v] = M
                rsums_b[v] = np.asarray(M.sum(axis=1), dtype=np.int64).ravel()

            sum_Mv_RT = np.zeros((nA, nA), dtype=np.int64)
            sum_all_sparse = np.zeros((nA, nA), dtype=np.int64)
            for idx1, v1 in enumerate(sparse_vals):
                M1 = mats_b[v1]
                sum_Mv_RT += rsums_b[v1][:, None]
                for idx2 in range(idx1, len(sparse_vals)):
                    v2 = sparse_vals[idx2]
                    C12 = (M1 @ mats_b[v2].T).toarray().astype(np.int64, copy=False)
                    _accum_exact(C12, cb, v1, v2, aab_h, _canon_aab)
                    if idx2 != idx1:
                        _accum_exact(C12.T, cb, v2, v1, aab_h, _canon_aab)
                        sum_all_sparse += C12 + C12.T
                    else:
                        sum_all_sparse += C12

            M_sp_tot = (
                sum(mats_b.values())
                if sparse_vals
                else sparse.csr_matrix((nA, n_cb), dtype=np.int64)
            )
            for v1 in sparse_vals:
                C_1_tot = (mats_b[v1] @ M_sp_tot.T).toarray().astype(np.int64, copy=False)
                C_1_dense = rsums_b[v1][:, None] - C_1_tot
                _accum_exact(C_1_dense, cb, v1, v_dense, aab_h, _canon_aab)
                _accum_exact(C_1_dense.T, cb, v_dense, v1, aab_h, _canon_aab)

            C_dd = n_cb - sum_Mv_RT - sum_Mv_RT.T + sum_all_sparse
            _accum_exact(C_dd, cb, v_dense, v_dense, aab_h, _canon_aab)

    if sum(aab_h.values()) != math.comb(nA, 2) * nB:
        raise RuntimeError(
            f"aab_h sum mismatch: {sum(aab_h.values())} != {math.comb(nA, 2) * nB}"
        )

    stats = {
        "nA": nA,
        "nB": nB,
        "AA_unique": len(AA_h),
        "AA_total": sum(AA_h.values()),
        "AAA_unique": len(AAA_h),
        "AAA_total": sum(AAA_h.values()),
        "AB_unique": len(AB_h),
        "AB_total": sum(AB_h.values()),
        "aab_unique": len(aab_h),
        "aab_total": sum(aab_h.values()),
        "max_raw_entry": max_raw_entry,
    }
    return AA_h, AAA_h, AB_h, aab_h, stats


# ---------------------------------------------------------------------------
# Exact shell enumeration helper via enumerate_shells.exe
# ---------------------------------------------------------------------------


def enumerate_shells_exact(
    gram: list[list[int]],
    B_list: int,
    expected_counts: dict[int, int],
    enumerator: Path | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Enumerate all nonzero lattice vectors with 1 <= x G x^T <= B_list and verify against counts."""
    if enumerator is not None:
        exe = enumerator
    else:
        exe_posix = THIS_DIR / "enumerate_shells"
        exe_win = THIS_DIR / "enumerate_shells.exe"
        exe = exe_posix if exe_posix.exists() else exe_win
    if not exe.exists():
        raise FileNotFoundError(
            f"Shell enumerator not found: {exe} (compile enumerate_shells.c first)."
        )

    mu, r = check_pair.exact_ldl(gram)
    ginv = check_pair.inverse_diagonal(mu, r)
    err = check_pair.rounding_bound(mu, r, ginv, B_list)
    if err >= 2.0**-10:
        raise RuntimeError(f"Rounding bound too large for B_list={B_list}: {err}")
    n = len(gram)
    xlim = max(check_pair.isqrt_floor((B_list + 1) * ginv[i]) for i in range(n)) + 2
    gmax = max(abs(x) for row in gram for x in row)
    if 4 * n * gmax * (xlim + 1) ** 2 >= 2**62:
        raise RuntimeError("Integer overflow guard failed in enumerate_shells_exact")

    lines = [str(n)] + [" ".join(str(x) for x in row) for row in gram] + [str(B_list), str(xlim)]
    lines.append(" ".join(repr(float(x)) for x in r))
    for i in range(n):
        lines.append(" ".join(repr(float(mu[i][j])) if j <= i else "0.0" for j in range(n)))
    inp = ("\n".join(lines) + "\n").encode("ascii")

    p = subprocess.run([str(exe)], input=inp, capture_output=True, check=False)
    if p.returncode != 0:
        raise RuntimeError(f"enumerate_shells failed (rc={p.returncode}): {p.stderr.decode()}")

    raw = np.frombuffer(p.stdout, dtype=np.int64).reshape(-1, n + 1)
    if raw.shape[0] < 1 or raw[-1, 0] != 0 or raw[-1, 1] != raw.shape[0] - 1:
        raise RuntimeError("enumerate_shells sentinel record mismatch")
    body = raw[:-1]
    qs_half = body[:, 0]
    vecs_half = body[:, 1:]

    A_np = np.array(gram, dtype=np.int64)
    norms_check = np.sum(vecs_half * (vecs_half @ A_np), axis=1)
    if not np.array_equal(norms_check, qs_half):
        raise RuntimeError("Enumerated vector norm check failed")

    vals, cnts = np.unique(qs_half, return_counts=True)
    got_counts = {int(v): int(2 * c) for v, c in zip(vals.tolist(), cnts.tolist())}
    exp_sub = {m: c for m, c in expected_counts.items() if m <= B_list}
    if got_counts != exp_sub:
        raise RuntimeError(
            f"Enumerated counts differ from count_norms: got {got_counts} vs {exp_sub}"
        )

    qs = np.concatenate([qs_half, qs_half])
    vecs = np.vstack([vecs_half, -vecs_half])
    return qs, vecs


# ---------------------------------------------------------------------------
# Per-shell Reverse Facet Stratification (Arb certified)
# ---------------------------------------------------------------------------


def certify_shell_theta_arb(
    n: int,
    scale: int,
    det_scaled: int,
    A_np: np.ndarray,
    counts_all: dict[int, int],
    B_count: int,
    S_unscaled: Fraction,
    qs_list: np.ndarray,
    vecs_list: np.ndarray,
    m_shell: int,
    cutA_max: Fraction,
    cutB_max: Fraction,
    rho_grid: list[Fraction],
    eval_limit: int = 4000,
    depth_limit: int = 60,
    cap3_fb_skip_tol: float = 1e-9,
) -> dict[str, Any]:
    """Certify a rigorous Arb lower bound on cone-volume fraction theta(r) for shell m_shell."""
    t0 = time.perf_counter()
    d = n - 1
    r_unscaled = Fraction(m_shell, scale)
    N_shell = counts_all[m_shell]

    # Verify shell is strictly below listing cutoff S and vecs_list covers all norms < scale * S
    if r_unscaled >= S_unscaled:
        raise ValueError(f"Shell norm r={r_unscaled} must be strictly below S={S_unscaled}")
    for mw, total_cnt in counts_all.items():
        if Fraction(mw, scale) < S_unscaled:
            got_mw = int(np.sum(qs_list == mw))
            if got_mw != total_cnt:
                raise RuntimeError(
                    f"Incomplete vecs_list below S={S_unscaled} at norm {mw}: "
                    f"got {got_mw}, expected {total_cnt}"
                )

    # Pick deterministic representative z in shell m_shell (lexicographically first after sorting)
    shell_vecs = vecs_list[qs_list == m_shell]
    if shell_vecs.shape[0] != N_shell:
        raise RuntimeError(f"Shell m={m_shell} count mismatch: {shell_vecs.shape[0]} vs {N_shell}")
    z = shell_vecs[0]

    # Build deduplicated W_all = (W_<S U (z - W_<S)) \ {0, z}
    W_comb = np.vstack([vecs_list, z[None, :] - vecs_list])
    not_0 = np.any(W_comb != 0, axis=1)
    not_z = np.any(W_comb != z[None, :], axis=1)
    W_all = np.unique(W_comb[not_0 & not_z], axis=0)

    Az = A_np @ z
    c_all = W_all @ Az
    a_all = np.sum(W_all * (W_all @ A_np), axis=1)
    dp_all = a_all * m_shell - c_all * c_all

    # Count listed vectors of each norm m_w >= scale * S (before excluding collinear; collinear
    # vectors never cut H_z anyway, and we track listed count of each norm <= N(m_w))
    listed_vals, listed_cnts = np.unique(a_all, return_counts=True)
    listed_by_norm = {int(v): int(c) for v, c in zip(listed_vals.tolist(), listed_cnts.tolist())}

    # Verify z is primitive in Lambda (so no collinear lattice vector w = lambda*z has 0 < lambda < 1)
    lam0_min = min(k for k, v in counts_all.items() if v > 0)
    if 4 * lam0_min <= m_shell:
        raise RuntimeError(
            f"Shell m={m_shell} may contain non-primitive vectors (4*lam0={4 * lam0_min} <= m)"
        )
    col = dp_all == 0
    if np.any(col) and not np.all((a_all - c_all)[col] >= 0):
        raise RuntimeError(f"Collinear vector cuts hyperplane H_z on shell m={m_shell}")

    # Keep non-collinear cuts
    noncol = dp_all > 0
    W_nc = W_all[noncol]
    a_nc = a_all[noncol]
    c_nc = c_all[noncol]
    dp_nc = dp_all[noncol]
    ac_nc = a_nc - c_nc
    if not np.all(ac_nc > 0):
        raise RuntimeError(f"Non-positive halfspace distance on shell m={m_shell}")

    # Exact unscaled d_w^2 = (m * (a - c)^2) / (4 * scale * dp)
    d2_nc = [
        Fraction(m_shell * int(ac) * int(ac), 4 * scale * int(dp))
        for ac, dp in zip(ac_nc.tolist(), dp_nc.tolist())
    ]

    idxA = np.array([i for i, d2 in enumerate(d2_nc) if d2 <= cutA_max], dtype=np.int64)
    idxB = np.array(
        [i for i, d2 in enumerate(d2_nc) if cutA_max < d2 <= cutB_max], dtype=np.int64
    )
    rest_d2_counts: Counter[Fraction] = Counter(d2 for d2 in d2_nc if d2 > cutB_max)

    WA, cA, dpA, acA = W_nc[idxA], c_nc[idxA], dp_nc[idxA], ac_nc[idxA]
    WB, cB, dpB, acB = W_nc[idxB], c_nc[idxB], dp_nc[idxB], ac_nc[idxB]

    typesA = sorted({(int(acA[i]), int(dpA[i])) for i in range(len(idxA))})
    typesB = sorted({(int(acB[i]), int(dpB[i])) for i in range(len(idxB))})
    tA_map = {t: i for i, t in enumerate(typesA)}
    tB_map = {t: i for i, t in enumerate(typesB)}
    cls_A = np.array([tA_map[(int(acA[i]), int(dpA[i]))] for i in range(len(idxA))], dtype=np.int64)
    cls_B = np.array([tB_map[(int(acB[i]), int(dpB[i]))] for i in range(len(idxB))], dtype=np.int64)

    A_counts_by_cls = Counter(cls_A.tolist())
    B_counts_by_cls = Counter(cls_B.tolist())

    # Exact integer Gram inner products on z^perp
    G_AA = m_shell * (WA @ A_np @ WA.T) - np.outer(cA, cA)
    G_AB = m_shell * (WA @ A_np @ WB.T) - np.outer(cA, cB) if len(idxB) > 0 else np.zeros((len(idxA), 0), dtype=np.int64)

    AA_h, AAA_h, AB_h, aab_h, comb_stats = count_triples_exact_int64(cls_A, G_AA, cls_B, G_AB)
    t_comb = time.perf_counter() - t0

    # Verify unlisted tail beyond B_count is identically zero on entire rho_grid
    a_next = Fraction(B_count + 1, scale)
    d2_beyond_B = d_unlisted_sq(a_next, r_unscaled, S_unscaled)
    rho_max = max(rho_grid)
    if rho_max * rho_max > d2_beyond_B:
        raise RuntimeError(
            f"rho_max^2 = {float(rho_max**2):.6f} exceeds d_unlisted^2(B+1) = {float(d2_beyond_B):.6f}"
        )

    # Precompute unlisted shell multiplicities and d_unlisted^2 for S <= m_w/scale <= B_count/scale
    unlisted_shells: list[tuple[int, Fraction, int]] = []
    for mw, total_cnt in sorted(counts_all.items()):
        a_un = Fraction(mw, scale)
        if a_un < S_unscaled:
            continue
        listed_cnt = listed_by_norm.get(mw, 0)
        if listed_cnt > total_cnt:
            raise RuntimeError(f"Listed count {listed_cnt} > total count {total_cnt} at norm {mw}")
        rem = total_cnt - listed_cnt
        if rem > 0:
            unlisted_shells.append((mw, d_unlisted_sq(a_un, r_unscaled, S_unscaled), rem))

    # Helper to build exact rational cap parameters from class types and raw Gram entries
    def _d2_from_type(ac_v: int, dp_v: int) -> Fraction:
        return Fraction(m_shell * ac_v * ac_v, 4 * scale * dp_v)

    def _pair_rat(
        tp1: tuple[int, int], tp2: tuple[int, int], g_raw: int, rho_sq: Fraction
    ) -> tuple[Fraction, Fraction, Fraction, int, Fraction]:
        ac1, dp1 = tp1
        ac2, dp2 = tp2
        t1_sq = _d2_from_type(ac1, dp1) / rho_sq
        t2_sq = _d2_from_type(ac2, dp2) / rho_sq
        g_sq = Fraction(g_raw * g_raw, dp1 * dp2)
        g_sgn = 1 if g_raw > 0 else (-1 if g_raw < 0 else 0)
        # t1*t2*g = m * ac1 * ac2 * g_raw / (4 * scale * rho_sq * dp1 * dp2)
        t1_t2_g = Fraction(m_shell * ac1 * ac2 * g_raw, 4 * scale * dp1 * dp2) / rho_sq
        return t1_sq, t2_sq, g_sq, g_sgn, t1_t2_g

    def _triple_rat(
        tp1: tuple[int, int],
        tp2: tuple[int, int],
        tp3: tuple[int, int],
        g12_r: int,
        g13_r: int,
        g23_r: int,
        rho_sq: Fraction,
    ) -> tuple[
        tuple[Fraction, Fraction, Fraction],
        tuple[Fraction, Fraction, Fraction],
        tuple[int, int, int],
        tuple[Fraction, Fraction, Fraction],
        Fraction,
    ]:
        ac1, dp1 = tp1
        ac2, dp2 = tp2
        ac3, dp3 = tp3
        t_sq = (
            _d2_from_type(ac1, dp1) / rho_sq,
            _d2_from_type(ac2, dp2) / rho_sq,
            _d2_from_type(ac3, dp3) / rho_sq,
        )
        g_sq = (
            Fraction(g12_r * g12_r, dp1 * dp2),
            Fraction(g13_r * g13_r, dp1 * dp3),
            Fraction(g23_r * g23_r, dp2 * dp3),
        )
        g_sgn = (
            1 if g12_r > 0 else (-1 if g12_r < 0 else 0),
            1 if g13_r > 0 else (-1 if g13_r < 0 else 0),
            1 if g23_r > 0 else (-1 if g23_r < 0 else 0),
        )
        t_prod_g = (
            Fraction(m_shell * ac1 * ac2 * g12_r, 4 * scale * dp1 * dp2) / rho_sq,
            Fraction(m_shell * ac1 * ac3 * g13_r, 4 * scale * dp1 * dp3) / rho_sq,
            Fraction(m_shell * ac2 * ac3 * g23_r, 4 * scale * dp2 * dp3) / rho_sq,
        )
        g_triple_prod = Fraction(g12_r * g13_r * g23_r, dp1 * dp2 * dp3)
        return t_sq, g_sq, g_sgn, t_prod_g, g_triple_prod

    # Exact rational caches (Fix #4)
    cap2_cache: dict[tuple[Any, ...], arb] = {}
    cap3_cache: dict[tuple[Any, ...], tuple[arb, str]] = {}
    cap3_modes: Counter[str] = Counter()
    no_safe_perm_keys: set[tuple[Any, ...]] = set()

    def _get_cap2(tp1: tuple[int, int], tp2: tuple[int, int], g_raw: int, rho_sq: Fraction) -> arb:
        t1_sq, t2_sq, g_sq, g_sgn, t12g = _pair_rat(tp1, tp2, g_raw, rho_sq)
        if t1_sq > t2_sq:
            t1_sq, t2_sq = t2_sq, t1_sq
        key = (t1_sq, t2_sq, g_sq, g_sgn, t12g)
        val = cap2_cache.get(key)
        if val is None:
            val = cap2_exact_rational(d, t1_sq, t2_sq, g_sq, g_sgn, t12g)
            cap2_cache[key] = val
        return val

    def _get_cap3(
        tp1: tuple[int, int],
        tp2: tuple[int, int],
        tp3: tuple[int, int],
        g12_r: int,
        g13_r: int,
        g23_r: int,
        rho_sq: Fraction,
        cnt: int,
    ) -> tuple[arb, str]:
        # Sound microsecond short-circuit via pairwise cap2 upper bound fb = min(c12, c13, c23)
        c12 = _get_cap2(tp1, tp2, g12_r, rho_sq)
        if bool(c12 == 0):
            cap3_modes["pair_zero"] += 1
            return arb(0), "pair_zero"
        c13 = _get_cap2(tp1, tp3, g13_r, rho_sq)
        if bool(c13 == 0):
            cap3_modes["pair_zero"] += 1
            return arb(0), "pair_zero"
        c23 = _get_cap2(tp2, tp3, g23_r, rho_sq)
        if bool(c23 == 0):
            cap3_modes["pair_zero"] += 1
            return arb(0), "pair_zero"
        fb = min((c12, c13, c23), key=lambda v: v.upper())

        t_sq, g_sq, g_sgn, t_prod_g, g_tp = _triple_rat(
            tp1, tp2, tp3, g12_r, g13_r, g23_r, rho_sq
        )
        key = (t_sq, g_sq, g_sgn, t_prod_g, g_tp)
        res = cap3_cache.get(key)
        if res is not None:
            return res

        # If cnt * fb <= cap3_fb_skip_tol, fb is already a sound upper bound within negligible slack
        if cap3_fb_skip_tol > 0.0 and float(arb(cnt) * arb(fb.upper())) <= cap3_fb_skip_tol:
            cap3_modes["fb_tiny_skip"] += 1
            return fb, "fb_tiny_skip"

        res = cap3_arb_rational(
            d,
            t_sq,
            g_sq,
            g_sgn,
            t_prod_g,
            g_tp,
            eval_limit=eval_limit,
            depth_limit=depth_limit,
        )
        cap3_cache[key] = res
        cap3_modes[res[1]] += 1
        if res[1] == "no_safe_perm_fallback":
            no_safe_perm_keys.add((tp1, tp2, tp3, g12_r, g13_r, g23_r))
        return res

    # Pre-group AB_h and aab_h by class cb in B for exact per-class min(S1(B_c), S1(B_c)-S2+S3)
    AB_by_cb: dict[int, list[tuple[int, int, int]]] = {cb: [] for cb in B_counts_by_cls}
    for (cA_id, cB_id, g_raw), cnt in AB_h.items():
        AB_by_cb[cB_id].append((cA_id, g_raw, cnt))
    aab_by_cb: dict[int, list[tuple[int, int, int, int, int, int]]] = {
        cb: [] for cb in B_counts_by_cls
    }
    for (c1, c2, cb, g12_r, g1b_r, g2b_r), cnt in aab_h.items():
        aab_by_cb[cb].append((c1, c2, g12_r, g1b_r, g2b_r, cnt))

    # Evaluate survival probability lower bound on each rho_j > 0 in rho_grid (sorted increasing)
    grid_sorted = sorted(rho_grid)
    if grid_sorted[0] <= 0:
        raise ValueError("rho_grid must contain strictly positive radii")

    # Star-shaped convexity integral: faceArea(z) >= omega_d * sum_j p_surv_lb(rho_j) * (rho_j^d - rho_{j-1}^d)
    omega_d = arb.pi() ** (arb(d) / 2) / (arb(d) / 2 + 1).gamma()
    prev_rho = Fraction(0)
    area_lb = arb(0)
    grid_trace: list[dict[str, Any]] = []

    for rho in grid_sorted:
        rho_sq = rho * rho

        # --- Block A: min(S1(A), S1(A) - S2(AA) + S3(AAA)) (both rigorous upper bounds on P(U A)) ---
        s1_A = arb(0)
        for c_id, cnt in A_counts_by_cls.items():
            t_sq = _d2_from_type(*typesA[c_id]) / rho_sq
            if t_sq < 1:
                s1_A += arb(cnt) * cap1_from_sq(d, t_sq)

        s2_AA = arb(0)
        for (c1, c2, g_raw), cnt in AA_h.items():
            v2 = _get_cap2(typesA[c1], typesA[c2], g_raw, rho_sq)
            if not bool(v2 == 0):
                s2_AA += arb(cnt) * v2

        s3_AAA = arb(0)
        for (c1, c2, c3, g12_r, g13_r, g23_r), cnt in AAA_h.items():
            v3, _ = _get_cap3(
                typesA[c1], typesA[c2], typesA[c3], g12_r, g13_r, g23_r, rho_sq, cnt
            )
            if not bool(v3 == 0):
                s3_AAA += arb(cnt) * v3

        pA_3 = s1_A - s2_AA + s3_AAA
        if not (s1_A.is_finite() and pA_3.is_finite()):
            raise RuntimeError(f"Non-finite Block A bound at rho={rho} on shell m={m_shell}")
        pA = s1_A if bool(s1_A.upper() <= pA_3.upper()) else pA_3

        # --- Block B: per-class min(S1(B_cb), S1(B_cb) - S2(A, B_cb) + S3(AA, B_cb)) ---
        pB = arb(0)
        for cb, cnt_b in B_counts_by_cls.items():
            t_sq = _d2_from_type(*typesB[cb]) / rho_sq
            if t_sq >= 1:
                continue
            s1_b = arb(cnt_b) * cap1_from_sq(d, t_sq)
            s2_ab = arb(0)
            for cA_id, g_raw, cnt in AB_by_cb[cb]:
                v2 = _get_cap2(typesA[cA_id], typesB[cb], g_raw, rho_sq)
                if not bool(v2 == 0):
                    s2_ab += arb(cnt) * v2
            s3_aab = arb(0)
            for c1, c2, g12_r, g1b_r, g2b_r, cnt in aab_by_cb[cb]:
                v3, _ = _get_cap3(
                    typesA[c1], typesA[c2], typesB[cb], g12_r, g1b_r, g2b_r, rho_sq, cnt
                )
                if not bool(v3 == 0):
                    s3_aab += arb(cnt) * v3
            pb_3 = s1_b - s2_ab + s3_aab
            if not (s1_b.is_finite() and pb_3.is_finite()):
                raise RuntimeError(
                    f"Non-finite Block B bound at rho={rho}, cb={cb} on shell m={m_shell}"
                )
            pB += s1_b if bool(s1_b.upper() <= pb_3.upper()) else pb_3

        # + Rest listed (d^2 > cutB_max)
        rest_sum = arb(0)
        for d2_val, cnt in rest_d2_counts.items():
            t_sq = d2_val / rho_sq
            if t_sq < 1:
                rest_sum += arb(cnt) * cap1_from_sq(d, t_sq)

        # + Unlisted shells (S <= a <= B/scale)
        unlisted_sum = arb(0)
        for _mw, d2_min, rem_cnt in unlisted_shells:
            t_sq = d2_min / rho_sq
            if t_sq < 1:
                unlisted_sum += arb(rem_cnt) * cap1_from_sq(d, t_sq)

        p_cut = pA + pB + rest_sum + unlisted_sum
        if not p_cut.is_finite():
            raise RuntimeError(f"Non-finite p_cut at rho={rho} on shell m={m_shell}")

        p_surv = (arb(1) - p_cut).max(0)
        # Rigorous lower endpoint of p_surv
        p_surv_lb = arb(p_surv.lower()).max(0)
        shell_vol = omega_d * (arb_q(rho) ** d - arb_q(prev_rho) ** d)
        contrib = p_surv_lb * shell_vol
        area_lb += contrib
        grid_trace.append(
            {
                "rho": str(rho),
                "rho_float": round(float(rho), 6),
                "p_surv_lb": truncate_down_str(p_surv_lb, 7),
                "unlisted_ub": truncate_up_str(unlisted_sum, 7),
                "rest_listed_ub": truncate_up_str(rest_sum, 7),
            }
        )
        prev_rho = rho

    # Unscaled vol(L) = sqrt(det_scaled / scale^n) = sqrt(det_scaled) / scale^(n/2)
    vol_unscaled = arb(det_scaled).sqrt() / (arb(scale) ** (arb(n) / 2))
    h_unscaled = arb_q(r_unscaled).sqrt() / 2
    theta_lb = (arb(N_shell) * h_unscaled * area_lb) / (arb(n) * vol_unscaled)

    return {
        "m_shell": m_shell,
        "r_unscaled": str(r_unscaled),
        "N_shell": N_shell,
        "S_unscaled": str(S_unscaled),
        "cutA_max": str(cutA_max),
        "cutB_max": str(cutB_max),
        "d2_beyond_B": str(d2_beyond_B),
        "rho_max": str(rho_max),
        "beyond_B_zero_cuts_verified": True,
        "combinatorics": comb_stats,
        "cap2_cache_size": len(cap2_cache),
        "cap3_cache_size": len(cap3_cache),
        "cap3_modes": dict(cap3_modes),
        "no_safe_perm_distinct_geometry_count": len(no_safe_perm_keys),
        "face_area_lb_arb": area_lb,
        "theta_lb_arb": theta_lb,
        "theta_lb_trunc7": truncate_down_str(theta_lb, 7),
        "combinatorics_sec": round(t_comb, 2),
        "total_sec": round(time.perf_counter() - t0, 2),
        "grid_trace": grid_trace,
    }


# ---------------------------------------------------------------------------
# Full lattice certification configurations and driver
# ---------------------------------------------------------------------------


def make_uniform_grid(rho_lo: Fraction, rho_hi: Fraction, steps: int) -> list[Fraction]:
    """Build exact rational grid [rho_lo, ..., rho_hi] with `steps` subintervals."""
    step = (rho_hi - rho_lo) / steps
    return [rho_lo + step * j for j in range(steps + 1)]


DEFAULT_CONFIGS: dict[str, dict[str, Any]] = {
    "Lambda23dual": {
        "scale": 4,
        "S_unscaled": Fraction(5, 1),
        "B_list": 19,
        "lam0_scaled": 12,
        "shells": [
            {
                "m": 15,
                "cutA_max": Fraction(15, 64),
                "cutB_max": Fraction(15, 32),
                "rho_grid": (
                    [Fraction(48, 100), Fraction(56, 100), Fraction(60, 100)]
                    + make_uniform_grid(Fraction(62, 100), Fraction(88, 100), 260)
                ),
            },
            {
                "m": 16,
                "cutA_max": Fraction(49, 176),
                "cutB_max": Fraction(4, 11),
                "rho_grid": (
                    [Fraction(35, 100), Fraction(44, 100)]
                    + make_uniform_grid(Fraction(48, 100), Fraction(83, 100), 280)
                ),
            },
        ],
    },
    "Lambda22dual": {
        "scale": 6,
        "S_unscaled": Fraction(5, 1),
        "B_list": 29,
        "lam0_scaled": 16,
        "shells": [
            {
                "m": 18,
                "cutA_max": Fraction(3, 8),
                "cutB_max": Fraction(169, 420),
                "rho_grid": (
                    [Fraction(50, 100), Fraction(56, 100)]
                    + make_uniform_grid(Fraction(60, 100), Fraction(89, 100), 290)
                ),
            },
            {
                "m": 22,
                "cutA_max": Fraction(33, 140),
                "cutB_max": Fraction(11, 28),
                "rho_grid": (
                    [Fraction(36, 100), Fraction(44, 100)]
                    + make_uniform_grid(Fraction(48, 100), Fraction(79, 100), 248)
                ),
            },
            {
                "m": 24,
                "cutA_max": Fraction(1, 8),
                "cutB_max": Fraction(4, 11),
                "rho_grid": (
                    [Fraction(25, 100), Fraction(34, 100)]
                    + make_uniform_grid(Fraction(38, 100), Fraction(73, 100), 280)
                ),
            },
        ],
    },
}


def compute_deeb_rhs_arb(n: int, det_scaled: int, lam_eff_scaled: arb) -> arb:
    """Exact Arb ball for Deeb threshold n * lam_eff / (2*(n+1)*(n+2) * det^(1/n))."""
    det_root = arb(det_scaled).root(n)
    return (arb(n) * lam_eff_scaled) / (arb(2 * (n + 1) * (n + 2)) * det_root)


def verify_unmodified_check_local_steps1_to_3(cert_path: Path) -> dict[str, Any]:
    """Run unmodified check_local.py checks 1-3 (Gram SPD, U A U^T = A, commutant <= 2 mod p)."""
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    check_local.need(cert.get("format") == "lq-local-min-1", "format is not lq-local-min-1")
    n = cert["n"]
    A = check_local.int_matrix(cert["gram"], n, "gram")
    check_local.need(
        all(A[i][j] == A[j][i] for i in range(n) for j in range(n)), "gram is not symmetric"
    )
    minors = check_local.leading_minors(A)
    check_local.need(len(minors) == n and all(m > 0 for m in minors), "gram is not positive definite")
    det = int(minors[-1])
    gens = cert["generators"]
    check_local.need(isinstance(gens, list) and len(gens) >= 1, "generators missing")
    for k, U in enumerate(gens):
        check_local.int_matrix(U, n, f"generator {k}")
        check_local.need(
            check_local.matmul(check_local.matmul(U, A), check_local.transpose(U)) == A,
            f"generator {k} does not satisfy U A U^T = A",
        )
    N = n * (n + 1) // 2
    p = cert.get("prime")
    check_local.need(check_local.is_int(p), "prime is not an integer")
    if not (1000 < p < 2**26 and check_local.is_prime(p)):
        p = 1000003
    Rs = [check_local.rho(U, n, p) for U in gens]
    seeds = []
    for c in (0, n, 1):
        w = np.zeros(N, dtype=np.int64)
        w[c % N] = 1
        seeds.append(w)
    w = np.zeros(N, dtype=np.int64)
    w[0] = 1
    w[N - 1] = 1
    seeds.append(w)
    bound = None
    used = 0
    for w in seeds:
        b, used = check_local.commutant_bound(Rs, p, w, max_pairs=40)
        if b is not None and (bound is None or b < bound):
            bound = b
        if bound is not None and bound <= 2:
            break
    check_local.need(bound is not None and bound <= 2, f"commutant bound {bound} > 2")
    assert bound is not None
    return {
        "n": n,
        "det": det,
        "num_generators": len(gens),
        "prime": p,
        "commutant_pairs_used": used,
        "commutant_bound": int(bound),
    }


def certify_lattice_multishell(
    name: str,
    pair_cert_path: Path | None = None,
    local_cert_path: Path | None = None,
    prec: int = 160,
    pair_prec: int = 400,
    eval_limit: int = 4000,
    depth_limit: int = 60,
    cap3_fb_skip_tol: float = 1e-9,
) -> dict[str, Any]:
    """Run complete end-to-end Multi-Shell Deeb certification and return JSON-serializable receipt."""
    t_start = time.perf_counter()
    pair_path = pair_cert_path or (THIS_DIR / "pair" / f"{name}.json")
    local_path = local_cert_path or (THIS_DIR / "certs" / f"{name}.json")
    pair_cert = json.loads(pair_path.read_text(encoding="utf-8"))
    local_cert = json.loads(local_path.read_text(encoding="utf-8"))

    # 1. Verify unmodified check_local steps 1-3 (Gram SPD, U A U^T = A, commutant <= 2)
    #    and verify exact consistency between pair_cert and local_cert
    sym_info = verify_unmodified_check_local_steps1_to_3(local_path)
    if pair_cert.get("format") != "lq-pair-bound-1" or pair_cert.get("kind") != "gram":
        raise RuntimeError(f"Invalid pair_cert format/kind in {pair_path}")
    if pair_cert.get("n") != local_cert.get("n") or pair_cert.get("gram") != local_cert.get("gram"):
        raise RuntimeError(
            f"Gram/dimension mismatch between {pair_path} and {local_path}"
        )
    n = pair_cert["n"]
    gram = pair_cert["gram"]
    det = sym_info["det"]
    counts = {int(k): int(v) for k, v in pair_cert["counts"].items()}
    B_count = int(pair_cert["norm_max"])

    # 2. Recompute 400-bit Arb Pure DS pair bound directly via unmodified check_pair.pair_bound
    _mu, r_ldl = check_pair.exact_ldl(gram)
    babai_r2_scaled = sum(r_ldl, Fraction(0)) / 4
    pts = check_pair.grid_points(pair_cert["grid"])
    ctx.prec = pair_prec
    G_ub_arb, eps_arb, r2_arb = check_pair.pair_bound(n, Fraction(det), counts, B_count, pts, babai_r2_scaled)
    claimed_ub = Fraction(pair_cert["claimed_upper_bound"])
    if not bool(G_ub_arb < check_pair.arb_q(claimed_ub)):
        raise RuntimeError(f"Pair bound {G_ub_arb.str(12)} not below claimed {claimed_ub}")

    # Single-shell Lambda22 fast path (also verifies full unmodified check_local.check!)
    if name == "Lambda22":
        check_local_msg = check_local.check(str(local_path))
        lam0 = min(k for k, v in counts.items() if v > 0)
        rhs_arb = compute_deeb_rhs_arb(n, det, arb(lam0))
        certified = bool(G_ub_arb.upper() < rhs_arb.lower())
        if not certified:
            raise RuntimeError("Lambda22 single-shell certification failed!")
        margin_lb = (arb(rhs_arb.lower()) - arb(G_ub_arb.upper())) / arb(G_ub_arb.upper())
        return {
            "name": name,
            "mode": "single_shell_deeb",
            "check_local_unmodified_accept": check_local_msg,
            "n": n,
            "scale": 1,
            "det_scaled": det,
            "norm_max": B_count,
            "sha256_A": build_certificates.sha256_prefix(gram),
            "sha256_A_gens": build_certificates.sha256_prefix(
                {"A": gram, "gens": local_cert["generators"]}
            ),
            "symmetry_check": sym_info,
            "pair_bound": {
                "prec_bits": pair_prec,
                "G_ub_str": G_ub_arb.str(14),
                "G_ub_trunc7_up": truncate_up_str(G_ub_arb, 7),
                "claimed_upper_bound": str(claimed_ub),
                "eps_str": eps_arb.str(8),
                "R2_scaled_str": r2_arb.str(10),
                "babai_R2_unscaled": str(babai_r2_scaled),
            },
            "lam0_unscaled": str(Fraction(lam0, 1)),
            "lam_eff_unscaled_lb_trunc7": truncate_down_str(arb(lam0), 7),
            "deeb_rhs_lb_str": rhs_arb.str(14),
            "deeb_rhs_lb_trunc7": truncate_down_str(rhs_arb, 7),
            "exact_arb_comparison": "G_ub.upper() < RHS_lb.lower()",
            "certified": certified,
            "margin_pct_lb_trunc4": truncate_down_str(margin_lb * 100, 4),
            "elapsed_sec": round(time.perf_counter() - t_start, 2),
        }

    # Multi-shell dual path
    if name not in DEFAULT_CONFIGS:
        raise ValueError(f"Unsupported lattice name: {name}")
    cfg = DEFAULT_CONFIGS[name]
    scale = int(cfg["scale"])
    S_unscaled: Fraction = cfg["S_unscaled"]
    B_list = int(cfg["B_list"])
    lam0_scaled = int(cfg["lam0_scaled"])
    min_pos_count = min(k for k, v in counts.items() if v > 0)
    if lam0_scaled != min_pos_count:
        raise RuntimeError(f"lam0_scaled {lam0_scaled} != min(counts>0) {min_pos_count}")

    # 3. Exact shell enumeration up to B_list + exact integer BFS shell transitivity
    qs_list, vecs_list = enumerate_shells_exact(gram, B_list, counts)
    A_np = np.array(gram, dtype=np.int64)
    target_ms = [lam0_scaled] + [int(s["m"]) for s in cfg["shells"]]
    bfs_shells = {m: vecs_list[qs_list == m] for m in target_ms}
    bfs_report = build_certificates.verify_bfs_shell_transitivity(
        bfs_shells, local_cert["generators"], gram
    )

    # 4. Arb-certified Reverse Facet Stratification per higher shell
    ctx.prec = prec
    shell_receipts: list[dict[str, Any]] = []
    lam_eff_scaled_lb = arb(lam0_scaled)
    for scfg in cfg["shells"]:
        m_sh = int(scfg["m"])
        res = certify_shell_theta_arb(
            n=n,
            scale=scale,
            det_scaled=det,
            A_np=A_np,
            counts_all=counts,
            B_count=B_count,
            S_unscaled=S_unscaled,
            qs_list=qs_list,
            vecs_list=vecs_list,
            m_shell=m_sh,
            cutA_max=scfg["cutA_max"],
            cutB_max=scfg["cutB_max"],
            rho_grid=scfg["rho_grid"],
            eval_limit=eval_limit,
            depth_limit=depth_limit,
            cap3_fb_skip_tol=cap3_fb_skip_tol,
        )
        theta_arb: arb = res.pop("theta_lb_arb")
        area_arb: arb = res.pop("face_area_lb_arb")
        res["face_area_lb_trunc7"] = truncate_down_str(area_arb, 7)
        res["theta_lb_arb_str"] = theta_arb.str(12)
        lam_eff_scaled_lb += arb(theta_arb.lower()) * arb(m_sh - lam0_scaled)
        shell_receipts.append(res)

    # 5. Exact 400-bit Arb multi-shell Deeb threshold comparison (Fix #5)
    ctx.prec = pair_prec
    lam_eff_scaled_lb_400 = arb(lam_eff_scaled_lb.lower())
    lam_eff_unscaled_lb = lam_eff_scaled_lb_400 / arb(scale)
    rhs_arb = compute_deeb_rhs_arb(n, det, lam_eff_scaled_lb_400)
    certified = bool(G_ub_arb.upper() < rhs_arb.lower())
    margin_lb = (arb(rhs_arb.lower()) - arb(G_ub_arb.upper())) / arb(G_ub_arb.upper())

    if not certified:
        raise RuntimeError(
            f"{name} multi-shell certification FAILED: "
            f"G_ub={truncate_up_str(G_ub_arb, 7)} >= RHS_lb={truncate_down_str(rhs_arb, 7)}"
        )

    return {
        "name": name,
        "mode": "multishell_deeb_reverse_facet_stratification",
        "n": n,
        "scale": scale,
        "det_scaled": det,
        "norm_max": B_count,
        "S_unscaled": str(S_unscaled),
        "B_list": B_list,
        "sha256_A": build_certificates.sha256_prefix(gram),
        "sha256_A_gens": build_certificates.sha256_prefix(
            {"A": gram, "gens": local_cert["generators"]}
        ),
        "symmetry_check": sym_info,
        "bfs_shell_transitivity": {str(k): v for k, v in bfs_report.items()},
        "pair_bound": {
            "prec_bits": pair_prec,
            "G_ub_str": G_ub_arb.str(14),
            "G_ub_trunc7_up": truncate_up_str(G_ub_arb, 7),
            "claimed_upper_bound": str(claimed_ub),
            "eps_str": eps_arb.str(8),
            "R2_scaled_str": r2_arb.str(10),
            "babai_R2_unscaled": str(babai_r2_scaled / scale),
        },
        "lam0_unscaled": str(Fraction(lam0_scaled, scale)),
        "shells": shell_receipts,
        "lam_eff_scaled_lb_str": lam_eff_scaled_lb_400.str(12),
        "lam_eff_unscaled_lb_str": lam_eff_unscaled_lb.str(12),
        "lam_eff_unscaled_lb_trunc7": truncate_down_str(lam_eff_unscaled_lb, 7),
        "deeb_rhs_lb_str": rhs_arb.str(14),
        "deeb_rhs_lb_trunc7": truncate_down_str(rhs_arb, 7),
        "exact_arb_comparison": "G_ub.upper() < RHS_lb.lower()",
        "certified": certified,
        "margin_pct_lb_trunc4": truncate_down_str(margin_lb * 100, 4),
        "elapsed_sec": round(time.perf_counter() - t_start, 2),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Arb-certified Reverse Facet Stratification & Multi-Shell Deeb certifier."
    )
    parser.add_argument(
        "--lattices",
        nargs="+",
        default=["Lambda22", "Lambda23dual", "Lambda22dual"],
        help="Lattices to certify (default: Lambda22 Lambda23dual Lambda22dual)",
    )
    parser.add_argument("--prec", type=int, default=160, help="Arb precision for facet integrals")
    parser.add_argument("--pair-prec", type=int, default=400, help="Arb precision for pair bound")
    parser.add_argument("--eval-limit", type=int, default=4000, help="acb.integral eval_limit")
    parser.add_argument("--depth-limit", type=int, default=60, help="acb.integral depth_limit")
    parser.add_argument(
        "--cap3-fb-skip-tol",
        type=float,
        default=1e-9,
        help="Sound threshold for cnt * min(cap2) <= tol short-circuit (0 disables)",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=RESULTS_DIR,
        help="Directory for certified JSON proof receipts",
    )
    args = parser.parse_args(argv)

    args.out_dir.mkdir(parents=True, exist_ok=True)
    summary: dict[str, Any] = {"certified_lattices": {}}
    for name in args.lattices:
        print(f"=== Certifying {name} ===", flush=True)
        receipt = certify_lattice_multishell(
            name=name,
            prec=args.prec,
            pair_prec=args.pair_prec,
            eval_limit=args.eval_limit,
            depth_limit=args.depth_limit,
            cap3_fb_skip_tol=args.cap3_fb_skip_tol,
        )
        out_path = args.out_dir / f"cert_receipt_{name}.json"
        out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        summary["certified_lattices"][name] = {
            "receipt_file": out_path.name,
            "mode": receipt["mode"],
            "certified": receipt["certified"],
            "G_ub_trunc7_up": receipt["pair_bound"]["G_ub_trunc7_up"],
            "deeb_rhs_lb_trunc7": receipt["deeb_rhs_lb_trunc7"],
            "lam_eff_unscaled_lb_trunc7": receipt["lam_eff_unscaled_lb_trunc7"],
            "margin_pct_lb_trunc4": receipt["margin_pct_lb_trunc4"],
            "elapsed_sec": receipt["elapsed_sec"],
        }
        print(
            f"ACCEPT {name}: G_ub <= {receipt['pair_bound']['G_ub_trunc7_up']} < "
            f"RHS_lb >= {receipt['deeb_rhs_lb_trunc7']} "
            f"(lam_eff >= {receipt['lam_eff_unscaled_lb_trunc7']}, "
            f"margin >= +{receipt['margin_pct_lb_trunc4']}%, {receipt['elapsed_sec']}s)",
            flush=True,
        )
        for sh in receipt.get("shells", []):
            print(
                f"  shell r={sh['r_unscaled']} (N={sh['N_shell']}): "
                f"theta >= {sh['theta_lb_trunc7']} "
                f"(nA={sh['combinatorics']['nA']}, nB={sh['combinatorics']['nB']}, "
                f"cap3_modes={sh['cap3_modes']}, "
                f"no_safe_perm_geoms={sh['no_safe_perm_distinct_geometry_count']}, "
                f"{sh['total_sec']}s)",
                flush=True,
            )

    summary_path = args.out_dir / "multishell_deeb_certification_summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Saved summary -> {summary_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
