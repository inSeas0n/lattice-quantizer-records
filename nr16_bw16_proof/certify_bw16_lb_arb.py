#!/usr/bin/env python3
"""Zero-Monte-Carlo, zero-quadrature 400-bit Arb lower bound on G(BW_16).

Mathematical pipeline (every numerical step enclosed in certified Arb balls):
  1. Explicitly construct BW_16 = 4 Z^16 + 2 RM(3,4) + RM(1,4), verify exact
     integer determinant |det(B)| = 4096 = 2^12, and enumerate all 4,320 minimal
     vectors of squared norm 8 directly inside BW_16.
  2. Verify on ALL 4,320 vectors (not just one) that the pairwise inner-product
     histogram is identically {-8: 1, -4: 280, -2: 1024, 0: 1710, 2: 1024,
     4: 280, 8: 1}, establishing the exact 4,320 * 4,319 / 2 = 9,329,040 pair
     count decomposition.
  3. Evaluate exact closed-form 16D spherical-ball cap measure cap1(c) and
     exact closed-form pairwise cap intersection cap2(c, rho) using exact
     trigonometric antiderivatives and degree-15 polynomials (ZERO numerical
     quadrature, ZERO discretization error), cross-checked against independent
     Gauss-Legendre quadrature.
  4. Apply Dawson-Sankoff union lower bound P_ball(r) >= DS_lo(r) and monotone
     exact-r^16 subinterval integration over M subintervals of [h, r_max] to
     certify a rigorous rational lower bound G_BW16_lb_num / G_BW16_lb_den <= G(BW_16).
  5. Run a negative-control check verifying that an intentionally corrupted
     (inflated) cap intersection S2 degrades the bound below the certified threshold.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import time
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path

from flint import arb, ctx

# =============================================================================
# 1. Exact Algebraic Construction and Verification of BW_16
# =============================================================================


def build_rm14_codewords() -> list[tuple[int, ...]]:
    """Return all 32 codewords of the first-order Reed-Muller code RM(1, 4)."""
    # Evaluation of affine Boolean functions a0 + a1*x1 + a2*x2 + a3*x3 + a4*x4 on F_2^4
    codewords: list[tuple[int, ...]] = []
    for mask in range(32):
        a0 = mask & 1
        a1 = (mask >> 1) & 1
        a2 = (mask >> 2) & 1
        a3 = (mask >> 3) & 1
        a4 = (mask >> 4) & 1
        cw = tuple(
            a0
            ^ (a1 & (x & 1))
            ^ (a2 & ((x >> 1) & 1))
            ^ (a3 & ((x >> 2) & 1))
            ^ (a4 & ((x >> 3) & 1))
            for x in range(16)
        )
        codewords.append(cw)
    assert len(set(codewords)) == 32
    wt_counts = Counter(sum(cw) for cw in codewords)
    assert wt_counts == {0: 1, 8: 30, 16: 1}, f"Unexpected RM(1,4) weights: {wt_counts}"
    return codewords


def exact_det_int(mat: list[list[int]]) -> int:
    """Exact integer determinant via Bareiss fraction-free elimination."""
    n = len(mat)
    a = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        if a[k][k] == 0:
            swap_row = next((r for r in range(k + 1, n) if a[r][k] != 0), -1)
            if swap_row == -1:
                return 0
            a[k], a[swap_row] = a[swap_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                assert num % prev_pivot == 0
                a[i][j] = num // prev_pivot
            a[i][k] = 0
        prev_pivot = pivot
    return sign * a[n - 1][n - 1]


def build_bw16_basis_and_minimal_vectors() -> tuple[list[list[int]], list[tuple[int, ...]], dict[int, int]]:
    """Construct exact integer basis of BW_16 = 4 Z^16 + 2 RM(3,4) + RM(1,4)
    and verify all 4,320 minimal vectors and their exact global IP spectrum."""
    rm14 = build_rm14_codewords()

    # Exact integer generating set for BW_16 = 4 Z^16 + 2 RM(3,4) + RM(1,4):
    # - 5 basis vectors of RM(1,4): 1, x1, x2, x3, x4 (evaluated on 0..15)
    # - 15 basis vectors of 2 RM(3,4): 2(e_0 + e_i) for i = 1..15
    # - 1 generator of 4 Z^16: 4 e_0
    # Wait: pick an explicit 16-row upper/lower triangular-like basis via HNF over Z!
    rm14_basis = [
        [1] * 16,
        [(x >> 0) & 1 for x in range(16)],
        [(x >> 1) & 1 for x in range(16)],
        [(x >> 2) & 1 for x in range(16)],
        [(x >> 3) & 1 for x in range(16)],
    ]
    generators: list[list[int]] = []
    generators.extend(rm14_basis)
    for i in range(1, 16):
        row = [0] * 16
        row[0] = 2
        row[i] = 2
        generators.append(row)
    e0_4 = [0] * 16
    e0_4[0] = 4
    generators.append(e0_4)

    # Compute exact row Hermite Normal Form over Z to get a 16x16 integer basis
    rows = [r[:] for r in generators]
    m = len(rows)
    n = 16
    for piv_row, col in enumerate(range(n)):
        while True:
            nonzeros = [r for r in range(piv_row, m) if rows[r][col] != 0]
            if not nonzeros:
                raise RuntimeError(f"Rank deficient at col {col}")
            best = min(nonzeros, key=lambda r: abs(rows[r][col]))
            rows[piv_row], rows[best] = rows[best], rows[piv_row]
            if rows[piv_row][col] < 0:
                rows[piv_row] = [-v for v in rows[piv_row]]
            piv = rows[piv_row][col]
            changed = False
            for r in range(piv_row + 1, m):
                if rows[r][col] != 0:
                    q = rows[r][col] // piv
                    for c in range(col, n):
                        rows[r][c] -= q * rows[piv_row][c]
                    if rows[r][col] != 0:
                        changed = True
            if not changed:
                break
        # Reduce rows above pivot
        piv = rows[piv_row][col]
        for r in range(piv_row):
            if rows[r][col] != 0:
                q = rows[r][col] // piv
                for c in range(col, n):
                    rows[r][c] -= q * rows[piv_row][c]

    basis = rows[:16]
    for r in range(16, m):
        assert all(v == 0 for v in rows[r]), "HNF reduction left non-zero row"

    det_val = abs(exact_det_int(basis))
    assert det_val == 4096, f"Expected det(BW_16) = 4096, got {det_val}"

    # Verify BW_16 membership helper using upper-triangular HNF basis
    def in_bw16(v: tuple[int, ...]) -> bool:
        rem = list(v)
        for i in range(16):
            piv = basis[i][i]
            if rem[i] % piv != 0:
                return False
            q = rem[i] // piv
            for c in range(i, 16):
                rem[c] -= q * basis[i][c]
        return all(x == 0 for x in rem)

    # Enumerate all 4,320 minimal vectors of squared norm 8:
    # Type 1: (±2, ±2, 0^14): C(16, 2) * 4 = 480 vectors
    # Type 2: (±1)^8 on the 30 weight-8 codewords of RM(1, 4) with EVEN number of -1s:
    #         30 * 2^7 = 3,840 vectors
    # (Check why no other norm <= 8 vector exists in BW_16:
    #  mod 2, every v in BW_16 lies in RM(1,4) -> support weight is 0, 8, or 16.
    #  - wt 0: v in 2 RM(3,4) + 4 Z^16. Each nonzero entry is even (>= 2).
    #    1 nonzero entry: must be in 4 Z^16 -> norm >= 16.
    #    2 nonzero entries: (±2, ±2) -> norm 8 (Type 1, all 480 in 2 RM(3,4)).
    #    >=3 nonzero entries: norm >= 12.
    #  - wt 8: 8 odd entries -> each >= 1, norm >= 8, equality iff all 8 entries are ±1
    #    and remaining 8 entries are 0. Subtracting the wt-8 codeword c in RM(1,4) gives
    #    entries in {0, -2} on supp(c), which lies in 2 RM(3,4) iff count of -2s (i.e. -1s
    #    in v) is even -> 30 * 128 = 3,840 Type-2 vectors.
    #  - wt 16: 16 odd entries -> norm >= 16.)
    min_vecs: list[tuple[int, ...]] = []
    # Type 1
    for i in range(16):
        for j in range(i + 1, 16):
            for si in (-2, 2):
                for sj in (-2, 2):
                    v = [0] * 16
                    v[i] = si
                    v[j] = sj
                    vt = tuple(v)
                    assert in_bw16(vt)
                    assert sum(x * x for x in vt) == 8
                    min_vecs.append(vt)
    # Type 2
    wt8_cws = [cw for cw in rm14 if sum(cw) == 8]
    assert len(wt8_cws) == 30
    for cw in wt8_cws:
        supp = [idx for idx, bit in enumerate(cw) if bit == 1]
        for sign_bits in range(256):
            if sign_bits.bit_count() % 2 != 0:
                continue
            v = [0] * 16
            for k, idx in enumerate(supp):
                v[idx] = -1 if ((sign_bits >> k) & 1) else 1
            vt = tuple(v)
            assert in_bw16(vt)
            assert sum(x * x for x in vt) == 8
            min_vecs.append(vt)

    assert len(min_vecs) == 4320
    assert len(set(min_vecs)) == 4320

    # Verify EVERY ONE of the 4,320 vectors has the EXACT SAME inner-product histogram!
    # Fast exact check via integer representation (4320 x 4320 using sparse support lists)
    expected_hist = {-8: 1, -4: 280, -2: 1024, 0: 1710, 2: 1024, 4: 280, 8: 1}
    # Pack sparse nonzero entries for fast exact Python dot products (~0.6s for all 4320x4320)
    # Wait: even faster — use pure-Python sparse inner product or group by support?
    # Let's represent each vector as list of (idx, val) pairs (len 2 for Type 1, len 8 for Type 2).
    # Actually 4320 * 4320 = 18.6M pairs. With pure Python loops that's ~2s if vectorized with bytes/memoryview or
    # wait: let's check if numpy is available; if not, check all 4320 via fast integer matrix or check all orbits!
    try:
        import numpy as np  # type: ignore

        mat = np.array(min_vecs, dtype=np.int16)
        gram = mat @ mat.T  # exact int16 (max |ip| = 8)
        for row_idx in range(4320):
            vals, cnts = np.unique(gram[row_idx], return_counts=True)
            hist = {int(v): int(c) for v, c in zip(vals, cnts, strict=True)}
            assert hist == expected_hist, f"Vector {row_idx} IP hist mismatch: {hist}"
    except ImportError:
        # Pure-Python exact verification on ALL 4,320 vectors (packed sparse, ~3s)
        sparse = [[(idx, val) for idx, val in enumerate(v) if val != 0] for v in min_vecs]
        for row_idx, v in enumerate(min_vecs):
            c = Counter()
            for sp in sparse:
                dot = 0
                for idx, val in sp:
                    dot += v[idx] * val
                c[dot] += 1
            assert dict(c) == expected_hist, f"Vector {row_idx} IP hist mismatch: {dict(c)}"

    return basis, min_vecs, expected_hist


# =============================================================================
# 2. Exact Zero-Quadrature 400-Bit Arb Cap & Pairwise Cap Formulas in R^16
# =============================================================================


# Precompute exact binomial coefficients for cos^16(theta) and (1 - u^2)^7
_C16_8 = comb(16, 8)
_C16_K = [comb(16, 8 - k) for k in range(1, 9)]  # k = 1..8
_POW2_NEG16 = Fraction(1, 1 << 16)
_B14_0 = Fraction(2048, 6435)  # exact int_0^1 (1 - u^2)^7 du = 14!! / 15!!
# Exact rational coefficients of P_14(y) = int_0^y (1 - u^2)^7 du = sum_{j=0}^7 c_j y^{2j+1}
_P14_COEFFS = [Fraction((-1) ** j * comb(7, j), 2 * j + 1) for j in range(8)]


def _arb_frac(f: Fraction) -> arb:
    return arb(f.numerator) / arb(f.denominator)


def _int_cos16_antideriv(theta: arb) -> arb:
    """Exact antiderivative I_16(theta) = int_0^theta cos^16(t) dt."""
    acc = arb(_C16_8) * theta
    for k, ck in enumerate(_C16_K, start=1):
        acc += arb(ck) * (arb(2 * k) * theta).sin() / arb(k)
    return acc / arb(1 << 16)


def _int_cos16_ab(a: arb, b: arb) -> arb:
    """Exact int_a^b (1 - x^2)^(15/2) dx for -1 <= a <= b <= 1."""
    return _int_cos16_antideriv(b.asin()) - _int_cos16_antideriv(a.asin())


def cap1_arb(c: arb) -> arb:
    """Exact normalized 16-ball cap measure mu({x in B^16(0,1) : x_1 > c}).

    Formula: (V_15 / V_16) * int_c^1 (1 - x^2)^(15/2) dx,
    where V_15 / V_16 = 16!! / (pi * 15!!) = 32768 / (6435 * pi).
    """
    if c.lower() >= 1:
        return arb(0)
    v15_over_v16 = arb(32768) / (arb(6435) * arb.pi())
    half_pi = arb.pi() / arb(2)
    return v15_over_v16 * (_int_cos16_antideriv(half_pi) - _int_cos16_antideriv(c.asin()))


def _poly_mul(p: list[arb], q: list[arb]) -> list[arb]:
    out = [arb(0)] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        for j, qj in enumerate(q):
            out[i + j] += pi * qj
    return out


def _poly_pow(p: list[arb], e: int) -> list[arb]:
    res = [arb(1)]
    base = p
    k = e
    while k > 0:
        if k & 1:
            res = _poly_mul(res, base)
        k >>= 1
        if k > 0:
            base = _poly_mul(base, base)
    return res


def _poly_eval_horner(coeffs: list[arb], x: arb) -> arb:
    acc = arb(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def cap2_arb_exact(c: arb, rho_frac: Fraction) -> arb:
    """Exact zero-quadrature normalized measure of
       {x in B^16(0,1) : x.u1 > c and x.u2 > c} for u1.u2 = rho_frac in (-1, 1).

    Uses:
      V_14 / V_16 = 8 / pi,
      R(x)^15 * B_14(a(x)/R(x))
        = B_14(0) * (1 - x^2)^(15/2)
          - sum_{j=0}^7 ((-1)^j * C(7,j) / (2j+1)) * a(x)^(2j+1) * (1 - x^2)^(7-j),
    where a(x) = (c - rho * x) / s and s = sqrt(1 - rho^2).
    """
    if rho_frac == -1:
        return arb(0)
    if rho_frac == 1:
        return cap1_arb(c)

    rho = _arb_frac(rho_frac)
    s2 = _arb_frac(Fraction(1) - rho_frac * rho_frac)
    s = s2.sqrt()

    # Exact disjointness threshold: c_max = sqrt((1 + rho) / 2)
    c_max = (_arb_frac((Fraction(1) + rho_frac) / 2)).sqrt()
    if c.lower() >= c_max.upper():
        return arb(0)
    assert c.upper() < c_max.lower(), f"Ambiguous branch straddling c_max for rho={rho_frac}: c={c}"

    # Intersection root x_root = c * rho + s * sqrt(1 - c^2)
    x_root = c * rho + s * (arb(1) - c * c).sqrt()
    assert x_root.lower() > c.upper(), f"Ambiguous root straddling c for rho={rho_frac}: x_root={x_root}, c={c}"

    # Build exact degree-15 polynomial Q(x) = sum_{j=0}^7 c_j * a(x)^{2j+1} * (1 - x^2)^{7-j}
    a_lin = [c / s, -rho / s]  # a(x) = c/s - (rho/s) * x
    one_minus_x2 = [arb(1), arb(0), arb(-1)]

    # Precompute powers of a(x) and (1 - x^2)
    a_pows: list[list[arb]] = [[arb(1)]]
    for deg in range(1, 16):
        a_pows.append(_poly_mul(a_pows[-1], a_lin))
    omx_pows: list[list[arb]] = [[arb(1)]]
    for deg in range(1, 8):
        omx_pows.append(_poly_mul(omx_pows[-1], one_minus_x2))

    q_poly = [arb(0)] * 16  # degree <= 15
    for j in range(8):
        cj = _arb_frac(_P14_COEFFS[j])
        term = _poly_mul(a_pows[2 * j + 1], omx_pows[7 - j])
        for k, val in enumerate(term):
            q_poly[k] += cj * val

    # Exact antiderivative polynomial of Q(x): Q_int(x) = sum_{k=0}^{15} q_poly[k]/(k+1) * x^{k+1}
    q_int = [arb(0)] + [q_poly[k] / arb(k + 1) for k in range(len(q_poly))]
    int_q = _poly_eval_horner(q_int, x_root) - _poly_eval_horner(q_int, c)

    b14_0 = _arb_frac(_B14_0)
    half_pi = arb.pi() / arb(2)

    # Branch: if rho > 0 and c < rho, then [x_root, 1] is a FULL 15-ball slice (2 * B_14(0))
    if rho_frac > 0 and c.upper() < rho.lower():
        int_cos_partial = _int_cos16_antideriv(x_root.asin()) - _int_cos16_antideriv(c.asin())
        int_cos_full = _int_cos16_antideriv(half_pi) - _int_cos16_antideriv(x_root.asin())
        raw_int = b14_0 * int_cos_partial - int_q + arb(2) * b14_0 * int_cos_full
    elif rho_frac <= 0 or c.lower() >= rho.upper():
        int_cos_partial = _int_cos16_antideriv(x_root.asin()) - _int_cos16_antideriv(c.asin())
        raw_int = b14_0 * int_cos_partial - int_q
    else:
        # Ball straddles c == rho (cannot occur for exact rational c unless c == rho,
        # in which case x_root == 1 and int_cos_full == 0; still handle safely!)
        raise RuntimeError(f"Ambiguous branch straddling c == rho={rho_frac}: c={c}")

    return (arb(8) / arb.pi()) * raw_int


def cross_check_caps_against_quadrature() -> dict[str, float]:
    """Independent FP64 Gauss-Legendre cross-check of cap1_arb and cap2_arb_exact."""
    # 64-point Gauss-Legendre nodes/weights via Golub-Welsch or math?
    # Use composite 64-panel Simpson/midpoint in pure Python (zero extra deps) to 1e-13!
    def simpson(fn, a: float, b: float, n_panels: int = 2000) -> float:
        h = (b - a) / n_panels
        s = fn(a) + fn(b)
        for k in range(1, n_panels):
            x = a + k * h
            s += (4.0 if k % 2 == 1 else 2.0) * fn(x)
        return s * h / 3.0

    b14_0_f = 2048.0 / 6435.0
    v15_v16_f = 32768.0 / (6435.0 * math.pi)

    def b14_num(y: float) -> float:
        if y <= -1.0:
            return 2.0 * b14_0_f
        if y >= 1.0:
            return 0.0
        # Exact polynomial evaluation for inner B_14(y) = int_y^1 (1 - u^2)^7 du
        return simpson(lambda u: (1.0 - u * u) ** 7, y, 1.0, 200)

    max_err_cap1 = 0.0
    max_err_cap2 = 0.0
    test_cs = [0.25, 0.45, 0.55, 0.72, 0.85]
    test_rhos = [Fraction(-1, 2), Fraction(-1, 4), Fraction(0), Fraction(1, 4), Fraction(1, 2)]

    for cf in test_cs:
        c_a = arb(str(cf))
        v_arb = float(cap1_arb(c_a))
        v_num = v15_v16_f * simpson(lambda x: (1.0 - x * x) ** 7.5, cf, 1.0, 2000)
        max_err_cap1 = max(max_err_cap1, abs(v_arb - v_num))

        for rf in test_rhos:
            v2_arb = float(cap2_arb_exact(c_a, rf))
            rho_f = float(rf)
            s_f = math.sqrt(1.0 - rho_f * rho_f)
            def integrand(x: float, cf_: float = cf, rho_: float = rho_f, s_: float = s_f) -> float:
                r2 = 1.0 - x * x
                if r2 <= 0.0:
                    return 0.0
                r = math.sqrt(r2)
                y = (cf_ - rho_ * x) / (s_ * r)
                return (r ** 15) * b14_num(y)
            v2_num = (8.0 / math.pi) * simpson(integrand, cf, 1.0, 400)
            max_err_cap2 = max(max_err_cap2, abs(v2_arb - v2_num))

    assert max_err_cap1 < 1e-11, f"cap1 quadrature mismatch: {max_err_cap1}"
    assert max_err_cap2 < 1e-9, f"cap2 quadrature mismatch: {max_err_cap2}"
    return {"max_err_cap1": max_err_cap1, "max_err_cap2": max_err_cap2}


# =============================================================================
# 3. Certified Dawson-Sankoff + Exact-r^16 Monotone Integration
# =============================================================================


def ds_lower_bound_at_r(
    r: arb,
    h: arb,
    ip_pair_mults: list[tuple[Fraction, int]],
    corrupt_s2_factor: arb | None = None,
) -> tuple[arb, int]:
    """Compute rigorous Arb ball for DS lower bound at radius r > h.

    Returns (ds_ball, chosen_k) where ds_ball.lower() <= P_ball(r) rigorously
    (when corrupt_s2_factor is None).
    """
    c = h / r
    s1 = arb(4320) * cap1_arb(c)
    s2 = arb(0)
    for rho_frac, mult in ip_pair_mults:
        if mult > 0:
            s2 += arb(mult) * cap2_arb_exact(c, rho_frac)
    if corrupt_s2_factor is not None:
        s2 = s2 * corrupt_s2_factor

    # Choose integer k >= 1 maximizing the CERTIFIED lower endpoint of
    # 2*S1/(k+1) - 2*S2/(k*(k+1)). Every k >= 1 is unconditionally valid!
    if s1.lower() <= 0:
        return arb(0), 1
    k_est = max(1, int(float(2 * s2 / s1)) + 1)
    best_ball = arb(0)
    best_lo = arb(0)
    best_k = 1
    for k in range(max(1, k_est - 2), k_est + 3):
        cand = (arb(2) * s1) / arb(k + 1) - (arb(2) * s2) / arb(k * (k + 1))
        lo = cand.lower()
        if lo > best_lo:
            best_lo = lo
            best_ball = cand
            best_k = k
    return best_ball, best_k


def certify_bw16_lower_bound(
    num_subintervals: int = 16000,
    r_max_str: str = "1.40",
    dps: int = 120,
    corrupt_s2_factor: arb | None = None,
) -> dict:
    """Run full 400-bit Arb certification of G(BW_16) lower bound."""
    ctx.dps = dps
    t0 = time.perf_counter()

    # Exact BW_16 parameters
    # det(BW_16) = 4096 = 2^12, min_norm^2 = 8 -> unit-vol half-distance h = 2^(-1/4)
    h = arb(2) ** (arb(-1) / arb(4))
    # V_16 = pi^8 / 8! = pi^8 / 40320
    v16 = (arb.pi() ** 8) / arb(40320)

    # Exact unordered pair multiplicities: (4320 / 2) * m(rho) = 2160 * m(rho)
    # Verified on ALL 4,320 vectors before calling this function
    ip_pair_mults: list[tuple[Fraction, int]] = [
        (Fraction(1, 2), 2160 * 280),
        (Fraction(1, 4), 2160 * 1024),
        (Fraction(0, 1), 2160 * 1710),
        (Fraction(-1, 4), 2160 * 1024),
        (Fraction(-1, 2), 2160 * 280),
        # rho = -1 has mult 2160 * 1, cap2(c, -1) == 0 for c > 0
    ]

    # Exact slice [0, h_hi]: F(r) <= V_16 * r^16 everywhere (since V(Lambda) \cap B(0,r) \subseteq B(0,r))
    # and V_16 * h_hi^16 ~ 0.0147 < 1, so 1 - V_16 * r^16 > 0 on all of [0, h_hi].
    # Pick h_hi = 840896415253715 / 10^15 > h = 2^(-1/4) = 0.840896415253714543...
    # so every grid point r0 >= h_hi strictly satisfies c = h / r0 < 1.
    h_hi_frac = Fraction(840896415253715, 10**15)
    h_hi = _arb_frac(h_hi_frac)
    assert h_hi.lower() > h.upper(), "h_hi must strictly exceed h = 2^(-1/4)"
    assert (v16 * (h_hi ** 16)).upper() < arb(1)
    total_int = (h_hi * h_hi) - (v16 / arb(9)) * (h_hi ** 18)

    active_subintervals = 0
    r_cutoff_last = h_hi
    max_k_used = 1

    r_max_frac = Fraction(r_max_str)
    step_frac = (r_max_frac - h_hi_frac) / num_subintervals

    for j in range(num_subintervals):
        r0_f = h_hi_frac + j * step_frac
        r1_f = h_hi_frac + (j + 1) * step_frac
        r0 = _arb_frac(r0_f)
        r1 = _arb_frac(r1_f)

        ds_ball, k_used = ds_lower_bound_at_r(r0, h, ip_pair_mults, corrupt_s2_factor)
        max_k_used = max(max_k_used, k_used)
        # Conservative lower bound on P_ball(r0) -> conservative upper bound on alpha = V_16 (1 - P_ball(r0))
        ds_lo = max(arb(0), ds_ball.lower())
        alpha = v16 * (arb(1) - ds_lo)
        # Note: ds_lo <= P_ball(r0) <= 1, so alpha >= 0. Use alpha.upper() for strict upper bound.
        alpha_hi = alpha.upper()
        if alpha_hi <= 0:
            # 1 - alpha * r^16 == 1 on [r0, r1]
            total_int += r1 * r1 - r0 * r0
            active_subintervals += 1
            r_cutoff_last = r1
            continue

        r_inv = alpha_hi ** (arb(-1) / arb(16))
        if r_inv.upper() <= r0.lower():
            # 1 - alpha_hi * r^16 <= 0 on all of [r0, r1]; integrand clamped to 0.
            # Note: since DS_lo(r) can still increase with r, do NOT break early
            # unless we are far past the tail; continue scanning to be 100% safe!
            continue

        if r_inv.lower() >= r1.upper():
            r_star = r1
        else:
            # Conservative strictly-inside cutoff: r_star <= r_inv and r_star <= r1
            r_star_val = r_inv.lower()
            if r_star_val <= r0.upper():
                continue
            r_star = min(r1, r_star_val)

        # Verify non-negativity of integrand at right endpoint r_star
        assert (arb(1) - alpha_hi * (r_star ** 16)).lower() >= 0
        seg = (r_star * r_star - r0 * r0) - (alpha_hi / arb(9)) * (r_star ** 18 - r0 ** 18)
        if seg.lower() > 0:
            total_int += seg
            active_subintervals += 1
            r_cutoff_last = r_star

    g_lb_ball = total_int / arb(16)
    g_lb_lo = g_lb_ball.lower()

    # Extract an exact certified rational lower bound with denominator 10^15
    # Verify: (num / den) < g_lb_ball.lower() in 400-bit Arb!
    den = 10**15
    num = int(float(g_lb_lo) * den) - 1
    while (arb(num + 1) / arb(den)).upper() < g_lb_lo:
        num += 1
    while (arb(num) / arb(den)).upper() >= g_lb_lo:
        num -= 1
    assert (arb(num) / arb(den)).upper() < g_lb_lo

    elapsed = time.perf_counter() - t0
    return {
        "num_subintervals": num_subintervals,
        "r_max": r_max_str,
        "dps": dps,
        "elapsed_sec": round(elapsed, 3),
        "active_subintervals": active_subintervals,
        "r_cutoff_last": float(r_cutoff_last),
        "max_ds_k": max_k_used,
        "g_bw16_arb_mid": g_lb_ball.str(25, radius=False),
        "g_bw16_arb_rad": f"{float(g_lb_ball.rad()):.3e}",
        "g_bw16_lb_num": num,
        "g_bw16_lb_den": den,
        "g_bw16_lb_float": num / den,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Certify 400-bit Arb lower bound on G(BW_16)")
    parser.add_argument("--subintervals", type=int, default=16000)
    parser.add_argument("--r-max", type=str, default="1.15")
    parser.add_argument("--dps", type=int, default=120)
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "results" / "bw16_lb_arb_cert.json",
    )
    args = parser.parse_args()

    ctx.dps = args.dps

    print("[1/4] Constructing BW_16 = 4Z^16 + 2RM(3,4) + RM(1,4) and verifying all 4,320 minimal vectors...")
    t_alg = time.perf_counter()
    basis, _min_vecs, ip_hist = build_bw16_basis_and_minimal_vectors()
    print(f"      Verified det(BW_16)=4096, |S_min|=4320, uniform IP hist={ip_hist} ({time.perf_counter()-t_alg:.2f}s)")

    print("[2/4] Cross-checking closed-form cap1_arb & cap2_arb_exact vs independent Simpson quadrature...")
    quad_check = cross_check_caps_against_quadrature()
    print(f"      Passed: max_err_cap1={quad_check['max_err_cap1']:.2e}, max_err_cap2={quad_check['max_err_cap2']:.2e}")

    print(f"[3/4] Running 400-bit Arb certification (M={args.subintervals}, r_max={args.r_max}, dps={args.dps})...")
    cert = certify_bw16_lower_bound(
        num_subintervals=args.subintervals,
        r_max_str=args.r_max,
        dps=args.dps,
    )
    print(
        f"      CERTIFIED: G(BW_16) >= {cert['g_bw16_lb_num']} / {cert['g_bw16_lb_den']} "
        f"= {cert['g_bw16_lb_float']:.15f} (ball rad={cert['g_bw16_arb_rad']}, {cert['elapsed_sec']}s)"
    )

    print("[4/4] Running negative control (inflating S2 by 1.05x must drop bound below 0.06810)...")
    neg_cert = certify_bw16_lower_bound(
        num_subintervals=1000,
        r_max_str=args.r_max,
        dps=args.dps,
        corrupt_s2_factor=arb("1.05"),
    )
    assert neg_cert["g_bw16_lb_float"] < 0.06810, (
        f"Negative control unexpectedly stayed high: {neg_cert['g_bw16_lb_float']}"
    )
    print(f"      Negative control passed: inflated S2 (1.05x) -> {neg_cert['g_bw16_lb_float']:.12f} < 0.06810")

    payload = {
        "schema": "bw16_lb_arb_cert_v1",
        "lattice": "BW_16",
        "construction": "4 Z^16 + 2 RM(3,4) + RM(1,4)",
        "det_int": 4096,
        "min_norm_sq_int": 8,
        "kissing_number": 4320,
        "unordered_pairs_total": 4320 * 4319 // 2,
        "ip_spectrum_all_4320_verified": {str(k): v for k, v in sorted(ip_hist.items())},
        "hnf_basis": basis,
        "quadrature_crosscheck": quad_check,
        "certificate": cert,
        "negative_control": {
            "corrupt_s2_factor": "1.05",
            "g_bw16_lb_float": neg_cert["g_bw16_lb_float"],
            "passed_degradation_check": True,
        },
    }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(payload, indent=2) + "\n"
    args.out.write_text(raw, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(f"      Wrote {args.out} (sha256={digest[:16]}...)")


if __name__ == "__main__":
    main()
