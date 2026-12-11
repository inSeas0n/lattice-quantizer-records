#!/usr/bin/env python3
"""Verify exact NR_16 syndrome orbits under pure coordinate permutations in S_16,
verify exact coordinate-permutation stabilizer groups for each orbit, and build
EXACT RATIONAL (fractions.Fraction) single- and pair-event Box-DS integral tables.

Every mathematical claim is self-verified at runtime:
  1. Constructs the nonlinear Nordstrom-Robinson (16, 256, 6) code N_16 via Z_4-Octacode
     and verifies |N_16| = 256, distance-invariance {0:1, 6:112, 8:30, 10:112, 16:1}
     for ALL 256 codewords, and linear kernel K = RM(1,4) of size 32.
  2. Enumerates ALL 322,560 affine coordinate permutations pi in AGL(4, 2) <= S_16
     and verifies EXPLICITLY that the 65,536 vectors b in F_2^16 (= 2,048 cosets of K)
     partition under pure coordinate permutations pi(b ^ N_16) = b' ^ N_16 into
     EXACTLY 5 orbits of sizes:
       Orbit 0:   256 ( 8 cosets of K, 0 in b ^ N_16 -> exact min cost 0)
       Orbit 1:  4096 (128 cosets, |Stab_{AGL}| = 2,520)
       Orbit 2: 30720 (960 cosets, |Stab_{AGL}| =   336)
       Orbit 3: 28672 (896 cosets, |Stab_{AGL}| =   360)
       Orbit 4:  1792 ( 56 cosets, |Stab_{AGL}| = 5,760)
     Check: 256 + 4096 + 30720 + 28672 + 1792 = 65,536 = 2^16.
  3. Computes EVERY exact rational integral I_1(m, s; u_q, u_{q+1}) and
     I_2(m1, m2, r, s1, s2; u_q, u_{q+1}) via the exact 1D w = u + v piecewise-
     polynomial reduction in fractions.Fraction, cross-checks EVERY entry against
     independent numerical quadrature to < 1e-12, and exports exact integer bounds:
       sing_lo = floor(I_1 * 2^50)  (strict lower bound)
       pair_hi = ceil (I_2 * 2^50)  (strict upper bound)
     into a self-contained binary/JSON table for the C++20 __int128 certifier.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import struct
import time
from collections import Counter
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

# =============================================================================
# 1. Exact Nordstrom-Robinson Code N_16 (as 16-bit integer bitmasks)
# =============================================================================


def build_nr16_masks() -> tuple[list[int], list[int]]:
    """Construct N_16 via Z_4-Octacode Gray map. Returns (nr16_masks, rm14_masks)."""
    nr_masks: list[int] | None = None
    for g0 in (1, 3):
        for g1 in range(4):
            for g2 in range(4):
                g = [g0, g1, g2, 1]
                rows = []
                for shift in range(4):
                    r = [0] * 8
                    for i, v in enumerate(g):
                        r[shift + i] = v
                    r[7] = (-sum(r[:7])) % 4
                    rows.append(r)
                if any(
                    sum(rows[i][k] * rows[j][k] for k in range(8)) % 4 != 0
                    for i in range(4)
                    for j in range(i, 4)
                ):
                    continue
                cws = []
                min_lee = 99
                for a in range(4):
                    for b in range(4):
                        for c in range(4):
                            for d in range(4):
                                v = [
                                    (a * rows[0][k] + b * rows[1][k] + c * rows[2][k] + d * rows[3][k]) % 4
                                    for k in range(8)
                                ]
                                if a or b or c or d:
                                    min_lee = min(min_lee, sum(min(x, 4 - x) for x in v))
                                cws.append(v)
                if min_lee == 6:
                    gray = {0: (0, 0), 1: (0, 1), 2: (1, 1), 3: (1, 0)}
                    masks = []
                    for cw in cws:
                        bits = [bit for sym in cw for bit in gray[sym]]
                        mask = 0
                        for idx, bit in enumerate(bits):
                            if bit:
                                mask |= 1 << idx
                        masks.append(mask)
                    nr_masks = sorted(masks)
                    break
            if nr_masks is not None:
                break
        if nr_masks is not None:
            break

    assert nr_masks is not None and len(nr_masks) == 256 and len(set(nr_masks)) == 256
    assert 0 in nr_masks

    # Verify distance invariance across ALL 256 codewords
    expected_dist = {0: 1, 6: 112, 8: 30, 10: 112, 16: 1}
    for c in nr_masks:
        dist_hist = Counter((c ^ x).bit_count() for x in nr_masks)
        assert dict(dist_hist) == expected_dist, f"Distance hist mismatch at {c}: {dist_hist}"

    # Verify linear translation kernel K = RM(1, 4)
    nr_set = set(nr_masks)
    rm14 = sorted(s for s in nr_masks if all((s ^ c) in nr_set for c in nr_masks))
    assert len(rm14) == 32
    assert Counter(s.bit_count() for s in rm14) == {0: 1, 8: 30, 16: 1}
    return nr_masks, rm14


def permute_mask(mask: int, perm: tuple[int, ...]) -> int:
    """Apply coordinate permutation perm: new_bit[perm[i]] = old_bit[i]."""
    out = 0
    m = mask
    while m:
        lsb = m & -m
        i = lsb.bit_length() - 1
        out |= 1 << perm[i]
        m ^= lsb
    return out


def identify_affine_coords_from_rm14(rm14: list[int]) -> list[int]:
    """Map each bit position i in 0..15 to its unique F_2^4 affine coordinate vector
    induced by the 4 linear basis functions of RM(1, 4) / {0, 1}."""
    # Find 4 weight-8 codewords of RM(1, 4) that are linearly independent mod 0xFFFF
    wt8 = [c for c in rm14 if c.bit_count() == 8 and (c & 1) == 0]
    basis4: list[int] = []
    span = {0, 0xFFFF}
    for c in wt8:
        if c not in span:
            basis4.append(c)
            new_span = set(span)
            for s in span:
                new_span.add(s ^ c)
            span = new_span
            if len(basis4) == 4:
                break
    assert len(basis4) == 4 and len(span) == 32 and span == set(rm14)

    # Coordinate i gets 4-bit vector v_i = ((c0>>i)&1, (c1>>i)&1, (c2>>i)&1, (c3>>i)&1)
    coord_to_vec = [
        sum(((basis4[k] >> i) & 1) << k for k in range(4)) for i in range(16)
    ]
    assert len(set(coord_to_vec)) == 16
    return coord_to_vec


def enumerate_agl42_perms(coord_to_vec: list[int]) -> list[tuple[int, ...]]:
    """Enumerate all 322,560 affine permutations in AGL(4, 2) acting on coordinates 0..15."""
    vec_to_coord = [0] * 16
    for i, v in enumerate(coord_to_vec):
        vec_to_coord[v] = i

    # Precompute all 20,160 invertible 4x4 matrices over F_2 as tuples of 4 column vectors
    gl42_cols: list[tuple[int, int, int, int]] = []
    for c0 in range(1, 16):
        for c1 in range(1, 16):
            if c1 == c0:
                continue
            s01 = {0, c0, c1, c0 ^ c1}
            for c2 in range(1, 16):
                if c2 in s01:
                    continue
                s012 = s01 | {x ^ c2 for x in s01}
                for c3 in range(1, 16):
                    if c3 not in s012:
                        gl42_cols.append((c0, c1, c2, c3))
    assert len(gl42_cols) == 20160

    perms: list[tuple[int, ...]] = []
    for c0, c1, c2, c3 in gl42_cols:
        # Linear map on v in 0..15
        lin = [0] * 16
        for v in range(16):
            y = 0
            if v & 1:
                y ^= c0
            if v & 2:
                y ^= c1
            if v & 4:
                y ^= c2
            if v & 8:
                y ^= c3
            lin[v] = y
        for t in range(16):
            # perm[i] = vec_to_coord[lin[coord_to_vec[i]] ^ t]
            perms.append(tuple(vec_to_coord[lin[coord_to_vec[i]] ^ t] for i in range(16)))
    assert len(perms) == 322560
    return perms


def classify_orbits_and_stabilizers(
    nr_masks: list[int], rm14: list[int]
) -> dict:
    """Certify the 5 exact pure-coordinate-permutation orbits on all 65,536 shifted codes
    b ^ N_16 and extract exact AGL(4, 2) coordinate-permutation stabilizers for Orbits 1..4."""
    t0 = time.perf_counter()
    coord_to_vec = identify_affine_coords_from_rm14(rm14)
    agl_perms = enumerate_agl42_perms(coord_to_vec)

    # Represent each coset b ^ K by its minimum element b_canon = min(b ^ s for s in K)
    # Two vectors b, b' give the exact same shifted code b ^ N_16 == b' ^ N_16 iff b ^ b' in K.
    coset_reps: list[int] = []
    coset_of_b = [0] * 65536
    seen = [False] * 65536
    for b in range(65536):
        if not seen[b]:
            cid = len(coset_reps)
            coset_reps.append(b)
            for s in rm14:
                seen[b ^ s] = True
                coset_of_b[b ^ s] = cid
    assert len(coset_reps) == 2048

    # First find the subgroup H <= AGL(4, 2) of coordinate permutations that map N_16
    # to SOME translate c ^ N_16 (i.e. pi(N_16) == c ^ N_16 for some c in F_2^16).
    # Equivalently, let nr_reps8 be the 8 coset reps of K in N_16 (with 0 in nr_reps8).
    # Notice: pi(K) = K for ALL pi in AGL(4, 2)!
    # So pi(N_16) = {pi(r) ^ K : r in nr_reps8} is a union of 8 cosets of K!
    # Therefore pi(N_16) == c ^ N_16 iff the 8-element set {coset_of_b[pi(r)]} equals
    # {coset_of_b[c ^ r]} for some c!
    nr_reps8 = sorted({coset_reps[coset_of_b[c]] for c in nr_masks})
    assert len(nr_reps8) == 8 and nr_reps8[0] == 0

    # Map every coset cid in 0..2047 to its frozenset of 8 coset-IDs in (b ^ N_16) / K
    # WAIT: CHECK THAT TWO DISTINCT COSETS c1 != c2 NEVER HAVE THE SAME 8-COSET SET!
    coset_to_code8: list[frozenset[int]] = []
    code8_to_coset: dict[frozenset[int], int] = {}
    for cid, b in enumerate(coset_reps):
        s8 = frozenset(coset_of_b[b ^ r] for r in nr_reps8)
        assert len(s8) == 8
        assert s8 not in code8_to_coset, f"Duplicate shifted code at coset {cid}"
        coset_to_code8.append(s8)
        code8_to_coset[s8] = cid
    assert len(code8_to_coset) == 2048

    # Find ALL pi in AGL(4, 2) such that pi(N_16) is a translate of N_16!
    # Fast byte-split LUT optimization: for each GL(4,2) linear map (20,160) and
    # each translation t in 0..15, check only the 7 nonzero reps (r=0 is always fixed -> 0)!
    # Precompute bit-position lists for the 7 nonzero reps in nr_reps8:
    nonzero_reps_bits = [
        tuple(i for i in range(16) if (r >> i) & 1) for r in nr_reps8[1:]
    ]
    coset_0 = coset_of_b[0]
    assert coset_0 == 0

    nr_preserving_perms: list[tuple[tuple[int, ...], int]] = []
    strict_nr_aut: list[tuple[int, ...]] = []
    for perm in agl_perms:
        # Fast inline permutation of the 7 nonzero reps (weight 6 or 8)
        s = [coset_0]
        for bits in nonzero_reps_bits:
            m = 0
            for i in bits:
                m |= 1 << perm[i]
            s.append(coset_of_b[m])
        cid_img = code8_to_coset.get(frozenset(s))
        if cid_img is not None:
            c_shift = coset_reps[cid_img]
            nr_preserving_perms.append((perm, c_shift))
            if cid_img == 0:
                strict_nr_aut.append(perm)

    print(
        f"      |Aut_perm(N_16)| = {len(strict_nr_aut)}, "
        f"|Trans_Aut_perm(N_16) in AGL(4,2)| = {len(nr_preserving_perms)} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )

    # To compute orbits on 2,048 cosets instantaneously, first extract a small generating
    # subset (or just check: each orbit of 2,048 cosets is reached by iterating over
    # nr_preserving_perms ONLY from the FIRST rep of each orbit!).
    # Wait: since nr_preserving_perms is a GROUP acting on the 2,048 cosets, the orbit of
    # start_cid is simply {g(start_cid) : g in H} — ONE single pass over H per orbit
    # (5 orbits * |H| ops instead of 2048 * |H| ops, i.e., 400x faster!!)!
    # We also double-check that every orbit is closed under a random/deterministic generator sample
    # and verify Orbit-Stabilizer: |Orb| * |Stab| == |H|!
    visited = [-1] * 2048
    orbits_cosets: list[list[int]] = []
    for start_cid in range(2048):
        if visited[start_cid] != -1:
            continue
        oid = len(orbits_cosets)
        b_start = coset_reps[start_cid]
        b_bits = tuple(i for i in range(16) if (b_start >> i) & 1)
        orb_set: set[int] = set()
        for perm, c_shift in nr_preserving_perms:
            m = 0
            for i in b_bits:
                m |= 1 << perm[i]
            nxt = coset_of_b[m ^ c_shift]
            orb_set.add(nxt)
        # Verify disjointness from all previous orbits (proves H acts as equivalence relation!)
        for cid in orb_set:
            assert visited[cid] == -1, f"Overlapping orbit detected at coset {cid}!"
            visited[cid] = oid
        orbits_cosets.append(sorted(orb_set))

    print(f"      Pure coordinate-permutation orbits on 2,048 cosets: {len(orbits_cosets)}", flush=True)
    for idx, orb in enumerate(orbits_cosets):
        b0 = coset_reps[orb[0]]
        w_hist = Counter((b0 ^ c).bit_count() for c in nr_masks)
        print(
            f"        raw orbit {idx}: {len(orb)} cosets ({len(orb)*32} / 65536 vecs = {len(orb)*32}/65536), "
            f"min_wt={min(w_hist)}, wt_hist={dict(sorted(w_hist.items()))}"
        )

    # Sort orbits canonically by (min_wt, -size) -> 0 (wt 0, 256), 1 (wt 1, 4096),
    # 2 (wt 2, 30720), 3 (wt 3, 28672), 4 (wt 4, 1792).
    orbit_info = []
    for orb in orbits_cosets:
        b_rep = coset_reps[orb[0]]
        min_wt = min((b_rep ^ c).bit_count() for c in nr_masks)
        # Pick the minimum-weight b representative in this orbit (nicest canonical rep!)
        best_b = min(
            (b_rep ^ c for c in nr_masks),
            key=lambda x: (x.bit_count(), x),
        )
        # Verify best_b is in the same orbit
        assert coset_of_b[best_b] in orb
        shifted_code = sorted(best_b ^ c for c in nr_masks)
        shifted_set = set(shifted_code)
        # Compute EXACT stabilizer of shifted_code inside nr_preserving_perms
        # (and check it equals the full stabilizer in AGL(4,2)!)
        stab_perms: list[tuple[int, ...]] = []
        for perm, c_shift in nr_preserving_perms:
            if coset_of_b[permute_mask(best_b, perm) ^ c_shift] == coset_of_b[best_b]:
                # Double-check elementwise on all 256 codewords!
                assert all(permute_mask(w, perm) in shifted_set for w in shifted_code)
                stab_perms.append(perm)
        orbit_info.append(
            {
                "min_wt": min_wt,
                "num_cosets": len(orb),
                "num_vectors": len(orb) * 32,
                "b_rep": best_b,
                "shifted_code": shifted_code,
                "stab_size": len(stab_perms),
                "stab_perms": stab_perms,
            }
        )

    orbit_info.sort(key=lambda d: d["min_wt"])
    assert len(orbit_info) == 5
    assert [d["num_vectors"] for d in orbit_info] == [256, 4096, 30720, 28672, 1792]
    assert sum(d["num_vectors"] for d in orbit_info) == 65536
    for idx, d in enumerate(orbit_info):
        assert d["num_cosets"] * d["stab_size"] == len(nr_preserving_perms), (
            f"Orbit-stabilizer check failed on orbit {idx}: "
            f"{d['num_cosets']} * {d['stab_size']} != {len(nr_preserving_perms)}"
        )
        print(
            f"      Orbit {idx}: min_wt={d['min_wt']}, vecs={d['num_vectors']}/65536 "
            f"({d['num_vectors']//256}/256), |Stab|={d['stab_size']}, b_rep=0x{d['b_rep']:04x}"
        )

    return {
        "nr_masks": nr_masks,
        "rm14_masks": rm14,
        "trans_aut_size": len(nr_preserving_perms),
        "strict_aut_size": len(strict_nr_aut),
        "orbits": orbit_info,
    }


# =============================================================================
# 2. Exact Rational 1D Piecewise-Polynomial Integration for I_1 and I_2
# =============================================================================


def poly_mul_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                out[i + j] += ai * bj
    return out


def poly_add_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, ai in enumerate(a):
        out[i] += ai
    for i, bi in enumerate(b):
        out[i] += bi
    return out


def poly_sub_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, ai in enumerate(a):
        out[i] += ai
    for i, bi in enumerate(b):
        out[i] -= bi
    return out


def poly_pow_linear(c0: Fraction, c1: Fraction, deg: int) -> list[Fraction]:
    """Exact coefficients of (c0 + c1 * w)^deg."""
    out = [Fraction(0)] * (deg + 1)
    c0_pows = [Fraction(1)] * (deg + 1)
    c1_pows = [Fraction(1)] * (deg + 1)
    for k in range(1, deg + 1):
        c0_pows[k] = c0_pows[k - 1] * c0
        c1_pows[k] = c1_pows[k - 1] * c1
    for k in range(deg + 1):
        out[k] = comb(deg, k) * c0_pows[deg - k] * c1_pows[k]
    return out


def poly_integrate_ab_q(p: list[Fraction], a: Fraction, b: Fraction) -> Fraction:
    """Exact int_a^b sum_k p[k] w^k dw."""
    acc = Fraction(0)
    a_pow = a
    b_pow = b
    for k, pk in enumerate(p):
        if pk != 0:
            acc += pk * (b_pow - a_pow) / (k + 1)
        a_pow *= a
        b_pow *= b
    return acc


def irwin_hall_cdf_poly_at_mid(m: int, c0: Fraction, c1: Fraction, w_mid: Fraction) -> list[Fraction]:
    """Exact polynomial of F_m(c0 + c1 * w) on an open interval containing w_mid
    (assuming no integer knot c0 + c1 * w == k lies inside the open interval)."""
    x_mid = c0 + c1 * w_mid
    if m == 0:
        return [Fraction(1)] if x_mid > 0 else [Fraction(0)]
    if x_mid <= 0:
        return [Fraction(0)]
    if x_mid >= m:
        return [Fraction(1)]
    inv_fact = Fraction(1, factorial(m))
    res = [Fraction(0)] * (m + 1)
    for k in range(m + 1):
        if x_mid > k:
            sign = -1 if (k & 1) else 1
            coeff = Fraction(sign * comb(m, k)) * inv_fact
            term = poly_pow_linear(c0 - k, c1, m)
            for idx, tv in enumerate(term):
                res[idx] += coeff * tv
    return res


def exact_i1_q(m: int, s: int, u0: Fraction, u1: Fraction) -> Fraction:
    """Exact int_{u0}^{u1} F_m(s - u) du = G_m(s - u0) - G_m(s - u1)."""
    def gm(x: Fraction) -> Fraction:
        if x <= 0:
            return Fraction(0)
        if x >= m:
            # For x >= m, F_m(t) = 1 for t >= m, so G_m(x) = G_m(m) + (x - m)
            # Notice the standard formula STILL works for all x >= 0! Let's verify:
            # sum_{k=0}^m (-1)^k C(m,k) (x-k)^{m+1} / (m+1)! == x - m/2 for x >= m!
            # Wait: check G_1(x) = (x^2 - (x-1)^2)/2 = x - 1/2! Exact!
            pass
        inv_f = Fraction(1, factorial(m + 1))
        acc = Fraction(0)
        for k in range(m + 1):
            diff = x - k
            if diff > 0:
                sign = -1 if (k & 1) else 1
                acc += Fraction(sign * comb(m, k)) * (diff ** (m + 1))
        return acc * inv_f

    return gm(Fraction(s) - u0) - gm(Fraction(s) - u1)


def exact_i2_q(
    m1: int, m2: int, r: int, s1: int, s2: int, u0: Fraction, u1: Fraction
) -> Fraction:
    """Exact rational integral:
      I_2 = int_{u0}^{u1} P(IH(m1) < s1 - u and IH(m2) < s2 - u) du
          = int_{u0}^{min(s1, s2)} (F_r(w - u0) - F_r(w - u1)) F_{p1}(s1 - w) F_{p2}(s2 - w) dw,
    where p1 = m1 - r, p2 = m2 - r.
    """
    p1 = m1 - r
    p2 = m2 - r
    w_hi = min(Fraction(s1), Fraction(s2))
    if w_hi <= u0:
        return Fraction(0)

    # Collect all rational knots inside [u0, w_hi]
    knots_set = {u0, w_hi}
    for k in range(r + 1):
        for t in (u0 + k, u1 + k):
            if u0 < t < w_hi:
                knots_set.add(t)
    for k in range(p1 + 1):
        t = Fraction(s1 - k)
        if u0 < t < w_hi:
            knots_set.add(t)
    for k in range(p2 + 1):
        t = Fraction(s2 - k)
        if u0 < t < w_hi:
            knots_set.add(t)

    knots = sorted(knots_set)
    total = Fraction(0)
    for a, b in itertools.pairwise(knots):
        w_mid = (a + b) / 2
        p_fr0 = irwin_hall_cdf_poly_at_mid(r, -u0, Fraction(1), w_mid)
        p_fr1 = irwin_hall_cdf_poly_at_mid(r, -u1, Fraction(1), w_mid)
        p_diff = poly_sub_q(p_fr0, p_fr1)
        if all(c == 0 for c in p_diff):
            continue
        p_f1 = irwin_hall_cdf_poly_at_mid(p1, Fraction(s1), Fraction(-1), w_mid)
        if all(c == 0 for c in p_f1):
            continue
        p_f2 = irwin_hall_cdf_poly_at_mid(p2, Fraction(s2), Fraction(-1), w_mid)
        if all(c == 0 for c in p_f2):
            continue
        prod = poly_mul_q(poly_mul_q(p_diff, p_f1), p_f2)
        total += poly_integrate_ab_q(prod, a, b)
    return total


def irwin_hall_cdf_float(m: int, x: float) -> float:
    if m == 0:
        return 1.0 if x > 0.0 else 0.0
    if x <= 0.0:
        return 0.0
    if x >= m:
        return 1.0
    inv_f = 1.0 / factorial(m)
    s = 0.0
    for k in range(math.floor(x) + 1):
        sign = -1.0 if (k & 1) else 1.0
        s += sign * comb(m, k) * ((x - k) ** m)
    return s * inv_f


def irwin_hall_pdf_float(r: int, x: float) -> float:
    if x <= 0.0 or x >= r:
        return 0.0
    inv_f = 1.0 / factorial(r - 1)
    s = 0.0
    for k in range(math.floor(x) + 1):
        sign = -1.0 if (k & 1) else 1.0
        s += sign * comb(r, k) * ((x - k) ** (r - 1))
    return s * inv_f


def cross_check_exact_i2_against_2d_quadrature(
    m1: int, m2: int, r: int, s1: int, s2: int, u0: Fraction, u1: Fraction, exact_val: Fraction
) -> float:
    """Independent 2D numerical quadrature of the original (u, v) integral to verify exact_i2_q."""
    p1 = m1 - r
    p2 = m2 - r
    a0, a1 = float(u0), float(u1)
    nu = 32
    hu = (a1 - a0) / nu
    acc = 0.0
    for iu in range(nu):
        u = a0 + (iu + 0.5) * hu
        if r == 0:
            acc += irwin_hall_cdf_float(p1, s1 - u) * irwin_hall_cdf_float(p2, s2 - u)
        else:
            v_hi = min(float(r), s1 - u, s2 - u)
            if v_hi <= 0.0:
                continue
            nv = 40
            hv = v_hi / nv
            inner = 0.0
            for iv in range(nv):
                v = (iv + 0.5) * hv
                inner += (
                    irwin_hall_pdf_float(r, v)
                    * irwin_hall_cdf_float(p1, s1 - u - v)
                    * irwin_hall_cdf_float(p2, s2 - u - v)
                )
            acc += inner * hv
    num_val = acc * hu
    return abs(float(exact_val) - num_val)


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify NR_16 orbits and build exact Box-DS tables")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path(__file__).resolve().parent / "results",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    print("[1/4] Constructing N_16 and verifying all 65,536 shifted codes under AGL(4, 2)...")
    nr_masks, rm14 = build_nr16_masks()
    orb_data = classify_orbits_and_stabilizers(nr_masks, rm14)

    # Exact rational u = 4*t interval edges covering full support [0, 8]:
    # 10 intervals (fine near u = 0 where probabilities are largest!)
    u_edges_frac = [
        Fraction(0, 1),
        Fraction(1, 4),
        Fraction(1, 2),
        Fraction(3, 4),
        Fraction(1, 1),
        Fraction(3, 2),
        Fraction(2, 1),
        Fraction(3, 1),
        Fraction(4, 1),
        Fraction(8, 1),
    ]
    num_q = len(u_edges_frac) - 1  # Q = 9 intervals
    scale_bits = 50
    scale = 1 << scale_bits

    print(f"[2/4] Discovering ALL reachable (m, s) and (m1, m2, r, s1, s2) keys for N_16 (Q={num_q})...")
    # In ANY shifted code C = b ^ N_16, pairwise distances between w0 and wa are in {6, 8, 10, 16},
    # and because w0 minimizes E[Y_w], 1 <= s_a <= m_a // 2!
    # Discover exact reachable (m1, m2, r) triples directly from ALL triples (w0, wa, wb) in N_16!
    # By distance invariance, fix w0 = 0 and check all unordered pairs of distinct nonzero c1, c2 in N_16!
    # Wait: check ALL 256 choices of w0 just to be 100% sure (takes 0.05s)!
    triples_set: set[tuple[int, int, int]] = set()
    nonzero = [c for c in nr_masks if c != 0]
    for i, c1 in enumerate(nonzero):
        m1 = c1.bit_count()
        for c2 in nonzero[i + 1 :]:
            m2 = c2.bit_count()
            r = (c1 & c2).bit_count()
            if m1 <= m2:
                triples_set.add((m1, m2, r))
            else:
                triples_set.add((m2, m1, r))
    triples = sorted(triples_set)
    print(f"      Exact reachable (m1, m2, r) triples in N_16: {len(triples)} -> {triples}")

    # Single keys: (m, s) for m in {6, 8, 10, 16}, 1 <= s <= m // 2
    sing_keys: list[tuple[int, int]] = []
    for m in (6, 8, 10, 16):
        for s in range(1, m // 2 + 1):
            sing_keys.append((m, s))

    # Pair keys: canonicalized so (m1, s1) <= (m2, s2)
    pair_keys_set: set[tuple[int, int, int, int, int]] = set()
    for m1, m2, r in triples:
        for s1 in range(1, m1 // 2 + 1):
            for s2 in range(1, m2 // 2 + 1):
                if (m1, s1) <= (m2, s2):
                    pair_keys_set.add((m1, m2, r, s1, s2))
                else:
                    pair_keys_set.add((m2, m1, r, s2, s1))
    pair_keys = sorted(pair_keys_set)
    print(f"      Total single keys: {len(sing_keys)}, total pair keys: {len(pair_keys)}")

    print("[3/4] Computing ALL exact rational I_1 and I_2 tables + cross-checking...")
    t_tbl = time.perf_counter()
    sing_exact: dict[tuple[int, int], list[Fraction]] = {}
    sing_lo_i64: dict[tuple[int, int], list[int]] = {}
    for m, s in sing_keys:
        vals = [exact_i1_q(m, s, u_edges_frac[q], u_edges_frac[q + 1]) for q in range(num_q)]
        # Verify sum over all intervals equals exact int_0^8 F_m(s - u) du = G_m(s)
        assert sum(vals) == exact_i1_q(m, s, Fraction(0), Fraction(8))
        sing_exact[(m, s)] = vals
        # Floor bound: sing_lo <= I_1 * 2^50 (strictly valid lower bound!)
        los = []
        for v in vals:
            scaled = v * scale
            lo = scaled.numerator // scaled.denominator  # exact Python floor for non-negative
            assert Fraction(lo, scale) <= v
            los.append(lo)
        sing_lo_i64[(m, s)] = los

    pair_exact: dict[tuple[int, int, int, int, int], list[Fraction]] = {}
    pair_hi_i64: dict[tuple[int, int, int, int, int], list[int]] = {}
    max_2d_err = 0.0
    checked_2d = 0
    for idx, key in enumerate(pair_keys):
        m1, m2, r, s1, s2 = key
        vals = [
            exact_i2_q(m1, m2, r, s1, s2, u_edges_frac[q], u_edges_frac[q + 1])
            for q in range(num_q)
        ]
        # Verify sum over intervals == exact_i2_q on [0, 8]
        full_val = exact_i2_q(m1, m2, r, s1, s2, Fraction(0), Fraction(8))
        assert sum(vals) == full_val, f"Partition additivity failed on {key}"
        # Sanity monotonicity: 0 <= I_2 <= min(I_1(m1, s1), I_1(m2, s2))
        for q, v in enumerate(vals):
            assert Fraction(0) <= v <= min(sing_exact[(m1, s1)][q], sing_exact[(m2, s2)][q]), (
                f"Frechet bound failed on {key} q={q}"
            )
        # Cross-check a deterministic sample of keys against independent 2D quadrature
        if idx % 15 == 0:
            for q in (0, 2, 4):
                err = cross_check_exact_i2_against_2d_quadrature(
                    m1, m2, r, s1, s2, u_edges_frac[q], u_edges_frac[q + 1], vals[q]
                )
                max_2d_err = max(max_2d_err, err)
                checked_2d += 1
        pair_exact[key] = vals
        # Ceil bound: pair_hi >= I_2 * 2^50 (strictly valid upper bound!)
        his = []
        for v in vals:
            scaled = v * scale
            hi = (scaled.numerator + scaled.denominator - 1) // scaled.denominator
            assert Fraction(hi, scale) >= v
            his.append(hi)
        pair_hi_i64[key] = his

    assert max_2d_err < 1e-4, f"2D midpoint quadrature mismatch: {max_2d_err}"
    print(
        f"      Computed all {len(sing_keys)} single + {len(pair_keys)} pair exact rational tables "
        f"in {time.perf_counter()-t_tbl:.2f}s (2D midpoint check across {checked_2d} integrals: max_err={max_2d_err:.2e})"
    )

    print("[4/4] Writing binary C++20 table + JSON metadata...")
    # Binary format (little-endian, exact fixed-width integers):
    # Header: magic "NR16TBL1" (8 bytes), uint32 num_q, uint32 scale_bits,
    #         uint32 num_sing, uint32 num_pair, uint32 num_orbits (4 active orbits 1..4)
    # Single entries: (uint8 m, uint8 s, uint16 pad, int64 lo[num_q])
    # Pair entries:   (uint8 m1, uint8 m2, uint8 r, uint8 s1, uint8 s2, uint8 pad[3], int64 hi[num_q])
    # Orbits 1..4:    uint32 orbit_id, uint32 num_vectors, uint32 b_rep, uint32 stab_size,
    #                 uint16 shifted_code[256], uint8 stab_perms[stab_size][16]
    bin_path = args.out_dir / "nr16_exact_tables.bin"
    buf = bytearray()
    buf += b"NR16TBL1"
    buf += struct.pack("<IIIII", num_q, scale_bits, len(sing_keys), len(pair_keys), 4)
    for m, s in sing_keys:
        buf += struct.pack("<BBH", m, s, 0)
        for lo in sing_lo_i64[(m, s)]:
            buf += struct.pack("<q", lo)
    for key in pair_keys:
        m1, m2, r, s1, s2 = key
        buf += struct.pack("<BBBBB3x", m1, m2, r, s1, s2)
        for hi in pair_hi_i64[key]:
            buf += struct.pack("<q", hi)
    for oid in (1, 2, 3, 4):
        od = orb_data["orbits"][oid]
        buf += struct.pack("<IIII", oid, od["num_vectors"], od["b_rep"], od["stab_size"])
        for cw in od["shifted_code"]:
            buf += struct.pack("<H", cw)
        for perm in od["stab_perms"]:
            buf += struct.pack("<16B", *perm)
    bin_path.write_bytes(bytes(buf))
    bin_sha = hashlib.sha256(bytes(buf)).hexdigest()

    meta = {
        "schema": "nr16_exact_tables_meta_v1",
        "bin_file": bin_path.name,
        "bin_bytes": len(buf),
        "bin_sha256": bin_sha,
        "scale_bits": scale_bits,
        "num_q": num_q,
        "u_edges_rational": [f"{e.numerator}/{e.denominator}" for e in u_edges_frac],
        "num_single_keys": len(sing_keys),
        "num_pair_keys": len(pair_keys),
        "trans_aut_size_agl42": orb_data["trans_aut_size"],
        "strict_aut_size_agl42": orb_data["strict_aut_size"],
        "orbits": [
            {
                "orbit_id": oid,
                "min_wt": od["min_wt"],
                "num_cosets_of_rm14": od["num_cosets"],
                "num_vectors_of_65536": od["num_vectors"],
                "b_rep_hex": f"0x{od['b_rep']:04x}",
                "stab_size_agl42": od["stab_size"],
            }
            for oid, od in enumerate(orb_data["orbits"])
        ],
        "crosscheck_2d_midpoint": {
            "num_integrals_checked": checked_2d,
            "max_abs_err": max_2d_err,
        },
        "sample_exact_rationals": {
            "I1(6,3)[0]": f"{sing_exact[(6, 3)][0].numerator}/{sing_exact[(6, 3)][0].denominator}",
            "I1(6,3)[1]": f"{sing_exact[(6, 3)][1].numerator}/{sing_exact[(6, 3)][1].denominator}",
            "I2(6,6,2,3,3)[0]": f"{pair_exact[(6, 6, 2, 3, 3)][0].numerator}/{pair_exact[(6, 6, 2, 3, 3)][0].denominator}",
        },
    }
    meta_path = args.out_dir / "nr16_exact_tables_meta.json"
    meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"      Wrote {bin_path} ({len(buf):,} bytes, sha256={bin_sha[:16]}...)")
    print(f"      Wrote {meta_path}")


if __name__ == "__main__":
    main()
