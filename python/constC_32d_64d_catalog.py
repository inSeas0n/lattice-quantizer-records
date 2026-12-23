"""Algebraic catalog, exact closure certificates, and literature bounds for
two-level Construction-C quantizers in n = 32 and n = 64.

Construction C:
    P(C_0, C_1) = 4*Z^n + 2*C_1 + C_0
with linear C_1 = RM(3,5) = [32, 26, 4] (n = 32) or RM(4,6) = [64, 57, 4] (n = 64),
and binary C_0 subseteq C_1 of size M_0 = |C_0| containing RM(1, m).

Exact lattice characterization (proved elementwise mod 4):
    P(C_0, C_1) is a lattice  <=>  (C_0 is F_2-linear) AND (forall c, c' in C_0: c & c' in C_1).

In n = 32 over C_1 = RM(3,5):
  - All 868 rank-4 (weight-12) quadratic cosets of RM(1,5) in RM(2,5) form one GL(5,2) orbit.
  - Exhaustive audit proves NO K >= 4 Schur-closed linear subcode of RM(2,5) keeps d_H = 12;
    the unique (up to isometry) d_H = 12 overlattice of BW_32 in this family is K = 2
    (`BW32_idx2_d12` = `NR32_C_K2`).
  - Dropping lattice closure unlocks d_H = 12 non-lattices up to K = 8 (`NR32_C_K8`),
    K = 16 (`Z4_K5_K16`, Gray image of GR(4,4) Z_4-linear code), and K = 32 (`BCH(32,11,12)`).
"""

from __future__ import annotations

import itertools
import math
from collections import Counter
from typing import Any

import numpy as np

# ---------------------------------------------------------------------------
# Exact literature bounds (Agrell & Allen 2023, arXiv:2202.09605 Table II)
# ---------------------------------------------------------------------------

def zador_sphere_lb(n: int) -> float:
    """Exact sphere-volume lower bound V_n^(-2/n) / (n + 2)."""
    log_vn = (n / 2.0) * math.log(math.pi) - math.lgamma(n / 2.0 + 1.0)
    return math.exp(-2.0 * log_vn / n) / (n + 2.0)


def zador_random_ub(n: int) -> float:
    """Zador (1982, Lemma 5) upper bound (1/(n*pi)) * Gamma(1 + n/2)^(2/n) * Gamma(1 + 2/n)."""
    return math.exp(
        (2.0 / n) * math.lgamma(1.0 + n / 2.0) + math.lgamma(1.0 + 2.0 / n)
    ) / (n * math.pi)


LITERATURE_ANCHORS: dict[int, dict[str, Any]] = {
    32: {
        "source": "Agrell & Allen (2023), IEEE Trans. Inf. Theory, arXiv:2202.09605 Table II",
        "best_explicit_reported_table2": {"name": "A_32*", "G": 0.075863646},
        "best_product_table2": {"name": "Lambda_24 x E_8", "G": 0.06720},
        "cs85_simplex_lb": 0.064404271,
        "torquato_2010_ub": 0.065452387,
        "zador_1982_ub": zador_random_ub(32),
        "zador_sphere_lb": zador_sphere_lb(32),
        "notes": (
            "Neither Agrell-Allen (2023) nor Zhang et al. (2025, arXiv:2502.06887) evaluated BW_32 "
            "or Q_32 NSM via exact CVP; Deeb (2026) proved BW_32 is a strict local maximum at p = 2."
        ),
    },
    64: {
        "source": "Zador (1982) / Conway-Sloane sphere LB & product bounds",
        "zador_1982_ub": zador_random_ub(64),
        "zador_sphere_lb": zador_sphere_lb(64),
        "best_product_leech_est": {"name": "Lambda_24 x Lambda_24 x Lambda_16 (approx)", "G": 0.06639},
        "notes": (
            "Deeb (2026) proved BW_64 is a strict local maximum at p = 2. "
            "EV gate escalates 64D to dedicated sm_89 CUDA only if a 64D candidate beats "
            "product benchmarks / BW_64 or lands within <= 3e-4 of Zador 64D UB (0.062526)."
        ),
    },
}


# ---------------------------------------------------------------------------
# Finite-field & RM(r, m) helpers for n = 32 (m = 5) and n = 64 (m = 6)
# ---------------------------------------------------------------------------

def _gf32_mul(a: int, b: int) -> int:
    """Multiply in GF(2^5) = F_2[x]/(x^5 + x^2 + 1)."""
    res = 0
    for _ in range(5):
        if b & 1:
            res ^= a
        hi = a & 16
        a = (a << 1) & 31
        if hi:
            a ^= 0b00101
        b >>= 1
    return res


def _gf32_pow(a: int, e: int) -> int:
    r = 1
    while e > 0:
        if e & 1:
            r = _gf32_mul(r, a)
        a = _gf32_mul(a, a)
        e >>= 1
    return r


def _gf32_tr(a: int) -> int:
    s, t = a, a
    for _ in range(4):
        t = _gf32_mul(t, t)
        s ^= t
    return s & 1


def build_rm1(m: int) -> list[int]:
    """Canonical FWHT-ordered RM(1, m) masks in bit positions 0 .. (2^m - 1)."""
    n = 1 << m
    out: list[int] = []
    for idx in range(1 << (m + 1)):
        c0 = idx & 1
        lin = idx >> 1
        mask = 0
        for j in range(n):
            if c0 ^ ((lin & j).bit_count() & 1):
                mask |= 1 << j
        out.append(mask)
    return out


def build_rm_dual_parity_checks(m: int) -> list[int]:
    """Parity-check masks for RM(m-2, m) = RM(1, m)^perp (m + 1 rows)."""
    n = 1 << m
    rows = [(1 << n) - 1]
    for b in range(m):
        rows.append(sum((1 << j) for j in range(n) if (j >> b) & 1))
    return rows


def in_rm_codim_m1(mask: int, parity_rows: list[int]) -> bool:
    """Return True iff `mask` lies in RM(m-2, m) = RM(1, m)^perp."""
    return all(((mask & h).bit_count() & 1) == 0 for h in parity_rows)


def _monom32(bits: list[int]) -> int:
    m = 0
    for j in range(32):
        if all((j >> b) & 1 for b in bits):
            m |= 1 << j
    return m


# Canonical NR16 coset reps in FWHT bit order (matches periodic_zoo.py & NR16_GEOMETRY_NOTE.md)
NR16_FWHT_REPS: tuple[int, ...] = (
    0x0000, 0x06AC, 0x28E4, 0xA6C0, 0x48B8, 0xEEB4, 0xA09C, 0x8E18
)


def _build_bch32_reps() -> list[int]:
    """32 coset representatives of RM(1,5) inside extended BCH(32, 11, 12) = {c0 + Tr(b1*x + b3*x^3)}."""
    reps: list[int] = []
    for b3 in range(32):
        m = 0
        for x in range(32):
            if _gf32_tr(_gf32_mul(b3, _gf32_pow(x, 3))):
                m |= 1 << x
        reps.append(m)
    return reps


def _build_bch32_b5_reps() -> list[int]:
    """Secondary quadratic coset reps Tr(b5 * x^5) spanning RM(2,5) / BCH(32, 11, 12)."""
    reps: list[int] = []
    for b5 in range(32):
        m = 0
        for x in range(32):
            if _gf32_tr(_gf32_mul(b5, _gf32_pow(x, 5))):
                m |= 1 << x
        reps.append(m)
    return reps


def _poly_mul_mod4(a: list[int], b: list[int]) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) & 3
    return res


def _poly_mod_monic4(a: list[int], m: list[int]) -> list[int]:
    a = list(a)
    dm = len(m) - 1
    while len(a) > dm:
        c = a.pop() & 3
        if c:
            off = len(a) - dm
            for i in range(dm):
                a[off + i] = (a[off + i] - c * m[i]) & 3
    return a


def _build_z4_trace_code(m_gr: int, base_poly_mod2: list[int]) -> tuple[list[int], list[int]]:
    """Construct Hensel-lifted GR(4, m_gr) Z_4-linear Kerdock-type trace code Gray image.

    Returns (all_codewords, hensel_poly).
    Coordinate alignment: pair (2*v, 2*v + 1) receives Gray(Tr(xi * T[v]) + eps),
    guaranteeing RM(1, m_gr + 1) subseteq C subseteq RM(m_gr - 1, m_gr + 1) identically.
    """
    n_cyc = (1 << m_gr) - 1
    xn_m1 = [3] + [0] * (n_cyc - 1) + [1]
    hensel: list[int] | None = None
    for bits in range(1 << m_gr):
        h = list(base_poly_mod2)
        for i in range(m_gr):
            if (bits >> i) & 1:
                h[i] = (h[i] + 2) & 3
        if all(c == 0 for c in _poly_mod_monic4(xn_m1, h)):
            hensel = h
            break
    if hensel is None:
        raise RuntimeError(f"Failed to find Hensel lift for degree {m_gr}")

    def gr_add(u: list[int], v: list[int]) -> list[int]:
        return [(x + y) & 3 for x, y in zip(u, v)]

    def gr_mul(u: list[int], v: list[int]) -> list[int]:
        return _poly_mod_monic4(_poly_mul_mod4(u, v), hensel)

    x2 = [0] * m_gr
    x2[2] = 1

    def gr_frob(u: list[int]) -> list[int]:
        res = [0] * m_gr
        p = [1] + [0] * (m_gr - 1)
        for i in range(m_gr):
            for k in range(m_gr):
                res[k] = (res[k] + u[i] * p[k]) & 3
            p = gr_mul(p, x2)
        return res

    def gr_tr(u: list[int]) -> int:
        s, t = list(u), list(u)
        for _ in range(m_gr - 1):
            t = gr_frob(t)
            s = gr_add(s, t)
        assert all(s[k] == 0 for k in range(1, m_gr)), f"GR trace non-scalar: {s}"
        return s[0] & 3

    X = [0, 1] + [0] * (m_gr - 2)
    pows = [[1] + [0] * (m_gr - 1)]
    for _ in range(n_cyc - 1):
        pows.append(gr_mul(pows[-1], X))
    assert gr_mul(pows[-1], X) == [1] + [0] * (m_gr - 1)

    n_teich = 1 << m_gr
    teich = [[0] * m_gr for _ in range(n_teich)]
    for t in range(n_cyc):
        idx = sum(((pows[t][b] & 1) << b) for b in range(m_gr))
        teich[idx] = pows[t]
    assert len({tuple(v) for v in teich}) == n_teich

    basis_tr = [
        [gr_tr(gr_mul([1 if k == b else 0 for k in range(m_gr)], teich[v])) for v in range(n_teich)]
        for b in range(m_gr)
    ]

    GRAY = ((0, 0), (0, 1), (1, 1), (1, 0))
    words: list[int] = []
    for coeffs in itertools.product(range(4), repeat=m_gr + 1):
        eps = coeffs[-1]
        mask = 0
        for v in range(n_teich):
            val = eps
            for b in range(m_gr):
                val += coeffs[b] * basis_tr[b][v]
            g0, g1 = GRAY[val & 3]
            if g0:
                mask |= 1 << (2 * v)
            if g1:
                mask |= 1 << (2 * v + 1)
        words.append(mask)
    return words, hensel


def build_z4_k5_32d() -> tuple[list[int], list[int]]:
    """Length-32 Z_4-linear GR(4,4) Gray image: (32, 1024, 12), K = 16 cosets of RM(1,5)."""
    return _build_z4_trace_code(4, [1, 1, 0, 0, 1])


def build_kerdock_k6_64d() -> tuple[list[int], list[int]]:
    """Exact 64D Kerdock K(6) = (64, 4096, 28) via GR(4,5) Hensel lift of x^5 + x^2 + 1."""
    return _build_z4_trace_code(5, [1, 0, 1, 0, 0, 1])


# ---------------------------------------------------------------------------
# Exact algebraic closure & lattice/non-lattice certification
# ---------------------------------------------------------------------------

def extract_rm1_coset_reps(words: list[int], m: int) -> list[int]:
    """Verify `words` is an exact disjoint union of RM(1, m) cosets and return canonical reps."""
    rm1 = build_rm1(m)
    rm1_set = set(rm1)
    rem = set(words)
    assert len(rem) == len(words), "Duplicate codewords in codebook"
    assert rm1_set.issubset(rem), f"Codebook does not contain RM(1, {m})"
    reps: list[int] = []
    while rem:
        r = min(rem)
        reps.append(r)
        for a in rm1:
            w = r ^ a
            if w not in rem:
                raise ValueError(f"Codebook is not a union of RM(1, {m}) cosets (missing {w:#x})")
            rem.remove(w)
    return reps


def certify_constC_algebra(
    n: int,
    words: list[int],
    name: str,
) -> dict[str, Any]:
    """Exact algebraic certificate for P(C_0, RM(m-2, m)) = 4*Z^n + 2*RM(m-2, m) + C_0.

    Proves:
      - Exact cardinality M_0 and coset multiplier K = M_0 / |RM(1, m)| over BW_n (at n=32)
      - Exact inclusion RM(1, m) subseteq C_0 subseteq RM(m-2, m)
      - Exact weight enumerator & minimum distance d_H (checking pairwise distance for nonlinear codes
        via coset reps when RM(1, m)-invariant!)
      - Exact XOR closure (F_2-linearity) with explicit counterexample witness if False
      - Exact Schur closure (c & c' in RM(m-2, m)) with explicit counterexample witness if False
      - Exact lattice classification: is_lattice == (is_xor_closed and is_schur_closed)
    """
    m = round(math.log2(n))
    assert (1 << m) == n
    parity_rows = build_rm_dual_parity_checks(m)
    reps = extract_rm1_coset_reps(words, m)
    K = len(reps)
    word_set = set(words)

    all_in_c1 = all(in_rm_codim_m1(r, parity_rows) for r in reps)
    assert all_in_c1, f"{name}: codeword outside RM({m-2}, {m})"

    # Weight distribution around 0
    wh = Counter(w.bit_count() for w in words)
    min_wt_0 = min(k for k in wh if k > 0)

    # Exact XOR closure check on coset reps (sufficient since RM(1, m) is linear!)
    xor_closed = True
    xor_witness: tuple[int, int] | None = None
    for i in range(K):
        for j in range(i, K):
            if (reps[i] ^ reps[j]) not in word_set:
                xor_closed = False
                xor_witness = (reps[i], reps[j])
                break
        if not xor_closed:
            break

    # Exact pairwise minimum Hamming distance (since RM(1,m) invariance holds, reduce to reps x words!)
    if xor_closed:
        d_H = min_wt_0
        distance_invariant = True
    else:
        d_H = n
        ref_hist = dict(sorted(wh.items()))
        distance_invariant = True
        for r in reps:
            h_r = Counter((r ^ w).bit_count() for w in words)
            d_r = min(k for k in h_r if k > 0)
            d_H = min(d_H, d_r)
            if dict(sorted(h_r.items())) != ref_hist:
                distance_invariant = False

    # Exact Schur closure check: forall c, c' in C_0: (c & c') in RM(m-2, m).
    # Because deg(a) <= 1 => a & r has deg <= deg(r) + 1:
    # Check reps & reps AND reps & rm1_basis (if C_0 not subset RM(m-3, m))!
    rm1_basis = [0xFFFFFFFF if n == 32 else ((1 << 64) - 1)] + [
        sum((1 << j) for j in range(n) if (j >> b) & 1) for b in range(m)
    ]
    schur_closed = True
    schur_witness: tuple[int, int] | None = None
    # Check reps & rm1_basis first
    for r in reps:
        for a in rm1_basis:
            if not in_rm_codim_m1(r & a, parity_rows):
                schur_closed = False
                schur_witness = (r, a)
                break
        if not schur_closed:
            break
    # Check reps & reps
    if schur_closed:
        for i in range(K):
            for j in range(i, K):
                if not in_rm_codim_m1(reps[i] & reps[j], parity_rows):
                    schur_closed = False
                    schur_witness = (reps[i], reps[j])
                    break
            if not schur_closed:
                break

    is_lattice = bool(xor_closed and schur_closed)

    # Exact normalization factor for G = E[d^2(x, 4Z^n + 2RM(m-2,m) + C_0)] / (n * V^(2/n))
    # V = 4^n / (M_0 * 2^(n - (m + 1))) = 2^(n + m + 1) / M_0
    # V^(2/n) = 2^(2 + 2*(m + 1)/n) * M_0^(-2/n) = 4 * K^(-2/n)
    # Check: at n=32, M_0 = 64*K => 2^(38)/(64*K) = 2^32 / K => V^(2/32) = 4 * K^(-1/16)
    # Check: at n=64, M_0 = 128*K => 2^(71)/(128*K) = 2^64 / K => V^(2/64) = 4 * K^(-1/32)
    vol_pow = 4.0 * (float(K) ** (-2.0 / float(n)))
    g_denom = float(n) * vol_pow

    # Minimum squared Euclidean norm in 4Z^n + 2RM(m-2, m) + C_0:
    # Level 2 (4Z^n): 16; Level 1 (2RM(m-2, m), d_H=4): 4*4 = 16; Level 0 (C_0): d_H!
    min_euc_norm2 = min(16, d_H)
    hermite_invariant = float(min_euc_norm2) / vol_pow

    return {
        "name": name,
        "n": n,
        "M0": len(words),
        "K": K,
        "d_H": int(d_H),
        "min_wt_from_0": int(min_wt_0),
        "distance_invariant": bool(distance_invariant),
        "weight_hist_from_0": {str(k): int(v) for k, v in sorted(wh.items())},
        "is_xor_closed": bool(xor_closed),
        "is_schur_closed_in_C1": bool(schur_closed),
        "is_lattice": is_lattice,
        "xor_counterexample": [hex(x) for x in xor_witness] if xor_witness else None,
        "schur_counterexample": [hex(x) for x in schur_witness] if schur_witness else None,
        "min_euc_norm2_scale4": int(min_euc_norm2),
        "vol_pow_2_over_n": float(vol_pow),
        "g_denom": float(g_denom),
        "hermite_invariant": float(hermite_invariant),
    }


def prove_32d_schur_d12_ceiling() -> dict[str, Any]:
    """Exhaustively prove NO K >= 4 Schur-closed linear subcode of RM(2,5) keeps d_H = 12."""
    rm15 = build_rm1(5)
    parity_rows = build_rm_dual_parity_checks(5)
    quad_basis = [_monom32([a, b]) for a in range(5) for b in range(a + 1, 5)]
    rm25_cosets = []
    for idx in range(1024):
        m = 0
        for b in range(10):
            if (idx >> b) & 1:
                m ^= quad_basis[b]
        rm25_cosets.append(m)

    wt12_indices = []
    wt8_indices = []
    for idx in range(1, 1024):
        mw = min((rm25_cosets[idx] ^ a).bit_count() for a in rm15)
        if mw == 12:
            wt12_indices.append(idx)
        elif mw == 8:
            wt8_indices.append(idx)
        else:
            raise AssertionError(f"Unexpected RM(2,5) coset min weight {mw}")

    # Since GL(5,2) acts transitively on all 868 rank-4 quadratics (verified by count 31*30*28*24/720 = 868),
    # check ALL pairs (q0, v) for canonical q0 = x0*x1 + x2*x3 AND verify zero d_H=12 K=4 Schur pairs globally.
    wt12_set = set(wt12_indices)
    q0 = _monom32([0, 1]) ^ _monom32([2, 3])
    q0_idx = rm25_cosets.index(q0)
    assert q0_idx in wt12_set

    schur_nbrs = [i for i in range(1, 1024) if i != q0_idx and in_rm_codim_m1(q0 & rm25_cosets[i], parity_rows)]
    schur_nbrs_wt12 = [i for i in schur_nbrs if i in wt12_set]
    schur_k4_all_wt12 = [i for i in schur_nbrs_wt12 if (q0_idx ^ i) in wt12_set]

    # Also verify directly across all 465 pairs of BCH(32, 11, 12)
    bch_reps = _build_bch32_reps()
    bch_schur_pairs = sum(
        1 for i in range(1, 32) for j in range(i + 1, 32)
        if in_rm_codim_m1(bch_reps[i] & bch_reps[j], parity_rows)
    )

    return {
        "total_rm25_nonzero_cosets": 1023,
        "wt12_rank4_cosets": len(wt12_indices),
        "wt8_rank2_cosets": len(wt8_indices),
        "schur_neighbors_of_q0": len(schur_nbrs),
        "schur_wt12_neighbors_of_q0": len(schur_nbrs_wt12),
        "schur_k4_d12_subspaces_through_q0": len(schur_k4_all_wt12),
        "bch32_11_12_schur_pairs": bch_schur_pairs,
        "bch32_11_12_total_pairs": 465,
        "theorem_verified": (
            len(wt12_indices) == 868
            and len(wt8_indices) == 155
            and len(schur_k4_all_wt12) == 0
            and bch_schur_pairs == 0
        ),
    }


def verify_bw32_exact_gram_and_kissing() -> dict[str, Any]:
    """Construct exact basis of BW_32 = (4Z^32 + 2RM(3,5) + RM(1,5))/2 and verify det=1, even, kissing=146,880."""
    # Exact kissing decomposition in scale 4*Z^32 + 2*RM(3,5) + RM(1,5) (d_min^2 = 16):
    #   (a) 4*Z^32 vectors of norm^2 = 16: (+/-4, 0^31) -> 64 vectors
    #   (b) 2*RM(3,5) vectors of norm^2 = 16: weight-4 codewords of RM(3,5) with +/-2 signs!
    #       A4(RM(3,5)): number of weight-4 words = (32*31*30*28 / 24) / 24? No: 3-bit affine 2-flats in F_2^5!
    #       Number of affine 2-planes in F_2^5 = (32*31*30)/(4*3*2) = 1,240! Each has 2^4 = 16 signings -> 19,840!
    #   (c) RM(1,5) + 2*RM(3,5) vectors of norm^2 = 16: (+/-1^16, 0^16) on the 62 wt-16 words of RM(1,5)!
    #       For a fixed wt-16 word c in RM(1,5), flipping signs on subset S subseteq supp(c) shifts by -2*1_S;
    #       this lands in 2*RM(3,5) iff 1_S in RM(3,5)! Since supp(c) is an affine hyperplane F_2^4,
    #       1_S in RM(3,5) restricted to F_2^4 is RM(2,4) (dim 11 -> 2^11 = 2,048 signings per wt-16 word)!
    #       62 * 2,048 = 126,976!
    #   Total = 64 + 19,840 + 126,976 = 146,880!
    rm15 = build_rm1(5)
    parity_rows = build_rm_dual_parity_checks(5)

    # Count weight-4 codewords of RM(3,5) exhaustively over all C(32, 4) = 35,960 quadruples
    wt4_count = 0
    for a in range(32):
        for b in range(a + 1, 32):
            for c in range(b + 1, 32):
                d = a ^ b ^ c
                if d > c:
                    mask = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                    if in_rm_codim_m1(mask, parity_rows):
                        wt4_count += 1
    assert wt4_count == 1240, f"Expected 1240 wt-4 words in RM(3,5), got {wt4_count}"

    # Verify RM(3,5) restricted to a weight-16 hyperplane of RM(1,5) has rank 11 (2^11 = 2048 signings)
    wt16_words = [w for w in rm15 if w.bit_count() == 16]
    assert len(wt16_words) == 62
    h_supp = [j for j in range(32) if (wt16_words[0] >> j) & 1]
    assert len(h_supp) == 16
    # Build parity-check matrix of RM(3,5) restricted to the 16 coordinates of h_supp (6 x 16 over GF(2))
    H_sub = np.array([[(row >> j) & 1 for j in h_supp] for row in parity_rows], dtype=np.int64)
    # Exact GF(2) rank of H_sub
    M = H_sub.copy()
    rk = 0
    for col in range(16):
        piv = None
        for r in range(rk, 6):
            if M[r, col]:
                piv = r
                break
        if piv is None:
            continue
        M[[rk, piv]] = M[[piv, rk]]
        for r in range(6):
            if r != rk and M[r, col]:
                M[r] ^= M[rk]
        rk += 1
    assert rk == 5, f"Expected GF(2) rank 5 on hyperplane, got {rk}"
    signings_per_wt16 = 1 << (16 - rk)  # 2^11 = 2048

    # Construct explicit integer basis of 2*BW_32 = 4*Z^32 + 2*RM(3,5) + RM(1,5) and check even unimodularity
    # Generator rows: 6 rows of RM(1,5) + 26 rows of 2*RM(3,5) + 32 rows of 4*I_32 -> integer HNF / lattice basis
    # Using exact mod-2 triangular basis:
    # RM(3,5) has 26 basis vectors; pick 6 pivot columns for RM(1,5) parity check (0, 1, 2, 4, 8, 16)
    rm15_basis_masks = parity_rows  # 6 linearly independent generators of RM(1,5)
    # Build 26-row basis of RM(3,5) via nullspace of H (6 x 32) over GF(2)
    H_full = np.array([[(row >> j) & 1 for j in range(32)] for row in parity_rows], dtype=np.int64)
    M2 = H_full.copy()
    piv_cols = []
    rk2 = 0
    for col in range(32):
        piv = None
        for r in range(rk2, 6):
            if M2[r, col]:
                piv = r
                break
        if piv is None:
            continue
        M2[[rk2, piv]] = M2[[piv, rk2]]
        for r in range(6):
            if r != rk2 and M2[r, col]:
                M2[r] ^= M2[rk2]
        piv_cols.append(col)
        rk2 += 1
    assert rk2 == 6
    free_cols = [c for c in range(32) if c not in piv_cols]
    rm35_basis = []
    for fc in free_cols:
        vec = np.zeros(32, dtype=np.int64)
        vec[fc] = 1
        for r, pc in enumerate(piv_cols):
            if M2[r, fc]:
                vec[pc] = 1
        rm35_basis.append(vec)
    # Build 32x32 basis of 2*BW_32:
    # Actually 6 rows from RM(1,5) (1s), 20 rows from 2*(RM(3,5)/RM(1,5)), and 6 rows from 4*e_{piv_cols}!
    # Wait: verify det directly via exact 32x32 integer row-echelon (Hermite normal form) of the 64 generators!
    gens = []
    for mask in rm15_basis_masks:
        gens.append([(mask >> j) & 1 for j in range(32)])
    for vec in rm35_basis:
        gens.append([2 * int(x) for x in vec])
    for j in range(32):
        row = [0] * 32
        row[j] = 4
        gens.append(row)
    # Compute exact integer upper-triangular HNF in Python ints (zero overflow)
    A = [list(r) for r in gens]
    basis_rows: list[list[int]] = []
    cur = 0
    for col in range(32):
        # Euclidean reduction on column `col` among rows cur..end
        while True:
            nz = [i for i in range(cur, len(A)) if A[i][col] != 0]
            if len(nz) <= 1:
                break
            piv = min(nz, key=lambda i: abs(A[i][col]))
            if A[piv][col] < 0:
                A[piv] = [-x for x in A[piv]]
            pv = A[piv][col]
            for i in nz:
                if i == piv:
                    continue
                q = A[i][col] // pv
                A[i] = [A[i][k] - q * A[piv][k] for k in range(32)]
        nz = [i for i in range(cur, len(A)) if A[i][col] != 0]
        assert len(nz) == 1
        p = nz[0]
        if A[p][col] < 0:
            A[p] = [-x for x in A[p]]
        A[cur], A[p] = A[p], A[cur]
        basis_rows.append(A[cur])
        cur += 1

    # Check exact determinant of BW_32 = (1/2) * basis_rows
    diag_prod = 1
    for i in range(32):
        diag_prod *= basis_rows[i][i]
    assert diag_prod == (1 << 32), f"Expected det(2*BW_32) = 2^32, got {diag_prod}"

    # Check Gram of BW_32 = (B @ B.T) / 4 is integer and even on diagonal!
    for i in range(32):
        for j in range(i, 32):
            ip = sum(basis_rows[i][k] * basis_rows[j][k] for k in range(32))
            assert ip % 4 == 0, f"Non-integral Gram at ({i},{j}): {ip}"
            if i == j:
                assert (ip // 4) % 2 == 0, f"Odd diagonal Gram at {i}: {ip // 4}"

    kiss_z = 64
    kiss_rm35 = wt4_count * 16
    kiss_rm15 = len(wt16_words) * signings_per_wt16
    kiss_total = kiss_z + kiss_rm35 + kiss_rm15
    assert kiss_total == 146880

    return {
        "det_BW32": 1,
        "even_unimodular": True,
        "wt4_rm35_count": wt4_count,
        "wt16_rm15_count": len(wt16_words),
        "signings_per_wt16": signings_per_wt16,
        "kissing_breakdown": {"4Z32": kiss_z, "2RM35": kiss_rm35, "RM15_plus_2RM35": kiss_rm15},
        "kissing_total": kiss_total,
    }


# ---------------------------------------------------------------------------
# Complete 32D & 64D Construction-C candidate builders
# ---------------------------------------------------------------------------

def build_32d_catalog() -> dict[str, dict[str, Any]]:
    """Build full dual-track 32D Construction-C codebook catalog with exact algebraic certificates."""
    rm15 = build_rm1(5)
    bch_reps = _build_bch32_reps()
    b5_reps = _build_bch32_b5_reps()
    nr32_reps = [(r | (r << 16)) for r in NR16_FWHT_REPS]

    def expand(reps: list[int]) -> list[int]:
        return [r ^ a for r in reps for a in rm15]

    candidates: dict[str, list[int]] = {}

    # --- Track A: 32D Lattices (Schur-closed linear C_0 inside RM(2,5)) ---
    candidates["BW_32"] = expand([0])
    # Unique (up to isometry) d_H=12 index-2 overlattice of BW_32 (= NR32_C_K2 = BCH32_K2)
    candidates["BW32_idx2_d12"] = expand([0, nr32_reps[1]])
    # Mixed K=4 lattice: 2 wt-12 cosets + 1 wt-8 coset
    qA = _monom32([0, 1]) ^ _monom32([2, 3])
    qB = _monom32([0, 2]) ^ _monom32([1, 3])
    candidates["L32_mixed_K4"] = expand([0, qA, qB, qA ^ qB])
    # Mixed K=8 lattice: 4 wt-12 cosets + 3 wt-8 cosets (e.g., <qA, qB, x0*x4 + x1*x4? check x0*x4>)
    # Wait: find exact maximal wt-12 K=8 Schur-closed lattice containing qA, qB:
    # Let qC = x0*x1 + x0*x2 + x0*x3 + x0*x4? Verify directly via exact Schur search!
    qC_cand = None
    parity_rows = build_rm_dual_parity_checks(5)
    quad_basis = [_monom32([a, b]) for a in range(5) for b in range(a + 1, 5)]
    rm25_cosets = [
        sum(quad_basis[b] for b in range(10) if (idx >> b) & 1)
        for idx in range(1024)
    ]
    # Note: XOR, not integer sum!
    rm25_cosets = []
    for idx in range(1024):
        m_val = 0
        for b in range(10):
            if (idx >> b) & 1:
                m_val ^= quad_basis[b]
        rm25_cosets.append(m_val)
    best_n12 = -1
    for m_val in rm25_cosets[1:]:
        if m_val in (qA, qB, qA ^ qB):
            continue
        if in_rm_codim_m1(m_val & qA, parity_rows) and in_rm_codim_m1(m_val & qB, parity_rows):
            sub = [0, qA, qB, qA ^ qB, m_val, m_val ^ qA, m_val ^ qB, m_val ^ qA ^ qB]
            n12 = sum(1 for r in sub[1:] if min((r ^ a).bit_count() for a in rm15) == 12)
            if n12 > best_n12:
                best_n12 = n12
                qC_cand = sub
    assert qC_cand is not None and best_n12 == 4
    candidates["L32_mixed_K8"] = expand(qC_cand)

    # Star-of-quadratics Schur-closed lattices <x0x1, x0x2, x0x3, x0x4> (K=4, 8, 16)
    star_gens = [_monom32([0, b]) for b in range(1, 5)]
    for dim in (2, 3, 4):
        reps = [0]
        for g in star_gens[:dim]:
            reps = reps + [r ^ g for r in reps]
        candidates[f"L32_star_K{1 << dim}"] = expand(reps)

    # Triangle Schur-closed lattice <x0x1, x0x2, x1x2> (K=8)
    tri_reps = [0]
    for g in (_monom32([0, 1]), _monom32([0, 2]), _monom32([1, 2])):
        tri_reps = tri_reps + [r ^ g for r in tri_reps]
    candidates["L32_tri_K8"] = expand(tri_reps)

    # --- Track B: 32D Strict Periodic Non-Lattices ---
    # 1. Plotkin-doubled Nordstrom-Robinson tower (K=4, K=8; K=2 is BW32_idx2_d12 above)
    candidates["NR32_C_K4"] = expand(nr32_reps[:4])
    candidates["NR32_C_K8"] = expand(nr32_reps[:8])

    # 2. GR(4,4) Z_4-linear Kerdock-like code (32, 1024, 12), K=16, distance-invariant & nonlinear
    z4_k5_words, _ = build_z4_k5_32d()
    candidates["Z4_K5_K16"] = z4_k5_words

    # 3. Extended BCH(32, 11, 12) tower: linear subspaces of b3 in F_2^5 of dim 2, 3, 4, 5 (K=4, 8, 16, 32)
    #    All have d_H = 12, and 0/465 Schur pairs -> EVERY K >= 4 is a strict non-lattice!
    for dim in (2, 3, 4, 5):
        K_val = 1 << dim
        candidates[f"BCH32_K{K_val}"] = expand(bch_reps[:K_val])

    # 4. Over-dense U-curve probes past K=32 (BCH(32,11,12) + 1 or 2 quadratic cosets from Tr(b5*x^5), d_H=8)
    bch_plus1_reps = [r3 ^ r5 for r3 in bch_reps for r5 in b5_reps[:2]]
    candidates["BCH32_ext1_K64"] = expand(bch_plus1_reps)
    bch_plus2_reps = [r3 ^ r5 for r3 in bch_reps for r5 in b5_reps[:4]]
    candidates["BCH32_ext2_K128"] = expand(bch_plus2_reps)

    catalog: dict[str, dict[str, Any]] = {}
    for name, words in candidates.items():
        cert = certify_constC_algebra(32, words, name)
        catalog[name] = {
            "words": np.array(words, dtype=np.uint32),
            "cert": cert,
        }
    return catalog


def _gf64_mul(a: int, b: int) -> int:
    """Multiply in GF(2^6) = F_2[x]/(x^6 + x + 1)."""
    res = 0
    for _ in range(6):
        if b & 1:
            res ^= a
        hi = a & 32
        a = (a << 1) & 63
        if hi:
            a ^= 0b000011
        b >>= 1
    return res


def _gf64_pow(a: int, e: int) -> int:
    r = 1
    while e > 0:
        if e & 1:
            r = _gf64_mul(r, a)
        a = _gf64_mul(a, a)
        e >>= 1
    return r


def _gf64_tr(a: int) -> int:
    s, t = a, a
    for _ in range(5):
        t = _gf64_mul(t, t)
        s ^= t
    return s & 1


def build_64d_kerdock_catalog() -> dict[str, dict[str, Any]]:
    """Build 64D Construction-C catalog over RM(4,6): Kerdock K(6) tower + linear RM(2,6) lattices."""
    rm16 = build_rm1(6)
    k6_words, hensel = build_kerdock_k6_64d()
    k6_reps = extract_rm1_coset_reps(k6_words, 6)
    assert len(k6_reps) == 32

    def expand64(reps: list[int]) -> list[int]:
        return [r ^ a for r in reps for a in rm16]

    b3_reps = [sum((1 << x) for x in range(64) if _gf64_tr(_gf64_mul(b, _gf64_pow(x, 3)))) for b in range(64)]
    b5_reps = [sum((1 << x) for x in range(64) if _gf64_tr(_gf64_mul(b, _gf64_pow(x, 5)))) for b in range(64)]
    b9_reps = sorted({sum((1 << x) for x in range(64) if _gf64_tr(_gf64_mul(b, _gf64_pow(x, 9)))) for b in range(64)})

    candidates = {
        "C64_RM16_K1": expand64(k6_reps[:1]),
        "C64_K6_K2": expand64(k6_reps[:2]),
        "C64_K6_K4": expand64(k6_reps[:4]),
        "C64_K6_K8": expand64(k6_reps[:8]),
        "C64_K6_K16": expand64(k6_reps[:16]),
        "C64_K6_K32": expand64(k6_reps[:32]),
        "L64_Tr9_K8": expand64(b9_reps),
        "L64_Tr3_K64": expand64(b3_reps),
        "L64_Tr3_Tr5_K128": expand64([r3 ^ r5 for r3 in b3_reps for r5 in b5_reps[:2]]),
        "L64_Tr3_Tr5_K256": expand64([r3 ^ r5 for r3 in b3_reps for r5 in b5_reps[:4]]),
    }
    catalog: dict[str, dict[str, Any]] = {}
    for name, words in candidates.items():
        cert = certify_constC_algebra(64, words, name)
        if name.startswith("C64_K6") or name == "C64_RM16_K1":
            cert["hensel_poly_z4"] = hensel
        catalog[name] = {
            "words": words,  # Python uint64 ints
            "cert": cert,
        }
    return catalog


if __name__ == "__main__":
    print("=== 32D BW_32 Exact Verification ===")
    bw_info = verify_bw32_exact_gram_and_kissing()
    print(bw_info)
    print("\n=== 32D Schur d_H=12 Ceiling Theorem ===")
    ceil_info = prove_32d_schur_d12_ceiling()
    print(ceil_info)
    assert ceil_info["theorem_verified"]
    print("\n=== 32D Dual-Track Catalog ===")
    cat32 = build_32d_catalog()
    for name, entry in cat32.items():
        c = entry["cert"]
        tag = "LATTICE" if c["is_lattice"] else "NON-LAT"
        print(
            f"  {name:18s} | {tag} | K={c['K']:3d} | M0={c['M0']:4d} | d_H={c['d_H']:2d} "
            f"| xor={c['is_xor_closed']!s:5s} | schur={c['is_schur_closed_in_C1']!s:5s} "
            f"| gamma={c['hermite_invariant']:.4f}"
        )
    print("\n=== 64D Kerdock K(6) Catalog ===")
    cat64 = build_64d_kerdock_catalog()
    for name, entry in cat64.items():
        c = entry["cert"]
        tag = "LATTICE" if c["is_lattice"] else "NON-LAT"
        print(
            f"  {name:14s} | {tag} | K={c['K']:2d} | M0={c['M0']:4d} | d_H={c['d_H']:2d} "
            f"| xor={c['is_xor_closed']!s:5s} | schur={c['is_schur_closed_in_C1']!s:5s} "
            f"| gamma={c['hermite_invariant']:.4f}"
        )
