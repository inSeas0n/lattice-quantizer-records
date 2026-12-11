"""Algebraic Zoo of Non-Lattice K-Coset Periodic Quantizers for n = 7, 9..20 (Track 1B).

Includes exact, algebraically verified constructions of:
  * Classical sphere-packing non-lattices:
      - D_n^+(a) for odd n = 7, 9, 11, 13, 15, 17, 19 (K = 2)
      - P10c (n = 10, K = 40): Best's (10, 40, 4) via Z4-pentacode Gray map (kissing 372)
      - P11a (n = 11, K = 72): Shortened canonical Julin (11, 72, 4) (max kissing 566)
      - P12a (n = 12, K = 72): Canonical Julin (12, 144, 4) mod 1^12 (max kissing 840)
      - P13a(a) (n = 13, K = 72): Leech-Sloane 13D packing (max kissing 1130, delta = 9/256)
  * Non-group glue-coset periodic unions:
      - D_n 3-coset non-subgroups in D_n*/D_n (all n)
      - A_n non-group cosets in A_n*/A_n (K = 2, 3, 4)
      - E_6, E_7, E_8, K_12, BW_16 non-group coset unions & layered stackings
      - Non-group glued products (D_a x D_b, E_6 x E_6, E_7 x E_7, E_8 x M_k, K_12 x M_k,
        BW_16 x M_k for n = 17..20)
  * Exact index-K sublattice decompositions + symmetry-breaking coset perturbations of
    2025/2026 & v1.1.0 SOTA lattices (Lambda_15*, BW_16, Param Lambda_{17..20}*(s*)).
"""
from __future__ import annotations

import itertools
import math
from typing import Any

import numpy as np
from lattice_core import (
    build_octad_deformation,
    cpu_cvp_exact,
    gen_A_n_dual,
    gen_BW16,
    gen_Dn,
    gen_Dn_plus,
    gen_E8,
    gen_K12,
    gen_laminated_from_leech,
    gen_laminated_with_octad_projector,
    lll_reduce,
    prepare_dual_lll_lower_with_transform,
)
from periodic_quantizer_core import (
    normalize_periodic,
    periodic_from_euclidean_shifts,
    wrap_unit_torus,
)

# ============================================================================
# 1. Exact Classical Nonlinear Codes & Sphere-Packing Non-Lattices
# ============================================================================

def gen_best10_code() -> np.ndarray:
    """Exact Best (10, 40, 4) binary nonlinear code via Gray map of the Z4-pentacode."""
    seeds = [
        (0, 1, 1, 1, 2),
        (0, 3, 1, 1, 0),
        (2, 1, 3, 1, 0),
        (2, 1, 1, 3, 2),
    ]
    z4_words: set[tuple[int, ...]] = set()
    for s in seeds:
        for shift in range(5):
            rot = tuple(s[(i + shift) % 5] for i in range(5))
            z4_words.add(rot)
            z4_words.add(tuple((-x) % 4 for x in rot))
    gray = {0: (0, 0), 1: (0, 1), 2: (1, 1), 3: (1, 0)}
    code = np.array(
        [sum((gray[x] for x in w), ()) for w in sorted(z4_words)],
        dtype=np.int64,
    )
    return code


def gen_julin12_code() -> tuple[np.ndarray, int]:
    """Canonical Julin (12, 144, 4) binary code from Witt S(5,6,12) + hexad-aligned pairs.

    Returns (code [144, 12], shorten_coord) where shortening on `shorten_coord` yields
    the canonical P11a (11, 72, 4) with max kissing 566, P12a achieves max kissing 840,
    and P13a achieves max kissing 1130.
    """
    P6 = np.array(
        [
            [0, 1, 1, 1, 1, 1],
            [1, 0, 1, 2, 2, 1],
            [1, 1, 0, 1, 2, 2],
            [1, 2, 1, 0, 1, 2],
            [1, 2, 2, 1, 0, 1],
            [1, 1, 2, 2, 1, 0],
        ],
        dtype=np.int64,
    )
    G12 = np.hstack([np.eye(6, dtype=np.int64), P6]) % 3
    hexads = sorted(
        {
            tuple(int(x != 0) for x in ((np.array(c, dtype=np.int64) @ G12) % 3))
            for c in itertools.product(range(3), repeat=6)
            if int(np.count_nonzero((np.array(c, dtype=np.int64) @ G12) % 3)) == 6
        }
    )
    h0 = hexads[0]
    ones = [i for i, v in enumerate(h0) if v == 1]
    zeros = [i for i, v in enumerate(h0) if v == 0]
    pair_indices = [
        (ones[0], ones[1]),
        (ones[2], ones[3]),
        (ones[4], ones[5]),
        (zeros[0], zeros[1]),
        (zeros[2], zeros[3]),
        (zeros[4], zeros[5]),
    ]
    pairs = [tuple(1 if j in p else 0 for j in range(12)) for p in pair_indices]
    compls = [tuple(1 - x for x in p) for p in pairs]
    code = np.array(sorted(set(hexads) | set(pairs) | set(compls)), dtype=np.int64)
    return code, zeros[0]


def build_P10c(diag_scale: np.ndarray | None = None) -> tuple[np.ndarray, np.ndarray]:
    """Best's P10c (n = 10, K = 40): Construction A on Best's (10, 40, 4) code."""
    code = gen_best10_code()
    B = 2.0 * np.eye(10, dtype=np.float64)
    if diag_scale is not None:
        B = B * np.asarray(diag_scale, dtype=np.float64)[None, :]
    C = 0.5 * code.astype(np.float64)
    L, C_n, _, _, _ = normalize_periodic(B, C, pin_first_coset=True)
    return L, C_n


def build_P11a() -> tuple[np.ndarray, np.ndarray]:
    """Canonical P11a (n = 11, K = 72): Construction A on shortened Julin (11, 72, 4)."""
    julin, sc = gen_julin12_code()
    keep_cols = [i for i in range(12) if i != sc]
    p11 = julin[julin[:, sc] == 0][:, keep_cols]
    B = 2.0 * np.eye(11, dtype=np.float64)
    C = 0.5 * p11.astype(np.float64)
    L, C_n, _, _, _ = normalize_periodic(B, C, pin_first_coset=True)
    return L, C_n


def build_P12a() -> tuple[np.ndarray, np.ndarray]:
    """Canonical P12a (n = 12, K = 72): Julin (12, 144, 4) reduced mod 1^12 symmetry."""
    julin, _ = gen_julin12_code()
    # Since julin is invariant under complement (c -> 1 - c), pick the 72 codewords with coord 0 == 0
    # and include 1^12 in the base lattice <2Z^12, 1^12> (det = 2^11 = 2048).
    reps = julin[julin[:, 0] == 0].astype(np.float64)
    B = 2.0 * np.eye(12, dtype=np.float64)
    B[0] = np.ones(12, dtype=np.float64)
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, reps, pin_first_coset=True)
    return L, C_n


def build_P13a(a: float = 1.0) -> tuple[np.ndarray, np.ndarray]:
    """Leech-Sloane P13a(a) (n = 13, K = 72): 13D record sphere packing (a=1.0: kiss=1130, delta=9/256)."""
    julin, _ = gen_julin12_code()
    reps = julin[julin[:, 0] == 0].astype(np.float64)
    # Base lattice <2Z^12 x {0}, (1^12, 0), (1/2^12, a)>: det = 2^11 * a = 2048 * a.
    B = np.zeros((13, 13), dtype=np.float64)
    for i in range(1, 12):
        B[i, i] = 2.0
    B[0, :12] = 1.0
    B[12, :12] = 0.5
    B[12, 12] = float(a)
    T = np.zeros((reps.shape[0], 13), dtype=np.float64)
    T[:, :12] = reps
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C_n


# ============================================================================
# 2. D_n^+(a), Multi-Coset D_n, A_n, E_6, E_7, E_8, K_12 Non-Group Unions
# ============================================================================

def gen_An(n: int) -> np.ndarray:
    """Standard A_n row basis in R^n via Gram Cholesky of A_n Cartan matrix."""
    G = np.eye(n, dtype=np.float64) * 2.0
    for i in range(n - 1):
        G[i, i + 1] = -1.0
        G[i + 1, i] = -1.0
    return np.linalg.cholesky(G)


def gen_E6() -> np.ndarray:
    """Standard E_6 root lattice row basis (det = sqrt(3), Gram det = 3, min norm^2 = 2)."""
    G = np.array(
        [
            [2, -1, 0, 0, 0, 0],
            [-1, 2, -1, 0, 0, 0],
            [0, -1, 2, -1, 0, -1],
            [0, 0, -1, 2, -1, 0],
            [0, 0, 0, -1, 2, 0],
            [0, 0, -1, 0, 0, 2],
        ],
        dtype=np.float64,
    )
    return np.linalg.cholesky(G)


def gen_E7() -> np.ndarray:
    """Standard E_7 root lattice row basis (Gram det = 2, min norm^2 = 2)."""
    G = np.array(
        [
            [2, -1, 0, 0, 0, 0, 0],
            [-1, 2, -1, 0, 0, 0, 0],
            [0, -1, 2, -1, 0, 0, -1],
            [0, 0, -1, 2, -1, 0, 0],
            [0, 0, 0, -1, 2, -1, 0],
            [0, 0, 0, 0, -1, 2, 0],
            [0, 0, -1, 0, 0, 0, 2],
        ],
        dtype=np.float64,
    )
    return np.linalg.cholesky(G)


def build_Dn_plus_periodic(
    n: int,
    a_last: float = 1.0,
    shift_vec: np.ndarray | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """2-coset periodic union D_n(a) U (D_n(a) + shift).

    For odd n and default shift = (1/2)^n, this is the exact non-lattice D_n^+(a)
    (e.g. Agrell-Eriksson 1998 D_7^+, D_9^+, Conway-Sloane fluid diamond packing).
    """
    B = gen_Dn(n).astype(np.float64)
    if a_last != 1.0:
        B[:, -1] *= float(a_last)
    if shift_vec is None:
        t1 = np.full(n, 0.5, dtype=np.float64)
        t1[-1] *= float(a_last)
    else:
        t1 = np.asarray(shift_vec, dtype=np.float64).copy()
    T = np.vstack([np.zeros(n, dtype=np.float64), t1])
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C_n


def build_Dn_3coset_nonlattice(n: int, variant: int = 0) -> tuple[np.ndarray, np.ndarray]:
    """3-coset non-group periodic union inside D_n^* / D_n (order 4 -> K=3 is ALWAYS non-lattice!)."""
    B = gen_Dn(n).astype(np.float64)
    h1 = np.full(n, 0.5, dtype=np.float64)
    h2 = np.zeros(n, dtype=np.float64)
    h2[0] = 1.0
    h3 = h1.copy()
    h3[0] = -0.5
    T = np.vstack([np.zeros(n), h1, h2]) if variant == 0 else np.vstack([np.zeros(n), h1, h3])
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C_n


def gen_Lambda15_dual() -> np.ndarray:
    """Exact 15D dual laminated lattice Lambda_15^* via BW_16 perp to minimal dual vector (Gram det 512)."""
    B_bw = gen_BW16()
    B_dual_lll, _ = lll_reduce(np.linalg.inv(B_bw).T)
    norms = np.sum(B_dual_lll ** 2, axis=1)
    v = B_dual_lll[int(np.argmin(norms))]
    w = np.rint(B_bw @ v).astype(np.int64)
    # Exact unimodular row operations reducing primitive integer vector w to [1, 0, ..., 0]^T
    m = len(w)
    U = np.eye(m, dtype=np.int64)
    while True:
        nz = [idx for idx in range(m) if w[idx] != 0]
        if len(nz) == 1:
            p = nz[0]
            if w[p] < 0:
                w[p] = -w[p]
                U[p] = -U[p]
            if p != 0:
                w[0], w[p] = w[p], w[0]
                U[[0, p]] = U[[p, 0]]
            break
        p = min(nz, key=lambda idx: abs(int(w[idx])))
        for j in nz:
            if j != p:
                q = int(w[j] // w[p])
                w[j] -= q * w[p]
                U[j] -= q * U[p]
    # Rows 1..15 of U form an exact Z-basis of Lambda_15 = BW_16 intersect v^perp (Gram det = 512)
    B15_in_16 = U[1:].astype(np.float64) @ B_bw
    Q_sub, _ = np.linalg.qr(B15_in_16.T, mode="reduced")
    B15 = B15_in_16 @ Q_sub
    return np.linalg.inv(B15).T


def build_An_nongroup(
    n: int,
    K: int = 2,
    coset_ids: list[int] | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Non-group K-coset union of A_n inside A_n^* (A_n^*/A_n = Z_{n+1})."""
    if n < 1:
        raise ValueError(f"Dimension n must be >= 1, got {n}")
    if coset_ids is None:
        if not (1 <= K <= n + 1):
            raise ValueError(f"K must satisfy 1 <= K <= n + 1 ({n + 1}), got K={K}")
        if K == 2:
            coset_ids = [0, (n + 1) // 2]
        elif K == 3:
            coset_ids = [0, (n + 1) // 3, (2 * (n + 1)) // 3]
        else:
            coset_ids = [(k * (n + 1)) // K for k in range(K)]
    else:
        if len(coset_ids) < 1:
            raise ValueError("coset_ids must be non-empty")
    mod_ids = [int(c) % (n + 1) for c in coset_ids]
    if len(set(mod_ids)) != len(mod_ids):
        raise ValueError(f"Duplicate coset_ids modulo n+1={n + 1}: {coset_ids}")
    B = gen_An(n)
    B_dual = np.linalg.inv(B).T
    # Row 0 of B_dual generates Z_{n+1} = A_n^* / A_n!
    g = B_dual[0]
    T = np.vstack([(c * g) for c in mod_ids])
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C_n


def build_E8_stacking(
    n: int,
    K: int = 3,
    layer_scale: float = 0.85,
) -> tuple[np.ndarray, np.ndarray]:
    """Non-group K-layer stacking of E_8 into dimensions n = 9, 10, 11."""
    if n < 9 or n > 11:
        raise ValueError(f"E8 stacking expects n in 9..11, got {n}")
    B_e8 = gen_E8()
    m = n - 8
    # Equilateral deep-hole cosets in (1/2)E_8 / E_8 (all pairwise dist == 1.0 in E_8!)
    h1 = np.array([1.0, 0, 0, 0, 0, 0, 0, 0], dtype=np.float64)
    h2 = np.array([0.5, 0.5, 0.5, 0.5, 0, 0, 0, 0], dtype=np.float64)
    h3 = np.array([0, 0, 0.5, 0.5, 0.5, 0.5, 0, 0], dtype=np.float64)
    # Shallow hole of E_8 (order 3: 3*s in E_8, 2*s not in E_8 -> K=2 non-lattice!)
    s3 = np.array([2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0, 0, 0, 0, 0, 0], dtype=np.float64)

    B = np.zeros((n, n), dtype=np.float64)
    B[:8, :8] = B_e8
    if m == 1:
        B[8, 8] = float(K) * float(layer_scale)
        if K == 2:
            shifts = [np.zeros(8), s3]
        elif K == 3:
            shifts = [np.zeros(8), h1, h2]
        else:
            shifts = [np.zeros(8), h1, h2, h3][:K]
        T = np.zeros((K, n), dtype=np.float64)
        for k in range(K):
            T[k, :8] = shifts[k]
            T[k, 8] = float(k) * float(layer_scale)
    else:
        # Stack E_8 with A_m^* scaled base and non-group deep-hole cosets
        B_ext = gen_A_n_dual(m)
        B_ext = B_ext / (abs(np.linalg.det(B_ext)) ** (1.0 / m)) * (float(K) ** (1.0 / m)) * float(layer_scale)
        B[8:, 8:] = B_ext
        holes = [np.zeros(8), h1, h2, h3]
        T = np.zeros((K, n), dtype=np.float64)
        for k in range(K):
            T[k, :8] = holes[k % len(holes)]
            T[k, 8:] = (float(k) / float(K)) * np.sum(B_ext, axis=0)
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C_n


def build_K12_nongroup(
    n: int = 12,
    K: int = 2,
    layer_scale: float = 0.85,
) -> tuple[np.ndarray, np.ndarray]:
    """Non-group order-3 coset unions of Coxeter-Todd K_12 in n = 12, 13, 14."""
    B_k12 = gen_K12()
    B_dual = np.linalg.inv(B_k12).T
    # g1, g2 in K_12* have order 3 mod K_12 -> {0, g1} (K=2) and {0, g1, -g1, g2} (K=4) are non-lattices!
    g1 = B_dual[0]
    g2 = B_dual[1]
    if K == 2:
        k12_shifts = [np.zeros(12), g1]
    elif K == 3:
        # Non-group triple {0, g1, g2} (since g1 - g2 not in {0, g1, g2}!)
        k12_shifts = [np.zeros(12), g1, g2]
    else:
        k12_shifts = [np.zeros(12), g1, -g1, g2][:K]

    if n == 12:
        T = np.vstack(k12_shifts)
        L, C_n, _, _, _ = periodic_from_euclidean_shifts(B_k12, T, pin_first_coset=True)
        return L, C_n

    m = n - 12
    B = np.zeros((n, n), dtype=np.float64)
    B[:12, :12] = B_k12
    if m == 1:
        B[12, 12] = float(K) * float(layer_scale) * math.sqrt(4.0 / 3.0)
        T = np.zeros((K, n), dtype=np.float64)
        for k in range(K):
            T[k, :12] = k12_shifts[k]
            T[k, 12] = float(k) * float(layer_scale) * math.sqrt(4.0 / 3.0)
    else:
        B_ext = gen_A_n_dual(m)
        B_ext = B_ext / (abs(np.linalg.det(B_ext)) ** (1.0 / m)) * float(layer_scale) * 1.4
        B[12:, 12:] = B_ext
        T = np.zeros((K, n), dtype=np.float64)
        for k in range(K):
            T[k, :12] = k12_shifts[k]
            T[k, 12:] = (float(k) / float(K)) * B_ext[0]
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C_n


# ============================================================================
# 3. Exact BW_16* / BW_16 Deep-Hole Catalog & Non-Group Stackings (n = 16..20)
# ============================================================================

_BW16_CACHE: dict[str, Any] = {}


def get_bw16_coset_catalog() -> dict[str, Any]:
    """Compute and cache exact GF(2)^8 coset representatives of BW_16^* / BW_16.

    Finds exact norm^2 = 3 deep-hole equilateral triples {0, g1, g2} (where g1, g2, g1+g2
    all have norm^2 = 3 in BW_16) and norm^2 = 2 shallow-hole triples.
    """
    if _BW16_CACHE:
        return _BW16_CACHE

    B_bw = gen_BW16()
    B_dual = np.linalg.inv(B_bw).T
    L_bw, _, V_bw, _ = prepare_dual_lll_lower_with_transform(B_bw, normalize_vol=False)
    C_dual_in_L = np.mod((B_dual @ np.linalg.inv(B_bw)) @ V_bw.astype(np.float64), 1.0)
    bits = np.round(2.0 * C_dual_in_L).astype(np.int64) % 2

    basis: list[np.ndarray] = []
    pivs: list[int] = []
    for row in bits:
        r = row.copy()
        for b, p in zip(basis, pivs, strict=True):
            if r[p]:
                r ^= b
        nz = np.flatnonzero(r)
        if len(nz) > 0:
            basis.append(r)
            pivs.append(int(nz[0]))
    basis_arr = np.array(basis, dtype=np.int64)

    # Map every mask 0..255 -> (norm^2, z_in_L, t_euclid)
    norm_by_mask = np.zeros(256, dtype=np.float64)
    euclid_by_mask = np.zeros((256, 16), dtype=np.float64)
    # Note: z_in_L is in basis U_bw @ B_bw = L_bw @ Q_bw; let's compute Euclidean directly via B_bw!
    # Actually C_in_B = (z_in_L @ U_bw) mod 1, so t_euclid = C_in_B @ B_bw!
    _, U_bw, _, _ = prepare_dual_lll_lower_with_transform(B_bw, normalize_vol=False)
    for mask in range(256):
        vec = np.zeros(16, dtype=np.int64)
        for b in range(8):
            if (mask >> b) & 1:
                vec ^= basis_arr[b]
        z_L = 0.5 * vec.astype(np.float64)
        d2, _, _ = cpu_cvp_exact(L_bw, z_L)
        norm_by_mask[mask] = round(d2, 4)
        c_B = np.mod(z_L @ U_bw.astype(np.float64), 1.0)
        euclid_by_mask[mask] = c_B @ B_bw

    norm3_masks = [m for m in range(1, 256) if abs(norm_by_mask[m] - 3.0) < 1e-3]
    norm2_masks = [m for m in range(1, 256) if abs(norm_by_mask[m] - 2.0) < 1e-3]

    # Find an equilateral norm^2=3 triple {0, m1, m2} with m1^m2 also norm^2=3
    eq3_pair = None
    for m1 in norm3_masks:
        for m2 in norm3_masks:
            if m2 > m1 and abs(norm_by_mask[m1 ^ m2] - 3.0) < 1e-3:
                eq3_pair = (m1, m2)
                break
        if eq3_pair is not None:
            break

    # Find a 4-coset non-subgroup {0, m1, m2, m3} of norm^2=3 cosets (m1^m2^m3 != 0)
    non4_norm3 = None
    if eq3_pair is not None:
        m1, m2 = eq3_pair
        for m3 in norm3_masks:
            if m3 not in (m1, m2, m1 ^ m2) and (
                abs(norm_by_mask[m1 ^ m3] - 3.0) < 1e-3 or abs(norm_by_mask[m2 ^ m3] - 3.0) < 1e-3
            ):
                non4_norm3 = (m1, m2, m3)
                break

    # Find an equilateral norm^2=2 triple {0, n1, n2} with n1^n2 norm^2=2
    eq2_pair = None
    for n1 in norm2_masks:
        for n2 in norm2_masks:
            if n2 > n1 and abs(norm_by_mask[n1 ^ n2] - 2.0) < 1e-3:
                eq2_pair = (n1, n2)
                break
        if eq2_pair is not None:
            break

    _BW16_CACHE.update(
        {
            "B_bw": B_bw,
            "norm_by_mask": norm_by_mask,
            "euclid_by_mask": euclid_by_mask,
            "norm3_masks": norm3_masks,
            "norm2_masks": norm2_masks,
            "eq3_pair": eq3_pair,
            "non4_norm3": non4_norm3,
            "eq2_pair": eq2_pair,
        }
    )
    return _BW16_CACHE


def build_BW16_nonlattice(
    n: int,
    K: int = 3,
    variant: str = "norm3_abc",
    layer_scale: float = 0.70,
) -> tuple[np.ndarray, np.ndarray]:
    """Non-group K-coset unions & stackings of BW_16 in dimensions n = 16..20.

    Variants:
      * 'norm3_abc' (K=3): equilateral norm^2=3 deep-hole triple {0, g1, g2}
      * 'norm2_abc' (K=3): equilateral norm^2=2 shallow-hole triple {0, h1, h2}
      * 'norm3_non4' (K=4): non-subgroup 4-coset union of norm^2=3 deep holes
      * 'mix_23' (K=3): mixed {0, norm3, norm2} non-group triple
      * 'half_shift' (K=2): 2-coset non-lattice shift (1/3 * g_norm3 or non-half shift)
    """
    cat = get_bw16_coset_catalog()
    B_bw = cat["B_bw"]
    eu = cat["euclid_by_mask"]

    if variant == "norm3_abc":
        m1, m2 = cat["eq3_pair"]
        bw_shifts = [np.zeros(16), eu[m1], eu[m2]]
    elif variant == "norm2_abc":
        m1, m2 = cat["eq2_pair"]
        bw_shifts = [np.zeros(16), eu[m1], eu[m2]]
    elif variant == "norm3_non4":
        m1, m2, m3 = cat["non4_norm3"]
        bw_shifts = [np.zeros(16), eu[m1], eu[m2], eu[m3]]
    elif variant == "mix_23":
        m1 = cat["norm3_masks"][0]
        m2 = cat["norm2_masks"][0]
        bw_shifts = [np.zeros(16), eu[m1], eu[m2]]
    elif variant == "half_shift":
        m1 = cat["norm3_masks"][0]
        m2 = cat["norm2_masks"][0]
        # Non-group shift 0.5*(g1 + g2) has order 4 mod BW_16 since 2*s = g1 + g2 != 0 (m1 != m2)
        bw_shifts = [np.zeros(16), 0.5 * eu[m1] + 0.5 * eu[m2]]
    else:
        raise ValueError(f"Unknown BW16 variant: {variant}")

    K_eff = len(bw_shifts)
    if K_eff != K:
        K = K_eff

    if n == 16:
        T = np.vstack(bw_shifts)
        L, C_n, _, _, _ = periodic_from_euclidean_shifts(B_bw, T, pin_first_coset=True)
        return L, C_n

    m = n - 16
    B = np.zeros((n, n), dtype=np.float64)
    B[:16, :16] = B_bw
    if m == 1:
        # 17D layered stacking along x_17 = k * layer_scale (note: a=1 gives Lambda_17 density,
        # a ~ 0.6..0.85 matches dual-laminated Lambda_17* density!)
        B[16, 16] = float(K) * float(layer_scale)
        T = np.zeros((K, n), dtype=np.float64)
        for k in range(K):
            T[k, :16] = bw_shifts[k]
            T[k, 16] = float(k) * float(layer_scale)
    else:
        # Stack BW_16 with optimal m-dim base lattice (A_2*, D_3*, D_4)
        if m == 2:
            B_ext = gen_A_n_dual(2)
        elif m == 3:
            B_ext = gen_A_n_dual(3)
        elif m == 4:
            B_ext = gen_Dn(4)
        else:
            B_ext = np.eye(m, dtype=np.float64)
        # Scale B_ext so characteristic vector length ~ sqrt(K) * layer_scale
        B_ext = B_ext / (abs(np.linalg.det(B_ext)) ** (1.0 / m)) * (float(K) ** (1.0 / m)) * float(layer_scale) * 1.4
        B[16:, 16:] = B_ext
        T = np.zeros((K, n), dtype=np.float64)
        for k in range(K):
            T[k, :16] = bw_shifts[k]
            # Spread cosets cleanly across the m-dim torus
            frac = np.array([(k * (j + 1)) / float(K) for j in range(m)], dtype=np.float64)
            T[k, 16:] = frac @ B_ext
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C_n


# ============================================================================
# 4. Non-Group Glued Products & Sublattice-Buckled SOTA Lattices
# ============================================================================

def build_nongroup_glued_product(
    B1: np.ndarray,
    B2: np.ndarray,
    K: int = 3,
    scale2: float = 1.0,
    glue_pairs: list[tuple[np.ndarray, np.ndarray]] | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Build a non-group K-coset glued product of two lattices (B1 x scale2*B2).

    If `glue_pairs` is None, automatically extracts nontrivial dual-lattice glue vectors
    from B1^* and B2^* to create a non-group K-coset subset.
    """
    n1 = B1.shape[0]
    n2 = B2.shape[0]
    n = n1 + n2
    B1_u = B1 / (abs(np.linalg.det(B1)) ** (1.0 / n1))
    B2_u = (B2 / (abs(np.linalg.det(B2)) ** (1.0 / n2))) * float(scale2)
    B = np.zeros((n, n), dtype=np.float64)
    B[:n1, :n1] = B1_u
    B[n1:, n1:] = B2_u

    if glue_pairs is not None:
        T = np.zeros((len(glue_pairs), n), dtype=np.float64)
        for k, (g1, g2) in enumerate(glue_pairs):
            T[k, :n1] = g1
            T[k, n1:] = g2
    else:
        def _extract_distinct_shifts(B_sub: np.ndarray, need: int) -> list[np.ndarray]:
            L_sub, _, V_sub, _ = prepare_dual_lll_lower_with_transform(B_sub, normalize_vol=False)
            B_inv = np.linalg.inv(B_sub)
            D_sub = B_inv.T
            cands: list[tuple[float, np.ndarray]] = []
            # 1. Dual lattice basis vectors (glue vectors in B_sub^* / B_sub)
            for row in D_sub:
                z_L = wrap_unit_torus((row @ B_inv) @ V_sub.astype(np.float64))
                d2, _, _ = cpu_cvp_exact(L_sub, z_L)
                if d2 > 1e-4:
                    cands.append((d2, row.copy()))
            # 2. Half-basis & deep-hole combinations (essential for unimodular factors like E_8!)
            m_sub = B_sub.shape[0]
            for i in range(min(m_sub, 4)):
                v = 0.5 * B_sub[i]
                z_L = wrap_unit_torus((v @ B_inv) @ V_sub.astype(np.float64))
                d2, _, _ = cpu_cvp_exact(L_sub, z_L)
                if d2 > 1e-4:
                    cands.append((d2, v))
            v_all = 0.5 * np.sum(B_sub, axis=0)
            z_L = wrap_unit_torus((v_all @ B_inv) @ V_sub.astype(np.float64))
            d2, _, _ = cpu_cvp_exact(L_sub, z_L)
            if d2 > 1e-4:
                cands.append((d2, v_all))
            # Sort by largest distance from Lambda (deepest holes first) and pick distinct cosets!
            cands.sort(key=lambda x: -x[0])
            picked: list[np.ndarray] = []
            for _, v in cands:
                is_dup = False
                for prev in picked:
                    z_d = wrap_unit_torus(((v - prev) @ B_inv) @ V_sub.astype(np.float64))
                    dd2, _, _ = cpu_cvp_exact(L_sub, z_d)
                    if dd2 < 1e-4:
                        is_dup = True
                        break
                if not is_dup:
                    picked.append(v)
                if len(picked) >= need:
                    break
            while len(picked) < need:
                idx = len(picked)
                picked.append((0.3333333333333333 * (idx + 1)) * B_sub[idx % m_sub])
            return picked

        s1 = _extract_distinct_shifts(B1_u, max(K - 1, 2))
        s2 = _extract_distinct_shifts(B2_u, max(K - 1, 2))
        T = np.zeros((K, n), dtype=np.float64)
        for k in range(1, K):
            T[k, :n1] = s1[(k - 1) % len(s1)]
            T[k, n1:] = s2[(k - 1) % len(s2)]
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C_n


def build_sublattice_from_lattice(
    B_lat: np.ndarray,
    K: int = 2,
    row_idx: int = 0,
    eps_shift: float = 0.0,
    seed: int = 0,
) -> tuple[np.ndarray, np.ndarray]:
    """Decompose a single lattice Lambda into K exact cosets of an index-K sublattice M subset Lambda.

    At eps_shift == 0.0, P = Union_{k<K} (M + c_k) == Lambda IDENTICALLY (same Voronoi cells,
    same G!). For eps_shift > 0.0, perturbs cosets k >= 1 to break subgroup closure and test
    whether periodic non-lattice buckling strictly beats the single lattice Lambda.
    """
    L_lat, _, _, _ = prepare_dual_lll_lower_with_transform(B_lat, normalize_vol=True)
    n = L_lat.shape[0]
    r = row_idx % n
    # Index-K sublattice M obtained by scaling row r by K: Lambda = Union_{k=0}^{K-1} (M + (k/K)*M[r])
    B_sub = L_lat.copy()
    B_sub[r] *= float(K)
    C_sub = np.zeros((K, n), dtype=np.float64)
    for k in range(1, K):
        C_sub[k, r] = float(k) / float(K)
    if eps_shift > 0.0:
        rng = np.random.default_rng(seed)
        pert = rng.standard_normal((K - 1, n))
        pert /= np.maximum(np.linalg.norm(pert, axis=1, keepdims=True), 1e-12)
        C_sub[1:] = wrap_unit_torus(C_sub[1:] + float(eps_shift) * pert)
    L, C_n, _, _, _ = normalize_periodic(B_sub, C_sub, pin_first_coset=True)
    return L, C_n


def build_sota_lattice_n17_20(n: int) -> np.ndarray:
    """Construct our certified v1.1.0 single-lattice record generator for n = 17..20."""
    s_map = {17: 1.08691, 18: 1.03420, 19: 1.01870, 20: 1.0}
    if n not in s_map:
        raise ValueError(f"Expected n in 17..20, got {n}")
    if n == 20:
        return gen_laminated_from_leech(20, dual=True)
    B_base, P_alg = gen_laminated_with_octad_projector(n, dual=True)
    T = build_octad_deformation(P_alg, s_map[n])
    return B_base @ T


def build_random_periodic_seeds(
    n: int,
    K: int,
    num_seeds: int,
    seed: int = 42,
) -> tuple[np.ndarray, np.ndarray]:
    """Generate `num_seeds` diverse, well-conditioned (L, C) seeds for batched Joint (L, t) MM."""
    rng = np.random.default_rng(seed)
    L_list: list[np.ndarray] = []
    C_list: list[np.ndarray] = []

    base_generators = [gen_Dn(n), gen_A_n_dual(n), np.eye(n, dtype=np.float64)]
    if n % 2 == 0 and n >= 8:
        base_generators.append(gen_Dn_plus(n))
    if n == 12:
        base_generators.append(gen_K12())
    if n == 16:
        base_generators.append(gen_BW16())

    for idx in range(num_seeds):
        if idx % 3 == 0:
            # Perturbed structured lattice
            B0 = base_generators[idx % len(base_generators)].copy()
            M = rng.standard_normal((n, n)) * 0.12
            B = B0 @ (np.eye(n) + M)
        elif idx % 3 == 1:
            # Pure random Gaussian basis
            B = rng.standard_normal((n, n))
            if abs(np.linalg.det(B)) < 1e-4:
                B += 0.5 * np.eye(n)
        else:
            # Structured lattice + near-deep-hole shifts
            B = base_generators[idx % len(base_generators)].copy()
            B = B @ np.diag(np.exp(rng.standard_normal(n) * 0.08))

        C = np.zeros((K, n), dtype=np.float64)
        if idx % 4 == 0:
            # Perturbed half-integer / rational shifts (great for finding non-lattice basins!)
            for k in range(1, K):
                C[k] = wrap_unit_torus(
                    rng.choice([0.0, 0.25, 0.5, 0.75, 1.0 / 3.0, 2.0 / 3.0], size=n)
                    + rng.normal(0.0, 0.06, size=n)
                )
        else:
            C[1:] = rng.uniform(0.0, 1.0, size=(K - 1, n))

        L_n, C_n, _, _, _ = normalize_periodic(B, C, pin_first_coset=True)
        L_list.append(L_n)
        C_list.append(C_n)

    return np.stack(L_list, axis=0), np.stack(C_list, axis=0)


# ============================================================================
# 4B. Breakthrough Non-Lattice Periodic Quantizer Families (Track 1B)
#     1. Swapped-Glue Non-Group Products D_a (+)sw D_b (K = 4, n = 7, 9, 10, 11)
#     2. GF(4)-Coded Mixed Products ([4,2,3]_4 MDS, [5,3,3]_4 Hamming, [6,3,4]_4 Hexacode)
#     3. Stabilizer-Compressed Nordstrom-Robinson (16, 256, 6) Construction-A Family
#     4. Codimension-1 ABC Deep-Hole Stackings (n = 18..20)
# ============================================================================

_GF4_MUL: list[list[int]] = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]
_SWAP12: dict[int, int] = {0: 0, 1: 2, 2: 1, 3: 3}
_NR16_CACHE: dict[str, Any] | None = None


def _dn_block_and_glues(m: int, scale: float = 1.0) -> tuple[np.ndarray, list[np.ndarray]]:
    """Return (scale * D_m, [g0, g1, g2, g3]) for canonical D_m*/D_m representatives."""
    B = gen_Dn(m).astype(np.float64) * float(scale)
    g0 = np.zeros(m, dtype=np.float64)
    g1 = np.full(m, 0.5 * float(scale), dtype=np.float64)
    g2 = np.zeros(m, dtype=np.float64)
    g2[0] = float(scale)
    g3 = g1.copy()
    g3[0] = -0.5 * float(scale)
    return B, [g0, g1, g2, g3]


def _block_and_4glues(kind: str, scale: float = 1.0) -> tuple[np.ndarray, list[np.ndarray]]:
    """Return (B, [g0, g1, g2, g3]) normalized to lambda_1^2 == 2.0 at scale == 1.0."""
    if kind == "A2":
        s2 = math.sqrt(2.0) * float(scale)
        B = s2 * np.array(
            [[1.0, 0.0], [0.5, math.sqrt(3.0) / 2.0]],
            dtype=np.float64,
        )
        return B, [
            np.zeros(2, dtype=np.float64),
            0.5 * B[0],
            0.5 * B[1],
            0.5 * (B[0] - B[1]),
        ]
    if kind.startswith("D"):
        return _dn_block_and_glues(int(kind[1:]), scale=scale)
    raise ValueError(f"Unsupported 4-glue block kind: {kind!r}")


def build_Da_Db_swapped_glue(
    a: int,
    b: int,
    scale_b: float = 1.0,
) -> tuple[np.ndarray, np.ndarray]:
    """Build K=4 swapped-glue periodic quantizer D_a (+)sw (scale_b * D_b).

    Uses the 4 glue pairs P4s = {(0,0), (1,2), (2,1), (3,3)} in (D_a*/D_a) x (D_b*/D_b).
    Whenever at least one of (a, b) is odd, D_odd*/D_odd ~= Z_4 (not Z_2^2), so P4s is
    algebraically non-closed (guaranteed non-lattice) while keeping all 6 pairwise coset
    squared distances strictly above lambda_1^2(D_m) = 2.0.
    """
    if a < 2 or b < 2:
        raise ValueError(f"build_Da_Db_swapped_glue requires a >= 2 and b >= 2, got ({a}, {b})")
    if not math.isfinite(scale_b) or scale_b <= 0.0:
        raise ValueError(f"scale_b must be finite and > 0, got {scale_b}")
    Ba, ga = _dn_block_and_glues(a, scale=1.0)
    Bb, gb = _dn_block_and_glues(b, scale=scale_b)
    n = a + b
    B = np.zeros((n, n), dtype=np.float64)
    B[:a, :a] = Ba
    B[a:, a:] = Bb
    pairs = [(0, 0), (1, 2), (2, 1), (3, 3)]
    T = np.zeros((4, n), dtype=np.float64)
    for k, (ia, ib) in enumerate(pairs):
        T[k, :a] = ga[ia]
        T[k, a:] = gb[ib]
    L, C, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C


def gen_gf4_code(code_name: str) -> list[tuple[int, ...]]:
    """Return exact linear GF(4) codewords over {0, 1, 2, 3}.

    Supported codes:
      - 'mds423':  [4, 2, 3]_4 MDS code (K = 16, min_d = 3)
      - 'ham533':  [5, 3, 3]_4 perfect Hamming code (K = 64, min_d = 3, covering radius = 1)
      - 'hex634':  [6, 3, 4]_4 self-dual Hexacode (K = 64, min_d = 4)
    """
    if code_name == "mds423":
        return [
            (a, b, a ^ b, a ^ _GF4_MUL[2][b])
            for a in range(4)
            for b in range(4)
        ]
    if code_name == "ham533":
        return [
            (a ^ b ^ c, a ^ _GF4_MUL[2][b] ^ _GF4_MUL[3][c], a, b, c)
            for a in range(4)
            for b in range(4)
            for c in range(4)
        ]
    if code_name == "hex634":
        G = [[1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 2, 3], [0, 0, 1, 1, 3, 2]]
        return [
            tuple(
                _GF4_MUL[a][G[0][j]] ^ _GF4_MUL[b][G[1][j]] ^ _GF4_MUL[c][G[2][j]]
                for j in range(6)
            )
            for a in range(4)
            for b in range(4)
            for c in range(4)
        ]
    raise ValueError(f"Unknown GF(4) code: {code_name!r}")


def build_gf4_coded_product(
    block_kinds: list[str],
    code_name: str,
    scales: list[float] | None = None,
    swap_mask: tuple[int, ...] | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Glue mixed 4-coset blocks ('A2', 'D2', 'D3', 'D4', 'D5') using a GF(4) linear code.

    Whenever at least one block has quotient Z_4 (such as D_3 or D_5), the GF(4) ~= Z_2^2
    codeword set is algebraically non-closed in the quotient group, yielding a genuine
    non-lattice periodic quantizer with guaranteed high minimum coset separation.
    """
    code = gen_gf4_code(code_name)
    m_blocks = len(block_kinds)
    if len(code[0]) != m_blocks:
        raise ValueError(
            f"Code {code_name!r} has length {len(code[0])}, got {m_blocks} blocks"
        )
    sc = [1.0] * m_blocks if scales is None else [float(x) for x in scales]
    sm = (0,) * m_blocks if swap_mask is None else tuple(int(x) for x in swap_mask)
    blocks = [_block_and_4glues(k, s) for k, s in zip(block_kinds, sc, strict=True)]
    n = sum(B.shape[0] for B, _ in blocks)
    B_all = np.zeros((n, n), dtype=np.float64)
    off = 0
    for B_blk, _ in blocks:
        d = B_blk.shape[0]
        B_all[off : off + d, off : off + d] = B_blk
        off += d
    T = np.zeros((len(code), n), dtype=np.float64)
    for k, cw in enumerate(code):
        off = 0
        for fi, ((B_blk, glues), sym) in enumerate(zip(blocks, cw, strict=True)):
            d = B_blk.shape[0]
            gidx = _SWAP12[sym] if sm[fi] else sym
            T[k, off : off + d] = glues[gidx]
            off += d
    L, C, _, _, _ = periodic_from_euclidean_shifts(B_all, T, pin_first_coset=True)
    return L, C


def _lattice_from_binary_linear_code(code_words: np.ndarray) -> np.ndarray:
    """Exact Construction-A integer basis of (2 Z^n + C) for a binary linear code C."""
    n = code_words.shape[1]
    mat = code_words.copy() % 2
    pivots: list[int] = []
    basis_rows: list[np.ndarray] = []
    for col in range(n):
        found = -1
        for r in range(len(basis_rows), mat.shape[0]):
            if mat[r, col] == 1:
                found = r
                break
        if found >= 0:
            mat[[len(basis_rows), found]] = mat[[found, len(basis_rows)]]
            row = mat[len(basis_rows)].copy()
            for r in range(mat.shape[0]):
                if r != len(basis_rows) and mat[r, col] == 1:
                    mat[r] ^= row
            basis_rows.append(row)
            pivots.append(col)
    pivot_set = set(pivots)
    B = np.zeros((n, n), dtype=np.float64)
    idx = 0
    for row in basis_rows:
        B[idx] = row.astype(np.float64)
        idx += 1
    for col in range(n):
        if col not in pivot_set:
            B[idx, col] = 2.0
            idx += 1
    return B


def get_nordstrom_robinson_pack() -> dict[str, Any]:
    """Construct and verify exact Nordstrom-Robinson (16, 256, 6) code via Z_4-Octacode.

    Returns cached dictionary containing:
      - nr16: [256, 16] int64 exact nonlinear binary code (min_d_H == 6, A = 1+112x^6+30x^8+112x^10+x^16)
      - stab: [32, 16] int64 exact RM(1, 4) binary translation stabilizer
      - nr_reps: [8, 16] int64 exact coset representatives of NR16 / RM(1, 4)
      - B_rm14: [16, 16] float64 exact Construction-A basis of 2 Z^{16} + RM(1, 4)
      - translates: list of 8 [16] int64 shifts partitioning RM(2, 4) into 8 disjoint NR16 copies
    """
    global _NR16_CACHE
    if _NR16_CACHE is not None:
        return _NR16_CACHE

    nr16: np.ndarray | None = None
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
                G = np.array(rows, dtype=np.int64)
                cws = []
                min_lee = 99
                for a in range(4):
                    for b in range(4):
                        for c in range(4):
                            for d in range(4):
                                v = (a * G[0] + b * G[1] + c * G[2] + d * G[3]) % 4
                                if a or b or c or d:
                                    min_lee = min(
                                        min_lee, int(np.sum(np.minimum(v, 4 - v)))
                                    )
                                cws.append(v)
                if min_lee == 6:
                    gray = {0: (0, 0), 1: (0, 1), 2: (1, 1), 3: (1, 0)}
                    nr16 = np.array(
                        [[bit for sym in cw for bit in gray[int(sym)]] for cw in cws],
                        dtype=np.int64,
                    )
                    break
            if nr16 is not None:
                break
        if nr16 is not None:
            break

    if nr16 is None:
        raise RuntimeError("Failed to construct Z_4-Octacode / Nordstrom-Robinson code")

    nr_set = {tuple(r.tolist()) for r in nr16}
    stab = np.array(
        [r for r in nr16 if all(tuple((x ^ r).tolist()) in nr_set for x in nr16)],
        dtype=np.int64,
    )
    if stab.shape != (32, 16):
        raise RuntimeError(f"Expected RM(1,4) stabilizer of size 32, got {stab.shape}")

    nr_reps_list: list[np.ndarray] = []
    covered: set[tuple[int, ...]] = set()
    for r in nr16:
        rt = tuple(r.tolist())
        if rt not in covered:
            nr_reps_list.append(r)
            for s in stab:
                covered.add(tuple((r ^ s).tolist()))
    nr_reps = np.array(nr_reps_list, dtype=np.int64)

    # F_2-span(NR16) = RM(2, 4) (dim 11, size 2048, min_d == 4)
    mat = nr16.copy() % 2
    basis: list[np.ndarray] = []
    for col in range(16):
        found = -1
        for r in range(len(basis), mat.shape[0]):
            if mat[r, col] == 1:
                found = r
                break
        if found >= 0:
            mat[[len(basis), found]] = mat[[found, len(basis)]]
            row = mat[len(basis)].copy()
            for r in range(len(basis) + 1, mat.shape[0]):
                if mat[r, col] == 1:
                    mat[r] ^= row
            basis.append(row)
    basis_arr = np.array(basis, dtype=np.int64)
    span_vecs = np.zeros((1 << len(basis_arr), 16), dtype=np.int64)
    for mask in range(1, 1 << len(basis_arr)):
        lsb = (mask & -mask).bit_length() - 1
        span_vecs[mask] = span_vecs[mask ^ (1 << lsb)] ^ basis_arr[lsb]

    coset_id: dict[tuple[int, ...], int] = {}
    coset_reps: list[np.ndarray] = []
    for v in span_vecs:
        vt = tuple(v.tolist())
        if vt not in coset_id:
            cid = len(coset_reps)
            coset_reps.append(v)
            for s in stab:
                coset_id[tuple((v ^ s).tolist())] = cid
    nr_cids = {coset_id[tuple(r.tolist())] for r in nr_reps}
    used = set(nr_cids)
    translates = [np.zeros(16, dtype=np.int64)]
    for v in coset_reps:
        sh = {coset_id[tuple((r ^ v).tolist())] for r in nr_reps}
        if not (sh & used):
            translates.append(v)
            used |= sh
    if len(translates) != 8:
        raise RuntimeError(f"Expected 8 NR16 translates tiling RM(2,4), got {len(translates)}")

    B_rm14 = _lattice_from_binary_linear_code(stab)
    _NR16_CACHE = {
        "nr16": nr16,
        "stab": stab,
        "nr_reps": nr_reps,
        "B_rm14": B_rm14,
        "translates": translates,
    }
    return _NR16_CACHE


def compress_binary_constA(
    code_words: np.ndarray,
    extra_scale: np.ndarray | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Exact Construction-A (2 Z^n + C) compressed by its binary translation stabilizer S.

    Identical Euclidean point set to (2 Z^n + C), but with K = |C| / |S| (often 16x-32x
    fewer cosets) and exact unit-average-covolume normalization det(L)/K == 1.
    """
    cw = np.asarray(code_words, dtype=np.int64)
    if cw.ndim != 2 or cw.shape[0] < 1 or cw.shape[1] < 1:
        raise ValueError(f"code_words must be non-empty 2D binary array, got shape {cw.shape}")
    if not np.all((cw == 0) | (cw == 1)):
        raise ValueError("code_words must contain strictly binary entries in {0, 1}")
    C0 = cw ^ cw[0:1]
    c_set = {tuple(r.tolist()) for r in C0}
    if len(c_set) != C0.shape[0]:
        raise ValueError(f"code_words contains duplicate rows ({C0.shape[0]} rows, {len(c_set)} unique)")
    stab = np.array(
        [r for r in C0 if all(tuple((x ^ r).tolist()) in c_set for x in C0)],
        dtype=np.int64,
    )
    reps_list: list[np.ndarray] = []
    seen: set[tuple[int, ...]] = set()
    for r in C0:
        rt = tuple(r.tolist())
        if rt not in seen:
            reps_list.append(r)
            for s in stab:
                seen.add(tuple((r ^ s).tolist()))
    reps = np.array(reps_list, dtype=np.float64)
    B = _lattice_from_binary_linear_code(stab)
    if extra_scale is not None:
        B = B * extra_scale[None, :]
        reps = reps * extra_scale[None, :]
    L, C_n, _, _, _ = periodic_from_euclidean_shifts(B, reps, pin_first_coset=True)
    return L, C_n


def _build_nr16_glued_block(
    B_extra: np.ndarray,
    glues_extra: list[np.ndarray],
) -> tuple[np.ndarray, np.ndarray]:
    """Glue len(glues_extra) disjoint translates of NR16 onto B_extra (compressed over RM(1,4))."""
    pack = get_nordstrom_robinson_pack()
    B_rm14 = pack["B_rm14"]
    nr_reps = pack["nr_reps"]
    translates = pack["translates"]
    m = B_extra.shape[0]
    B = np.zeros((16 + m, 16 + m), dtype=np.float64)
    B[:16, :16] = B_rm14
    B[16:, 16:] = B_extra
    shifts = []
    for j, g in enumerate(glues_extra):
        v = translates[j]
        for r in nr_reps:
            t = np.zeros(16 + m, dtype=np.float64)
            t[:16] = (r ^ v).astype(np.float64)
            t[16:] = g
            shifts.append(t)
    L, C, _, _, _ = periodic_from_euclidean_shifts(
        B, np.array(shifts, dtype=np.float64), pin_first_coset=True
    )
    return L, C


def build_nr_constA_compressed(
    variant: str,
    param: float = 1.0,
) -> tuple[np.ndarray, np.ndarray]:
    """Build exact stabilizer-compressed Nordstrom-Robinson Construction-A non-lattices (n=14..20)."""
    pack = get_nordstrom_robinson_pack()
    nr16 = pack["nr16"]

    if variant == "NR14_ps128_d5":
        return compress_binary_constA(nr16[nr16[:, 15] == 0, :14])
    if variant == "NR15_short128_d6":
        return compress_binary_constA(nr16[nr16[:, 15] == 0, :15])
    if variant == "NR15_punc256_d5":
        return compress_binary_constA(nr16[:, :15])
    if variant == "NR16_256_d6":
        return compress_binary_constA(nr16)
    if variant == "NR17_2L":
        h = float(param)
        return _build_nr16_glued_block(
            np.array([[2.0 * h]], dtype=np.float64),
            [np.array([0.0]), np.array([h])],
        )
    if variant == "NR17_3L":
        h = float(param)
        return _build_nr16_glued_block(
            np.array([[3.0 * h]], dtype=np.float64),
            [np.array([0.0]), np.array([h]), np.array([2.0 * h])],
        )
    if variant == "NR18_A2_4cos":
        s = float(param)
        B_a2 = 2.0 * s * np.array([[1.0, 0.0], [0.5, math.sqrt(3.0) / 2.0]], dtype=np.float64)
        g_a2 = [np.zeros(2), 0.5 * B_a2[0], 0.5 * B_a2[1], 0.5 * (B_a2[0] - B_a2[1])]
        return _build_nr16_glued_block(B_a2, g_a2)
    if variant == "NR18_A2_7cos":
        s = float(param)
        e1 = np.array([1.0, 0.0])
        e2 = np.array([0.5, math.sqrt(3.0) / 2.0])
        B_a2_7 = s * np.vstack([2.0 * e1 + e2, -e1 + 3.0 * e2])
        glues_7 = [s * g for g in (np.zeros(2), e1, -e1, e2, -e2, e1 - e2, e2 - e1)]
        return _build_nr16_glued_block(B_a2_7, glues_7)
    if variant == "NR19_BCC8":
        s = float(param)
        B_bcc = np.array(
            [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.5, 0.5, 0.5]], dtype=np.float64
        )
        glues_8 = [
            s * (a * B_bcc[0] + b * B_bcc[1] + c * B_bcc[2])
            for a in (0, 1)
            for b in (0, 1)
            for c in (0, 1)
        ]
        return _build_nr16_glued_block(2.0 * s * B_bcc, glues_8)
    if variant == "NR20_D4_8cos":
        s = float(param)
        B_2z4 = 2.0 * s * np.eye(4, dtype=np.float64)
        glues_8 = [
            s * np.array([a, b, c, a ^ b ^ c], dtype=np.float64)
            for a in (0, 1)
            for b in (0, 1)
            for c in (0, 1)
        ]
        return _build_nr16_glued_block(B_2z4, glues_8)
    raise ValueError(f"Unknown NR16 Construction-A variant: {variant!r}")


def build_codim1_abc_stacking(
    B_base: np.ndarray,
    h_layer: float = 0.72,
    seed: int = 0,
) -> tuple[np.ndarray, np.ndarray]:
    """Build codimension-1 ABC 3-layer deep-hole periodic stacking of B_base in dim n+1."""
    L_base, _, _, _ = prepare_dual_lll_lower_with_transform(B_base, normalize_vol=True)
    n0 = L_base.shape[0]
    rng = np.random.default_rng(seed)
    Z = rng.uniform(0.0, 1.0, size=(8192, n0))
    U = np.zeros_like(Z)
    for k in range(n0 - 1, -1, -1):
        c = Z[:, k].copy()
        if k < n0 - 1:
            c = c - ((U[:, k + 1 :] - Z[:, k + 1 :]) @ L_base[k + 1 :, k]) / L_base[k, k]
        U[:, k] = np.rint(c)
    D2 = np.sum(((U - Z) @ L_base) ** 2, axis=1)
    top_idx = np.argsort(-D2)[:64]
    cand = Z[top_idx]
    best_score = -1.0
    best_pair = (cand[0], cand[1])
    for i in range(48):
        for j in range(i + 1, 48):
            dz = np.mod(cand[i] - cand[j], 1.0)
            u = np.zeros(n0, dtype=np.float64)
            for k in range(n0 - 1, -1, -1):
                c_val = dz[k]
                if k < n0 - 1:
                    c_val -= float(np.dot(u[k + 1 :] - dz[k + 1 :], L_base[k + 1 :, k])) / L_base[k, k]
                u[k] = round(c_val)
            d12 = float(np.sum(((u - dz) @ L_base) ** 2))
            sc = min(float(D2[top_idx[i]]), float(D2[top_idx[j]]), d12)
            if sc > best_score:
                best_score = sc
                best_pair = (cand[i], cand[j])
    B = np.zeros((n0 + 1, n0 + 1), dtype=np.float64)
    B[:n0, :n0] = L_base
    B[n0, n0] = 3.0 * float(h_layer)
    T = np.zeros((3, n0 + 1), dtype=np.float64)
    T[1, :n0] = best_pair[0] @ L_base
    T[1, n0] = float(h_layer)
    T[2, :n0] = best_pair[1] @ L_base
    T[2, n0] = 2.0 * float(h_layer)
    L, C, _, _, _ = periodic_from_euclidean_shifts(B, T, pin_first_coset=True)
    return L, C


# ============================================================================
# 5. Dimension-Indexed Curated Non-Lattice Zoo (n = 7, 9..20)
# ============================================================================

def build_dimension_zoo(n: int) -> dict[str, tuple[np.ndarray, np.ndarray]]:
    """Return curated algebraic periodic non-lattice seeds {name: (L, C)} for dimension n."""
    zoo: dict[str, tuple[np.ndarray, np.ndarray]] = {}

    # 1. Odd-n D_n^+(a) non-lattices (K = 2)
    if n % 2 == 1:
        zoo[f"D{n}_plus"] = build_Dn_plus_periodic(n, a_last=1.0)
        zoo[f"D{n}_plus_a090"] = build_Dn_plus_periodic(n, a_last=0.90)
        zoo[f"D{n}_plus_a110"] = build_Dn_plus_periodic(n, a_last=1.10)
    else:
        # Even n: perturbed non-half shift on D_n (K=2 non-lattice)
        t_pert = np.full(n, 0.5, dtype=np.float64)
        t_pert[0] = 0.25
        zoo[f"D{n}_shift_nonlat"] = build_Dn_plus_periodic(n, shift_vec=t_pert)

    # 2. Universal D_n 3-coset non-group (K = 3, non-subgroup of D_n*/D_n)
    zoo[f"D{n}_3coset_v0"] = build_Dn_3coset_nonlattice(n, variant=0)
    zoo[f"D{n}_3coset_v1"] = build_Dn_3coset_nonlattice(n, variant=1)

    # 3. Universal A_n non-group cosets
    if (n + 1) % 2 != 0:
        zoo[f"A{n}_2coset_ng"] = build_An_nongroup(n, K=2)
    if (n + 1) % 3 != 0:
        zoo[f"A{n}_3coset_ng"] = build_An_nongroup(n, K=3)

    # 4. Famous sphere-packing periodic non-lattices & Track 1B breakthrough families
    if n == 7:
        zoo["D4xD3_P4s"] = build_Da_Db_swapped_glue(4, 3)
    elif n == 9:
        zoo["D5xD4_P4s"] = build_Da_Db_swapped_glue(5, 4)
        zoo["E8_stack_K2_s3"] = build_E8_stacking(9, K=2, layer_scale=0.80)
        zoo["E8_stack_K3_h"] = build_E8_stacking(9, K=3, layer_scale=0.80)
    elif n == 10:
        zoo["D5xD5_P4s"] = build_Da_Db_swapped_glue(5, 5)
        zoo["P10c_Best40"] = build_P10c()
        zoo["E8_stack_K3_h"] = build_E8_stacking(10, K=3, layer_scale=0.85)
        zoo["D5xD5_3coset_ng"] = build_nongroup_glued_product(gen_Dn(5), gen_Dn(5), K=3)
    elif n == 11:
        zoo["D6xD5_P4s"] = build_Da_Db_swapped_glue(6, 5)
        zoo["P11a_Julin72"] = build_P11a()
        zoo["E8_stack_K3_h"] = build_E8_stacking(11, K=3, layer_scale=0.85)
        zoo["D6xD5_3coset_ng"] = build_nongroup_glued_product(gen_Dn(6), gen_Dn(5), K=3)
    elif n == 12:
        zoo["D3x4_mds423_sw1"] = build_gf4_coded_product(
            ["D3", "D3", "D3", "D3"], "mds423", swap_mask=(1, 0, 0, 0)
        )
        zoo["P12a_Julin72"] = build_P12a()
        zoo["K12_2coset_ng"] = build_K12_nongroup(12, K=2)
        zoo["K12_3coset_ng"] = build_K12_nongroup(12, K=3)
        zoo["D6xD6_3coset_ng"] = build_nongroup_glued_product(gen_Dn(6), gen_Dn(6), K=3)
        zoo["E6xE6_2coset_ng"] = build_nongroup_glued_product(gen_E6(), gen_E6(), K=2)
        zoo["E6xE6_4coset_ng"] = build_nongroup_glued_product(gen_E6(), gen_E6(), K=4)
    elif n == 13:
        zoo["D4_D3x3_mds423_sw4"] = build_gf4_coded_product(
            ["D4", "D3", "D3", "D3"], "mds423", swap_mask=(0, 0, 0, 1)
        )
        zoo["P13a_a100"] = build_P13a(a=1.0)
        zoo["P13a_a085"] = build_P13a(a=0.85)
        zoo["P13a_a115"] = build_P13a(a=1.15)
        zoo["K12_stack_K2_ng"] = build_K12_nongroup(13, K=2, layer_scale=0.80)
        zoo["K12_stack_K3_ng"] = build_K12_nongroup(13, K=3, layer_scale=0.80)
        zoo["D7xD6_3coset_ng"] = build_nongroup_glued_product(gen_Dn(7), gen_Dn(6), K=3)
        zoo["E7xE6_3coset_ng"] = build_nongroup_glued_product(gen_E7(), gen_E6(), K=3)
        zoo["E8xD5_3coset_ng"] = build_nongroup_glued_product(gen_E8(), gen_Dn(5), K=3)
    elif n == 14:
        zoo["NR14_ps128_d5"] = build_nr_constA_compressed("NR14_ps128_d5")
        zoo["D4x2_D3x2_mds423_sw4"] = build_gf4_coded_product(
            ["D4", "D4", "D3", "D3"], "mds423", swap_mask=(0, 0, 0, 1)
        )
        zoo["K12_stack_K2_ng"] = build_K12_nongroup(14, K=2, layer_scale=0.85)
        zoo["K12_stack_K3_ng"] = build_K12_nongroup(14, K=3, layer_scale=0.85)
        zoo["D7xD7_3coset_ng"] = build_nongroup_glued_product(gen_Dn(7), gen_Dn(7), K=3)
        zoo["D8xD6_3coset_ng"] = build_nongroup_glued_product(gen_Dn(8), gen_Dn(6), K=3)
        zoo["E7xE7_3coset_ng"] = build_nongroup_glued_product(gen_E7(), gen_E7(), K=3)
        zoo["E8xE6_2coset_ng"] = build_nongroup_glued_product(gen_E8(), gen_E6(), K=2)
    elif n == 15:
        zoo["NR15_short128_d6"] = build_nr_constA_compressed("NR15_short128_d6")
        zoo["NR15_punc256_d5"] = build_nr_constA_compressed("NR15_punc256_d5")
        zoo["D3x3_A2x3_hex6_s109"] = build_gf4_coded_product(
            ["D3", "D3", "D3", "A2", "A2", "A2"],
            "hex634",
            scales=[1.0, 1.0, 1.0, 1.09, 1.09, 1.09],
            swap_mask=(1, 0, 0, 0, 0, 0),
        )
        zoo["D8xD7_3coset_ng"] = build_nongroup_glued_product(gen_Dn(8), gen_Dn(7), K=3)
        zoo["E8xE7_3coset_ng"] = build_nongroup_glued_product(gen_E8(), gen_E7(), K=3)
        B_l15s = gen_Lambda15_dual()
        zoo["L15star_K2_buckled"] = build_sublattice_from_lattice(
            B_l15s, K=2, row_idx=0, eps_shift=0.06, seed=1501
        )
        zoo["L15star_K3_buckled"] = build_sublattice_from_lattice(
            B_l15s, K=3, row_idx=0, eps_shift=0.06, seed=1502
        )
    elif n == 16:
        zoo["NR16_256_d6"] = build_nr_constA_compressed("NR16_256_d6")
        zoo["BW16_norm3_K3"] = build_BW16_nonlattice(16, K=3, variant="norm3_abc")
        zoo["BW16_norm2_K3"] = build_BW16_nonlattice(16, K=3, variant="norm2_abc")
        zoo["BW16_norm3_K4_ng"] = build_BW16_nonlattice(16, K=4, variant="norm3_non4")
        zoo["BW16_mix23_K3"] = build_BW16_nonlattice(16, K=3, variant="mix_23")
        zoo["BW16_K2_buckled"] = build_sublattice_from_lattice(
            gen_BW16(), K=2, row_idx=0, eps_shift=0.05, seed=1601
        )
    elif n in (17, 18, 19, 20):
        if n == 17:
            zoo["NR17_3L_h112"] = build_nr_constA_compressed("NR17_3L", param=1.12)
            zoo["NR17_2L_h112"] = build_nr_constA_compressed("NR17_2L", param=1.12)
        elif n == 18:
            zoo["D3x6_hex6_swAll"] = build_gf4_coded_product(
                ["D3"] * 6, "hex634", swap_mask=(1, 1, 1, 1, 1, 1)
            )
            zoo["NR18_A2_4cos_s115"] = build_nr_constA_compressed("NR18_A2_4cos", param=1.15)
            zoo["L17star_ABC"] = build_codim1_abc_stacking(
                build_sota_lattice_n17_20(17), h_layer=0.72, seed=618
            )
        elif n == 19:
            zoo["L18star_ABC"] = build_codim1_abc_stacking(
                build_sota_lattice_n17_20(18), h_layer=0.72, seed=619
            )
            zoo["NR19_BCC8_s135"] = build_nr_constA_compressed("NR19_BCC8", param=1.35)
        elif n == 20:
            zoo["L19star_ABC"] = build_codim1_abc_stacking(
                build_sota_lattice_n17_20(19), h_layer=0.72, seed=620
            )
            zoo["NR20_D4_8cos_s092"] = build_nr_constA_compressed("NR20_D4_8cos", param=0.92)

        # BW_16 non-group stackings across multiple layer scales
        for sc in (0.60, 0.75, 0.90):
            tag = f"{round(sc * 100):03d}"
            zoo[f"BW16_norm3_K3_a{tag}"] = build_BW16_nonlattice(n, K=3, variant="norm3_abc", layer_scale=sc)
            zoo[f"BW16_norm2_K3_a{tag}"] = build_BW16_nonlattice(n, K=3, variant="norm2_abc", layer_scale=sc)
        zoo["BW16_norm3_K4_ng"] = build_BW16_nonlattice(n, K=4, variant="norm3_non4", layer_scale=0.72)
        zoo["BW16_mix23_K3"] = build_BW16_nonlattice(n, K=3, variant="mix_23", layer_scale=0.72)

        # Direct sublattice-buckled perturbations of our certified v1.1.0 SOTA Lambda_n*(s*)
        B_sota = build_sota_lattice_n17_20(n)
        for k_idx in (2, 3):
            for r_idx in (0, n - 1):
                zoo[f"L{n}star_K{k_idx}_r{r_idx}_e04"] = build_sublattice_from_lattice(
                    B_sota, K=k_idx, row_idx=r_idx, eps_shift=0.04, seed=n * 100 + k_idx * 10 + r_idx
                )
        B_primal = gen_laminated_from_leech(n, dual=False)
        zoo[f"L{n}primal_K3_buckled"] = build_sublattice_from_lattice(
            B_primal, K=3, row_idx=0, eps_shift=0.08, seed=n * 100 + 77
        )

    return zoo
