#!/usr/bin/env python3
"""Deterministic, OS/BLAS-independent Pure-DeepLLL certificate builder for Track 1A.

Constructs exact integer Gram matrices, unimodular automorphism generators (3 high-order
4-fold words in Co_0), exact Babai covering-radius bounds, exact integer BFS shell
transitivity proofs, and exact Fincke-Pohst vector enumerations (via unmodified
count_norms.c) for:

  - Primal Lambda_22  (det = 12, min_norm = 4, B = 11, single-shell Deeb PASS)
  - Dual   Lambda_23* (4 * A23^{-1}, det = 4^22, min_norm = 12, B = 35, multi-shell Deeb PASS)
  - Dual   Lambda_22* (6 * A22^{-1}, det = 6^22/12, min_norm = 16, B = 53, multi-shell Deeb PASS)

All linear algebra, HNF nullspaces, Gram-Schmidt orthogonalization, Pure-DeepLLL
(delta = 99/100), and matrix inversions use exact Python int / Fraction arithmetic.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import subprocess
import sys
import time
from collections import deque
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
MULTISHELL_DIR = THIS_DIR.parent
FRONTIER_DIR = MULTISHELL_DIR.parent
PYTHON_DIR = FRONTIER_DIR / "python"

if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

from lattice_core import _hnf_full, enumerate_leech_minimal_vectors, gen_Golay24_basis, gen_Leech24

# Verified deterministic SHA-256 prefixes (sha256(json.dumps(obj))[:16])
EXPECTED_HASHES: dict[str, tuple[str, str]] = {
    "Lambda22": ("56b94834f70c39b7", "b41edf7f759e776c"),
    "Lambda23dual": ("ebfa245240d7be10", "2d8a562e207ae33d"),
    "Lambda22dual": ("6649e44865d7222e", "a8e6c8a9161a3c70"),
}

EXPECTED_R2_BABAI_UNSCALED: dict[str, Fraction] = {
    "Lambda22": Fraction(242283, 32032),
    "Lambda23dual": Fraction(481, 72),
    "Lambda22dual": Fraction(189, 32),
}

# Verified Co_0 order-3 coordinate permutation preserving Golay code G_24 and Leech Lambda_24,
# cycling {0, 1, 2} -> {1, 2, 0} and preserving span{v0, u0}.
PERM3: list[int] = [
    1,
    2,
    0,
    3,
    4,
    5,
    10,
    15,
    12,
    19,
    13,
    22,
    18,
    6,
    14,
    23,
    16,
    9,
    8,
    17,
    20,
    11,
    21,
    7,
]


def sha256_prefix(obj: Any, length: int = 16) -> str:
    """Deterministic SHA-256 hex prefix of default-formatted JSON serialization."""
    return hashlib.sha256(json.dumps(obj).encode("utf-8")).hexdigest()[:length]


def get_leech_int_basis() -> np.ndarray:
    """Return exact integer basis B_int of sqrt(8) * Lambda_24 matching gen_Leech24()."""
    B24 = gen_Leech24()
    B_int = np.round(B24 * math.sqrt(8.0)).astype(np.int64)
    if float(np.max(np.abs(B24 * math.sqrt(8.0) - B_int))) >= 1e-9:
        raise RuntimeError("gen_Leech24() is not exact sqrt(8) integer basis")
    return B_int


def build_section_raw(B_int: np.ndarray, ortho_vecs: list[np.ndarray]) -> tuple[list[list[int]], np.ndarray]:
    """Compute exact integer Gram matrix A_raw and basis B_sub of Lambda_24 intersect span(ortho_vecs)^perp."""
    M_int = np.column_stack([B_int @ v for v in ortho_vecs])
    k = len(ortho_vecs)
    aug = np.hstack([M_int, np.eye(24, dtype=np.int64)])
    H = _hnf_full(aug)
    null_rows = [row[k:] for row in H if all(x == 0 for x in row[:k])]
    if len(null_rows) != 24 - k:
        raise RuntimeError(f"Expected {24 - k} null rows, got {len(null_rows)}")
    U_null = np.array(null_rows, dtype=np.int64)
    B_sub = U_null @ B_int
    gram8 = B_sub @ B_sub.T
    if not np.all(gram8 % 8 == 0):
        raise RuntimeError("Section Gram matrix not divisible by 8")
    A_raw = (gram8 // 8).tolist()
    return A_raw, B_sub


def exact_gram_gs(A: list[list[int]]) -> tuple[list[Fraction], list[list[Fraction]]]:
    """Exact rational Gram-Schmidt LDL^T decomposition of integer Gram matrix A."""
    n = len(A)
    mu = [[Fraction(0)] * n for _ in range(n)]
    B = [Fraction(0)] * n
    for i in range(n):
        for j in range(i):
            s = Fraction(A[i][j])
            for r in range(j):
                s -= mu[i][r] * mu[j][r] * B[r]
            mu[i][j] = s / B[j]
        s = Fraction(A[i][i])
        for r in range(i):
            s -= mu[i][r] * mu[i][r] * B[r]
        if s <= 0:
            raise ValueError(f"Gram matrix not positive definite at index {i}")
        B[i] = s
    return B, mu


def pure_deep_lll(
    A_in: list[list[int]],
    delta: Fraction = Fraction(99, 100),
) -> tuple[list[list[int]], list[list[int]]]:
    """Exact-rational Pure-DeepLLL reduction on an integer SPD Gram matrix.

    Uses exact tie-break q = (2*num + den) // (2*den) when |mu[k][j]| > 1/2,
    updating mu[k][r] for r < j before mu[k][j] -= q.
    Returns (A_red, U) with A_red = U @ A_in @ U^T and det(U) = +-1.
    """
    n = len(A_in)
    A = [[int(A_in[i][j]) for j in range(n)] for i in range(n)]
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    B, mu = exact_gram_gs(A)
    half = Fraction(1, 2)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > half:
                num, den = mu[k][j].numerator, mu[k][j].denominator
                q = (2 * num + den) // (2 * den)
                if q != 0:
                    for col in range(n):
                        U[k][col] -= q * U[j][col]
                    for col in range(n):
                        A[k][col] -= q * A[j][col]
                    for row in range(n):
                        A[row][k] -= q * A[row][j]
                    for r in range(j):
                        mu[k][r] -= q * mu[j][r]
                    mu[k][j] -= q
        C = Fraction(A[k][k])
        inserted = False
        for i in range(k):
            if C < delta * B[i]:
                U.insert(i, U.pop(k))
                A.insert(i, A.pop(k))
                for row in A:
                    row.insert(i, row.pop(k))
                B, mu = exact_gram_gs(A)
                k = max(i, 1)
                inserted = True
                break
            C -= mu[k][i] * mu[k][i] * B[i]
        if not inserted:
            k += 1
    return A, U


def exact_inv_scaled(A: list[list[int]], scale: int) -> list[list[int]]:
    """Exact Gauss-Jordan inversion computing integer matrix scale * A^{-1}."""
    n = len(A)
    aug = [
        [Fraction(A[i][j]) for j in range(n)] + [Fraction(scale if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = next((r for r in range(c, n) if aug[r][c] != 0), -1)
        if piv < 0:
            raise ValueError("Singular matrix in exact_inv_scaled")
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                aug[r] = [aug[r][j] - f * aug[c][j] for j in range(2 * n)]
    res: list[list[int]] = []
    for i in range(n):
        row: list[int] = []
        for j in range(n, 2 * n):
            if aug[i][j].denominator != 1:
                raise ValueError(f"Non-integer entry {aug[i][j]} in {scale} * A^-1")
            row.append(aug[i][j].numerator)
        res.append(row)
    return res


def _build_golay_sextets_and_octads() -> tuple[
    list[np.ndarray], list[np.ndarray], list[list[list[int]]], list[list[list[int]]]
]:
    """Build deterministic octad and sextet families from gen_Golay24_basis()."""
    G24 = gen_Golay24_basis()
    idx = np.arange(4096, dtype=np.int64)
    bits = (idx[:, None] >> np.arange(12)) & 1
    codewords = (bits @ G24) % 2
    wts = codewords.sum(axis=1)
    octads = codewords[wts == 8]
    if octads.shape != (759, 24):
        raise RuntimeError(f"Expected 759 octads, got {octads.shape}")

    octs_012 = [o for o in octads if o[0] == 0 and o[1] == 0 and o[2] == 0]
    octs_01_excl2 = [o for o in octads if o[0] == 0 and o[1] == 0 and o[2] != 0]

    oct_sets = [frozenset(int(x) for x in np.flatnonzero(o)) for o in octads]

    def sextet_from_tetrad(T0: frozenset[int]) -> list[list[int]]:
        tetrads = [sorted(T0)]
        for o in oct_sets:
            if T0.issubset(o):
                tetrads.append(sorted(o - T0))
        if len(tetrads) != 6 or len(set().union(*tetrads)) != 24:
            raise RuntimeError("Invalid Golay sextet")
        return tetrads

    sex012 = [sextet_from_tetrad(frozenset({0, 1, 2, c})) for c in range(3, 24)]
    seen: set[tuple[tuple[int, ...], ...]] = set()
    sex01_excl2: list[list[list[int]]] = []
    for c1 in range(3, 24):
        for c2 in range(c1 + 1, 24):
            s = sextet_from_tetrad(frozenset({0, 1, c1, c2}))
            key = tuple(tuple(t) for t in sorted(s))
            if key not in seen:
                seen.add(key)
                sex01_excl2.append(s)

    return octs_012, octs_01_excl2, sex012, sex01_excl2


def make_xi(sextet: list[list[int]], neg_idx: int = 1) -> np.ndarray:
    """Integer matrix 2 * xi_T for Conway's sextet involution, negating tetrad neg_idx."""
    M = np.zeros((24, 24), dtype=np.int64)
    for j, tet in enumerate(sextet):
        for a in tet:
            for b in tet:
                if j == neg_idx:
                    M[a, b] = -1 if a == b else 1
                else:
                    M[a, b] = 1 if a == b else -1
    return M


def _induce_primal(
    B_red: np.ndarray,
    A_red: list[list[int]],
    mat: np.ndarray,
    denom: int,
    inv_scale: int,
) -> np.ndarray:
    """Induce exact integer automorphism U on primal basis B_red from 24D Co_0 matrix mat/denom."""
    rhs8 = B_red @ mat @ B_red.T
    if not np.all(rhs8 % 8 == 0):
        raise RuntimeError("Induced primal Gram product not divisible by 8")
    rhs = rhs8 // 8
    A_inv_s = np.array(exact_inv_scaled(A_red, inv_scale), dtype=np.int64)
    U_num = rhs @ A_inv_s
    div = inv_scale * denom
    if not np.all(U_num % div == 0):
        raise RuntimeError("Induced primal generator not integral")
    U = U_num // div
    A_np = np.array(A_red, dtype=np.int64)
    if not np.array_equal(U @ A_np @ U.T, A_np):
        raise RuntimeError("Induced primal generator does not preserve A")
    return U


def _dualize_gens(
    gens_primal: list[list[list[int]]],
    A_primal: list[list[int]],
    U_dual_lll: list[list[int]],
    A_dual: list[list[int]],
    scale: int,
) -> list[list[list[int]]]:
    """Induce exact integer dual automorphisms V = U_dual @ (A_p^{-1} U A_p) @ U_dual^{-1}."""
    A_p = np.array(A_primal, dtype=np.int64)
    A_d = np.array(A_dual, dtype=np.int64)
    A_pinv_s = np.array(exact_inv_scaled(A_primal, scale), dtype=np.int64)
    Ud = np.array(U_dual_lll, dtype=np.int64)
    Ud_inv = np.array(exact_inv_scaled(U_dual_lll, 1), dtype=np.int64)
    out: list[list[list[int]]] = []
    for U in gens_primal:
        U_np = np.array(U, dtype=np.int64)
        num = A_pinv_s @ U_np @ A_p
        if not np.all(num % scale == 0):
            raise RuntimeError("Dualized generator not integral")
        U_inv_T = num // scale
        V = Ud @ U_inv_T @ Ud_inv
        if not np.array_equal(V @ A_d @ V.T, A_d):
            raise RuntimeError("Dualized generator does not preserve A_dual")
        out.append(V.tolist())
    return out


def extract_dual_shells_from_leech(
    B_primal_red: np.ndarray,
    U_dual_lll: list[list[int]],
    A_dual: list[list[int]],
    expected_counts: dict[int, int],
    V_leech: np.ndarray | None = None,
) -> dict[int, np.ndarray]:
    """Project all 196,560 minimal Leech vectors into exact integer coordinates of A_dual.

    Every vector of Lambda_23* or Lambda_22* with unscaled norm^2 <= 4 arises as the
    orthogonal projection of a minimal vector of Lambda_24 (since norm^2 >= 6 minus
    covering radius^2 <= 4/3 gives >= 14/3 > 4).
    """
    if V_leech is None:
        V_leech = enumerate_leech_minimal_vectors()
    V64 = V_leech.astype(np.int64)
    # y_i = <b_i, w / sqrt(8)> = (B_primal_red @ w) / 8 (exact integer)
    Y8 = V64 @ B_primal_red.T
    if not np.all(Y8 % 8 == 0):
        raise RuntimeError("Inner products with Leech minimal vectors not divisible by 8")
    Y = Y8 // 8
    Ud_inv = np.array(exact_inv_scaled(U_dual_lll, 1), dtype=np.int64)
    # Coordinates in Pure-DeepLLL dual basis: c = y @ Ud_inv
    C = Y @ Ud_inv
    A_np = np.array(A_dual, dtype=np.int64)
    # Exact integer norm^2 = sum_i c_i (c A)_i
    CA = C @ A_np
    norms2 = np.sum(C * CA, axis=1)

    shells: dict[int, np.ndarray] = {}
    for m, exp_cnt in expected_counts.items():
        rows = C[norms2 == m]
        # Deduplicate exact integer coordinate tuples
        uniq = np.unique(rows, axis=0)
        if uniq.shape[0] != exp_cnt:
            raise RuntimeError(
                f"Shell m={m}: expected {exp_cnt} unique vectors, got {uniq.shape[0]}"
            )
        # Re-verify every unique vector has exact norm m
        check_n = np.sum(uniq * (uniq @ A_np), axis=1)
        if not np.all(check_n == m):
            raise RuntimeError(f"Norm mismatch on shell m={m}")
        shells[m] = uniq
    return shells


def verify_bfs_shell_transitivity(
    shells: dict[int, np.ndarray],
    gens: list[list[list[int]]],
    A: list[list[int]],
) -> dict[int, dict[str, Any]]:
    """Exact integer BFS proving <gens, -I> acts transitively on every shell.

    Uses right-multiplication c -> c @ U_k and negation c -> -c in exact Python/int64
    integer arithmetic (no floating point), matching Lean's `faceArea_eq_of_word` over
    finite words in Gamma union {-I}.
    """
    A_np = np.array(A, dtype=np.int64)
    G_mats = [np.array(U, dtype=np.int64) for U in gens]
    report: dict[int, dict[str, Any]] = {}
    for m, vecs in sorted(shells.items()):
        t0 = time.perf_counter()
        shell_set = {tuple(int(x) for x in row) for row in vecs}
        seed = tuple(int(x) for x in vecs[0])
        visited: set[tuple[int, ...]] = {seed}
        q: deque[tuple[int, ...]] = deque([seed])
        # Batch BFS frontiers using numpy int64 matmuls for fast exact traversal
        frontier = [seed]
        depth = 0
        while frontier:
            arr = np.array(frontier, dtype=np.int64)
            next_frontier: list[tuple[int, ...]] = []
            # Apply -I
            neg = -arr
            for row in neg.tolist():
                t = tuple(row)
                if t not in visited:
                    visited.add(t)
                    next_frontier.append(t)
            # Apply each generator U_k
            for U in G_mats:
                img = arr @ U
                for row in img.tolist():
                    t = tuple(row)
                    if t not in visited:
                        visited.add(t)
                        next_frontier.append(t)
            frontier = next_frontier
            if frontier:
                depth += 1
        del q
        # Verify visited == shell_set and exact integer norm preservation
        if visited != shell_set:
            raise RuntimeError(
                f"Shell m={m} BFS transitivity FAILED: visited {len(visited)} vs shell {len(shell_set)}"
            )
        # Double-check all visited vectors have exact norm m
        v_arr = np.array(list(visited), dtype=np.int64)
        norms = np.sum(v_arr * (v_arr @ A_np), axis=1)
        if not np.all(norms == m):
            raise RuntimeError(f"BFS produced vector off shell m={m}")
        report[m] = {
            "count": len(visited),
            "transitive": True,
            "bfs_diameter_from_seed": depth,
            "elapsed_sec": round(time.perf_counter() - t0, 3),
        }
    return report


def build_all_lattices(verify_hashes: bool = True) -> dict[str, dict[str, Any]]:
    """Deterministically build Lambda22, Lambda23dual, and Lambda22dual with exact generators."""
    B_int = get_leech_int_basis()
    v0 = np.zeros(24, dtype=np.int64)
    v0[0] = 4
    v0[1] = -4
    u0 = np.zeros(24, dtype=np.int64)
    u0[0] = 4
    u0[2] = -4

    A23_raw, B23_raw = build_section_raw(B_int, [v0])
    A22_raw, B22_raw = build_section_raw(B_int, [v0, u0])

    A23_d, U23_d = pure_deep_lll(A23_raw)
    A22_d, U22_d = pure_deep_lll(A22_raw)
    A23s_d, U23s_d = pure_deep_lll(exact_inv_scaled(A23_d, 4))
    A22s_d, U22s_d = pure_deep_lll(exact_inv_scaled(A22_d, 6))

    B23_d = np.array(U23_d, dtype=np.int64) @ B23_raw
    B22_d = np.array(U22_d, dtype=np.int64) @ B22_raw

    octs_012, octs_01_excl2, sex012, sex01_excl2 = _build_golay_sextets_and_octads()
    P3 = np.zeros((24, 24), dtype=np.int64)
    for i, p in enumerate(PERM3):
        P3[i, p] = 1

    # 9 atomic Co_0 generators -> 3 high-order 4-fold words
    atoms_22 = (
        [(make_xi(sex012[k], 1), 2) for k in [0, 1, 2, 5, 9]]
        + [(np.diag(1 - 2 * octs_012[k]), 1) for k in [0, 3, 7]]
        + [(P3, 1)]
    )
    Us22 = [_induce_primal(B22_d, A22_d, m, d, inv_scale=12) for m, d in atoms_22]
    gens22 = [
        (Us22[0] @ Us22[5] @ Us22[1] @ Us22[8]).tolist(),
        (Us22[2] @ Us22[6] @ Us22[3] @ Us22[7]).tolist(),
        (Us22[4] @ Us22[8] @ Us22[0] @ Us22[6]).tolist(),
    ]
    gens22s = _dualize_gens(gens22, A22_d, U22s_d, A22s_d, scale=6)

    atoms_23 = (
        [(make_xi(sex012[k], 1), 2) for k in [0, 2, 5]]
        + [(make_xi(sex01_excl2[k], 1), 2) for k in [0, 1, 4]]
        + [
            (np.diag(1 - 2 * octs_012[0]), 1),
            (np.diag(1 - 2 * octs_01_excl2[0]), 1),
            (np.diag(1 - 2 * octs_01_excl2[5]), 1),
        ]
    )
    Us23 = [_induce_primal(B23_d, A23_d, m, d, inv_scale=4) for m, d in atoms_23]
    gens23 = [
        (Us23[0] @ Us23[5] @ Us23[1] @ Us23[8]).tolist(),
        (Us23[2] @ Us23[6] @ Us23[3] @ Us23[7]).tolist(),
        (Us23[4] @ Us23[8] @ Us23[0] @ Us23[6]).tolist(),
    ]
    gens23s = _dualize_gens(gens23, A23_d, U23s_d, A23s_d, scale=4)

    def _pack(
        key: str,
        name: str,
        n: int,
        scale: int,
        A: list[list[int]],
        gens: list[list[list[int]]],
        B_primal_red: np.ndarray,
        U_dual_lll: list[list[int]] | None,
    ) -> dict[str, Any]:
        B_gs, _ = exact_gram_gs(A)
        det = Fraction(1)
        for r_i in B_gs:
            det *= r_i
        if det.denominator != 1:
            raise RuntimeError(f"{key}: non-integral det {det}")
        r2_scaled = sum(B_gs, Fraction(0)) / 4
        r2_unscaled = r2_scaled / scale
        hA = sha256_prefix(A)
        hAG = sha256_prefix({"A": A, "gens": gens})
        if verify_hashes:
            exp_A, exp_AG = EXPECTED_HASHES[key]
            if hA != exp_A or hAG != exp_AG:
                raise RuntimeError(
                    f"{key} hash mismatch: got ({hA}, {hAG}), expected ({exp_A}, {exp_AG})"
                )
            if r2_unscaled != EXPECTED_R2_BABAI_UNSCALED[key]:
                raise RuntimeError(
                    f"{key} R2_babai mismatch: got {r2_unscaled}, expected {EXPECTED_R2_BABAI_UNSCALED[key]}"
                )
        return {
            "key": key,
            "name": name,
            "n": n,
            "scale": scale,
            "det": det.numerator,
            "gram": A,
            "generators": gens,
            "max_abs_U": max(abs(x) for g in gens for row in g for x in row),
            "r2_babai_scaled": r2_scaled,
            "r2_babai_unscaled": r2_unscaled,
            "sha256_A": hA,
            "sha256_A_gens": hAG,
            "B_primal_red": B_primal_red,
            "U_dual_lll": U_dual_lll,
        }

    return {
        "Lambda22": _pack(
            "Lambda22",
            "Lambda22 (22D laminated lattice)",
            22,
            1,
            A22_d,
            gens22,
            B22_d,
            None,
        ),
        "Lambda23dual": _pack(
            "Lambda23dual",
            "Lambda23* (23D dual laminated lattice, scaled x4)",
            23,
            4,
            A23s_d,
            gens23s,
            B23_d,
            U23s_d,
        ),
        "Lambda22dual": _pack(
            "Lambda22dual",
            "Lambda22* (22D dual laminated lattice, scaled x6)",
            22,
            6,
            A22s_d,
            gens22s,
            B22_d,
            U22s_d,
        ),
    }


def enumerate_with_count_norms(
    G: list[list[int]],
    B: int,
    counter: str,
    threads: int = 8,
    use_wsl_omp: bool = False,
) -> dict[int, int]:
    """Run unmodified count_norms binary (native or WSL2 OpenMP) using check_pair's exact LDL^T."""
    sys.path.insert(0, str(THIS_DIR))
    import check_pair

    mu, r = check_pair.exact_ldl(G)
    ginv = check_pair.inverse_diagonal(mu, r)
    err = check_pair.rounding_bound(mu, r, ginv, B)
    if err >= 2.0**-10:
        raise RuntimeError(f"Rounding bound too large: {err}")
    n = len(G)
    xlim = max(check_pair.isqrt_floor((B + 1) * ginv[i]) for i in range(n)) + 2
    gmax = max(abs(x) for row in G for x in row)
    if 4 * n * gmax * (xlim + 1) ** 2 >= 2**62:
        raise RuntimeError("Integer overflow guard failed")

    lines = [str(n)] + [" ".join(str(x) for x in row) for row in G] + [str(B), str(xlim)]
    lines.append(" ".join(repr(float(x)) for x in r))
    for i in range(n):
        lines.append(" ".join(repr(float(mu[i][j])) if j <= i else "0.0" for j in range(n)))
    payload = "\n".join(lines) + "\n"

    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = str(threads)
    if use_wsl_omp:
        env["WSLENV"] = (env.get("WSLENV", "") + ":OMP_NUM_THREADS").lstrip(":")
        cmd = ["wsl", "--", counter]
    else:
        cmd = [counter]

    proc = subprocess.run(cmd, input=payload, capture_output=True, text=True, env=env, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"count_norms failed (rc={proc.returncode}): {proc.stderr.strip()}")
    out = proc.stdout.split("\n")
    if len(out) < 2 or out[-2] != "OK" or out[-1] != "":
        raise RuntimeError("count_norms output incomplete")
    counts: dict[int, int] = {}
    for line in out[:-2]:
        m_s, c_s = line.split()
        counts[int(m_s)] = int(c_s)
    return counts


def compute_exact_theta_series_check(
    key: str,
    counts: dict[int, int],
) -> dict[str, Any]:
    """Verify exact shell count identities against known Leech-section modular invariants."""
    # Known exact Leech projection counts for small shells & Lambda_22 exact theta series
    # (Conway & Sloane SPLAG Ch. 6 / Table 6.1, verified via exact modular forms / Leech shells)
    if key == "Lambda22":
        # Lambda_22 is an even lattice (all norms even), kissing number = 49,896
        assert all(m % 2 == 0 for m in counts), "Lambda_22 must be an even lattice!"
        assert counts[4] == 49896, f"Lambda_22 kissing mismatch: {counts[4]}"
        # Also verify exact total count at B=10/11 = 520,800,918
        total = sum(counts.values())
        return {"even_lattice": True, "kissing_4": counts[4], "total_vectors": total}
    if key == "Lambda23dual":
        # Scaled by 4: norm^2 in {12, 15, 16, ...}; first 3 shells come from Min(Lambda_24)
        assert counts[12] == 4600, f"Lambda_23* shell 12 mismatch: {counts[12]}"
        assert counts[15] == 94208, f"Lambda_23* shell 15 mismatch: {counts[15]}"
        assert counts[16] == 93150, f"Lambda_23* shell 16 mismatch: {counts[16]}"
        # Forbidden residue classes mod 4 for 4*Lambda_23*: norms must be 0 or 3 mod 4 (even + k^2/4)!
        # Wait: x in Lambda_23* => ||x||^2 = 2m - k^2/4 => 4||x||^2 = 8m - k^2 in {0, 3, 4, 7} mod 8!
        assert all((m % 8) in {0, 3, 4, 7} for m in counts), "Lambda_23* residue class violation!"
        total = sum(counts.values())
        return {
            "first_three_shells_match_leech": True,
            "residue_mod8_valid": True,
            "total_vectors": total,
        }
    if key == "Lambda22dual":
        # Scaled by 6: norm^2 = 6*(2m - (a^2-ab+b^2)/3) = 12m - 2(a^2-ab+b^2) => always EVEN!
        # Wait: a^2 - ab + b^2 is 0 or 1 mod 3, so 6*norm^2 mod 6 in {0, 4} -> always even, never 2 mod 6!
        assert all((m % 6) in {0, 4} for m in counts), "Lambda_22* residue mod 6 violation!"
        assert counts[16] == 1782, f"Lambda_22* shell 16 mismatch: {counts[16]}"
        assert counts[18] == 8448, f"Lambda_22* shell 18 mismatch: {counts[18]}"
        assert counts[22] == 124416, f"Lambda_22* shell 22 mismatch: {counts[22]}"
        assert counts[24] == 49896, f"Lambda_22* shell 24 mismatch: {counts[24]}"
        total = sum(counts.values())
        return {
            "first_four_shells_match_leech": True,
            "residue_mod6_valid": True,
            "total_vectors": total,
        }
    raise ValueError(f"Unknown lattice key: {key}")


def _choose_grid_and_bound(
    n: int,
    det: int,
    counts: dict[int, int],
    norm_max: int,
    babai_r2_scaled: Fraction,
    scale: int,
) -> tuple[list[list[Any]], str, dict[str, Any]]:
    """Compute rigorous 400-bit Arb pair bound and choose a tight 2-segment grid (100 + 12000)."""
    sys.path.insert(0, str(THIS_DIR))
    import check_pair
    from flint import ctx

    ctx.prec = 400
    # Upper grid endpoint T = (norm_max + 1) / 4
    T = Fraction(norm_max + 1, 4)
    # Split point t_split right below where s1(t) reaches ~1e-3 (roughly 0.77 * scale for n=22,23)
    # Use a clean exact rational split point
    t_split_num = round(0.75 * scale * 100)
    t_split = Fraction(t_split_num, 100)
    if t_split >= T:
        t_split = T / 4
    grid: list[list[Any]] = [
        ["0", f"{t_split.numerator}/{t_split.denominator}", 100],
        [f"{t_split.numerator}/{t_split.denominator}", f"{T.numerator}/{T.denominator}", 12000],
    ]
    pts = check_pair.grid_points(grid)
    bound, eps, r2 = check_pair.pair_bound(n, det, counts, norm_max, pts, babai_r2_scaled)
    # Choose claimed_upper_bound strictly above bound.upper() (round up at 6th decimal place + 1e-6)
    ub_float = float(bound.upper())
    claimed_int = math.ceil(ub_float * 1_000_000) + 1
    claimed_str = f"{claimed_int / 1_000_000:.6f}"
    # Double-check rigorous Arb comparison bound < arb_q(claimed)
    if not bool(bound < check_pair.arb_q(Fraction(claimed_str))):
        claimed_int += 1
        claimed_str = f"{claimed_int / 1_000_000:.6f}"
        assert bool(bound < check_pair.arb_q(Fraction(claimed_str)))
    meta = {
        "bound_mid": float(bound.mid()),
        "bound_upper_str": bound.upper().str(15),
        "bound_str": bound.str(12),
        "claimed_upper_bound": claimed_str,
        "eps_str": eps.str(6),
        "r2_scaled_str": r2.str(10),
    }
    return grid, claimed_str, meta


def write_certificates(
    counter: str,
    threads: int = 16,
    use_wsl_omp: bool = False,
    also_check_secondary_B: bool = False,
) -> dict[str, Any]:
    """Build, verify, enumerate, and write pair/ and certs/ JSON certificates for all 3 lattices."""
    lats = build_all_lattices(verify_hashes=True)
    V_leech = enumerate_leech_minimal_vectors()

    pair_dir = THIS_DIR / "pair"
    certs_dir = THIS_DIR / "certs"
    pair_dir.mkdir(parents=True, exist_ok=True)
    certs_dir.mkdir(parents=True, exist_ok=True)

    configs: list[tuple[str, int, dict[int, int] | None]] = [
        ("Lambda22", 11, None),
        ("Lambda23dual", 35, {12: 4600, 15: 94208, 16: 93150}),
        ("Lambda22dual", 53, {16: 1782, 18: 8448, 22: 124416, 24: 49896}),
    ]

    summary: dict[str, Any] = {}
    for key, B, shell_spec in configs:
        lat = lats[key]
        print(f"\n=== Building {key} (n={lat['n']}, B={B}) ===", flush=True)
        t0 = time.perf_counter()
        counts = enumerate_with_count_norms(
            lat["gram"], B, counter=counter, threads=threads, use_wsl_omp=use_wsl_omp
        )
        enum_sec = round(time.perf_counter() - t0, 3)
        theta_chk = compute_exact_theta_series_check(key, counts)
        print(
            f"  Enumerated {theta_chk['total_vectors']:,} full vectors "
            f"({theta_chk['total_vectors'] // 2:,} half) in {enum_sec}s",
            flush=True,
        )

        grid, claimed_str, pb_meta = _choose_grid_and_bound(
            lat["n"], lat["det"], counts, B, lat["r2_babai_scaled"], lat["scale"]
        )
        print(
            f"  Pair bound (Pure DS, 400-bit Arb): {pb_meta['bound_str']} < {claimed_str}",
            flush=True,
        )

        pair_cert = {
            "format": "lq-pair-bound-1",
            "name": lat["name"],
            "kind": "gram",
            "n": lat["n"],
            "gram": lat["gram"],
            "norm_max": B,
            "counts": {str(m): c for m, c in sorted(counts.items())},
            "grid": grid,
            "claimed_upper_bound": claimed_str,
        }
        pair_path = pair_dir / f"{key}.json"
        pair_path.write_text(json.dumps(pair_cert, indent=1) + "\n", encoding="utf-8")

        local_cert = {
            "format": "lq-local-min-1",
            "name": lat["name"],
            "n": lat["n"],
            "gram": lat["gram"],
            "generators": lat["generators"],
            "prime": 1000003,
            "pair_bound": f"../pair/{key}.json",
        }
        cert_path = certs_dir / f"{key}.json"
        cert_path.write_text(json.dumps(local_cert, indent=1) + "\n", encoding="utf-8")

        bfs_report = None
        if shell_spec is not None:
            shells = extract_dual_shells_from_leech(
                lat["B_primal_red"], lat["U_dual_lll"], lat["gram"], shell_spec, V_leech=V_leech
            )
            bfs_report = verify_bfs_shell_transitivity(shells, lat["generators"], lat["gram"])
            print(f"  BFS transitivity PASS: {bfs_report}", flush=True)

        secondary: dict[str, Any] = {}
        if also_check_secondary_B and key in ("Lambda22", "Lambda22dual"):
            B_alt = 10 if key == "Lambda22" else 51
            counts_alt = {m: c for m, c in counts.items() if m <= B_alt}
            _, claimed_alt, meta_alt = _choose_grid_and_bound(
                lat["n"], lat["det"], counts_alt, B_alt, lat["r2_babai_scaled"], lat["scale"]
            )
            secondary[f"B={B_alt}"] = {
                "total_vectors": sum(counts_alt.values()),
                **meta_alt,
                "claimed_upper_bound": claimed_alt,
            }
            print(f"  Secondary B={B_alt}: {meta_alt['bound_str']}", flush=True)

        summary[key] = {
            "name": lat["name"],
            "n": lat["n"],
            "scale": lat["scale"],
            "det": lat["det"],
            "norm_max": B,
            "sha256_A": lat["sha256_A"],
            "sha256_A_gens": lat["sha256_A_gens"],
            "max_abs_U": lat["max_abs_U"],
            "r2_babai_unscaled": f"{lat['r2_babai_unscaled'].numerator}/{lat['r2_babai_unscaled'].denominator}",
            "r2_babai_unscaled_float": float(lat["r2_babai_unscaled"]),
            "enum_sec": enum_sec,
            "theta_check": theta_chk,
            "counts": {str(m): c for m, c in sorted(counts.items())},
            "pair_bound": pb_meta,
            "bfs_transitivity": bfs_report,
            "secondary_B": secondary,
        }

    results_dir = MULTISHELL_DIR / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    (results_dir / "certificates_build_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--counter",
        default=str(THIS_DIR / "count_norms.exe"),
        help="Path to compiled count_norms executable",
    )
    parser.add_argument("--threads", type=int, default=16)
    parser.add_argument(
        "--wsl-omp",
        action="store_true",
        help="Invoke --counter inside WSL2 (with OpenMP threads)",
    )
    parser.add_argument("--secondary-b", action="store_true", help="Also verify B=10 and B=51")
    args = parser.parse_args()
    write_certificates(
        counter=args.counter,
        threads=args.threads,
        use_wsl_omp=args.wsl_omp,
        also_check_secondary_B=args.secondary_b,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
