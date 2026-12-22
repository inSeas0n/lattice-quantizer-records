"""Core GPU Exact Multi-Coset Periodic Quantizer Engine (Track 1B).

Optimizes and certifies K-coset periodic unions (non-lattice periodic tessellations):
    P = Union_{k=0}^{K-1} (Lambda + t_k),   t_k = c_k @ L,   c_k in [0, 1)^n
where Lambda = { u @ L : u in Z^n } and L is lower-triangular with positive diagonal,
normalized to unit average Voronoi cell covolume:
    V(P) = det(L) / K == 1.0  <=>  prod_i L[i, i] == K.

Features:
  * Exact Dual-LLL / QL canonicalization tracking unimodular U, V = U^{-1} in GL(n, Z)
    and exact coset transformation c_k' = (c_k @ V) mod 1.
  * Independent pure-CPU exact K-coset CVP reference (`cpu_periodic_cvp_exact`).
  * Exact algebraic non-lattice certification (`analyze_periodic_structure`):
    computes exact Euclidean group-closure defect delta_lattice(P), minimum inter-coset
    separation (guarding against coset collapse), and translation stabilizer size.
  * Resident CUDA sm_89 FP64 wrapper (`GpuPeriodicCVP`) over `periodic_cvp_sm89.dll`
    providing batched Joint (L, t) Zamir-Feder-Lloyd MM, ultra-fast high-precision NSM
    certification (with per-coset volume/NSM breakdown), and batched Joint (L, t)
    Unimodular-Torus Paired-CRN (supporting both K0 == K1 and K0 == 1 vs K1 == K).
"""
from __future__ import annotations

import contextlib
import ctypes
import math
import threading
from pathlib import Path
from statistics import NormalDist
from typing import Any, Self

import numpy as np
from lattice_core import (
    prepare_dual_lll_lower_with_transform,
)

CUDA_DIR = Path(__file__).resolve().parent.parent / "cuda"
PERIODIC_DLL_PATH = CUDA_DIR / "periodic_cvp_sm89.dll"
PERIODIC_CU_PATH = CUDA_DIR / "periodic_cvp_kernels.cu"


# ============================================================================
# 1. Exact Zador Sphere Lower Bound & Verified Single-Lattice SOTA Benchmarks
# ============================================================================

def zador_sphere_lb(n: int) -> float:
    """Exact Zador / Conway-Sloane sphere lower bound G_sphere(n) = Gamma(n/2+1)^(2/n) / ((n+2)*pi)."""
    if n < 1:
        raise ValueError(f"Dimension n must be >= 1, got {n}")
    return math.exp((2.0 / n) * math.lgamma(0.5 * n + 1.0)) / ((n + 2.0) * math.pi)


# Verified primary-source single-lattice SOTA NSMs:
#   n = 7..16: Agrell-Allen (arXiv:2202.09605), Agrell-Pook-Kolb-Allen (arXiv:2401.01799,
#              arXiv:2411.19250), Conway-Sloane (1982/1984).
#   n = 17..20: Our certified v1.1.0 single-lattice records (results/n17_268m_and_frontier_audit.json,
#               results/s_star_precision_bracket_n17_19.json, results/records_n17_23_summary.json).
LATTICE_SOTA_N7_20: dict[int, dict[str, Any]] = {
    7: {
        "name": "E7*",
        "G": 0.07311600,
        "sigma": 1e-6,
        "source": "Conway-Sloane (1984) / Agrell-Eriksson (1998); historical D7+ non-lattice ~ 0.0727",
    },
    8: {
        "name": "E8",
        "G": 929.0 / 12960.0,
        "sigma": 0.0,
        "source": "Conway-Sloane (1982) exact 929/12960",
    },
    9: {
        "name": "AE9",
        "G": 0.071622594,
        "sigma": 1e-9,
        "source": "Allen-Agrell (arXiv:2202.09605); historical D9+ non-lattice ~ 0.0711 (Agrell-Eriksson 1998)",
    },
    10: {
        "name": "D10+",
        "G": 0.070813818,
        "sigma": 1e-9,
        "source": "Agrell-Pook-Kolb-Allen (arXiv:2401.01799)",
    },
    11: {
        "name": "A11^3",
        "G": 0.070426259,
        "sigma": 1e-9,
        "source": "Agrell-Pook-Kolb-Allen (arXiv:2401.01799)",
    },
    12: {
        "name": "Glued D6 x D6 (opt)",
        "G": 0.070031226,
        "sigma": 1e-9,
        "source": "Agrell-Pook-Kolb-Allen (arXiv:2401.01799; beats K12=0.070095600)",
    },
    13: {
        "name": "Glued A7 x D5 x Z (param)",
        "G": 0.069697639,
        "sigma": 1e-9,
        "source": "Pook-Kolb-Agrell-Allen (IEEE TIT 2026, doc 11644130, arXiv:2411.19250)",
    },
    14: {
        "name": "Glued K'10 x D4 (param)",
        "G": 0.069261779,
        "sigma": 1e-9,
        "source": "Pook-Kolb-Agrell-Allen (IEEE TIT 2026, doc 11644130, arXiv:2411.19250)",
    },
    15: {
        "name": "Lambda15*",
        "G": 0.068871726,
        "sigma": 1e-9,
        "source": "Agrell-Pook-Kolb-Allen (arXiv:2401.01799)",
    },
    16: {
        "name": "BW16 (Lambda16)",
        "G": (207_049_815_983 * math.sqrt(2.0)) / 4_287_303_820_800.0,
        "sigma": 0.0,
        "source": "Pook-Kolb-Agrell-Allen (IEEE JSAIT 2023, DOI 10.1109/JSAIT.2023.3276897, arXiv:2301.06092) exact 207049815983*sqrt(2)/4287303820800",
    },
    17: {
        "name": "Param Lambda17*(s*=1.08691)",
        "G": 0.06811969,
        "sigma": 5.10e-7,
        "source": "v1.1.0 268.4M Babai-CV record",
    },
    18: {
        "name": "Param Lambda18*(s*=1.03420)",
        "G": 0.06785811,
        "sigma": 1.39e-6,
        "source": "v1.1.0 33.5M Babai-CV record",
    },
    19: {
        "name": "Param Lambda19*(s*=1.01870)",
        "G": 0.06758742,
        "sigma": 1.32e-6,
        "source": "v1.1.0 33.5M Babai-CV record (CRN 0.06758633)",
    },
    20: {
        "name": "Rigid Lambda20*",
        "G": 0.06725045,
        "sigma": 1.78e-6,
        "source": "v1.1.0 16.8M Babai-CV record",
    },
}


# ============================================================================
# 2. Normalization, Coset Geometry, Independent CPU CVP & Non-Lattice Proofs
# ============================================================================

def wrap_unit_torus(C: np.ndarray) -> np.ndarray:
    """Wrap fractional coordinates strictly into [0.0, 1.0), eliminating 1.0 and -0.0."""
    out = np.mod(np.asarray(C, dtype=np.float64), 1.0)
    out = np.where(out >= 1.0, 0.0, out)
    out = np.where(out == 0.0, 0.0, out)
    return np.ascontiguousarray(out, dtype=np.float64)


def normalize_periodic(
    B: np.ndarray,
    C: np.ndarray,
    delta: float = 0.99,
    pin_first_coset: bool = True,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Canonicalize a K-coset periodic quantizer (B, C) to Dual-LLL lower-triangular form.

    Parameters
    ----------
    B : (n, n) float64
        Row-generator matrix of base lattice Lambda.
    C : (K, n) float64
        Coset shift coordinates in basis B (Euclidean shifts are t_k = C[k] @ B).
    delta : float
        LLL Lovasz parameter.
    pin_first_coset : bool
        If True, translate all cosets by -C_new[0] so C_new[0] == 0.
        Set False when preserving exact spatial coupling to a reference quantizer whose
        coset 0 was shifted!

    Returns
    -------
    L : (n, n) float64
        Lower-triangular basis with positive diagonal and prod(diag(L)) == K (det(L)/K == 1).
    C_new : (K, n) float64
        Transformed fractional cosets in [0, 1)^n satisfying C_new = (C @ V) mod 1
        (optionally shifted by -C_new[0]).
    U : (n, n) int64
        Unimodular basis transform in GL(n, Z).
    V : (n, n) int64
        Exact inverse V = U^{-1} in GL(n, Z).
    Q : (n, n) float64
        Orthogonal rotation matrix satisfying U @ (scale * B) == L @ Q.
    """
    B_arr = np.asarray(B, dtype=np.float64)
    C_arr = np.asarray(C, dtype=np.float64)
    if B_arr.ndim != 2 or B_arr.shape[0] != B_arr.shape[1]:
        raise ValueError(f"B must be square (n, n), got {B_arr.shape}")
    n = B_arr.shape[0]
    if C_arr.ndim != 2 or C_arr.shape[1] != n or C_arr.shape[0] < 1:
        raise ValueError(f"C must have shape (K, {n}) with K >= 1, got {C_arr.shape}")
    K = C_arr.shape[0]

    L_unit, U, V, Q = prepare_dual_lll_lower_with_transform(B_arr, delta=delta, normalize_vol=True)
    # Rescale so det(L) == K  <=>  average Voronoi cell covolume V = det(L) / K == 1.0
    scale_K = float(K) ** (1.0 / n)
    L = np.ascontiguousarray(L_unit * scale_K, dtype=np.float64)

    # Exact fractional transform: c_k B = (c_k V) (U B) = (c_k V) L_raw Q
    C_new = wrap_unit_torus(C_arr @ V.astype(np.float64))
    if pin_first_coset:
        C_new = wrap_unit_torus(C_new - C_new[0:1])
        C_new[0] = 0.0
    return L, C_new, U, V, Q


def periodic_from_euclidean_shifts(
    B: np.ndarray,
    T_euclid: np.ndarray,
    delta: float = 0.99,
    pin_first_coset: bool = True,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Build normalized (L, C) from base generator B and Euclidean shift rows T_euclid [K, n]."""
    B_arr = np.asarray(B, dtype=np.float64)
    T_arr = np.asarray(T_euclid, dtype=np.float64)
    C_frac = np.linalg.solve(B_arr.T, T_arr.T).T
    return normalize_periodic(B_arr, C_frac, delta=delta, pin_first_coset=pin_first_coset)


def _is_lower_triangular_positive(L: np.ndarray, tol: float = 1e-10) -> bool:
    """Return True iff L is finite, square, lower-triangular (within per-entry tol), with positive diagonal."""
    if L.ndim != 2 or L.shape[0] != L.shape[1] or L.shape[0] < 1:
        return False
    if not np.all(np.isfinite(L)):
        return False
    diag = np.diag(L)
    if np.any(diag <= 0.0):
        return False
    n = L.shape[0]
    if n == 1:
        return True
    ii, jj = np.triu_indices(n, k=1)
    entry_scale = np.minimum(diag[ii], diag[jj])
    return bool(np.all(np.abs(L[ii, jj]) <= tol * entry_scale))


def _ensure_lower_tri_for_norms(L: np.ndarray) -> np.ndarray:
    """Return strictly lower-triangular L_tri with positive diagonal and L_tri @ L_tri.T == L @ L.T."""
    L_arr = np.asarray(L, dtype=np.float64)
    if (
        L_arr.ndim != 2
        or L_arr.shape[0] != L_arr.shape[1]
        or L_arr.shape[0] < 1
        or not np.all(np.isfinite(L_arr))
    ):
        raise ValueError(f"L must be a finite square matrix, got shape {L_arr.shape}")
    diag = np.diag(L_arr)
    if np.all(diag > 0.0) and np.all(np.triu(L_arr, k=1) == 0.0):
        return np.ascontiguousarray(L_arr, dtype=np.float64)
    _, R = np.linalg.qr(L_arr.T)
    signs = np.where(np.diag(R) >= 0.0, 1.0, -1.0)
    L_tri = np.tril((R * signs[:, None]).T)
    if np.any(np.diag(L_tri) <= 0.0):
        raise ValueError("L is singular (non-positive diagonal after QR)")
    return np.ascontiguousarray(L_tri, dtype=np.float64)


def _safe_sigma_bounds(L_tri: np.ndarray) -> tuple[float, float]:
    """Return certified (sigma_min_safe, sigma_max_safe) for strictly lower-triangular L_tri.

    Uses exact unpivoted forward-substitution inversion L_inv ≈ L_tri^{-1} plus Higham's
    rigorous Banach-lemma residual bound:
        ||L_tri @ L_inv - I||_F <= ||fl(L_tri @ L_inv - I)||_F + gamma_n * |||L_tri| @ |L_inv|||_F + u * sqrt(n)
    so sigma_min_safe is a guaranteed lower bound on sigma_min(L_tri) even when cond(L_tri) >= 1e13
    (where raw svd(L_tri)[-1] can overestimate sigma_min and cause false CVP/spectral pruning).
    Falls back to sigma_min_safe = 0.0 whenever the Banach residual is not strictly certifiable (< 0.5).
    """
    n = L_tri.shape[0]
    try:
        smax = float(np.linalg.svd(L_tri, compute_uv=False)[0])
    except np.linalg.LinAlgError:
        smax = float(np.linalg.norm(L_tri, ord="fro"))
    sigma_max_safe = max(0.0, smax * (1.0 + 1e-11))

    # Exact forward-substitution inverse of lower-triangular L_tri (zero pivoting)
    X = np.zeros((n, n), dtype=np.float64)
    for j in range(n):
        djj = float(L_tri[j, j])
        if djj <= 0.0 or not math.isfinite(djj):
            return 0.0, sigma_max_safe
        X[j, j] = 1.0 / djj
        for i in range(j + 1, n):
            X[i, j] = -float(np.dot(L_tri[i, j:i], X[j:i, j])) / float(L_tri[i, i])
    if not np.all(np.isfinite(X)):
        return 0.0, sigma_max_safe

    u = 1.1102230246251565e-16  # IEEE-754 binary64 unit roundoff 2^-53
    gamma_n = (n * u) / max(1.0 - n * u, 0.5)
    resid_fl = float(np.linalg.norm(L_tri @ X - np.eye(n, dtype=np.float64), ord="fro"))
    abs_err = gamma_n * float(np.linalg.norm(np.abs(L_tri) @ np.abs(X), ord="fro")) + u * math.sqrt(n)
    rho = resid_fl + abs_err
    if not math.isfinite(rho) or rho >= 0.5:
        return 0.0, sigma_max_safe

    try:
        inv_norm = float(np.linalg.svd(X, compute_uv=False)[0])
    except np.linalg.LinAlgError:
        inv_norm = float(np.linalg.norm(X, ord="fro"))
    if not math.isfinite(inv_norm) or inv_norm <= 0.0:
        return 0.0, sigma_max_safe
    sigma_min_safe = ((1.0 - rho) / inv_norm) * (1.0 - 1e-11)
    return max(0.0, sigma_min_safe), sigma_max_safe


def _babai_lower_residuals(L_tri: np.ndarray, Z: np.ndarray) -> np.ndarray:
    """Vectorized 1-pass Babai nearest-plane residual (Z - U) @ L_tri with exact integer U."""
    n = L_tri.shape[0]
    U = np.zeros_like(Z, dtype=np.float64)
    for k in range(n - 1, -1, -1):
        c = Z[..., k].copy()
        if k < n - 1:
            c = c + ((Z[..., k + 1 :] - U[..., k + 1 :]) @ L_tri[k + 1 :, k]) / L_tri[k, k]
        U[..., k] = np.rint(c)
    return (Z - U) @ L_tri


def _validate_periodic_batch(
    L_batch: np.ndarray,
    C_batch: np.ndarray,
    *,
    check_unit_covolume: bool = True,
) -> tuple[np.ndarray, np.ndarray]:
    """Validate shapes, finiteness, lower-triangularity, positive diagonal, and det(L)/K == 1."""
    L_arr = np.ascontiguousarray(np.array(L_batch, dtype=np.float64, copy=True), dtype=np.float64)
    C_raw = np.asarray(C_batch, dtype=np.float64)
    if L_arr.ndim != 3 or L_arr.shape[1] != L_arr.shape[2]:
        raise ValueError(f"L_batch must be (R, n, n), got {L_arr.shape}")
    R, n, _ = L_arr.shape
    if R < 1 or n < 1 or n > 24:
        raise ValueError(f"Invalid R={R}, n={n} (expected R >= 1, 1 <= n <= 24)")
    if C_raw.ndim != 3 or C_raw.shape[0] != R or C_raw.shape[2] != n or C_raw.shape[1] < 1:
        raise ValueError(f"C_batch must be ({R}, K, {n}) with K >= 1, got {C_raw.shape}")
    if not np.all(np.isfinite(L_arr)):
        raise ValueError("L_batch contains NaN or Inf")
    if not np.all(np.isfinite(C_raw)):
        raise ValueError("C_batch contains NaN or Inf")
    K = C_raw.shape[1]
    for r in range(R):
        Lr = L_arr[r]
        if not _is_lower_triangular_positive(Lr):
            raise ValueError(
                f"L_batch[{r}] must be lower-triangular with strictly positive diagonal"
            )
        L_arr[r] = np.tril(Lr)
        if check_unit_covolume:
            det_L = float(np.prod(np.diag(L_arr[r])))
            if abs(det_L / float(K) - 1.0) > 1e-6:
                raise ValueError(
                    f"Periodic quantizer L_batch[{r}] not normalized to det(L)/K == 1: "
                    f"det(L)={det_L}, K={K}, det/K={det_L / K}"
                )
    C_arr = np.ascontiguousarray(wrap_unit_torus(C_raw), dtype=np.float64)
    return L_arr, C_arr


def _validate_unimodular_batch(V_batch: np.ndarray, R: int, n: int) -> np.ndarray:
    """Validate V_batch has integer dtype and every V_batch[r] is unimodular in GL(n, Z)."""
    V_raw = np.asarray(V_batch)
    if not np.issubdtype(V_raw.dtype, np.integer):
        raise ValueError(f"V_batch must have integer dtype, got {V_raw.dtype}")
    if V_raw.ndim == 2:
        V_raw = V_raw[None, :, :]
    if V_raw.shape != (R, n, n):
        raise ValueError(f"V_batch must have shape ({R}, {n}, {n}), got {V_raw.shape}")
    V_arr = np.ascontiguousarray(V_raw, dtype=np.int64)
    eye_n = np.eye(n, dtype=np.int64)
    for r in range(R):
        Vr = V_arr[r]
        Vr_f = Vr.astype(np.float64)
        det_f = float(np.linalg.det(Vr_f))
        if not math.isfinite(det_f) or abs(abs(det_f) - 1.0) > 1e-4:
            raise ValueError(f"V_batch[{r}] is not unimodular (|det(V)| = {abs(det_f):.6g} != 1)")
        try:
            V_inv = np.rint(np.linalg.inv(Vr_f)).astype(np.int64)
        except np.linalg.LinAlgError as exc:
            raise ValueError(f"V_batch[{r}] is singular and not unimodular") from exc
        if not np.array_equal(Vr @ V_inv, eye_n):
            raise ValueError(f"V_batch[{r}] failed exact integer unimodularity check V @ V^-1 == I")
    return V_arr


def _prep_cvp_cache(L_tri: np.ndarray) -> tuple[list[float], list[float], list[list[float]]]:
    """Pre-extract lower-triangular diagonal, reciprocal diagonal, and column tails for fast CVP."""
    n = L_tri.shape[0]
    diag = [float(L_tri[i, i]) for i in range(n)]
    inv_d = [1.0 / d for d in diag]
    col_tail = [[float(L_tri[i, k]) for i in range(k + 1, n)] for k in range(n)]
    return diag, inv_d, col_tail


def _cpu_cvp_bounded(
    L_tri: np.ndarray,
    z: np.ndarray,
    init_best_d2: float = float("inf"),
    stop_if_le_d2: float | None = None,
    cvp_cache: tuple[list[float], list[float], list[list[float]]] | None = None,
) -> tuple[float, np.ndarray | None, int, bool]:
    """Exact Schnorr-Euchner CVP on lower-triangular L_tri with incumbent pruning & early stop.

    Searches strictly for lattice points with ||(z - u) @ L_tri||^2 < init_best_d2.
    Returns (best_d2, best_e, visited_nodes, improved).
    If improved is False, no lattice point strictly closer than init_best_d2 exists.
    If stop_if_le_d2 is not None, terminates immediately upon finding any lattice point
    whose exact reconstructed squared norm ||e||^2 <= stop_if_le_d2.
    """
    n = L_tri.shape[0]
    diag, _inv_d, col_tail = _prep_cvp_cache(L_tri) if cvp_cache is None else cvp_cache
    z_list = [float(z[i]) for i in range(n)]

    partial_dist = [0.0] * n
    ck_arr = [0.0] * n
    y_cur = [0.0] * n
    y_best: list[float] | None = None
    u_cur = [0] * n
    step_cur = [0] * n

    best_dist = float(init_best_d2)
    nodes = 0
    k = n - 1
    partial_dist[k] = 0.0
    ck_arr[k] = 0.0
    cen0 = z_list[k]
    u0 = round(cen0)
    u_cur[k] = u0
    step_cur[k] = 1 if cen0 >= u0 else -1
    sumprod = math.sumprod

    while True:
        nodes += 1
        yk = z_list[k] - u_cur[k]
        dk = yk * diag[k] + ck_arr[k]
        new_dist = partial_dist[k] + dk * dk
        if new_dist < best_dist:
            y_cur[k] = yk
            if k > 0:
                k -= 1
                partial_dist[k] = new_dist
                ck = sumprod(y_cur[k + 1 :], col_tail[k])
                ck_arr[k] = ck
                cen = z_list[k] + ck / diag[k]
                uk = round(cen)
                u_cur[k] = uk
                step_cur[k] = 1 if cen >= uk else -1
            else:
                best_dist = new_dist
                y_best = y_cur.copy()
                if stop_if_le_d2 is not None and new_dist <= stop_if_le_d2:
                    e_chk = np.asarray(y_best, dtype=np.float64) @ L_tri
                    d2_chk = float(np.dot(e_chk, e_chk))
                    if d2_chk <= stop_if_le_d2:
                        return d2_chk, e_chk, nodes, True
                k = 1
                if k >= n:
                    break
                sk = step_cur[k]
                u_cur[k] += sk
                step_cur[k] = -sk - (1 if sk > 0 else -1)
        else:
            k += 1
            if k >= n:
                break
            sk = step_cur[k]
            u_cur[k] += sk
            step_cur[k] = -sk - (1 if sk > 0 else -1)

    if y_best is None:
        return float(init_best_d2), None, nodes, False
    e = np.asarray(y_best, dtype=np.float64) @ L_tri
    return float(np.dot(e, e)), e, nodes, True


def cpu_periodic_cvp_exact(
    L: np.ndarray,
    C: np.ndarray,
    z: np.ndarray,
    sigma_min: float | None = None,
    stop_if_le_d2: float | None = None,
    cvp_cache: tuple[list[float], list[float], list[list[float]]] | None = None,
) -> tuple[float, int, np.ndarray, int]:
    """Independent pure-CPU exact K-coset CVP for P = Union_k (Lambda_L + C[k] @ L).

    Returns (best_d2, best_k, e_vec, total_nodes) where e_vec = y_best @ L.
    Uses certified spectral lower-bound pruning sigma_min_safe(L) * ||wrap(z - C[k])||_2,
    exact Babai upper-bound witness seeding, and cross-coset incumbent-bound Schnorr-Euchner
    pruning (preserving exact lowest-index tie-breaking when stop_if_le_d2 is None).
    If stop_if_le_d2 is provided, stops early as soon as any coset achieves d2 <= stop_if_le_d2
    (provably certifying dist(z@L, P)^2 <= stop_if_le_d2).
    """
    L_arr = _ensure_lower_tri_for_norms(L)
    C_arr = np.asarray(C, dtype=np.float64)
    z_arr = np.asarray(z, dtype=np.float64)
    K = C_arr.shape[0]
    cache = _prep_cvp_cache(L_arr) if cvp_cache is None else cvp_cache
    best_d2 = float("inf")
    best_k = 0
    best_e = np.zeros_like(z_arr)
    tot_nodes = 0

    if K >= 4 or stop_if_le_d2 is not None:
        smin = (
            _safe_sigma_bounds(L_arr)[0]
            if sigma_min is None
            else float(sigma_min)
        )
        diff_all = z_arr[None, :] - C_arr
        rc_all = diff_all - np.rint(diff_all)
        e_babai = _babai_lower_residuals(L_arr, rc_all)
        ub_per_k = np.sum(e_babai * e_babai, axis=1)
        k_min = int(np.argmin(ub_per_k))
        ub_d2 = float(ub_per_k[k_min])
        # Seed with the exact Babai witness so we can never return +inf even under extreme shear
        best_d2 = ub_d2
        best_k = k_min
        best_e = e_babai[k_min].copy()
        if ub_d2 == 0.0:
            return 0.0, k_min, best_e, 0
        if stop_if_le_d2 is not None and ub_d2 <= stop_if_le_d2:
            return ub_d2, k_min, best_e, 0
        lb_d2 = (smin * smin) * np.sum(rc_all * rc_all, axis=1)
        order = np.argsort(ub_per_k) if stop_if_le_d2 is not None else range(K)
        for k in order:
            k_i = int(k)
            if best_d2 == 0.0 and (stop_if_le_d2 is not None or k_i >= best_k):
                break
            if smin > 0.0 and lb_d2[k_i] > best_d2 * (1.0 + 1e-11):
                continue
            d2, e_vec, nodes, improved = _cpu_cvp_bounded(
                L_arr,
                rc_all[k_i],
                init_best_d2=best_d2 * (1.0 + 1e-11),
                stop_if_le_d2=stop_if_le_d2,
                cvp_cache=cache,
            )
            tot_nodes += nodes
            if improved and e_vec is not None and (
                d2 < best_d2 or (stop_if_le_d2 is None and d2 == best_d2 and k_i < best_k)
            ):
                best_d2 = d2
                best_k = k_i
                best_e = e_vec
                if stop_if_le_d2 is not None and best_d2 <= stop_if_le_d2:
                    return float(best_d2), best_k, best_e, tot_nodes
        return float(best_d2), best_k, best_e, tot_nodes

    for k in range(K):
        rc = z_arr - C_arr[k]
        rc = rc - np.rint(rc)
        bound = float("inf") if math.isinf(best_d2) else (best_d2 * (1.0 + 1e-11) if best_d2 > 0.0 else 0.0)
        if bound == 0.0:
            break
        d2, e_vec, nodes, improved = _cpu_cvp_bounded(
            L_arr,
            rc,
            init_best_d2=bound,
            cvp_cache=cache,
        )
        tot_nodes += nodes
        if improved and e_vec is not None and d2 < best_d2:
            best_d2 = d2
            best_k = k
            best_e = e_vec
    return float(best_d2), best_k, best_e, tot_nodes


def min_coset_separation(L: np.ndarray, C: np.ndarray) -> float:
    """Exact minimum Euclidean distance between distinct cosets modulo Lambda_L.

    Uses centered torus differences in [-0.5, 0.5]^n (preserving full 53-bit precision
    even for sub-1e-10 anisotropic separations), exact Babai upper bound, unclamped
    spectral lower bound sigma_min(L) * ||dz||_2 pruning, incumbent-bounded Schnorr-Euchner
    CVP, and provably exact Euclidean-Lipschitz cluster pruning:
        |dist(dz_j @ L, Lambda) - dist(dz_rep @ L, Lambda)| <= r_j,
        r_j = min(||wrap(dz_j - dz_rep) @ L||_2, ||wrap(-dz_j - dz_rep) @ L||_2).
    Never drops a pair unless its exact Lipschitz lower bound provably exceeds best_d.
    Returns +inf for K == 1; returns 0.0 if two cosets coincide modulo Lambda_L.
    """
    L_arr = _ensure_lower_tri_for_norms(L)
    C_arr = np.asarray(C, dtype=np.float64)
    C_arr = C_arr - np.rint(C_arr)
    K = C_arr.shape[0]
    if K <= 1:
        return float("inf")
    sigma_min, _ = _safe_sigma_bounds(L_arr)
    row_norms_L = np.linalg.norm(L_arr, axis=1)
    cvp_cache = _prep_cvp_cache(L_arr)

    # Vectorized centered pairwise torus differences in (-0.5, 0.5]^n
    ii, jj = np.triu_indices(K, k=1)
    raw = C_arr[ii] - C_arr[jj]
    dz_all = raw - np.rint(raw)
    dz_all = np.where(dz_all == -0.5, 0.5, dz_all)
    dz_all = np.where(dz_all == 0.0, 0.0, dz_all)
    l2_all = np.linalg.norm(dz_all, axis=1)
    if float(np.min(l2_all)) == 0.0:
        return 0.0

    # Vectorized exact Babai upper bound across ALL K*(K-1)/2 pairs
    e_babai = _babai_lower_residuals(L_arr, dz_all)
    ub_all = np.linalg.norm(e_babai, axis=1)
    best_d = float(np.min(ub_all))
    if best_d == 0.0:
        return 0.0

    # Pre-filter by exact unclamped spectral lower bound
    if sigma_min > 0.0:
        active = np.flatnonzero(sigma_min * l2_all < best_d * (1.0 + 1e-12))
    else:
        active = np.arange(dz_all.shape[0])
    if active.size == 0:
        return best_d

    # Group floating-point-jitter duplicates modulo Z^n and +/- sign using modular integer hash,
    # then certify EVERY cluster member with its exact Euclidean-Lipschitz radius r_j!
    q_mod = 10**11
    dz_act = dz_all[active]
    q_pos = np.rint(dz_act * q_mod).astype(np.int64) % q_mod
    q_neg = np.rint((-dz_act) * q_mod).astype(np.int64) % q_mod
    buckets: dict[tuple[int, ...], list[int]] = {}
    for pos_i, orig_idx in enumerate(active):
        k1 = tuple(q_pos[pos_i].tolist())
        k2 = tuple(q_neg[pos_i].tolist())
        key = min(k1, k2)
        buckets.setdefault(key, []).append(int(orig_idx))

    # Build verified clusters: (rep_idx, members=[(idx, r_j), ...], r_max, min_ub, min_l2)
    # Any bucket member whose Euclidean offset r_j exceeds 1e-9 * best_d is split into its own
    # singleton cluster (protects anisotropic sub-1e-9 regimes from over-broad cluster radii).
    clusters: list[tuple[int, list[tuple[int, float]], float, float, float]] = []
    split_tol = 1e-9 * max(best_d, 1e-300)
    for idxs in buckets.values():
        if len(idxs) == 1:
            idx0 = idxs[0]
            clusters.append((idx0, [], 0.0, float(ub_all[idx0]), float(l2_all[idx0])))
            continue
        # Pick bucket member with smallest Babai upper bound as representative
        rep_pos = min(range(len(idxs)), key=lambda i: float(ub_all[idxs[i]]))
        rep_idx = idxs[rep_pos]
        z_rep = dz_all[rep_idx]
        other_idxs = [idx for pos_i, idx in enumerate(idxs) if pos_i != rep_pos]
        Z_oth = dz_all[other_idxs]
        d_pos = Z_oth - z_rep[None, :]
        m_pos = np.rint(d_pos)
        w_pos = d_pos - m_pos
        d_neg = -Z_oth - z_rep[None, :]
        m_neg = np.rint(d_neg)
        w_neg = d_neg - m_neg
        wrap_eps_pos = 2.220446049250313e-16 * np.linalg.norm((m_pos != 0.0) * row_norms_L[None, :], axis=1)
        wrap_eps_neg = 2.220446049250313e-16 * np.linalg.norm((m_neg != 0.0) * row_norms_L[None, :], axis=1)
        r_vec = np.minimum(
            np.linalg.norm(w_pos @ L_arr, axis=1) + wrap_eps_pos,
            np.linalg.norm(w_neg @ L_arr, axis=1) + wrap_eps_neg,
        )
        kept_members: list[tuple[int, float]] = []
        r_max = 0.0
        min_ub = float(ub_all[rep_idx])
        min_l2 = float(l2_all[rep_idx])
        for idx_o, r_val in zip(other_idxs, r_vec, strict=True):
            r_f = float(r_val)
            if r_f <= split_tol:
                kept_members.append((idx_o, r_f))
                r_max = max(r_max, r_f)
                min_ub = min(min_ub, float(ub_all[idx_o]))
                min_l2 = min(min_l2, float(l2_all[idx_o]))
            else:
                clusters.append((idx_o, [], 0.0, float(ub_all[idx_o]), float(l2_all[idx_o])))
        clusters.append((rep_idx, kept_members, r_max, min_ub, min_l2))

    # Visit clusters with smallest Babai upper bound first so best_d tightens immediately
    clusters.sort(key=lambda c: (c[3], c[4]))

    for rep_idx, members, r_max, _min_ub, min_l2 in clusters:
        if sigma_min > 0.0 and sigma_min * min_l2 >= best_d * (1.0 + 1e-12):
            continue
        # Search z_rep up to (best_d + r_max); if no lattice point exists inside that ball,
        # then dist(z_rep @ L, Lambda) >= best_d + r_max, so EVERY member provably has dist >= best_d!
        rad_rep = (best_d + r_max) * (1.0 + 1e-12)
        d2_rep, _, _, imp_rep = _cpu_cvp_bounded(
            L_arr,
            dz_all[rep_idx],
            init_best_d2=rad_rep * rad_rep,
            cvp_cache=cvp_cache,
        )
        if not imp_rep:
            continue
        d_rep = math.sqrt(max(d2_rep, 0.0))
        if d_rep < best_d:
            best_d = d_rep
            if best_d == 0.0:
                return 0.0
        # Exact Lipschitz verification of any member whose lower bound d_rep - r_j < best_d
        for idx_m, r_j in members:
            if r_j == 0.0:
                continue
            if d_rep * (1.0 - 1e-13) - r_j * (1.0 + 1e-12) >= best_d:
                continue
            if sigma_min > 0.0 and sigma_min * float(l2_all[idx_m]) >= best_d * (1.0 + 1e-12):
                continue
            rad_m = best_d * (1.0 + 1e-12)
            d2_m, _, _, imp_m = _cpu_cvp_bounded(
                L_arr,
                dz_all[idx_m],
                init_best_d2=rad_m * rad_m,
                cvp_cache=cvp_cache,
            )
            if imp_m:
                d_m = math.sqrt(max(d2_m, 0.0))
                if d_m < best_d:
                    best_d = d_m
                    if best_d == 0.0:
                        return 0.0
    return best_d


def deduplicate_cosets(
    L: np.ndarray,
    C: np.ndarray,
    tol: float = 1e-7,
) -> np.ndarray:
    """Remove duplicate cosets modulo Z^n within exact Euclidean tolerance `tol`."""
    L_tri = _ensure_lower_tri_for_norms(L)
    C_w = wrap_unit_torus(C)
    cvp_cache = _prep_cvp_cache(L_tri)
    tol2 = float(tol) * float(tol)
    kept: list[np.ndarray] = []
    for row in C_w:
        is_dup = False
        for prev in kept:
            dz_c = row - prev
            dz_c -= np.rint(dz_c)
            e_direct = dz_c @ L_tri
            if float(np.dot(e_direct, e_direct)) < tol2:
                is_dup = True
                break
            d2, _, _, imp = _cpu_cvp_bounded(
                L_tri,
                dz_c,
                init_best_d2=tol2 * (1.0 + 1e-11),
                stop_if_le_d2=tol2,
                cvp_cache=cvp_cache,
            )
            if imp and d2 < tol2:
                is_dup = True
                break
        if not is_dup:
            kept.append(row)
    return np.ascontiguousarray(np.vstack(kept), dtype=np.float64)


def analyze_periodic_structure(
    L: np.ndarray,
    C: np.ndarray,
    tol: float = 1e-5,
) -> dict[str, Any]:
    """Certify unit-covolume normalization, coset separation, stabilizer, and non-lattice status.

    A periodic union P = Union_{k<K} (Lambda + t_k) with t_0 = 0 is a lattice iff
    P is closed under subtraction: (t_a - t_b) in P for all a, b.
    We compute the exact Euclidean group-closure defect:
        delta_lattice(P) = max_{a, b} dist((c_a - c_b) @ L, P)
    via provably exact branch-and-bound over ALL K*(K-1) difference targets using
    vectorized Babai upper bounds, incumbent-bounded early-exit CVP, and exact
    Euclidean-Lipschitz cluster pruning (zero heuristic target truncation!).
    If min_coset_sep > tol and delta_lattice(P) > tol, then P is provably a genuine
    non-lattice periodic point set!
    """
    L_tri = _ensure_lower_tri_for_norms(L)
    C_in = np.asarray(C, dtype=np.float64)
    n = L_tri.shape[0]
    K = C_in.shape[0]
    # Shift internally so c_0 = 0 and center in [-0.5, 0.5] to avoid 1.0 - eps precision loss
    C0 = C_in - C_in[0:1]
    C0 -= np.rint(C0)
    C0[0] = 0.0

    det_L = float(np.prod(np.diag(L_tri)))
    covol_per_point = det_L / float(K)
    covol_err = abs(covol_per_point - 1.0)
    min_sep = min_coset_separation(L_tri, C0)

    if K == 1:
        return {
            "n": n,
            "K": 1,
            "det_L": det_L,
            "covolume_per_point": covol_per_point,
            "covolume_err": covol_err,
            "min_coset_sep": float("inf"),
            "group_closure_defect": 0.0,
            "is_nonlattice": False,
            "stabilizer_size": 1,
            "effective_K": 1,
        }

    # Certified spectral bounds (safe for arbitrary condition numbers)
    sigma_min, sigma_max = _safe_sigma_bounds(L_tri)
    row_norms_L = np.linalg.norm(L_tri, axis=1)
    torus_zero_tol = (tol / max(sigma_max, 1.0)) * (1.0 - 1e-11)
    torus_nonz_tol = float("inf") if sigma_min <= 0.0 else (tol / sigma_min) * (1.0 + 1e-11)
    cvp_cache = _prep_cvp_cache(L_tri)

    # 1. Exact translation stabilizer: shifts s such that {C0[k] + C0[s]} == C0 mod Z^n
    stab_size = 0
    tol2 = float(tol) * float(tol)
    for s in range(K):
        shifted = C0 + C0[s : s + 1]  # [K, n]
        shifted -= np.rint(shifted)
        diffs = shifted[:, None, :] - C0[None, :, :]
        diffs -= np.rint(diffs)
        l2_min = np.min(np.linalg.norm(diffs, axis=-1), axis=1)
        worst_l2 = float(np.max(l2_min))
        if worst_l2 <= torus_zero_tol:
            stab_size += 1
        elif worst_l2 <= torus_nonz_tol:
            ok = True
            for k in range(K):
                if l2_min[k] > torus_zero_tol:
                    d2, _, _, _ = cpu_periodic_cvp_exact(
                        L_tri,
                        C0,
                        shifted[k],
                        sigma_min=sigma_min,
                        stop_if_le_d2=tol2,
                        cvp_cache=cvp_cache,
                    )
                    if math.sqrt(max(d2, 0.0)) > tol:
                        ok = False
                        break
            if ok:
                stab_size += 1

    # 2. Provably exact group-closure defect: max_{a, b} dist((C0[a] - C0[b]) @ L, P)
    # Build all K*(K-1) non-trivial difference targets (b >= 1, a != b), compute exact
    # vectorized Babai upper bounds ub(t) >= dist(t @ L, P) for EVERY target, group FP-jitter
    # duplicates with exact Euclidean-Lipschitz radii r_j = ||wrap(t_j - t_rep) @ L||_2,
    # and terminate exact CVP ONLY once cluster_ub <= max_defect.
    t_rows = [
        (d := C0[a] - C0[b]) - np.rint(d)
        for a in range(K)
        for b in range(1, K)
        if a != b
    ]

    max_defect = 0.0
    if t_rows:
        T_mat = np.asarray(t_rows, dtype=np.float64)  # [M, n]
        M = T_mat.shape[0]
        ub_all = np.empty(M, dtype=np.float64)
        # Full-K vectorized 1-pass Babai upper bound over chunks (tight + low memory)
        chunk_sz = max(16, min(256, 4096 // max(K, 1)))
        for start in range(0, M, chunk_sz):
            T_blk = T_mat[start : start + chunk_sz]  # [B, n]
            diff = T_blk[:, None, :] - C0[None, :, :]  # [B, K, n]
            r_cent = diff - np.rint(diff)
            e_babai = _babai_lower_residuals(L_tri, r_cent)
            d_babai = np.linalg.norm(e_babai, axis=-1)  # [B, K]
            ub_all[start : start + chunk_sz] = np.min(d_babai, axis=1)

        # Group FP-jitter duplicates modulo Z^n (no sign flip: P need not equal -P!)
        q_mod = 10**11
        q_keys = np.rint(T_mat * q_mod).astype(np.int64) % q_mod
        t_buckets: dict[tuple[int, ...], list[int]] = {}
        for m_idx in range(M):
            if float(ub_all[m_idx]) == 0.0:
                continue
            t_buckets.setdefault(tuple(q_keys[m_idx].tolist()), []).append(m_idx)

        # Build Lipschitz-verified clusters: (rep_idx, members=[(idx, r_j)], r_max, max_ub)
        t_clusters: list[tuple[int, list[tuple[int, float]], float, float]] = []
        for idxs in t_buckets.values():
            if len(idxs) == 1:
                i0 = idxs[0]
                t_clusters.append((i0, [], 0.0, float(ub_all[i0])))
                continue
            rep_pos = max(range(len(idxs)), key=lambda i: float(ub_all[idxs[i]]))
            rep_idx = idxs[rep_pos]
            t_rep = T_mat[rep_idx]
            ub_rep = float(ub_all[rep_idx])
            split_tol = 1e-9 * max(ub_rep, 1e-300)
            other_idxs = [idx for pos_i, idx in enumerate(idxs) if pos_i != rep_pos]
            d_oth = T_mat[other_idxs] - t_rep[None, :]
            m_oth = np.rint(d_oth)
            w_oth = d_oth - m_oth
            wrap_eps = 2.220446049250313e-16 * np.linalg.norm((m_oth != 0.0) * row_norms_L[None, :], axis=1)
            r_vec = np.linalg.norm(w_oth @ L_tri, axis=1) + wrap_eps
            kept_m: list[tuple[int, float]] = []
            r_max = 0.0
            max_ub = ub_rep
            for idx_o, r_val in zip(other_idxs, r_vec, strict=True):
                r_f = float(r_val)
                if r_f <= split_tol:
                    kept_m.append((idx_o, r_f))
                    r_max = max(r_max, r_f)
                    max_ub = max(max_ub, float(ub_all[idx_o]))
                else:
                    t_clusters.append((idx_o, [], 0.0, float(ub_all[idx_o])))
            t_clusters.append((rep_idx, kept_m, r_max, max_ub))

        # Sort descending by rigorous cluster upper bound max_ub
        t_clusters.sort(key=lambda c: -c[3])
        for rep_idx, members, r_max, cluster_ub in t_clusters:
            if cluster_ub <= max_defect or cluster_ub == 0.0:
                break
            # If dist(t_rep @ L, P) <= max_defect - r_max, then EVERY member has dist <= max_defect!
            early_thresh = max_defect * (1.0 - 1e-12) - r_max * (1.0 + 1e-12)
            stop_d2 = (early_thresh * early_thresh) if early_thresh > 0.0 else None
            d2_rep, _, _, _ = cpu_periodic_cvp_exact(
                L_tri,
                C0,
                T_mat[rep_idx],
                sigma_min=sigma_min,
                stop_if_le_d2=stop_d2,
                cvp_cache=cvp_cache,
            )
            d_rep = math.sqrt(max(d2_rep, 0.0))
            max_defect = max(max_defect, d_rep)
            if stop_d2 is not None and d2_rep <= stop_d2:
                continue
            for idx_m, r_j in members:
                if r_j == 0.0:
                    continue
                if float(ub_all[idx_m]) <= max_defect:
                    continue
                if d_rep * (1.0 + 1e-13) + r_j * (1.0 + 1e-12) <= max_defect:
                    continue
                d2_m, _, _, _ = cpu_periodic_cvp_exact(
                    L_tri,
                    C0,
                    T_mat[idx_m],
                    sigma_min=sigma_min,
                    stop_if_le_d2=(max_defect * max_defect if max_defect > 0.0 else None),
                    cvp_cache=cvp_cache,
                )
                d_m = math.sqrt(max(d2_m, 0.0))
                max_defect = max(max_defect, d_m)

    eff_K = K // max(stab_size, 1) if (stab_size > 0 and K % stab_size == 0) else K
    is_nonlattice = (min_sep > tol) and (max_defect > tol)
    return {
        "n": n,
        "K": K,
        "det_L": det_L,
        "covolume_per_point": covol_per_point,
        "covolume_err": covol_err,
        "min_coset_sep": min_sep,
        "group_closure_defect": max_defect,
        "is_nonlattice": bool(is_nonlattice),
        "stabilizer_size": int(stab_size),
        "effective_K": int(eff_K),
    }


# ============================================================================
# 3. Resident CUDA sm_89 Multi-Coset Engine (`periodic_cvp_sm89.dll`)
# ============================================================================

class GpuPeriodicCVP:
    """Resident sm_89 FP64 GPU Multi-Coset Periodic CVP, Joint MM, and Paired-CRN Engine."""

    def __init__(self) -> None:
        if not PERIODIC_DLL_PATH.exists():
            raise FileNotFoundError(f"Missing {PERIODIC_DLL_PATH}; build periodic_cvp_sm89.dll first.")
        self._dll = ctypes.CDLL(str(PERIODIC_DLL_PATH))

        self._dll.pcvp_init.argtypes = [ctypes.c_char_p]
        self._dll.pcvp_init.restype = ctypes.c_int

        self._dll.pcvp_shutdown.argtypes = []
        self._dll.pcvp_shutdown.restype = None

        c_dbl_p = ctypes.POINTER(ctypes.c_double)
        c_i64_p = ctypes.POINTER(ctypes.c_int64)
        c_i32_p = ctypes.POINTER(ctypes.c_int32)

        self._dll.pcvp_batch_mm_fp64.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, ctypes.c_uint64,
            c_dbl_p, c_dbl_p,
            c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        self._dll.pcvp_batch_mm_fp64.restype = ctypes.c_int

        self._dll.pcvp_eval_nsm_fp64.argtypes = [
            ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64,
            c_dbl_p, c_dbl_p,
            c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        self._dll.pcvp_eval_nsm_fp64.restype = ctypes.c_int

        self._dll.pcvp_paired_crn_fp64.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64,
            c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
            c_i64_p, c_i32_p,
            c_dbl_p, c_dbl_p,
        ]
        self._dll.pcvp_paired_crn_fp64.restype = ctypes.c_int

        rc = self._dll.pcvp_init(str(PERIODIC_CU_PATH).encode("utf-8"))
        if rc != 0:
            raise RuntimeError(f"pcvp_init failed with rc={rc}")
        self._closed = False
        self._lock = threading.Lock()

    def close(self) -> None:
        with self._lock:
            if not self._closed:
                self._dll.pcvp_shutdown()
                self._closed = True

    def __del__(self) -> None:
        if hasattr(self, "_lock"):
            with contextlib.suppress(Exception):
                self.close()

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *args: object) -> None:
        self.close()

    def batch_mm(
        self,
        L_batch: np.ndarray,
        C_batch: np.ndarray,
        blocks_per_rep: int = 32,
        threads_per_block: int = 128,
        samples_per_thread: int = 16,
        max_nodes: int = 0,
        seed: int = 12345,
    ) -> dict[str, Any]:
        """Batched multi-replica exact K-coset NSM + total cov + per-coset centroids & fracs."""
        if self._closed:
            raise RuntimeError("GpuPeriodicCVP instance is closed")
        if blocks_per_rep < 1 or threads_per_block < 1 or threads_per_block > 1024 or samples_per_thread < 1:
            raise ValueError(
                f"Invalid launch params: blocks_per_rep={blocks_per_rep}, "
                f"threads_per_block={threads_per_block}, samples_per_thread={samples_per_thread}"
            )
        L_arr, C_arr = _validate_periodic_batch(L_batch, C_batch, check_unit_covolume=True)
        R, n, _ = L_arr.shape
        K = C_arr.shape[1]

        cov_out = np.zeros((R, n, n), dtype=np.float64)
        cent_out = np.zeros((R, K, n), dtype=np.float64)
        ccnt_out = np.zeros((R, K), dtype=np.float64)
        stats_out = np.zeros((R, 5), dtype=np.float64)
        out_ms = ctypes.c_double(0.0)

        with self._lock:
            if self._closed:
                raise RuntimeError("GpuPeriodicCVP instance is closed")
            rc = self._dll.pcvp_batch_mm_fp64(
                n, K, R,
                blocks_per_rep, threads_per_block, samples_per_thread,
                int(max_nodes), int(seed),
                L_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                C_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                cov_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                cent_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                ccnt_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                stats_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                ctypes.byref(out_ms),
            )
        if rc != 0:
            raise RuntimeError(f"pcvp_batch_mm_fp64 failed with rc={rc}")

        cnt = np.maximum(stats_out[:, 3], 1.0)
        cov = cov_out / cnt[:, None, None]
        mean_e2 = stats_out[:, 0] / cnt
        mean_e4 = stats_out[:, 1] / cnt
        var_e2 = np.maximum(mean_e4 - mean_e2 ** 2, 0.0)
        G_hat = mean_e2 / float(n)
        sigma_hat = np.sqrt(var_e2 / cnt) / float(n)

        coset_fracs = ccnt_out / cnt[:, None]
        safe_ccnt = np.maximum(ccnt_out, 1.0)
        centroids = np.where(ccnt_out[:, :, None] > 0.0, cent_out / safe_ccnt[:, :, None], 0.0)
        max_e2 = stats_out[:, 2]
        avg_nodes = stats_out[:, 4] / cnt

        return {
            "G_hat": G_hat,
            "sigma_hat": sigma_hat,
            "cov": cov,
            "centroids": centroids,
            "coset_fracs": coset_fracs,
            "coset_counts": ccnt_out,
            "max_e2": max_e2,
            "avg_nodes": avg_nodes,
            "samples_per_rep": int(cnt[0]),
            "gpu_ms": float(out_ms.value),
        }

    def eval_nsm_exact(
        self,
        L: np.ndarray,
        C: np.ndarray,
        total_samples: int = 1_048_576,
        num_blocks: int = 256,
        threads_per_block: int = 256,
        seed: int = 20260401,
    ) -> dict[str, Any]:
        """High-precision exact FP64 GPU certification for one K-coset periodic quantizer."""
        if self._closed:
            raise RuntimeError("GpuPeriodicCVP instance is closed")
        if total_samples < 1 or num_blocks < 1 or threads_per_block < 1 or threads_per_block > 1024:
            raise ValueError(
                f"Invalid launch params: total_samples={total_samples}, "
                f"num_blocks={num_blocks}, threads_per_block={threads_per_block}"
            )
        L_raw = np.asarray(L, dtype=np.float64)
        C_raw = np.asarray(C, dtype=np.float64)
        if L_raw.ndim != 2 or C_raw.ndim != 2:
            raise ValueError(f"Invalid shapes L={L_raw.shape}, C={C_raw.shape}")
        L_b, C_b = _validate_periodic_batch(L_raw[None, :, :], C_raw[None, :, :], check_unit_covolume=True)
        L_arr = np.ascontiguousarray(L_b[0], dtype=np.float64)
        C_arr = np.ascontiguousarray(C_b[0], dtype=np.float64)
        n = L_arr.shape[0]
        K = C_arr.shape[0]

        threads_total = num_blocks * threads_per_block
        spt = max(1, (total_samples + threads_total - 1) // threads_total)
        stats_out = np.zeros(5, dtype=np.float64)
        cstats_out = np.zeros((K, 3), dtype=np.float64)
        out_ms = ctypes.c_double(0.0)

        with self._lock:
            if self._closed:
                raise RuntimeError("GpuPeriodicCVP instance is closed")
            rc = self._dll.pcvp_eval_nsm_fp64(
                n, K,
                num_blocks, threads_per_block, spt,
                int(seed),
                L_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                C_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                stats_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                cstats_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                ctypes.byref(out_ms),
            )
        if rc != 0:
            raise RuntimeError(f"pcvp_eval_nsm_fp64 failed with rc={rc}")

        cnt = float(stats_out[3])
        mean_e2 = float(stats_out[0]) / cnt
        mean_e4 = float(stats_out[1]) / cnt
        var_e2 = max(mean_e4 - mean_e2 ** 2, 0.0)
        G_hat = mean_e2 / float(n)
        sigma_hat = math.sqrt(var_e2 / cnt) / float(n)

        ck_cnt = cstats_out[:, 2]
        ck_frac = ck_cnt / cnt
        safe_ck = np.maximum(ck_cnt, 1.0)
        # Per-coset raw second moment / n (note: weighted sum sum_k ck_frac[k] * ck_e2[k] / n == G_hat)
        ck_G_raw = np.where(ck_cnt > 0.0, (cstats_out[:, 0] / safe_ck) / float(n), 0.0)
        # Per-coset self-normalized NSM G(V_k) = (E[e^2 | k] / n) / (K * p_k)^(2/n)
        vol_ratio = np.maximum(K * ck_frac, 1e-30)
        ck_G_cell = np.where(ck_cnt > 0.0, ck_G_raw / (vol_ratio ** (2.0 / n)), 0.0)

        return {
            "G_hat": G_hat,
            "sigma_hat": sigma_hat,
            "two_sigma": 2.0 * sigma_hat,
            "samples": round(cnt),
            "max_e2": float(stats_out[2]),
            "avg_nodes": float(stats_out[4]) / cnt,
            "coset_fracs": ck_frac.tolist(),
            "coset_G_raw": ck_G_raw.tolist(),
            "coset_G_cell": ck_G_cell.tolist(),
            "gpu_ms": float(out_ms.value),
        }

    def eval_paired_crn(
        self,
        L0: np.ndarray,
        C0: np.ndarray,
        L1_batch: np.ndarray,
        C1_batch: np.ndarray,
        V_batch: np.ndarray,
        coset_map_batch: np.ndarray | None = None,
        total_samples_per_rep: int = 1_048_576,
        blocks_per_rep: int = 128,
        threads_per_block: int = 256,
        seed: int = 20260405,
    ) -> list[dict[str, float]]:
        """Batched Exact Joint (L, t) Unimodular-Torus Paired-CRN.

        Compares base K0-coset periodic quantizer (L0, C0) against R candidate
        K1-coset periodic quantizers (L1_batch[r], C1_batch[r]) coupled via exact
        unimodular integer transforms V_batch[r] in GL(n, Z) on (Z / 2^53 Z)^n.
        """
        if self._closed:
            raise RuntimeError("GpuPeriodicCVP instance is closed")
        if total_samples_per_rep < 1 or blocks_per_rep < 1 or threads_per_block < 1 or threads_per_block > 1024:
            raise ValueError(
                f"Invalid launch params: total_samples_per_rep={total_samples_per_rep}, "
                f"blocks_per_rep={blocks_per_rep}, threads_per_block={threads_per_block}"
            )
        L0_raw = np.asarray(L0, dtype=np.float64)
        C0_raw = np.asarray(C0, dtype=np.float64)
        L1_raw = np.asarray(L1_batch, dtype=np.float64)
        C1_raw = np.asarray(C1_batch, dtype=np.float64)
        if L0_raw.ndim != 2 or C0_raw.ndim != 2:
            raise ValueError(f"Shape mismatch L0={L0_raw.shape}, C0={C0_raw.shape}")
        if L1_raw.ndim == 2:
            L1_raw = L1_raw[None, :, :]
        if C1_raw.ndim == 2:
            C1_raw = C1_raw[None, :, :]

        L0_b, C0_b = _validate_periodic_batch(L0_raw[None, :, :], C0_raw[None, :, :], check_unit_covolume=True)
        L1_arr, C1_arr = _validate_periodic_batch(L1_raw, C1_raw, check_unit_covolume=True)
        L0_arr = np.ascontiguousarray(L0_b[0], dtype=np.float64)
        C0_arr = np.ascontiguousarray(C0_b[0], dtype=np.float64)

        R, n, _ = L1_arr.shape
        K0 = C0_arr.shape[0]
        K1 = C1_arr.shape[1]
        if L0_arr.shape != (n, n):
            raise ValueError(f"Dimension mismatch L0={L0_arr.shape} vs L1={L1_arr.shape}")
        V_arr = _validate_unimodular_batch(V_batch, R, n)

        if coset_map_batch is None:
            if K0 == K1:
                cmap = np.tile(np.arange(K0, dtype=np.int32), (R, 1))
            else:
                cmap = np.full((R, K0), -1, dtype=np.int32)
        else:
            cmap = np.ascontiguousarray(coset_map_batch, dtype=np.int32)
            if cmap.ndim == 1:
                cmap = cmap[None, :]
            if cmap.shape != (R, K0):
                raise ValueError(f"coset_map_batch must have shape ({R}, {K0}), got {cmap.shape}")

        threads_per_rep = blocks_per_rep * threads_per_block
        spt = max(1, (total_samples_per_rep + threads_per_rep - 1) // threads_per_rep)
        stats_out = np.zeros((R, 11), dtype=np.float64)
        out_ms = ctypes.c_double(0.0)

        with self._lock:
            if self._closed:
                raise RuntimeError("GpuPeriodicCVP instance is closed")
            rc = self._dll.pcvp_paired_crn_fp64(
                n, K0, K1, R,
                blocks_per_rep, threads_per_block, spt,
                int(seed),
                L0_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                C0_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                L1_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                C1_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                V_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                cmap.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                stats_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                ctypes.byref(out_ms),
            )
        if rc != 0:
            raise RuntimeError(f"pcvp_paired_crn_fp64 failed with rc={rc}")

        results: list[dict[str, float]] = []
        for r in range(R):
            st = stats_out[r]
            cnt = float(st[7])
            m0 = float(st[0]) / cnt
            m1 = float(st[1]) / cnt
            md = float(st[2]) / cnt
            md2 = float(st[3]) / cnt
            me4_0 = float(st[4]) / cnt
            me4_1 = float(st[5]) / cnt

            var_0 = max(me4_0 - m0 * m0, 0.0)
            var_1 = max(me4_1 - m1 * m1, 0.0)
            var_d = max(md2 - md * md, 0.0)

            G0 = m0 / float(n)
            G1 = m1 / float(n)
            delta_G = md / float(n)
            sigma_G0 = math.sqrt(var_0 / cnt) / float(n)
            sigma_G1 = math.sqrt(var_1 / cnt) / float(n)
            sigma_delta = math.sqrt(var_d / cnt) / float(n)
            sigma_indep = math.sqrt((var_0 + var_1) / cnt) / float(n)
            vrf = (var_0 + var_1) / var_d if var_d > 1e-30 else float("inf")
            z_crn = -delta_G / sigma_delta if sigma_delta > 0.0 else (
                float("inf") if delta_G < 0.0 else (-float("inf") if delta_G > 0.0 else 0.0)
            )
            results.append({
                "G0_hat": G0,
                "G1_hat": G1,
                "delta_G": delta_G,
                "improvement": -delta_G,
                "sigma_G0": sigma_G0,
                "sigma_G1": sigma_G1,
                "sigma_delta_crn": sigma_delta,
                "sigma_delta_indep": sigma_indep,
                "variance_reduction_factor": vrf,
                "z_crn": z_crn,
                "same_cell_frac": float(st[10]) / cnt,
                "max_e2_1": float(st[6]),
                "avg_nodes_0": float(st[8]) / cnt,
                "avg_nodes_1": float(st[9]) / cnt,
                "samples": round(cnt),
                "gpu_ms": float(out_ms.value) / float(R),
            })
        return results


# ============================================================================
# 4. Exact Joint (L, t) Zamir-Feder-Lloyd MM & Joint Paired-CRN Optimizer
# ============================================================================

def joint_zf_lloyd_mm_step(
    L: np.ndarray,
    C: np.ndarray,
    cov: np.ndarray,
    centroids: np.ndarray,
    coset_fracs: np.ndarray,
    alpha: float = 1.0,
    omega_t: float = 1.0,
    pin_first_coset: bool = True,
    freeze_cosets: bool = False,
    freeze_lattice: bool = False,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact Joint (L, t) Zamir-Feder-Lloyd Majorization-Minimization step.

    Given empirical error covariance C_tot = E[e^T e], per-coset mean error
    centroids ebar_k = E[e | k], and cell fractions p_k = P(k):
      1. Lloyd shift: c_k <- (c_k + omega_t * ebar_k @ L^{-1}) mod 1.
      2. Within-coset centered covariance:
             C_post = C_tot - (2*omega_t - omega_t^2) * sum_k p_k * ebar_k^T ebar_k.
      3. Zamir-Feder whitening:
             B_new = L @ (C_post / det(C_post)^(1/n))^(-alpha / 2).
      4. Dual-LLL canonicalize (B_new, C_shifted) with exact det(L_new)/K == 1.

    Returns (L_new, C_new, V_step).
    """
    L_arr = np.asarray(L, dtype=np.float64)
    C_arr = wrap_unit_torus(C)
    K = C_arr.shape[0]

    # Step 1: Per-coset Lloyd shift
    if freeze_cosets or K == 1:
        C_shifted = C_arr.copy()
        eff_omega = 0.0
    else:
        # Solve dc_k @ L = ebar_k  <=>  L^T @ dc_k^T = ebar_k^T
        dc = np.linalg.solve(L_arr.T, centroids.T).T
        C_shifted = wrap_unit_torus(C_arr + omega_t * dc)
        eff_omega = float(omega_t)

    # Step 2: Within-coset centered covariance
    cov_sym = 0.5 * (cov + cov.T)
    if eff_omega > 0.0 and K > 1:
        # sum_k p_k * outer(ebar_k, ebar_k)
        between = (centroids * coset_fracs[:, None]).T @ centroids
        between = 0.5 * (between + between.T)
        coeff = max(0.0, 2.0 * eff_omega - eff_omega * eff_omega)
        cov_post = cov_sym - coeff * between
        cov_post = 0.5 * (cov_post + cov_post.T)
    else:
        cov_post = cov_sym

    # Step 3: Zamir-Feder whitening on L
    if freeze_lattice or alpha == 0.0:
        B_new = L_arr.copy()
    else:
        eigvals, eigvecs = np.linalg.eigh(cov_post)
        eigvals = np.maximum(eigvals, 1e-12)
        gm = math.exp(float(np.mean(np.log(eigvals))))
        # Whitening factor: (cov_post / gm)^(-alpha / 2)
        inv_pow = (eigvals / gm) ** (-0.5 * alpha)
        W = (eigvecs * inv_pow[None, :]) @ eigvecs.T
        B_new = L_arr @ W

    L_new, C_new, _, V_step, _ = normalize_periodic(
        B_new, C_shifted, delta=0.99, pin_first_coset=pin_first_coset
    )
    return L_new, C_new, V_step


def run_batched_joint_mm(
    gpu: GpuPeriodicCVP,
    L_init_batch: np.ndarray,
    C_init_batch: np.ndarray,
    n_steps: int = 40,
    blocks_per_rep: int = 16,
    threads_per_block: int = 128,
    samples_per_thread: int = 16,
    alpha_schedule: tuple[float, float] = (1.35, 0.85),
    omega_t_schedule: tuple[float, float] = (1.35, 0.90),
    freeze_cosets: bool = False,
    freeze_lattice: bool = False,
    seed_base: int = 70001,
    max_nodes: int = 0,
) -> dict[str, Any]:
    """Run batched multi-replica GPU Joint (L, t) Zamir-Feder-Lloyd MM optimization."""
    if n_steps < 1:
        raise ValueError(f"n_steps must be >= 1, got {n_steps}")
    L_cur = np.array(L_init_batch, dtype=np.float64, copy=True)
    C_cur = np.array(wrap_unit_torus(C_init_batch), dtype=np.float64, copy=True)
    R = L_cur.shape[0]
    best_G = np.full(R, float("inf"), dtype=np.float64)
    best_L = L_cur.copy()
    best_C = C_cur.copy()
    history_best: list[float] = []
    total_gpu_ms = 0.0

    for step in range(n_steps):
        frac = step / max(n_steps - 1, 1)
        alpha = alpha_schedule[0] * (1.0 - frac) + alpha_schedule[1] * frac
        omega_t = omega_t_schedule[0] * (1.0 - frac) + omega_t_schedule[1] * frac

        out = gpu.batch_mm(
            L_cur, C_cur,
            blocks_per_rep=blocks_per_rep,
            threads_per_block=threads_per_block,
            samples_per_thread=samples_per_thread,
            max_nodes=max_nodes,
            seed=seed_base + step * 9973,
        )
        total_gpu_ms += out["gpu_ms"]
        G_hat = out["G_hat"]
        history_best.append(float(np.min(G_hat)))

        for r in range(R):
            if G_hat[r] < best_G[r]:
                best_G[r] = float(G_hat[r])
                best_L[r] = L_cur[r].copy()
                best_C[r] = C_cur[r].copy()

        if step + 1 < n_steps:
            for r in range(R):
                L_next, C_next, _ = joint_zf_lloyd_mm_step(
                    L_cur[r], C_cur[r],
                    out["cov"][r], out["centroids"][r], out["coset_fracs"][r],
                    alpha=alpha,
                    omega_t=omega_t,
                    pin_first_coset=True,
                    freeze_cosets=freeze_cosets,
                    freeze_lattice=freeze_lattice,
                )
                L_cur[r] = L_next
                C_cur[r] = C_next

    order = np.argsort(best_G)
    return {
        "best_G": best_G,
        "best_L": best_L,
        "best_C": best_C,
        "final_G": out["G_hat"],
        "final_L": L_cur,
        "final_C": C_cur,
        "order": order,
        "history_best": history_best,
        "total_gpu_ms": total_gpu_ms,
    }


def build_coupled_candidate(
    L0: np.ndarray,
    C0: np.ndarray,
    A_sl: np.ndarray | None = None,
    dC: np.ndarray | None = None,
    delta: float = 0.99,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Build a unimodularly-coupled candidate (L1, C1, V) from (L0, C0) for Joint Paired-CRN.

    Applies B1 = L0 @ A_sl (with det(A_sl) normalized to 1) and C1_in = (C0 + dC) mod 1
    (keeping dC[0] = 0 so coset 0 stays anchored at 0 without breaking torus coupling!).
    """
    n = L0.shape[0]
    B1 = L0.copy() if A_sl is None else (L0 @ np.asarray(A_sl, dtype=np.float64))
    if dC is None:
        C1_in = wrap_unit_torus(C0)
    else:
        dC_arr = np.asarray(dC, dtype=np.float64).copy()
        dC_arr[0] = 0.0  # anchor coset 0 to preserve exact torus alignment
        C1_in = wrap_unit_torus(C0 + dC_arr)

    L1, C1, _, V, _ = normalize_periodic(B1, C1_in, delta=delta, pin_first_coset=False)
    # Verify exact C1[0] == 0 if C0[0] == 0
    if float(np.max(np.abs(C0[0]))) < 1e-14:
        C1[0] = 0.0
    if L1.shape != (n, n):
        raise RuntimeError("Unexpected shape in build_coupled_candidate")
    return L1, C1, V


def paired_crn_polish_periodic(
    gpu: GpuPeriodicCVP,
    L0: np.ndarray,
    C0: np.ndarray,
    n_rounds: int = 8,
    batch_size: int = 24,
    samples_per_rep: int = 262_144,
    sigma_L_init: float = 0.012,
    sigma_C_init: float = 0.012,
    decay: float = 0.65,
    z_accept: float = 2.2,
    seed: int = 910001,
    optimize_cosets: bool = True,
    optimize_lattice: bool = True,
    bonferroni_screen: bool = True,
    confirm_independent: bool = True,
    z_confirm: float | None = None,
) -> dict[str, Any]:
    """Joint (L, t) Paired-CRN stochastic-subspace + coordinate polish on SL(n) x T^{n(K-1)}.

    Uses exact unimodular-torus Paired-CRN (VRF ~ 10^3-10^5x) to detect and accept
    micro-improvements down to 10^-6 in G that pure MM noise cannot resolve.
    Guards against multiple-testing false positives / winner's curse via Bonferroni
    screening across (batch_size * n_rounds) hypotheses plus mandatory independent-seed
    Paired-CRN confirmation before accepting any step.
    """
    rng = np.random.default_rng(seed)
    L_cur = np.array(L0, dtype=np.float64, copy=True)
    C_cur = wrap_unit_torus(C0 - C0[0:1])
    C_cur[0] = 0.0
    n = L_cur.shape[0]
    K = C_cur.shape[0]
    n_pairs = max(1, int(batch_size) // 2)
    eff_batch = 2 * n_pairs
    n_hypotheses = max(1, eff_batch * max(1, int(n_rounds)))
    z_screen = (
        max(float(z_accept), NormalDist().inv_cdf(1.0 - 0.05 / float(n_hypotheses)))
        if bonferroni_screen
        else float(z_accept)
    )
    z_conf_thresh = max(float(z_accept), 2.5) if z_confirm is None else float(z_confirm)

    sigma_L = float(sigma_L_init)
    sigma_C = float(sigma_C_init)
    cum_delta_G = 0.0
    accepted = 0
    history: list[dict[str, float]] = []

    for rnd in range(n_rounds):
        L1_list: list[np.ndarray] = []
        C1_list: list[np.ndarray] = []
        V_list: list[np.ndarray] = []

        # Build diverse paired +/- antithetic directions in tangent space sl(n) x R^{(K-1) x n}
        for p in range(n_pairs):
            mode = p % 3  # 0: joint (L, C), 1: lattice-only, 2: coset-only
            use_L = optimize_lattice and (mode in (0, 1) or not optimize_cosets or K == 1)
            use_C = optimize_cosets and (K > 1) and (mode in (0, 2) or not optimize_lattice)

            if use_L:
                # Symmetric traceless generator H in sl(n) (or diagonal stretch when p == 0)
                if p == 0:
                    d = rng.standard_normal(n)
                    d -= np.mean(d)
                    d /= max(float(np.linalg.norm(d)), 1e-12)
                    H = np.diag(d)
                else:
                    M = rng.standard_normal((n, n))
                    H = 0.5 * (M + M.T)
                    H -= (float(np.trace(H)) / n) * np.eye(n)
                    H /= max(float(np.linalg.norm(H)), 1e-12)
                H_scaled = sigma_L * H
            else:
                H_scaled = None

            if use_C:
                dC = np.zeros((K, n), dtype=np.float64)
                raw = rng.standard_normal((K - 1, n))
                raw /= max(float(np.linalg.norm(raw)), 1e-12)
                dC[1:] = sigma_C * raw
            else:
                dC = None

            for sign in (+1.0, -1.0):
                if H_scaled is not None:
                    # Matrix exp(sign * H_scaled) via symmetric eigendecomposition (exact det=1!)
                    ev, U_e = np.linalg.eigh(sign * H_scaled)
                    A_sl = (U_e * np.exp(ev)[None, :]) @ U_e.T
                else:
                    A_sl = None
                dC_s = None if dC is None else (sign * dC)
                L1, C1, V = build_coupled_candidate(L_cur, C_cur, A_sl=A_sl, dC=dC_s)
                L1_list.append(L1)
                C1_list.append(C1)
                V_list.append(V)

        L1_batch = np.stack(L1_list, axis=0)
        C1_batch = np.stack(C1_list, axis=0)
        V_batch = np.stack(V_list, axis=0)

        res = gpu.eval_paired_crn(
            L_cur, C_cur, L1_batch, C1_batch, V_batch,
            total_samples_per_rep=samples_per_rep,
            blocks_per_rep=64,
            threads_per_block=256,
            seed=seed + rnd * 104729,
        )

        # Pick candidate with best statistically significant improvement (Bonferroni-screened)
        best_idx = -1
        best_delta = 0.0
        max_vrf = max(r["variance_reduction_factor"] for r in res)
        for idx, r in enumerate(res):
            if (
                r["delta_G"] < best_delta
                and r["z_crn"] >= z_screen
                and (K == 1 or min_coset_separation(L1_batch[idx], C1_batch[idx]) > 1e-4)
            ):
                best_delta = r["delta_G"]
                best_idx = idx

        # Mandatory independent-seed Paired-CRN confirmation to eliminate winner's curse
        confirmed_r: dict[str, float] | None = None
        if best_idx >= 0:
            if confirm_independent:
                conf = gpu.eval_paired_crn(
                    L_cur,
                    C_cur,
                    L1_batch[best_idx : best_idx + 1],
                    C1_batch[best_idx : best_idx + 1],
                    V_batch[best_idx : best_idx + 1],
                    total_samples_per_rep=max(int(samples_per_rep), 262_144),
                    blocks_per_rep=64,
                    threads_per_block=256,
                    seed=seed + 9_999_991 + rnd * 104_729,
                )[0]
                if conf["delta_G"] < 0.0 and conf["z_crn"] >= z_conf_thresh:
                    confirmed_r = conf
                else:
                    best_idx = -1
            else:
                confirmed_r = res[best_idx]

        if best_idx >= 0 and confirmed_r is not None:
            L_cur = L1_batch[best_idx].copy()
            C_cur = wrap_unit_torus(C1_batch[best_idx] - C1_batch[best_idx, 0:1])
            C_cur[0] = 0.0
            cum_delta_G += float(confirmed_r["delta_G"])
            accepted += 1
            history.append({
                "round": float(rnd),
                "accepted": 1.0,
                "delta_G": float(confirmed_r["delta_G"]),
                "z_crn": float(confirmed_r["z_crn"]),
                "vrf": float(confirmed_r["variance_reduction_factor"]),
                "same_cell_frac": float(confirmed_r["same_cell_frac"]),
                "G1_hat": float(confirmed_r["G1_hat"]),
                "sigma_L": sigma_L,
                "sigma_C": sigma_C,
            })
            # Mild step-size adaptation on accept
            sigma_L *= 0.85
            sigma_C *= 0.85
        else:
            history.append({
                "round": float(rnd),
                "accepted": 0.0,
                "delta_G": float(min(r["delta_G"] for r in res)),
                "z_crn": float(max(r["z_crn"] for r in res)),
                "vrf": float(max_vrf),
                "same_cell_frac": float(np.mean([r["same_cell_frac"] for r in res])),
                "G1_hat": float(res[0]["G0_hat"]),
                "sigma_L": sigma_L,
                "sigma_C": sigma_C,
            })
            sigma_L *= decay
            sigma_C *= decay

    return {
        "L": L_cur,
        "C": C_cur,
        "cum_delta_G": cum_delta_G,
        "accepted_rounds": accepted,
        "history": history,
    }
