"""Core Lattice Quantizer Engine: Dual-LLL/QL Reduction, Exact CPU/GPU Schnorr-Euchner CVP,
Classical/Leech/Laminated Constructions, and Over-Relaxed Zamir-Feder Riemannian MM Optimizer.

Convention (matching Agrell-Allen 2023-2025):
  Row-generator matrix B in R^{n x n}: lattice Lambda = { u @ B : u in Z^n }.
  Lower-triangular canonical form L in R^{n x n}: L[i, i] > 0, L[i, j] = 0 for j > i, prod(diag(L)) = 1.
"""

from __future__ import annotations

import ctypes
import math
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
CUDA_DIR = REPO_ROOT / "cuda"
DLL_PATH = CUDA_DIR / "lattice_cvp_sm89.dll"
CU_PATH = CUDA_DIR / "lattice_cvp_kernels.cu"

MASK64 = (1 << 64) - 1


# ============================================================================
# 0. Exact Bit-Level Mirror of CUDA Weyl/SplitMix64 Stream (for Paired Parity)
# ============================================================================


def hash64(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def rand_u01_d(state: int, inc: int) -> tuple[int, float]:
    state = (state + inc) & MASK64
    val = float(hash64(state) >> 11) * (1.0 / 9007199254740992.0)
    return state, val


def cuda_nsm_stream_samples(
    n: int,
    num_blocks: int,
    threads_per_block: int,
    samples_per_thread: int,
    base_seed: int,
) -> list[np.ndarray]:
    """Generate the exact bit-identical sequence of z in [0, 1)^n drawn by lattice_eval_nsm_only_fp64."""
    out: list[np.ndarray] = []
    for bx in range(num_blocks):
        for tx in range(threads_per_block):
            gid = bx * threads_per_block + tx
            rng = hash64(base_seed ^ hash64((gid + 0x94D049BB133111EB) & MASK64))
            inc = hash64(gid ^ 0xBF58476D1CE4E5B9 ^ ((base_seed * 0x9E3779B97F4A7C15) & MASK64)) | 1
            for _ in range(samples_per_thread):
                z = np.empty(n, dtype=np.float64)
                for i in range(n):
                    rng, z[i] = rand_u01_d(rng, inc)
                out.append(z)
    return out


# ============================================================================
# 1. Exact LLL, Dual-LLL, and Lower-Triangular QL Normalization
# ============================================================================


def lll_reduce(B: np.ndarray, delta: float = 0.99, max_swaps: int = 20000) -> tuple[np.ndarray, np.ndarray]:
    """Standard Lenstra-Lenstra-Lovasz (LLL) row-basis reduction in float64.

    Returns (B_red, U) with B_red = U @ B and U in GL(n, Z) (|det U| == 1).
    """
    B = np.array(B, dtype=np.float64, copy=True)
    n = B.shape[0]
    U = np.eye(n, dtype=np.int64)

    def recompute_gs(M: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        Bs = np.zeros_like(M)
        mu = np.eye(n, dtype=np.float64)
        bn2 = np.zeros(n, dtype=np.float64)
        for i in range(n):
            v = M[i].copy()
            for j in range(i):
                if bn2[j] > 1e-30:
                    mu[i, j] = float(np.dot(M[i], Bs[j]) / bn2[j])
                    v -= mu[i, j] * Bs[j]
            Bs[i] = v
            bn2[i] = float(np.dot(v, v))
        return Bs, mu, bn2

    Bs, mu, bn2 = recompute_gs(B)
    k = 1
    swaps = 0
    while k < n and swaps < max_swaps:
        for j in range(k - 1, -1, -1):
            if abs(mu[k, j]) > 0.5:
                q = round(mu[k, j])
                if q != 0:
                    B[k] -= q * B[j]
                    U[k] -= q * U[j]
                    mu[k, : j + 1] -= q * mu[j, : j + 1]
        if bn2[k] >= (delta - mu[k, k - 1] ** 2) * bn2[k - 1]:
            k += 1
        else:
            B[[k, k - 1]] = B[[k - 1, k]]
            U[[k, k - 1]] = U[[k - 1, k]]
            swaps += 1
            if swaps % 128 == 0:
                Bs, mu, bn2 = recompute_gs(B)
            else:
                for i in range(k - 1, n):
                    v = B[i].copy()
                    mu[i, :i] = 0.0
                    for j in range(i):
                        if bn2[j] > 1e-30:
                            mu[i, j] = float(np.dot(B[i], Bs[j]) / bn2[j])
                            v -= mu[i, j] * Bs[j]
                    Bs[i] = v
                    bn2[i] = float(np.dot(v, v))
            k = max(k - 1, 1)
    return B, U


def to_lower_triangular(B: np.ndarray, normalize_vol: bool = True) -> tuple[np.ndarray, np.ndarray]:
    """Compute lower-triangular L (L[i,i] > 0, L[i,j] = 0 for j > i) with B = L @ Q (Q orthogonal)."""
    Q_qr, R_qr = np.linalg.qr(B.T, mode="complete")
    L = R_qr.T.copy()
    Q = Q_qr.T.copy()
    signs = np.where(np.diag(L) < 0.0, -1.0, 1.0)
    L = L * signs[None, :]
    Q = signs[:, None] * Q
    L = np.tril(L)
    if normalize_vol:
        log_det = float(np.sum(np.log(np.maximum(np.diag(L), 1e-300))))
        scale = math.exp(-log_det / L.shape[0])
        L *= scale
    return L, Q


def size_reduce_lower_triangular(L: np.ndarray) -> np.ndarray:
    """Size-reduce lower-triangular row basis L (leaves diag(L) invariant, |L[i,j]| <= 0.5*L[j,j])."""
    L = L.copy()
    n = L.shape[0]
    for i in range(1, n):
        for j in range(i - 1, -1, -1):
            q = round(L[i, j] / L[j, j])
            if q != 0:
                L[i, : j + 1] -= q * L[j, : j + 1]
    return L


def prepare_dual_lll_lower(B: np.ndarray, delta: float = 0.99, normalize_vol: bool = True) -> np.ndarray:
    """Dual-LLL reduction + row reversal + size reduction to maximize bottom-row diagonals
    for fast exact lower-triangular Schnorr-Euchner CVP while preserving the lattice exactly.
    """
    B_p, _ = lll_reduce(B, delta=delta)
    B_dual = np.linalg.inv(B_p).T
    _, U_dual = lll_reduce(B_dual, delta=delta)
    det_u = round(float(np.linalg.det(U_dual.astype(np.float64))))
    if abs(det_u) != 1:
        L_p, _ = to_lower_triangular(B_p, normalize_vol=normalize_vol)
        return size_reduce_lower_triangular(L_p)
    B_opt = np.linalg.solve(U_dual.T.astype(np.float64), B_p)[::-1].copy()
    L, _ = to_lower_triangular(B_opt, normalize_vol=normalize_vol)
    L = size_reduce_lower_triangular(L)
    if normalize_vol:
        log_det = float(np.sum(np.log(np.diag(L))))
        L *= math.exp(-log_det / L.shape[0])
    return np.ascontiguousarray(L, dtype=np.float64)


# ============================================================================
# 2. Independent CPU Exact FP64 Schnorr-Euchner CVP Verifier
# ============================================================================


def cpu_cvp_exact(L: np.ndarray, z: np.ndarray) -> tuple[float, np.ndarray, int]:
    """100% independent Python/NumPy exact Schnorr-Euchner CVP on lower-triangular L.

    Returns (best_dist2, e_vec, visited_nodes).
    """
    n = L.shape[0]
    inv_d = 1.0 / np.diag(L)
    partial_dist = np.zeros(n, dtype=np.float64)
    center = np.zeros(n, dtype=np.float64)
    y_cur = np.zeros(n, dtype=np.float64)
    y_best = np.zeros(n, dtype=np.float64)
    u_cur = np.zeros(n, dtype=np.int64)
    step_cur = np.zeros(n, dtype=np.int64)

    best_dist = float("inf")
    nodes = 0
    k = n - 1
    partial_dist[k] = 0.0
    center[k] = float(z[k])
    u0 = round(center[k])
    u_cur[k] = u0
    step_cur[k] = 1 if center[k] >= u0 else -1

    while True:
        nodes += 1
        dk = L[k, k] * (center[k] - u_cur[k])
        new_dist = partial_dist[k] + dk * dk
        if new_dist < best_dist:
            y_cur[k] = z[k] - u_cur[k]
            if k > 0:
                k -= 1
                partial_dist[k] = new_dist
                ck = float(np.dot(y_cur[k + 1 :], L[k + 1 :, k]))
                cen = float(z[k]) + ck * inv_d[k]
                center[k] = cen
                uk = round(cen)
                u_cur[k] = uk
                step_cur[k] = 1 if cen >= uk else -1
            else:
                best_dist = new_dist
                y_best[:] = y_cur
                k = 1
                if k >= n:
                    break
                u_cur[k] += step_cur[k]
                step_cur[k] = -step_cur[k] - (1 if step_cur[k] > 0 else -1)
        else:
            k += 1
            if k >= n:
                break
            u_cur[k] += step_cur[k]
            step_cur[k] = -step_cur[k] - (1 if step_cur[k] > 0 else -1)

    e = y_best @ L
    return float(np.dot(e, e)), e, nodes


# ============================================================================
# 3. GPU sm_89 Resident ctypes Bridge (Optional Accelerator)
# ============================================================================


class GpuLatticeCVP:
    """Resident CUDA GPU Exact FP64 Schnorr-Euchner CVP & Covariance Estimator."""

    def __init__(self, dll_path: Path | None = None, cu_path: Path | None = None) -> None:
        dll_p = dll_path or DLL_PATH
        cu_p = cu_path or CU_PATH
        self._dll = ctypes.CDLL(str(dll_p))
        self._dll.lcvp_init.argtypes = [ctypes.c_char_p]
        self._dll.lcvp_init.restype = ctypes.c_int
        self._dll.lcvp_shutdown.argtypes = []
        self._dll.lcvp_shutdown.restype = None

        c_dbl_p = ctypes.POINTER(ctypes.c_double)
        self._dll.lcvp_batch_cov_fp64.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, ctypes.c_uint64, c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        self._dll.lcvp_batch_cov_fp64.restype = ctypes.c_int

        self._dll.lcvp_eval_nsm_fp64.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        self._dll.lcvp_eval_nsm_fp64.restype = ctypes.c_int

        rc = self._dll.lcvp_init(str(cu_p).encode("utf-8"))
        if rc != 0:
            raise RuntimeError(f"lcvp_init failed with rc={rc}")

    def close(self) -> None:
        self._dll.lcvp_shutdown()

    def batch_cov(
        self,
        L_batch: np.ndarray,
        blocks_per_rep: int = 32,
        threads_per_block: int = 128,
        samples_per_thread: int = 16,
        max_nodes: int = 0,
        base_seed: int = 20261208,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, float]:
        L_arr = np.ascontiguousarray(L_batch, dtype=np.float64)
        R, n, n2 = L_arr.shape
        assert n == n2 and 1 <= n <= 24
        cov_out = np.zeros((R, n, n), dtype=np.float64)
        stats_out = np.zeros((R, 5), dtype=np.float64)
        ms = ctypes.c_double(0.0)

        rc = self._dll.lcvp_batch_cov_fp64(
            n, R, blocks_per_rep, threads_per_block, samples_per_thread,
            int(max_nodes), int(base_seed),
            L_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            cov_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            stats_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ctypes.byref(ms),
        )
        if rc != 0:
            raise RuntimeError(f"lcvp_batch_cov_fp64 failed rc={rc}")

        cnt = stats_out[:, 3]
        mean_e2 = stats_out[:, 0] / cnt
        mean_e4 = stats_out[:, 1] / cnt
        var_e2 = np.maximum(0.0, mean_e4 - mean_e2 * mean_e2)
        G_hat = mean_e2 / n
        sigma_hat = np.sqrt(var_e2 / cnt) / n
        cov = cov_out / cnt[:, None, None]
        cov = 0.5 * (cov + np.swapaxes(cov, 1, 2))
        max_e2 = stats_out[:, 2]
        avg_nodes = stats_out[:, 4] / cnt
        return G_hat, sigma_hat, cov, max_e2, avg_nodes, float(ms.value)

    def eval_nsm_exact(
        self,
        L: np.ndarray,
        total_samples: int = 1_048_576,
        num_blocks: int = 256,
        threads_per_block: int = 128,
        base_seed: int = 20261209,
    ) -> dict[str, float | int]:
        L_arr = np.ascontiguousarray(L, dtype=np.float64)
        n = L_arr.shape[0]
        vol = float(np.prod(np.diag(L_arr)))
        if abs(vol - 1.0) > 1e-10:
            L_arr = L_arr * (vol ** (-1.0 / n))
        spt = max(1, (total_samples + num_blocks * threads_per_block - 1) // (num_blocks * threads_per_block))
        stats_out = np.zeros(5, dtype=np.float64)
        ms = ctypes.c_double(0.0)
        rc = self._dll.lcvp_eval_nsm_fp64(
            n, num_blocks, threads_per_block, spt, int(base_seed),
            L_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            stats_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ctypes.byref(ms),
        )
        if rc != 0:
            raise RuntimeError(f"lcvp_eval_nsm_fp64 failed rc={rc}")
        cnt = stats_out[3]
        mean_e2 = stats_out[0] / cnt
        mean_e4 = stats_out[1] / cnt
        var_e2 = max(0.0, mean_e4 - mean_e2 * mean_e2)
        G_hat = mean_e2 / n
        sigma_hat = math.sqrt(var_e2 / cnt) / n
        return {
            "G_hat": float(G_hat),
            "sigma_hat": float(sigma_hat),
            "samples": int(cnt),
            "max_e2": float(stats_out[2]),
            "avg_nodes": float(stats_out[4] / cnt),
            "gpu_ms": float(ms.value),
        }


# ============================================================================
# 4. Exact Classical, Leech (Lambda_24), and Laminated (Lambda_16..23 & Duals)
# ============================================================================


def gen_Dn(n: int) -> np.ndarray:
    B = np.zeros((n, n), dtype=np.float64)
    B[0, 0] = 2.0
    for i in range(1, n):
        B[i, 0] = 1.0
        B[i, i] = 1.0
    return B


def gen_Dn_plus(n: int) -> np.ndarray:
    assert n % 2 == 0 and n >= 2
    B = gen_Dn(n)
    B[n - 1, :] = 0.5
    return B


def gen_E8() -> np.ndarray:
    return gen_Dn_plus(8)


def _integer_row_basis(M: np.ndarray) -> np.ndarray:
    """Exact Hermite Normal Form row-basis extraction for an integer matrix M."""
    A = [[int(x) for x in row] for row in M]
    m, n = len(A), len(A[0])
    piv_row = 0
    for col in range(n):
        while True:
            nz = [r for r in range(piv_row, m) if A[r][col] != 0]
            if not nz:
                break
            if len(nz) == 1:
                r0 = nz[0]
                if r0 != piv_row:
                    A[piv_row], A[r0] = A[r0], A[piv_row]
                if A[piv_row][col] < 0:
                    A[piv_row] = [-x for x in A[piv_row]]
                break
            r_min = min(nz, key=lambda r: abs(A[r][col]))
            if r_min != piv_row:
                A[piv_row], A[r_min] = A[r_min], A[piv_row]
            if A[piv_row][col] < 0:
                A[piv_row] = [-x for x in A[piv_row]]
            piv = A[piv_row][col]
            for r in range(piv_row + 1, m):
                if A[r][col] != 0:
                    q = A[r][col] // piv
                    for c in range(col, n):
                        A[r][c] -= q * A[piv_row][c]
        if piv_row < m and A[piv_row][col] != 0:
            piv = A[piv_row][col]
            for r in range(piv_row):
                q = A[r][col] // piv
                if q != 0:
                    for c in range(col, n):
                        A[r][c] -= q * A[piv_row][c]
            piv_row += 1
    return np.array(A[:n], dtype=np.int64)


def _hnf_full(M: np.ndarray) -> list[list[int]]:
    """Row Hermite reduction of an m x c integer matrix (used for exact Z-nullspace)."""
    A = [[int(x) for x in row] for row in M]
    m, c = len(A), len(A[0])
    piv_row = 0
    for col in range(c):
        if piv_row >= m:
            break
        while True:
            nz = [r for r in range(piv_row, m) if A[r][col] != 0]
            if not nz:
                break
            if len(nz) == 1:
                r0 = nz[0]
                if r0 != piv_row:
                    A[piv_row], A[r0] = A[r0], A[piv_row]
                if A[piv_row][col] < 0:
                    A[piv_row] = [-x for x in A[piv_row]]
                break
            r_min = min(nz, key=lambda r: abs(A[r][col]))
            if r_min != piv_row:
                A[piv_row], A[r_min] = A[r_min], A[piv_row]
            if A[piv_row][col] < 0:
                A[piv_row] = [-x for x in A[piv_row]]
            piv = A[piv_row][col]
            for r in range(piv_row + 1, m):
                if A[r][col] != 0:
                    q = A[r][col] // piv
                    for j in range(col, c):
                        A[r][j] -= q * A[piv_row][j]
        if A[piv_row][col] != 0:
            piv_row += 1
    return A


def gen_Golay24_basis() -> np.ndarray:
    """Standard [24, 12, 8] extended binary Golay code generator matrix [I_12 | B_12]."""
    qr = {1, 3, 4, 5, 9}
    P = np.zeros((12, 12), dtype=np.int64)
    P[0, 1:] = 1
    P[1:, 0] = 1
    for i in range(11):
        for j in range(11):
            diff = (j - i) % 11
            if diff == 0 or (diff not in qr):
                P[i + 1, j + 1] = 1
    G = np.hstack([np.eye(12, dtype=np.int64), P])
    assert np.all((G @ G.T) % 2 == 0)
    return G


def gen_Leech24() -> np.ndarray:
    """Exact unimodular 24D Leech Lattice Lambda_24 (det = 1, even norms, min norm^2 = 4)."""
    G24 = gen_Golay24_basis()
    rows = []
    for r in G24:
        rows.append(2 * r)
    for i in range(1, 24):
        v = np.zeros(24, dtype=np.int64)
        v[0] = 4
        v[i] = 4
        rows.append(v)
    v0 = np.zeros(24, dtype=np.int64)
    v0[0] = 8
    rows.append(v0)
    odd = np.ones(24, dtype=np.int64)
    odd[0] = -3
    rows.append(odd)

    B_int = _integer_row_basis(np.array(rows, dtype=np.int64))
    B = B_int.astype(np.float64) / math.sqrt(8.0)
    assert abs(abs(np.linalg.det(B)) - 1.0) < 1e-8
    Gram = B @ B.T
    assert np.max(np.abs(Gram - np.round(Gram))) < 1e-10
    assert np.all(np.round(np.diag(Gram)).astype(np.int64) % 2 == 0)
    assert np.min(np.round(np.diag(Gram)).astype(np.int64)) >= 4
    return B


def gen_laminated_from_leech(n: int, dual: bool = False) -> np.ndarray:
    """Exact n-dimensional laminated lattice Lambda_n (or dual Lambda_n^*) for n in 16..24,
    constructed as exact orthogonal cross-sections of Lambda_24 against the root chain
    A_1 < A_2 < A_3 < D_4 < D_5 < E_6 < E_7 < E_8 scaled by sqrt(2) on a Golay octad.
    """
    assert 16 <= n <= 24
    B24 = gen_Leech24()
    if n == 24:
        return B24

    G24 = gen_Golay24_basis()
    octad = None
    for i in range(12):
        if int(G24[i].sum()) == 8:
            octad = np.flatnonzero(G24[i])
            break
    assert octad is not None and len(octad) == 8

    a1 = np.array([0.5, -0.5, -0.5, -0.5, -0.5, -0.5, -0.5, 0.5])
    a2 = np.array([1.0, 1.0, 0, 0, 0, 0, 0, 0])
    a3 = np.array([-1.0, 1.0, 0, 0, 0, 0, 0, 0])
    a4 = np.array([0, -1.0, 1.0, 0, 0, 0, 0, 0])
    a5 = np.array([0, 0, -1.0, 1.0, 0, 0, 0, 0])
    a6 = np.array([0, 0, 0, -1.0, 1.0, 0, 0, 0])
    a7 = np.array([0, 0, 0, 0, -1.0, 1.0, 0, 0])
    a8 = np.array([0, 0, 0, 0, 0, -1.0, 1.0, 0])
    chain8 = [a4, a3, a2, a5, a1, a6, a7, a8]
    k = 24 - n
    R_k = np.zeros((k, 24), dtype=np.float64)
    for idx in range(k):
        R_k[idx, octad] = math.sqrt(2.0) * chain8[idx]

    coords = R_k @ np.linalg.inv(B24)
    assert np.max(np.abs(coords - np.round(coords))) < 1e-9

    M_int = np.round(B24 @ R_k.T).astype(np.int64)
    assert np.max(np.abs(B24 @ R_k.T - M_int)) < 1e-9

    aug = np.hstack([M_int, np.eye(24, dtype=np.int64)])
    H = _hnf_full(aug)
    null_rows = [row[k:] for row in H if all(x == 0 for x in row[:k])]
    assert len(null_rows) == n
    U_null = np.array(null_rows, dtype=np.float64)
    B_sub_24 = U_null @ B24
    Q_sub, _ = np.linalg.qr(B_sub_24.T, mode="reduced")
    B_n = B_sub_24 @ Q_sub
    if dual:
        B_n = np.linalg.inv(B_n).T
    return B_n
