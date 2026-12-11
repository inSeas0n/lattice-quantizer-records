"""Core Lattice Quantizer Engine: Dual-LLL/QL Reduction, Exact CPU/GPU Schnorr-Euchner CVP,
Classical/Leech/Laminated Constructions, Steiner S(5,8,24) Octad Projectors,
Paired Unimodular-Torus CRN, Babai Control Variate, and Zamir-Feder Riemannian MM.

Convention (matching Agrell-Allen 2023-2025):
  Row-generator matrix B in R^{n x n}: lattice Lambda = { u @ B : u in Z^n }.
  Lower-triangular canonical form L in R^{n x n}: L[i, i] > 0, L[i, j] = 0 for j > i, prod(diag(L)) = 1.
"""

from __future__ import annotations

import ctypes
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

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
# 1. Exact LLL, Dual-LLL, Unimodular Tracking, and Lower-Triangular QL Form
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
    """Compute lower-triangular L (L[i,i] > 0, L[i,j] = 0 for j > i) with B = L @ Q (Q orthogonal).

    If normalize_vol=True, rescales L so prod(diag(L)) == 1.0 exactly.
    Returns (L, Q).
    """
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


def size_reduce_lower_triangular_with_U(L: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Size-reduce lower-triangular row basis L and return (L_sr, U_sr) with L_sr = U_sr @ L."""
    L = L.copy()
    n = L.shape[0]
    U = np.eye(n, dtype=np.int64)
    for i in range(1, n):
        for j in range(i - 1, -1, -1):
            q = round(L[i, j] / L[j, j])
            if q != 0:
                L[i, : j + 1] -= q * L[j, : j + 1]
                U[i, : j + 1] -= q * U[j, : j + 1]
    return L, U


def size_reduce_lower_triangular(L: np.ndarray) -> np.ndarray:
    """Size-reduce lower-triangular row basis L (leaves diag(L) invariant, |L[i,j]| <= 0.5*L[j,j])."""
    L_sr, _ = size_reduce_lower_triangular_with_U(L)
    return L_sr


def _int_matmul_exact(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for k in range(n):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    oi[j] += aik * Bk[j]
    return out


def invert_unimodular_int(U: np.ndarray | list[list[int]]) -> np.ndarray:
    """Exact arbitrary-precision integer inverse V = U^{-1} in GL(n, Z) via Fraction Gauss-Jordan.

    Raises ValueError if |det(U)| != 1 or if exact entries exceed int64 bounds.
    """
    rows = [[int(x) for x in row] for row in (U.tolist() if isinstance(U, np.ndarray) else U)]
    n = len(rows)
    aug = [
        [Fraction(rows[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv < 0:
            raise ValueError("Matrix is singular; not unimodular")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        inv_pv = Fraction(1, 1) / pv
        aug[col] = [x * inv_pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]

    V_py: list[list[int]] = []
    limit = (1 << 62) - 1
    for i in range(n):
        vrow: list[int] = []
        for j in range(n):
            val = aug[i][n + j]
            if val.denominator != 1:
                raise ValueError(f"Non-integer inverse entry at ({i},{j}): {val} (not unimodular)")
            iv = int(val.numerator)
            if abs(iv) > limit:
                raise ValueError(f"Inverse entry overflows int64 safety bound: {iv}")
            vrow.append(iv)
        V_py.append(vrow)

    prod_uv = _int_matmul_exact(rows, V_py)
    prod_vu = _int_matmul_exact(V_py, rows)
    for i in range(n):
        for j in range(n):
            exp = 1 if i == j else 0
            if prod_uv[i][j] != exp or prod_vu[i][j] != exp:
                raise ValueError("Unimodular inverse verification U @ V == I failed")
    return np.array(V_py, dtype=np.int64)


def prepare_dual_lll_lower_with_transform(
    B: np.ndarray,
    delta: float = 0.99,
    normalize_vol: bool = True,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Dual-LLL + row reversal + lower-triangular QL + size reduction WITH exact unimodular tracking.

    Returns (L, U, V, Q) where:
      * L : [n, n] lower-triangular row basis (prod(diag(L)) == 1 if normalize_vol=True)
      * U : [n, n] exact int64 unimodular matrix in GL(n, Z) (|det U| == 1)
      * V : [n, n] exact int64 inverse V = U^{-1} in GL(n, Z) (U @ V == I certified in exact int)
      * Q : [n, n] orthogonal matrix (Q @ Q.T == I) satisfying U @ (scale * B) == L @ Q
    """
    B_arr = np.array(B, dtype=np.float64, copy=True)
    n = B_arr.shape[0]
    B_p, U_p = lll_reduce(B_arr, delta=delta)
    B_dual = np.linalg.inv(B_p).T
    _, U_dual = lll_reduce(B_dual, delta=delta)

    U_before_sr_py: list[list[int]] | None = None
    B_opt: np.ndarray | None = None
    try:
        U_dual_inv = invert_unimodular_int(U_dual)
        U_rev_dual_py = U_dual_inv.T[::-1].tolist()
        U_p_py = U_p.tolist()
        cand_U = _int_matmul_exact(U_rev_dual_py, U_p_py)
        max_abs = max(abs(x) for row in cand_U for x in row)
        if max_abs < (1 << 58):
            U_before_sr_py = cand_U
            B_opt = np.array(U_rev_dual_py, dtype=np.float64) @ B_p
    except ValueError:
        U_before_sr_py = None

    if U_before_sr_py is None or B_opt is None:
        U_before_sr_py = U_p.tolist()
        B_opt = B_p

    L_raw, Q = to_lower_triangular(B_opt, normalize_vol=False)
    L_sr, U_sr = size_reduce_lower_triangular_with_U(L_raw)
    U_total_py = _int_matmul_exact(U_sr.tolist(), U_before_sr_py)
    U_total = np.array(U_total_py, dtype=np.int64)
    V_total = invert_unimodular_int(U_total_py)

    L = L_sr.copy()
    if normalize_vol:
        log_det = float(np.sum(np.log(np.maximum(np.diag(L), 1e-300))))
        L *= math.exp(-log_det / n)
    return (
        np.ascontiguousarray(L, dtype=np.float64),
        np.ascontiguousarray(U_total, dtype=np.int64),
        np.ascontiguousarray(V_total, dtype=np.int64),
        np.ascontiguousarray(Q, dtype=np.float64),
    )


def prepare_dual_lll_lower(B: np.ndarray, delta: float = 0.99, normalize_vol: bool = True) -> np.ndarray:
    """Apply Dual-LLL reduction + row reversal + size reduction to maximize bottom-row diagonals
    L[n-1,n-1], L[n-2,n-2], ... for fastest exact lower-triangular Schnorr-Euchner CVP.
    """
    L, _, _, _ = prepare_dual_lll_lower_with_transform(B, delta=delta, normalize_vol=normalize_vol)
    return L


# ============================================================================
# 2. Independent CPU Exact FP64 Schnorr-Euchner CVP Verifier
# ============================================================================


def cpu_cvp_babai_exact(L: np.ndarray, z: np.ndarray) -> tuple[float, float, np.ndarray, int]:
    """Independent CPU exact Schnorr-Euchner CVP also returning exact Babai nearest-plane d2."""
    n = L.shape[0]
    inv_d = 1.0 / np.diag(L)
    partial_dist = np.zeros(n, dtype=np.float64)
    center = np.zeros(n, dtype=np.float64)
    y_cur = np.zeros(n, dtype=np.float64)
    y_best = np.zeros(n, dtype=np.float64)
    u_cur = np.zeros(n, dtype=np.int64)
    step_cur = np.zeros(n, dtype=np.int64)

    best_dist = float("inf")
    babai_d2 = float("inf")
    got_babai = False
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
                if not got_babai:
                    babai_d2 = float(new_dist)
                    got_babai = True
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
    return float(np.dot(e, e)), babai_d2, e, nodes


def cpu_cvp_exact(L: np.ndarray, z: np.ndarray) -> tuple[float, np.ndarray, int]:
    """100% independent Python/NumPy exact Schnorr-Euchner CVP on lower-triangular L.

    Returns (best_dist2, e_vec, visited_nodes).
    """
    d2, _, e, nodes = cpu_cvp_babai_exact(L, z)
    return d2, e, nodes


# ============================================================================
# 3. Optional GPU sm_89 Resident ctypes Bridge
# ============================================================================


class GpuLatticeCVP:
    """Resident sm_89 GPU Exact FP64 Schnorr-Euchner CVP, Paired-CRN & Babai-CV Engine."""

    def __init__(self, dll_path: Path | None = None, cu_path: Path | None = None) -> None:
        dpath = dll_path or DLL_PATH
        cpath = cu_path or CU_PATH
        self._dll = ctypes.CDLL(str(dpath))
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

        self._dll.lcvp_eval_nsm_cv_fp64.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, c_dbl_p, c_dbl_p, c_dbl_p,
        ]
        self._dll.lcvp_eval_nsm_cv_fp64.restype = ctypes.c_int

        c_i64_p = ctypes.POINTER(ctypes.c_int64)
        self._dll.lcvp_paired_crn_fp64.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint64, c_dbl_p, c_dbl_p, c_i64_p, c_dbl_p, c_dbl_p,
        ]
        self._dll.lcvp_paired_crn_fp64.restype = ctypes.c_int

        rc = self._dll.lcvp_init(str(cpath).encode("utf-8"))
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
        base_seed: int = 20261210,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, float]:
        """Run batched exact FP64 CVP on R unit-covolume lower-triangular lattices [R, n, n].

        Returns (G_hat[R], sigma_hat[R], cov[R, n, n], max_e2[R], avg_nodes[R], gpu_ms).
        """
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
        base_seed: int = 20261210,
    ) -> dict[str, float]:
        """High-precision 100% exact FP64 NSM evaluation with unbiased standard error."""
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
            "G_hat": G_hat,
            "sigma_hat": sigma_hat,
            "samples": int(cnt),
            "max_e2": float(stats_out[2]),
            "avg_nodes": float(stats_out[4] / cnt),
            "gpu_ms": float(ms.value),
        }

    def eval_nsm_control_variate(
        self,
        L: np.ndarray,
        total_samples: int = 1_048_576,
        num_blocks: int = 256,
        threads_per_block: int = 128,
        base_seed: int = 20261210,
    ) -> dict[str, float]:
        """Strictly unbiased split-half cross-fitted Babai Nearest-Plane Control Variate NSM estimator.

        Uses exact closed-form E[||e_Babai||^2]/n = (1/(12*n)) * sum_i L[i,i]^2 with zero extra CVP nodes.
        """
        L_arr = np.ascontiguousarray(L, dtype=np.float64)
        n = L_arr.shape[0]
        vol = float(np.prod(np.diag(L_arr)))
        if abs(vol - 1.0) > 1e-10:
            L_arr = L_arr * (vol ** (-1.0 / n))
        half_samples = max(num_blocks * threads_per_block, total_samples // 2)
        spt = max(1, (half_samples + num_blocks * threads_per_block - 1) // (num_blocks * threads_per_block))

        st_a = np.zeros(8, dtype=np.float64)
        st_b = np.zeros(8, dtype=np.float64)
        ms_a = ctypes.c_double(0.0)
        ms_b = ctypes.c_double(0.0)
        seed_a = int(base_seed) & 0xFFFFFFFFFFFFFFFF
        seed_b = (seed_a ^ 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF

        rc_a = self._dll.lcvp_eval_nsm_cv_fp64(
            n, num_blocks, threads_per_block, spt, seed_a,
            L_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            st_a.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ctypes.byref(ms_a),
        )
        if rc_a != 0:
            raise RuntimeError(f"lcvp_eval_nsm_cv_fp64 (half A) failed rc={rc_a}")
        rc_b = self._dll.lcvp_eval_nsm_cv_fp64(
            n, num_blocks, threads_per_block, spt, seed_b,
            L_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            st_b.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ctypes.byref(ms_b),
        )
        if rc_b != 0:
            raise RuntimeError(f"lcvp_eval_nsm_cv_fp64 (half B) failed rc={rc_b}")

        mu_b = float(np.sum(np.diag(L_arr) ** 2)) / 12.0

        def _half_moments(st: np.ndarray) -> tuple[float, float, float, float, float, float]:
            cnt = float(st[6])
            me = float(st[0]) / cnt
            ve = max(0.0, float(st[1]) / cnt - me * me)
            mb = float(st[2]) / cnt
            vb = max(0.0, float(st[3]) / cnt - mb * mb)
            cov_eb = float(st[4]) / cnt - me * mb
            return cnt, me, ve, mb, vb, cov_eb

        cnt_a, me_a, ve_a, mb_a, vb_a, cov_a = _half_moments(st_a)
        cnt_b, me_b, ve_b, mb_b, vb_b, cov_b = _half_moments(st_b)

        beta_for_a = (cov_b / vb_b) if vb_b > 1e-18 else 0.0
        beta_for_b = (cov_a / vb_a) if vb_a > 1e-18 else 0.0

        cv_a = me_a - beta_for_a * (mb_a - mu_b)
        cv_b = me_b - beta_for_b * (mb_b - mu_b)
        var_cv_a = max(0.0, ve_a - 2.0 * beta_for_a * cov_a + beta_for_a * beta_for_a * vb_a)
        var_cv_b = max(0.0, ve_b - 2.0 * beta_for_b * cov_b + beta_for_b * beta_for_b * vb_b)

        tot_cnt = cnt_a + cnt_b
        G_cv = 0.5 * (cv_a + cv_b) / n
        sigma_cv = math.sqrt(0.25 * (var_cv_a / cnt_a + var_cv_b / cnt_b)) / n

        me_all = (float(st_a[0]) + float(st_b[0])) / tot_cnt
        ve_all = max(0.0, (float(st_a[1]) + float(st_b[1])) / tot_cnt - me_all * me_all)
        mb_all = (float(st_a[2]) + float(st_b[2])) / tot_cnt
        vb_all = max(0.0, (float(st_a[3]) + float(st_b[3])) / tot_cnt - mb_all * mb_all)
        cov_all = (float(st_a[4]) + float(st_b[4])) / tot_cnt - me_all * mb_all
        G_raw = me_all / n
        sigma_raw = math.sqrt(ve_all / tot_cnt) / n
        rho = cov_all / math.sqrt(max(1e-30, ve_all * vb_all))
        vrf = (sigma_raw / sigma_cv) ** 2 if sigma_cv > 0.0 else 1.0

        return {
            "G_cv": G_cv,
            "sigma_cv": sigma_cv,
            "G_raw": G_raw,
            "sigma_raw": sigma_raw,
            "variance_reduction_factor": vrf,
            "rho_babai": rho,
            "beta_mean": 0.5 * (beta_for_a + beta_for_b),
            "mu_babai": mu_b / n,
            "babai_mean_emp": mb_all / n,
            "samples": int(tot_cnt),
            "max_e2": float(max(st_a[5], st_b[5])),
            "avg_nodes": float((st_a[7] + st_b[7]) / tot_cnt),
            "gpu_ms": float(ms_a.value + ms_b.value),
        }

    def eval_paired_crn(
        self,
        L0: np.ndarray,
        L1_batch: np.ndarray,
        V_batch: np.ndarray,
        total_samples_per_rep: int = 1_048_576,
        blocks_per_rep: int = 128,
        threads_per_block: int = 128,
        base_seed: int = 20261210,
    ) -> list[dict[str, float]]:
        """Exact Unimodular-Torus Paired Common Random Numbers (CRN) batch comparison.

        Compares base lattice L0 against R candidate lattices L1_batch[r] coupled via exact
        integer unimodular inverse matrices V_batch[r] = U_r^{-1} in GL(n, Z).
        """
        L0_arr = np.ascontiguousarray(L0, dtype=np.float64)
        L1_arr = np.ascontiguousarray(L1_batch, dtype=np.float64)
        V_arr = np.ascontiguousarray(V_batch, dtype=np.int64)
        if L1_arr.ndim == 2:
            L1_arr = L1_arr[None, :, :]
        if V_arr.ndim == 2:
            V_arr = V_arr[None, :, :]
        R, n, n2 = L1_arr.shape
        assert L0_arr.shape == (n, n) and n == n2 and V_arr.shape == (R, n, n) and 1 <= n <= 24

        spt = max(
            1,
            (total_samples_per_rep + blocks_per_rep * threads_per_block - 1)
            // (blocks_per_rep * threads_per_block),
        )
        stats_out = np.zeros((R, 11), dtype=np.float64)
        ms = ctypes.c_double(0.0)
        rc = self._dll.lcvp_paired_crn_fp64(
            n, R, blocks_per_rep, threads_per_block, spt,
            int(base_seed) & 0xFFFFFFFFFFFFFFFF,
            L0_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            L1_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            V_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            stats_out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ctypes.byref(ms),
        )
        if rc != 0:
            raise RuntimeError(f"lcvp_paired_crn_fp64 failed rc={rc}")

        results: list[dict[str, float]] = []
        for r in range(R):
            st = stats_out[r]
            cnt = float(st[7])
            m0 = float(st[0]) / cnt
            m1 = float(st[1]) / cnt
            md = float(st[2]) / cnt
            vd = max(0.0, float(st[3]) / cnt - md * md)
            v0 = max(0.0, float(st[4]) / cnt - m0 * m0)
            v1 = max(0.0, float(st[5]) / cnt - m1 * m1)

            G0 = m0 / n
            G1 = m1 / n
            delta_G = md / n
            sigma_0 = math.sqrt(v0 / cnt) / n
            sigma_1 = math.sqrt(v1 / cnt) / n
            sigma_delta_crn = math.sqrt(vd / cnt) / n
            sigma_delta_indep = math.sqrt((v0 + v1) / cnt) / n
            vrf = (sigma_delta_indep / sigma_delta_crn) ** 2 if sigma_delta_crn > 0.0 else float("inf")
            z_imp = -delta_G / sigma_delta_crn if sigma_delta_crn > 0.0 else 0.0

            results.append(
                {
                    "G0_hat": G0,
                    "G1_hat": G1,
                    "delta_G": delta_G,
                    "improvement": -delta_G,
                    "sigma_delta_crn": sigma_delta_crn,
                    "sigma_delta_indep": sigma_delta_indep,
                    "z_crn": z_imp,
                    "variance_reduction_factor": vrf,
                    "sigma_0": sigma_0,
                    "sigma_1": sigma_1,
                    "max_e2_1": float(st[6]),
                    "samples": int(cnt),
                    "avg_nodes_0": float(st[8] / cnt),
                    "avg_nodes_1": float(st[9] / cnt),
                    "same_cell_frac": float(st[10] / cnt),
                    "gpu_ms": float(ms.value),
                }
            )
        return results


# ============================================================================
# 4. Classical, Leech (Lambda_24), Laminated (Lambda_16..23 & Duals), and
#    Exact Algebraic Steiner S(5,8,24) Octad Projectors
# ============================================================================


def gen_Dn(n: int) -> np.ndarray:
    B = np.zeros((n, n), dtype=np.float64)
    B[0, 0] = 2.0
    for i in range(1, n):
        B[i, 0] = 1.0
        B[i, i] = 1.0
    return B


def gen_Dn_plus(n: int) -> np.ndarray:
    """D_n^+ = D_n U (D_n + [1/2, ..., 1/2]) for even n (det == 1)."""
    assert n % 2 == 0 and n >= 2
    B = gen_Dn(n)
    B[n - 1, :] = 0.5
    return B


def gen_E8() -> np.ndarray:
    return gen_Dn_plus(8)


def gen_A_n_dual(n: int) -> np.ndarray:
    """A_n^* in n dimensions via Cholesky of its Gram matrix G = I - 1/(n+1) J."""
    G = np.eye(n, dtype=np.float64) - np.ones((n, n), dtype=np.float64) / (n + 1.0)
    return np.linalg.cholesky(G)


def gen_K12() -> np.ndarray:
    """Coxeter-Todd lattice K_12 (det = 27, Gram det = 729, min norm^2 = 4, kissing = 756)."""
    w = complex(-0.5, math.sqrt(3.0) / 2.0)
    hex_basis = [
        [1, 0, 0, 1, w, w],
        [0, 1, 0, w, 1, w],
        [0, 0, 1, w, w, 1],
    ]

    def cvec_to_r12(cv: list[complex]) -> np.ndarray:
        out = np.zeros(12, dtype=np.float64)
        for j, z in enumerate(cv):
            out[2 * j] = z.real
            out[2 * j + 1] = z.imag
        return out

    rows = []
    for hb in hex_basis:
        cv = [complex(x) for x in hb]
        rows.append(cvec_to_r12(cv))
        rows.append(cvec_to_r12([w * z for z in cv]))
    for j in range(3, 6):
        cv1 = [0j] * 6
        cv1[j] = 2.0 + 0j
        cv2 = [0j] * 6
        cv2[j] = 2.0 * w
        rows.append(cvec_to_r12(cv1))
        rows.append(cvec_to_r12(cv2))
    B = np.array(rows, dtype=np.float64)
    assert abs(abs(np.linalg.det(B)) - 27.0) < 1e-10, f"K12 det mismatch: {np.linalg.det(B)}"
    return B


def gen_BW16() -> np.ndarray:
    """Barnes-Wall lattice Lambda_16 (det = 16, Gram det = 256, min norm^2 = 4, kissing = 4320)."""
    rm = np.zeros((5, 16), dtype=np.int64)
    rm[0, :] = 1
    for j in range(16):
        for bit in range(4):
            rm[bit + 1, j] = (j >> bit) & 1
    D16 = np.zeros((16, 16), dtype=np.int64)
    D16[0, 0] = 2
    for i in range(1, 16):
        D16[i, 0] = 1
        D16[i, i] = 1
    gens = np.vstack([rm, 2 * D16])
    B_int = _integer_row_basis(gens)
    B = B_int.astype(np.float64) / math.sqrt(2.0)
    assert abs(abs(np.linalg.det(B)) - 16.0) < 1e-8, f"BW16 det mismatch: {np.linalg.det(B)}"
    return B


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
    """Row Hermite reduction of an m x c integer matrix over the first columns (for exact Z-nullspace)."""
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
    assert np.all((G @ G.T) % 2 == 0), "Golay G not self-orthogonal!"
    idx = np.arange(4096, dtype=np.int64)
    bits = (idx[:, None] >> np.arange(12)) & 1
    cw = (bits @ G) % 2
    wts = cw.sum(axis=1)
    assert {int(w) for w in np.unique(wts)} == {0, 8, 12, 16, 24}
    return G


def gen_Leech24() -> np.ndarray:
    """Exact unimodular 24D Leech Lattice Lambda_24 (det = 1, even norms, min norm^2 = 4, kissing = 196560)."""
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
    det_val = abs(np.linalg.det(B))
    assert abs(det_val - 1.0) < 1e-8, f"Leech det mismatch: {det_val}"
    Gram = B @ B.T
    assert np.max(np.abs(Gram - np.round(Gram))) < 1e-10, "Leech Gram not integral!"
    assert np.all(np.round(np.diag(Gram)).astype(np.int64) % 2 == 0), "Leech not even!"
    assert np.min(np.round(np.diag(Gram)).astype(np.int64)) >= 4, "Leech has roots of norm^2 < 4!"
    return B


def _bourbaki_e8_chain_and_octad() -> tuple[list[np.ndarray], np.ndarray]:
    """Return ordered Bourbaki E8 simple-root chain [A1..E8] and canonical weight-8 Golay octad."""
    G24 = gen_Golay24_basis()
    octad = None
    for i in range(12):
        if int(G24[i].sum()) == 8:
            octad = np.flatnonzero(G24[i])
            break
    assert octad is not None and len(octad) == 8

    a1 = np.array([0.5, -0.5, -0.5, -0.5, -0.5, -0.5, -0.5, 0.5])
    a2 = np.array([1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    a3 = np.array([-1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    a4 = np.array([0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    a5 = np.array([0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0])
    a6 = np.array([0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0])
    a7 = np.array([0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0])
    a8 = np.array([0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0])
    chain8 = [a4, a3, a2, a5, a1, a6, a7, a8]
    return chain8, octad


def gen_laminated_from_leech(n: int, dual: bool = False) -> np.ndarray:
    """Construct exact n-dimensional laminated lattice Lambda_n (or dual Lambda_n^*)
    for n in 16..24 via orthogonal cross-sections of Lambda_24 along the Bourbaki root chain
    A_1 < A_2 < A_3 < D_4 < D_5 < E_6 < E_7 < E_8 embedded on a Golay octad.
    """
    assert 16 <= n <= 24
    B24 = gen_Leech24()
    if n == 24:
        return B24

    chain8, octad = _bourbaki_e8_chain_and_octad()
    k = 24 - n
    R_k = np.zeros((k, 24), dtype=np.float64)
    for idx in range(k):
        R_k[idx, octad] = math.sqrt(2.0) * chain8[idx]

    coords = R_k @ np.linalg.inv(B24)
    assert np.max(np.abs(coords - np.round(coords))) < 1e-9, "Lifted root not in Lambda_24!"

    M_int = np.round(B24 @ R_k.T).astype(np.int64)
    assert np.max(np.abs(B24 @ R_k.T - M_int)) < 1e-9

    aug = np.hstack([M_int, np.eye(24, dtype=np.int64)])
    H = _hnf_full(aug)
    null_rows = [row[k:] for row in H if all(x == 0 for x in row[:k])]
    assert len(null_rows) == n, f"Expected {n} null rows, got {len(null_rows)}"
    U_null = np.array(null_rows, dtype=np.float64)
    B_sub_24 = U_null @ B24
    Q_sub, _ = np.linalg.qr(B_sub_24.T, mode="reduced")
    B_n = B_sub_24 @ Q_sub
    if dual:
        B_n = np.linalg.inv(B_n).T
    return B_n


def gen_laminated_with_octad_projector(n: int, dual: bool = True) -> tuple[np.ndarray, np.ndarray]:
    """Return (L0, P_alg) for canonical laminated dual Lambda_n* (17 <= n <= 23) where:
      * L0    : unit-covolume Dual-LLL lower-triangular basis of Lambda_n*
      * P_alg : exact rank-(n-16) orthogonal projector in L0's coordinate frame onto the
                canonical octad complement R^{n-16} orthogonal to BW_16 = (sqrt(2)*E_8)^perp.

    Steiner S(5,8,24) / Schur's Lemma Dichotomy:
      - For n in {17, 18, 19} (codimension k = 24-n in {7, 6, 5}), M(Lambda_n) = sum v v^T splits
        into two distinct exact integer eigenvalues on (n-16) (+) 16, so Aut(Lambda_n*) preserves P_alg
        and T(s) = s^{-(n-16)/n}(I + (s-1) P_alg) strictly lowers G while preserving the BW_16 projection.
      - For n in {20, 21, 22, 23} (k <= 4), Aut(Lambda_n*) acts irreducibly on R^n, forcing
        C(Lambda_n*) = G * I_n identically (zero linear slope at s = 1).
    """
    assert 17 <= n <= 23
    B24 = gen_Leech24()
    chain8, octad = _bourbaki_e8_chain_and_octad()
    k = 24 - n

    R_k = np.zeros((k, 24), dtype=np.float64)
    for idx in range(k):
        R_k[idx, octad] = math.sqrt(2.0) * chain8[idx]

    M_int = np.round(B24 @ R_k.T).astype(np.int64)
    aug = np.hstack([M_int, np.eye(24, dtype=np.int64)])
    H = _hnf_full(aug)
    null_rows = [row[k:] for row in H if all(x == 0 for x in row[:k])]
    assert len(null_rows) == n
    B_sub_24 = np.array(null_rows, dtype=np.float64) @ B24
    Q_sub, _ = np.linalg.qr(B_sub_24.T, mode="reduced")
    B_n = B_sub_24 @ Q_sub
    if dual:
        B_n = np.linalg.inv(B_n).T

    oct_mask = np.zeros(24, dtype=np.float64)
    oct_mask[octad] = 1.0
    P_B = Q_sub.T @ (oct_mask[:, None] * Q_sub)
    P_B = 0.5 * (P_B + P_B.T)

    L0, _, _, Q0 = prepare_dual_lll_lower_with_transform(B_n)
    P_alg = Q0 @ P_B @ Q0.T
    P_alg = 0.5 * (P_alg + P_alg.T)

    eigs = np.linalg.eigvalsh(P_alg)
    n_ones = int(np.sum(eigs > 0.5))
    assert n_ones == n - 16, f"Expected rank {n - 16}, got {n_ones}"
    assert float(np.max(np.abs(P_alg @ P_alg - P_alg))) < 1e-12, "P_alg not idempotent!"
    return L0, P_alg


def build_octad_deformation(P_alg: np.ndarray, s: float) -> np.ndarray:
    """Exact det(T(s)) = 1 deformation stretching the rank-(n-16) octad subspace by s."""
    n = P_alg.shape[0]
    d_oct = round(float(np.trace(P_alg)))
    alpha = float(s) ** (-float(d_oct) / float(n))
    return alpha * (np.eye(n, dtype=np.float64) + (float(s) - 1.0) * P_alg)


def enumerate_leech_minimal_vectors() -> np.ndarray:
    """Return all 196,560 exact integer vectors of sqrt(8) * Min(Lambda_24) (shape [196560, 24], norm^2 = 32)."""
    G24 = gen_Golay24_basis()
    idx = np.arange(4096, dtype=np.int64)
    bits = (idx[:, None] >> np.arange(12)) & 1
    cw = (bits @ G24) % 2
    wts = cw.sum(axis=1)
    octads = cw[wts == 8]
    assert len(octads) == 759

    s1 = np.zeros((276 * 4, 24), dtype=np.int8)
    row = 0
    for i in range(24):
        for j in range(i + 1, 24):
            for a in (4, -4):
                for b in (4, -4):
                    s1[row, i] = a
                    s1[row, j] = b
                    row += 1
    assert row == 1104

    pat_idx = np.arange(256, dtype=np.int64)
    pat_bits = (pat_idx[:, None] >> np.arange(8)) & 1
    even_bits = pat_bits[pat_bits.sum(axis=1) % 2 == 0]
    even_signs = (2 - 4 * even_bits).astype(np.int8)
    s2 = np.zeros((759 * 128, 24), dtype=np.int8)
    for oi in range(759):
        cols = np.flatnonzero(octads[oi])
        s2[oi * 128 : (oi + 1) * 128, cols] = even_signs

    base = (1 - 2 * cw).astype(np.int8)
    s3 = np.repeat(base, 24, axis=0)
    j_idx = np.tile(np.arange(24), 4096)
    r_idx = np.arange(4096 * 24)
    s3[r_idx, j_idx] -= 4 * s3[r_idx, j_idx]

    all_min = np.vstack([s1, s2, s3])
    assert all_min.shape == (196_560, 24)
    assert bool(np.all(np.sum(all_min.astype(np.int32) ** 2, axis=1) == 32))
    return all_min


def verify_minimal_shell_dichotomy() -> dict[str, Any]:
    """Exact CPU verification of the Steiner S(5,8,24) / Schur's Lemma dichotomy on all 196,560
    minimal vectors of Lambda_24 and the 256 Golay sign-flips vanishing on the D_4 tetrad.

    Returns exact integer kissing numbers and minimal-vector second-moment eigenvalues for n = 16..23.
    """
    G24 = gen_Golay24_basis()
    idx = np.arange(4096, dtype=np.int64)
    bits = (idx[:, None] >> np.arange(12)) & 1
    cw = (bits @ G24) % 2
    wts = cw.sum(axis=1)
    octads = cw[wts == 8]
    assert len(octads) == 759

    chain8, octad = _bourbaki_e8_chain_and_octad()

    # Enumerate all 196,560 minimal vectors of sqrt(8) * Lambda_24 (norm^2 = 32)
    t1_list = []
    for i in range(24):
        for j in range(i + 1, 24):
            for s1 in (-4, 4):
                for s2 in (-4, 4):
                    v = np.zeros(24, dtype=np.int8)
                    v[i] = s1
                    v[j] = s2
                    t1_list.append(v)
    t1 = np.array(t1_list, dtype=np.int8)

    signs8 = np.array(
        [
            [(-2 if (mask >> b) & 1 else 2) for b in range(8)]
            for mask in range(256)
            if mask.bit_count() % 2 == 0
        ],
        dtype=np.int8,
    )
    t2 = np.zeros((759 * 128, 24), dtype=np.int8)
    for oi, oc in enumerate(octads):
        pos = np.flatnonzero(oc)
        t2[oi * 128 : (oi + 1) * 128, pos] = signs8

    t3 = np.zeros((24 * 4096, 24), dtype=np.int8)
    base_pm1 = (1 - 2 * cw).astype(np.int8)
    for p in range(24):
        blk = base_pm1.copy()
        blk[:, p] = np.where(blk[:, p] == 1, -3, 3)
        t3[p * 4096 : (p + 1) * 4096] = blk

    all_min = np.vstack([t1, t2, t3])
    assert len(all_min) == 196_560
    assert bool(np.all(np.sum(all_min.astype(np.int32) ** 2, axis=1) == 32))
    all_min_f = all_min.astype(np.float64) / math.sqrt(8.0)

    oct_mask = np.zeros(24, dtype=np.float64)
    oct_mask[octad] = 1.0

    expected_tau = {16: 4320, 17: 5346, 18: 7398, 19: 10668, 20: 17400, 21: 27720, 22: 49896, 23: 93150}
    expected_eigs = {
        16: {1080: 16},
        17: {1032: 1, 1272: 16},
        18: {1548: 2, 1656: 16},
        19: {2192: 3, 2256: 16},
        20: {3480: 20},
        21: {5280: 21},
        22: {9072: 22},
        23: {16200: 23},
    }

    shells: dict[str, Any] = {}
    for n in range(16, 24):
        k = 24 - n
        R = np.zeros((k, 24), dtype=np.float64)
        for idx_r in range(k):
            R[idx_r, octad] = 4.0 * chain8[idx_r]
        R_int = np.round(R).astype(np.int32)
        dots = all_min.astype(np.int32) @ R_int.T
        V_min = all_min_f[np.all(dots == 0, axis=1)]
        tau = len(V_min)
        assert tau == expected_tau[n], f"n={n} kissing mismatch: {tau} != {expected_tau[n]}"

        U_r, _, _ = np.linalg.svd(R.T, full_matrices=True)
        Q_n = U_r[:, k:]
        V_proj = V_min @ Q_n
        M = V_proj.T @ V_proj
        P_oct = Q_n.T @ (oct_mask[:, None] * Q_n)
        comm_err = float(np.max(np.abs(M @ P_oct - P_oct @ M)))
        assert comm_err < 1e-11, f"n={n} [M, P_oct] != 0: {comm_err}"

        eigs = np.linalg.eigvalsh(M)
        uniq: dict[int, int] = {}
        for x in eigs:
            rx = round(float(x))
            assert abs(float(x) - rx) < 1e-8, f"n={n} non-integer eigenvalue {x}"
            uniq[rx] = uniq.get(rx, 0) + 1
        assert uniq == expected_eigs[n], f"n={n} M-eigenspectrum mismatch: {uniq} != {expected_eigs[n]}"

        d_oct = n - 16
        eig_oct = round(float(np.trace(P_oct @ M)) / d_oct) if d_oct > 0 else None
        eig_bw16 = round(float(np.trace((np.eye(n) - P_oct) @ M)) / 16.0)
        shells[str(n)] = {
            "kissing_number": tau,
            "octad_split": [d_oct, 16],
            "eig_octad": eig_oct,
            "eig_bw16": eig_bw16,
            "is_scalar_2_design": len(uniq) == 1,
            "commutator_err": comm_err,
        }

    # Verify D_4 tetrad Golay sign-flip separation + sextet multiplicity (proving Aut(Lambda_20*) irreducibility)
    T1 = octad[:4].tolist()
    rem = [i for i in range(24) if i not in set(T1)]
    cw_out = cw[np.all(cw[:, T1] == 0, axis=1)]
    cols = cw_out[:, rem]
    distinct_cols = len({tuple(cols[:, j].tolist()) for j in range(20)})
    oct_with_T1 = octads[np.all(octads[:, T1] == 1, axis=1)]
    assert len(cw_out) == 256 and distinct_cols == 20 and len(oct_with_T1) == 5

    return {
        "leech_minimal_vectors_verified": 196_560,
        "shells": shells,
        "n20_tetrad_golay_sign_flips": len(cw_out),
        "n20_separated_coordinates": distinct_cols,
        "n20_octads_containing_tetrad": len(oct_with_T1),
    }


# ============================================================================
# 5. Over-Relaxed Zamir-Feder Riemannian MM Step on SL(n)/SO(n)
# ============================================================================


def zamir_feder_mm_step(L: np.ndarray, cov: np.ndarray, alpha: float = 1.0) -> np.ndarray:
    """Apply Over-Relaxed Zamir-Feder Whitening Step on SL(n)/SO(n):
       B_new = L @ (cov / det(cov)^(1/n))^{-alpha / 2}
    followed by Dual-LLL + Lower-Triangular unit-covolume canonicalization.
    """
    C = 0.5 * (cov + cov.T)
    eigvals, eigvecs = np.linalg.eigh(C)
    eigvals = np.maximum(eigvals, 1e-18)
    log_gm = float(np.mean(np.log(eigvals)))
    inv_pow = np.exp(-0.5 * alpha * (np.log(eigvals) - log_gm))
    T = (eigvecs * inv_pow[None, :]) @ eigvecs.T
    B_new = L @ T
    return prepare_dual_lll_lower(B_new, delta=0.99, normalize_vol=True)
