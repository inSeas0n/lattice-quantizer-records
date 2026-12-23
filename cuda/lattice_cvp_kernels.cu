// Native sm_89 CUDA Exact FP64 Schnorr-Euchner Sphere Decoder, Covariance Estimator,
// Unimodular-Torus Paired-CRN, and Exact Zero-Tree-Search BW16-Subtracted Rao-Blackwell
// Decoders for Parametric Lambda_17*(s) and Lambda_18*(s).
//
// Supports arbitrary full-rank lattices in dimensions n = 1..24, batched across R parallel lattices.
// Zero recursion (iterative stack <= 1 KiB/thread) to respect CUDA per-thread stack invariants.
//
// Optimizations (v2):
//   * Fixes shared-memory zeroing loops for arbitrary threads_per_block >= 1 (incl. 1-thread parity).
//   * Pre-transposed, diagonal-normalized shared-memory matrix s_H[k*n + i] = L[i,k] / L[k,k]
//     and s_diag2[k] = L[k,k]^2: stride-1 inner loop (eliminates n=16 bank conflicts & s_inv mul).
//   * 32-bit int u_cur/step_cur (halves local stack traffic) + zero-y_best NSM-only/CV decoders.
//   * Exact zero-tree-search 32-coset D_8^2 + RM(1,4) decoder (`lambda17_rb_bw16_fp64`) with
//     closed-form 1D z-integration, exact G(BW16) subtraction, and analytic dG/ds, d^2G/ds^2.
//   * Exact zero-tree-search 32-coset D_4^4 + RM(1,4) decoder (`lambda18_rb_bw16_fp64`) with
//     stratified 4x4 2D A2* Rao-Blackwellization and exact G(BW16) subtraction.

#define MAX_N 24
#define MAX_S 32

__device__ __forceinline__ unsigned long long hash64(unsigned long long z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// Per-thread independent Weyl-stepped bijective stream (zero cross-thread sequence overlap!)
__device__ __forceinline__ double rand_u01_d(unsigned long long& state, unsigned long long inc) {
    state += inc;
    return (double)(hash64(state) >> 11) * (1.0 / 9007199254740992.0);
}

__device__ __forceinline__ double atomicMaxPosDouble(double* addr, double val) {
    unsigned long long* addr_ull = (unsigned long long*)addr;
    unsigned long long old = *addr_ull, assumed;
    do {
        assumed = old;
        if (__longlong_as_double((long long)assumed) >= val) break;
        old = atomicCAS(addr_ull, assumed, (unsigned long long)__double_as_longlong(val));
    } while (assumed != old);
    return __longlong_as_double((long long)old);
}

// Fast exact FP64 Schnorr-Euchner returning ONLY best_dist (and optional Babai first-leaf d2).
// Eliminates y_best local-memory array & leaf copy loop for NSM-only / Babai-CV kernels.
__device__ double schnorr_euchner_dist_only_fp64(
    int n,
    const double* __restrict__ s_H,
    const double* __restrict__ s_diag2,
    const double z[MAX_N],
    unsigned long long& out_nodes,
    double& out_babai_d2
) {
    double partial_dist[MAX_N];
    double center[MAX_N];
    double y_cur[MAX_N];
    int u_cur[MAX_N];
    int step_cur[MAX_N];

    double best_dist = 1e300;
    bool got_babai = false;
    out_babai_d2 = 0.0;
    unsigned long long nodes = 0ULL;

    int k = n - 1;
    partial_dist[k] = 0.0;
    double cen0 = z[k];
    center[k] = cen0;
    int u0 = (int)llrint(cen0);
    u_cur[k] = u0;
    step_cur[k] = (cen0 >= (double)u0) ? 1 : -1;

    while (true) {
        ++nodes;
        double diff = center[k] - (double)u_cur[k];
        double new_dist = fma(diff * diff, s_diag2[k], partial_dist[k]);

        if (new_dist < best_dist) {
            y_cur[k] = z[k] - (double)u_cur[k];
            if (k > 0) {
                --k;
                partial_dist[k] = new_dist;
                double cen = z[k];
                const double* hk = s_H + k * n;
                for (int i = k + 1; i < n; ++i) {
                    cen = fma(y_cur[i], hk[i], cen);
                }
                center[k] = cen;
                int uk = (int)llrint(cen);
                u_cur[k] = uk;
                step_cur[k] = (cen >= (double)uk) ? 1 : -1;
            } else {
                if (!got_babai) {
                    out_babai_d2 = new_dist;
                    got_babai = true;
                }
                best_dist = new_dist;
                k = 1;
                if (k >= n) break;
                int sk = step_cur[k];
                u_cur[k] += sk;
                step_cur[k] = -sk - ((sk > 0) ? 1 : -1);
            }
        } else {
            ++k;
            if (k >= n) break;
            int sk = step_cur[k];
            u_cur[k] += sk;
            step_cur[k] = -sk - ((sk > 0) ? 1 : -1);
        }
    }

    out_nodes = nodes;
    return best_dist;
}

// Exact FP64 Iterative Schnorr-Euchner Sphere Decoder returning optimal y_best[i] = z[i] - u*[i].
// Uses stride-1 pre-normalized s_H[k*n + i] = L[i,k] / L[k,k] and s_diag2[k] = L[k,k]^2.
__device__ double schnorr_euchner_cvp_fp64(
    int n,
    const double* __restrict__ s_H,
    const double* __restrict__ s_diag2,
    const double z[MAX_N],
    double y_best[MAX_N],
    unsigned long long max_nodes,
    unsigned long long& out_nodes
) {
    double partial_dist[MAX_N];
    double center[MAX_N];
    double y_cur[MAX_N];
    int u_cur[MAX_N];
    int step_cur[MAX_N];

    double best_dist = 1e300;
    unsigned long long nodes = 0ULL;

    int k = n - 1;
    partial_dist[k] = 0.0;
    double cen0 = z[k];
    center[k] = cen0;
    int u0 = (int)llrint(cen0);
    u_cur[k] = u0;
    step_cur[k] = (cen0 >= (double)u0) ? 1 : -1;

    while (true) {
        ++nodes;
        double diff = center[k] - (double)u_cur[k];
        double new_dist = fma(diff * diff, s_diag2[k], partial_dist[k]);

        if (new_dist < best_dist) {
            y_cur[k] = z[k] - (double)u_cur[k];
            if (k > 0) {
                --k;
                partial_dist[k] = new_dist;
                double cen = z[k];
                const double* hk = s_H + k * n;
                for (int i = k + 1; i < n; ++i) {
                    cen = fma(y_cur[i], hk[i], cen);
                }
                center[k] = cen;
                int uk = (int)llrint(cen);
                u_cur[k] = uk;
                step_cur[k] = (cen >= (double)uk) ? 1 : -1;
            } else {
                best_dist = new_dist;
                for (int i = 0; i < n; ++i) y_best[i] = y_cur[i];
                k = 1;
                if (k >= n) break;
                if (max_nodes > 0ULL && nodes >= max_nodes) break;
                int sk = step_cur[k];
                u_cur[k] += sk;
                step_cur[k] = -sk - ((sk > 0) ? 1 : -1);
            }
        } else {
            ++k;
            if (k >= n) break;
            if (max_nodes > 0ULL && nodes >= max_nodes && best_dist < 1e299) break;
            int sk = step_cur[k];
            u_cur[k] += sk;
            step_cur[k] = -sk - ((sk > 0) ? 1 : -1);
        }
    }

    out_nodes = nodes;
    return best_dist;
}

// Exact FP64 Iterative Schnorr-Euchner with optional warm-start incumbent (for Paired-CRN).
__device__ double schnorr_euchner_cvp_ext_fp64(
    int n,
    const double* __restrict__ s_H,
    const double* __restrict__ s_diag2,
    const double z[MAX_N],
    bool has_warm,
    double warm_dist,
    const double y_warm[MAX_N],
    double y_best[MAX_N],
    unsigned long long& out_nodes,
    double& out_babai_d2,
    bool& out_improved_warm
) {
    double partial_dist[MAX_N];
    double center[MAX_N];
    double y_cur[MAX_N];
    int u_cur[MAX_N];
    int step_cur[MAX_N];

    double best_dist = has_warm ? warm_dist : 1e300;
    if (has_warm) {
        for (int i = 0; i < n; ++i) y_best[i] = y_warm[i];
    }
    bool got_babai = false;
    bool improved = false;
    out_babai_d2 = 0.0;
    unsigned long long nodes = 0ULL;

    int k = n - 1;
    partial_dist[k] = 0.0;
    double cen0 = z[k];
    center[k] = cen0;
    int u0 = (int)llrint(cen0);
    u_cur[k] = u0;
    step_cur[k] = (cen0 >= (double)u0) ? 1 : -1;

    while (true) {
        ++nodes;
        double diff = center[k] - (double)u_cur[k];
        double new_dist = fma(diff * diff, s_diag2[k], partial_dist[k]);

        if (new_dist < best_dist) {
            y_cur[k] = z[k] - (double)u_cur[k];
            if (k > 0) {
                --k;
                partial_dist[k] = new_dist;
                double cen = z[k];
                const double* hk = s_H + k * n;
                for (int i = k + 1; i < n; ++i) {
                    cen = fma(y_cur[i], hk[i], cen);
                }
                center[k] = cen;
                int uk = (int)llrint(cen);
                u_cur[k] = uk;
                step_cur[k] = (cen >= (double)uk) ? 1 : -1;
            } else {
                if (!got_babai) {
                    out_babai_d2 = new_dist;
                    got_babai = true;
                }
                best_dist = new_dist;
                improved = true;
                for (int i = 0; i < n; ++i) y_best[i] = y_cur[i];
                k = 1;
                if (k >= n) break;
                int sk = step_cur[k];
                u_cur[k] += sk;
                step_cur[k] = -sk - ((sk > 0) ? 1 : -1);
            }
        } else {
            ++k;
            if (k >= n) break;
            int sk = step_cur[k];
            u_cur[k] += sk;
            step_cur[k] = -sk - ((sk > 0) ? 1 : -1);
        }
    }

    out_nodes = nodes;
    out_improved_warm = improved;
    return best_dist;
}

// Reconstruct exact ||y * L||^2 using stride-1 s_H and s_diag (matches ||y*L||^2 to ~1 ULP).
__device__ __forceinline__ double lower_tri_norm2_H_fp64(
    int n,
    const double* __restrict__ s_H,
    const double* __restrict__ s_diag,
    const double y[MAX_N]
) {
    double e2 = 0.0;
    for (int j = 0; j < n; ++j) {
        double acc = y[j];
        const double* hj = s_H + j * n;
        for (int i = j + 1; i < n; ++i) {
            acc = fma(y[i], hj[i], acc);
        }
        double ej = acc * s_diag[j];
        e2 = fma(ej, ej, e2);
    }
    return e2;
}

// Batched multi-replica exact CVP NSM + covariance matrix estimator.
// Shared memory: (2*nn + 2*n + 4) doubles.
extern "C" __global__ void lattice_batch_eval_cov_fp64(
    int n,
    int samples_per_thread,
    unsigned long long max_nodes,
    unsigned long long base_seed,
    const double* __restrict__ g_L,
    double* __restrict__ g_cov_out,
    double* __restrict__ g_stats_out
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_H = smem;                 // [nn] s_H[k*n + i] = L[i,k] / L[k,k]
    double* s_diag = s_H + nn;          // [n]
    double* s_diag2 = s_diag + n;       // [n]
    double* s_cov = s_diag2 + n;        // [nn]
    double* s_red = s_cov + nn;         // [4]

    int rep = blockIdx.y;
    int tid = threadIdx.x;

    const double* L_rep = g_L + (size_t)rep * nn;
    for (int idx = tid; idx < n; idx += blockDim.x) {
        double d = L_rep[idx * n + idx];
        s_diag[idx] = d;
        s_diag2[idx] = d * d;
    }
    for (int idx = tid; idx < nn; idx += blockDim.x) {
        int k = idx / n;
        int i = idx % n;
        s_H[idx] = (i > k) ? (L_rep[i * n + k] / L_rep[k * n + k]) : 0.0;
        s_cov[idx] = 0.0;
    }
    for (int idx = tid; idx < 4; idx += blockDim.x) s_red[idx] = 0.0;
    __syncthreads();

    unsigned long long gid = ((unsigned long long)rep * (unsigned long long)gridDim.x + (unsigned long long)blockIdx.x)
                             * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x517cc1b727220a95ULL));
    unsigned long long inc = (hash64(gid ^ 0x94d049bb133111ebULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_sum_e2 = 0.0;
    double loc_sum_e4 = 0.0;
    double loc_max_e2 = 0.0;
    unsigned long long loc_nodes = 0ULL;

    double z[MAX_N];
    double y_best[MAX_N];
    double e[MAX_N];

    for (int s = 0; s < samples_per_thread; ++s) {
        for (int i = 0; i < n; ++i) z[i] = rand_u01_d(rng, inc);
        unsigned long long nodes = 0ULL;
        schnorr_euchner_cvp_fp64(n, s_H, s_diag2, z, y_best, max_nodes, nodes);
        loc_nodes += nodes;

        double e2_chk = 0.0;
        for (int j = 0; j < n; ++j) {
            double acc = y_best[j];
            const double* hj = s_H + j * n;
            for (int i = j + 1; i < n; ++i) {
                acc = fma(y_best[i], hj[i], acc);
            }
            double ej = acc * s_diag[j];
            e[j] = ej;
            e2_chk = fma(ej, ej, e2_chk);
        }
        loc_sum_e2 += e2_chk;
        loc_sum_e4 += e2_chk * e2_chk;
        if (e2_chk > loc_max_e2) loc_max_e2 = e2_chk;

        for (int i = 0; i < n; ++i) {
            double ei = e[i];
            for (int j = i; j < n; ++j) {
                atomicAdd(&s_cov[i * n + j], ei * e[j]);
            }
        }
    }

    atomicAdd(&s_red[0], loc_sum_e2);
    atomicAdd(&s_red[1], loc_sum_e4);
    atomicMaxPosDouble(&s_red[2], loc_max_e2);
    atomicAdd(&s_red[3], (double)loc_nodes);
    __syncthreads();

    double* g_cov = g_cov_out + (size_t)rep * nn;
    for (int idx = tid; idx < nn; idx += blockDim.x) {
        int i = idx / n;
        int j = idx % n;
        if (i <= j) {
            double v = s_cov[idx];
            if (v != 0.0) {
                atomicAdd(&g_cov[i * n + j], v);
                if (i != j) atomicAdd(&g_cov[j * n + i], v);
            }
        }
    }
    if (tid == 0) {
        double* st = g_stats_out + (size_t)rep * 5;
        atomicAdd(&st[0], s_red[0]);
        atomicAdd(&st[1], s_red[1]);
        atomicMaxPosDouble(&st[2], s_red[2]);
        atomicAdd(&st[3], (double)((unsigned long long)blockDim.x * (unsigned long long)samples_per_thread));
        atomicAdd(&st[4], s_red[3]);
    }
}

// Fast exact NSM-only evaluation kernel (zero y_best local array, stride-1 s_H).
// Shared memory: (nn + n + 4) doubles.
extern "C" __global__ void lattice_eval_nsm_only_fp64(
    int n,
    int samples_per_thread,
    unsigned long long base_seed,
    const double* __restrict__ g_L,
    double* __restrict__ g_stats_out
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_H = smem;
    double* s_diag2 = s_H + nn;
    double* s_red = s_diag2 + n; // [4]

    int tid = threadIdx.x;
    for (int idx = tid; idx < n; idx += blockDim.x) {
        double d = g_L[idx * n + idx];
        s_diag2[idx] = d * d;
    }
    for (int idx = tid; idx < nn; idx += blockDim.x) {
        int k = idx / n;
        int i = idx % n;
        s_H[idx] = (i > k) ? (g_L[i * n + k] / g_L[k * n + k]) : 0.0;
    }
    for (int idx = tid; idx < 4; idx += blockDim.x) s_red[idx] = 0.0;
    __syncthreads();

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x94d049bb133111ebULL));
    unsigned long long inc = (hash64(gid ^ 0xbf58476d1ce4e5b9ULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_sum_e2 = 0.0;
    double loc_sum_e4 = 0.0;
    double loc_max_e2 = 0.0;
    unsigned long long loc_nodes = 0ULL;

    double z[MAX_N];

    for (int s = 0; s < samples_per_thread; ++s) {
        for (int i = 0; i < n; ++i) z[i] = rand_u01_d(rng, inc);
        unsigned long long nodes = 0ULL;
        double b2_unused = 0.0;
        double d2 = schnorr_euchner_dist_only_fp64(n, s_H, s_diag2, z, nodes, b2_unused);
        loc_nodes += nodes;
        loc_sum_e2 += d2;
        loc_sum_e4 += d2 * d2;
        if (d2 > loc_max_e2) loc_max_e2 = d2;
    }

    atomicAdd(&s_red[0], loc_sum_e2);
    atomicAdd(&s_red[1], loc_sum_e4);
    atomicMaxPosDouble(&s_red[2], loc_max_e2);
    atomicAdd(&s_red[3], (double)loc_nodes);
    __syncthreads();

    if (tid == 0) {
        atomicAdd(&g_stats_out[0], s_red[0]);
        atomicAdd(&g_stats_out[1], s_red[1]);
        atomicMaxPosDouble(&g_stats_out[2], s_red[2]);
        atomicAdd(&g_stats_out[3], (double)((unsigned long long)blockDim.x * (unsigned long long)samples_per_thread));
        atomicAdd(&g_stats_out[4], s_red[3]);
    }
}

// Fast exact NSM evaluation WITH zero-overhead Babai Nearest-Plane Control Variate!
// Shared memory: (nn + n + 7) doubles.
extern "C" __global__ void lattice_eval_nsm_cv_fp64(
    int n,
    int samples_per_thread,
    unsigned long long base_seed,
    const double* __restrict__ g_L,
    double* __restrict__ g_stats_out
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_H = smem;
    double* s_diag2 = s_H + nn;
    double* s_red = s_diag2 + n; // [7]

    int tid = threadIdx.x;
    for (int idx = tid; idx < n; idx += blockDim.x) {
        double d = g_L[idx * n + idx];
        s_diag2[idx] = d * d;
    }
    for (int idx = tid; idx < nn; idx += blockDim.x) {
        int k = idx / n;
        int i = idx % n;
        s_H[idx] = (i > k) ? (g_L[i * n + k] / g_L[k * n + k]) : 0.0;
    }
    for (int idx = tid; idx < 7; idx += blockDim.x) s_red[idx] = 0.0;
    __syncthreads();

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x94d049bb133111ebULL));
    unsigned long long inc = (hash64(gid ^ 0xbf58476d1ce4e5b9ULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_sum_e2 = 0.0;
    double loc_sum_e4 = 0.0;
    double loc_sum_b2 = 0.0;
    double loc_sum_b4 = 0.0;
    double loc_sum_eb = 0.0;
    double loc_max_e2 = 0.0;
    unsigned long long loc_nodes = 0ULL;

    double z[MAX_N];

    for (int s = 0; s < samples_per_thread; ++s) {
        for (int i = 0; i < n; ++i) z[i] = rand_u01_d(rng, inc);
        unsigned long long nodes = 0ULL;
        double b2 = 0.0;
        double d2 = schnorr_euchner_dist_only_fp64(n, s_H, s_diag2, z, nodes, b2);
        loc_nodes += nodes;
        loc_sum_e2 += d2;
        loc_sum_e4 += d2 * d2;
        loc_sum_b2 += b2;
        loc_sum_b4 += b2 * b2;
        loc_sum_eb += d2 * b2;
        if (d2 > loc_max_e2) loc_max_e2 = d2;
    }

    atomicAdd(&s_red[0], loc_sum_e2);
    atomicAdd(&s_red[1], loc_sum_e4);
    atomicAdd(&s_red[2], loc_sum_b2);
    atomicAdd(&s_red[3], loc_sum_b4);
    atomicAdd(&s_red[4], loc_sum_eb);
    atomicMaxPosDouble(&s_red[5], loc_max_e2);
    atomicAdd(&s_red[6], (double)loc_nodes);
    __syncthreads();

    if (tid == 0) {
        atomicAdd(&g_stats_out[0], s_red[0]);
        atomicAdd(&g_stats_out[1], s_red[1]);
        atomicAdd(&g_stats_out[2], s_red[2]);
        atomicAdd(&g_stats_out[3], s_red[3]);
        atomicAdd(&g_stats_out[4], s_red[4]);
        atomicMaxPosDouble(&g_stats_out[5], s_red[5]);
        atomicAdd(&g_stats_out[6], (double)((unsigned long long)blockDim.x * (unsigned long long)samples_per_thread));
        atomicAdd(&g_stats_out[7], s_red[6]);
    }
}

// Batched Unimodular-Torus Paired Common Random Numbers (CRN) Exact FP64 CVP Kernel!
// Shared memory: (3*nn + 4*n + 10) doubles.
extern "C" __global__ void lattice_paired_crn_fp64(
    int n,
    int samples_per_thread,
    unsigned long long base_seed,
    const double* __restrict__ g_L0,
    const double* __restrict__ g_L1_batch,
    const long long* __restrict__ g_V_batch,
    double* __restrict__ g_stats_out
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_H0 = smem;                           // [nn]
    double* s_diag0 = s_H0 + nn;                   // [n]
    double* s_diag20 = s_diag0 + n;                // [n]
    double* s_H1 = s_diag20 + n;                   // [nn]
    double* s_diag1 = s_H1 + nn;                   // [n]
    double* s_diag21 = s_diag1 + n;                // [n]
    long long* s_V = (long long*)(s_diag21 + n);   // [nn]
    double* s_red = (double*)(s_V + nn);           // [10]

    int rep = blockIdx.y;
    int tid = threadIdx.x;

    const double* L1_rep = g_L1_batch + (size_t)rep * nn;
    const long long* V_rep = g_V_batch + (size_t)rep * nn;

    for (int idx = tid; idx < n; idx += blockDim.x) {
        double d0 = g_L0[idx * n + idx];
        double d1 = L1_rep[idx * n + idx];
        s_diag0[idx] = d0;
        s_diag20[idx] = d0 * d0;
        s_diag1[idx] = d1;
        s_diag21[idx] = d1 * d1;
    }
    for (int idx = tid; idx < nn; idx += blockDim.x) {
        int k = idx / n;
        int i = idx % n;
        s_H0[idx] = (i > k) ? (g_L0[i * n + k] / g_L0[k * n + k]) : 0.0;
        s_H1[idx] = (i > k) ? (L1_rep[i * n + k] / L1_rep[k * n + k]) : 0.0;
        s_V[idx] = V_rep[idx];
    }
    for (int idx = tid; idx < 10; idx += blockDim.x) s_red[idx] = 0.0;
    __syncthreads();

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x517cc1b727220a95ULL));
    unsigned long long inc = (hash64(gid ^ 0x94d049bb133111ebULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_sum_d2_0 = 0.0;
    double loc_sum_d2_1 = 0.0;
    double loc_sum_delta = 0.0;
    double loc_sum_delta2 = 0.0;
    double loc_sum_e4_0 = 0.0;
    double loc_sum_e4_1 = 0.0;
    double loc_max_e2_1 = 0.0;
    unsigned long long loc_nodes_0 = 0ULL;
    unsigned long long loc_nodes_1 = 0ULL;
    unsigned long long loc_same_cell = 0ULL;

    unsigned long long r0[MAX_N];
    double z0[MAX_N];
    double z1[MAX_N];
    double y0_best[MAX_N];
    double y1_warm[MAX_N];
    double y1_best[MAX_N];
    double y_dummy[MAX_N];

    const unsigned long long MASK53 = 0x001FFFFFFFFFFFFFULL;
    const double INV_2P53 = 1.0 / 9007199254740992.0;

    for (int s = 0; s < samples_per_thread; ++s) {
        for (int i = 0; i < n; ++i) {
            rng += inc;
            unsigned long long ri = hash64(rng) >> 11;
            r0[i] = ri;
            z0[i] = (double)ri * INV_2P53;
        }

        unsigned long long nodes0 = 0ULL;
        double babai0 = 0.0;
        bool imp0 = false;
        schnorr_euchner_cvp_ext_fp64(
            n, s_H0, s_diag20, z0, false, 1e300, y_dummy, y0_best, nodes0, babai0, imp0
        );
        double d2_0 = lower_tri_norm2_H_fp64(n, s_H0, s_diag0, y0_best);

        for (int j = 0; j < n; ++j) {
            unsigned long long acc = 0ULL;
            for (int i = 0; i < n; ++i) {
                acc += r0[i] * (unsigned long long)s_V[i * n + j];
            }
            z1[j] = (double)(acc & MASK53) * INV_2P53;
        }

        for (int j = 0; j < n; ++j) {
            double w1j = 0.0;
            for (int i = 0; i < n; ++i) {
                w1j = fma(y0_best[i], (double)s_V[i * n + j], w1j);
            }
            long long u1_warm = llrint(z1[j] - w1j);
            y1_warm[j] = z1[j] - (double)u1_warm;
        }
        double d2_warm = lower_tri_norm2_H_fp64(n, s_H1, s_diag1, y1_warm);

        unsigned long long nodes1 = 0ULL;
        double babai1 = 0.0;
        bool imp1 = false;
        schnorr_euchner_cvp_ext_fp64(
            n, s_H1, s_diag21, z1, true, d2_warm, y1_warm, y1_best, nodes1, babai1, imp1
        );
        double d2_1 = imp1 ? lower_tri_norm2_H_fp64(n, s_H1, s_diag1, y1_best) : d2_warm;
        bool same_cell = true;
        if (imp1) {
            for (int i = 0; i < n; ++i) {
                if (fabs(y1_best[i] - y1_warm[i]) > 0.25) {
                    same_cell = false;
                    break;
                }
            }
        }
        if (same_cell) ++loc_same_cell;

        double delta = d2_1 - d2_0;
        loc_sum_d2_0 += d2_0;
        loc_sum_d2_1 += d2_1;
        loc_sum_delta += delta;
        loc_sum_delta2 += delta * delta;
        loc_sum_e4_0 += d2_0 * d2_0;
        loc_sum_e4_1 += d2_1 * d2_1;
        if (d2_1 > loc_max_e2_1) loc_max_e2_1 = d2_1;
        loc_nodes_0 += nodes0;
        loc_nodes_1 += nodes1;
    }

    atomicAdd(&s_red[0], loc_sum_d2_0);
    atomicAdd(&s_red[1], loc_sum_d2_1);
    atomicAdd(&s_red[2], loc_sum_delta);
    atomicAdd(&s_red[3], loc_sum_delta2);
    atomicAdd(&s_red[4], loc_sum_e4_0);
    atomicAdd(&s_red[5], loc_sum_e4_1);
    atomicMaxPosDouble(&s_red[6], loc_max_e2_1);
    atomicAdd(&s_red[7], (double)loc_nodes_0);
    atomicAdd(&s_red[8], (double)loc_nodes_1);
    atomicAdd(&s_red[9], (double)loc_same_cell);
    __syncthreads();

    if (tid == 0) {
        double* st = g_stats_out + (size_t)rep * 11;
        atomicAdd(&st[0], s_red[0]);
        atomicAdd(&st[1], s_red[1]);
        atomicAdd(&st[2], s_red[2]);
        atomicAdd(&st[3], s_red[3]);
        atomicAdd(&st[4], s_red[4]);
        atomicAdd(&st[5], s_red[5]);
        atomicMaxPosDouble(&st[6], s_red[6]);
        atomicAdd(&st[7], (double)((unsigned long long)blockDim.x * (unsigned long long)samples_per_thread));
        atomicAdd(&st[8], s_red[7]);
        atomicAdd(&st[9], s_red[8]);
        atomicAdd(&st[10], s_red[9]);
    }
}

// ============================================================================
// Exact Zero-Tree-Search Branchless BW16 = 2*D16 + RM(1,4) Fast Decoders for
// Parametric Lambda_17*(s) (D8^2 split + analytical 1D Rao-Blackwell + exact G(BW16))
// and Lambda_18*(s) (D4^4 split + 4x4 stratified 2D A2* + exact G(BW16))!
// ============================================================================

__device__ __constant__ unsigned int RM14_POS16[16] = {
    0x0000u, 0xaaaau, 0xccccu, 0x6666u,
    0xf0f0u, 0x5a5au, 0x3c3cu, 0x9696u,
    0xff00u, 0x55aau, 0x33ccu, 0x9966u,
    0x0ff0u, 0xa55au, 0xc33cu, 0x6996u
};

// Precompute per-coordinate nearest even/odd 2*Z+b quantizer tables for x in [0, 4)^16.
__device__ __forceinline__ void bw16_prep_coords(
    const double x[16],
    double e_near[2][16],
    double df_flip[2][16],
    unsigned int& p_mask0,
    unsigned int& p_mask1
) {
    unsigned int pm0 = 0u, pm1 = 0u;
    #pragma unroll
    for (int i = 0; i < 16; ++i) {
        double xi = x[i];
        // b = 0: nearest 2*d
        double dn0 = rint(xi * 0.5);
        double d0 = xi - 2.0 * dn0;
        double d0_alt = (d0 >= 0.0) ? (d0 - 2.0) : (d0 + 2.0);
        double e0 = d0 * d0;
        e_near[0][i] = e0;
        df_flip[0][i] = fma(d0_alt, d0_alt, -e0);
        if (((int)dn0) & 1) pm0 |= (1u << i);

        // b = 1: nearest 2*d + 1
        double dn1 = rint((xi - 1.0) * 0.5);
        double d1 = xi - (2.0 * dn1 + 1.0);
        double d1_alt = (d1 >= 0.0) ? (d1 - 2.0) : (d1 + 2.0);
        double e1 = d1 * d1;
        e_near[1][i] = e1;
        df_flip[1][i] = fma(d1_alt, d1_alt, -e1);
        if (((int)dn1) & 1) pm1 |= (1u << i);
    }
    p_mask0 = pm0;
    p_mask1 = pm1;
}

// Kernel 5: Exact Zero-Tree-Search Rao-Blackwellized BW16-Subtracted Lambda_17*(s) Evaluator.
// Evaluates num_s <= 32 stretch values s_grid[j] simultaneously (including analytic dphi/ds, d2phi/ds2).
// Shared memory: (MAX_S + 2 + MAX_S * 7) doubles = 258 doubles.
extern "C" __global__ void lambda17_rb_bw16_fp64(
    int num_s,
    int samples_per_thread,
    unsigned long long base_seed,
    const double* __restrict__ g_s_grid,      // [num_s]
    double* __restrict__ g_global_out,        // [3]: sum_qmin, sum_qmin2, count
    double* __restrict__ g_s_stats_out        // [num_s, 7]: phi, phi2, phi*qmin, dphi, dphi2, dphi*qmin, d2phi
) {
    extern __shared__ double smem[];
    double* s_sgrid = smem;                   // [MAX_S]
    double* s_gred = s_sgrid + MAX_S;         // [2]
    double* s_sred = s_gred + 2;              // [MAX_S * 7]

    int tid = threadIdx.x;
    for (int idx = tid; idx < num_s; idx += blockDim.x) s_sgrid[idx] = g_s_grid[idx];
    for (int idx = tid; idx < 2; idx += blockDim.x) s_gred[idx] = 0.0;
    for (int idx = tid; idx < num_s * 7; idx += blockDim.x) s_sred[idx] = 0.0;
    __syncthreads();

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x517cc1b727220a95ULL));
    unsigned long long inc = (hash64(gid ^ 0x94d049bb133111ebULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_qmin = 0.0;
    double loc_qmin2 = 0.0;
    double loc_phi[MAX_S];
    double loc_phi2[MAX_S];
    double loc_phi_q[MAX_S];
    double loc_dphi[MAX_S];
    double loc_dphi2[MAX_S];
    double loc_dphi_q[MAX_S];
    double loc_d2phi[MAX_S];
    for (int j = 0; j < num_s; ++j) {
        loc_phi[j] = 0.0;
        loc_phi2[j] = 0.0;
        loc_phi_q[j] = 0.0;
        loc_dphi[j] = 0.0;
        loc_dphi2[j] = 0.0;
        loc_dphi_q[j] = 0.0;
        loc_d2phi[j] = 0.0;
    }

    double x[16];
    double e_near[2][16];
    double df_flip[2][16];

    for (int s = 0; s < samples_per_thread; ++s) {
        #pragma unroll
        for (int i = 0; i < 16; ++i) {
            x[i] = 4.0 * rand_u01_d(rng, inc);
        }
        unsigned int pm0 = 0u, pm1 = 0u;
        bw16_prep_coords(x, e_near, df_flip, pm0, pm1);

        double q0 = 1e300;
        double q1 = 1e300;

        // Exact 32-coset D8 x D8 split of L_bw = 2*D16 + RM(1,4) by g2 = (2, 0^7, -1, 1^7)
        for (int ci = 0; ci < 32; ++ci) {
            unsigned int m = (ci < 16) ? RM14_POS16[ci] : (RM14_POS16[ci - 16] ^ 0xFFFFu);
            unsigned int pbits = (pm1 & m) | (pm0 & (~m));

            // Lower half {0..7} (S8_bar)
            double sumB = 0.0, minB = 1e300;
            #pragma unroll
            for (int i = 0; i < 8; ++i) {
                int b = (m >> i) & 1u;
                sumB += e_near[b][i];
                double fi = df_flip[b][i];
                if (fi < minB) minB = fi;
            }
            int pB = __popc(pbits & 0x00FFu) & 1;
            double cB_even = (pB == 0) ? sumB : (sumB + minB);
            double cB_odd  = (pB == 1) ? sumB : (sumB + minB);

            // Upper half {8..15} (S8)
            double sumA = 0.0, minA = 1e300;
            #pragma unroll
            for (int i = 8; i < 16; ++i) {
                int b = (m >> i) & 1u;
                sumA += e_near[b][i];
                double fi = df_flip[b][i];
                if (fi < minA) minA = fi;
            }
            int pA = __popc(pbits >> 8) & 1;
            double cA_even = (pA == 0) ? sumA : (sumA + minA);
            double cA_odd  = (pA == 1) ? sumA : (sumA + minA);

            int c_par = ((m & 1u) + ((m >> 8) & 1u) + (__popc(m >> 8) >> 1)) & 1;
            double d2_p0 = cA_even + cB_even;
            double d2_p1 = cA_odd + cB_odd;
            if (c_par == 0) {
                if (d2_p0 < q0) q0 = d2_p0;
                if (d2_p1 < q1) q1 = d2_p1;
            } else {
                if (d2_p0 < q1) q1 = d2_p0;
                if (d2_p1 < q0) q0 = d2_p1;
            }
        }

        double qmin = (q0 < q1) ? q0 : q1;
        double delta = fabs(q1 - q0);
        loc_qmin += qmin;
        loc_qmin2 += qmin * qmin;

        for (int j = 0; j < num_s; ++j) {
            double h = s_sgrid[j];
            double h2 = h * h;
            double phi, dphi, d2phi;
            if (delta >= h2) {
                phi = h2 * (1.0 / 3.0);
                dphi = h * (2.0 / 3.0);
                d2phi = (2.0 / 3.0);
            } else {
                double inv_h2 = 1.0 / h2;
                double d_sq = delta * delta;
                phi = h2 * (1.0 / 12.0) + 0.5 * delta - 0.25 * d_sq * inv_h2;
                dphi = h * (1.0 / 6.0) + 0.5 * d_sq * inv_h2 / h;
                d2phi = (1.0 / 6.0) - 1.5 * d_sq * inv_h2 * inv_h2;
            }
            loc_phi[j] += phi;
            loc_phi2[j] += phi * phi;
            loc_phi_q[j] += phi * qmin;
            loc_dphi[j] += dphi;
            loc_dphi2[j] += dphi * dphi;
            loc_dphi_q[j] += dphi * qmin;
            loc_d2phi[j] += d2phi;
        }
    }

    atomicAdd(&s_gred[0], loc_qmin);
    atomicAdd(&s_gred[1], loc_qmin2);
    for (int j = 0; j < num_s; ++j) {
        double* dst = s_sred + j * 7;
        atomicAdd(&dst[0], loc_phi[j]);
        atomicAdd(&dst[1], loc_phi2[j]);
        atomicAdd(&dst[2], loc_phi_q[j]);
        atomicAdd(&dst[3], loc_dphi[j]);
        atomicAdd(&dst[4], loc_dphi2[j]);
        atomicAdd(&dst[5], loc_dphi_q[j]);
        atomicAdd(&dst[6], loc_d2phi[j]);
    }
    __syncthreads();

    if (tid == 0) {
        atomicAdd(&g_global_out[0], s_gred[0]);
        atomicAdd(&g_global_out[1], s_gred[1]);
        atomicAdd(&g_global_out[2], (double)((unsigned long long)blockDim.x * (unsigned long long)samples_per_thread));
    }
    for (int idx = tid; idx < num_s * 7; idx += blockDim.x) {
        atomicAdd(&g_s_stats_out[idx], s_sred[idx]);
    }
}

// Kernel 6: Exact Zero-Tree-Search Stratified-2D BW16-Subtracted Lambda_18*(s) Evaluator.
// Exact 32-coset D4^4 split of L_bw = 2*D16 + RM(1,4) paired with 4x4 stratified 2D A2* torus.
// Shared memory: (MAX_S + 2 + MAX_S * 3) doubles = 130 doubles.
extern "C" __global__ void lambda18_rb_bw16_fp64(
    int num_s,
    int samples_per_thread,
    unsigned long long base_seed,
    const double* __restrict__ g_s_grid,      // [num_s]
    double* __restrict__ g_global_out,        // [3]: sum_qmin, sum_qmin2, count
    double* __restrict__ g_s_stats_out        // [num_s, 3]: sum_phi, sum_phi2, sum_phi_qmin
) {
    extern __shared__ double smem[];
    double* s_s2grid = smem;                  // [MAX_S] stores s^2
    double* s_gred = s_s2grid + MAX_S;        // [2]
    double* s_sred = s_gred + 2;              // [MAX_S * 3]

    int tid = threadIdx.x;
    for (int idx = tid; idx < num_s; idx += blockDim.x) {
        double sv = g_s_grid[idx];
        s_s2grid[idx] = sv * sv;
    }
    for (int idx = tid; idx < 2; idx += blockDim.x) s_gred[idx] = 0.0;
    for (int idx = tid; idx < num_s * 3; idx += blockDim.x) s_sred[idx] = 0.0;
    __syncthreads();

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x517cc1b727220a95ULL));
    unsigned long long inc = (hash64(gid ^ 0x94d049bb133111ebULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_qmin = 0.0;
    double loc_qmin2 = 0.0;
    double loc_phi[MAX_S];
    double loc_phi2[MAX_S];
    double loc_phi_q[MAX_S];
    for (int j = 0; j < num_s; ++j) {
        loc_phi[j] = 0.0;
        loc_phi2[j] = 0.0;
        loc_phi_q[j] = 0.0;
    }

    double x[16];
    double e_near[2][16];
    double df_flip[2][16];

    for (int s = 0; s < samples_per_thread; ++s) {
        #pragma unroll
        for (int i = 0; i < 16; ++i) x[i] = 4.0 * rand_u01_d(rng, inc);
        double u2_0 = rand_u01_d(rng, inc);
        double u2_1 = rand_u01_d(rng, inc);

        unsigned int pm0 = 0u, pm1 = 0u;
        bw16_prep_coords(x, e_near, df_flip, pm0, pm1);

        double q16[4] = {1e300, 1e300, 1e300, 1e300};

        // Exact 32-coset D4^4 split by gA (out=4,in=8, cA=0xFF00) and gB (out=8,in=12, cB=0xF0F0)
        for (int ci = 0; ci < 32; ++ci) {
            unsigned int m = (ci < 16) ? RM14_POS16[ci] : (RM14_POS16[ci - 16] ^ 0xFFFFu);
            unsigned int pbits = (pm1 & m) | (pm0 & (~m));

            double ce[4], co[4];
            #pragma unroll
            for (int blk = 0; blk < 4; ++blk) {
                double sb = 0.0, mb = 1e300;
                int base = blk * 4;
                #pragma unroll
                for (int r = 0; r < 4; ++r) {
                    int idx = base + r;
                    int b = (m >> idx) & 1u;
                    sb += e_near[b][idx];
                    double fi = df_flip[b][idx];
                    if (fi < mb) mb = fi;
                }
                int pb = __popc((pbits >> base) & 0xFu) & 1;
                ce[blk] = (pb == 0) ? sb : (sb + mb);
                co[blk] = (pb == 1) ? sb : (sb + mb);
            }

            int c_pA = (((m >> 4) & 1u) + ((m >> 8) & 1u) + (__popc(m & 0xFF00u) >> 1)) & 1;
            int c_pB = (((m >> 8) & 1u) + ((m >> 12) & 1u) + (__popc(m & 0xF0F0u) >> 1)) & 1;

            // 8 valid (p0,p1,p2,p3) with p0^p1^p2^p3 == 0:
            #pragma unroll
            for (int p1 = 0; p1 < 2; ++p1) {
                double c1 = p1 ? co[1] : ce[1];
                #pragma unroll
                for (int p2 = 0; p2 < 2; ++p2) {
                    double c12 = c1 + (p2 ? co[2] : ce[2]);
                    #pragma unroll
                    for (int p3 = 0; p3 < 2; ++p3) {
                        int p0 = p1 ^ p2 ^ p3;
                        double cost = c12 + (p3 ? co[3] : ce[3]) + (p0 ? co[0] : ce[0]);
                        int pA = c_pA ^ p2 ^ p3;
                        int pB = c_pB ^ p1 ^ p3;
                        int slot = pA + (pB << 1);
                        if (cost < q16[slot]) q16[slot] = cost;
                    }
                }
            }
        }

        double qmin = fmin(fmin(q16[0], q16[1]), fmin(q16[2], q16[3]));
        double dq0 = q16[0] - qmin;
        double dq1 = q16[1] - qmin;
        double dq2 = q16[2] - qmin;
        double dq3 = q16[3] - qmin;
        loc_qmin += qmin;
        loc_qmin2 += qmin * qmin;

        double phi_acc[MAX_S];
        for (int j = 0; j < num_s; ++j) phi_acc[j] = 0.0;

        // 4x4 stratified random shift on exact 2D A2* torus [0, 2)^2
        for (int ia = 0; ia < 4; ++ia) {
            double t0 = 0.5 * (u2_0 + (double)ia);
            for (int ib = 0; ib < 4; ++ib) {
                double t1 = 0.5 * (u2_1 + (double)ib);
                double q2u[4];
                #pragma unroll
                for (int pB = 0; pB < 2; ++pB) {
                    double k1_0 = rint((t1 - (double)pB) * 0.5);
                    #pragma unroll
                    for (int pA = 0; pA < 2; ++pA) {
                        double k0_0 = rint((t0 - (double)pA) * 0.5);
                        double best2 = 1e300;
                        #pragma unroll
                        for (int dk0 = -1; dk0 <= 1; ++dk0) {
                            double dt0 = t0 - (2.0 * (k0_0 + (double)dk0) + (double)pA);
                            #pragma unroll
                            for (int dk1 = -1; dk1 <= 1; ++dk1) {
                                double dt1 = t1 - (2.0 * (k1_0 + (double)dk1) + (double)pB);
                                double d2 = (4.0 / 3.0) * (dt0 * dt0 - dt0 * dt1 + dt1 * dt1);
                                if (d2 < best2) best2 = d2;
                            }
                        }
                        q2u[pA + (pB << 1)] = best2;
                    }
                }
                for (int j = 0; j < num_s; ++j) {
                    double s2 = s_s2grid[j];
                    double v0 = fma(s2, q2u[0], dq0);
                    double v1 = fma(s2, q2u[1], dq1);
                    double v2 = fma(s2, q2u[2], dq2);
                    double v3 = fma(s2, q2u[3], dq3);
                    phi_acc[j] += fmin(fmin(v0, v1), fmin(v2, v3));
                }
            }
        }

        for (int j = 0; j < num_s; ++j) {
            double phi = phi_acc[j] * (1.0 / 16.0);
            loc_phi[j] += phi;
            loc_phi2[j] += phi * phi;
            loc_phi_q[j] += phi * qmin;
        }
    }

    atomicAdd(&s_gred[0], loc_qmin);
    atomicAdd(&s_gred[1], loc_qmin2);
    for (int j = 0; j < num_s; ++j) {
        double* dst = s_sred + j * 3;
        atomicAdd(&dst[0], loc_phi[j]);
        atomicAdd(&dst[1], loc_phi2[j]);
        atomicAdd(&dst[2], loc_phi_q[j]);
    }
    __syncthreads();

    if (tid == 0) {
        atomicAdd(&g_global_out[0], s_gred[0]);
        atomicAdd(&g_global_out[1], s_gred[1]);
        atomicAdd(&g_global_out[2], (double)((unsigned long long)blockDim.x * (unsigned long long)samples_per_thread));
    }
    for (int idx = tid; idx < num_s * 3; idx += blockDim.x) {
        atomicAdd(&g_s_stats_out[idx], s_sred[idx]);
    }
}

// Kernel 7: Exact Zero-Tree-Search Stratified-3D BW16-Subtracted Lambda_19*(s) Evaluator.
// Exact 32-coset D2^8 min-plus butterfly of L_bw = 2*D16 + RM(1,4) paired with 3x3x3 stratified
// orthogonal BCC (sqrt(2)*D3*) closed-form 12-rint 3D decoder and exact Danskin pathwise dphi/ds.
// Shared memory: (2 * MAX_S + 2 + MAX_S * 6) doubles = 258 doubles.
extern "C" __global__ void lambda19_rb_bw16_fp64(
    int num_s,
    int samples_per_thread,
    unsigned long long base_seed,
    const double* __restrict__ g_s_grid,      // [num_s]
    double* __restrict__ g_global_out,        // [3]: sum_qmin, sum_qmin2, count
    double* __restrict__ g_s_stats_out        // [num_s, 6]: phi, phi2, phi*qmin, dphi, dphi2, dphi*qmin
) {
    extern __shared__ double smem[];
    double* s_sgrid  = smem;                  // [MAX_S]
    double* s_s2grid = s_sgrid + MAX_S;       // [MAX_S]
    double* s_gred   = s_s2grid + MAX_S;      // [2]
    double* s_sred   = s_gred + 2;            // [MAX_S * 6]

    int tid = threadIdx.x;
    for (int idx = tid; idx < num_s; idx += blockDim.x) {
        double sv = g_s_grid[idx];
        s_sgrid[idx] = sv;
        s_s2grid[idx] = sv * sv;
    }
    for (int idx = tid; idx < 2; idx += blockDim.x) s_gred[idx] = 0.0;
    for (int idx = tid; idx < num_s * 6; idx += blockDim.x) s_sred[idx] = 0.0;
    __syncthreads();

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x517cc1b727220a95ULL));
    unsigned long long inc = (hash64(gid ^ 0x94d049bb133111ebULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_qmin = 0.0;
    double loc_qmin2 = 0.0;
    double loc_phi[MAX_S];
    double loc_phi2[MAX_S];
    double loc_phi_q[MAX_S];
    double loc_dphi[MAX_S];
    double loc_dphi2[MAX_S];
    double loc_dphi_q[MAX_S];
    for (int j = 0; j < num_s; ++j) {
        loc_phi[j] = 0.0;
        loc_phi2[j] = 0.0;
        loc_phi_q[j] = 0.0;
        loc_dphi[j] = 0.0;
        loc_dphi2[j] = 0.0;
        loc_dphi_q[j] = 0.0;
    }

    double x[16];
    double e_near[2][16];
    double df_flip[2][16];

    for (int s = 0; s < samples_per_thread; ++s) {
        #pragma unroll
        for (int i = 0; i < 16; ++i) x[i] = 4.0 * rand_u01_d(rng, inc);
        double r3_0 = rand_u01_d(rng, inc);
        double r3_1 = rand_u01_d(rng, inc);
        double r3_2 = rand_u01_d(rng, inc);

        unsigned int pm0 = 0u, pm1 = 0u;
        bw16_prep_coords(x, e_near, df_flip, pm0, pm1);

        double q16[8] = {1e300, 1e300, 1e300, 1e300, 1e300, 1e300, 1e300, 1e300};

        // Exact 32-coset D2^8 3-stage min-plus butterfly for (gA, gB, gC)
        for (int ci = 0; ci < 32; ++ci) {
            unsigned int m = (ci < 16) ? RM14_POS16[ci] : (RM14_POS16[ci - 16] ^ 0xFFFFu);
            unsigned int pbits = (pm1 & m) | (pm0 & (~m));

            double ce[8], co[8];
            #pragma unroll
            for (int k = 0; k < 8; ++k) {
                int i0 = 2 * k;
                int i1 = i0 + 1;
                int b0 = (m >> i0) & 1u;
                int b1 = (m >> i1) & 1u;
                double sb = e_near[b0][i0] + e_near[b1][i1];
                double mb = fmin(df_flip[b0][i0], df_flip[b1][i1]);
                unsigned int pk = ((pbits >> i0) ^ (pbits >> i1)) & 1u;
                ce[k] = (pk == 0u) ? sb : (sb + mb);
                co[k] = (pk == 1u) ? sb : (sb + mb);
            }

            // Stage 1: merge (2j, 2j+1) -> s1[j][p_sum][pC]
            double s1[4][2][2];
            #pragma unroll
            for (int j = 0; j < 4; ++j) {
                double a0 = ce[2 * j],     a1 = co[2 * j];
                double b0 = ce[2 * j + 1], b1 = co[2 * j + 1];
                s1[j][0][0] = a0 + b0;
                s1[j][0][1] = a1 + b1;
                s1[j][1][0] = a1 + b0;
                s1[j][1][1] = a0 + b1;
            }

            // Stage 2: merge (0, 1) -> h0[ps][pb][pc], (2, 3) -> h1[ps][pb][pc]
            double h0[2][2][2], h1[2][2][2];
            #pragma unroll
            for (int ps = 0; ps < 2; ++ps) {
                #pragma unroll
                for (int pb = 0; pb < 2; ++pb) {
                    int pu = ps ^ pb;
                    #pragma unroll
                    for (int pc = 0; pc < 2; ++pc) {
                        h0[ps][pb][pc] = fmin(s1[0][pu][0] + s1[1][pb][pc],
                                              s1[0][pu][1] + s1[1][pb][pc ^ 1]);
                        h1[ps][pb][pc] = fmin(s1[2][pu][0] + s1[3][pb][pc],
                                              s1[2][pu][1] + s1[3][pb][pc ^ 1]);
                    }
                }
            }

            int c_pA = ((m & 1u) + ((m >> 8) & 1u) + (__popc(m & 0xFF00u) >> 1)) & 1;
            int c_pB = ((m & 1u) + ((m >> 12) & 1u) + (__popc(m & 0xF0F0u) >> 1)) & 1;
            int c_pC = ((m & 1u) + ((m >> 6) & 1u) + (__popc(m & 0xCCCCu) >> 1)) & 1;

            // Stage 3: merge h0, h1 with p_sum0 == p_sum1 == pA_v
            #pragma unroll
            for (int pA_v = 0; pA_v < 2; ++pA_v) {
                #pragma unroll
                for (int pB_v = 0; pB_v < 2; ++pB_v) {
                    #pragma unroll
                    for (int pC_v = 0; pC_v < 2; ++pC_v) {
                        double c00 = h0[pA_v][0][0] + h1[pA_v][pB_v][pC_v];
                        double c01 = h0[pA_v][0][1] + h1[pA_v][pB_v][pC_v ^ 1];
                        double c10 = h0[pA_v][1][0] + h1[pA_v][pB_v ^ 1][pC_v];
                        double c11 = h0[pA_v][1][1] + h1[pA_v][pB_v ^ 1][pC_v ^ 1];
                        double best = fmin(fmin(c00, c01), fmin(c10, c11));
                        int slot = (pA_v ^ c_pA) + ((pB_v ^ c_pB) << 1) + ((pC_v ^ c_pC) << 2);
                        if (best < q16[slot]) q16[slot] = best;
                    }
                }
            }
        }

        double qmin = fmin(
            fmin(fmin(q16[0], q16[1]), fmin(q16[2], q16[3])),
            fmin(fmin(q16[4], q16[5]), fmin(q16[6], q16[7]))
        );
        double dq0 = q16[0] - qmin;
        double dq1 = q16[1] - qmin;
        double dq2 = q16[2] - qmin;
        double dq3 = q16[3] - qmin;
        double dq4 = q16[4] - qmin;
        double dq5 = q16[5] - qmin;
        double dq6 = q16[6] - qmin;
        double dq7 = q16[7] - qmin;
        loc_qmin += qmin;
        loc_qmin2 += qmin * qmin;

        // Precompute 1D residuals for 3x3x3 stratified orthogonal BCC on [0, 2)^3 (36 rints total)
        double d2_0[3][4], d2_1[3][4], d2_2[3][4];
        #pragma unroll
        for (int idx = 0; idx < 3; ++idx) {
            double u0 = (2.0 / 3.0) * (r3_0 + (double)idx);
            double u1 = (2.0 / 3.0) * (r3_1 + (double)idx);
            double u2 = (2.0 / 3.0) * (r3_2 + (double)idx);
            #pragma unroll
            for (int q = 0; q < 4; ++q) {
                double sh = 0.5 * (double)q;
                double w0 = u0 - sh; double r0 = w0 - 2.0 * rint(w0 * 0.5); d2_0[idx][q] = r0 * r0;
                double w1 = u1 - sh; double r1 = w1 - 2.0 * rint(w1 * 0.5); d2_1[idx][q] = r1 * r1;
                double w2 = u2 - sh; double r2 = w2 - 2.0 * rint(w2 * 0.5); d2_2[idx][q] = r2 * r2;
            }
        }

        double phi_acc[MAX_S];
        double q3_acc[MAX_S];
        for (int j = 0; j < num_s; ++j) {
            phi_acc[j] = 0.0;
            q3_acc[j] = 0.0;
        }

        // Exact 3x3x3 = 27-point stratification (gcd(3,2)=1 => zero (1,1,1)-aliasing redundancy!)
        for (int ia = 0; ia < 3; ++ia) {
            for (int ib = 0; ib < 3; ++ib) {
                for (int ic = 0; ic < 3; ++ic) {
                    double q3u[8];
                    q3u[0] = 2.0 * fmin(d2_0[ia][0] + d2_1[ib][0] + d2_2[ic][0],
                                        d2_0[ia][2] + d2_1[ib][2] + d2_2[ic][2]);
                    q3u[1] = 2.0 * fmin(d2_0[ia][1] + d2_1[ib][1] + d2_2[ic][1],
                                        d2_0[ia][3] + d2_1[ib][3] + d2_2[ic][3]);
                    q3u[2] = 2.0 * fmin(d2_0[ia][0] + d2_1[ib][2] + d2_2[ic][0],
                                        d2_0[ia][2] + d2_1[ib][0] + d2_2[ic][2]);
                    q3u[3] = 2.0 * fmin(d2_0[ia][1] + d2_1[ib][3] + d2_2[ic][1],
                                        d2_0[ia][3] + d2_1[ib][1] + d2_2[ic][3]);
                    q3u[4] = 2.0 * fmin(d2_0[ia][3] + d2_1[ib][1] + d2_2[ic][1],
                                        d2_0[ia][1] + d2_1[ib][3] + d2_2[ic][3]);
                    q3u[5] = 2.0 * fmin(d2_0[ia][0] + d2_1[ib][2] + d2_2[ic][2],
                                        d2_0[ia][2] + d2_1[ib][0] + d2_2[ic][0]);
                    q3u[6] = 2.0 * fmin(d2_0[ia][3] + d2_1[ib][3] + d2_2[ic][1],
                                        d2_0[ia][1] + d2_1[ib][1] + d2_2[ic][3]);
                    q3u[7] = 2.0 * fmin(d2_0[ia][0] + d2_1[ib][0] + d2_2[ic][2],
                                        d2_0[ia][2] + d2_1[ib][2] + d2_2[ic][0]);

                    for (int j = 0; j < num_s; ++j) {
                        double s2 = s_s2grid[j];
                        double bv = fma(s2, q3u[0], dq0); double bq = q3u[0];
                        double v1 = fma(s2, q3u[1], dq1); if (v1 < bv) { bv = v1; bq = q3u[1]; }
                        double v2 = fma(s2, q3u[2], dq2); if (v2 < bv) { bv = v2; bq = q3u[2]; }
                        double v3 = fma(s2, q3u[3], dq3); if (v3 < bv) { bv = v3; bq = q3u[3]; }
                        double v4 = fma(s2, q3u[4], dq4); if (v4 < bv) { bv = v4; bq = q3u[4]; }
                        double v5 = fma(s2, q3u[5], dq5); if (v5 < bv) { bv = v5; bq = q3u[5]; }
                        double v6 = fma(s2, q3u[6], dq6); if (v6 < bv) { bv = v6; bq = q3u[6]; }
                        double v7 = fma(s2, q3u[7], dq7); if (v7 < bv) { bv = v7; bq = q3u[7]; }
                        phi_acc[j] += bv;
                        q3_acc[j] += bq;
                    }
                }
            }
        }

        for (int j = 0; j < num_s; ++j) {
            double phi = phi_acc[j] * (1.0 / 27.0);
            double dphi = (2.0 * s_sgrid[j] * (1.0 / 27.0)) * q3_acc[j];
            loc_phi[j] += phi;
            loc_phi2[j] += phi * phi;
            loc_phi_q[j] += phi * qmin;
            loc_dphi[j] += dphi;
            loc_dphi2[j] += dphi * dphi;
            loc_dphi_q[j] += dphi * qmin;
        }
    }

    atomicAdd(&s_gred[0], loc_qmin);
    atomicAdd(&s_gred[1], loc_qmin2);
    for (int j = 0; j < num_s; ++j) {
        double* dst = s_sred + j * 6;
        atomicAdd(&dst[0], loc_phi[j]);
        atomicAdd(&dst[1], loc_phi2[j]);
        atomicAdd(&dst[2], loc_phi_q[j]);
        atomicAdd(&dst[3], loc_dphi[j]);
        atomicAdd(&dst[4], loc_dphi2[j]);
        atomicAdd(&dst[5], loc_dphi_q[j]);
    }
    __syncthreads();

    if (tid == 0) {
        atomicAdd(&g_global_out[0], s_gred[0]);
        atomicAdd(&g_global_out[1], s_gred[1]);
        atomicAdd(&g_global_out[2], (double)((unsigned long long)blockDim.x * (unsigned long long)samples_per_thread));
    }
    for (int idx = tid; idx < num_s * 6; idx += blockDim.x) {
        atomicAdd(&g_s_stats_out[idx], s_sred[idx]);
    }
}
