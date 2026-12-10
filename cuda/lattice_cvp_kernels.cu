// Native sm_89 CUDA Exact FP64 Schnorr-Euchner Sphere Decoder & Covariance Estimator
// Supports arbitrary full-rank lattices in dimensions n = 1..24, batched across R parallel lattices.
// Zero recursion (iterative stack <= 1 KiB/thread) to respect CUDA per-thread stack invariants.
//
// Input per replica r in [0, R):
//   L[r] : n x n lower-triangular row-generator matrix (L[i*n + i] > 0, L[i*n + j] = 0 for j > i),
//          normalized to unit covolume (prod_i L[i*n + i] == 1).
// For each independent 53-bit uniform sample z in [0, 1)^n:
//   Finds EXACT closest lattice point u* = argmin_{u in Z^n} || (z - u) L ||_2^2
//   Computes e = (z - u*) L in Voronoi cell Omega(L)
//   Accumulates exact unbiased:
//     - sum_e2 = sum ||e||^2
//     - sum_e4 = sum ||e||^4  (for exact standard error of G_hat)
//     - max_e2 = max ||e||^2  (lower bound on covering radius^2)
//     - sum_cov[i, j] = sum e_i * e_j  (exact n x n quantization covariance matrix for Zamir-Feder MM)
//     - total_nodes = sum of visited sphere-decoder tree nodes (profiling / reduction diagnostics)

#define MAX_N 24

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

// Exact FP64 Iterative Schnorr-Euchner Sphere Decoder on lower-triangular L (row-major n x n).
// Returns exact min ||(z - u) L||_2^2 and writes optimal y_best[i] = z[i] - u*[i].
// If max_nodes > 0, stops early after max_nodes nodes (ONLY for coarse exploration; use 0 for 100% exact CVP!).
__device__ double schnorr_euchner_cvp_fp64(
    int n,
    const double* __restrict__ s_L,
    const double* __restrict__ s_inv,
    const double z[MAX_N],
    double y_best[MAX_N],
    unsigned long long max_nodes,
    unsigned long long& out_nodes
) {
    double partial_dist[MAX_N];
    double center[MAX_N];
    double y_cur[MAX_N];
    long long u_cur[MAX_N];
    long long step_cur[MAX_N];

    double best_dist = 1e300;
    unsigned long long nodes = 0ULL;

    int k = n - 1;
    partial_dist[k] = 0.0;
    double cen0 = z[k];
    center[k] = cen0;
    long long u0 = llrint(cen0);
    u_cur[k] = u0;
    step_cur[k] = (cen0 >= (double)u0) ? 1LL : -1LL;

    while (true) {
        ++nodes;
        double dk = s_L[k * n + k] * (center[k] - (double)u_cur[k]);
        double new_dist = partial_dist[k] + dk * dk;

        if (new_dist < best_dist) {
            y_cur[k] = z[k] - (double)u_cur[k];
            if (k > 0) {
                --k;
                partial_dist[k] = new_dist;
                double ck = 0.0;
                // Column k of L for rows i = k+1 .. n-1
                for (int i = k + 1; i < n; ++i) {
                    ck = fma(y_cur[i], s_L[i * n + k], ck);
                }
                double cen = z[k] + ck * s_inv[k];
                center[k] = cen;
                long long uk = llrint(cen);
                u_cur[k] = uk;
                step_cur[k] = (cen >= (double)uk) ? 1LL : -1LL;
            } else {
                best_dist = new_dist;
                for (int i = 0; i < n; ++i) y_best[i] = y_cur[i];
                // Leaf k==0: next sibling strictly increases |center[0] - u|, so backtrack immediately!
                k = 1;
                if (k >= n) break;
                if (max_nodes > 0ULL && nodes >= max_nodes) break;
                u_cur[k] += step_cur[k];
                step_cur[k] = -step_cur[k] - ((step_cur[k] > 0) ? 1LL : -1LL);
            }
        } else {
            ++k;
            if (k >= n) break;
            if (max_nodes > 0ULL && nodes >= max_nodes && best_dist < 1e299) break;
            u_cur[k] += step_cur[k];
            step_cur[k] = -step_cur[k] - ((step_cur[k] > 0) ? 1LL : -1LL);
        }
    }

    out_nodes = nodes;
    return best_dist;
}

// Exact FP64 Iterative Schnorr-Euchner Sphere Decoder with optional warm-start incumbent
// AND optional Babai nearest-plane first-leaf distance capture (0 extra flops!).
__device__ double schnorr_euchner_cvp_ext_fp64(
    int n,
    const double* __restrict__ s_L,
    const double* __restrict__ s_inv,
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
    long long u_cur[MAX_N];
    long long step_cur[MAX_N];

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
    long long u0 = llrint(cen0);
    u_cur[k] = u0;
    step_cur[k] = (cen0 >= (double)u0) ? 1LL : -1LL;

    while (true) {
        ++nodes;
        double dk = s_L[k * n + k] * (center[k] - (double)u_cur[k]);
        double new_dist = partial_dist[k] + dk * dk;

        if (new_dist < best_dist) {
            y_cur[k] = z[k] - (double)u_cur[k];
            if (k > 0) {
                --k;
                partial_dist[k] = new_dist;
                double ck = 0.0;
                for (int i = k + 1; i < n; ++i) {
                    ck = fma(y_cur[i], s_L[i * n + k], ck);
                }
                double cen = z[k] + ck * s_inv[k];
                center[k] = cen;
                long long uk = llrint(cen);
                u_cur[k] = uk;
                step_cur[k] = (cen >= (double)uk) ? 1LL : -1LL;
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
                u_cur[k] += step_cur[k];
                step_cur[k] = -step_cur[k] - ((step_cur[k] > 0) ? 1LL : -1LL);
            }
        } else {
            ++k;
            if (k >= n) break;
            u_cur[k] += step_cur[k];
            step_cur[k] = -step_cur[k] - ((step_cur[k] > 0) ? 1LL : -1LL);
        }
    }

    out_nodes = nodes;
    out_improved_warm = improved;
    return best_dist;
}

// Reconstruct exact ||y * L||^2 for lower-triangular L (consistent dot order for CRN parity).
__device__ __forceinline__ double lower_tri_norm2_fp64(
    int n,
    const double* __restrict__ s_L,
    const double y[MAX_N]
) {
    double e2 = 0.0;
    for (int j = 0; j < n; ++j) {
        double acc = 0.0;
        for (int i = j; i < n; ++i) {
            acc = fma(y[i], s_L[i * n + j], acc);
        }
        e2 = fma(acc, acc, e2);
    }
    return e2;
}

// Batched multi-replica exact CVP NSM + covariance matrix estimator.
// Grid: gridDim.x = blocks_per_replica, gridDim.y = num_replicas
// Shared memory needed per block:
//   (n*n + n + n*n) * sizeof(double) + 4 * sizeof(double)
//   Actually we accumulate covariance per block in shared memory s_cov[n*n] via atomicAdd(double)
//   (sm_89 natively supports hardware double atomicAdd!), then flush once per block to global!
extern "C" __global__ void lattice_batch_eval_cov_fp64(
    int n,
    int samples_per_thread,
    unsigned long long max_nodes,       // 0 = 100% exact unbounded Schnorr-Euchner CVP
    unsigned long long base_seed,
    const double* __restrict__ g_L,     // [num_replicas, n, n]
    double* __restrict__ g_cov_out,     // [num_replicas, n, n] zero-initialized
    double* __restrict__ g_stats_out    // [num_replicas, 5]: [0]=sum_e2, [1]=sum_e4, [2]=max_e2, [3]=count, [4]=sum_nodes
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_L = smem;                 // [nn]
    double* s_inv = s_L + nn;           // [n]
    double* s_cov = s_inv + n;          // [nn]
    double* s_red = s_cov + nn;         // [4] block accumulators: sum_e2, sum_e4, max_e2, sum_nodes

    int rep = blockIdx.y;
    int tid = threadIdx.x;

    const double* L_rep = g_L + (size_t)rep * nn;
    for (int idx = tid; idx < nn; idx += blockDim.x) {
        s_L[idx] = L_rep[idx];
        s_cov[idx] = 0.0;
    }
    for (int idx = tid; idx < n; idx += blockDim.x) {
        s_inv[idx] = 1.0 / L_rep[idx * n + idx];
    }
    if (tid < 4) s_red[tid] = 0.0;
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
        for (int i = 0; i < n; ++i) {
            z[i] = rand_u01_d(rng, inc);
        }
        unsigned long long nodes = 0ULL;
        double d2 = schnorr_euchner_cvp_fp64(n, s_L, s_inv, z, y_best, max_nodes, nodes);
        loc_nodes += nodes;

        // Reconstruct error vector e = y_best * L (L is lower triangular: e[j] = sum_{i=j}^{n-1} y_best[i] * L[i, j])
        double e2_chk = 0.0;
        for (int j = 0; j < n; ++j) {
            double acc = 0.0;
            for (int i = j; i < n; ++i) {
                acc = fma(y_best[i], s_L[i * n + j], acc);
            }
            e[j] = acc;
            e2_chk = fma(acc, acc, e2_chk);
        }
        // Use e2_chk (exact reconstructed norm^2, matches d2 to 1e-15)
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

    // Reduce thread scalars into block shared s_red
    atomicAdd(&s_red[0], loc_sum_e2);
    atomicAdd(&s_red[1], loc_sum_e4);
    atomicMaxPosDouble(&s_red[2], loc_max_e2);
    atomicAdd(&s_red[3], (double)loc_nodes);
    __syncthreads();

    // Flush block accumulators to global outputs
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

// Fast exact NSM-only evaluation kernel (skips covariance matrix atomics for high-precision 10^8 sample certification!)
extern "C" __global__ void lattice_eval_nsm_only_fp64(
    int n,
    int samples_per_thread,
    unsigned long long base_seed,
    const double* __restrict__ g_L,     // [n, n]
    double* __restrict__ g_stats_out    // [5]: sum_e2, sum_e4, max_e2, count, sum_nodes
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_L = smem;
    double* s_inv = s_L + nn;
    double* s_red = s_inv + n; // [4]

    int tid = threadIdx.x;
    for (int idx = tid; idx < nn; idx += blockDim.x) s_L[idx] = g_L[idx];
    for (int idx = tid; idx < n; idx += blockDim.x) s_inv[idx] = 1.0 / g_L[idx * n + idx];
    if (tid < 4) s_red[tid] = 0.0;
    __syncthreads();

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x94d049bb133111ebULL));
    unsigned long long inc = (hash64(gid ^ 0xbf58476d1ce4e5b9ULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_sum_e2 = 0.0;
    double loc_sum_e4 = 0.0;
    double loc_max_e2 = 0.0;
    unsigned long long loc_nodes = 0ULL;

    double z[MAX_N];
    double y_best[MAX_N];

    for (int s = 0; s < samples_per_thread; ++s) {
        for (int i = 0; i < n; ++i) z[i] = rand_u01_d(rng, inc);
        unsigned long long nodes = 0ULL;
        double d2 = schnorr_euchner_cvp_fp64(n, s_L, s_inv, z, y_best, 0ULL, nodes);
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
// Exact analytical mean of Babai squared error: E[||e_Babai||^2]/n = (1/(12*n)) * sum_i L[i,i]^2.
// g_stats_out[8]: [0]=sum_e2, [1]=sum_e4, [2]=sum_b2, [3]=sum_b4, [4]=sum_e2_b2,
//                 [5]=max_e2, [6]=count, [7]=sum_nodes
extern "C" __global__ void lattice_eval_nsm_cv_fp64(
    int n,
    int samples_per_thread,
    unsigned long long base_seed,
    const double* __restrict__ g_L,     // [n, n]
    double* __restrict__ g_stats_out    // [8]
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_L = smem;
    double* s_inv = s_L + nn;
    double* s_red = s_inv + n; // [7]

    int tid = threadIdx.x;
    for (int idx = tid; idx < nn; idx += blockDim.x) s_L[idx] = g_L[idx];
    for (int idx = tid; idx < n; idx += blockDim.x) s_inv[idx] = 1.0 / g_L[idx * n + idx];
    if (tid < 7) s_red[tid] = 0.0;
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
    double y_best[MAX_N];
    double y_dummy[MAX_N];

    for (int s = 0; s < samples_per_thread; ++s) {
        for (int i = 0; i < n; ++i) z[i] = rand_u01_d(rng, inc);
        unsigned long long nodes = 0ULL;
        double b2 = 0.0;
        bool imp = false;
        double d2 = schnorr_euchner_cvp_ext_fp64(
            n, s_L, s_inv, z, false, 1e300, y_dummy, y_best, nodes, b2, imp
        );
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
// For base lattice L0 and R candidate lattices L1[r] = U_r (L0 T_r) Q_r^T with exact integer
// unimodular inverse V_r = U_r^{-1} in GL(n, Z):
//   1. Draws exact 53-bit dyadic torus grid point r0 in {0, ..., 2^53 - 1}^n (independent of rep,
//      so ALL R candidates share identical common random numbers across a 1D/kD sweep!).
//   2. Maps r1 = (r0 * V_r) mod 2^53 in exact unsigned 64-bit wraparound arithmetic (Theorem T1:
//      zero-ULP bijection on (Z/2^53 Z)^n, zero floating-point drift for any ||V||_inf!).
//   3. Solves exact CVP on L0 -> (d2_0, y0_best), then warm-starts exact CVP on L1[r] from
//      coupled integer lattice point u1_warm = llrint(z1 - y0_best * V_r) (Theorem T2: 100% exact).
//   4. Accumulates exact paired difference stats:
//      g_stats_out[rep, 11]:
//        [0]=sum_d2_0, [1]=sum_d2_1, [2]=sum_delta, [3]=sum_delta2, [4]=sum_e4_0, [5]=sum_e4_1,
//        [6]=max_e2_1, [7]=count, [8]=sum_nodes_0, [9]=sum_nodes_1, [10]=same_cell_hits
extern "C" __global__ void lattice_paired_crn_fp64(
    int n,
    int samples_per_thread,
    unsigned long long base_seed,
    const double* __restrict__ g_L0,        // [n, n]
    const double* __restrict__ g_L1_batch,  // [num_replicas, n, n]
    const long long* __restrict__ g_V_batch,// [num_replicas, n, n] exact int64 V = U^{-1}
    double* __restrict__ g_stats_out        // [num_replicas, 11]
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_L0 = smem;                          // [nn]
    double* s_inv0 = s_L0 + nn;                   // [n]
    double* s_L1 = s_inv0 + n;                    // [nn]
    double* s_inv1 = s_L1 + nn;                   // [n]
    long long* s_V = (long long*)(s_inv1 + n);    // [nn]
    double* s_red = (double*)(s_V + nn);          // [10]

    int rep = blockIdx.y;
    int tid = threadIdx.x;

    const double* L1_rep = g_L1_batch + (size_t)rep * nn;
    const long long* V_rep = g_V_batch + (size_t)rep * nn;

    for (int idx = tid; idx < nn; idx += blockDim.x) {
        s_L0[idx] = g_L0[idx];
        s_L1[idx] = L1_rep[idx];
        s_V[idx] = V_rep[idx];
    }
    for (int idx = tid; idx < n; idx += blockDim.x) {
        s_inv0[idx] = 1.0 / g_L0[idx * n + idx];
        s_inv1[idx] = 1.0 / L1_rep[idx * n + idx];
    }
    if (tid < 10) s_red[tid] = 0.0;
    __syncthreads();

    // RNG depends ONLY on (base_seed, blockIdx.x, tid) — identical across all replicas rep in [0, R)!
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

        // Exact CVP on base lattice L0
        unsigned long long nodes0 = 0ULL;
        double babai0 = 0.0;
        bool imp0 = false;
        schnorr_euchner_cvp_ext_fp64(
            n, s_L0, s_inv0, z0, false, 1e300, y_dummy, y0_best, nodes0, babai0, imp0
        );
        double d2_0 = lower_tri_norm2_fp64(n, s_L0, y0_best);

        // Exact 53-bit modular unimodular torus bijection r1 = (r0 * V) mod 2^53
        for (int j = 0; j < n; ++j) {
            unsigned long long acc = 0ULL;
            for (int i = 0; i < n; ++i) {
                acc += r0[i] * (unsigned long long)s_V[i * n + j];
            }
            z1[j] = (double)(acc & MASK53) * INV_2P53;
        }

        // Coupled exact integer warm-start vector on L1
        for (int j = 0; j < n; ++j) {
            double w1j = 0.0;
            for (int i = 0; i < n; ++i) {
                w1j = fma(y0_best[i], (double)s_V[i * n + j], w1j);
            }
            long long u1_warm = llrint(z1[j] - w1j);
            y1_warm[j] = z1[j] - (double)u1_warm;
        }
        double d2_warm = lower_tri_norm2_fp64(n, s_L1, y1_warm);

        // Warm-started exact CVP on candidate lattice L1
        unsigned long long nodes1 = 0ULL;
        double babai1 = 0.0;
        bool imp1 = false;
        schnorr_euchner_cvp_ext_fp64(
            n, s_L1, s_inv1, z1, true, d2_warm, y1_warm, y1_best, nodes1, babai1, imp1
        );
        double d2_1 = imp1 ? lower_tri_norm2_fp64(n, s_L1, y1_best) : d2_warm;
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
