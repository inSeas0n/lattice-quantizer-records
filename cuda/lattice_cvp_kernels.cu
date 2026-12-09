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

// Batched multi-replica exact CVP NSM + covariance matrix estimator.
// Grid: gridDim.x = blocks_per_replica, gridDim.y = num_replicas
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
    for (int idx = tid; idx < 4; idx += blockDim.x) {
        s_red[idx] = 0.0;
    }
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
        (void)schnorr_euchner_cvp_fp64(n, s_L, s_inv, z, y_best, max_nodes, nodes);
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

// Fast exact NSM-only evaluation kernel (skips covariance matrix atomics for high-precision certification).
// Uses stride-loop guards on s_L, s_inv, and s_red so any blockDim.x >= 1 is strictly safe.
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
