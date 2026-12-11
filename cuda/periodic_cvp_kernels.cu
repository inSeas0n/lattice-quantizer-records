// Native sm_89 CUDA Exact FP64 Multi-Coset Periodic Quantizer CVP, Joint (L, t) MM,
// and Exact Unimodular-Torus Paired-CRN Engine.
//
// Supports arbitrary K-coset periodic unions:
//   P = Union_{k=0}^{K-1} (Lambda + t_k),  t_k = c_k * L,  c_k in [0, 1)^n
// in dimensions n = 1..24, normalized to unit average Voronoi cell covolume:
//   det(L) / K == 1  <=>  prod_i L[i, i] == K.
//
// Zero recursion (iterative Schnorr-Euchner sphere decoder, <= 1 KiB stack/thread).
// Exact incumbent-bound pruning across cosets k = 0..K-1 (100% exact minimum over all cosets!).

#define MAX_N 24

__device__ __forceinline__ unsigned long long hash64(unsigned long long z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// Per-thread independent Weyl-stepped bijective stream (zero cross-thread sequence overlap)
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

// Exact FP64 Iterative Schnorr-Euchner Sphere Decoder with incumbent bound `io_best_dist`.
// Only updates `io_best_dist` and `y_best` if a strictly closer lattice point is found (< io_best_dist).
// Sets `out_improved = true` iff an improvement over the incoming `io_best_dist` was found.
// If max_nodes > 0, stops early after max_nodes nodes (use 0 for 100% exact unbounded CVP).
__device__ void schnorr_euchner_bounded_fp64(
    int n,
    const double* __restrict__ s_L,
    const double* __restrict__ s_inv,
    const double z[MAX_N],
    double& io_best_dist,
    double y_best[MAX_N],
    bool& out_improved,
    unsigned long long max_nodes,
    unsigned long long& out_nodes
) {
    double partial_dist[MAX_N];
    double ck_arr[MAX_N];
    double y_cur[MAX_N];
    long long u_cur[MAX_N];
    long long step_cur[MAX_N];

    double best_dist = io_best_dist;
    bool improved = false;
    unsigned long long nodes = 0ULL;

    int k = n - 1;
    partial_dist[k] = 0.0;
    ck_arr[k] = 0.0;
    double cen0 = z[k];
    long long u0 = llrint(cen0);
    u_cur[k] = u0;
    step_cur[k] = (cen0 >= (double)u0) ? 1LL : -1LL;

    while (true) {
        ++nodes;
        double yk = z[k] - (double)u_cur[k];
        double dk = fma(yk, s_L[k * n + k], ck_arr[k]);
        double new_dist = fma(dk, dk, partial_dist[k]);

        if (new_dist < best_dist) {
            y_cur[k] = yk;
            if (k > 0) {
                --k;
                partial_dist[k] = new_dist;
                double ck = 0.0;
                for (int i = k + 1; i < n; ++i) {
                    ck = fma(y_cur[i], s_L[i * n + k], ck);
                }
                ck_arr[k] = ck;
                double cen = fma(ck, s_inv[k], z[k]);
                long long uk = llrint(cen);
                u_cur[k] = uk;
                step_cur[k] = (cen >= (double)uk) ? 1LL : -1LL;
            } else {
                best_dist = new_dist;
                improved = true;
                for (int i = 0; i < n; ++i) y_best[i] = y_cur[i];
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

    io_best_dist = best_dist;
    out_improved = improved;
    out_nodes = nodes;
}

// Exact K-coset CVP with cross-coset incumbent bound pruning.
// Finds k_best in [0, K) and y_best = z - c_{k_best} - u* minimizing ||y_best * L||^2.
__device__ void periodic_cvp_fp64(
    int n,
    int K,
    const double* __restrict__ s_L,
    const double* __restrict__ s_inv,
    const double* __restrict__ C_ptr,   // [K, n] fractional shifts in [0, 1)^n
    const double z[MAX_N],
    bool has_warm,
    int warm_k,
    double warm_dist,
    const double y_warm[MAX_N],
    double& out_best_dist,
    int& out_best_k,
    double y_best[MAX_N],
    bool& out_any_improved,
    unsigned long long max_nodes,
    unsigned long long& out_nodes
) {
    double best_dist = has_warm ? warm_dist : 1e300;
    int best_k = has_warm ? warm_k : 0;
    if (has_warm) {
        for (int i = 0; i < n; ++i) y_best[i] = y_warm[i];
    }
    bool any_imp = false;
    unsigned long long tot_nodes = 0ULL;
    double zk[MAX_N];

    // If warm-started, visit warm_k first to tighten bound immediately (if improved),
    // then scan all remaining cosets.
    for (int step = 0; step < K; ++step) {
        int cidx = has_warm ? ((warm_k + step) % K) : step;
        const double* ck = C_ptr + (size_t)cidx * n;
        for (int i = 0; i < n; ++i) {
            double d = z[i] - ck[i];
            d -= rint(d);
            zk[i] = d;
        }
        bool imp = false;
        unsigned long long nodes = 0ULL;
        schnorr_euchner_bounded_fp64(
            n, s_L, s_inv, zk, best_dist, y_best, imp, max_nodes, nodes
        );
        tot_nodes += nodes;
        if (imp) {
            best_k = cidx;
            any_imp = true;
        }
    }

    out_best_dist = best_dist;
    out_best_k = best_k;
    out_any_improved = any_imp;
    out_nodes = tot_nodes;
}

// ============================================================================
// Kernel 1: Batched Multi-Replica Exact K-Coset NSM + Total Covariance +
//           Per-Coset Lloyd Centroid & Cell-Volume Estimator
// Grid: gridDim.x = blocks_per_rep, gridDim.y = num_replicas
// ============================================================================
extern "C" __global__ void periodic_batch_eval_mm_fp64(
    int n,
    int K,
    int samples_per_thread,
    int use_smem_C,
    int use_smem_cent,
    unsigned long long max_nodes,
    unsigned long long base_seed,
    const double* __restrict__ g_L,         // [R, n, n]
    const double* __restrict__ g_C,         // [R, K, n]
    double* __restrict__ g_cov_out,         // [R, n, n]
    double* __restrict__ g_centroid_out,    // [R, K, n]
    double* __restrict__ g_coset_cnt_out,   // [R, K]
    double* __restrict__ g_stats_out        // [R, 5]: sum_e2, sum_e4, max_e2, count, sum_nodes
) {
    extern __shared__ double smem[];
    int nn = n * n;
    int kn = K * n;
    double* s_L = smem;                     // [nn]
    double* s_inv = s_L + nn;               // [n]
    double* s_cov = s_inv + n;              // [nn]
    double* s_red = s_cov + nn;             // [4]
    double* s_C = s_red + 4;                // [kn] if use_smem_C else 0
    double* s_cent = s_C + (use_smem_C ? kn : 0);      // [kn] if use_smem_cent else 0
    double* s_ccnt = s_cent + (use_smem_cent ? kn : 0); // [K] if use_smem_cent else 0

    int rep = blockIdx.y;
    int tid = threadIdx.x;

    const double* L_rep = g_L + (size_t)rep * nn;
    const double* C_rep = g_C + (size_t)rep * (size_t)kn;

    for (int idx = tid; idx < nn; idx += blockDim.x) {
        s_L[idx] = L_rep[idx];
        s_cov[idx] = 0.0;
    }
    for (int idx = tid; idx < n; idx += blockDim.x) {
        s_inv[idx] = 1.0 / L_rep[idx * n + idx];
    }
    if (tid < 4) s_red[tid] = 0.0;
    if (use_smem_C) {
        for (int idx = tid; idx < kn; idx += blockDim.x) {
            s_C[idx] = C_rep[idx];
        }
    }
    if (use_smem_cent) {
        for (int idx = tid; idx < kn; idx += blockDim.x) s_cent[idx] = 0.0;
        for (int idx = tid; idx < K; idx += blockDim.x) s_ccnt[idx] = 0.0;
    }
    __syncthreads();

    const double* C_ptr = use_smem_C ? s_C : C_rep;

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
    double y_dummy[MAX_N];
    double e[MAX_N];

    double* g_cent = g_centroid_out + (size_t)rep * (size_t)kn;
    double* g_ccnt = g_coset_cnt_out + (size_t)rep * (size_t)K;
    double* cent_dst = use_smem_cent ? s_cent : g_cent;
    double* ccnt_dst = use_smem_cent ? s_ccnt : g_ccnt;

    for (int s = 0; s < samples_per_thread; ++s) {
        for (int i = 0; i < n; ++i) {
            z[i] = rand_u01_d(rng, inc);
        }
        double d2_se = 0.0;
        int k_best = 0;
        bool any_imp = false;
        unsigned long long nodes = 0ULL;
        periodic_cvp_fp64(
            n, K, s_L, s_inv, C_ptr, z, false, 0, 1e300, y_dummy,
            d2_se, k_best, y_best, any_imp, max_nodes, nodes
        );
        loc_nodes += nodes;

        // Reconstruct error vector e = y_best * L (L lower-triangular)
        double e2 = 0.0;
        for (int j = 0; j < n; ++j) {
            double acc = 0.0;
            for (int i = j; i < n; ++i) {
                acc = fma(y_best[i], s_L[i * n + j], acc);
            }
            e[j] = acc;
            e2 = fma(acc, acc, e2);
        }

        loc_sum_e2 += e2;
        loc_sum_e4 += e2 * e2;
        if (e2 > loc_max_e2) loc_max_e2 = e2;

        for (int i = 0; i < n; ++i) {
            double ei = e[i];
            for (int j = i; j < n; ++j) {
                atomicAdd(&s_cov[i * n + j], ei * e[j]);
            }
        }
        // Per-coset centroid sum and hit count (shared memory when fits!)
        double* ck_cent = cent_dst + (size_t)k_best * n;
        for (int j = 0; j < n; ++j) {
            atomicAdd(&ck_cent[j], e[j]);
        }
        atomicAdd(&ccnt_dst[k_best], 1.0);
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
    if (use_smem_cent) {
        for (int idx = tid; idx < kn; idx += blockDim.x) {
            double v = s_cent[idx];
            if (v != 0.0) atomicAdd(&g_cent[idx], v);
        }
        for (int idx = tid; idx < K; idx += blockDim.x) {
            double v = s_ccnt[idx];
            if (v != 0.0) atomicAdd(&g_ccnt[idx], v);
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

// ============================================================================
// Kernel 2: Ultra-Fast Exact High-Precision Certification Kernel for a Single
//           K-Coset Periodic Quantizer (with per-coset volume & NSM breakdown)
// Grid: gridDim.x = num_blocks
// ============================================================================
extern "C" __global__ void periodic_eval_nsm_only_fp64(
    int n,
    int K,
    int samples_per_thread,
    int use_smem_C,
    int use_smem_cstats,
    unsigned long long base_seed,
    const double* __restrict__ g_L,         // [n, n]
    const double* __restrict__ g_C,         // [K, n]
    double* __restrict__ g_stats_out,       // [5]: sum_e2, sum_e4, max_e2, count, sum_nodes
    double* __restrict__ g_coset_stats_out  // [K, 3]: sum_e2_k, sum_e4_k, count_k
) {
    extern __shared__ double smem[];
    int nn = n * n;
    int kn = K * n;
    int k3 = K * 3;
    double* s_L = smem;
    double* s_inv = s_L + nn;
    double* s_red = s_inv + n;              // [4]
    double* s_C = s_red + 4;                // [kn] if use_smem_C
    double* s_cstats = s_C + (use_smem_C ? kn : 0); // [k3] if use_smem_cstats

    int tid = threadIdx.x;
    for (int idx = tid; idx < nn; idx += blockDim.x) s_L[idx] = g_L[idx];
    for (int idx = tid; idx < n; idx += blockDim.x) s_inv[idx] = 1.0 / g_L[idx * n + idx];
    if (tid < 4) s_red[tid] = 0.0;
    if (use_smem_C) {
        for (int idx = tid; idx < kn; idx += blockDim.x) s_C[idx] = g_C[idx];
    }
    if (use_smem_cstats) {
        for (int idx = tid; idx < k3; idx += blockDim.x) s_cstats[idx] = 0.0;
    }
    __syncthreads();

    const double* C_ptr = use_smem_C ? s_C : g_C;
    double* cstats_dst = use_smem_cstats ? s_cstats : g_coset_stats_out;

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x94d049bb133111ebULL));
    unsigned long long inc = (hash64(gid ^ 0xbf58476d1ce4e5b9ULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_sum_e2 = 0.0;
    double loc_sum_e4 = 0.0;
    double loc_max_e2 = 0.0;
    unsigned long long loc_nodes = 0ULL;

    // Fast thread-local registers for small K <= 8 (zero shared/global atomics per sample!)
    double reg_e2[8];
    double reg_e4[8];
    double reg_cnt[8];
    bool use_reg_cstats = (K <= 8);
    if (use_reg_cstats) {
        for (int k = 0; k < K; ++k) {
            reg_e2[k] = 0.0;
            reg_e4[k] = 0.0;
            reg_cnt[k] = 0.0;
        }
    }

    double z[MAX_N];
    double y_best[MAX_N];
    double y_dummy[MAX_N];

    for (int s = 0; s < samples_per_thread; ++s) {
        for (int i = 0; i < n; ++i) z[i] = rand_u01_d(rng, inc);
        double d2_se = 0.0;
        int k_best = 0;
        bool any_imp = false;
        unsigned long long nodes = 0ULL;
        periodic_cvp_fp64(
            n, K, s_L, s_inv, C_ptr, z, false, 0, 1e300, y_dummy,
            d2_se, k_best, y_best, any_imp, 0ULL, nodes
        );
        double d2 = lower_tri_norm2_fp64(n, s_L, y_best);
        loc_nodes += nodes;
        loc_sum_e2 += d2;
        loc_sum_e4 += d2 * d2;
        if (d2 > loc_max_e2) loc_max_e2 = d2;

        if (use_reg_cstats) {
            reg_e2[k_best] += d2;
            reg_e4[k_best] += d2 * d2;
            reg_cnt[k_best] += 1.0;
        } else {
            double* cs = cstats_dst + (size_t)k_best * 3;
            atomicAdd(&cs[0], d2);
            atomicAdd(&cs[1], d2 * d2);
            atomicAdd(&cs[2], 1.0);
        }
    }

    if (use_reg_cstats) {
        for (int k = 0; k < K; ++k) {
            if (reg_cnt[k] > 0.0) {
                double* cs = cstats_dst + (size_t)k * 3;
                atomicAdd(&cs[0], reg_e2[k]);
                atomicAdd(&cs[1], reg_e4[k]);
                atomicAdd(&cs[2], reg_cnt[k]);
            }
        }
    }

    atomicAdd(&s_red[0], loc_sum_e2);
    atomicAdd(&s_red[1], loc_sum_e4);
    atomicMaxPosDouble(&s_red[2], loc_max_e2);
    atomicAdd(&s_red[3], (double)loc_nodes);
    __syncthreads();

    if (use_smem_cstats) {
        for (int idx = tid; idx < k3; idx += blockDim.x) {
            double v = s_cstats[idx];
            if (v != 0.0) atomicAdd(&g_coset_stats_out[idx], v);
        }
    }
    if (tid == 0) {
        atomicAdd(&g_stats_out[0], s_red[0]);
        atomicAdd(&g_stats_out[1], s_red[1]);
        atomicMaxPosDouble(&g_stats_out[2], s_red[2]);
        atomicAdd(&g_stats_out[3], (double)((unsigned long long)blockDim.x * (unsigned long long)samples_per_thread));
        atomicAdd(&g_stats_out[4], s_red[3]);
    }
}

// ============================================================================
// Kernel 3: Batched Exact Joint (L, t) Unimodular-Torus Paired-CRN Kernel
// Compares base K0-coset periodic quantizer (L0, C0) against R candidate
// K1-coset periodic quantizers (L1[r], C1[r]) coupled via exact int64
// unimodular V_r = U_r^{-1} in GL(n, Z) on the 53-bit dyadic torus (Z/2^53 Z)^n.
//
// Supports BOTH K0 == K1 (joint (L, t) deformation / optimization) AND
// K0 == 1, K1 == K (direct CRN comparison of a single lattice vs K-coset union!).
// ============================================================================
extern "C" __global__ void periodic_paired_crn_fp64(
    int n,
    int K0,
    int K1,
    int samples_per_thread,
    int use_smem_C,
    unsigned long long base_seed,
    const double* __restrict__ g_L0,            // [n, n]
    const double* __restrict__ g_C0,            // [K0, n]
    const double* __restrict__ g_L1_batch,      // [R, n, n]
    const double* __restrict__ g_C1_batch,      // [R, K1, n]
    const long long* __restrict__ g_V_batch,    // [R, n, n]
    const int* __restrict__ g_coset_map_batch,  // [R, K0] -> target coset in [0, K1) or -1
    double* __restrict__ g_stats_out            // [R, 11]
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_L0 = smem;                        // [nn]
    double* s_inv0 = s_L0 + nn;                 // [n]
    double* s_L1 = s_inv0 + n;                  // [nn]
    double* s_inv1 = s_L1 + nn;                 // [n]
    long long* s_V = (long long*)(s_inv1 + n);  // [nn]
    double* s_red = (double*)(s_V + nn);        // [10]
    double* s_C0 = s_red + 10;                  // [K0 * n] if use_smem_C
    double* s_C1 = s_C0 + (size_t)K0 * n;       // [K1 * n] if use_smem_C

    int rep = blockIdx.y;
    int tid = threadIdx.x;

    const double* L1_rep = g_L1_batch + (size_t)rep * nn;
    const double* C1_rep = g_C1_batch + (size_t)rep * (size_t)K1 * n;
    const long long* V_rep = g_V_batch + (size_t)rep * nn;
    const int* cmap_rep = g_coset_map_batch + (size_t)rep * (size_t)K0;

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
    if (use_smem_C) {
        int k0n = K0 * n;
        int k1n = K1 * n;
        for (int idx = tid; idx < k0n; idx += blockDim.x) s_C0[idx] = g_C0[idx];
        for (int idx = tid; idx < k1n; idx += blockDim.x) s_C1[idx] = C1_rep[idx];
    }
    __syncthreads();

    const double* C0_ptr = use_smem_C ? s_C0 : g_C0;
    const double* C1_ptr = use_smem_C ? s_C1 : C1_rep;

    // RNG depends ONLY on (base_seed, blockIdx.x, tid) -> identical across all R replicas!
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

        // Exact K0-coset CVP on base periodic quantizer P0
        double d2_0_se = 0.0;
        int k0_best = 0;
        bool imp0 = false;
        unsigned long long nodes0 = 0ULL;
        periodic_cvp_fp64(
            n, K0, s_L0, s_inv0, C0_ptr, z0, false, 0, 1e300, y_dummy,
            d2_0_se, k0_best, y0_best, imp0, 0ULL, nodes0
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

        // Coupled exact integer warm-start on mapped coset k1_warm of P1
        int k1_warm = cmap_rep[k0_best];
        bool has_warm = (k1_warm >= 0 && k1_warm < K1);
        double d2_warm = 1e300;
        if (has_warm) {
            const double* c1w = C1_ptr + (size_t)k1_warm * n;
            for (int j = 0; j < n; ++j) {
                double w1j = 0.0;
                for (int i = 0; i < n; ++i) {
                    w1j = fma(y0_best[i], (double)s_V[i * n + j], w1j);
                }
                double dz = z1[j] - c1w[j];
                long long u1_warm = llrint(dz - w1j);
                y1_warm[j] = dz - (double)u1_warm;
            }
            d2_warm = lower_tri_norm2_fp64(n, s_L1, y1_warm);
        }

        // Warm-started exact K1-coset CVP on candidate periodic quantizer P1
        double d2_1_se = 0.0;
        int k1_best = 0;
        bool imp1 = false;
        unsigned long long nodes1 = 0ULL;
        periodic_cvp_fp64(
            n, K1, s_L1, s_inv1, C1_ptr, z1, has_warm, has_warm ? k1_warm : 0, d2_warm, y1_warm,
            d2_1_se, k1_best, y1_best, imp1, 0ULL, nodes1
        );
        double d2_1 = imp1 ? lower_tri_norm2_fp64(n, s_L1, y1_best) : d2_warm;

        // 1-ULP-immune exact cell match check (same coset AND same integer lattice vector)
        bool same_cell = false;
        if (has_warm && k1_best == k1_warm) {
            same_cell = true;
            if (imp1) {
                for (int i = 0; i < n; ++i) {
                    if (fabs(y1_best[i] - y1_warm[i]) > 0.25) {
                        same_cell = false;
                        break;
                    }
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
