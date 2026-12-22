// Native sm_89 CUDA Exact FP64 Multi-Coset Periodic Quantizer CVP, Joint (L, t) MM,
// Exact Unimodular-Torus Paired-CRN, and Exact Zero-Tree-Search 16-Point FWHT Decoders
// for Nordstrom-Robinson NR16 (5-orbit AGL(4,2) stratified + antithetic) & Generalized
// Rostock Multi-Layer NR17 (exact analytical 1D periodic parabolic-envelope integral).
//
// Optimizations (v2):
//   * Fixes shared-memory zeroing loops for arbitrary threads_per_block >= 1.
//   * Pre-transposed, diagonal-normalized stride-1 s_H[k*n + i] = L[i,k] / L[k,k] & s_diag2[k].
//   * 32-bit int u_cur/step_cur (halves local stack spills).
//   * Exact Two-Pass Babai Pre-Seeding + Nearest-Coset-First ordering inside periodic_cvp_fp64
//     (zero approximation; dramatically cuts tree nodes on K >= 2 periodic codebooks).
//   * Exact branchless 16-point FWHT kernels `nr16_fwht_exact_fp64` & `nr17_multilayer_fwht_fp64`.

#define MAX_N 24
#define MAX_LAYERS 8
#define MAX_SCALES 16

__device__ __forceinline__ unsigned long long hash64(unsigned long long z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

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

// Reconstruct exact ||y * L||^2 using stride-1 s_H and s_diag.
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

// Exact FP64 Iterative Schnorr-Euchner Sphere Decoder with incumbent bound `io_best_dist`.
__device__ void schnorr_euchner_bounded_fp64(
    int n,
    const double* __restrict__ s_H,
    const double* __restrict__ s_diag2,
    const double z[MAX_N],
    double& io_best_dist,
    double y_best[MAX_N],
    bool& out_improved,
    unsigned long long max_nodes,
    unsigned long long& out_nodes
) {
    double partial_dist[MAX_N];
    double center[MAX_N];
    double y_cur[MAX_N];
    int u_cur[MAX_N];
    int step_cur[MAX_N];

    double best_dist = io_best_dist;
    bool improved = false;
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
                improved = true;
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

    io_best_dist = best_dist;
    out_improved = improved;
    out_nodes = nodes;
}

// Exact K-coset CVP with Two-Pass Babai Pre-Seeding + Nearest-Coset-First + Incumbent Pruning.
__device__ void periodic_cvp_fp64(
    int n,
    int K,
    const double* __restrict__ s_H,
    const double* __restrict__ s_diag2,
    const double* __restrict__ C_ptr,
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
    int start_k = has_warm ? warm_k : 0;
    if (has_warm) {
        for (int i = 0; i < n; ++i) y_best[i] = y_warm[i];
    }
    bool any_imp = false;
    unsigned long long tot_nodes = 0ULL;
    double zk[MAX_N];

    // Pass 1 (exact, O(K*n^2) with early exit): tighten incumbent via best Babai leaf across all K cosets.
    if (!has_warm && K > 1) {
        double best_b = 1e300;
        int best_bk = 0;
        double y_tmp[MAX_N];
        for (int cidx = 0; cidx < K; ++cidx) {
            const double* ck = C_ptr + (size_t)cidx * n;
            double bd2 = 0.0;
            bool aborted = false;
            for (int k = n - 1; k >= 0; --k) {
                double d = z[k] - ck[k];
                d -= rint(d);
                double cen = d;
                const double* hk = s_H + k * n;
                for (int i = k + 1; i < n; ++i) {
                    cen = fma(y_tmp[i], hk[i], cen);
                }
                double uk = rint(cen);
                double diff = cen - uk;
                bd2 = fma(diff * diff, s_diag2[k], bd2);
                if (bd2 >= best_b) {
                    aborted = true;
                    break;
                }
                y_tmp[k] = d - uk;
            }
            if (!aborted && bd2 < best_b) {
                best_b = bd2;
                best_bk = cidx;
                for (int i = 0; i < n; ++i) y_best[i] = y_tmp[i];
            }
        }
        // 1-ULP-safe upper bound backed by the exact valid coset+lattice point y_best!
        best_dist = best_b * (1.0 + 1e-12);
        best_k = best_bk;
        start_k = best_bk;
    }

    // Pass 2: Exact Schnorr-Euchner across all K cosets starting from start_k.
    for (int step = 0; step < K; ++step) {
        int cidx = (start_k + step);
        if (cidx >= K) cidx -= K;
        const double* ck = C_ptr + (size_t)cidx * n;
        for (int i = 0; i < n; ++i) {
            double d = z[i] - ck[i];
            d -= rint(d);
            zk[i] = d;
        }
        bool imp = false;
        unsigned long long nodes = 0ULL;
        schnorr_euchner_bounded_fp64(
            n, s_H, s_diag2, zk, best_dist, y_best, imp, max_nodes, nodes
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
// Kernel 1: Batched Multi-Replica Exact K-Coset NSM + Covariance + Centroids
// Shared memory base: (2*nn + 2*n + 4) + optional C + optional cent/ccnt
// ============================================================================
extern "C" __global__ void periodic_batch_eval_mm_fp64(
    int n,
    int K,
    int samples_per_thread,
    int use_smem_C,
    int use_smem_cent,
    unsigned long long max_nodes,
    unsigned long long base_seed,
    const double* __restrict__ g_L,
    const double* __restrict__ g_C,
    double* __restrict__ g_cov_out,
    double* __restrict__ g_centroid_out,
    double* __restrict__ g_coset_cnt_out,
    double* __restrict__ g_stats_out
) {
    extern __shared__ double smem[];
    int nn = n * n;
    int kn = K * n;
    double* s_H = smem;
    double* s_diag = s_H + nn;
    double* s_diag2 = s_diag + n;
    double* s_cov = s_diag2 + n;
    double* s_red = s_cov + nn;
    double* s_C = s_red + 4;
    double* s_cent = s_C + (use_smem_C ? kn : 0);
    double* s_ccnt = s_cent + (use_smem_cent ? kn : 0);

    int rep = blockIdx.y;
    int tid = threadIdx.x;

    const double* L_rep = g_L + (size_t)rep * nn;
    const double* C_rep = g_C + (size_t)rep * (size_t)kn;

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
    if (use_smem_C) {
        for (int idx = tid; idx < kn; idx += blockDim.x) s_C[idx] = C_rep[idx];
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
        for (int i = 0; i < n; ++i) z[i] = rand_u01_d(rng, inc);
        double d2_se = 0.0;
        int k_best = 0;
        bool any_imp = false;
        unsigned long long nodes = 0ULL;
        periodic_cvp_fp64(
            n, K, s_H, s_diag2, C_ptr, z, false, 0, 1e300, y_dummy,
            d2_se, k_best, y_best, any_imp, max_nodes, nodes
        );
        loc_nodes += nodes;

        double e2 = 0.0;
        for (int j = 0; j < n; ++j) {
            double acc = y_best[j];
            const double* hj = s_H + j * n;
            for (int i = j + 1; i < n; ++i) {
                acc = fma(y_best[i], hj[i], acc);
            }
            double ej = acc * s_diag[j];
            e[j] = ej;
            e2 = fma(ej, ej, e2);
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
        double* ck_cent = cent_dst + (size_t)k_best * n;
        for (int j = 0; j < n; ++j) atomicAdd(&ck_cent[j], e[j]);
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
// Kernel 2: Ultra-Fast Exact High-Precision Periodic NSM Certification Kernel
// Shared memory base: (nn + 2*n + 4) + optional C + optional cstats
// ============================================================================
extern "C" __global__ void periodic_eval_nsm_only_fp64(
    int n,
    int K,
    int samples_per_thread,
    int use_smem_C,
    int use_smem_cstats,
    unsigned long long base_seed,
    const double* __restrict__ g_L,
    const double* __restrict__ g_C,
    double* __restrict__ g_stats_out,
    double* __restrict__ g_coset_stats_out
) {
    extern __shared__ double smem[];
    int nn = n * n;
    int kn = K * n;
    int k3 = K * 3;
    double* s_H = smem;
    double* s_diag = s_H + nn;
    double* s_diag2 = s_diag + n;
    double* s_red = s_diag2 + n;
    double* s_C = s_red + 4;
    double* s_cstats = s_C + (use_smem_C ? kn : 0);

    int tid = threadIdx.x;
    for (int idx = tid; idx < n; idx += blockDim.x) {
        double d = g_L[idx * n + idx];
        s_diag[idx] = d;
        s_diag2[idx] = d * d;
    }
    for (int idx = tid; idx < nn; idx += blockDim.x) {
        int k = idx / n;
        int i = idx % n;
        s_H[idx] = (i > k) ? (g_L[i * n + k] / g_L[k * n + k]) : 0.0;
    }
    for (int idx = tid; idx < 4; idx += blockDim.x) s_red[idx] = 0.0;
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
            n, K, s_H, s_diag2, C_ptr, z, false, 0, 1e300, y_dummy,
            d2_se, k_best, y_best, any_imp, 0ULL, nodes
        );
        double d2 = lower_tri_norm2_H_fp64(n, s_H, s_diag, y_best);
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
// Shared memory base: (3*nn + 4*n + 10) + optional C0 + C1
// ============================================================================
extern "C" __global__ void periodic_paired_crn_fp64(
    int n,
    int K0,
    int K1,
    int samples_per_thread,
    int use_smem_C,
    unsigned long long base_seed,
    const double* __restrict__ g_L0,
    const double* __restrict__ g_C0,
    const double* __restrict__ g_L1_batch,
    const double* __restrict__ g_C1_batch,
    const long long* __restrict__ g_V_batch,
    const int* __restrict__ g_coset_map_batch,
    double* __restrict__ g_stats_out
) {
    extern __shared__ double smem[];
    int nn = n * n;
    double* s_H0 = smem;
    double* s_diag0 = s_H0 + nn;
    double* s_diag20 = s_diag0 + n;
    double* s_H1 = s_diag20 + n;
    double* s_diag1 = s_H1 + nn;
    double* s_diag21 = s_diag1 + n;
    long long* s_V = (long long*)(s_diag21 + n);
    double* s_red = (double*)(s_V + nn);
    double* s_C0 = s_red + 10;
    double* s_C1 = s_C0 + (size_t)K0 * n;

    int rep = blockIdx.y;
    int tid = threadIdx.x;

    const double* L1_rep = g_L1_batch + (size_t)rep * nn;
    const double* C1_rep = g_C1_batch + (size_t)rep * (size_t)K1 * n;
    const long long* V_rep = g_V_batch + (size_t)rep * nn;
    const int* cmap_rep = g_coset_map_batch + (size_t)rep * (size_t)K0;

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
    if (use_smem_C) {
        int k0n = K0 * n;
        int k1n = K1 * n;
        for (int idx = tid; idx < k0n; idx += blockDim.x) s_C0[idx] = g_C0[idx];
        for (int idx = tid; idx < k1n; idx += blockDim.x) s_C1[idx] = C1_rep[idx];
    }
    __syncthreads();

    const double* C0_ptr = use_smem_C ? s_C0 : g_C0;
    const double* C1_ptr = use_smem_C ? s_C1 : C1_rep;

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

        double d2_0_se = 0.0;
        int k0_best = 0;
        bool imp0 = false;
        unsigned long long nodes0 = 0ULL;
        periodic_cvp_fp64(
            n, K0, s_H0, s_diag20, C0_ptr, z0, false, 0, 1e300, y_dummy,
            d2_0_se, k0_best, y0_best, imp0, 0ULL, nodes0
        );
        double d2_0 = lower_tri_norm2_H_fp64(n, s_H0, s_diag0, y0_best);

        for (int j = 0; j < n; ++j) {
            unsigned long long acc = 0ULL;
            for (int i = 0; i < n; ++i) {
                acc += r0[i] * (unsigned long long)s_V[i * n + j];
            }
            z1[j] = (double)(acc & MASK53) * INV_2P53;
        }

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
            d2_warm = lower_tri_norm2_H_fp64(n, s_H1, s_diag1, y1_warm);
        }

        double d2_1_se = 0.0;
        int k1_best = 0;
        bool imp1 = false;
        unsigned long long nodes1 = 0ULL;
        periodic_cvp_fp64(
            n, K1, s_H1, s_diag21, C1_ptr, z1, has_warm, has_warm ? k1_warm : 0, d2_warm, y1_warm,
            d2_1_se, k1_best, y1_best, imp1, 0ULL, nodes1
        );
        double d2_1 = imp1 ? lower_tri_norm2_H_fp64(n, s_H1, s_diag1, y1_best) : d2_warm;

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

// ============================================================================
// Exact Zero-Tree-Search 16-Point Fast Walsh-Hadamard Transform (FWHT) Decoders
// for Nordstrom-Robinson NR16 and Generalized Multi-Layer NR17!
// ============================================================================

// Verified 8 coset representatives of N_16 / RM(1,4) in canonical FWHT coordinate order.
__device__ __constant__ unsigned int NR16_REPS_FWHT[8] = {
    0x0000u, 0x06acu, 0x28e4u, 0xa6c0u,
    0x48b8u, 0xeeb4u, 0xa09cu, 0x8e18u
};

// Exact min_{c in N_16 ^ trans_mask} sum_{(b_mask ^ c)_i == 1} u[i] via 8 x 16-pt FWHT.
__device__ __forceinline__ double nr16_min_weight_fwht(
    const double u[16],
    double sum_u,
    unsigned int b_xor_trans
) {
    double best_dot = -1e300;
    #pragma unroll
    for (int r = 0; r < 8; ++r) {
        unsigned int flip = b_xor_trans ^ NR16_REPS_FWHT[r];
        double a[16];
        #pragma unroll
        for (int i = 0; i < 16; ++i) {
            a[i] = ((flip >> i) & 1u) ? -u[i] : u[i];
        }
        // Stage 1 (stride 1)
        #pragma unroll
        for (int i = 0; i < 16; i += 2) {
            double x0 = a[i], x1 = a[i + 1];
            a[i] = x0 + x1; a[i + 1] = x0 - x1;
        }
        // Stage 2 (stride 2)
        #pragma unroll
        for (int i = 0; i < 16; i += 4) {
            double x0 = a[i], x1 = a[i + 2]; a[i] = x0 + x1; a[i + 2] = x0 - x1;
            double y0 = a[i + 1], y1 = a[i + 3]; a[i + 1] = y0 + y1; a[i + 3] = y0 - y1;
        }
        // Stage 3 (stride 4)
        #pragma unroll
        for (int i = 0; i < 16; i += 8) {
            #pragma unroll
            for (int j = 0; j < 4; ++j) {
                double x0 = a[i + j], x1 = a[i + j + 4];
                a[i + j] = x0 + x1; a[i + j + 4] = x0 - x1;
            }
        }
        // Stage 4 (stride 8) + max |.|
        #pragma unroll
        for (int j = 0; j < 8; ++j) {
            double x0 = a[j], x1 = a[j + 8];
            double p = fabs(x0 + x1);
            double q = fabs(x0 - x1);
            if (p > best_dot) best_dot = p;
            if (q > best_dot) best_dot = q;
        }
    }
    return 0.5 * (sum_u - best_dot);
}

// Kernel 4: Exact 5-Orbit AGL(4,2) Stratified + Antithetic FWHT Evaluator for NR16!
// Grid: gridDim.x = blocks_per_orbit, gridDim.y = 4 (orbits 1..4: masks 0x0001, 0x0003, 0x0007, 0x000f).
// Each thread evaluates `pairs_per_thread` antithetic pairs (u, 1-u) -> exact unbiased orbit mean & SE.
// g_orb_stats[4, 3]: [sum_avg, sum_avg2, pair_count].
extern "C" __global__ void nr16_fwht_exact_fp64(
    int pairs_per_thread,
    unsigned long long base_seed,
    double* __restrict__ g_orb_stats
) {
    __shared__ double s_red[2];
    const unsigned int ORB_MASKS[4] = {0x0001u, 0x0003u, 0x0007u, 0x000fu};

    int orb = blockIdx.y;
    int tid = threadIdx.x;
    for (int idx = tid; idx < 2; idx += blockDim.x) s_red[idx] = 0.0;
    __syncthreads();

    unsigned int b_mask = ORB_MASKS[orb];
    unsigned long long gid = ((unsigned long long)orb * (unsigned long long)gridDim.x + (unsigned long long)blockIdx.x)
                             * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x517cc1b727220a95ULL));
    unsigned long long inc = (hash64(gid ^ 0x94d049bb133111ebULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_sum = 0.0;
    double loc_sum2 = 0.0;
    double u[16], ua[16];

    for (int p = 0; p < pairs_per_thread; ++p) {
        double su = 0.0;
        #pragma unroll
        for (int i = 0; i < 16; ++i) {
            double vi = rand_u01_d(rng, inc);
            u[i] = vi;
            ua[i] = 1.0 - vi;
            su += vi;
        }
        double f1 = nr16_min_weight_fwht(u, su, b_mask);
        double f2 = nr16_min_weight_fwht(ua, 16.0 - su, b_mask);
        double avg = 0.5 * (f1 + f2);
        loc_sum += avg;
        loc_sum2 += avg * avg;
    }

    atomicAdd(&s_red[0], loc_sum);
    atomicAdd(&s_red[1], loc_sum2);
    __syncthreads();

    if (tid == 0) {
        double* dst = g_orb_stats + (size_t)orb * 3;
        atomicAdd(&dst[0], s_red[0]);
        atomicAdd(&dst[1], s_red[1]);
        atomicAdd(&dst[2], (double)((unsigned long long)blockDim.x * (unsigned long long)pairs_per_thread));
    }
}

// Exact analytical 1D periodic parabolic lower-envelope integral:
//   (1 / P) * int_0^P min_{0 <= j < M} (q[j] + dist_P(z, a[j])^2) dz
// Assumes 0 <= a[0] < a[1] < ... < a[M-1] < P and M <= MAX_LAYERS (8).
__device__ double exact_periodic_parabola_mean_fp64(
    int M,
    const double q[MAX_LAYERS],
    const double a[MAX_LAYERS],
    double P
) {
    // 3*M <= 24 unrolled parabolas already sorted by position x!
    double vx[3 * MAX_LAYERS];
    double vq[3 * MAX_LAYERS];
    double zb[3 * MAX_LAYERS + 1];

    int n_pts = 3 * M;
    int top = 0;
    for (int idx = 0; idx < n_pts; ++idx) {
        int blk = idx / M;
        int j = idx - blk * M;
        double x = a[j] + (double)(blk - 1) * P;
        double qj = q[j];
        if (top == 0) {
            vx[0] = x;
            vq[0] = qj;
            zb[0] = -1e300;
            top = 1;
        } else {
            while (true) {
                double x0 = vx[top - 1];
                double q0 = vq[top - 1];
                double s_cross = ((qj + x * x) - (q0 + x0 * x0)) / (2.0 * (x - x0));
                if (s_cross <= zb[top - 1]) {
                    --top;
                } else {
                    vx[top] = x;
                    vq[top] = qj;
                    zb[top] = s_cross;
                    ++top;
                    break;
                }
            }
        }
    }
    zb[top] = 1e300;

    double total = 0.0;
    for (int k = 0; k < top; ++k) {
        double L = (zb[k] > 0.0) ? zb[k] : 0.0;
        double R = (zb[k + 1] < P) ? zb[k + 1] : P;
        if (R > L) {
            double xk = vx[k];
            double dr = R - xk;
            double dl = L - xk;
            total += vq[k] * (R - L) + (dr * dr * dr - dl * dl * dl) * (1.0 / 3.0);
        }
    }
    return total / P;
}

// Kernel 5: Exact FWHT + Exact 1D Analytical Integration + Antithetic + Base-d2 RB
// for Generalized Rostock M-Layer NR17 Stackings (2 <= M <= 8, up to 16 vertical scales simultaneously!).
// g_scale_stats[num_scales, 3]: [sum_G, sum_G2, pair_count].
extern "C" __global__ void nr17_multilayer_fwht_fp64(
    int M,
    int num_scales,
    int pairs_per_thread,
    double base_period,
    unsigned long long base_seed,
    const unsigned int* __restrict__ g_layer_trans,  // [M] FWHT-ordered translate bitmasks
    const double* __restrict__ g_offsets,            // [M] sorted 0 <= a_0 < ... < a_{M-1} < base_period
    const double* __restrict__ g_scales,             // [num_scales] vertical scale multipliers alpha
    double* __restrict__ g_scale_stats               // [num_scales, 3]
) {
    __shared__ unsigned int s_trans[MAX_LAYERS];
    __shared__ double s_offs[MAX_LAYERS];
    __shared__ double s_scales[MAX_SCALES];
    __shared__ double s_red[MAX_SCALES * 2];

    int tid = threadIdx.x;
    for (int idx = tid; idx < M; idx += blockDim.x) {
        s_trans[idx] = g_layer_trans[idx];
        s_offs[idx] = g_offsets[idx];
    }
    for (int idx = tid; idx < num_scales; idx += blockDim.x) s_scales[idx] = g_scales[idx];
    for (int idx = tid; idx < num_scales * 2; idx += blockDim.x) s_red[idx] = 0.0;
    __syncthreads();

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)tid;
    unsigned long long rng = hash64(base_seed ^ hash64(gid + 0x517cc1b727220a95ULL));
    unsigned long long inc = (hash64(gid ^ 0x94d049bb133111ebULL ^ (base_seed * 0x9e3779b97f4a7c15ULL)) | 1ULL);

    double loc_sum[MAX_SCALES];
    double loc_sum2[MAX_SCALES];
    double inv_norm[MAX_SCALES];
    for (int sc = 0; sc < num_scales; ++sc) {
        loc_sum[sc] = 0.0;
        loc_sum2[sc] = 0.0;
        // Unit-covolume 17D normalization: each layer has 16D density 1, average spacing = (alpha * base_period) / M
        double avg_h = (s_scales[sc] * base_period) / (double)M;
        inv_norm[sc] = 1.0 / (17.0 * pow(avg_h, 2.0 / 17.0));
    }

    double u[16], ua[16];
    double q1[MAX_LAYERS], q2[MAX_LAYERS];
    double a_sc[MAX_LAYERS];

    for (int p = 0; p < pairs_per_thread; ++p) {
        rng += inc;
        unsigned int b_mask = (unsigned int)(hash64(rng) & 0xFFFFULL);
        double su = 0.0;
        #pragma unroll
        for (int i = 0; i < 16; ++i) {
            double vi = rand_u01_d(rng, inc);
            u[i] = vi;
            ua[i] = 1.0 - vi;
            su += vi;
        }
        double sua = 16.0 - su;
        for (int j = 0; j < M; ++j) {
            unsigned int bt = b_mask ^ s_trans[j];
            q1[j] = 0.5 * nr16_min_weight_fwht(u, su, bt);
            q2[j] = 0.5 * nr16_min_weight_fwht(ua, sua, bt);
        }

        for (int sc = 0; sc < num_scales; ++sc) {
            double alpha = s_scales[sc];
            double P_sc = alpha * base_period;
            for (int j = 0; j < M; ++j) a_sc[j] = alpha * s_offs[j];
            double m1 = exact_periodic_parabola_mean_fp64(M, q1, a_sc, P_sc);
            double m2 = exact_periodic_parabola_mean_fp64(M, q2, a_sc, P_sc);
            // Exact base_d2 Rao-Blackwellization: E[0.5 * base_d2] = 2/3 identically!
            double g_pair = ((2.0 / 3.0) + 0.5 * (m1 + m2)) * inv_norm[sc];
            loc_sum[sc] += g_pair;
            loc_sum2[sc] += g_pair * g_pair;
        }
    }

    for (int sc = 0; sc < num_scales; ++sc) {
        atomicAdd(&s_red[sc * 2 + 0], loc_sum[sc]);
        atomicAdd(&s_red[sc * 2 + 1], loc_sum2[sc]);
    }
    __syncthreads();

    if (tid == 0) {
        double cnt = (double)((unsigned long long)blockDim.x * (unsigned long long)pairs_per_thread);
        for (int sc = 0; sc < num_scales; ++sc) {
            double* dst = g_scale_stats + (size_t)sc * 3;
            atomicAdd(&dst[0], s_red[sc * 2 + 0]);
            atomicAdd(&dst[1], s_red[sc * 2 + 1]);
            atomicAdd(&dst[2], cnt);
        }
    }
}
