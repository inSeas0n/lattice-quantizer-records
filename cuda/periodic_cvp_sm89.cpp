// Native C++20 Host Driver & Shared DLL (`periodic_cvp_sm89.dll`) for Exact FP64 GPU
// Multi-Coset Periodic Quantizer CVP, Joint (L, t) Zamir-Feder-Lloyd MM, Paired-CRN,
// and Exact Zero-Tree-Search FWHT Decoders for NR16 & Generalized Multi-Layer NR17.
//
// Exports:
//   int pcvp_init(const char* cu_path);
//   void pcvp_shutdown();
//   int pcvp_batch_mm_fp64(...);
//   int pcvp_eval_nsm_fp64(...);
//   int pcvp_paired_crn_fp64(...);
//   int pcvp_nr16_fwht_fp64(...);
//   int pcvp_nr17_fwht_fp64(...);
//   int pcvp_nr17_paired_crn_fp64(...);
//   int pcvp_constC_32d_viterbi_fp64(...);
//   int pcvp_constC_32d_eval_points_fp64(...);
//   int pcvp_constC_64d_viterbi_fp64(...);
//   int pcvp_constC_64d_eval_points_fp64(...);

#define NOMINMAX
#include <windows.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <mutex>
#include <sstream>
#include <string>
#include <vector>

namespace {

using CUdevice = int;
using CUcontext = void*;
using CUmodule = void*;
using CUfunction = void*;
using CUstream = void*;
using CUevent = void*;
using CUdeviceptr = uint64_t;
using nvrtcProgram = void*;

struct PeriodicCudaRuntime {
    std::mutex mu;
    bool initialized = false;
    int ref_count = 0;
    HMODULE h_builtins = nullptr;
    HMODULE h_nvrtc = nullptr;
    HMODULE h_cuda = nullptr;
    CUdevice dev = 0;
    CUcontext ctx = nullptr;
    CUmodule mod = nullptr;
    CUfunction fn_batch_mm = nullptr;
    CUfunction fn_nsm_only = nullptr;
    CUfunction fn_paired_crn = nullptr;
    CUfunction fn_nr16_fwht = nullptr;
    CUfunction fn_nr17_fwht = nullptr;
    CUfunction fn_nr17_crn = nullptr;
    CUfunction fn_c32_viterbi = nullptr;
    CUfunction fn_c32_points = nullptr;
    CUfunction fn_c64_viterbi = nullptr;
    CUfunction fn_c64_points = nullptr;

    int (*nvrtcCreateProgram)(nvrtcProgram*, const char*, const char*, int, const char* const*, const char* const*) = nullptr;
    int (*nvrtcCompileProgram)(nvrtcProgram, int, const char* const*) = nullptr;
    int (*nvrtcGetProgramLogSize)(nvrtcProgram, size_t*) = nullptr;
    int (*nvrtcGetProgramLog)(nvrtcProgram, char*) = nullptr;
    int (*nvrtcGetCUBINSize)(nvrtcProgram, size_t*) = nullptr;
    int (*nvrtcGetCUBIN)(nvrtcProgram, char*) = nullptr;
    int (*nvrtcDestroyProgram)(nvrtcProgram*) = nullptr;

    int (*cuInit)(unsigned int) = nullptr;
    int (*cuDeviceGet)(CUdevice*, int) = nullptr;
    int (*cuCtxCreate_v2)(CUcontext*, unsigned int, CUdevice) = nullptr;
    int (*cuCtxDestroy_v2)(CUcontext) = nullptr;
    int (*cuCtxSetCurrent)(CUcontext) = nullptr;
    int (*cuModuleLoadData)(CUmodule*, const void*) = nullptr;
    int (*cuModuleGetFunction)(CUfunction*, CUmodule, const char*) = nullptr;
    int (*cuMemAlloc_v2)(CUdeviceptr*, size_t) = nullptr;
    int (*cuMemFree_v2)(CUdeviceptr) = nullptr;
    int (*cuMemsetD8_v2)(CUdeviceptr, unsigned char, size_t) = nullptr;
    int (*cuMemcpyHtoD_v2)(CUdeviceptr, const void*, size_t) = nullptr;
    int (*cuMemcpyDtoH_v2)(void*, CUdeviceptr, size_t) = nullptr;
    int (*cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, CUstream, void**, void**) = nullptr;
    int (*cuEventCreate)(CUevent*, unsigned int) = nullptr;
    int (*cuEventDestroy_v2)(CUevent) = nullptr;
    int (*cuEventRecord)(CUevent, CUstream) = nullptr;
    int (*cuEventSynchronize)(CUevent) = nullptr;
    int (*cuEventElapsedTime)(float*, CUevent, CUevent) = nullptr;

    CUdeviceptr d_L0 = 0;       size_t cap_L0 = 0;
    CUdeviceptr d_C0 = 0;       size_t cap_C0 = 0;
    CUdeviceptr d_L1 = 0;       size_t cap_L1 = 0;
    CUdeviceptr d_C1 = 0;       size_t cap_C1 = 0;
    CUdeviceptr d_V = 0;        size_t cap_V = 0;
    CUdeviceptr d_cmap = 0;     size_t cap_cmap = 0;
    CUdeviceptr d_cov = 0;      size_t cap_cov = 0;
    CUdeviceptr d_cent = 0;     size_t cap_cent = 0;
    CUdeviceptr d_ccnt = 0;     size_t cap_ccnt = 0;
    CUdeviceptr d_stats = 0;    size_t cap_stats = 0;
    CUdeviceptr d_cstats = 0;   size_t cap_cstats = 0;
    CUdeviceptr d_ltrans = 0;   size_t cap_ltrans = 0;
    CUdeviceptr d_loffs = 0;    size_t cap_loffs = 0;
    CUdeviceptr d_scales = 0;   size_t cap_scales = 0;
    CUdeviceptr d_cfgM = 0;     size_t cap_cfgM = 0;
    CUdeviceptr d_cfgtidx = 0;  size_t cap_cfgtidx = 0;
    CUdeviceptr d_c32_cw = 0;   size_t cap_c32_cw = 0;
    CUdeviceptr d_c32_cm = 0;   size_t cap_c32_cm = 0;
    CUdeviceptr d_c32_pts = 0;  size_t cap_c32_pts = 0;
    CUdeviceptr d_c32_out = 0;  size_t cap_c32_out = 0;

    template <typename F>
    bool load_sym(HMODULE m, const char* name, F& fn) {
        fn = reinterpret_cast<F>(GetProcAddress(m, name));
        if (!fn) { std::fprintf(stderr, "[pcvp] missing symbol %s\n", name); return false; }
        return true;
    }

    int ensure_buf(CUdeviceptr& ptr, size_t& cap, size_t need) {
        if (need == 0) need = 8;
        if (need <= cap && ptr != 0) return 0;
        if (ptr != 0) { cuMemFree_v2(ptr); ptr = 0; cap = 0; }
        int rc = cuMemAlloc_v2(&ptr, need);
        if (rc == 0) cap = need;
        return rc;
    }

    int init(const char* cu_path) {
        std::lock_guard<std::mutex> lock(mu);
        if (initialized) {
            ++ref_count;
            return 0;
        }
        if (!cu_path) return -4;
        std::string nvrtc_dir;
        char env_buf[MAX_PATH] = {};
        DWORD n = GetEnvironmentVariableA("NVRTC_DIR", env_buf, MAX_PATH);
        if (n > 0 && n < MAX_PATH) {
            nvrtc_dir = std::string(env_buf);
        } else {
            n = GetEnvironmentVariableA("LOCALAPPDATA", env_buf, MAX_PATH);
            if (n > 0 && n < MAX_PATH) {
                nvrtc_dir = std::string(env_buf) + "\\Programs\\Ollama\\lib\\ollama\\cuda_v13";
            }
        }
        SetDllDirectoryA(nvrtc_dir.c_str());
        h_builtins = LoadLibraryA((nvrtc_dir + "\\nvrtc-builtins64_130.dll").c_str());
        h_nvrtc = LoadLibraryA((nvrtc_dir + "\\nvrtc64_130_0.dll").c_str());
        h_cuda = LoadLibraryA("C:\\Windows\\System32\\nvcuda.dll");
        if (!h_builtins || !h_nvrtc || !h_cuda) {
            std::fprintf(stderr, "[pcvp] failed loading NVRTC/nvcuda DLLs\n");
            return -1;
        }
        if (!load_sym(h_nvrtc, "nvrtcCreateProgram", nvrtcCreateProgram)) return -2;
        if (!load_sym(h_nvrtc, "nvrtcCompileProgram", nvrtcCompileProgram)) return -2;
        if (!load_sym(h_nvrtc, "nvrtcGetProgramLogSize", nvrtcGetProgramLogSize)) return -2;
        if (!load_sym(h_nvrtc, "nvrtcGetProgramLog", nvrtcGetProgramLog)) return -2;
        if (!load_sym(h_nvrtc, "nvrtcGetCUBINSize", nvrtcGetCUBINSize)) return -2;
        if (!load_sym(h_nvrtc, "nvrtcGetCUBIN", nvrtcGetCUBIN)) return -2;
        if (!load_sym(h_nvrtc, "nvrtcDestroyProgram", nvrtcDestroyProgram)) return -2;

        if (!load_sym(h_cuda, "cuInit", cuInit)) return -3;
        if (!load_sym(h_cuda, "cuDeviceGet", cuDeviceGet)) return -3;
        if (!load_sym(h_cuda, "cuCtxCreate_v2", cuCtxCreate_v2)) return -3;
        if (!load_sym(h_cuda, "cuCtxDestroy_v2", cuCtxDestroy_v2)) return -3;
        if (!load_sym(h_cuda, "cuCtxSetCurrent", cuCtxSetCurrent)) return -3;
        if (!load_sym(h_cuda, "cuModuleLoadData", cuModuleLoadData)) return -3;
        if (!load_sym(h_cuda, "cuModuleGetFunction", cuModuleGetFunction)) return -3;
        if (!load_sym(h_cuda, "cuMemAlloc_v2", cuMemAlloc_v2)) return -3;
        if (!load_sym(h_cuda, "cuMemFree_v2", cuMemFree_v2)) return -3;
        if (!load_sym(h_cuda, "cuMemsetD8_v2", cuMemsetD8_v2)) return -3;
        if (!load_sym(h_cuda, "cuMemcpyHtoD_v2", cuMemcpyHtoD_v2)) return -3;
        if (!load_sym(h_cuda, "cuMemcpyDtoH_v2", cuMemcpyDtoH_v2)) return -3;
        if (!load_sym(h_cuda, "cuLaunchKernel", cuLaunchKernel)) return -3;
        if (!load_sym(h_cuda, "cuEventCreate", cuEventCreate)) return -3;
        if (!load_sym(h_cuda, "cuEventDestroy_v2", cuEventDestroy_v2)) return -3;
        if (!load_sym(h_cuda, "cuEventRecord", cuEventRecord)) return -3;
        if (!load_sym(h_cuda, "cuEventSynchronize", cuEventSynchronize)) return -3;
        if (!load_sym(h_cuda, "cuEventElapsedTime", cuEventElapsedTime)) return -3;

        std::ifstream ifs(cu_path);
        if (!ifs) { std::fprintf(stderr, "[pcvp] cannot open %s\n", cu_path); return -4; }
        std::stringstream ss;
        ss << ifs.rdbuf();
        std::string src = ss.str();

        nvrtcProgram prog = nullptr;
        int rc = nvrtcCreateProgram(&prog, src.c_str(), "periodic_cvp_kernels.cu", 0, nullptr, nullptr);
        if (rc != 0) { std::fprintf(stderr, "[pcvp] nvrtcCreateProgram rc=%d\n", rc); return -5; }
        const char* opts[] = {"--gpu-architecture=sm_89"};
        rc = nvrtcCompileProgram(prog, 1, opts);
        size_t log_sz = 0;
        nvrtcGetProgramLogSize(prog, &log_sz);
        if (log_sz > 1) {
            std::string log(log_sz, '\0');
            nvrtcGetProgramLog(prog, log.data());
            if (rc != 0) std::fprintf(stderr, "[pcvp] NVRTC compile error (%d):\n%s\n", rc, log.c_str());
        }
        if (rc != 0) { nvrtcDestroyProgram(&prog); return -6; }

        size_t cubin_sz = 0;
        nvrtcGetCUBINSize(prog, &cubin_sz);
        std::vector<char> cubin(cubin_sz);
        nvrtcGetCUBIN(prog, cubin.data());
        nvrtcDestroyProgram(&prog);

        if ((rc = cuInit(0)) != 0) return -7;
        if ((rc = cuDeviceGet(&dev, 0)) != 0) return -8;
        if ((rc = cuCtxCreate_v2(&ctx, 0, dev)) != 0) return -9;
        if ((rc = cuModuleLoadData(&mod, cubin.data())) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; return -10;
        }
        if ((rc = cuModuleGetFunction(&fn_batch_mm, mod, "periodic_batch_eval_mm_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -11;
        }
        if ((rc = cuModuleGetFunction(&fn_nsm_only, mod, "periodic_eval_nsm_only_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -12;
        }
        if ((rc = cuModuleGetFunction(&fn_paired_crn, mod, "periodic_paired_crn_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -13;
        }
        if ((rc = cuModuleGetFunction(&fn_nr16_fwht, mod, "nr16_fwht_exact_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -14;
        }
        if ((rc = cuModuleGetFunction(&fn_nr17_fwht, mod, "nr17_multilayer_fwht_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -15;
        }
        if ((rc = cuModuleGetFunction(&fn_nr17_crn, mod, "nr17_paired_crn_fwht_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -16;
        }
        if ((rc = cuModuleGetFunction(&fn_c32_viterbi, mod, "constC_32d_viterbi_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -17;
        }
        if ((rc = cuModuleGetFunction(&fn_c32_points, mod, "constC_32d_eval_points_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -18;
        }
        if ((rc = cuModuleGetFunction(&fn_c64_viterbi, mod, "constC_64d_viterbi_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -19;
        }
        if ((rc = cuModuleGetFunction(&fn_c64_points, mod, "constC_64d_eval_points_fp64")) != 0) {
            cuCtxDestroy_v2(ctx); ctx = nullptr; mod = nullptr; return -20;
        }

        initialized = true;
        ref_count = 1;
        return 0;
    }

    void shutdown() {
        std::lock_guard<std::mutex> lock(mu);
        if (!initialized) return;
        if (--ref_count > 0) return;
        cuCtxSetCurrent(ctx);
        auto free_buf = [this](CUdeviceptr& p, size_t& c) {
            if (p) cuMemFree_v2(p);
            p = 0; c = 0;
        };
        free_buf(d_L0, cap_L0);
        free_buf(d_C0, cap_C0);
        free_buf(d_L1, cap_L1);
        free_buf(d_C1, cap_C1);
        free_buf(d_V, cap_V);
        free_buf(d_cmap, cap_cmap);
        free_buf(d_cov, cap_cov);
        free_buf(d_cent, cap_cent);
        free_buf(d_ccnt, cap_ccnt);
        free_buf(d_stats, cap_stats);
        free_buf(d_cstats, cap_cstats);
        free_buf(d_ltrans, cap_ltrans);
        free_buf(d_loffs, cap_loffs);
        free_buf(d_scales, cap_scales);
        free_buf(d_cfgM, cap_cfgM);
        free_buf(d_cfgtidx, cap_cfgtidx);
        free_buf(d_c32_cw, cap_c32_cw);
        free_buf(d_c32_cm, cap_c32_cm);
        free_buf(d_c32_pts, cap_c32_pts);
        free_buf(d_c32_out, cap_c32_out);
        if (ctx) cuCtxDestroy_v2(ctx);
        ctx = nullptr;
        mod = nullptr;
        fn_batch_mm = nullptr;
        fn_nsm_only = nullptr;
        fn_paired_crn = nullptr;
        fn_nr16_fwht = nullptr;
        fn_nr17_fwht = nullptr;
        fn_nr17_crn = nullptr;
        fn_c32_viterbi = nullptr;
        fn_c32_points = nullptr;
        fn_c64_viterbi = nullptr;
        fn_c64_points = nullptr;
        initialized = false;
        ref_count = 0;
    }
};

static bool validate_L_batch(const double* L_in, int n, int reps) {
    if (!L_in) return false;
    size_t nn = (size_t)n * (size_t)n;
    for (int r = 0; r < reps; ++r) {
        const double* L = L_in + (size_t)r * nn;
        for (int i = 0; i < n; ++i) {
            double d = L[(size_t)i * n + i];
            if (!std::isfinite(d) || d <= 0.0) return false;
            for (int j = 0; j < i; ++j) {
                if (!std::isfinite(L[(size_t)i * n + j])) return false;
            }
        }
    }
    return true;
}

static PeriodicCudaRuntime g_rt;

} // namespace

extern "C" {

__declspec(dllexport) int pcvp_init(const char* cu_path) {
    return g_rt.init(cu_path);
}

__declspec(dllexport) void pcvp_shutdown() {
    g_rt.shutdown();
}

__declspec(dllexport) int pcvp_batch_mm_fp64(
    int n,
    int K,
    int num_replicas,
    int blocks_per_rep,
    int threads_per_block,
    int samples_per_thread,
    uint64_t max_nodes,
    uint64_t base_seed,
    const double* L_in,
    const double* C_in,
    double* cov_out,
    double* centroid_out,
    double* coset_cnt_out,
    double* stats_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (n < 1 || n > 24 || K < 1 || num_replicas < 1 ||
        blocks_per_rep < 1 || threads_per_block < 1 || threads_per_block > 1024 ||
        samples_per_thread < 1) {
        return -101;
    }
    if (!L_in || !C_in || !cov_out || !centroid_out || !coset_cnt_out || !stats_out) return -102;
    if (!validate_L_batch(L_in, n, num_replicas)) return -103;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t nn = (size_t)n * (size_t)n;
    size_t kn = (size_t)K * (size_t)n;
    size_t sz_L = (size_t)num_replicas * nn * sizeof(double);
    size_t sz_C = (size_t)num_replicas * kn * sizeof(double);
    size_t sz_cov = sz_L;
    size_t sz_cent = sz_C;
    size_t sz_ccnt = (size_t)num_replicas * (size_t)K * sizeof(double);
    size_t sz_stats = (size_t)num_replicas * 5 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_L1, g_rt.cap_L1, sz_L)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_C1, g_rt.cap_C1, sz_C)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_cov, g_rt.cap_cov, sz_cov)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_cent, g_rt.cap_cent, sz_cent)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_ccnt, g_rt.cap_ccnt, sz_ccnt)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_stats)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_L1, L_in, sz_L)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_C1, C_in, sz_C)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_cov, 0, sz_cov)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_cent, 0, sz_cent)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_ccnt, 0, sz_ccnt)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_stats)) != 0) return rc;

    size_t base_smem = 2 * nn + 2 * (size_t)n + 4;
    int use_smem_C = ((base_smem + kn) <= 5800) ? 1 : 0;
    size_t after_C = base_smem + (use_smem_C ? kn : 0);
    int use_smem_cent = ((after_C + kn + (size_t)K) <= 5800) ? 1 : 0;
    size_t smem_doubles = after_C + (use_smem_cent ? (kn + (size_t)K) : 0);
    unsigned shmem = (unsigned)(smem_doubles * sizeof(double));
    void* args[] = {
        &n, &K, &samples_per_thread, &use_smem_C, &use_smem_cent, &max_nodes, &base_seed,
        &g_rt.d_L1, &g_rt.d_C1, &g_rt.d_cov, &g_rt.d_cent, &g_rt.d_ccnt, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_batch_mm,
        (unsigned)blocks_per_rep, (unsigned)num_replicas, 1,
        (unsigned)threads_per_block, 1, 1,
        shmem, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(cov_out, g_rt.d_cov, sz_cov)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyDtoH_v2(centroid_out, g_rt.d_cent, sz_cent)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyDtoH_v2(coset_cnt_out, g_rt.d_ccnt, sz_ccnt)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyDtoH_v2(stats_out, g_rt.d_stats, sz_stats)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int pcvp_eval_nsm_fp64(
    int n,
    int K,
    int num_blocks,
    int threads_per_block,
    int samples_per_thread,
    uint64_t base_seed,
    const double* L_in,
    const double* C_in,
    double* stats_out,
    double* coset_stats_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (n < 1 || n > 24 || K < 1 ||
        num_blocks < 1 || threads_per_block < 1 || threads_per_block > 1024 ||
        samples_per_thread < 1) {
        return -101;
    }
    if (!L_in || !C_in || !stats_out || !coset_stats_out) return -102;
    if (!validate_L_batch(L_in, n, 1)) return -103;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t nn = (size_t)n * (size_t)n;
    size_t kn = (size_t)K * (size_t)n;
    size_t sz_L = nn * sizeof(double);
    size_t sz_C = kn * sizeof(double);
    size_t sz_stats = 5 * sizeof(double);
    size_t sz_cstats = (size_t)K * 3 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_L0, g_rt.cap_L0, sz_L)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_C0, g_rt.cap_C0, sz_C)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_stats)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_cstats, g_rt.cap_cstats, sz_cstats)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_L0, L_in, sz_L)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_C0, C_in, sz_C)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_stats)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_cstats, 0, sz_cstats)) != 0) return rc;

    size_t base_smem = nn + 2 * (size_t)n + 4;
    size_t k3 = (size_t)K * 3;
    int use_smem_C = ((base_smem + kn) <= 5800) ? 1 : 0;
    size_t after_C = base_smem + (use_smem_C ? kn : 0);
    int use_smem_cstats = ((after_C + k3) <= 5800) ? 1 : 0;
    size_t smem_doubles = after_C + (use_smem_cstats ? k3 : 0);
    unsigned shmem = (unsigned)(smem_doubles * sizeof(double));
    void* args[] = {
        &n, &K, &samples_per_thread, &use_smem_C, &use_smem_cstats, &base_seed,
        &g_rt.d_L0, &g_rt.d_C0, &g_rt.d_stats, &g_rt.d_cstats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_nsm_only,
        (unsigned)num_blocks, 1, 1,
        (unsigned)threads_per_block, 1, 1,
        shmem, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(stats_out, g_rt.d_stats, sz_stats)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyDtoH_v2(coset_stats_out, g_rt.d_cstats, sz_cstats)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int pcvp_paired_crn_fp64(
    int n,
    int K0,
    int K1,
    int num_replicas,
    int blocks_per_rep,
    int threads_per_block,
    int samples_per_thread,
    uint64_t base_seed,
    const double* L0_in,
    const double* C0_in,
    const double* L1_batch_in,
    const double* C1_batch_in,
    const int64_t* V_batch_in,
    const int32_t* coset_map_batch_in,
    double* stats_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (n < 1 || n > 24 || K0 < 1 || K1 < 1 || num_replicas < 1 ||
        blocks_per_rep < 1 || threads_per_block < 1 || threads_per_block > 1024 ||
        samples_per_thread < 1) {
        return -101;
    }
    if (!L0_in || !C0_in || !L1_batch_in || !C1_batch_in || !V_batch_in ||
        !coset_map_batch_in || !stats_out) {
        return -102;
    }
    if (!validate_L_batch(L0_in, n, 1) || !validate_L_batch(L1_batch_in, n, num_replicas)) return -103;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t nn = (size_t)n * (size_t)n;
    size_t k0n = (size_t)K0 * (size_t)n;
    size_t k1n = (size_t)K1 * (size_t)n;
    size_t sz_L0 = nn * sizeof(double);
    size_t sz_C0 = k0n * sizeof(double);
    size_t sz_L1 = (size_t)num_replicas * nn * sizeof(double);
    size_t sz_C1 = (size_t)num_replicas * k1n * sizeof(double);
    size_t sz_V = (size_t)num_replicas * nn * sizeof(int64_t);
    size_t sz_cmap = (size_t)num_replicas * (size_t)K0 * sizeof(int32_t);
    size_t sz_stats = (size_t)num_replicas * 11 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_L0, g_rt.cap_L0, sz_L0)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_C0, g_rt.cap_C0, sz_C0)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_L1, g_rt.cap_L1, sz_L1)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_C1, g_rt.cap_C1, sz_C1)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_V, g_rt.cap_V, sz_V)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_cmap, g_rt.cap_cmap, sz_cmap)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_stats)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_L0, L0_in, sz_L0)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_C0, C0_in, sz_C0)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_L1, L1_batch_in, sz_L1)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_C1, C1_batch_in, sz_C1)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_V, V_batch_in, sz_V)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_cmap, coset_map_batch_in, sz_cmap)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_stats)) != 0) return rc;

    int use_smem_C = ((k0n + k1n) <= 3500) ? 1 : 0;
    size_t smem_doubles = 3 * nn + 4 * (size_t)n + 10 + (use_smem_C ? (k0n + k1n) : 0);
    unsigned shmem = (unsigned)(smem_doubles * sizeof(double));
    void* args[] = {
        &n, &K0, &K1, &samples_per_thread, &use_smem_C, &base_seed,
        &g_rt.d_L0, &g_rt.d_C0, &g_rt.d_L1, &g_rt.d_C1, &g_rt.d_V, &g_rt.d_cmap, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_paired_crn,
        (unsigned)blocks_per_rep, (unsigned)num_replicas, 1,
        (unsigned)threads_per_block, 1, 1,
        shmem, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(stats_out, g_rt.d_stats, sz_stats)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int pcvp_nr16_fwht_fp64(
    int blocks_per_orbit,
    int threads_per_block,
    int pairs_per_thread,
    uint64_t base_seed,
    double* orb_stats_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (blocks_per_orbit < 1 || threads_per_block < 1 || threads_per_block > 1024 || pairs_per_thread < 1) return -101;
    if (!orb_stats_out) return -102;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_st = 4 * 3 * sizeof(double);
    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_st)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_st)) != 0) return rc;

    void* args[] = { &pairs_per_thread, &base_seed, &g_rt.d_stats };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_nr16_fwht,
        (unsigned)blocks_per_orbit, 4u, 1,
        (unsigned)threads_per_block, 1, 1,
        0u, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(orb_stats_out, g_rt.d_stats, sz_st)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int pcvp_nr17_fwht_fp64(
    int M,
    int num_scales,
    int num_blocks,
    int threads_per_block,
    int pairs_per_thread,
    double base_period,
    uint64_t base_seed,
    const uint32_t* layer_trans_in,
    const double* offsets_in,
    const double* scales_in,
    double* scale_stats_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (M < 2 || M > 8 || num_scales < 1 || num_scales > 16 ||
        num_blocks < 1 || threads_per_block < 1 || threads_per_block > 1024 ||
        pairs_per_thread < 1 || base_period <= 0.0) {
        return -101;
    }
    if (!layer_trans_in || !offsets_in || !scales_in || !scale_stats_out) return -102;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_tr = (size_t)M * sizeof(uint32_t);
    size_t sz_of = (size_t)M * sizeof(double);
    size_t sz_sc = (size_t)num_scales * sizeof(double);
    size_t sz_st = (size_t)num_scales * 3 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_ltrans, g_rt.cap_ltrans, sz_tr)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_loffs, g_rt.cap_loffs, sz_of)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_scales, g_rt.cap_scales, sz_sc)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_st)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_ltrans, layer_trans_in, sz_tr)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_loffs, offsets_in, sz_of)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_scales, scales_in, sz_sc)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_st)) != 0) return rc;

    void* args[] = {
        &M, &num_scales, &pairs_per_thread, &base_period, &base_seed,
        &g_rt.d_ltrans, &g_rt.d_loffs, &g_rt.d_scales, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_nr17_fwht,
        (unsigned)num_blocks, 1, 1,
        (unsigned)threads_per_block, 1, 1,
        0u, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(scale_stats_out, g_rt.d_stats, sz_st)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int pcvp_nr17_paired_crn_fp64(
    int num_configs,
    int num_blocks,
    int threads_per_block,
    int pairs_per_thread,
    uint64_t base_seed,
    const uint32_t* all_trans_in,
    const int32_t* cfg_M_in,
    const int32_t* cfg_tidx_in,
    const double* cfg_offs_in,
    const double* cfg_period_in,
    double* cfg_stats_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (num_configs < 1 || num_configs > 12 || num_blocks < 1 ||
        threads_per_block < 1 || threads_per_block > 1024 || pairs_per_thread < 1) {
        return -101;
    }
    if (!all_trans_in || !cfg_M_in || !cfg_tidx_in || !cfg_offs_in || !cfg_period_in || !cfg_stats_out) {
        return -102;
    }
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_tr = 8 * sizeof(uint32_t);
    size_t sz_M = (size_t)num_configs * sizeof(int32_t);
    size_t sz_ti = (size_t)num_configs * 8 * sizeof(int32_t);
    size_t sz_of = (size_t)num_configs * 8 * sizeof(double);
    size_t sz_pe = (size_t)num_configs * sizeof(double);
    size_t sz_st = (size_t)num_configs * 5 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_ltrans, g_rt.cap_ltrans, sz_tr)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_cfgM, g_rt.cap_cfgM, sz_M)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_cfgtidx, g_rt.cap_cfgtidx, sz_ti)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_loffs, g_rt.cap_loffs, sz_of)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_scales, g_rt.cap_scales, sz_pe)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_st)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_ltrans, all_trans_in, sz_tr)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_cfgM, cfg_M_in, sz_M)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_cfgtidx, cfg_tidx_in, sz_ti)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_loffs, cfg_offs_in, sz_of)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_scales, cfg_period_in, sz_pe)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_st)) != 0) return rc;

    void* args[] = {
        &num_configs, &pairs_per_thread, &base_seed,
        &g_rt.d_ltrans, &g_rt.d_cfgM, &g_rt.d_cfgtidx,
        &g_rt.d_loffs, &g_rt.d_scales, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_nr17_crn,
        (unsigned)num_blocks, 1, 1,
        (unsigned)threads_per_block, 1, 1,
        0u, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(cfg_stats_out, g_rt.d_stats, sz_st)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int pcvp_constC_32d_viterbi_fp64(
    int num_configs,
    int num_codewords,
    int num_blocks,
    int threads_per_block,
    int pairs_per_warp,
    uint64_t base_seed,
    const uint32_t* codewords_in,
    const uint32_t* cfg_masks_in,
    const double* inv_norm_in,
    double* cfg_stats_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (num_configs < 1 || num_configs > 16 || num_codewords < 1 || num_codewords > 65536 ||
        num_blocks < 1 || threads_per_block < 32 || threads_per_block > 1024 ||
        (threads_per_block & 31) != 0 || pairs_per_warp < 1) {
        return -101;
    }
    if (!codewords_in || !cfg_masks_in || !inv_norm_in || !cfg_stats_out) return -102;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_cw = (size_t)num_codewords * sizeof(uint32_t);
    size_t sz_in = (size_t)num_configs * sizeof(double);
    size_t sz_st = (size_t)num_configs * 5 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_cw, g_rt.cap_c32_cw, sz_cw)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_cm, g_rt.cap_c32_cm, sz_cw)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_scales, g_rt.cap_scales, sz_in)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_st)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_cw, codewords_in, sz_cw)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_cm, cfg_masks_in, sz_cw)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_scales, inv_norm_in, sz_in)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_st)) != 0) return rc;

    void* args[] = {
        &num_configs, &num_codewords, &pairs_per_warp, &base_seed,
        &g_rt.d_c32_cw, &g_rt.d_c32_cm, &g_rt.d_scales, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_c32_viterbi,
        (unsigned)num_blocks, 1, 1,
        (unsigned)threads_per_block, 1, 1,
        0u, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(cfg_stats_out, g_rt.d_stats, sz_st)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int pcvp_constC_32d_eval_points_fp64(
    int num_points,
    int num_configs,
    int num_codewords,
    const double* points_in,
    const uint32_t* codewords_in,
    const uint32_t* cfg_masks_in,
    double* d2_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (num_points < 1 || num_configs < 1 || num_configs > 16 ||
        num_codewords < 1 || num_codewords > 65536) {
        return -101;
    }
    if (!points_in || !codewords_in || !cfg_masks_in || !d2_out) return -102;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_pts = (size_t)num_points * 32 * sizeof(double);
    size_t sz_cw = (size_t)num_codewords * sizeof(uint32_t);
    size_t sz_out = (size_t)num_points * (size_t)num_configs * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_pts, g_rt.cap_c32_pts, sz_pts)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_cw, g_rt.cap_c32_cw, sz_cw)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_cm, g_rt.cap_c32_cm, sz_cw)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_out, g_rt.cap_c32_out, sz_out)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_pts, points_in, sz_pts)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_cw, codewords_in, sz_cw)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_cm, cfg_masks_in, sz_cw)) != 0) return rc;

    int warps_per_block = 4;
    int threads_per_block = warps_per_block * 32;
    int num_blocks = (num_points + warps_per_block - 1) / warps_per_block;

    void* args[] = {
        &num_points, &num_configs, &num_codewords,
        &g_rt.d_c32_pts, &g_rt.d_c32_cw, &g_rt.d_c32_cm, &g_rt.d_c32_out
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_c32_points,
        (unsigned)num_blocks, 1, 1,
        (unsigned)threads_per_block, 1, 1,
        0u, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(d2_out, g_rt.d_c32_out, sz_out)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int pcvp_constC_64d_viterbi_fp64(
    int num_configs,
    int num_codewords,
    int num_blocks,
    int threads_per_block,
    int pairs_per_warp,
    uint64_t base_seed,
    const uint64_t* codewords_in,
    const uint32_t* cfg_masks_in,
    const double* inv_norm_in,
    double* cfg_stats_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (num_configs < 1 || num_configs > 8 || num_codewords < 1 || num_codewords > 131072 ||
        num_blocks < 1 || threads_per_block < 32 || threads_per_block > 1024 ||
        (threads_per_block & 31) != 0 || pairs_per_warp < 1) {
        return -101;
    }
    if (!codewords_in || !cfg_masks_in || !inv_norm_in || !cfg_stats_out) return -102;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_cw = (size_t)num_codewords * sizeof(uint64_t);
    size_t sz_cm = (size_t)num_codewords * sizeof(uint32_t);
    size_t sz_in = (size_t)num_configs * sizeof(double);
    size_t sz_st = (size_t)num_configs * 5 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_cw, g_rt.cap_c32_cw, sz_cw)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_cm, g_rt.cap_c32_cm, sz_cm)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_scales, g_rt.cap_scales, sz_in)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_st)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_cw, codewords_in, sz_cw)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_cm, cfg_masks_in, sz_cm)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_scales, inv_norm_in, sz_in)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_st)) != 0) return rc;

    void* args[] = {
        &num_configs, &num_codewords, &pairs_per_warp, &base_seed,
        &g_rt.d_c32_cw, &g_rt.d_c32_cm, &g_rt.d_scales, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_c64_viterbi,
        (unsigned)num_blocks, 1, 1,
        (unsigned)threads_per_block, 1, 1,
        0u, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(cfg_stats_out, g_rt.d_stats, sz_st)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int pcvp_constC_64d_eval_points_fp64(
    int num_points,
    int num_configs,
    int num_codewords,
    const double* points_in,
    const uint64_t* codewords_in,
    const uint32_t* cfg_masks_in,
    double* d2_out,
    double* out_ms
) {
    std::lock_guard<std::mutex> lock(g_rt.mu);
    if (!g_rt.initialized) return -100;
    if (num_points < 1 || num_configs < 1 || num_configs > 8 ||
        num_codewords < 1 || num_codewords > 131072) {
        return -101;
    }
    if (!points_in || !codewords_in || !cfg_masks_in || !d2_out) return -102;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_pts = (size_t)num_points * 64 * sizeof(double);
    size_t sz_cw = (size_t)num_codewords * sizeof(uint64_t);
    size_t sz_cm = (size_t)num_codewords * sizeof(uint32_t);
    size_t sz_out = (size_t)num_points * (size_t)num_configs * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_pts, g_rt.cap_c32_pts, sz_pts)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_cw, g_rt.cap_c32_cw, sz_cw)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_cm, g_rt.cap_c32_cm, sz_cm)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_c32_out, g_rt.cap_c32_out, sz_out)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_pts, points_in, sz_pts)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_cw, codewords_in, sz_cw)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_c32_cm, cfg_masks_in, sz_cm)) != 0) return rc;

    int warps_per_block = 4;
    int threads_per_block = warps_per_block * 32;
    int num_blocks = (num_points + warps_per_block - 1) / warps_per_block;

    void* args[] = {
        &num_points, &num_configs, &num_codewords,
        &g_rt.d_c32_pts, &g_rt.d_c32_cw, &g_rt.d_c32_cm, &g_rt.d_c32_out
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_c64_points,
        (unsigned)num_blocks, 1, 1,
        (unsigned)threads_per_block, 1, 1,
        0u, nullptr, args, nullptr
    );
    if (rc == 0) {
        g_rt.cuEventRecord(ev1, nullptr);
        rc = g_rt.cuEventSynchronize(ev1);
        float ms = 0.0f;
        g_rt.cuEventElapsedTime(&ms, ev0, ev1);
        if (out_ms) *out_ms = (double)ms;
    }
    g_rt.cuEventDestroy_v2(ev0);
    g_rt.cuEventDestroy_v2(ev1);
    if (rc != 0) return rc;

    if ((rc = g_rt.cuMemcpyDtoH_v2(d2_out, g_rt.d_c32_out, sz_out)) != 0) return rc;
    return 0;
}

} // extern "C"
