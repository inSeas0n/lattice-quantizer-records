// Native C++20 Host Driver & Shared DLL (`lattice_cvp_sm89.dll`) for Exact FP64 GPU Lattice CVP
// and Exact Zero-Tree-Search BW16-Subtracted Rao-Blackwell Evaluators for Lambda_17*(s) & Lambda_18*(s).
//
// Exports:
//   int lcvp_init(const char* cu_path);
//   int lcvp_batch_cov_fp64(...);
//   int lcvp_eval_nsm_fp64(...);
//   int lcvp_eval_nsm_cv_fp64(...);
//   int lcvp_paired_crn_fp64(...);
//   int lcvp_lambda17_rb_bw16_fp64(...);
//   int lcvp_lambda18_rb_bw16_fp64(...);
//   int lcvp_lambda19_rb_bw16_fp64(...);
//   void lcvp_shutdown();

#define NOMINMAX
#include <windows.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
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

struct CudaRuntime {
    bool initialized = false;
    HMODULE h_builtins = nullptr;
    HMODULE h_nvrtc = nullptr;
    HMODULE h_cuda = nullptr;
    CUdevice dev = 0;
    CUcontext ctx = nullptr;
    CUmodule mod = nullptr;
    CUfunction fn_batch_cov = nullptr;
    CUfunction fn_nsm_only = nullptr;
    CUfunction fn_nsm_cv = nullptr;
    CUfunction fn_paired_crn = nullptr;
    CUfunction fn_l17_rb = nullptr;
    CUfunction fn_l18_rb = nullptr;
    CUfunction fn_l19_rb = nullptr;

    int (*nvrtcCreateProgram)(nvrtcProgram*, const char*, const char*, int, const char* const*, const char* const*) = nullptr;
    int (*nvrtcCompileProgram)(nvrtcProgram, int, const char* const*) = nullptr;
    int (*nvrtcGetProgramLogSize)(nvrtcProgram, size_t*) = nullptr;
    int (*nvrtcGetProgramLog)(nvrtcProgram, char*) = nullptr;
    int (*nvrtcGetCUBINSize)(nvrtcProgram, size_t*) = nullptr;
    int (*nvrtcGetCUBIN)(nvrtcProgram, char*) = nullptr;
    int (*nvrtcDestroyProgram)(nvrtcProgram*) = nullptr;

    int (*cuInit)(unsigned int) = nullptr;
    int (*cuDeviceGet)(CUdevice*, int) = nullptr;
    int (*cuDeviceGetName)(char*, int, CUdevice) = nullptr;
    int (*cuCtxCreate_v2)(CUcontext*, unsigned int, CUdevice) = nullptr;
    int (*cuCtxDestroy_v2)(CUcontext) = nullptr;
    int (*cuCtxSetCurrent)(CUcontext) = nullptr;
    int (*cuCtxSynchronize)() = nullptr;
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

    CUdeviceptr d_L = 0;        size_t cap_L = 0;
    CUdeviceptr d_L0 = 0;       size_t cap_L0 = 0;
    CUdeviceptr d_V = 0;        size_t cap_V = 0;
    CUdeviceptr d_cov = 0;      size_t cap_cov = 0;
    CUdeviceptr d_stats = 0;    size_t cap_stats = 0;
    CUdeviceptr d_sgrid = 0;    size_t cap_sgrid = 0;
    CUdeviceptr d_gstats = 0;   size_t cap_gstats = 0;

    template <typename F>
    bool load_sym(HMODULE m, const char* name, F& fn) {
        fn = reinterpret_cast<F>(GetProcAddress(m, name));
        if (!fn) { std::fprintf(stderr, "[lcvp] missing symbol %s\n", name); return false; }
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
        if (initialized) return 0;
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
            std::fprintf(stderr, "[lcvp] failed loading NVRTC/nvcuda DLLs\n");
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
        if (!load_sym(h_cuda, "cuDeviceGetName", cuDeviceGetName)) return -3;
        if (!load_sym(h_cuda, "cuCtxCreate_v2", cuCtxCreate_v2)) return -3;
        if (!load_sym(h_cuda, "cuCtxDestroy_v2", cuCtxDestroy_v2)) return -3;
        if (!load_sym(h_cuda, "cuCtxSetCurrent", cuCtxSetCurrent)) return -3;
        if (!load_sym(h_cuda, "cuCtxSynchronize", cuCtxSynchronize)) return -3;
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
        if (!ifs) { std::fprintf(stderr, "[lcvp] cannot open %s\n", cu_path); return -4; }
        std::stringstream ss;
        ss << ifs.rdbuf();
        std::string src = ss.str();

        nvrtcProgram prog = nullptr;
        int rc = nvrtcCreateProgram(&prog, src.c_str(), "lattice_cvp_kernels.cu", 0, nullptr, nullptr);
        if (rc != 0) { std::fprintf(stderr, "[lcvp] nvrtcCreateProgram rc=%d\n", rc); return -5; }
        const char* opts[] = {"--gpu-architecture=sm_89"};
        rc = nvrtcCompileProgram(prog, 1, opts);
        size_t log_sz = 0;
        nvrtcGetProgramLogSize(prog, &log_sz);
        if (log_sz > 1) {
            std::string log(log_sz, '\0');
            nvrtcGetProgramLog(prog, log.data());
            if (rc != 0) std::fprintf(stderr, "[lcvp] NVRTC compile error (%d):\n%s\n", rc, log.c_str());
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
        if ((rc = cuModuleLoadData(&mod, cubin.data())) != 0) return -10;
        if ((rc = cuModuleGetFunction(&fn_batch_cov, mod, "lattice_batch_eval_cov_fp64")) != 0) return -11;
        if ((rc = cuModuleGetFunction(&fn_nsm_only, mod, "lattice_eval_nsm_only_fp64")) != 0) return -12;
        if ((rc = cuModuleGetFunction(&fn_nsm_cv, mod, "lattice_eval_nsm_cv_fp64")) != 0) return -13;
        if ((rc = cuModuleGetFunction(&fn_paired_crn, mod, "lattice_paired_crn_fp64")) != 0) return -14;
        if ((rc = cuModuleGetFunction(&fn_l17_rb, mod, "lambda17_rb_bw16_fp64")) != 0) return -15;
        if ((rc = cuModuleGetFunction(&fn_l18_rb, mod, "lambda18_rb_bw16_fp64")) != 0) return -16;
        if ((rc = cuModuleGetFunction(&fn_l19_rb, mod, "lambda19_rb_bw16_fp64")) != 0) return -17;

        initialized = true;
        return 0;
    }

    void shutdown() {
        if (!initialized) return;
        cuCtxSetCurrent(ctx);
        auto free_buf = [this](CUdeviceptr& p, size_t& c) {
            if (p) cuMemFree_v2(p);
            p = 0; c = 0;
        };
        free_buf(d_L, cap_L);
        free_buf(d_L0, cap_L0);
        free_buf(d_V, cap_V);
        free_buf(d_cov, cap_cov);
        free_buf(d_stats, cap_stats);
        free_buf(d_sgrid, cap_sgrid);
        free_buf(d_gstats, cap_gstats);
        if (ctx) cuCtxDestroy_v2(ctx);
        ctx = nullptr;
        initialized = false;
    }
};

static CudaRuntime g_rt;

} // namespace

extern "C" {

__declspec(dllexport) int lcvp_init(const char* cu_path) {
    return g_rt.init(cu_path);
}

__declspec(dllexport) void lcvp_shutdown() {
    g_rt.shutdown();
}

__declspec(dllexport) int lcvp_batch_cov_fp64(
    int n,
    int num_replicas,
    int blocks_per_rep,
    int threads_per_block,
    int samples_per_thread,
    uint64_t max_nodes,
    uint64_t base_seed,
    const double* L_in,
    double* cov_out,
    double* stats_out,
    double* out_ms
) {
    if (!g_rt.initialized) return -100;
    if (n < 1 || n > 24 || num_replicas < 1) return -101;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t nn = (size_t)n * (size_t)n;
    size_t sz_L = (size_t)num_replicas * nn * sizeof(double);
    size_t sz_cov = sz_L;
    size_t sz_stats = (size_t)num_replicas * 5 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_L, g_rt.cap_L, sz_L)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_cov, g_rt.cap_cov, sz_cov)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_stats)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_L, L_in, sz_L)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_cov, 0, sz_cov)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_stats)) != 0) return rc;

    unsigned shmem = (unsigned)((2 * nn + 2 * (size_t)n + 4) * sizeof(double));
    void* args[] = {
        &n, &samples_per_thread, &max_nodes, &base_seed,
        &g_rt.d_L, &g_rt.d_cov, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_batch_cov,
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
    if ((rc = g_rt.cuMemcpyDtoH_v2(stats_out, g_rt.d_stats, sz_stats)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int lcvp_eval_nsm_fp64(
    int n,
    int num_blocks,
    int threads_per_block,
    int samples_per_thread,
    uint64_t base_seed,
    const double* L_in,
    double* stats_out,
    double* out_ms
) {
    if (!g_rt.initialized) return -100;
    if (n < 1 || n > 24) return -101;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t nn = (size_t)n * (size_t)n;
    size_t sz_L = nn * sizeof(double);
    size_t sz_stats = 5 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_L, g_rt.cap_L, sz_L)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_stats)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_L, L_in, sz_L)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_stats)) != 0) return rc;

    unsigned shmem = (unsigned)((nn + (size_t)n + 4) * sizeof(double));
    void* args[] = {
        &n, &samples_per_thread, &base_seed,
        &g_rt.d_L, &g_rt.d_stats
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
    return 0;
}

__declspec(dllexport) int lcvp_eval_nsm_cv_fp64(
    int n,
    int num_blocks,
    int threads_per_block,
    int samples_per_thread,
    uint64_t base_seed,
    const double* L_in,
    double* stats_out,
    double* out_ms
) {
    if (!g_rt.initialized) return -100;
    if (n < 1 || n > 24) return -101;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t nn = (size_t)n * (size_t)n;
    size_t sz_L = nn * sizeof(double);
    size_t sz_stats = 8 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_L, g_rt.cap_L, sz_L)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_stats)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_L, L_in, sz_L)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_stats)) != 0) return rc;

    unsigned shmem = (unsigned)((nn + (size_t)n + 7) * sizeof(double));
    void* args[] = {
        &n, &samples_per_thread, &base_seed,
        &g_rt.d_L, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_nsm_cv,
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
    return 0;
}

__declspec(dllexport) int lcvp_paired_crn_fp64(
    int n,
    int num_replicas,
    int blocks_per_rep,
    int threads_per_block,
    int samples_per_thread,
    uint64_t base_seed,
    const double* L0_in,
    const double* L1_batch_in,
    const int64_t* V_batch_in,
    double* stats_out,
    double* out_ms
) {
    if (!g_rt.initialized) return -100;
    if (n < 1 || n > 24 || num_replicas < 1) return -101;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t nn = (size_t)n * (size_t)n;
    size_t sz_L0 = nn * sizeof(double);
    size_t sz_L1 = (size_t)num_replicas * nn * sizeof(double);
    size_t sz_V = (size_t)num_replicas * nn * sizeof(int64_t);
    size_t sz_stats = (size_t)num_replicas * 11 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_L0, g_rt.cap_L0, sz_L0)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_L, g_rt.cap_L, sz_L1)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_V, g_rt.cap_V, sz_V)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_stats)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_L0, L0_in, sz_L0)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_L, L1_batch_in, sz_L1)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_V, V_batch_in, sz_V)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_stats)) != 0) return rc;

    unsigned shmem = (unsigned)((3 * nn + 4 * (size_t)n + 10) * sizeof(double));
    void* args[] = {
        &n, &samples_per_thread, &base_seed,
        &g_rt.d_L0, &g_rt.d_L, &g_rt.d_V, &g_rt.d_stats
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

__declspec(dllexport) int lcvp_lambda17_rb_bw16_fp64(
    int num_s,
    int num_blocks,
    int threads_per_block,
    int samples_per_thread,
    uint64_t base_seed,
    const double* s_grid_in,
    double* global_out,
    double* s_stats_out,
    double* out_ms
) {
    if (!g_rt.initialized) return -100;
    if (num_s < 1 || num_s > 32 || num_blocks < 1 || threads_per_block < 1 || samples_per_thread < 1) return -101;
    if (!s_grid_in || !global_out || !s_stats_out) return -102;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_s = (size_t)num_s * sizeof(double);
    size_t sz_g = 3 * sizeof(double);
    size_t sz_st = (size_t)num_s * 7 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_sgrid, g_rt.cap_sgrid, sz_s)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_gstats, g_rt.cap_gstats, sz_g)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_st)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_sgrid, s_grid_in, sz_s)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_gstats, 0, sz_g)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_st)) != 0) return rc;

    unsigned shmem = (unsigned)((32 + 2 + 32 * 7) * sizeof(double));
    void* args[] = {
        &num_s, &samples_per_thread, &base_seed,
        &g_rt.d_sgrid, &g_rt.d_gstats, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_l17_rb,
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

    if ((rc = g_rt.cuMemcpyDtoH_v2(global_out, g_rt.d_gstats, sz_g)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyDtoH_v2(s_stats_out, g_rt.d_stats, sz_st)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int lcvp_lambda18_rb_bw16_fp64(
    int num_s,
    int num_blocks,
    int threads_per_block,
    int samples_per_thread,
    uint64_t base_seed,
    const double* s_grid_in,
    double* global_out,
    double* s_stats_out,
    double* out_ms
) {
    if (!g_rt.initialized) return -100;
    if (num_s < 1 || num_s > 32 || num_blocks < 1 || threads_per_block < 1 || samples_per_thread < 1) return -101;
    if (!s_grid_in || !global_out || !s_stats_out) return -102;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_s = (size_t)num_s * sizeof(double);
    size_t sz_g = 3 * sizeof(double);
    size_t sz_st = (size_t)num_s * 3 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_sgrid, g_rt.cap_sgrid, sz_s)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_gstats, g_rt.cap_gstats, sz_g)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_st)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_sgrid, s_grid_in, sz_s)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_gstats, 0, sz_g)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_st)) != 0) return rc;

    unsigned shmem = (unsigned)((32 + 2 + 32 * 3) * sizeof(double));
    void* args[] = {
        &num_s, &samples_per_thread, &base_seed,
        &g_rt.d_sgrid, &g_rt.d_gstats, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_l18_rb,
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

    if ((rc = g_rt.cuMemcpyDtoH_v2(global_out, g_rt.d_gstats, sz_g)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyDtoH_v2(s_stats_out, g_rt.d_stats, sz_st)) != 0) return rc;
    return 0;
}

__declspec(dllexport) int lcvp_lambda19_rb_bw16_fp64(
    int num_s,
    int num_blocks,
    int threads_per_block,
    int samples_per_thread,
    uint64_t base_seed,
    const double* s_grid_in,
    double* global_out,
    double* s_stats_out,
    double* out_ms
) {
    if (!g_rt.initialized) return -100;
    if (num_s < 1 || num_s > 32 || num_blocks < 1 || threads_per_block < 1 || samples_per_thread < 1) return -101;
    if (!s_grid_in || !global_out || !s_stats_out) return -102;
    g_rt.cuCtxSetCurrent(g_rt.ctx);

    size_t sz_s = (size_t)num_s * sizeof(double);
    size_t sz_g = 3 * sizeof(double);
    size_t sz_st = (size_t)num_s * 6 * sizeof(double);

    int rc = 0;
    if ((rc = g_rt.ensure_buf(g_rt.d_sgrid, g_rt.cap_sgrid, sz_s)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_gstats, g_rt.cap_gstats, sz_g)) != 0) return rc;
    if ((rc = g_rt.ensure_buf(g_rt.d_stats, g_rt.cap_stats, sz_st)) != 0) return rc;

    if ((rc = g_rt.cuMemcpyHtoD_v2(g_rt.d_sgrid, s_grid_in, sz_s)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_gstats, 0, sz_g)) != 0) return rc;
    if ((rc = g_rt.cuMemsetD8_v2(g_rt.d_stats, 0, sz_st)) != 0) return rc;

    unsigned shmem = (unsigned)((64 + 2 + 32 * 6) * sizeof(double));
    void* args[] = {
        &num_s, &samples_per_thread, &base_seed,
        &g_rt.d_sgrid, &g_rt.d_gstats, &g_rt.d_stats
    };

    CUevent ev0 = nullptr, ev1 = nullptr;
    g_rt.cuEventCreate(&ev0, 0);
    g_rt.cuEventCreate(&ev1, 0);
    g_rt.cuEventRecord(ev0, nullptr);

    rc = g_rt.cuLaunchKernel(
        g_rt.fn_l19_rb,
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

    if ((rc = g_rt.cuMemcpyDtoH_v2(global_out, g_rt.d_gstats, sz_g)) != 0) return rc;
    if ((rc = g_rt.cuMemcpyDtoH_v2(s_stats_out, g_rt.d_stats, sz_st)) != 0) return rc;
    return 0;
}

} // extern "C"
