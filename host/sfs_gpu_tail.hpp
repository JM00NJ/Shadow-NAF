// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
#pragma once

#define CL_TARGET_OPENCL_VERSION 120
#include <CL/cl.h>

#include "sbit_core.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace gpu_tail {

using State8 = std::array<uint32_t, 8>;

static constexpr uint32_t Y_SIG1_MSB = 0x02100040u;
static constexpr uint32_t MSB32      = 0x80000000u;

static inline uint32_t ch_fn(uint32_t e, uint32_t f, uint32_t g)  { return (e & f) ^ ((~e) & g); }
static inline uint32_t maj_fn(uint32_t a, uint32_t b, uint32_t c) { return (a & b) ^ (a & c) ^ (b & c); }

static inline void fwd_round(State8& s, uint32_t kw) {
    uint32_t t1 = s[7] + sbit::SIGMA1(s[4]) + ch_fn(s[4], s[5], s[6]) + kw;
    uint32_t t2 = sbit::SIGMA0(s[0]) + maj_fn(s[0], s[1], s[2]);
    s = { t1 + t2, s[0], s[1], s[2], s[3] + t1, s[4], s[5], s[6] };
}

static inline void bwd_round(State8& s, uint32_t kw) {
    uint32_t A = s[1], B = s[2], C = s[3], E = s[5], F = s[6], G = s[7];
    uint32_t t2 = sbit::SIGMA0(A) + maj_fn(A, B, C);
    uint32_t t1 = s[0] - t2;
    uint32_t D  = s[4] - t1;
    uint32_t H  = t1 - sbit::SIGMA1(E) - ch_fn(E, F, G) - kw;
    s = { A, B, C, D, E, F, G, H };
}

// -----------------------------------------------------------------------------
// Synthesis #2: K_f(S) Fixed-Diff Neutral Subspace basis (gf2_nullspace_32)
// -----------------------------------------------------------------------------
static inline uint32_t lin_row_mask(int bit_i, bool is_s1) {
    int r1 = is_s1 ? 17 : 7;
    int r2 = is_s1 ? 19 : 18;
    int sh = is_s1 ? 10 : 3;
    uint32_t m = (1u << ((bit_i + r1) & 31)) ^ (1u << ((bit_i + r2) & 31));
    if (bit_i + sh < 32) m ^= (1u << (bit_i + sh));
    return m;
}

static inline std::vector<uint32_t> compute_kf_nullspace(uint32_t S, bool use_s0, bool use_s1) {
    std::vector<uint32_t> rows;
    rows.reserve(96);
    for (int i = 0; i < 31; ++i) {
        if ((S >> i) & 1u) rows.push_back(1u << i);
    }
    if (use_s0) {
        uint32_t Y0 = sbit::sigma0(S);
        for (int i = 0; i < 31; ++i) {
            if ((Y0 >> i) & 1u) rows.push_back(lin_row_mask(i, false));
        }
    }
    if (use_s1) {
        uint32_t Y1 = sbit::sigma1(S);
        for (int i = 0; i < 31; ++i) {
            if ((Y1 >> i) & 1u) rows.push_back(lin_row_mask(i, true));
        }
    }

    // 32-bit RREF
    uint32_t piv_row[32] = {};
    bool has_piv[32] = {};
    for (uint32_t r : rows) {
        for (int c = 31; c >= 0; --c) {
            if (!((r >> c) & 1u)) continue;
            if (has_piv[c]) r ^= piv_row[c];
            else { piv_row[c] = r; has_piv[c] = true; break; }
        }
    }
    for (int c = 0; c < 32; ++c) {
        if (!has_piv[c]) continue;
        for (int up = c + 1; up < 32; ++up) {
            if (has_piv[up] && ((piv_row[up] >> c) & 1u)) piv_row[up] ^= piv_row[c];
        }
    }

    std::vector<uint32_t> basis;
    for (int f = 31; f >= 0; --f) {
        if (has_piv[f]) continue;
        uint32_t v = (1u << f);
        for (int p = 0; p < 32; ++p) {
            if (has_piv[p] && ((piv_row[p] >> f) & 1u)) v |= (1u << p);
        }
        basis.push_back(v);
    }
    return basis;
}

static inline void self_test_kf_subspace() {
    static bool done = false;
    if (done) return;
    assert(compute_kf_nullspace(0x02100040u, false, true).size()  == 21u);
    assert(compute_kf_nullspace(0x82100040u, false, true).size()  == 20u);
    assert(compute_kf_nullspace(0x80000000u, true,  true).size()  == 26u);
    assert(compute_kf_nullspace(3u << 4,     false, true).size()  == 26u);
    assert(compute_kf_nullspace(1u << 2,     false, true).size()  == 29u);
    assert(compute_kf_nullspace(1u << 1,     true,  false).size() == 29u);
    done = true;
}

static inline uint8_t eval_ctail_mask(
    const State8& st_split, const uint32_t* W_full, const uint32_t* K_sha,
    int t_split, uint32_t target_sig, uint32_t target_ch
) {
    State8 s = st_split;
    uint8_t m = 0u;
    if (((s[0] ^ s[2]) & MSB32) != 0u) m |= (1u << 0);
    fwd_round(s, K_sha[t_split + 0] + W_full[t_split + 0]);
    if (((s[0] ^ s[1]) & MSB32) != 0u) m |= (1u << 1);
    fwd_round(s, K_sha[t_split + 1] + W_full[t_split + 1]);
    fwd_round(s, K_sha[t_split + 2] + W_full[t_split + 2]);
    uint32_t sd = (sbit::SIGMA1(s[4]) ^ target_sig) & Y_SIG1_MSB;
    if ((sd >> 6)  & 1u) m |= (1u << 2);
    if ((sd >> 20) & 1u) m |= (1u << 3);
    if ((sd >> 25) & 1u) m |= (1u << 4);
    if ((((s[5] ^ s[6]) ^ target_ch) & MSB32) != 0u) m |= (1u << 5);
    fwd_round(s, K_sha[t_split + 3] + W_full[t_split + 3]);
    if ((s[4] & MSB32) != 0u) m |= (1u << 6);
    fwd_round(s, K_sha[t_split + 4] + W_full[t_split + 4]);
    if ((s[4] & MSB32) == 0u) m |= (1u << 7);
    return m;
}

static inline int gf2_rank8(const std::vector<uint8_t>& vecs, uint8_t* basis_out = nullptr) {
    uint8_t b[8] = {};
    int rank = 0;
    for (uint8_t v : vecs) {
        uint8_t x = v;
        for (int i = 7; i >= 0; --i) {
            if (!((x >> i) & 1u)) continue;
            if (b[i]) x ^= b[i];
            else { b[i] = x; rank++; break; }
        }
    }
    if (basis_out) for (int i = 0; i < 8; ++i) basis_out[i] = b[i];
    return rank;
}

static inline bool in_gf2_span8(const uint8_t basis[8], uint8_t target) {
    uint8_t x = target;
    for (int i = 7; i >= 0; --i) {
        if (((x >> i) & 1u) && basis[i]) x ^= basis[i];
    }
    return x == 0u;
}

static inline bool opencl_build_kernel(
    const char* cl_path, const char* kname,
    cl_device_id& device, cl_context& ctx, cl_command_queue& queue,
    cl_program& prog, cl_kernel& kernel, char dev_name[256]
) {
    cl_uint np = 0;
    clGetPlatformIDs(0, nullptr, &np);
    if (np == 0) return false;
    std::vector<cl_platform_id> plats(np);
    clGetPlatformIDs(np, plats.data(), nullptr);
    device = nullptr;
    for (auto p : plats) {
        cl_uint nd = 0;
        if (clGetDeviceIDs(p, CL_DEVICE_TYPE_GPU, 0, nullptr, &nd) == CL_SUCCESS && nd > 0) {
            std::vector<cl_device_id> devs(nd);
            clGetDeviceIDs(p, CL_DEVICE_TYPE_GPU, nd, devs.data(), nullptr);
            device = devs[0]; break;
        }
    }
    if (!device) return false;
    clGetDeviceInfo(device, CL_DEVICE_NAME, 256, dev_name, nullptr);

    cl_int err = CL_SUCCESS;
    ctx   = clCreateContext(nullptr, 1, &device, nullptr, nullptr, &err);
    queue = clCreateCommandQueue(ctx, device, 0, &err);

    std::ifstream ifs(cl_path);
    if (!ifs) { std::cerr << cl_path << " could not be opened!\n"; return false; }
    std::ostringstream oss; oss << ifs.rdbuf();
    std::string src = oss.str();
    const char* ptr = src.c_str(); size_t len = src.size();

    prog = clCreateProgramWithSource(ctx, 1, &ptr, &len, &err);
    err  = clBuildProgram(prog, 1, &device, "-cl-mad-enable", nullptr, nullptr);
    if (err != CL_SUCCESS) {
        size_t lsz = 0;
        clGetProgramBuildInfo(prog, device, CL_PROGRAM_BUILD_LOG, 0, nullptr, &lsz);
        std::string log(lsz, '\0');
        clGetProgramBuildInfo(prog, device, CL_PROGRAM_BUILD_LOG, lsz, log.data(), nullptr);
        std::cerr << cl_path << " build error:\n" << log << "\n";
        return false;
    }
    kernel = clCreateKernel(prog, kname, &err);
    return (err == CL_SUCCESS);
}

// -----------------------------------------------------------------------------
// MOD A: Synthesis #1 — Weyl-gamma Parity-Decoupled Injector (0 <= j* < kL, kR <= 1)
// -----------------------------------------------------------------------------
static inline int run_weyl_parity_injector(
    int R, int kL, int t_split, int t_end, int j_star,
    const State8& base_SkL, const State8& base_Ssplit,
    const std::array<uint32_t, 16>& base_W,
    const std::array<uint32_t, 16>& base_Wp,
    const uint32_t* base_Wfull,
    uint32_t target_sig, uint32_t target_ch,
    const uint32_t* K_sha
) {
    assert(((base_Ssplit[0] ^ base_Ssplit[2]) & MSB32) == 0u);
    const uint32_t w0_base = base_Wfull[t_split + 0];
    const uint32_t w1_fix  = base_Wfull[t_split + 1];
    const uint32_t w3_fix  = base_Wfull[t_split + 3];
    const uint32_t b2      = base_Wfull[t_split + 2] - sbit::sigma1(w0_base);
    const uint32_t b4      = base_Wfull[t_split + 4] - sbit::sigma1(base_Wfull[t_split + 2]);

    std::printf("\n[Module 3 Mod A: Synthesis #1 Weyl-gamma Parity-Decoupled Injector]\n");
    std::printf("  R=%d | kL=%d | t_split=%d -> t_end=%d | j*=%d (beta_msg=0, D_ij=0, eta=1.000)\n",
                R, kL, t_split, t_end, j_star);

    cl_device_id device = nullptr;
    cl_context ctx = nullptr;
    cl_command_queue queue = nullptr;
    cl_program prog = nullptr;
    cl_kernel kernel = nullptr;
    char dev_name[256] = {};
    if (!opencl_build_kernel("kernels/a45_weyl_v21.cl", "a45_weyl_injector",
                             device, ctx, queue, prog, kernel, dev_name)) {
        return 1;
    }

    const uint32_t max_hits    = 4096u;
    const uint32_t num_threads = (1u << 18); // 262,144
    const uint32_t iters       = 64u;        // 16.78M Weyl-gamma (~131k tam carpisma!)
    const uint32_t base_offset = 1u;
    const uint32_t t_split_u   = static_cast<uint32_t>(t_split);
    uint32_t zero = 0u;
    cl_int err = CL_SUCCESS;

    cl_mem b_Ssp  = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(base_Ssplit), const_cast<uint32_t*>(base_Ssplit.data()), &err);
    cl_mem b_hcnt = clCreateBuffer(ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, sizeof(uint32_t),    &zero, &err);
    cl_mem b_hbuf = clCreateBuffer(ctx, CL_MEM_WRITE_ONLY, max_hits * sizeof(uint32_t), nullptr, &err);
    cl_mem b_surv = clCreateBuffer(ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, sizeof(uint32_t),    &zero, &err);
    assert(err == CL_SUCCESS);

    clSetKernelArg(kernel,  0, sizeof(cl_mem),   &b_Ssp);
    clSetKernelArg(kernel,  1, sizeof(uint32_t), &w0_base);
    clSetKernelArg(kernel,  2, sizeof(uint32_t), &w1_fix);
    clSetKernelArg(kernel,  3, sizeof(uint32_t), &w3_fix);
    clSetKernelArg(kernel,  4, sizeof(uint32_t), &b2);
    clSetKernelArg(kernel,  5, sizeof(uint32_t), &b4);
    clSetKernelArg(kernel,  6, sizeof(uint32_t), &t_split_u);
    clSetKernelArg(kernel,  7, sizeof(uint32_t), &target_sig);
    clSetKernelArg(kernel,  8, sizeof(uint32_t), &target_ch);
    clSetKernelArg(kernel,  9, sizeof(uint32_t), &base_offset);
    clSetKernelArg(kernel, 10, sizeof(uint32_t), &iters);
    clSetKernelArg(kernel, 11, sizeof(cl_mem),   &b_hcnt);
    clSetKernelArg(kernel, 12, sizeof(cl_mem),   &b_hbuf);
    clSetKernelArg(kernel, 13, sizeof(uint32_t), &max_hits);
    clSetKernelArg(kernel, 14, sizeof(cl_mem),   &b_surv);

    const size_t local_sz = 256, global_sz = num_threads;
    auto tg0 = std::chrono::high_resolution_clock::now();
    err = clEnqueueNDRangeKernel(queue, kernel, 1, nullptr, &global_sz, &local_sz, 0, nullptr, nullptr);
    assert(err == CL_SUCCESS);
    clFinish(queue);
    auto tg1 = std::chrono::high_resolution_clock::now();
    double gpu_ms = std::chrono::duration<double, std::milli>(tg1 - tg0).count();

    uint32_t hcnt = 0u, scnt = 0u;
    clEnqueueReadBuffer(queue, b_hcnt, CL_TRUE, 0, sizeof(uint32_t), &hcnt, 0, nullptr, nullptr);
    clEnqueueReadBuffer(queue, b_surv, CL_TRUE, 0, sizeof(uint32_t), &scnt, 0, nullptr, nullptr);

    uint32_t nr = std::min(hcnt, max_hits);
    std::vector<uint32_t> gammas(nr);
    if (nr > 0) clEnqueueReadBuffer(queue, b_hbuf, CL_TRUE, 0, nr * sizeof(uint32_t), gammas.data(), 0, nullptr, nullptr);

    double tried = static_cast<double>(num_threads) * static_cast<double>(iters);
    std::printf("[GPU %s | Mod A Weyl-gamma LDS] %.2f ms | Tried: %.2fM | 1-bit Survived: %u (%.1f%%) | Full Hits: %u | Rate: %.2f B pairs/s\n",
                dev_name, gpu_ms, tried / 1e6, scnt, 100.0 * scnt / tried,
                hcnt, (tried / 1e9) / std::max(1e-6, gpu_ms / 1e3));

    // Host Ucgensel Onek Telafisi + Bagimsiz FIPS 180-4 Dogrulamasi
    uint32_t verified_ok = 0u;
    bool printed_first = false;
    for (uint32_t gamma : gammas) {
        uint32_t W[40], Wp[40];
        for (int t = 0; t < 16; ++t) { W[t] = base_W[t]; Wp[t] = base_Wp[t]; }
        W[j_star]  += gamma;
        Wp[j_star] += gamma;
        for (int j = j_star - 1; j >= 0; --j) {
            uint32_t ds0 = sbit::sigma0(W[j + 1]) - sbit::sigma0(base_W[j + 1]);
            W[j]  -= ds0;
            Wp[j] -= ds0;
        }
        for (int t = 16; t < R; ++t) {
            W[t]  = sbit::sigma1(W[t - 2])  + W[t - 7]  + sbit::sigma0(W[t - 15])  + W[t - 16];
            Wp[t] = sbit::sigma1(Wp[t - 2]) + Wp[t - 7] + sbit::sigma0(Wp[t - 15]) + Wp[t - 16];
        }
        State8 IV = base_SkL;
        for (int t = kL - 1; t >= 0; --t) bwd_round(IV, K_sha[t] + W[t]);

        State8 sa = IV, sb = IV;
        for (int t = 0; t < R; ++t) {
            fwd_round(sa, K_sha[t] + W[t]);
            fwd_round(sb, K_sha[t] + Wp[t]);
        }
        bool non_triv = false;
        for (int t = 0; t < 16; ++t) if (W[t] != Wp[t]) non_triv = true;
        if (sa == sb && non_triv) {
            verified_ok++;
            if (!printed_first) {
                printed_first = true;
                std::printf("\n=== [CPU INDEPENDENT FIPS 180-4 VERIFICATION: %d-ROUND WEYL-GAMMA SFS COLLISION! | DM_HW=0/256] ===\n", R);
                std::printf("  gamma    : %08X (j*=%d)\n", gamma, j_star);
                std::printf("  IV == IV': ");
                for (int i = 0; i < 8; ++i) std::printf("%08X ", IV[i]);
                std::printf("\n  H(IV,M)  : ");
                for (int i = 0; i < 8; ++i) std::printf("%08X ", sa[i] + IV[i]);
                std::printf("\n  H(IV,M') : ");
                for (int i = 0; i < 8; ++i) std::printf("%08X ", sb[i] + IV[i]);
                std::printf("\n  dM[0..15]:\n   ");
                for (int t = 0; t < 16; ++t) {
                    std::printf(" %08X", Wp[t] - W[t]);
                    if (t == 7) std::printf("\n   ");
                }
                std::printf("\n");
            }
        }
    }

    std::printf("  [Verification Summary] %u / %u Weyl-gamma hits passed independent CPU FIPS 180-4 (%d-round DM_HW=0/256)\n",
                verified_ok, nr, R);

    clReleaseMemObject(b_Ssp); clReleaseMemObject(b_hcnt);
    clReleaseMemObject(b_hbuf); clReleaseMemObject(b_surv);
    clReleaseKernel(kernel); clReleaseProgram(prog);
    clReleaseCommandQueue(queue); clReleaseContext(ctx);
    return (verified_ok > 0u) ? 0 : 1;
}

// -----------------------------------------------------------------------------
// Unified entry point: automatic Mod A (Synthesis #1) or Mod B (Synthesis #2 + Mod-Add)
// -----------------------------------------------------------------------------
struct NbCand {
    uint32_t word;
    uint32_t mask;
    uint32_t is_xor;      // 1 = K_f(S) base-XOR, 0 = Mod-Add
    uint8_t  jac_vec;
    bool     bridge_free;
};

static inline int run_a45_gpu_tail_closer(
    int R, int kL, int t_split, int t_end,
    const State8& base_SkL,
    const std::array<uint32_t, 16>& base_W,
    const std::array<uint32_t, 16>& base_Wp,
    uint32_t dW_star,
    uint32_t target_sig,
    uint32_t target_ch,
    const uint32_t* K_sha
) {
    self_test_kf_subspace();

    auto eval_pair = [&](const std::array<uint32_t, 16>& tw,
                         const std::array<uint32_t, 16>& twp,
                         State8& out_sa_split,
                         uint32_t out_W[40],
                         bool& ok_msg,
                         bool& ok_bridge) {
        uint32_t Wp[40];
        for (int t = 0; t < 16; ++t) { out_W[t] = tw[t]; Wp[t] = twp[t]; }
        for (int t = 16; t < R; ++t) {
            out_W[t] = sbit::sigma1(out_W[t - 2]) + out_W[t - 7] + sbit::sigma0(out_W[t - 15]) + out_W[t - 16];
            Wp[t]    = sbit::sigma1(Wp[t - 2])    + Wp[t - 7]    + sbit::sigma0(Wp[t - 15])    + Wp[t - 16];
        }
        ok_msg = (Wp[t_split + 0] - out_W[t_split + 0] == 0u) &&
                 (Wp[t_split + 1] - out_W[t_split + 1] == 0u) &&
                 (Wp[t_split + 2] - out_W[t_split + 2] == 0u) &&
                 (Wp[t_split + 3] - out_W[t_split + 3] == dW_star) &&
                 (Wp[t_split + 4] - out_W[t_split + 4] == 0u) &&
                 (Wp[t_split + 5] - out_W[t_split + 5] == 0u) &&
                 (Wp[t_split + 6] - out_W[t_split + 6] == MSB32);
        for (int t = t_end + 1; t < R && ok_msg; ++t) {
            if (Wp[t] != out_W[t]) ok_msg = false;
        }
        State8 sa = base_SkL, sb = base_SkL;
        for (int t = kL; t < t_split; ++t) {
            fwd_round(sa, K_sha[t] + out_W[t]);
            fwd_round(sb, K_sha[t] + Wp[t]);
        }
        out_sa_split = sa;
        ok_bridge = (sa[1] == (sb[1] ^ MSB32));
        for (int i = 0; i < 8 && ok_bridge; ++i) {
            if (i != 1 && sa[i] != sb[i]) ok_bridge = false;
        }
    };

    State8 base_Ssplit{};
    uint32_t base_Wfull[40];
    bool ok_m0 = false, ok_b0 = false;
    eval_pair(base_W, base_Wp, base_Ssplit, base_Wfull, ok_m0, ok_b0);
    assert(ok_m0 && ok_b0);

    // Synthesis #1 (Mod A) condition: 0 <= j* < kL, j* <= 8 and kR <= 1
    const int kR     = (R - 1) - t_end;
    const int j_star = t_split - 16;
    if (j_star >= 0 && j_star < kL && j_star <= 8 && kR <= 1 &&
        (((base_Ssplit[0] ^ base_Ssplit[2]) & MSB32) == 0u)) {
        return run_weyl_parity_injector(
            R, kL, t_split, t_end, j_star, base_SkL, base_Ssplit,
            base_W, base_Wp, base_Wfull, target_sig, target_ch, K_sha);
    }

    // MOD B: Synthesis #2 (K_f(S) Base-XOR) + Mod-Add NB + D_ij + Jacobian r_tail
    uint8_t base_ctail = eval_ctail_mask(base_Ssplit, base_Wfull, K_sha, t_split, target_sig, target_ch);
    std::printf("\n[Module 3 Mod B: K_f(S) Base-XOR + Mod-Add NB + D_ij + Jacobian r_tail] t_split=%d -> t_end=%d (R=%d) | BaseCtail=0x%02X\n",
                t_split, t_end, R, base_ctail);

    std::vector<NbCand> pool;
    pool.reserve(256);
    size_t kf_added = 0;

    // 1a) K_f(S) base-XOR vectors for active non-bridge words (D_ij=0, eta=1.000)
    for (int w = 0; w < 16; ++w) {
        if (base_W[w] == base_Wp[w]) continue;
        bool use_s0 = (w + 15 < R);
        bool use_s1 = (w + 2 < R);
        uint32_t S = base_W[w] ^ base_Wp[w];
        auto basis = compute_kf_nullspace(S, use_s0, use_s1);
        for (uint32_t v : basis) {
            auto tw = base_W, twp = base_Wp;
            tw[w] ^= v; twp[w] ^= v;
            State8 ss{}; uint32_t wf[40]; bool om = false, ob = false;
            eval_pair(tw, twp, ss, wf, om, ob);
            if (om && ob) {
                uint8_t cm = eval_ctail_mask(ss, wf, K_sha, t_split, target_sig, target_ch);
                bool bfree = (w < kL) || (w >= t_split);
                pool.push_back({static_cast<uint32_t>(w), v, 1u, static_cast<uint8_t>(cm ^ base_ctail), bfree});
                kf_added++;
            }
        }
    }

    // 1b) Mod-Add single-bit candidates
    for (int w = 0; w < 16; ++w) {
        for (int b = 31; b >= 0; --b) {
            uint32_t dm = 1u << b;
            auto tw = base_W, twp = base_Wp;
            tw[w] += dm; twp[w] += dm;
            State8 ss{}; uint32_t wf[40]; bool om = false, ob = false;
            eval_pair(tw, twp, ss, wf, om, ob);
            if (om && ob) {
                uint8_t cm = eval_ctail_mask(ss, wf, K_sha, t_split, target_sig, target_ch);
                bool bfree = (w < kL) || (w >= t_split);
                pool.push_back({static_cast<uint32_t>(w), dm, 0u, static_cast<uint8_t>(cm ^ base_ctail), bfree});
            }
        }
    }

    std::sort(pool.begin(), pool.end(), [](const NbCand& a, const NbCand& b) {
        if ((a.jac_vec != 0u) != (b.jac_vec != 0u)) return (a.jac_vec != 0u);
        if (a.bridge_free != b.bridge_free) return a.bridge_free;
        if (a.is_xor != b.is_xor) return a.is_xor > b.is_xor; // K_f(S) XOR entries prioritized
        return a.mask > b.mask;
    });

    const size_t K = std::min<size_t>(pool.size(), 96u);
    pool.resize(K);

    // 2) KxK interference matrix D_{i,j}
    std::vector<uint8_t> D(K * K, 0u);
    size_t n_disturb = 0, n_pairs = 0;
    auto apply_cand = [](std::array<uint32_t, 16>& tw, std::array<uint32_t, 16>& twp, const NbCand& c) {
        if (c.is_xor) { tw[c.word] ^= c.mask; twp[c.word] ^= c.mask; }
        else          { tw[c.word] += c.mask; twp[c.word] += c.mask; }
    };
    for (size_t i = 0; i < K; ++i) {
        for (size_t j = i + 1; j < K; ++j) {
            n_pairs++;
            auto tw = base_W, twp = base_Wp;
            apply_cand(tw, twp, pool[i]);
            apply_cand(tw, twp, pool[j]);
            State8 ss{}; uint32_t wf[40]; bool om = false, ob = false;
            eval_pair(tw, twp, ss, wf, om, ob);
            if (!(om && ob)) { D[i * K + j] = D[j * K + i] = 1u; n_disturb++; }
        }
    }

    // 3) Rank-priority D_ij==0 clique selection
    std::vector<size_t> sel;
    std::vector<uint8_t> sel_jacs;
    int cur_rank = 0;
    auto compat = [&](size_t idx) {
        for (size_t s : sel) if (D[idx * K + s]) return false;
        return true;
    };
    for (int pass = 0; pass < 2; ++pass) {
        for (size_t i = 0; i < K && sel.size() < 32u && cur_rank < 8; ++i) {
            if (pass == 0 && !pool[i].bridge_free) continue;
            if (std::find(sel.begin(), sel.end(), i) != sel.end() || !compat(i)) continue;
            auto tmp = sel_jacs; tmp.push_back(pool[i].jac_vec);
            int nr = gf2_rank8(tmp);
            if (nr > cur_rank) { sel.push_back(i); sel_jacs.push_back(pool[i].jac_vec); cur_rank = nr; }
        }
    }
    for (int pass = 0; pass < 2; ++pass) {
        for (size_t i = 0; i < K && sel.size() < 32u; ++i) {
            if (pass == 0 && !pool[i].bridge_free) continue;
            if (std::find(sel.begin(), sel.end(), i) != sel.end() || !compat(i)) continue;
            sel.push_back(i); sel_jacs.push_back(pool[i].jac_vec);
        }
    }

    uint8_t basis8[8] = {};
    int r_tail = gf2_rank8(sel_jacs, basis8);
    bool span_ok = in_gf2_span8(basis8, base_ctail);
    bool need_bridge = false;
    std::array<uint32_t, 32> nb_word{}, nb_mask{}, nb_is_xor{};
    uint32_t nb_count = static_cast<uint32_t>(sel.size()), sel_kf = 0u;
    for (uint32_t k = 0; k < nb_count; ++k) {
        nb_word[k]   = pool[sel[k]].word;
        nb_mask[k]   = pool[sel[k]].mask;
        nb_is_xor[k] = pool[sel[k]].is_xor;
        if (nb_is_xor[k]) sel_kf++;
        if (!pool[sel[k]].bridge_free) need_bridge = true;
    }

    std::printf("  [Profile] K_f(S) Pool:%zu | Total:%zu | D_ij:%zu/%zu (%.1f%%) | Clique:%u (K_f:%u) | r_tail=%d/8 | SpanOK=%s | RunBridge=%s\n",
                kf_added, K, n_disturb, n_pairs, n_pairs ? (100.0 * n_disturb / n_pairs) : 0.0,
                nb_count, sel_kf, r_tail, span_ok ? "EVET" : "KISMI", need_bridge ? "YES" : "NO(0-kopru!)");
    if (nb_count == 0) return 1;

    cl_device_id device = nullptr;
    cl_context ctx = nullptr;
    cl_command_queue queue = nullptr;
    cl_program prog = nullptr;
    cl_kernel kernel = nullptr;
    char dev_name[256] = {};
    if (!opencl_build_kernel("kernels/a45_weyl_v21.cl", "a45_kf_subspace_tail",
                             device, ctx, queue, prog, kernel, dev_name)) {
        return 1;
    }

    const uint32_t max_hits    = 4096u;
    const uint32_t kL_u        = static_cast<uint32_t>(kL);
    const uint32_t t_split_u   = static_cast<uint32_t>(t_split);
    const uint32_t run_br_u    = need_bridge ? 1u : 0u;
    const uint32_t total_limit = (nb_count >= 32u) ? 0xFFFFFFFFu : (1u << nb_count);
    const uint32_t num_threads = (1u << 18);
    const uint32_t target_try  = (nb_count >= 24u) ? (1u << 24) : total_limit;
    const uint32_t iters       = std::max(1u, (target_try + num_threads - 1u) / num_threads);
    const uint32_t base_offset = 0u;
    uint32_t zero = 0u;
    cl_int err = CL_SUCCESS;

    cl_mem b_SkL  = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(base_SkL),    const_cast<uint32_t*>(base_SkL.data()), &err);
    cl_mem b_Ssp  = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(base_Ssplit), base_Ssplit.data(), &err);
    cl_mem b_W    = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(base_W),      const_cast<uint32_t*>(base_W.data()), &err);
    cl_mem b_nbw  = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(nb_word),     nb_word.data(), &err);
    cl_mem b_nbm  = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(nb_mask),     nb_mask.data(), &err);
    cl_mem b_nbx  = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(nb_is_xor),   nb_is_xor.data(), &err);
    cl_mem b_hcnt = clCreateBuffer(ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, sizeof(uint32_t),    &zero, &err);
    cl_mem b_hbuf = clCreateBuffer(ctx, CL_MEM_WRITE_ONLY, max_hits * sizeof(uint32_t), nullptr, &err);
    cl_mem b_surv = clCreateBuffer(ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, sizeof(uint32_t),    &zero, &err);
    assert(err == CL_SUCCESS);

    clSetKernelArg(kernel,  0, sizeof(cl_mem),   &b_SkL);
    clSetKernelArg(kernel,  1, sizeof(cl_mem),   &b_Ssp);
    clSetKernelArg(kernel,  2, sizeof(cl_mem),   &b_W);
    clSetKernelArg(kernel,  3, sizeof(cl_mem),   &b_nbw);
    clSetKernelArg(kernel,  4, sizeof(cl_mem),   &b_nbm);
    clSetKernelArg(kernel,  5, sizeof(cl_mem),   &b_nbx);
    clSetKernelArg(kernel,  6, sizeof(uint32_t), &nb_count);
    clSetKernelArg(kernel,  7, sizeof(uint32_t), &kL_u);
    clSetKernelArg(kernel,  8, sizeof(uint32_t), &t_split_u);
    clSetKernelArg(kernel,  9, sizeof(uint32_t), &run_br_u);
    clSetKernelArg(kernel, 10, sizeof(uint32_t), &target_sig);
    clSetKernelArg(kernel, 11, sizeof(uint32_t), &target_ch);
    clSetKernelArg(kernel, 12, sizeof(uint32_t), &base_offset);
    clSetKernelArg(kernel, 13, sizeof(uint32_t), &total_limit);
    clSetKernelArg(kernel, 14, sizeof(uint32_t), &iters);
    clSetKernelArg(kernel, 15, sizeof(cl_mem),   &b_hcnt);
    clSetKernelArg(kernel, 16, sizeof(cl_mem),   &b_hbuf);
    clSetKernelArg(kernel, 17, sizeof(uint32_t), &max_hits);
    clSetKernelArg(kernel, 18, sizeof(cl_mem),   &b_surv);

    const size_t local_sz = 256, global_sz = num_threads;
    auto tg0 = std::chrono::high_resolution_clock::now();
    err = clEnqueueNDRangeKernel(queue, kernel, 1, nullptr, &global_sz, &local_sz, 0, nullptr, nullptr);
    assert(err == CL_SUCCESS);
    clFinish(queue);
    auto tg1 = std::chrono::high_resolution_clock::now();
    double gpu_ms = std::chrono::duration<double, std::milli>(tg1 - tg0).count();

    uint32_t hcnt = 0u, scnt = 0u;
    clEnqueueReadBuffer(queue, b_hcnt, CL_TRUE, 0, sizeof(uint32_t), &hcnt, 0, nullptr, nullptr);
    clEnqueueReadBuffer(queue, b_surv, CL_TRUE, 0, sizeof(uint32_t), &scnt, 0, nullptr, nullptr);

    uint32_t nr = std::min(hcnt, max_hits);
    std::vector<uint32_t> hits(nr);
    if (nr > 0) clEnqueueReadBuffer(queue, b_hbuf, CL_TRUE, 0, nr * sizeof(uint32_t), hits.data(), 0, nullptr, nullptr);

    double tried = static_cast<double>(std::min<uint64_t>(static_cast<uint64_t>(num_threads) * iters, total_limit));
    std::printf("[GPU %s | Mod B K_f(S)+ModAdd LDS] %.2f ms | Tried: %.2fM | 2-bit Survived: %u (%.1f%%) | Candidate Hits: %u | Rate: %.2f B pairs/s\n",
                dev_name, gpu_ms, tried / 1e6, scnt, 100.0 * scnt / std::max(1.0, tried),
                hcnt, (tried / 1e9) / std::max(1e-6, gpu_ms / 1e3));

    uint32_t verified_ok = 0u;
    bool printed_first = false;
    for (uint32_t mask : hits) {
        uint32_t W[40], Wp[40];
        for (int t = 0; t < 16; ++t) { W[t] = base_W[t]; Wp[t] = base_Wp[t]; }
        for (uint32_t k = 0; k < nb_count; ++k) {
            if ((mask >> k) & 1u) {
                if (nb_is_xor[k]) { W[nb_word[k]] ^= nb_mask[k]; Wp[nb_word[k]] ^= nb_mask[k]; }
                else              { W[nb_word[k]] += nb_mask[k]; Wp[nb_word[k]] += nb_mask[k]; }
            }
        }
        for (int t = 16; t < R; ++t) {
            W[t]  = sbit::sigma1(W[t - 2])  + W[t - 7]  + sbit::sigma0(W[t - 15])  + W[t - 16];
            Wp[t] = sbit::sigma1(Wp[t - 2]) + Wp[t - 7] + sbit::sigma0(Wp[t - 15]) + Wp[t - 16];
        }
        State8 IV = base_SkL;
        for (int t = kL - 1; t >= 0; --t) bwd_round(IV, K_sha[t] + W[t]);

        State8 sa = IV, sb = IV;
        for (int t = 0; t < R; ++t) {
            fwd_round(sa, K_sha[t] + W[t]);
            fwd_round(sb, K_sha[t] + Wp[t]);
        }
        bool non_triv = false;
        for (int t = 0; t < 16; ++t) if (W[t] != Wp[t]) non_triv = true;
        if (sa == sb && non_triv) {
            verified_ok++;
            if (!printed_first) {
                printed_first = true;
                std::printf("\n=== [CPU INDEPENDENT FIPS 180-4 VERIFICATION: %d-ROUND HYBRID A4.5 EXACT SFS COLLISION! | DM_HW=0/256] ===\n", R);
                std::printf("  IV == IV': ");
                for (int i = 0; i < 8; ++i) std::printf("%08X ", IV[i]);
                std::printf("\n  H(IV,M)  : ");
                for (int i = 0; i < 8; ++i) std::printf("%08X ", sa[i] + IV[i]);
                std::printf("\n  H(IV,M') : ");
                for (int i = 0; i < 8; ++i) std::printf("%08X ", sb[i] + IV[i]);
                std::printf("\n  dM[0..15]:\n   ");
                for (int t = 0; t < 16; ++t) {
                    std::printf(" %08X", Wp[t] - W[t]);
                    if (t == 7) std::printf("\n   ");
                }
                std::printf("\n");
            }
        }
    }

    std::printf("  [Verification Summary] %u / %u GPU hits passed independent CPU FIPS 180-4 (%d-round DM_HW=0/256)\n",
                verified_ok, nr, R);

    clReleaseMemObject(b_SkL);  clReleaseMemObject(b_Ssp);  clReleaseMemObject(b_W);
    clReleaseMemObject(b_nbw);  clReleaseMemObject(b_nbm);  clReleaseMemObject(b_nbx);
    clReleaseMemObject(b_hcnt); clReleaseMemObject(b_hbuf); clReleaseMemObject(b_surv);
    clReleaseKernel(kernel);    clReleaseProgram(prog);
    clReleaseCommandQueue(queue); clReleaseContext(ctx);
    return (verified_ok > 0u) ? 0 : 1;
}

} // namespace gpu_tail
