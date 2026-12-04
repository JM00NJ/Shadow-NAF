// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
#define CL_TARGET_OPENCL_VERSION 120
#include <CL/cl.h>

#include "cadical.hpp"
#include "sbit_core.hpp"
#include "sfs_gpu_tail.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <initializer_list>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

static constexpr uint32_t K_SHA256[40] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u
};

using State8 = std::array<uint32_t, 8>;

static inline uint32_t CH_cpu(uint32_t e, uint32_t f, uint32_t g) { return (e & f) ^ ((~e) & g); }
static inline uint32_t MAJ_cpu(uint32_t a, uint32_t b, uint32_t c) { return (a & b) ^ (a & c) ^ (b & c); }

static inline void fwd_round_cpu(State8& s, uint32_t kw) {
    uint32_t t1 = s[7] + sbit::SIGMA1(s[4]) + CH_cpu(s[4], s[5], s[6]) + kw;
    uint32_t t2 = sbit::SIGMA0(s[0]) + MAJ_cpu(s[0], s[1], s[2]);
    s = { t1 + t2, s[0], s[1], s[2], s[3] + t1, s[4], s[5], s[6] };
}

static inline void bwd_round_cpu(State8& s, uint32_t kw) {
    uint32_t A = s[1], B = s[2], C = s[3], E = s[5], F = s[6], G = s[7];
    uint32_t t2 = sbit::SIGMA0(A) + MAJ_cpu(A, B, C);
    uint32_t t1 = s[0] - t2;
    uint32_t D  = s[4] - t1;
    uint32_t H  = t1 - sbit::SIGMA1(E) - CH_cpu(E, F, G) - kw;
    s = { A, B, C, D, E, F, G, H };
}

static inline uint32_t xorshift32(uint32_t& st) {
    uint32_t x = st; x ^= x << 13; x ^= x >> 17; x ^= x << 5; st = x; return x;
}

// -----------------------------------------------------------------------------
// Self-validated F2 32x32 sigma0^{-1} inverse (Theorem 3.3 reconstruction + 3C mask)
// -----------------------------------------------------------------------------
struct InvSigma0 {
    std::array<uint32_t, 32> cols{};
    uint32_t row0_mask = 0u;

    void init() {
        uint32_t R[32] = {}, InvR[32] = {};
        for (int c = 0; c < 32; ++c) {
            uint32_t mc = sbit::sigma0(1u << c);
            for (int r = 0; r < 32; ++r) {
                if ((mc >> r) & 1u) R[r] |= (1u << c);
            }
        }
        for (int r = 0; r < 32; ++r) InvR[r] = (1u << r);

        for (int col = 0; col < 32; ++col) {
            int piv = -1;
            for (int r = col; r < 32; ++r) {
                if ((R[r] >> col) & 1u) { piv = r; break; }
            }
            assert(piv >= 0);
            std::swap(R[col], R[piv]);
            std::swap(InvR[col], InvR[piv]);
            for (int r = 0; r < 32; ++r) {
                if (r != col && ((R[r] >> col) & 1u)) {
                    R[r] ^= R[col];
                    InvR[r] ^= InvR[col];
                }
            }
        }
        row0_mask = InvR[0];
        for (int c = 0; c < 32; ++c) {
            uint32_t cv = 0u;
            for (int r = 0; r < 32; ++r) {
                if ((InvR[r] >> c) & 1u) cv |= (1u << r);
            }
            cols[c] = cv;
        }
        for (int j = 0; j < 32; ++j) {
            uint32_t x = (1u << j);
            assert(apply(sbit::sigma0(x)) == x);
            assert(sbit::sigma0(apply(x)) == x);
        }
        uint32_t st = 0xDEADBEEFu;
        for (int k = 0; k < 256; ++k) {
            uint32_t x = xorshift32(st);
            uint32_t y = sbit::sigma0(x);
            assert(apply(y) == x);
            assert((__builtin_parity(y & row0_mask) & 1) == static_cast<int>(x & 1u));
        }
    }

    uint32_t apply(uint32_t y) const {
        uint32_t x = 0u;
        for (int c = 0; c < 32; ++c) if ((y >> c) & 1u) x ^= cols[c];
        return x;
    }
};

struct HybridHit {
    uint32_t round_idx;
    uint32_t hw;
    uint32_t gid;
    uint32_t iter;
};

static std::string load_file(const std::string& path) {
    std::ifstream ifs(path);
    if (!ifs) { std::cerr << "Cannot open kernel file: " << path << "\n"; std::exit(1); }
    std::ostringstream oss; oss << ifs.rdbuf(); return oss.str();
}

// -----------------------------------------------------------------------------
// ShadowNAF -> In-memory CNF compiler (v4.2: Lean CNF + Theorem 34c + XorDiff)
// -----------------------------------------------------------------------------
struct SatWord {
    std::array<int, 32> x{};
    std::array<int, 32> xp{};
    std::array<int, 32> dx{};
    bool all_equal = false;
};

struct CnfBuffer {
    static constexpr int LIT_TRUE  =  1;
    static constexpr int LIT_FALSE = -1;

    int next_var = 2;
    uint64_t clause_count  = 0;
    uint64_t th34c_saves   = 0;
    uint64_t shared_bits   = 0;
    uint64_t xordiff_links = 0;

    std::vector<int> clauses;
    std::vector<int> sparse_phase_lits;

    CnfBuffer() {
        clauses.reserve(512 * 1024);
        clauses.push_back(LIT_TRUE);
        clauses.push_back(0);
        clause_count = 1;
    }

    inline int new_var() { return next_var++; }

    void add_clause(std::initializer_list<int> lits) {
        int buf[8];
        int n = 0;
        for (int l : lits) {
            if (l == LIT_TRUE) return;
            if (l == LIT_FALSE) continue;
            buf[n++] = l;
        }
        for (int i = 0; i < n; ++i) clauses.push_back(buf[i]);
        clauses.push_back(0);
        clause_count++;
    }

    void add_xor2(int a, int b, int z) {
        add_clause({-a, -b, -z});
        add_clause({-a,  b,  z});
        add_clause({ a, -b,  z});
        add_clause({ a,  b, -z});
    }

    void add_xor3(int a, int b, int c, int z) {
        if (c == LIT_FALSE) { add_xor2(a, b, z); return; }
        if (c == LIT_TRUE)  { add_xor2(a, b, -z); return; }
        int ls[4] = {a, b, c, z};
        for (int m = 0; m < 16; ++m) {
            if ((__builtin_popcount(m) & 1) == 0) continue;
            int cl[4];
            for (int k = 0; k < 4; ++k) cl[k] = ((m >> k) & 1) ? -ls[k] : ls[k];
            add_clause({cl[0], cl[1], cl[2], cl[3]});
        }
    }

    void add_and2(int a, int b, int z) {
        add_clause({-a, -b,  z});
        add_clause({ a, -z});
        add_clause({ b, -z});
    }

    void add_maj(int a, int b, int c, int z) {
        add_clause({-a, -b,  z});
        add_clause({-a, -c,  z});
        add_clause({-b, -c,  z});
        add_clause({ a,  b, -z});
        add_clause({ a,  c, -z});
        add_clause({ b,  c, -z});
    }

    void add_ch(int e, int f, int g, int z) {
        add_clause({-e, -f,  z});
        add_clause({-e,  f, -z});
        add_clause({ e, -g,  z});
        add_clause({ e,  g, -z});
        add_clause({-f, -g,  z});
        add_clause({ f,  g, -z});
    }

    void emit_parity_zero(const std::vector<int>& lits) {
        assert(!lits.empty());
        if (lits.size() == 1) {
            add_clause({-lits[0]});
            return;
        }
        int acc = lits[0];
        for (size_t i = 1; i + 1 < lits.size(); ++i) {
            int nxt = new_var();
            add_xor2(acc, lits[i], nxt);
            acc = nxt;
        }
        add_xor2(acc, lits.back(), LIT_FALSE);
    }

    void emit_add32(const std::array<int, 32>& a, const std::array<int, 32>& b, const std::array<int, 32>& s) {
        int cin = LIT_FALSE;
        for (int i = 0; i < 32; ++i) {
            if (i == 0) {
                add_xor2(a[0], b[0], s[0]);
                int cout = new_var();
                add_and2(a[0], b[0], cout);
                cin = cout;
            } else if (i == 31) {
                add_xor3(a[31], b[31], cin, s[31]);
            } else {
                add_xor3(a[i], b[i], cin, s[i]);
                int cout = new_var();
                add_maj(a[i], b[i], cin, cout);
                cin = cout;
            }
        }
    }

    void emit_add32_const(const std::array<int, 32>& x, uint32_t d, const std::array<int, 32>& xp) {
        if (d == 0u) {
            for (int i = 0; i < 32; ++i) {
                add_clause({-x[i], xp[i]});
                add_clause({ x[i], -xp[i]});
            }
            return;
        }
        int cin = LIT_FALSE;
        for (int i = 0; i < 32; ++i) {
            int di = ((d >> i) & 1u) ? LIT_TRUE : LIT_FALSE;
            if (i == 0) {
                add_xor2(x[0], di, xp[0]);
                cin = (di == LIT_TRUE) ? x[0] : LIT_FALSE;
            } else if (i == 31) {
                add_xor3(x[31], di, cin, xp[31]);
            } else {
                add_xor3(x[i], di, cin, xp[i]);
                if (cin == LIT_FALSE && di == LIT_FALSE) {
                    cin = LIT_FALSE;
                } else {
                    int cout = new_var();
                    add_maj(x[i], di, cin, cout);
                    cin = cout;
                }
            }
        }
        xordiff_links++;
    }

    void emit_lin32(const std::array<int, 32>& X, const std::array<int, 32>& Z,
                    int r1, int r2, int r3, bool is_shr) {
        for (int i = 0; i < 32; ++i) {
            int i1 = (i + r1) & 31;
            int i2 = (i + r2) & 31;
            if (is_shr && (i + r3) >= 32) {
                add_xor2(X[i1], X[i2], Z[i]);
                th34c_saves++;
            } else {
                int i3 = is_shr ? (i + r3) : ((i + r3) & 31);
                add_xor3(X[i1], X[i2], X[i3], Z[i]);
            }
        }
    }

    SatWord alloc_from_sword(const sbit::SWord& sw, bool sparse_phase, bool lean_cnf) {
        SatWord w{};
        w.all_equal = true;
        for (int i = 0; i < 32; ++i) {
            uint8_t m = sw.get(i);
            assert(m != 0);
            if (m == 0x1u) {
                w.x[i] = LIT_FALSE; w.xp[i] = LIT_FALSE; w.dx[i] = LIT_FALSE; shared_bits++;
            } else if (m == 0x2u) {
                w.x[i] = LIT_TRUE;  w.xp[i] = LIT_TRUE;  w.dx[i] = LIT_FALSE; shared_bits++;
            } else if (m == 0x4u) {
                w.x[i] = LIT_FALSE; w.xp[i] = LIT_TRUE;  w.dx[i] = LIT_TRUE;  w.all_equal = false;
            } else if (m == 0x8u) {
                w.x[i] = LIT_TRUE;  w.xp[i] = LIT_FALSE; w.dx[i] = LIT_TRUE;  w.all_equal = false;
            } else if (m == 0x3u) {
                int v = new_var();
                w.x[i] = v; w.xp[i] = v; w.dx[i] = LIT_FALSE; shared_bits++;
            } else if (m == 0xCu) {
                int v = new_var();
                w.x[i] = v; w.xp[i] = -v; w.dx[i] = LIT_TRUE; w.all_equal = false;
            } else {
                int vx = new_var(), vxp = new_var();
                w.x[i] = vx; w.xp[i] = vxp; w.all_equal = false;
                if (!lean_cnf) {
                    int vdx = new_var();
                    w.dx[i] = vdx;
                    add_xor2(vx, vxp, vdx);
                    if (sparse_phase) sparse_phase_lits.push_back(-vdx);
                } else {
                    w.dx[i] = 0;
                }

                if (!(m & 0x1u)) add_clause({ vx,  vxp});
                if (!(m & 0x2u)) add_clause({-vx, -vxp});
                if (!(m & 0x4u)) add_clause({ vx, -vxp});
                if (!(m & 0x8u)) add_clause({-vx,  vxp});
            }
        }
        if (sw.has_d && !w.all_equal) {
            emit_add32_const(w.x, sw.mod_d, w.xp);
        }
        return w;
    }

    void compile_solver(const sbit::Solver& S, std::vector<SatWord>& out_words,
                        bool sparse_phase, bool lean_cnf) {
        out_words.resize(S.vars.size());
        for (size_t i = 0; i < S.vars.size(); ++i) {
            out_words[i] = alloc_from_sword(S.vars[i], sparse_phase, lean_cnf);
        }

        for (const auto& c : S.cons) {
            using sbit::ConType;
            if (c.type == ConType::ADD) {
                const auto& X = out_words[c.v[0]];
                const auto& Y = out_words[c.v[1]];
                const auto& Z = out_words[c.v[2]];
                emit_add32(X.x, Y.x, Z.x);
                if (!(X.all_equal && Y.all_equal && Z.all_equal)) {
                    emit_add32(X.xp, Y.xp, Z.xp);
                }
            } else if (c.type == ConType::CH) {
                const auto& E = out_words[c.v[0]];
                const auto& F = out_words[c.v[1]];
                const auto& G = out_words[c.v[2]];
                const auto& Z = out_words[c.v[3]];
                bool eq_all = E.all_equal && F.all_equal && G.all_equal && Z.all_equal;
                for (int i = 0; i < 32; ++i) {
                    add_ch(E.x[i], F.x[i], G.x[i], Z.x[i]);
                    if (!eq_all) {
                        add_ch(E.xp[i], F.xp[i], G.xp[i], Z.xp[i]);
                        if (!lean_cnf) {
                            add_clause({E.dx[i], F.dx[i], G.dx[i], -Z.dx[i]});
                            add_clause({E.dx[i], -F.dx[i], -G.dx[i], Z.dx[i]});
                        }
                    }
                }
            } else if (c.type == ConType::MAJ) {
                const auto& A = out_words[c.v[0]];
                const auto& B = out_words[c.v[1]];
                const auto& C = out_words[c.v[2]];
                const auto& Z = out_words[c.v[3]];
                bool eq_all = A.all_equal && B.all_equal && C.all_equal && Z.all_equal;
                for (int i = 0; i < 32; ++i) {
                    add_maj(A.x[i], B.x[i], C.x[i], Z.x[i]);
                    if (!eq_all) {
                        add_maj(A.xp[i], B.xp[i], C.xp[i], Z.xp[i]);
                        if (!lean_cnf) {
                            add_clause({A.dx[i], B.dx[i], C.dx[i], -Z.dx[i]});
                        }
                    }
                }
            } else {
                const auto& X = out_words[c.v[0]];
                const auto& Z = out_words[c.v[1]];
                int r1, r2, r3;
                bool is_shr = false;
                if      (c.type == ConType::LIN_S0) { r1=2;  r2=13; r3=22; }
                else if (c.type == ConType::LIN_S1) { r1=6;  r2=11; r3=25; }
                else if (c.type == ConType::LIN_s0) { r1=7;  r2=18; r3=3;  is_shr=true; }
                else                                { r1=17; r2=19; r3=10; is_shr=true; }

                emit_lin32(X.x, Z.x, r1, r2, r3, is_shr);
                if (!(X.all_equal && Z.all_equal)) {
                    emit_lin32(X.xp, Z.xp, r1, r2, r3, is_shr);
                    if (!lean_cnf) emit_lin32(X.dx, Z.dx, r1, r2, r3, is_shr);
                }
            }
        }
    }

    static inline uint32_t read_word(CaDiCaL::Solver& sat, const std::array<int, 32>& w) {
        uint32_t v = 0u;
        for (int i = 0; i < 32; ++i) {
            int l = w[i];
            bool b = (l == LIT_TRUE) ? true
                   : (l == LIT_FALSE ? false : (l > 0 ? (sat.val(l) > 0) : (sat.val(-l) <= 0)));
            if (b) v |= (1u << i);
        }
        return v;
    }
};

// -----------------------------------------------------------------------------
// Sinz (2005) Sequential Counter: sum(x) <= K
// -----------------------------------------------------------------------------
static uint64_t emit_at_most_k(CaDiCaL::Solver& sat, int& next_var,
                               const std::vector<int>& x, int K) {
    const int n = static_cast<int>(x.size());
    if (K < 0) { sat.add(0); return 1; }
    if (K == 0) {
        for (int l : x) { sat.add(-l); sat.add(0); }
        return static_cast<uint64_t>(n);
    }
    if (K >= n) return 0;

    uint64_t added = 0;
    auto cl2 = [&](int a, int b) { sat.add(a); sat.add(b); sat.add(0); added++; };
    auto cl3 = [&](int a, int b, int c) { sat.add(a); sat.add(b); sat.add(c); sat.add(0); added++; };

    std::vector<int> s(static_cast<size_t>(n - 1) * static_cast<size_t>(K));
    for (int& v : s) v = next_var++;
    auto S = [&](int i, int j) -> int {
        return s[static_cast<size_t>(i) * static_cast<size_t>(K) + static_cast<size_t>(j)];
    };

    cl2(-x[0], S(0, 0));
    for (int j = 1; j < K; ++j) { sat.add(-S(0, j)); sat.add(0); added++; }

    for (int i = 1; i <= n - 2; ++i) {
        cl2(-x[i], S(i, 0));
        cl2(-S(i - 1, 0), S(i, 0));
        for (int j = 1; j < K; ++j) {
            cl3(-x[i], -S(i - 1, j - 1), S(i, j));
            cl2(-S(i - 1, j), S(i, j));
        }
        cl2(-x[i], -S(i - 1, K - 1));
    }

    cl2(-x[n - 1], -S(n - 2, K - 1));
    return added;
}

struct PortfolioTerminator : public CaDiCaL::Terminator {
    const std::atomic<bool>& stop;
    explicit PortfolioTerminator(const std::atomic<bool>& s) : stop(s) {}
    bool terminate() override { return stop.load(std::memory_order_relaxed); }
};

struct ProgressLearner : public CaDiCaL::Learner {
    std::atomic<uint64_t>& learned_cnt;
    explicit ProgressLearner(std::atomic<uint64_t>& c) : learned_cnt(c) {}
    bool learning(int) override {
        learned_cnt.fetch_add(1u, std::memory_order_relaxed);
        return false;
    }
    void learn(int) override {}
};

struct alignas(64) WorkerState {
    std::atomic<uint64_t> learned{0};
    std::atomic<int> cur_k{-2};
};

static void cpu_verify_hybrid_hit(
    const HybridHit& hit,
    const State8& base_SkL,
    const std::array<uint32_t, 16>& base_W,
    const std::array<uint32_t, 16>& base_Wp,
    const std::array<uint32_t, 32>& nb_word,
    const std::array<uint32_t, 32>& nb_mask,
    uint32_t nb_count,
    uint32_t kL,
    uint32_t free_prefix_kL,
    uint32_t base_seed,
    bool verbose
) {
    uint32_t rng = (hit.gid + 1u) * 0x9E3779B9u ^ (base_seed * 0x85EBCA6Bu);
    if (rng == 0u) rng = 0x12345678u;
    for (uint32_t s = 0; s < hit.iter * 12u; ++s) xorshift32(rng);

    uint32_t W[40], Wp[40];
    for (int t = 0; t < 16; ++t) { W[t] = base_W[t]; Wp[t] = base_Wp[t]; }
    for (int t = 0; t < 11; ++t) {
        uint32_t rv = xorshift32(rng);
        if (free_prefix_kL != 0u && static_cast<uint32_t>(t) < kL) {
            W[t] = rv; Wp[t] = rv;
        }
    }
    uint32_t nb_bits = xorshift32(rng);
    for (uint32_t k = 0; k < nb_count; ++k) {
        if ((nb_bits >> k) & 1u) {
            W[nb_word[k]]  ^= nb_mask[k];
            Wp[nb_word[k]] ^= nb_mask[k];
        }
    }
    for (uint32_t t = 16; t < hit.round_idx; ++t) {
        W[t]  = sbit::sigma1(W[t - 2])  + W[t - 7]  + sbit::sigma0(W[t - 15])  + W[t - 16];
        Wp[t] = sbit::sigma1(Wp[t - 2]) + Wp[t - 7] + sbit::sigma0(Wp[t - 15]) + Wp[t - 16];
    }

    State8 IV = base_SkL;
    for (int t = static_cast<int>(kL) - 1; t >= 0; --t) bwd_round_cpu(IV, K_SHA256[t] + W[t]);

    State8 sa = IV, sb = IV;
    for (uint32_t t = 0; t < hit.round_idx; ++t) {
        fwd_round_cpu(sa, K_SHA256[t] + W[t]);
        fwd_round_cpu(sb, K_SHA256[t] + Wp[t]);
    }
    uint32_t dm = 0;
    for (int i = 0; i < 8; ++i) {
        dm += static_cast<uint32_t>(__builtin_popcount((sa[i] + IV[i]) ^ (sb[i] + IV[i])));
    }
    assert(dm == hit.hw);

    if (verbose) {
        std::printf("\n=== [CPU INDEPENDENT FIPS 180-4 VERIFICATION: %u-ROUND SFS %s | DM_HW=%u/256] ===\n",
                    hit.round_idx, (dm == 0u) ? "EXACT COLLISION!" : "NEAR-COLLISION", dm);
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

static inline bool intersect_signed_word(sbit::SWord& sw, uint32_t pm, uint32_t nm) {
    assert((pm & nm) == 0u);
    uint32_t eq = ~(pm | nm);
    sw.m[0] &= eq;
    sw.m[1] &= eq;
    sw.m[2] &= pm;
    sw.m[3] &= nm;
    if (sw.is_contradiction()) return false;
    bool dummy = false;
    return sw.set_mod_diff(pm - nm, dummy);
}

struct LoadedTrail {
    bool active = false;
    int R = 0, kL = 0, kR = 0, anchor_mode = 0;
    std::array<bool, 32> hasW{};
    std::array<uint32_t, 32> pW{}, nW{};
    std::array<bool, 40> hasS{};
    std::array<uint32_t, 40> pA{}, nA{}, pE{}, nE{};
};

static bool load_signed_trail(const std::string& path, LoadedTrail& tr) {
    std::ifstream ifs(path);
    if (!ifs) return false;
    std::string tag;
    if (!(ifs >> tag) || tag != "SIGNED_TRAIL_V2") return false;
    if (!(ifs >> tr.R >> tr.kL >> tr.kR >> tr.anchor_mode)) return false;
    tr.active = true;
    constexpr int OFF = 4;
    std::string kind;
    while (ifs >> kind) {
        if (kind == "W") {
            int t; uint32_t pw, nw;
            if (!(ifs >> t >> std::hex >> pw >> nw >> std::dec)) break;
            if (t >= 0 && t < 32) { tr.hasW[t] = true; tr.pW[t] = pw; tr.nW[t] = nw; }
        } else if (kind == "S") {
            int t; uint32_t pa, na, pe, ne;
            if (!(ifs >> t >> std::hex >> pa >> na >> pe >> ne >> std::dec)) break;
            if (t + OFF >= 0 && t + OFF < 40) {
                tr.hasS[t + OFF] = true;
                tr.pA[t + OFF] = pa; tr.nA[t + OFF] = na;
                tr.pE[t + OFF] = pe; tr.nE[t + OFF] = ne;
            }
        }
    }
    return true;
}

int main(int argc, char** argv) {
    InvSigma0 inv_s0;
    inv_s0.init();

    // Usage 1 (Guided Trail Mode):
    //   ./sfs_hybrid <file.trail> [relax:0=full|1=mod_d|2=state_full|3=state_mod] [seed] [run_gpu:1|0] [threads:0=auto]
    // Usage 2 (Semi-Bijective v4.2 Mode):
    //   ./sfs_hybrid <R:16..32> <kL> <kR> [seed] [run_gpu:1|0] [anchor:0|1|2|4] [threads:0=auto] [max_hw:-1|0|K] [sb3_mode:0=Thm32|1=3A|2=3B|3=3C]
    LoadedTrail trail;
    int relax_mode  = 0;
    int R           = 18, kL = 4, kR = 2;
    uint32_t seed   = 2026u;
    int run_gpu     = 1;
    int anchor_mode = 2;
    int req_threads = 0;
    int max_hw      = 0;
    int sb3_mode    = 0;

    if (argc > 1 && load_signed_trail(argv[1], trail)) {
        R           = trail.R;
        kL          = trail.kL;
        kR          = trail.kR;
        anchor_mode = trail.anchor_mode;
        relax_mode  = (argc > 2) ? std::atoi(argv[2]) : 0;
        seed        = (argc > 3) ? static_cast<uint32_t>(std::atoi(argv[3])) : 2026u;
        run_gpu     = (argc > 4) ? std::atoi(argv[4]) : 1;
        req_threads = (argc > 5) ? std::atoi(argv[5]) : 0;
        max_hw      = 0;
        sb3_mode    = 0;
        std::printf("[Trail Loaded] %s | relax=%d\n", argv[1], relax_mode);
    } else {
        R           = (argc > 1) ? std::atoi(argv[1]) : 18;
        kL          = (argc > 2) ? std::atoi(argv[2]) : 4;
        kR          = (argc > 3) ? std::atoi(argv[3]) : 2;
        seed        = (argc > 4) ? static_cast<uint32_t>(std::atoi(argv[4])) : 2026u;
        run_gpu     = (argc > 5) ? std::atoi(argv[5]) : 1;
        anchor_mode = (argc > 6) ? std::atoi(argv[6]) : 2;
        req_threads = (argc > 7) ? std::atoi(argv[7]) : 0;
        max_hw      = (argc > 8) ? std::atoi(argv[8]) : 0;
        sb3_mode    = (argc > 9) ? std::atoi(argv[9]) : 0;
    }

    if (R < 16 || R > 32 || kL < 0 || kL > 11 || kR < 0 || (kL + kR) >= R - 8) {
        std::printf("Usage: ./sfs_hybrid <R:16..32> <kL:0..11> <kR> [seed] [run_gpu] [anchor:0|1|2|4] [threads:0] [max_hw:-1|0|K] [sb3_mode:0..3]\n");
        return 1;
    }
    sb3_mode = std::max(0, std::min(3, sb3_mode));

    int hw_cores = static_cast<int>(std::thread::hardware_concurrency());
    if (hw_cores < 1) hw_cores = 4;
    int n_threads = (req_threads > 0) ? req_threads : hw_cores;
    n_threads = std::max(1, std::min(n_threads, 64));

    const int t_start      = kL;
    const int t_end        = R - 1 - kR;
    const bool tail_split  = (anchor_mode == 4);
    const int t_split      = tail_split ? (t_end - 6) : (t_end + 1);
    const uint32_t DW_STAR = 0x02100040u; // sub_3=0x02100040, c_b=0 (NAF weight 3)
    if (tail_split && t_split < t_start + 4) {
        std::printf("Error: anchor=4 requires t_end-6 >= kL+4\n");
        return 1;
    }

    const bool free_prefix = (t_end <= 15);
    const bool lean_cnf    = (max_hw == 0);
    const uint32_t MSB     = 0x80000000u;

    // -------------------------------------------------------------------------
    // Track 3 semi-bijective limits (Theorem 3.2 and Theorem 3.3)
    // -------------------------------------------------------------------------
    const int t_u_max         = std::min({t_end, kL + 14, 24});
    const int j_bijective_max = (t_u_max >= 16) ? (t_u_max - 16) : -1;

    // Theorem 3.2 (Prefix-Boundary Semi-Bijection): t* = kL + 15 <= t_end and 1 <= kL <= 9
    const int t_star     = kL + 15;
    const bool use_thm32 = (kL >= 1 && kL <= 9 && t_star <= t_end);
    const int j_elim_max = use_thm32 ? (kL - 1) : j_bijective_max;

    // Theorem 3.3 (State-Absorbing sigma0^-1 Semi-Bijection): t** = kL + 16 == R - 1 and kL <= 7
    const int t_star2     = kL + 16;
    const bool use_thm33  = (!trail.active && sb3_mode > 0 && kL >= 0 && kL <= 7 && t_star2 == (R - 1));
    const uint32_t dW1_33 = (sb3_mode == 1) ? 0u : ((sb3_mode == 2) ? MSB : 1u);
    const uint32_t Y1_33  = (sb3_mode == 1) ? 0u : ((sb3_mode == 2) ? 0x11002000u : 0x02004000u);

    static const char* SB3_NAMES[4] = {"OFF", "3A(dW=0)", "3B(dW=MSB)", "3C(dW=+1)"};

    std::printf("================================================================================\n");
    std::printf("[ShadowNAF Hybrid v4.2] R=%d | kL=%d, kR=%d | Active=[%d..%d] (%d rounds) | Anchor=%d | Threads=%d | MaxHW=%s\n",
                R, kL, kR, t_start, t_end, t_end - t_start + 1, anchor_mode, n_threads,
                (max_hw < 0) ? "AUTO-STAGED" : (max_hw == 0 ? "UNLIMITED" : std::to_string(max_hw).c_str()));

    // -------------------------------------------------------------------------
    // LAYER 1: sbit_core + ShadowNAF + Bijective / Semi-Bijective U_t (Thm 3.2 & 3.3)
    // -------------------------------------------------------------------------
    sbit::Tables T;
    T.init();
    sbit::Solver S(T);

    constexpr int OFF = 4;
    int vA[40], vE[40];
    for (int i = 0; i < 40; ++i) { vA[i] = -1; vE[i] = -1; }

    const int state_hi = tail_split ? t_split : (t_end + 1);
    for (int t = t_start - 3; t <= state_hi; ++t) {
        sbit::SWord initA = sbit::SWord::any();
        sbit::SWord initE = sbit::SWord::any();
        if (tail_split) {
            if (t <= t_start) {
                initA = sbit::SWord::from_xor_diff(0u);
                initE = sbit::SWord::from_xor_diff(0u);
            } else if (t == t_split - 1) {
                initA = sbit::SWord::from_xor_diff(MSB);
                initE = sbit::SWord::from_xor_diff(0u);
            } else if (t == t_split || t == t_split - 2 || t == t_split - 3) {
                initA = sbit::SWord::from_xor_diff(0u);
                initE = sbit::SWord::from_xor_diff(0u);
            } else if (t == t_split - 4 && t > t_start) {
                // Synthesis #4 (A4.5 Backward-Mirror Lock): d = A[t_split-4] -> bits 0..8 equal, bit 9 active
                initA.m[2] &= ~0x1FFu;
                initA.m[3] &= ~0x1FFu;
                initA.m[0] &= ~(1u << 9);
                initA.m[1] &= ~(1u << 9);
            }
        } else {
            bool zero_diff = (t <= t_start) || (t >= t_end - 2);
            initA = zero_diff ? sbit::SWord::from_xor_diff(0u) : sbit::SWord::any();
            initE = zero_diff ? sbit::SWord::from_xor_diff(0u) : sbit::SWord::any();
            if (anchor_mode == 2) {
                if (t == t_end - 4 || t == t_end - 5 || t == t_end - 6) initA = sbit::SWord::from_xor_diff(0u);
                if (t == t_end - 4 || t == t_end - 5)                   initE = sbit::SWord::from_xor_diff(0u);
            }
        }
        vA[t + OFF] = S.add_var(initA);
        if (!(use_thm33 && (t == t_start - 2 || t == t_start - 3))) {
            vE[t + OFF] = S.add_var(initE);
        }
    }

    int vW[32], vU[32];
    bool u_decoupled[32], u_absorbed_s1[32];
    for (int t = 0; t < 32; ++t) {
        vW[t] = -1; vU[t] = -1;
        u_decoupled[t] = false; u_absorbed_s1[t] = false;
    }

    int vV_33   = -1; // Theorem 3.3: V = sigma0(W[kL+1])
    int vUh_33  = -1; // Theorem 3.3: u_h = h_kL + S1(E_kL) + Ch_kL + K_kL
    int vHW1_33 = -1; // Theorem 3.3: HW_{kL+1} = g_kL + W[kL+1]

    for (int t = t_start; t <= t_end; ++t) {
        if (use_thm33 && t == kL + 1) continue;
        sbit::SWord initW = sbit::SWord::any();
        if (tail_split) {
            if (t == t_end) {
                initW = sbit::SWord::from_xor_diff(MSB);
            } else if (t == t_split + 3) {
                bool dummy = false;
                initW.set_mod_diff(DW_STAR, dummy);
            } else if (t >= t_split) {
                initW = sbit::SWord::from_xor_diff(0u);
            }
        } else {
            if (t == t_end && (anchor_mode == 0 || anchor_mode == 2))        initW = sbit::SWord::from_xor_diff(MSB);
            else if (anchor_mode == 2 && (t == t_end - 1 || t == t_end - 2)) initW = sbit::SWord::from_xor_diff(0u);
        }
        vW[t] = S.add_var(initW);
    }

    auto ensure_prefix_W = [&](int idx) -> int {
        assert(idx >= 0 && idx < t_start);
        assert(idx > j_elim_max);
        if (vW[idx] < 0) vW[idx] = S.add_var(sbit::SWord::from_xor_diff(0u));
        return vW[idx];
    };

    auto is_w_static_zero = [&](int idx) -> bool {
        if (idx < t_start || idx > t_end) return true;
        if (use_thm33 && idx == kL + 1) return (dW1_33 == 0u);
        int vid = vW[idx];
        return (vid >= 0) && S.vars[vid].has_d && (S.vars[vid].mod_d == 0u);
    };

    auto is_w_static_msb = [&](int idx) -> bool {
        if (idx < t_start || idx > t_end) return false;
        if (use_thm33 && idx == kL + 1) return (dW1_33 == MSB);
        int vid = vW[idx];
        return (vid >= 0) && S.vars[vid].has_d && (S.vars[vid].mod_d == MSB);
    };

    auto constrain_terms_diff = [&](const std::vector<int>& terms, uint32_t D) -> bool {
        if (terms.empty()) return (D == 0u);
        if (terms.size() == 1) {
            bool dummy = false;
            return S.vars[terms[0]].set_mod_diff(D, dummy);
        }
        int tgt = S.add_var(sbit::SWord::from_xor_diff(D));
        if (terms.size() == 2) {
            S.add_con(sbit::ConType::ADD, terms[0], terms[1], tgt);
        } else if (terms.size() == 3) {
            int p1 = S.add_var();
            S.add_con(sbit::ConType::ADD, terms[0], terms[1], p1);
            S.add_con(sbit::ConType::ADD, p1, terms[2], tgt);
        } else if (terms.size() == 4) {
            int p1 = S.add_var(), p2 = S.add_var();
            S.add_con(sbit::ConType::ADD, terms[0], terms[1], p1);
            S.add_con(sbit::ConType::ADD, terms[2], terms[3], p2);
            S.add_con(sbit::ConType::ADD, p1, p2, tgt);
        } else {
            assert(false);
        }
        return true;
    };

    bool ok_build = true;
    int cnt_u_comp = 0, cnt_decoupled = 0, cnt_sink = 0;

    // Message schedule W[R-1 .. 16] (reverse order + Theorem 3.3 + Theorem 3.2 + Bijective U_t)
    for (int t = R - 1; t >= 16 && ok_build; --t) {
        if (use_thm33 && t == t_star2) {
            // --- THEOREM 3.3: t** = kL + 16 == R - 1 ---
            if (t > t_end) {
                cnt_sink++;
                std::vector<int> terms;
                if (!is_w_static_zero(t - 2)) {
                    int s1 = S.add_var();
                    S.add_con(sbit::ConType::LIN_s1, vW[t - 2], s1);
                    terms.push_back(s1);
                }
                if (!is_w_static_zero(t - 7)) terms.push_back(vW[t - 7]);
                if (!is_w_static_zero(kL))    terms.push_back(vW[kL]);
                if (sb3_mode >= 2) {
                    vV_33 = S.add_var(sbit::SWord::from_xor_diff(Y1_33));
                    terms.push_back(vV_33);
                }
                ok_build = constrain_terms_diff(terms, 0u);
            } else if (tail_split && sb3_mode == 1) {
                // Synthesis #1 + Theorem 3.3A (dW[kL+1]=0, dV=0): t**=t_end fully decoupled
                std::vector<int> terms;
                if (!is_w_static_zero(t - 2)) {
                    int s1 = S.add_var();
                    S.add_con(sbit::ConType::LIN_s1, vW[t - 2], s1);
                    terms.push_back(s1);
                }
                if (!is_w_static_zero(t - 7)) terms.push_back(vW[t - 7]);
                if (!is_w_static_zero(kL))    terms.push_back(vW[kL]);
                ok_build = constrain_terms_diff(terms, MSB);
            } else {
                // Active (t** == t_end): W[t**] = sigma1(W[t**-2]) + W[t**-7] + W[kL] + V
                vV_33 = S.add_var(sbit::SWord::from_xor_diff(Y1_33));
                int s1 = S.add_var(), p1 = S.add_var(), p2 = S.add_var();
                S.add_con(sbit::ConType::LIN_s1, vW[t - 2], s1);
                S.add_con(sbit::ConType::ADD, s1, vW[t - 7], p1);
                S.add_con(sbit::ConType::ADD, vW[kL], vV_33, p2);
                S.add_con(sbit::ConType::ADD, p1, p2, vW[t]);
            }
        } else if (t > t_end) {
            cnt_sink++;
            std::vector<int> terms;
            if (!is_w_static_zero(t - 2)) {
                int s1 = S.add_var();
                S.add_con(sbit::ConType::LIN_s1, vW[t - 2], s1);
                terms.push_back(s1);
            }
            if (!is_w_static_zero(t - 7)) terms.push_back(vW[t - 7]);
            if (!is_w_static_zero(t - 15)) {
                int s0 = S.add_var();
                S.add_con(sbit::ConType::LIN_s0, vW[t - 15], s0);
                terms.push_back(s0);
            }
            if (!is_w_static_zero(t - 16)) terms.push_back(vW[t - 16]);
            ok_build = constrain_terms_diff(terms, 0u);
        } else if (use_thm32 && t == t_star) {
            // --- THEOREM 3.2: t* = kL + 15 <= t_end (W[kL-1] and P2(t*) fully eliminated) ---
            bool dec_zero = is_w_static_zero(t);
            bool dec_msb  = is_w_static_msb(t);
            if (dec_zero || dec_msb) {
                u_decoupled[t] = true;
                cnt_decoupled++;
                uint32_t D = dec_zero ? 0u : MSB;
                std::vector<int> terms;
                if (!is_w_static_zero(t - 2)) {
                    int s1 = S.add_var();
                    S.add_con(sbit::ConType::LIN_s1, vW[t - 2], s1);
                    terms.push_back(s1);
                }
                if (!is_w_static_zero(t - 7)) terms.push_back(vW[t - 7]);
                if (!is_w_static_zero(kL)) {
                    int s0 = S.add_var();
                    S.add_con(sbit::ConType::LIN_s0, vW[kL], s0);
                    terms.push_back(s0);
                }
                ok_build = constrain_terms_diff(terms, D);
            } else {
                int s0 = S.add_var();
                S.add_con(sbit::ConType::LIN_s0, vW[kL], s0);
                int q  = S.add_var();
                int u  = S.add_var(sbit::SWord::from_xor_diff(0u));
                vU[t] = u;
                if (is_w_static_zero(t - 2)) {
                    u_absorbed_s1[t] = true;
                    S.add_con(sbit::ConType::ADD, vW[t - 7], s0, q);
                } else {
                    int s1 = S.add_var(), p1 = S.add_var();
                    S.add_con(sbit::ConType::LIN_s1, vW[t - 2], s1);
                    S.add_con(sbit::ConType::ADD, s1, vW[t - 7], p1);
                    S.add_con(sbit::ConType::ADD, p1, s0, q);
                }
                S.add_con(sbit::ConType::ADD, q, u, vW[t]);
            }
        } else if (t <= t_u_max) {
            cnt_u_comp++;
            bool dec_zero = is_w_static_zero(t);
            bool dec_msb  = is_w_static_msb(t);

            if (dec_zero || dec_msb) {
                u_decoupled[t] = true;
                cnt_decoupled++;
                uint32_t D = dec_zero ? 0u : MSB;
                std::vector<int> terms;
                if (!is_w_static_zero(t - 2)) {
                    int s1 = S.add_var();
                    S.add_con(sbit::ConType::LIN_s1, vW[t - 2], s1);
                    terms.push_back(s1);
                }
                if (!is_w_static_zero(t - 7)) terms.push_back(vW[t - 7]);
                ok_build = constrain_terms_diff(terms, D);
            } else if (is_w_static_zero(t - 2) && (t - 7 >= t_start)) {
                u_absorbed_s1[t] = true;
                int u = S.add_var(sbit::SWord::from_xor_diff(0u));
                vU[t] = u;
                S.add_con(sbit::ConType::ADD, vW[t - 7], u, vW[t]);
            } else {
                int w_m2 = (t - 2 < t_start) ? ensure_prefix_W(t - 2) : vW[t - 2];
                int w_m7 = (t - 7 < t_start) ? ensure_prefix_W(t - 7) : vW[t - 7];
                int s1 = S.add_var(), p1 = S.add_var();
                int u  = S.add_var(sbit::SWord::from_xor_diff(0u));
                vU[t] = u;
                S.add_con(sbit::ConType::LIN_s1, w_m2, s1);
                S.add_con(sbit::ConType::ADD, s1, w_m7, p1);
                S.add_con(sbit::ConType::ADD, p1, u, vW[t]);
            }
        } else {
            int w_m2  = (t - 2  < t_start) ? ensure_prefix_W(t - 2)  : vW[t - 2];
            int w_m7  = (t - 7  < t_start) ? ensure_prefix_W(t - 7)  : vW[t - 7];
            int w_m15 = (t - 15 < t_start) ? ensure_prefix_W(t - 15) : vW[t - 15];
            int w_m16 = (t - 16 < t_start) ? ensure_prefix_W(t - 16) : vW[t - 16];
            int s1 = S.add_var(), s0 = S.add_var(), p1 = S.add_var(), p2 = S.add_var();
            S.add_con(sbit::ConType::LIN_s1, w_m2,  s1);
            S.add_con(sbit::ConType::LIN_s0, w_m15, s0);
            S.add_con(sbit::ConType::ADD, s1, w_m7,  p1);
            S.add_con(sbit::ConType::ADD, s0, w_m16, p2);
            S.add_con(sbit::ConType::ADD, p1, p2, vW[t]);
        }
    }

    // Active compression bridge: anchor==4 delegates last 7 rounds to GPU
    const int comp_end = tail_split ? (t_split - 1) : t_end;
    for (int t = t_start; t <= comp_end && ok_build; ++t) {
        int a = vA[t + OFF], b = vA[t - 1 + OFF], c = vA[t - 2 + OFF], d = vA[t - 3 + OFF];
        int e = vE[t + OFF], f = vE[t - 1 + OFF], g = vE[t - 2 + OFF], h = vE[t - 3 + OFF];

        int s0 = S.add_var(), mj = S.add_var(), t2 = S.add_var();
        S.add_con(sbit::ConType::LIN_S0, a, s0);
        S.add_con(sbit::ConType::MAJ, a, b, c, mj);
        S.add_con(sbit::ConType::ADD, s0, mj, t2);

        int t1 = S.add_var();
        if (use_thm33 && t == t_start) {
            // Theorem 3.3 (Round kL): h_kL, S1(e_kL), Ch(e_kL,f_kL,g_kL), K_kL -> single eq vUh_33
            vUh_33 = S.add_var(sbit::SWord::from_xor_diff(0u));
            S.add_con(sbit::ConType::ADD, vW[t], vUh_33, t1);
        } else {
            int s1 = S.add_var(), ch = S.add_var();
            int kv = S.add_var(sbit::SWord::from_const(K_SHA256[t]));
            int hw = -1;
            if (use_thm33 && t == t_start + 1) {
                // Theorem 3.3 (Round kL+1): g_kL + W[kL+1] -> single variable vHW1_33 (mod_d = dW1_33)
                if (sb3_mode == 1)      hw = S.add_var(sbit::SWord::from_xor_diff(0u));
                else if (sb3_mode == 2) hw = S.add_var(sbit::SWord::from_xor_diff(MSB));
                else {
                    sbit::SWord sw_hw = sbit::SWord::any();
                    bool dummy = false;
                    ok_build = sw_hw.set_mod_diff(1u, dummy);
                    hw = S.add_var(sw_hw);
                }
                vHW1_33 = hw;
            } else {
                hw = S.add_var();
                S.add_con(sbit::ConType::ADD, h, vW[t], hw);
            }
            int p1 = S.add_var(), p2 = S.add_var();
            S.add_con(sbit::ConType::LIN_S1, e, s1);
            S.add_con(sbit::ConType::CH, e, f, g, ch);
            S.add_con(sbit::ConType::ADD, s1, ch, p1);
            S.add_con(sbit::ConType::ADD, p1, kv, p2);
            S.add_con(sbit::ConType::ADD, hw, p2, t1);
        }

        S.add_con(sbit::ConType::ADD, d, t1, vE[t + 1 + OFF]);
        S.add_con(sbit::ConType::ADD, t1, t2, vA[t + 1 + OFF]);
    }

    auto tp0 = std::chrono::high_resolution_clock::now();
    bool ok_inj = ok_build;
    if (trail.active && ok_inj) {
        int inj_hi = tail_split ? (t_split - 1) : (t_end - 3);
        for (int t = t_start + 1; t <= inj_hi && ok_inj; ++t) {
            if (!trail.hasS[t + OFF]) continue;
            bool dummy = false;
            if (relax_mode == 0 || relax_mode == 2) {
                if (!intersect_signed_word(S.vars[vA[t + OFF]], trail.pA[t + OFF], trail.nA[t + OFF])) ok_inj = false;
                if (!intersect_signed_word(S.vars[vE[t + OFF]], trail.pE[t + OFF], trail.nE[t + OFF])) ok_inj = false;
            } else {
                if (!S.vars[vA[t + OFF]].set_mod_diff(trail.pA[t + OFF] - trail.nA[t + OFF], dummy)) ok_inj = false;
                if (!S.vars[vE[t + OFF]].set_mod_diff(trail.pE[t + OFF] - trail.nE[t + OFF], dummy)) ok_inj = false;
            }
        }
        if (relax_mode == 0 || relax_mode == 1) {
            for (int t = t_start; t <= t_end && ok_inj; ++t) {
                if (!trail.hasW[t] || vW[t] < 0) continue;
                bool dummy = false;
                if (relax_mode == 0) {
                    if (!intersect_signed_word(S.vars[vW[t]], trail.pW[t], trail.nW[t])) ok_inj = false;
                } else {
                    if (!S.vars[vW[t]].set_mod_diff(trail.pW[t] - trail.nW[t], dummy)) ok_inj = false;
                }
            }
        }
    }
    bool ok0 = ok_inj && S.propagate();
    auto tp1 = std::chrono::high_resolution_clock::now();

    int n_prefix_in_sat = 0;
    for (int j = 0; j < t_start; ++j) if (vW[j] >= 0) n_prefix_in_sat++;

    std::printf("[v4.2 SemiBijective] LeanCNF=%s | U_comp=%d (Decoupled:%d) | Thm32=%s | Thm33=%s | EliminatedW=[0..%d] | PrefixSAT:%d/%d | Sink:%d\n",
                lean_cnf ? "ON" : "OFF", cnt_u_comp, cnt_decoupled,
                use_thm32 ? "ON(t*=kL+15)" : "OFF",
                use_thm33 ? SB3_NAMES[sb3_mode] : "OFF",
                j_elim_max, n_prefix_in_sat, t_start, cnt_sink);
    std::printf("[Layer 1: ShadowNAF] Propagation: %s (%.2f ms) | Steps:%llu | A4Inv:%llu | GF2:%llu | Mod:%llu\n",
                ok0 ? "OK" : "UNSAT!",
                std::chrono::duration<double, std::milli>(tp1 - tp0).count(),
                static_cast<unsigned long long>(S.prop_steps),
                static_cast<unsigned long long>(S.a4inv_hits),
                static_cast<unsigned long long>(S.gf2_prunes),
                static_cast<unsigned long long>(S.mod_prunes));
    if (!ok0) return 1;

    // -------------------------------------------------------------------------
    // LAYER 2: In-memory CNF + multi-core CaDiCaL 3.1.0
    // -------------------------------------------------------------------------
    CnfBuffer cnf;
    std::vector<SatWord> sat_words;
    cnf.compile_solver(S, sat_words, /*sparse_phase=*/!lean_cnf, lean_cnf);

    // anchor==4: bit-0 precondition (a0[31] == c0[31]) -> p_state improves from 2^-8 to 2^-7
    if (tail_split) {
        int a0_msb = sat_words[vA[t_split + OFF]].x[31];
        int c0_msb = sat_words[vA[t_split - 2 + OFF]].x[31];
        cnf.add_clause({-a0_msb,  c0_msb});
        cnf.add_clause({ a0_msb, -c0_msb});
    }

    // Theorem 3.3C parity constraint: (sigma0^{-1}(V) & 1) == 0
    if (use_thm33 && sb3_mode == 3 && vV_33 >= 0) {
        std::vector<int> par_lits;
        for (int b = 0; b < 32; ++b) {
            if ((inv_s0.row0_mask >> b) & 1u) par_lits.push_back(sat_words[vV_33].x[b]);
        }
        cnf.emit_parity_zero(par_lits);
    }

    if (anchor_mode == 1) {
        const auto& wt = sat_words[vW[t_end]];
        std::vector<int> nz;
        bool already_nz = false;
        for (int i = 0; i < 32; ++i) {
            if (wt.x[i] == wt.xp[i]) continue;
            if (wt.x[i] == -wt.xp[i]) { already_nz = true; break; }
            int d = wt.dx[i];
            if (d == 0) { d = cnf.new_var(); cnf.add_xor2(wt.x[i], wt.xp[i], d); }
            if (d == CnfBuffer::LIT_TRUE) { already_nz = true; break; }
            if (d != CnfBuffer::LIT_FALSE) nz.push_back(d);
        }
        if (!already_nz) {
            for (int l : nz) cnf.clauses.push_back(l);
            cnf.clauses.push_back(0);
            cnf.clause_count++;
        }
    }

    std::vector<int> free_state_dx_lits;
    int fixed_state_dx_ones = 0;
    if (!lean_cnf) {
        int dx_hi = tail_split ? (t_split - 1) : (t_end - 3);
        for (int t = t_start + 1; t <= dx_hi; ++t) {
            for (int vid : {vA[t + OFF], vE[t + OFF]}) {
                const auto& sw = sat_words[vid];
                for (int i = 0; i < 32; ++i) {
                    int l = sw.dx[i];
                    if (l == CnfBuffer::LIT_TRUE) fixed_state_dx_ones++;
                    else if (l != CnfBuffer::LIT_FALSE && l != 0) free_state_dx_lits.push_back(l);
                }
            }
        }
    }

    std::printf("[Layer 2: CNF+Portfolio] BaseVars:%d | BaseClauses:%llu | Shared:%llu | Th34c:%llu | XorDiff:%llu\n",
                cnf.next_var - 1,
                static_cast<unsigned long long>(cnf.clause_count),
                static_cast<unsigned long long>(cnf.shared_bits),
                static_cast<unsigned long long>(cnf.th34c_saves),
                static_cast<unsigned long long>(cnf.xordiff_links));
    if (!lean_cnf) {
        std::printf("  [Cardinality Target] Active state A/E free dx bits: %zu (+%d fixed active bits)\n",
                    free_state_dx_lits.size(), fixed_state_dx_ones);
    }
    std::fflush(stdout);

    const std::vector<int> auto_k_queue = {4, 6, 8, 10, 12, 16, 20, 24, 28, 32, 40, 48, 64, 80, 96, 0};
    std::atomic<size_t> k_cursor{0};

    std::atomic<bool> stop_all{false};
    std::atomic<bool> true_unsat{false};
    std::atomic<int>  winner_tid{-1};
    std::atomic<int>  finished_threads{0};
    std::vector<WorkerState> wstats(static_cast<size_t>(n_threads));

    std::array<uint32_t, 32> sat_W{}, sat_Wp{}, sat_U{};
    uint32_t sat_V_33 = 0u, sat_Uh_33 = 0u, sat_HW1_33 = 0u, sat_HW1p_33 = 0u;
    State8 base_SkL{};
    int winner_k = 0;
    int winner_profile = 0;
    uint32_t winner_seed = seed;
    int winner_state_hw = 0;
    std::mutex print_mtx;

    auto ts0 = std::chrono::steady_clock::now();

    auto worker_fn = [&](int tid) {
        int attempt = 0;
        while (!stop_all.load(std::memory_order_relaxed)) {
            int my_k = 0;
            if (max_hw > 0)       my_k = max_hw;
            else if (max_hw == 0) my_k = 0;
            else {
                if (tid == 0) my_k = 0;
                else {
                    size_t idx = k_cursor.fetch_add(1u, std::memory_order_relaxed);
                    my_k = (idx < auto_k_queue.size()) ? auto_k_queue[idx] : 0;
                }
            }
            wstats[static_cast<size_t>(tid)].cur_k.store(my_k, std::memory_order_relaxed);

            CaDiCaL::Solver sat;
            sat.set("quiet", 1);

            int profile = (tid + attempt) % 4;
            if (profile == 0)      sat.configure("sat");
            else if (profile == 1) sat.configure("default");
            else if (profile == 2) { sat.configure("sat"); sat.set("phase", 0); }
            else                   { sat.configure("default"); sat.set("rephase", 0); }

            static constexpr int RESTART_INTS[4] = {2, 10, 50, 200};
            sat.set("restartint", RESTART_INTS[(tid / 4 + attempt) % 4]);

            uint32_t my_seed = seed + static_cast<uint32_t>(tid) * 10007u + static_cast<uint32_t>(attempt) * 99991u;
            sat.set("seed", static_cast<int>(my_seed & 0x7FFFFFFFu));

            for (int lit : cnf.clauses) sat.add(lit);

            int local_next_var = cnf.next_var;
            if (my_k > 0 && !free_state_dx_lits.empty()) {
                emit_at_most_k(sat, local_next_var, free_state_dx_lits, my_k);
            }
            for (int plit : cnf.sparse_phase_lits) sat.phase(plit);

            PortfolioTerminator term(stop_all);
            ProgressLearner learner(wstats[static_cast<size_t>(tid)].learned);
            sat.connect_terminator(&term);
            sat.connect_learner(&learner);

            auto wt0 = std::chrono::steady_clock::now();
            int res = sat.solve();
            auto wt1 = std::chrono::steady_clock::now();

            sat.disconnect_learner();
            sat.disconnect_terminator();

            if (res == 10) {
                int expected = -1;
                if (winner_tid.compare_exchange_strong(expected, tid)) {
                    for (int t = 0; t <= t_end; ++t) {
                        if (vW[t] >= 0) {
                            sat_W[t]  = CnfBuffer::read_word(sat, sat_words[vW[t]].x);
                            sat_Wp[t] = CnfBuffer::read_word(sat, sat_words[vW[t]].xp);
                        } else if (t > j_elim_max && !(use_thm33 && t == kL + 1)) {
                            uint32_t fw = 0x10203040u ^ (my_seed * static_cast<uint32_t>(t + 1));
                            sat_W[t] = fw; sat_Wp[t] = fw;
                        }
                    }
                    for (int t = 16; t < R; ++t) {
                        if (vU[t] >= 0) sat_U[t] = CnfBuffer::read_word(sat, sat_words[vU[t]].x);
                    }
                    if (use_thm33) {
                        if (vV_33 >= 0) sat_V_33 = CnfBuffer::read_word(sat, sat_words[vV_33].x);
                        sat_Uh_33   = CnfBuffer::read_word(sat, sat_words[vUh_33].x);
                        sat_HW1_33  = CnfBuffer::read_word(sat, sat_words[vHW1_33].x);
                        sat_HW1p_33 = CnfBuffer::read_word(sat, sat_words[vHW1_33].xp);
                    }

                    base_SkL[0] = CnfBuffer::read_word(sat, sat_words[vA[t_start     + OFF]].x);
                    base_SkL[1] = CnfBuffer::read_word(sat, sat_words[vA[t_start - 1 + OFF]].x);
                    base_SkL[2] = CnfBuffer::read_word(sat, sat_words[vA[t_start - 2 + OFF]].x);
                    base_SkL[3] = CnfBuffer::read_word(sat, sat_words[vA[t_start - 3 + OFF]].x);
                    base_SkL[4] = CnfBuffer::read_word(sat, sat_words[vE[t_start     + OFF]].x);
                    base_SkL[5] = CnfBuffer::read_word(sat, sat_words[vE[t_start - 1 + OFF]].x);
                    if (!use_thm33) {
                        base_SkL[6] = CnfBuffer::read_word(sat, sat_words[vE[t_start - 2 + OFF]].x);
                        base_SkL[7] = CnfBuffer::read_word(sat, sat_words[vE[t_start - 3 + OFF]].x);
                    }

                    int st_hw = 0;
                    int hw_hi = tail_split ? (t_split - 1) : (t_end - 3);
                    for (int t = t_start + 1; t <= hw_hi; ++t) {
                        uint32_t ax = CnfBuffer::read_word(sat, sat_words[vA[t + OFF]].x);
                        uint32_t ap = CnfBuffer::read_word(sat, sat_words[vA[t + OFF]].xp);
                        uint32_t ex = CnfBuffer::read_word(sat, sat_words[vE[t + OFF]].x);
                        uint32_t ep = CnfBuffer::read_word(sat, sat_words[vE[t + OFF]].xp);
                        st_hw += __builtin_popcount(ax ^ ap) + __builtin_popcount(ex ^ ep);
                    }
                    winner_state_hw = st_hw;
                    winner_k = my_k;
                    winner_profile = profile;
                    winner_seed = my_seed;
                    stop_all.store(true, std::memory_order_relaxed);
                }
                break;
            } else if (res == 20) {
                if (my_k == 0 || max_hw > 0) {
                    true_unsat.store(true, std::memory_order_relaxed);
                    stop_all.store(true, std::memory_order_relaxed);
                    break;
                } else {
                    double sec = std::chrono::duration<double>(wt1 - wt0).count();
                    {
                        std::lock_guard<std::mutex> lk(print_mtx);
                        std::printf("  [T%02d] K<=%d UNSAT (%.2fs) -> advancing to next K budget...\n",
                                    tid, my_k, sec);
                        std::fflush(stdout);
                    }
                    attempt++;
                    continue;
                }
            } else {
                break;
            }
        }
        wstats[static_cast<size_t>(tid)].cur_k.store(-2, std::memory_order_relaxed);
        finished_threads.fetch_add(1, std::memory_order_relaxed);
    };

    std::vector<std::thread> threads;
    threads.reserve(static_cast<size_t>(n_threads));
    for (int tid = 0; tid < n_threads; ++tid) threads.emplace_back(worker_fn, tid);

    auto last_report = ts0;
    while (finished_threads.load(std::memory_order_relaxed) < n_threads) {
        std::this_thread::sleep_for(std::chrono::milliseconds(50));
        if (stop_all.load(std::memory_order_relaxed)) break;
        auto now = std::chrono::steady_clock::now();
        if (std::chrono::duration<double>(now - last_report).count() >= 2.0) {
            last_report = now;
            double elapsed = std::chrono::duration<double>(now - ts0).count();
            uint64_t tot_learned = 0;
            int min_k = 999999, max_k_act = -1, n_inf = 0, n_act = 0;
            for (int i = 0; i < n_threads; ++i) {
                tot_learned += wstats[static_cast<size_t>(i)].learned.load(std::memory_order_relaxed);
                int ck = wstats[static_cast<size_t>(i)].cur_k.load(std::memory_order_relaxed);
                if (ck == 0) { n_inf++; n_act++; }
                else if (ck > 0) {
                    min_k = std::min(min_k, ck);
                    max_k_act = std::max(max_k_act, ck);
                    n_act++;
                }
            }
            double rate_k = (tot_learned / 1000.0) / std::max(0.001, elapsed);
            std::lock_guard<std::mutex> lk(print_mtx);
            if (max_k_act > 0) {
                std::printf("  [Live | %5.1fs | %dT] Learned: %.1fk (%.1fk/s) | Active K: [%d..%d] + %dx(inf)\n",
                            elapsed, n_act, tot_learned / 1000.0, rate_k, min_k, max_k_act, n_inf);
            } else {
                std::printf("  [Live | %5.1fs | %dT] Learned: %.1fk (%.1fk/s) | Active K: %dx(inf)\n",
                            elapsed, n_act, tot_learned / 1000.0, rate_k, n_inf);
            }
            std::fflush(stdout);
        }
    }

    for (auto& th : threads) th.join();
    auto ts1 = std::chrono::steady_clock::now();
    double sat_ms = std::chrono::duration<double, std::milli>(ts1 - ts0).count();

    uint64_t total_learned = 0;
    for (int i = 0; i < n_threads; ++i) total_learned += wstats[static_cast<size_t>(i)].learned.load();

    int win = winner_tid.load();
    if (win < 0) {
        std::printf("[Layer 2: CaDiCaL Portfolio] Result: %s (%.2f ms | Learned: %llu)\n",
                    true_unsat.load() ? "TRUE UNSAT!" : "STOPPED/UNKNOWN",
                    sat_ms, static_cast<unsigned long long>(total_learned));
        return 1;
    }

    static const char* PROF_NAMES[4] = {"sat", "default", "sat+phase0", "default+norephase"};
    std::printf("[Layer 2: CaDiCaL Portfolio] SOLVED (SAT)! Time: %.2f ms | Winner: T%02d (%s, K=%s, seed=%u) | StateHW=%d | TotalLearned=%llu\n",
                sat_ms, win, PROF_NAMES[winner_profile],
                (winner_k == 0) ? "inf" : std::to_string(winner_k).c_str(),
                winner_seed, winner_state_hw, static_cast<unsigned long long>(total_learned));

    // -------------------------------------------------------------------------
    // Deterministic reconstruction (zero circularity):
    //   1) Theorem 3.3: W[kL+1] = sigma0^-1(V) -> g_kL -> h_kL
    //   2) Theorem 3.2: W[kL-1] = W[t*] - P1(t*) - sigma0(W[kL])
    //   3) Bijective U_t: W[j] = U[j+16] - sigma0(W[j+1]) (j = j_bijective_max..0)
    // -------------------------------------------------------------------------
    if (use_thm33) {
        uint32_t wk1 = (vV_33 >= 0) ? inv_s0.apply(sat_V_33) : (0x5A5A3C3Cu ^ (winner_seed * 17u));
        if (sb3_mode == 3) assert((wk1 & 1u) == 0u);
        sat_W[kL + 1]  = wk1;
        sat_Wp[kL + 1] = wk1 + dW1_33;

        uint32_t g_kL  = sat_HW1_33  - sat_W[kL + 1];
        uint32_t gp_kL = sat_HW1p_33 - sat_Wp[kL + 1];
        assert(g_kL == gp_kL);

        uint32_t h_kL = sat_Uh_33 - sbit::SIGMA1(base_SkL[4])
                        - CH_cpu(base_SkL[4], base_SkL[5], g_kL) - K_SHA256[kL];
        base_SkL[6] = g_kL;
        base_SkL[7] = h_kL;
    }

    if (use_thm32) {
        uint32_t wm1  = sat_W[t_star]  - (sbit::sigma1(sat_W[t_star - 2])  + sat_W[t_star - 7])  - sbit::sigma0(sat_W[kL]);
        uint32_t wpm1 = sat_Wp[t_star] - (sbit::sigma1(sat_Wp[t_star - 2]) + sat_Wp[t_star - 7]) - sbit::sigma0(sat_Wp[kL]);
        assert(wm1 == wpm1);
        if (!u_decoupled[t_star] && !u_absorbed_s1[t_star]) assert(sat_U[t_star] == wm1);
        sat_W[kL - 1]  = wm1;
        sat_Wp[kL - 1] = wm1;
    }

    for (int t = 16; t <= t_u_max; ++t) {
        uint32_t u_val  = sat_W[t]  - (sbit::sigma1(sat_W[t - 2])  + sat_W[t - 7]);
        uint32_t up_val = sat_Wp[t] - (sbit::sigma1(sat_Wp[t - 2]) + sat_Wp[t - 7]);
        assert(u_val == up_val);
        if (u_decoupled[t] || u_absorbed_s1[t]) {
            if (u_absorbed_s1[t]) assert(sat_U[t] == sat_W[t] - sat_W[t - 7]);
            sat_U[t] = u_val;
        } else {
            assert(sat_U[t] == u_val);
        }
    }
    for (int j = j_bijective_max; j >= 0; --j) {
        uint32_t wj = sat_U[j + 16] - sbit::sigma0(sat_W[j + 1]);
        sat_W[j] = wj;
        sat_Wp[j] = wj;
    }

    std::array<uint32_t, 16> base_W{}, base_Wp{};
    for (int t = 0; t < 16; ++t) {
        base_W[t]  = sat_W[t];
        base_Wp[t] = sat_Wp[t];
    }

    // Independent full FIPS 180-4 verification (using only base_W[0..15] and base_Wp[0..15]!)
    uint32_t W_chk[40], Wp_chk[40];
    for (int t = 0; t < 16; ++t) { W_chk[t] = base_W[t]; Wp_chk[t] = base_Wp[t]; }
    for (int t = 16; t < R; ++t) {
        W_chk[t]  = sbit::sigma1(W_chk[t - 2])  + W_chk[t - 7]  + sbit::sigma0(W_chk[t - 15])  + W_chk[t - 16];
        Wp_chk[t] = sbit::sigma1(Wp_chk[t - 2]) + Wp_chk[t - 7] + sbit::sigma0(Wp_chk[t - 15]) + Wp_chk[t - 16];
        if (t <= t_end) {
            if (tail_split && use_thm33 && sb3_mode == 1 && t == t_star2) {
                assert(Wp_chk[t] - W_chk[t] == MSB);
            } else {
                assert(W_chk[t]  == sat_W[t]);
                assert(Wp_chk[t] == sat_Wp[t]);
            }
        } else {
            assert(W_chk[t] == Wp_chk[t]);
        }
    }

    bool non_trivial = false;
    for (int t = 0; t < 16; ++t) if (W_chk[t] != Wp_chk[t]) non_trivial = true;
    assert(non_trivial);

    State8 IV = base_SkL;
    for (int t = kL - 1; t >= 0; --t) bwd_round_cpu(IV, K_SHA256[t] + W_chk[t]);

    if (tail_split) {
        State8 sa_sp = base_SkL, sb_sp = base_SkL;
        for (int t = kL; t < t_split; ++t) {
            fwd_round_cpu(sa_sp, K_SHA256[t] + W_chk[t]);
            fwd_round_cpu(sb_sp, K_SHA256[t] + Wp_chk[t]);
        }
        assert(sa_sp[1] == (sb_sp[1] ^ MSB));
        for (int i = 0; i < 8; ++i) if (i != 1) assert(sa_sp[i] == sb_sp[i]);
        std::printf("\n[Bridge Verified] t=%d..%d (%d rounds) -> dB[%d]=2^31 exact, handing off last 7 rounds to gfx1201 A4.5 tail!\n",
                    kL, t_split - 1, t_split - kL, t_split);
        return gpu_tail::run_a45_gpu_tail_closer(
            R, kL, t_split, t_end, base_SkL, base_W, base_Wp,
            DW_STAR, 0x02100040u, 0u, K_SHA256);
    }

    State8 sa = IV, sb = IV;
    for (int t = 0; t < R; ++t) {
        fwd_round_cpu(sa, K_SHA256[t] + W_chk[t]);
        fwd_round_cpu(sb, K_SHA256[t] + Wp_chk[t]);
    }
    assert(sa == sb);

    std::printf("\n=== [CPU INDEPENDENT FIPS 180-4 VERIFICATION: %d-ROUND FULL SFS COLLISION! | DM_HW=0/256] ===\n", R);
    std::printf("  IV == IV': ");
    for (int i = 0; i < 8; ++i) std::printf("%08X ", IV[i]);
    std::printf("\n  H(IV,M)  : ");
    for (int i = 0; i < 8; ++i) std::printf("%08X ", sa[i] + IV[i]);
    std::printf("\n  H(IV,M') : ");
    for (int i = 0; i < 8; ++i) std::printf("%08X ", sb[i] + IV[i]);
    std::printf("\n  dM[0..15]:\n   ");
    for (int t = 0; t < 16; ++t) {
        std::printf(" %08X", base_Wp[t] - base_W[t]);
        if (t == 7) std::printf("\n   ");
    }
    std::printf("\n");

    if (!run_gpu) return 0;

    // -------------------------------------------------------------------------
    // KATMAN 3: Otomatik Neutral-Bit Profilleyicisi + gfx1201 OpenCL Uzatici
    // -------------------------------------------------------------------------
    auto check_sfs_R = [&](const std::array<uint32_t, 16>& tw, const std::array<uint32_t, 16>& twp) -> bool {
        uint32_t wl[32], wlp[32];
        for (int t = 0; t < 16; ++t) { wl[t] = tw[t]; wlp[t] = twp[t]; }
        for (int t = 16; t < R; ++t) {
            wl[t]  = sbit::sigma1(wl[t - 2])  + wl[t - 7]  + sbit::sigma0(wl[t - 15])  + wl[t - 16];
            wlp[t] = sbit::sigma1(wlp[t - 2]) + wlp[t - 7] + sbit::sigma0(wlp[t - 15]) + wlp[t - 16];
        }
        State8 x = base_SkL, y = base_SkL;
        for (int t = kL; t < R; ++t) {
            fwd_round_cpu(x, K_SHA256[t] + wl[t]);
            fwd_round_cpu(y, K_SHA256[t] + wlp[t]);
        }
        return x == y;
    };

    int scan_lo = free_prefix ? kL : 0;
    std::vector<std::pair<uint32_t, uint32_t>> cand_nb;
    for (int t = scan_lo; t < 16; ++t) {
        for (int b = 0; b < 32; ++b) {
            uint32_t mask = 1u << b;
            auto tw = base_W, twp = base_Wp;
            tw[t] ^= mask; twp[t] ^= mask;
            if (check_sfs_R(tw, twp)) cand_nb.push_back({static_cast<uint32_t>(t), mask});
        }
    }
    std::reverse(cand_nb.begin(), cand_nb.end());

    std::array<uint32_t, 32> nb_word{}, nb_mask{};
    uint32_t nb_count = 0;
    uint32_t nb_rng = 0x13579BDFu ^ seed;
    for (auto [wi, bm] : cand_nb) {
        if (nb_count >= 32) break;
        nb_word[nb_count] = wi;
        nb_mask[nb_count] = bm;
        uint32_t test_n = nb_count + 1u;

        int pass = 0;
        for (int trial = 0; trial < 64; ++trial) {
            uint32_t rbits = xorshift32(nb_rng) | (1u << nb_count);
            auto tw = base_W, twp = base_Wp;
            for (uint32_t k = 0; k < test_n; ++k) {
                if ((rbits >> k) & 1u) { tw[nb_word[k]] ^= nb_mask[k]; twp[nb_word[k]] ^= nb_mask[k]; }
            }
            if (check_sfs_R(tw, twp)) pass++;
        }
        if (pass >= 58) nb_count++;
        else { nb_word[nb_count] = 0u; nb_mask[nb_count] = 0u; }
    }
    std::printf("\n[Layer 3: NeutralBits] W[%d..15] -> %zu 1-neutral -> %u co-compatible (>=90%%) inner bits (+ %d bits W[0..%d])\n",
                scan_lo, cand_nb.size(), nb_count, free_prefix ? (kL * 32) : 0, free_prefix ? (kL - 1) : -1);

    cl_uint np = 0;
    clGetPlatformIDs(0, nullptr, &np);
    if (np == 0) { std::cerr << "OpenCL platformu bulunamadi!\n"; return 1; }
    std::vector<cl_platform_id> plats(np);
    clGetPlatformIDs(np, plats.data(), nullptr);
    cl_device_id device = nullptr;
    for (auto p : plats) {
        cl_uint nd = 0;
        if (clGetDeviceIDs(p, CL_DEVICE_TYPE_GPU, 0, nullptr, &nd) == CL_SUCCESS && nd > 0) {
            std::vector<cl_device_id> devs(nd);
            clGetDeviceIDs(p, CL_DEVICE_TYPE_GPU, nd, devs.data(), nullptr);
            device = devs[0]; break;
        }
    }
    if (!device) { std::cerr << "OpenCL GPU bulunamadi!\n"; return 1; }

    char dev_name[256] = {};
    clGetDeviceInfo(device, CL_DEVICE_NAME, sizeof(dev_name), dev_name, nullptr);

    cl_int err = CL_SUCCESS;
    cl_context ctx = clCreateContext(nullptr, 1, &device, nullptr, nullptr, &err);
    cl_command_queue queue = clCreateCommandQueue(ctx, device, 0, &err);

    std::string src = load_file("kernels/hybrid_neutral.cl");
    const char* ptr = src.c_str(); size_t len = src.size();
    cl_program prog = clCreateProgramWithSource(ctx, 1, &ptr, &len, &err);
    err = clBuildProgram(prog, 1, &device, "-cl-mad-enable", nullptr, nullptr);
    if (err != CL_SUCCESS) {
        size_t log_sz = 0;
        clGetProgramBuildInfo(prog, device, CL_PROGRAM_BUILD_LOG, 0, nullptr, &log_sz);
        std::string log(log_sz, '\0');
        clGetProgramBuildInfo(prog, device, CL_PROGRAM_BUILD_LOG, log_sz, log.data(), nullptr);
        std::cerr << "Kernel build hatasi:\n" << log << "\n";
        return 1;
    }
    cl_kernel kernel = clCreateKernel(prog, "hybrid_neutral_search", &err);
    assert(err == CL_SUCCESS);

    uint32_t zero = 0u;
    std::array<uint32_t, 9> init_min; init_min.fill(999u);
    const uint32_t max_log = 4096u;
    const uint32_t free_pref_u = free_prefix ? 1u : 0u;
    const uint32_t kL_u = static_cast<uint32_t>(kL);
    const uint32_t R_u  = static_cast<uint32_t>(R);
    const uint32_t num_threads = (1u << 18);
    const uint32_t iters       = 256u;

    cl_mem b_SkL  = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(base_SkL), base_SkL.data(), &err);
    cl_mem b_W    = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(base_W),   base_W.data(),   &err);
    cl_mem b_Wp   = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(base_Wp),  base_Wp.data(),  &err);
    cl_mem b_nbw  = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(nb_word),  nb_word.data(),  &err);
    cl_mem b_nbm  = clCreateBuffer(ctx, CL_MEM_READ_ONLY  | CL_MEM_COPY_HOST_PTR, sizeof(nb_mask),  nb_mask.data(),  &err);
    cl_mem b_ok   = clCreateBuffer(ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, sizeof(uint32_t), &zero, &err);
    cl_mem b_fail = clCreateBuffer(ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, sizeof(uint32_t), &zero, &err);
    cl_mem b_min  = clCreateBuffer(ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, sizeof(init_min), init_min.data(), &err);
    cl_mem b_lcnt = clCreateBuffer(ctx, CL_MEM_READ_WRITE | CL_MEM_COPY_HOST_PTR, sizeof(uint32_t), &zero, &err);
    cl_mem b_lbuf = clCreateBuffer(ctx, CL_MEM_WRITE_ONLY, max_log * sizeof(HybridHit), nullptr, &err);
    assert(err == CL_SUCCESS);

    clSetKernelArg(kernel,  0, sizeof(cl_mem),   &b_SkL);
    clSetKernelArg(kernel,  1, sizeof(cl_mem),   &b_W);
    clSetKernelArg(kernel,  2, sizeof(cl_mem),   &b_Wp);
    clSetKernelArg(kernel,  3, sizeof(cl_mem),   &b_nbw);
    clSetKernelArg(kernel,  4, sizeof(cl_mem),   &b_nbm);
    clSetKernelArg(kernel,  5, sizeof(uint32_t), &nb_count);
    clSetKernelArg(kernel,  6, sizeof(uint32_t), &kL_u);
    clSetKernelArg(kernel,  7, sizeof(uint32_t), &free_pref_u);
    clSetKernelArg(kernel,  8, sizeof(uint32_t), &R_u);
    clSetKernelArg(kernel,  9, sizeof(uint32_t), &seed);
    clSetKernelArg(kernel, 10, sizeof(uint32_t), &iters);
    clSetKernelArg(kernel, 11, sizeof(cl_mem),   &b_ok);
    clSetKernelArg(kernel, 12, sizeof(cl_mem),   &b_fail);
    clSetKernelArg(kernel, 13, sizeof(cl_mem),   &b_min);
    clSetKernelArg(kernel, 14, sizeof(cl_mem),   &b_lcnt);
    clSetKernelArg(kernel, 15, sizeof(cl_mem),   &b_lbuf);
    clSetKernelArg(kernel, 16, sizeof(uint32_t), &max_log);

    const size_t local_sz  = 256;
    const size_t global_sz = num_threads;

    auto tg0 = std::chrono::high_resolution_clock::now();
    err = clEnqueueNDRangeKernel(queue, kernel, 1, nullptr, &global_sz, &local_sz, 0, nullptr, nullptr);
    assert(err == CL_SUCCESS);
    clFinish(queue);
    auto tg1 = std::chrono::high_resolution_clock::now();
    double gpu_ms = std::chrono::duration<double, std::milli>(tg1 - tg0).count();

    uint32_t ok_cnt = 0, fail_cnt = 0, log_cnt = 0;
    clEnqueueReadBuffer(queue, b_ok,   CL_TRUE, 0, sizeof(uint32_t), &ok_cnt,   0, nullptr, nullptr);
    clEnqueueReadBuffer(queue, b_fail, CL_TRUE, 0, sizeof(uint32_t), &fail_cnt, 0, nullptr, nullptr);
    clEnqueueReadBuffer(queue, b_lcnt, CL_TRUE, 0, sizeof(uint32_t), &log_cnt,  0, nullptr, nullptr);

    uint32_t nr = std::min(log_cnt, max_log);
    std::vector<HybridHit> logs(nr);
    if (nr > 0) clEnqueueReadBuffer(queue, b_lbuf, CL_TRUE, 0, nr * sizeof(HybridHit), logs.data(), 0, nullptr, nullptr);

    double tot = static_cast<double>(ok_cnt) + static_cast<double>(fail_cnt);
    std::printf("[GPU %s] %.2f ms | %dr SFS Exact: %u / %.0f (%.1f%% match) | %.2f M pairs/s\n",
                dev_name, gpu_ms, R, ok_cnt, tot, 100.0 * ok_cnt / std::max(1.0, tot),
                (tot / 1e6) / (gpu_ms / 1e3));

    std::array<HybridHit, 9> best{};
    for (int i = 0; i < 9; ++i) best[i].hw = 999u;
    for (const auto& h : logs) {
        if (h.round_idx >= R_u && h.round_idx <= R_u + 8u && h.hw < best[h.round_idx - R_u].hw) {
            best[h.round_idx - R_u] = h;
        }
    }

    std::printf("\n Rnd | Min DM_Hash_HW (ΔH) | Matched Bit | CPU FIPS 180-4 Verification\n");
    std::printf("-----+---------------------+-------------+-------------------------\n");
    for (int i = 0; i < 9; ++i) {
        if (best[i].hw < 999u) {
            cpu_verify_hybrid_hit(best[i], base_SkL, base_W, base_Wp, nb_word, nb_mask,
                                  nb_count, kL_u, free_pref_u, seed, false);
            std::printf(" %2d  |      %3u / 256      |  %3u / 256  |           OK\n",
                        R + i, best[i].hw, 256u - best[i].hw);
        }
    }

    for (int i = 1; i < 9; ++i) {
        if (best[i].hw == 0u) {
            cpu_verify_hybrid_hit(best[i], base_SkL, base_W, base_Wp, nb_word, nb_mask,
                                  nb_count, kL_u, free_pref_u, seed, true);
        }
    }

    clReleaseMemObject(b_SkL);  clReleaseMemObject(b_W);    clReleaseMemObject(b_Wp);
    clReleaseMemObject(b_nbw);  clReleaseMemObject(b_nbm);
    clReleaseMemObject(b_ok);   clReleaseMemObject(b_fail);
    clReleaseMemObject(b_min);  clReleaseMemObject(b_lcnt); clReleaseMemObject(b_lbuf);
    clReleaseKernel(kernel);    clReleaseProgram(prog);
    clReleaseCommandQueue(queue); clReleaseContext(ctx);
    return 0;
}
