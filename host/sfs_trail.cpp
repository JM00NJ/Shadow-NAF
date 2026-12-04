// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
#include "cadical.hpp"
#include "sbit_core.hpp"
#include "shadow_naf_prop.hpp"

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
#include <mutex>
#include <string>
#include <thread>
#include <vector>

static constexpr uint32_t K_SHA256[32] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u
};

using shadow_prop::SignedBit;
using shadow_prop::SignedWord;
using shadow_prop::LinRef;

struct SignedTrailCnf {
    static constexpr int LIT_TRUE  = shadow_prop::LIT_TRUE;
    static constexpr int LIT_FALSE = shadow_prop::LIT_FALSE;

    int next_var = 2;
    uint64_t clause_count = 0;
    uint64_t th34c_saves  = 0;
    uint64_t fixed_bits   = 0;

    std::vector<int> clauses;
    std::vector<int> sparse_phase_lits;

    SignedTrailCnf() {
        clauses.reserve(512 * 1024);
        clauses.push_back(LIT_TRUE);
        clauses.push_back(0);
        clause_count = 1;
    }

    inline int new_var() { return next_var++; }

    static inline SignedBit zero_bit() { return {LIT_FALSE, LIT_FALSE, LIT_FALSE}; }
    static inline SignedWord zero_word() {
        SignedWord w{};
        w.fill(zero_bit());
        return w;
    }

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

    void add_eq(int a, int b) {
        add_clause({-a,  b});
        add_clause({ a, -b});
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

    SignedBit alloc_free_bit(bool bias_zero = true) {
        int vp = new_var(), vn = new_var(), vdx = new_var();
        add_clause({-vp, -vn});
        add_clause({-vp, vdx});
        add_clause({-vn, vdx});
        add_clause({ vp,  vn, -vdx});
        if (bias_zero) sparse_phase_lits.push_back(-vdx);
        return {vp, vn, vdx};
    }

    SignedWord alloc_free_word(bool bias_zero = true) {
        SignedWord w{};
        for (int i = 0; i < 32; ++i) w[i] = alloc_free_bit(bias_zero);
        return w;
    }

    void add_maj(int a, int b, int c, int z) {
        add_clause({-a, -b,  z});
        add_clause({-a, -c,  z});
        add_clause({-b, -c,  z});
        add_clause({ a,  b, -z});
        add_clause({ a,  c, -z});
        add_clause({ b,  c, -z});
    }

    // Exact mod-2^32 signed difference: p - n == D (mod 2^32) <=> n + D == p (mod 2^32)
    void emit_signed_mod_diff(const SignedWord& sw, uint32_t D) {
        int cin = LIT_FALSE;
        for (int i = 0; i < 32; ++i) {
            int di = ((D >> i) & 1u) ? LIT_TRUE : LIT_FALSE;
            add_xor3(sw[i].n, di, cin, sw[i].p);
            if (i < 31) {
                if (cin == LIT_FALSE && di == LIT_FALSE) {
                    cin = LIT_FALSE;
                } else if ((cin == LIT_FALSE && di == LIT_TRUE) || (cin == LIT_TRUE && di == LIT_FALSE)) {
                    cin = sw[i].n;
                } else if (cin == LIT_TRUE && di == LIT_TRUE) {
                    cin = LIT_TRUE;
                } else {
                    int cout = new_var();
                    add_maj(sw[i].n, di, cin, cout);
                    cin = cout;
                }
            }
        }
    }

    SignedWord alloc_from_sword(const sbit::SWord& sw) {
        SignedWord w{};
        for (int i = 0; i < 32; ++i) {
            uint8_t m = sw.get(i);
            assert(m != 0);
            bool can_eq = (m & 0x3u) != 0u;
            bool can_u  = (m & 0x4u) != 0u;
            bool can_n  = (m & 0x8u) != 0u;

            if (can_eq && !can_u && !can_n) {
                w[i] = zero_bit(); fixed_bits++;
            } else if (!can_eq && can_u && !can_n) {
                w[i] = {LIT_TRUE, LIT_FALSE, LIT_TRUE}; fixed_bits++;
            } else if (!can_eq && !can_u && can_n) {
                w[i] = {LIT_FALSE, LIT_TRUE, LIT_TRUE}; fixed_bits++;
            } else if (!can_eq && can_u && can_n) {
                int v = new_var();
                w[i] = {v, -v, LIT_TRUE}; fixed_bits++;
            } else if (can_eq && can_u && !can_n) {
                int v = new_var();
                w[i] = {v, LIT_FALSE, v};
                sparse_phase_lits.push_back(-v);
            } else if (can_eq && !can_u && can_n) {
                int v = new_var();
                w[i] = {LIT_FALSE, v, v};
                sparse_phase_lits.push_back(-v);
            } else {
                w[i] = alloc_free_bit(true);
            }
        }
        if (sw.has_d && sw.mod_d != 0u && sw.mod_d != 0x80000000u) {
            emit_signed_mod_diff(w, sw.mod_d);
        }
        return w;
    }

    void emit_signed_add_bit(SignedBit x, SignedBit y, SignedBit c, SignedBit s, SignedBit co) {
        add_xor3(x.dx, y.dx, c.dx, s.dx);

        int P[4] = {x.p, y.p, c.p, s.n};
        int N[4] = {x.n, y.n, c.n, s.p};

        add_clause({-P[0], -P[1], -P[2], -P[3]});
        add_clause({-N[0], -N[1], -N[2], -N[3]});

        add_clause({-x.p, -y.p, -c.n, -s.p});
        add_clause({-x.p, -y.n, -c.p, -s.p});
        add_clause({-x.n, -y.p, -c.p, -s.p});
        add_clause({-x.n, -y.n, -c.p, -s.n});
        add_clause({-x.n, -y.p, -c.n, -s.n});
        add_clause({-x.p, -y.n, -c.n, -s.n});

        auto emit_co_dir = [&](const int A[4], const int B[4], int out_lit) {
            for (int skip = 0; skip < 4; ++skip) {
                int k[3], t = 0;
                for (int i = 0; i < 4; ++i) if (i != skip) k[t++] = i;
                add_clause({-A[k[0]], -A[k[1]], -A[k[2]], out_lit});
            }
            for (int i = 0; i < 4; ++i) {
                for (int j = i + 1; j < 4; ++j) {
                    int rem[2], t = 0;
                    for (int r = 0; r < 4; ++r) if (r != i && r != j) rem[t++] = r;
                    add_clause({-A[i], -A[j], B[rem[0]], B[rem[1]], out_lit});
                }
            }
            for (int i = 0; i < 4; ++i) {
                for (int j = i + 1; j < 4; ++j) {
                    add_clause({-out_lit, -B[i], -B[j]});
                }
            }
            for (int skip = 0; skip < 4; ++skip) {
                int k[3], t = 0;
                for (int i = 0; i < 4; ++i) if (i != skip) k[t++] = i;
                add_clause({-out_lit, A[k[0]], A[k[1]], A[k[2]]});
            }
        };

        emit_co_dir(P, N, co.p);
        emit_co_dir(N, P, co.n);
    }

    std::array<SignedBit, 32> emit_signed_add32(const SignedWord& X, const SignedWord& Y, const SignedWord& S) {
        std::array<SignedBit, 32> carries{};
        SignedBit cin = zero_bit();
        for (int i = 0; i < 32; ++i) {
            SignedBit cout = alloc_free_bit(true);
            emit_signed_add_bit(X[i], Y[i], cin, S[i], cout);
            carries[i] = cout;
            cin = cout;
        }
        return carries;
    }

    std::array<SignedBit, 32> emit_signed_add_const32(const SignedWord& X, uint32_t K, const SignedWord& Z) {
        std::array<SignedBit, 32> carries{};
        carries.fill(zero_bit());
        if (K == 0u) {
            for (int i = 0; i < 32; ++i) {
                add_eq(X[i].p, Z[i].p);
                add_eq(X[i].n, Z[i].n);
                add_eq(X[i].dx, Z[i].dx);
            }
            return carries;
        }
        int tz = __builtin_ctz(K);
        SignedBit cin = zero_bit();
        for (int i = 0; i < 32; ++i) {
            if (i < tz) {
                add_eq(X[i].p, Z[i].p);
                add_eq(X[i].n, Z[i].n);
                add_eq(X[i].dx, Z[i].dx);
                carries[i] = zero_bit();
                cin = zero_bit();
            } else if (i == tz) {
                add_eq(X[i].n, Z[i].p);
                add_eq(X[i].p, Z[i].n);
                add_eq(X[i].dx, Z[i].dx);
                carries[i] = X[i];
                cin = X[i];
            } else {
                SignedBit cout = alloc_free_bit(true);
                emit_signed_add_bit(X[i], zero_bit(), cin, Z[i], cout);
                carries[i] = cout;
                cin = cout;
            }
        }
        return carries;
    }

    void emit_signed_maj_bit(SignedBit a, SignedBit b, SignedBit c, SignedBit z) {
        int P[3] = {a.p, b.p, c.p};
        int N[3] = {a.n, b.n, c.n};
        add_clause({-z.p, P[0], P[1], P[2]});
        add_clause({-z.n, N[0], N[1], N[2]});
        for (int i = 0; i < 3; ++i) {
            for (int j = i + 1; j < 3; ++j) {
                add_clause({-P[i], -P[j], z.p});
                add_clause({-N[i], -N[j], z.n});
            }
        }
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) {
                if (i == j) continue;
                int k = 3 - i - j;
                add_clause({-P[i], -N[j], P[k], -z.p});
                add_clause({-P[i], -N[j], N[k], -z.n});
            }
        }
    }

    void emit_signed_ch_bit(SignedBit e, SignedBit f, SignedBit g, SignedBit z) {
        add_clause({e.p, e.n, -z.p, f.p, g.p});
        add_clause({e.p, e.n, -z.n, f.n, g.n});
        add_clause({e.p, e.n, -f.p, -g.p, z.p});
        add_clause({e.p, e.n, -f.n, -g.n, z.n});
        add_clause({e.p, e.n, -f.p, -g.n, z.p, z.n});
        add_clause({e.p, e.n, -f.n, -g.p, z.p, z.n});

        add_clause({-e.p, -g.p, -z.n});
        add_clause({-e.p, -g.n, -z.p});
        add_clause({-e.p, -f.p, -z.n});
        add_clause({-e.p, -f.n, -z.p});
        add_clause({-e.p, -g.p, -f.p, z.p});
        add_clause({-e.p, -g.n, -f.n, z.n});

        add_clause({-e.n, -f.p, -z.n});
        add_clause({-e.n, -f.n, -z.p});
        add_clause({-e.n, -g.p, -z.n});
        add_clause({-e.n, -g.n, -z.p});
        add_clause({-e.n, -f.p, -g.p, z.p});
        add_clause({-e.n, -f.n, -g.n, z.n});
    }

    void emit_maj32(const SignedWord& A, const SignedWord& B, const SignedWord& C, const SignedWord& Z) {
        for (int i = 0; i < 32; ++i) emit_signed_maj_bit(A[i], B[i], C[i], Z[i]);
    }

    void emit_ch32(const SignedWord& E, const SignedWord& F, const SignedWord& G, const SignedWord& Z) {
        for (int i = 0; i < 32; ++i) emit_signed_ch_bit(E[i], F[i], G[i], Z[i]);
    }

    void emit_lin32(const SignedWord& X, const SignedWord& Z, int r1, int r2, int r3, bool is_shr) {
        for (int i = 0; i < 32; ++i) {
            int i1 = (i + r1) & 31;
            int i2 = (i + r2) & 31;
            if (is_shr && (i + r3) >= 32) {
                add_xor2(X[i1].dx, X[i2].dx, Z[i].dx);
                th34c_saves++;
            } else {
                int i3 = is_shr ? (i + r3) : ((i + r3) & 31);
                add_xor3(X[i1].dx, X[i2].dx, X[i3].dx, Z[i].dx);
            }
        }
    }

    static inline void read_signed_word(CaDiCaL::Solver& sat, const SignedWord& w,
                                        uint32_t& out_p, uint32_t& out_n) {
        out_p = 0u; out_n = 0u;
        auto rd = [&](int l) -> bool {
            if (l == LIT_TRUE)  return true;
            if (l == LIT_FALSE) return false;
            return (l > 0) ? (sat.val(l) > 0) : (sat.val(-l) <= 0);
        };
        for (int i = 0; i < 32; ++i) {
            bool bp = rd(w[i].p), bn = rd(w[i].n);
            assert(!(bp && bn));
            if (bp) out_p |= (1u << i);
            if (bn) out_n |= (1u << i);
        }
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

struct TrailTerminator : public CaDiCaL::Terminator {
    const std::atomic<bool>& stop_global;
    const std::atomic<int>& best_hw;
    int my_k;
    TrailTerminator(const std::atomic<bool>& sg, const std::atomic<int>& bh, int k)
        : stop_global(sg), best_hw(bh), my_k(k) {}
    bool terminate() override {
        if (stop_global.load(std::memory_order_relaxed)) return true;
        int bh = best_hw.load(std::memory_order_relaxed);
        if (bh < 999999 && (my_k == 0 || my_k >= bh)) return true;
        return false;
    }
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
    std::atomic<uint64_t> phantoms{0};
    std::atomic<int> cur_k{-2};
};

struct SignedTrailResult {
    bool valid = false;
    int state_hw = 999999;
    int msg_hw   = 0;
    int sbit_fixed_bits = 0;
    int winner_tid = -1;
    int winner_k   = 0;
    double found_ms = 0.0;
    std::array<uint32_t, 40> pA{}, nA{}, pE{}, nE{};
    std::array<uint32_t, 32> pW{}, nW{};
};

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

int main(int argc, char** argv) {
    // Acilis oz-testleri (Afin Tablolar + F2-Farkas Propagator)
    shadow_prop::AffineGateTables affine_tbl;
    affine_tbl.init();
    shadow_prop::self_test_shadow_naf_prop(affine_tbl);

    // Usage:
    //   ./sfs_trail <R:16..32> <kL> <kR> [seed] [anchor:0|1|2] [threads:0=auto] [max_hw:-1|0|K] [out_file] [shadow_scope:0=off|1=AE|2=Unified]
    int R            = (argc > 1) ? std::atoi(argv[1]) : 20;
    int kL           = (argc > 2) ? std::atoi(argv[2]) : 4;
    int kR           = (argc > 3) ? std::atoi(argv[3]) : 4;
    uint32_t seed    = (argc > 4) ? static_cast<uint32_t>(std::atoi(argv[4])) : 2026u;
    int anchor_mode  = (argc > 5) ? std::atoi(argv[5]) : 0;
    int req_threads  = (argc > 6) ? std::atoi(argv[6]) : 0;
    int max_hw       = (argc > 7) ? std::atoi(argv[7]) : -1;
    std::string out_file = (argc > 8) ? argv[8] : "";
    int shadow_scope = (argc > 9) ? std::atoi(argv[9]) : 2;
    int hw_cap       = (argc > 10) ? std::atoi(argv[10]) : 84;
    int msg_hw_cap   = (argc > 11) ? std::atoi(argv[11]) : 0;

    if (R < 16 || R > 32 || kL < 0 || kL > 11 || kR < 0 || (kL + kR) >= R - 8) {
        std::printf("Usage: ./sfs_trail <R:16..32> <kL:0..11> <kR> [seed] [anchor:0|1|2] [threads:0] [max_hw:-1|0|K] [out_file] [shadow_scope:0|1|2]\n");
        return 1;
    }

    int hw_cores = static_cast<int>(std::thread::hardware_concurrency());
    if (hw_cores < 1) hw_cores = 4;
    int n_threads = (req_threads > 0) ? req_threads : hw_cores;
    n_threads = std::max(1, std::min(n_threads, 64));

    const int t_start = kL;
    const int t_end   = R - 1 - kR;
    const bool free_prefix = (t_end <= 15);
    const uint32_t MSB     = 0x80000000u;
    const bool tail_split  = (anchor_mode == 4);
    const int t_split      = tail_split ? (t_end - 6) : (t_end + 1);
    const int state_hi     = tail_split ? t_split : (t_end + 1);
    const int comp_end     = tail_split ? (t_split - 1) : t_end;
    const int hw_hi        = tail_split ? (t_split - 1) : (t_end - 3);
    const uint32_t DW_STAR = 0x02100040u;

    static const char* SCOPE_NAMES[4] = {"OFF (v2)", "A+E (Shadow)", "UNIFIED (PureFarkas)", "UNIFIED+GuardedCPL"};
    int sc_idx = std::max(0, std::min(3, shadow_scope));

    std::printf("================================================================================\n");
    std::printf("[ShadowNAF Phase 1 v3: Signed-Bit + IPASIR-UP F2-Farkas] R=%d | kL=%d, kR=%d | Active=[%d..%d] (%d rounds)\n",
                R, kL, kR, t_start, t_end, t_end - t_start + 1);
    std::printf("  SelfTest(Affine/Farkas/M-Cross/Ch-EqChain/LSB): PASS | ShadowProp=%s | Anchor=%d | Threads=%d\n",
                SCOPE_NAMES[sc_idx], anchor_mode, n_threads);

    // -------------------------------------------------------------------------
    // 1. ShadowNAF sbit_core root model
    // -------------------------------------------------------------------------
    sbit::Tables T;
    T.init();
    sbit::Solver root_S(T);

    constexpr int OFF = 4;
    int vA[40], vE[40];
    for (int i = 0; i < 40; ++i) { vA[i] = -1; vE[i] = -1; }

    for (int t = t_start - 3; t <= state_hi; ++t) {
        sbit::SWord initA = sbit::SWord::any();
        sbit::SWord initE = sbit::SWord::any();
        if (tail_split) {
            if (t <= t_start || t == t_split || t == t_split - 2 || t == t_split - 3) {
                initA = sbit::SWord::from_xor_diff(0u);
                initE = sbit::SWord::from_xor_diff(0u);
            } else if (t == t_split - 1) {
                initA = sbit::SWord::from_xor_diff(MSB);
                initE = sbit::SWord::from_xor_diff(0u);
            } else if (t == t_split - 4 && t > t_start) {
                initA.m[2] &= ~0x1FFu; initA.m[3] &= ~0x1FFu;
                initA.m[0] &= ~(1u << 9); initA.m[1] &= ~(1u << 9);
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
        vA[t + OFF] = root_S.add_var(initA);
        vE[t + OFF] = root_S.add_var(initE);
    }

    int vW[32];
    for (int t = 0; t < 32; ++t) vW[t] = -1;
    for (int t = 0; t < R; ++t) {
        if (free_prefix && (t < t_start || t > t_end)) continue;
        sbit::SWord initW = sbit::SWord::any();
        if (t < t_start || t > t_end) initW = sbit::SWord::from_xor_diff(0u);
        else if (tail_split) {
            if (t == t_end) initW = sbit::SWord::from_xor_diff(MSB);
            else if (t == t_split + 3) { bool dm = false; initW.set_mod_diff(DW_STAR, dm); }
            else if (t >= t_split) initW = sbit::SWord::from_xor_diff(0u);
        } else if (t == t_end && (anchor_mode == 0 || anchor_mode == 2)) initW = sbit::SWord::from_xor_diff(MSB);
        else if (anchor_mode == 2 && (t == t_end - 1 || t == t_end - 2)) initW = sbit::SWord::from_xor_diff(0u);
        vW[t] = root_S.add_var(initW);
    }

    for (int t = 16; t < R; ++t) {
        if (free_prefix) {
            std::vector<int> terms;
            if (t - 2 >= t_start && t - 2 <= t_end) {
                int s1 = root_S.add_var();
                root_S.add_con(sbit::ConType::LIN_s1, vW[t - 2], s1);
                terms.push_back(s1);
            }
            if (t - 7 >= t_start && t - 7 <= t_end) terms.push_back(vW[t - 7]);
            if (t - 15 >= t_start && t - 15 <= t_end) {
                int s0 = root_S.add_var();
                root_S.add_con(sbit::ConType::LIN_s0, vW[t - 15], s0);
                terms.push_back(s0);
            }
            if (t - 16 >= t_start && t - 16 <= t_end) terms.push_back(vW[t - 16]);

            if (terms.size() == 1) {
                bool dummy = false;
                bool ok = root_S.vars[terms[0]].set_mod_diff(0u, dummy);
                assert(ok);
            } else if (terms.size() == 2) {
                int eq_sum = root_S.add_var(sbit::SWord::from_xor_diff(0u));
                root_S.add_con(sbit::ConType::ADD, terms[0], terms[1], eq_sum);
            } else if (terms.size() == 3) {
                int p1 = root_S.add_var();
                int eq_sum = root_S.add_var(sbit::SWord::from_xor_diff(0u));
                root_S.add_con(sbit::ConType::ADD, terms[0], terms[1], p1);
                root_S.add_con(sbit::ConType::ADD, p1, terms[2], eq_sum);
            } else if (terms.size() == 4) {
                int p1 = root_S.add_var(), p2 = root_S.add_var();
                int eq_sum = root_S.add_var(sbit::SWord::from_xor_diff(0u));
                root_S.add_con(sbit::ConType::ADD, terms[0], terms[1], p1);
                root_S.add_con(sbit::ConType::ADD, terms[2], terms[3], p2);
                root_S.add_con(sbit::ConType::ADD, p1, p2, eq_sum);
            }
        } else {
            int s1 = root_S.add_var(), s0 = root_S.add_var(), p1 = root_S.add_var(), p2 = root_S.add_var();
            root_S.add_con(sbit::ConType::LIN_s1, vW[t - 2],  s1);
            root_S.add_con(sbit::ConType::LIN_s0, vW[t - 15], s0);
            root_S.add_con(sbit::ConType::ADD, s1, vW[t - 7],  p1);
            root_S.add_con(sbit::ConType::ADD, s0, vW[t - 16], p2);
            root_S.add_con(sbit::ConType::ADD, p1, p2, vW[t]);
        }
    }

    for (int t = t_start; t <= comp_end; ++t) {
        int a = vA[t + OFF], b = vA[t - 1 + OFF], c = vA[t - 2 + OFF], d = vA[t - 3 + OFF];
        int e = vE[t + OFF], f = vE[t - 1 + OFF], g = vE[t - 2 + OFF], h = vE[t - 3 + OFF];

        int s0 = root_S.add_var(), mj = root_S.add_var(), t2 = root_S.add_var();
        int s1 = root_S.add_var(), ch = root_S.add_var();
        int kv = root_S.add_var(sbit::SWord::from_const(K_SHA256[t]));
        int hw = root_S.add_var(), p1 = root_S.add_var(), p2 = root_S.add_var(), t1 = root_S.add_var();

        root_S.add_con(sbit::ConType::LIN_S0, a, s0);
        root_S.add_con(sbit::ConType::MAJ, a, b, c, mj);
        root_S.add_con(sbit::ConType::ADD, s0, mj, t2);

        root_S.add_con(sbit::ConType::LIN_S1, e, s1);
        root_S.add_con(sbit::ConType::CH, e, f, g, ch);
        root_S.add_con(sbit::ConType::ADD, h, vW[t], hw);
        root_S.add_con(sbit::ConType::ADD, s1, ch, p1);
        root_S.add_con(sbit::ConType::ADD, p1, kv, p2);
        root_S.add_con(sbit::ConType::ADD, hw, p2, t1);

        root_S.add_con(sbit::ConType::ADD, d, t1, vE[t + 1 + OFF]);
        root_S.add_con(sbit::ConType::ADD, t1, t2, vA[t + 1 + OFF]);
    }

    auto tp0 = std::chrono::steady_clock::now();
    bool ok0 = root_S.propagate();
    auto tp1 = std::chrono::steady_clock::now();
    std::printf("[ShadowNAF Pre-Propagation] %s (%.2f ms) | Steps:%llu | A4Inv:%llu | GF2:%llu | Mod:%llu\n",
                ok0 ? "OK" : "UNSAT!",
                std::chrono::duration<double, std::milli>(tp1 - tp0).count(),
                static_cast<unsigned long long>(root_S.prop_steps),
                static_cast<unsigned long long>(root_S.a4inv_hits),
                static_cast<unsigned long long>(root_S.gf2_prunes),
                static_cast<unsigned long long>(root_S.mod_prunes));
    if (!ok0) return 1;

    // -------------------------------------------------------------------------
    // 2. Exact Signed-Bit CNF + Shadow Value Channel Graph (ShadowNAFGraph)
    // -------------------------------------------------------------------------
    SignedTrailCnf cnf;
    shadow_prop::ShadowNAFGraph shG;
    SignedWord zero_w = SignedTrailCnf::zero_word();

    SignedWord swA[40], swE[40], swW[32];
    std::array<uint16_t, 32> svA[40], svE[40], svW[32];
    for (int i = 0; i < 40; ++i) { swA[i] = zero_w; swE[i] = zero_w; }
    for (int i = 0; i < 32; ++i) { swW[i] = zero_w; }

    for (int t = t_start - 3; t <= state_hi; ++t) {
        swA[t + OFF] = cnf.alloc_from_sword(root_S.vars[vA[t + OFF]]);
        swE[t + OFF] = cnf.alloc_from_sword(root_S.vars[vE[t + OFF]]);
        if (sc_idx >= 1) {
            svA[t + OFF] = shG.alloc_shadow_word();
            svE[t + OFF] = shG.alloc_shadow_word();
            shG.add_unary_word_vars(swA[t + OFF], svA[t + OFF]);
            shG.add_unary_word_vars(swE[t + OFF], svE[t + OFF]);
        }
    }
    for (int t = 0; t < R; ++t) {
        if (vW[t] >= 0) {
            swW[t] = cnf.alloc_from_sword(root_S.vars[vW[t]]);
            if (sc_idx >= 2) {
                svW[t] = shG.alloc_shadow_word();
                shG.add_unary_word_vars(swW[t], svW[t]);
            }
        }
    }

    // Message schedule expansion W[16..R-1]
    for (int t = 16; t < R; ++t) {
        if (free_prefix) {
            std::vector<SignedWord> terms;
            std::vector<std::array<LinRef, 32>> t_refs;
            if (t - 2 >= t_start && t - 2 <= t_end) {
                SignedWord s1 = cnf.alloc_free_word();
                cnf.emit_lin32(swW[t - 2], s1, 17, 19, 10, true);
                terms.push_back(s1);
                if (sc_idx >= 2) {
                    auto r1 = shadow_prop::ShadowNAFGraph::make_lin_refs(svW[t - 2], 17, 19, 10, true);
                    shG.add_unary_word(s1, r1);
                    t_refs.push_back(r1);
                }
            }
            if (t - 7 >= t_start && t - 7 <= t_end) {
                terms.push_back(swW[t - 7]);
                if (sc_idx >= 2) t_refs.push_back(shadow_prop::ShadowNAFGraph::make_var_refs(svW[t - 7]));
            }
            if (t - 15 >= t_start && t - 15 <= t_end) {
                SignedWord s0 = cnf.alloc_free_word();
                cnf.emit_lin32(swW[t - 15], s0, 7, 18, 3, true);
                terms.push_back(s0);
                if (sc_idx >= 2) {
                    auto r0 = shadow_prop::ShadowNAFGraph::make_lin_refs(svW[t - 15], 7, 18, 3, true);
                    shG.add_unary_word(s0, r0);
                    t_refs.push_back(r0);
                }
            }
            if (t - 16 >= t_start && t - 16 <= t_end) {
                terms.push_back(swW[t - 16]);
                if (sc_idx >= 2) t_refs.push_back(shadow_prop::ShadowNAFGraph::make_var_refs(svW[t - 16]));
            }

            if (terms.size() == 1) {
                for (int i = 0; i < 32; ++i) cnf.add_clause({-terms[0][i].dx});
            } else if (terms.size() == 2) {
                auto c0 = cnf.emit_signed_add32(terms[0], terms[1], zero_w);
                if (sc_idx >= 2) {
                    auto sv_eq = shG.alloc_shadow_word();
                    shG.add_add32(terms[0], terms[1], zero_w, c0, t_refs[0], t_refs[1],
                                  shadow_prop::ShadowNAFGraph::make_var_refs(sv_eq));
                }
            } else if (terms.size() == 3) {
                SignedWord p1 = cnf.alloc_free_word();
                auto c0 = cnf.emit_signed_add32(terms[0], terms[1], p1);
                auto c1 = cnf.emit_signed_add32(p1, terms[2], zero_w);
                if (sc_idx >= 2) {
                    auto sv_p1 = shG.alloc_shadow_word();
                    auto sv_eq = shG.alloc_shadow_word();
                    auto r_p1  = shadow_prop::ShadowNAFGraph::make_var_refs(sv_p1);
                    shG.add_unary_word(p1, r_p1);
                    shG.add_add32(terms[0], terms[1], p1, c0, t_refs[0], t_refs[1], r_p1);
                    shG.add_add32(p1, terms[2], zero_w, c1, r_p1, t_refs[2],
                                  shadow_prop::ShadowNAFGraph::make_var_refs(sv_eq));
                }
            } else if (terms.size() == 4) {
                SignedWord p1 = cnf.alloc_free_word(), p2 = cnf.alloc_free_word();
                auto c0 = cnf.emit_signed_add32(terms[0], terms[1], p1);
                auto c1 = cnf.emit_signed_add32(terms[2], terms[3], p2);
                auto c2 = cnf.emit_signed_add32(p1, p2, zero_w);
                if (sc_idx >= 2) {
                    auto sv_p1 = shG.alloc_shadow_word(), sv_p2 = shG.alloc_shadow_word();
                    auto sv_eq = shG.alloc_shadow_word();
                    auto r_p1 = shadow_prop::ShadowNAFGraph::make_var_refs(sv_p1);
                    auto r_p2 = shadow_prop::ShadowNAFGraph::make_var_refs(sv_p2);
                    shG.add_unary_word(p1, r_p1); shG.add_unary_word(p2, r_p2);
                    shG.add_add32(terms[0], terms[1], p1, c0, t_refs[0], t_refs[1], r_p1);
                    shG.add_add32(terms[2], terms[3], p2, c1, t_refs[2], t_refs[3], r_p2);
                    shG.add_add32(p1, p2, zero_w, c2, r_p1, r_p2,
                                  shadow_prop::ShadowNAFGraph::make_var_refs(sv_eq));
                }
            }
        } else {
            SignedWord s1 = cnf.alloc_free_word(), s0 = cnf.alloc_free_word();
            SignedWord p1 = cnf.alloc_free_word(), p2 = cnf.alloc_free_word();
            cnf.emit_lin32(swW[t - 2],  s1, 17, 19, 10, true);
            cnf.emit_lin32(swW[t - 15], s0,  7, 18,  3, true);
            auto c0 = cnf.emit_signed_add32(s1, swW[t - 7],  p1);
            auto c1 = cnf.emit_signed_add32(s0, swW[t - 16], p2);
            auto c2 = cnf.emit_signed_add32(p1, p2, swW[t]);
            if (sc_idx >= 2) {
                auto r_s1 = shadow_prop::ShadowNAFGraph::make_lin_refs(svW[t - 2],  17, 19, 10, true);
                auto r_s0 = shadow_prop::ShadowNAFGraph::make_lin_refs(svW[t - 15],  7, 18,  3, true);
                auto sv_p1 = shG.alloc_shadow_word(), sv_p2 = shG.alloc_shadow_word();
                auto r_p1 = shadow_prop::ShadowNAFGraph::make_var_refs(sv_p1);
                auto r_p2 = shadow_prop::ShadowNAFGraph::make_var_refs(sv_p2);
                shG.add_unary_word(s1, r_s1); shG.add_unary_word(s0, r_s0);
                shG.add_unary_word(p1, r_p1); shG.add_unary_word(p2, r_p2);
                shG.add_add32(s1, swW[t - 7],  p1, c0, r_s1, shadow_prop::ShadowNAFGraph::make_var_refs(svW[t - 7]),  r_p1);
                shG.add_add32(s0, swW[t - 16], p2, c1, r_s0, shadow_prop::ShadowNAFGraph::make_var_refs(svW[t - 16]), r_p2);
                shG.add_add32(p1, p2, swW[t],  c2, r_p1, r_p2, shadow_prop::ShadowNAFGraph::make_var_refs(svW[t]));
            }
        }
    }

    // Active compression bridge (anchor==4: last 7 rounds delegated to GPU)
    for (int t = t_start; t <= comp_end; ++t) {
        const auto& a = swA[t + OFF];
        const auto& b = swA[t - 1 + OFF];
        const auto& c = swA[t - 2 + OFF];
        const auto& d = swA[t - 3 + OFF];
        const auto& e = swE[t + OFF];
        const auto& f = swE[t - 1 + OFF];
        const auto& g = swE[t - 2 + OFF];
        const auto& h = swE[t - 3 + OFF];

        SignedWord s0 = cnf.alloc_free_word(), mj = cnf.alloc_free_word(), t2 = cnf.alloc_free_word();
        SignedWord s1 = cnf.alloc_free_word(), ch = cnf.alloc_free_word();
        SignedWord hw = cnf.alloc_free_word(), p1 = cnf.alloc_free_word();
        SignedWord p2 = cnf.alloc_free_word(), t1 = cnf.alloc_free_word();

        cnf.emit_lin32(a, s0, 2, 13, 22, false);
        cnf.emit_maj32(a, b, c, mj);
        auto c_t2 = cnf.emit_signed_add32(s0, mj, t2);

        cnf.emit_lin32(e, s1, 6, 11, 25, false);
        cnf.emit_ch32(e, f, g, ch);
        auto c_hw = cnf.emit_signed_add32(h, swW[t], hw);
        auto c_p1 = cnf.emit_signed_add32(s1, ch, p1);
        auto c_p2 = cnf.emit_signed_add_const32(p1, K_SHA256[t], p2);
        auto c_t1 = cnf.emit_signed_add32(hw, p2, t1);

        auto c_en = cnf.emit_signed_add32(d, t1, swE[t + 1 + OFF]);
        auto c_an = cnf.emit_signed_add32(t1, t2, swA[t + 1 + OFF]);

        if (sc_idx >= 1) {
            // A-zinciri: S0 (gomulu), Maj, T2 = S0 + Maj
            auto r_s0  = shadow_prop::ShadowNAFGraph::make_lin_refs(svA[t + OFF], 2, 13, 22, false);
            auto sv_mj = shG.alloc_shadow_word();
            auto sv_t2 = shG.alloc_shadow_word();
            auto r_mj  = shadow_prop::ShadowNAFGraph::make_var_refs(sv_mj);
            auto r_t2  = shadow_prop::ShadowNAFGraph::make_var_refs(sv_t2);
            shG.add_unary_word(s0, r_s0);
            shG.add_unary_word(mj, r_mj);
            shG.add_unary_word(t2, r_t2);
            shG.add_maj_word(a, b, c, mj, svA[t + OFF], svA[t - 1 + OFF], svA[t - 2 + OFF], sv_mj);
            shG.add_add32(s0, mj, t2, c_t2, r_s0, r_mj, r_t2);

            // E-zinciri: S1 (gomulu), Ch, p1 = S1 + Ch, p2 = p1 + K[t]
            auto r_s1  = shadow_prop::ShadowNAFGraph::make_lin_refs(svE[t + OFF], 6, 11, 25, false);
            auto sv_ch = shG.alloc_shadow_word();
            auto sv_p1 = shG.alloc_shadow_word();
            auto sv_p2 = shG.alloc_shadow_word();
            auto r_ch  = shadow_prop::ShadowNAFGraph::make_var_refs(sv_ch);
            auto r_p1  = shadow_prop::ShadowNAFGraph::make_var_refs(sv_p1);
            auto r_p2  = shadow_prop::ShadowNAFGraph::make_var_refs(sv_p2);
            shG.add_unary_word(s1, r_s1);
            shG.add_unary_word(ch, r_ch);
            shG.add_unary_word(p1, r_p1);
            shG.add_unary_word(p2, r_p2);
            shG.add_ch_word(e, f, g, ch, svE[t + OFF], svE[t - 1 + OFF], svE[t - 2 + OFF], sv_ch);
            shG.add_add32(s1, ch, p1, c_p1, r_s1, r_ch, r_p1);
            shG.add_add_const32(p1, K_SHA256[t], p2, c_p2, r_p1, r_p2);

            // Birlesik Kopru (scope==2): HW, T1, E[t+1] = D + T1, A[t+1] = T1 + T2
            if (sc_idx >= 2) {
                auto sv_hw = shG.alloc_shadow_word();
                auto sv_t1 = shG.alloc_shadow_word();
                auto r_hw  = shadow_prop::ShadowNAFGraph::make_var_refs(sv_hw);
                auto r_t1  = shadow_prop::ShadowNAFGraph::make_var_refs(sv_t1);
                shG.add_unary_word(hw, r_hw);
                shG.add_unary_word(t1, r_t1);
                shG.add_add32(h, swW[t], hw, c_hw,
                              shadow_prop::ShadowNAFGraph::make_var_refs(svE[t - 3 + OFF]),
                              shadow_prop::ShadowNAFGraph::make_var_refs(svW[t]), r_hw);
                shG.add_add32(hw, p2, t1, c_t1, r_hw, r_p2, r_t1);
                shG.add_add32(d, t1, swE[t + 1 + OFF], c_en,
                              shadow_prop::ShadowNAFGraph::make_var_refs(svA[t - 3 + OFF]), r_t1,
                              shadow_prop::ShadowNAFGraph::make_var_refs(svE[t + 1 + OFF]));
                shG.add_add32(t1, t2, swA[t + 1 + OFF], c_an, r_t1, r_t2,
                              shadow_prop::ShadowNAFGraph::make_var_refs(svA[t + 1 + OFF]));
            }
        }
    }

    if (tail_split && sc_idx >= 1) {
        shG.level0_eqs.push_back({{LinRef::var(svA[t_split + OFF][31]),
                                   LinRef::var(svA[t_split - 2 + OFF][31]), {}, {}}, 2, 0});
    }
    if (sc_idx >= 1) shG.finalize();

    if (anchor_mode == 1) {
        bool already_true = false;
        for (int i = 0; i < 32; ++i) if (swW[t_end][i].dx == SignedTrailCnf::LIT_TRUE) already_true = true;
        if (!already_true) {
            for (int i = 0; i < 32; ++i) {
                if (swW[t_end][i].dx != SignedTrailCnf::LIT_FALSE) cnf.clauses.push_back(swW[t_end][i].dx);
            }
            cnf.clauses.push_back(0);
            cnf.clause_count++;
        }
    }

    std::vector<int> free_state_dx;
    int fixed_state_ones = 0;
    for (int t = t_start + 1; t <= hw_hi; ++t) {
        for (const SignedWord* pw : {&swA[t + OFF], &swE[t + OFF]}) {
            for (int i = 0; i < 32; ++i) {
                int l = (*pw)[i].dx;
                if (l == SignedTrailCnf::LIT_TRUE) fixed_state_ones++;
                else if (l != SignedTrailCnf::LIT_FALSE) free_state_dx.push_back(l);
            }
        }
    }

    std::vector<int> free_msg_dx;
    int fixed_msg_ones = 0;
    for (int t = t_start; t <= t_end; ++t) {
        for (int i = 0; i < 32; ++i) {
            int l = swW[t][i].dx;
            if (l == SignedTrailCnf::LIT_TRUE) fixed_msg_ones++;
            else if (l != SignedTrailCnf::LIT_FALSE) free_msg_dx.push_back(l);
        }
    }

    std::vector<int> cegar_lits;
    auto push_lit = [&](int l) { if (l > 1) cegar_lits.push_back(l); };
    for (int t = t_start + 1; t <= hw_hi; ++t) {
        for (int i = 0; i < 32; ++i) {
            push_lit(swA[t + OFF][i].p); push_lit(swA[t + OFF][i].n);
            push_lit(swE[t + OFF][i].p); push_lit(swE[t + OFF][i].n);
        }
    }
    for (int t = t_start; t <= t_end; ++t) {
        for (int i = 0; i < 32; ++i) {
            push_lit(swW[t][i].p); push_lit(swW[t][i].n);
        }
    }

    std::printf("[Signed CNF] Vars:%d | Clauses:%llu | FixedBits:%llu | Th34c:%llu | StateFreeDx:%zu (+%d fixed)\n",
                cnf.next_var - 1,
                static_cast<unsigned long long>(cnf.clause_count),
                static_cast<unsigned long long>(cnf.fixed_bits),
                static_cast<unsigned long long>(cnf.th34c_saves),
                free_state_dx.size(), fixed_state_ones);
    if (sc_idx >= 1) {
        std::printf("[ShadowNAFPropagator] ShadowVars:%d (%d uint64/row) | Gates:%zu | ObservedSATVars:%zu | L0Eqs:%zu\n",
                    shG.n_shadow_vars, (shG.n_shadow_vars + 63) / 64,
                    shG.gates.size(), shG.observed_vars.size(), shG.level0_eqs.size());
    }
    std::fflush(stdout);

    // -------------------------------------------------------------------------
    // 3. 24-core CaDiCaL 3.1.0 + IPASIR-UP ShadowNAFPropagator + CEGAR
    // -------------------------------------------------------------------------
    const std::vector<int> auto_k_queue = {
        24, 32, 40, 48, 52, 56, 60, 64, 68, 72, 76, 80,
        84, 88, 92, 96, 104, 112, 64, 72, 78, 82, 84, 88
    };
    std::atomic<size_t> k_cursor{0};
    std::atomic<bool> stop_all{false};
    std::atomic<bool> true_unsat{false};
    std::atomic<int>  best_hw{999999};
    std::atomic<int>  finished_threads{0};
    std::atomic<bool> first_found{false};
    std::chrono::steady_clock::time_point first_found_tp;

    std::vector<WorkerState> wstats(static_cast<size_t>(n_threads));
    shadow_prop::PropStats prop_stats;
    SignedTrailResult best_res;
    std::mutex res_mtx;

    auto ts0 = std::chrono::steady_clock::now();

    auto worker_fn = [&](int tid) {
        int attempt = 0;
        while (!stop_all.load(std::memory_order_relaxed)) {
            int my_k = 0;
            if (max_hw > 0)      my_k = max_hw;
            else if (max_hw == 0) my_k = 0;
            else {
                if (tid == 0 && attempt == 0) my_k = hw_cap;
                else {
                    size_t idx = k_cursor.fetch_add(1u, std::memory_order_relaxed);
                    my_k = (idx < auto_k_queue.size()) ? auto_k_queue[idx] : 0;
                }
            }

            int cur_best = best_hw.load(std::memory_order_relaxed);
            if (cur_best < 999999 && (my_k == 0 || my_k >= cur_best)) break;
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
            if (my_k > 0 && !free_state_dx.empty()) {
                emit_at_most_k(sat, local_next_var, free_state_dx, my_k);
            }
            if (msg_hw_cap > 0 && !free_msg_dx.empty()) {
                int rem_m = msg_hw_cap - fixed_msg_ones;
                emit_at_most_k(sat, local_next_var, free_msg_dx, rem_m);
            }
            for (int plit : cnf.sparse_phase_lits) sat.phase(plit);

            // IPASIR-UP ShadowNAFPropagator baglantisi
            std::unique_ptr<shadow_prop::ShadowNAFPropagator> ext_prop;
            if (sc_idx >= 1) {
                ext_prop = std::make_unique<shadow_prop::ShadowNAFPropagator>(affine_tbl, shG, &prop_stats, sc_idx >= 3, true);
                sat.connect_external_propagator(ext_prop.get());
                ext_prop->register_observed_vars(sat);
            }

            TrailTerminator term(stop_all, best_hw, my_k);
            ProgressLearner learner(wstats[static_cast<size_t>(tid)].learned);
            sat.connect_terminator(&term);
            sat.connect_learner(&learner);

            while (!stop_all.load(std::memory_order_relaxed)) {
                int res = sat.solve();
                if (res == 10) {
                    std::array<uint32_t, 40> pA{}, nA{}, pE{}, nE{};
                    std::array<uint32_t, 32> pW{}, nW{};
                    for (int t = t_start - 3; t <= state_hi; ++t) {
                        SignedTrailCnf::read_signed_word(sat, swA[t + OFF], pA[t + OFF], nA[t + OFF]);
                        SignedTrailCnf::read_signed_word(sat, swE[t + OFF], pE[t + OFF], nE[t + OFF]);
                    }
                    for (int t = 0; t < R; ++t) {
                        if (vW[t] >= 0) SignedTrailCnf::read_signed_word(sat, swW[t], pW[t], nW[t]);
                    }

                    sbit::Solver chk = root_S;
                    bool ok_inj = true;
                    for (int t = t_start + 1; t <= hw_hi && ok_inj; ++t) {
                        if (!intersect_signed_word(chk.vars[vA[t + OFF]], pA[t + OFF], nA[t + OFF])) ok_inj = false;
                        if (!intersect_signed_word(chk.vars[vE[t + OFF]], pE[t + OFF], nE[t + OFF])) ok_inj = false;
                    }
                    for (int t = t_start; t <= t_end && ok_inj; ++t) {
                        if (!intersect_signed_word(chk.vars[vW[t]], pW[t], nW[t])) ok_inj = false;
                    }
                    bool ok_sbit = ok_inj && chk.propagate();

                    if (!ok_sbit) {
                        wstats[static_cast<size_t>(tid)].phantoms.fetch_add(1u, std::memory_order_relaxed);
                        std::vector<int> block;
                        block.reserve(cegar_lits.size());
                        for (int l : cegar_lits) block.push_back((sat.val(l) > 0) ? -l : l);
                        for (int bl : block) sat.add(bl);
                        sat.add(0);
                        continue;
                    }

                    int st_hw = 0;
                    for (int t = t_start + 1; t <= hw_hi; ++t) {
                        st_hw += __builtin_popcount(pA[t + OFF] | nA[t + OFF])
                               + __builtin_popcount(pE[t + OFF] | nE[t + OFF]);
                    }
                    int m_hw = 0;
                    for (int t = t_start; t <= t_end; ++t) m_hw += __builtin_popcount(pW[t] | nW[t]);
                    int fixed_cnt = 0;
                    for (const auto& sw : chk.vars) fixed_cnt += sw.fixed_bit_count();

                    auto now = std::chrono::steady_clock::now();
                    double ms = std::chrono::duration<double, std::milli>(now - ts0).count();

                    {
                        std::lock_guard<std::mutex> lk(res_mtx);
                        int prev = best_hw.load(std::memory_order_relaxed);
                        if (st_hw < prev || (st_hw == prev && m_hw < best_res.msg_hw)) {
                            best_hw.store(st_hw, std::memory_order_relaxed);
                            best_res.valid = true;
                            best_res.state_hw = st_hw;
                            best_res.msg_hw = m_hw;
                            best_res.sbit_fixed_bits = fixed_cnt;
                            best_res.winner_tid = tid;
                            best_res.winner_k   = my_k;
                            best_res.found_ms   = ms;
                            best_res.pA = pA; best_res.nA = nA;
                            best_res.pE = pE; best_res.nE = nE;
                            best_res.pW = pW; best_res.nW = nW;

                            if (st_hw <= hw_cap && !first_found.load(std::memory_order_relaxed)) {
                                first_found_tp = now;
                                first_found.store(true, std::memory_order_relaxed);
                            }

                            std::printf("  [T%02d | %7.1f ms] SHADOW-CONSISTENT TRAIL! StateHW=%d | MsgHW=%d | sbitFixed=%d | K=%s\n",
                                        tid, ms, st_hw, m_hw, fixed_cnt,
                                        (my_k == 0) ? "inf" : std::to_string(my_k).c_str());
                            std::fflush(stdout);
                        }
                    }

                    if (max_hw >= 0) stop_all.store(true, std::memory_order_relaxed);
                    break;
                } else if (res == 20) {
                    if (my_k == 0 || max_hw > 0) {
                        true_unsat.store(true, std::memory_order_relaxed);
                        stop_all.store(true, std::memory_order_relaxed);
                    } else {
                        std::lock_guard<std::mutex> lk(res_mtx);
                        if (my_k < best_hw.load(std::memory_order_relaxed)) {
                            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - ts0).count();
                            std::printf("  [T%02d | %7.1f ms] K<=%d UNSAT (proven lower bound)\n", tid, ms, my_k);
                            std::fflush(stdout);
                        }
                    }
                    break;
                } else {
                    break;
                }
            }

            sat.disconnect_learner();
            sat.disconnect_terminator();
            if (ext_prop) sat.disconnect_external_propagator();

            if (max_hw >= 0) break;
            attempt++;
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
        auto now = std::chrono::steady_clock::now();

        if (max_hw < 0 && first_found.load(std::memory_order_relaxed)) {
            if (std::chrono::duration<double>(now - first_found_tp).count() >= 4.0) {
                stop_all.store(true, std::memory_order_relaxed);
                break;
            }
        }
        if (stop_all.load(std::memory_order_relaxed)) break;

        if (std::chrono::duration<double>(now - last_report).count() >= 2.0) {
            last_report = now;
            double elapsed = std::chrono::duration<double>(now - ts0).count();
            uint64_t tot_l = 0, tot_p = 0;
            int min_k = 999999, max_k = -1, n_inf = 0, n_act = 0;
            for (int i = 0; i < n_threads; ++i) {
                tot_l += wstats[static_cast<size_t>(i)].learned.load(std::memory_order_relaxed);
                tot_p += wstats[static_cast<size_t>(i)].phantoms.load(std::memory_order_relaxed);
                int ck = wstats[static_cast<size_t>(i)].cur_k.load(std::memory_order_relaxed);
                if (ck == 0) { n_inf++; n_act++; }
                else if (ck > 0) { min_k = std::min(min_k, ck); max_k = std::max(max_k, ck); n_act++; }
            }
            uint64_t pc  = prop_stats.conflicts.load(std::memory_order_relaxed);
            uint64_t pl  = prop_stats.conflict_lits_sum.load(std::memory_order_relaxed);
            uint64_t ceq = prop_stats.cpl_eqs.load(std::memory_order_relaxed);
            uint64_t ccf = prop_stats.cpl_conflicts.load(std::memory_order_relaxed);
            double avg_lit = pc ? (static_cast<double>(pl) / static_cast<double>(pc)) : 0.0;

            std::lock_guard<std::mutex> lk(res_mtx);
            std::printf("  [Live | %5.1fs | %2dT] Learned: %.1fk (%.1fk/s) | Farkas:%llu (Avg:%.1f) | CPL:%llu/%llu | CEGAR:%llu | K:[%d..%d]+%dinf\n",
                        elapsed, n_act, tot_l / 1000.0, (tot_l / 1000.0) / std::max(0.001, elapsed),
                        static_cast<unsigned long long>(pc), avg_lit,
                        static_cast<unsigned long long>(ceq), static_cast<unsigned long long>(ccf),
                        static_cast<unsigned long long>(tot_p),
                        (min_k == 999999 ? 0 : min_k), (max_k < 0 ? 0 : max_k), n_inf);
            std::fflush(stdout);
        }
    }

    for (auto& th : threads) th.join();
    auto ts1 = std::chrono::steady_clock::now();
    double tot_ms = std::chrono::duration<double, std::milli>(ts1 - ts0).count();

    uint64_t tot_learned = 0, tot_phantoms = 0;
    for (int i = 0; i < n_threads; ++i) {
        tot_learned  += wstats[static_cast<size_t>(i)].learned.load();
        tot_phantoms += wstats[static_cast<size_t>(i)].phantoms.load();
    }
    uint64_t tot_pconf = prop_stats.conflicts.load();
    double avg_plit = tot_pconf ? (static_cast<double>(prop_stats.conflict_lits_sum.load()) / static_cast<double>(tot_pconf)) : 0.0;

    if (!best_res.valid) {
        std::printf("[sfs_trail v3] Result: %s | Time: %.2f ms | Learned: %llu | FarkasConf: %llu (AvgLit:%.1f) | CEGARRed: %llu\n",
                    true_unsat.load() ? "TRUE UNSAT!" : "STOPPED",
                    tot_ms, static_cast<unsigned long long>(tot_learned),
                    static_cast<unsigned long long>(tot_pconf), avg_plit,
                    static_cast<unsigned long long>(tot_phantoms));
        return 1;
    }

    std::printf("\n=== [SHADOW-CONSISTENT %d-ROUND SIGNED TRAIL (v3) | Time: %.2f ms (First: %.2f ms)] ===\n",
                R, tot_ms, best_res.found_ms);
    std::printf("  Winner: T%02d (K=%s) | StateHW=%d | MsgHW=%d | sbitFixed=%d | FarkasConf=%llu (AvgLit:%.1f) | CEGARRed=%llu\n",
                best_res.winner_tid,
                (best_res.winner_k == 0) ? "inf" : std::to_string(best_res.winner_k).c_str(),
                best_res.state_hw, best_res.msg_hw, best_res.sbit_fixed_bits,
                static_cast<unsigned long long>(tot_pconf), avg_plit,
                static_cast<unsigned long long>(tot_phantoms));

    std::printf("\n  Round |   ΔW[t]  (hw) |   ΔA[t]  (hw) |   ΔE[t]  (hw)\n");
    std::printf("  ----+---------------+---------------+--------------\n");
    for (int t = t_start; t <= state_hi; ++t) {
        uint32_t dW = (t <= t_end) ? (best_res.pW[t] - best_res.nW[t]) : 0u;
        int hwW     = (t <= t_end) ? __builtin_popcount(best_res.pW[t] | best_res.nW[t]) : 0;
        uint32_t dA = best_res.pA[t + OFF] - best_res.nA[t + OFF];
        int hwA     = __builtin_popcount(best_res.pA[t + OFF] | best_res.nA[t + OFF]);
        uint32_t dE = best_res.pE[t + OFF] - best_res.nE[t + OFF];
        int hwE     = __builtin_popcount(best_res.pE[t + OFF] | best_res.nE[t + OFF]);
        std::printf("  %2d  | %08X (%2d) | %08X (%2d) | %08X (%2d)\n",
                    t, dW, hwW, dA, hwA, dE, hwE);
    }

    if (!out_file.empty()) {
        std::ofstream ofs(out_file);
        if (ofs) {
            ofs << "SIGNED_TRAIL_V2 " << R << " " << kL << " " << kR << " " << anchor_mode << "\n";
            for (int t = 0; t < R; ++t) {
                char buf[48];
                std::snprintf(buf, sizeof(buf), "W %d %08X %08X\n", t, best_res.pW[t], best_res.nW[t]);
                ofs << buf;
            }
            for (int t = t_start - 3; t <= state_hi; ++t) {
                char buf[80];
                std::snprintf(buf, sizeof(buf), "S %d %08X %08X %08X %08X\n",
                              t, best_res.pA[t + OFF], best_res.nA[t + OFF],
                              best_res.pE[t + OFF], best_res.nE[t + OFF]);
                ofs << buf;
            }
            std::printf("\n  [Saved] Shadow-consistent signed trail written: %s\n", out_file.c_str());
        }
    }
    return 0;
}
