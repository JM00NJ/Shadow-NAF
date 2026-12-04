// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
#pragma once

#include "cadical.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iterator>
#include <map>
#include <tuple>
#include <utility>
#include <vector>

namespace shadow_prop {

static constexpr int LIT_TRUE  =  1;
static constexpr int LIT_FALSE = -1;

struct SignedBit {
    int p;
    int n;
    int dx;
};

using SignedWord = std::array<SignedBit, 32>;

struct LinRef {
    uint16_t vars[3] = {0, 0, 0};
    uint8_t  n       = 0;
    uint8_t  c_rhs   = 0;

    static LinRef constant(uint8_t c) { return {{0, 0, 0}, 0, static_cast<uint8_t>(c & 1u)}; }
    static LinRef var(uint16_t v)     { return {{v, 0, 0}, 1, 0}; }
    static LinRef xor2(uint16_t a, uint16_t b) { return {{a, b, 0}, 2, 0}; }
    static LinRef xor3(uint16_t a, uint16_t b, uint16_t c) { return {{a, b, c}, 3, 0}; }
};

struct LocalEq {
    uint8_t mask;
    uint8_t rhs;
};

struct GateRule {
    bool    realizable = false;
    uint8_t n_eqs      = 0;
    LocalEq eqs[5]     = {};
};

struct CplRule {
    uint8_t trig_mask = 0; // 1..15
    uint8_t trig_rhs  = 0; // 0..1
    uint8_t n_out     = 0; // 1 veya 2
    LocalEq outs[2]   = {};
};

// -----------------------------------------------------------------------------
// Open-Time Affine + CPL 10+10 Tables (Synthesis #3 fully verified)
// -----------------------------------------------------------------------------
struct AffineGateTables {
    std::array<GateRule, 81>  maj{};
    std::array<GateRule, 81>  ch{};
    std::array<GateRule, 243> fa{};
    std::array<GateRule, 243> fa_lsb{};
    std::array<GateRule, 243> fa_msb{};
    std::array<GateRule, 81>  fa_const0{};
    std::array<GateRule, 81>  fa_const1{};

    std::array<CplRule, 10>   cpl_maj{}; // Synthesis #3: exact 10 rules (0 irreducible 2-eq)
    std::array<CplRule, 10>   cpl_ch{};  // Synthesis #3: exact 10 rules (0 irreducible 2-eq)
    bool ready = false;

    static void build_rule_from_bucket(int k_vars, const std::vector<uint8_t>& pts_raw,
                                       bool skip_passive, GateRule& out) {
        out = GateRule{};
        if (pts_raw.empty()) return;
        std::vector<uint8_t> pts = pts_raw;
        std::sort(pts.begin(), pts.end());
        pts.erase(std::unique(pts.begin(), pts.end()), pts.end());
        out.realizable = true;
        if (skip_passive) return;

        for (uint8_t u : pts) {
            for (uint8_t v : pts) {
                for (uint8_t w : pts) {
                    uint8_t comb = static_cast<uint8_t>(u ^ v ^ w);
                    assert(std::binary_search(pts.begin(), pts.end(), comb));
                }
            }
        }

        uint8_t piv_mask[5] = {};
        uint8_t piv_rhs[5]  = {};
        bool    piv_has[5]  = {};

        const int max_m = (1 << k_vars);
        for (int m = 1; m < max_m; ++m) {
            uint8_t r0 = static_cast<uint8_t>(__builtin_parity(pts[0] & m));
            bool ok = true;
            for (size_t i = 1; i < pts.size(); ++i) {
                if (static_cast<uint8_t>(__builtin_parity(pts[i] & m)) != r0) { ok = false; break; }
            }
            if (!ok) continue;

            uint8_t cm = static_cast<uint8_t>(m), cr = r0;
            for (int b = k_vars - 1; b >= 0; --b) {
                if ((cm >> b) & 1u) {
                    if (piv_has[b]) { cm ^= piv_mask[b]; cr ^= piv_rhs[b]; }
                    else { piv_has[b] = true; piv_mask[b] = cm; piv_rhs[b] = cr; break; }
                }
            }
        }
        for (int b = 0; b < k_vars; ++b) {
            if (!piv_has[b]) continue;
            for (int up = b + 1; up < k_vars; ++up) {
                if (piv_has[up] && ((piv_mask[up] >> b) & 1u)) {
                    piv_mask[up] ^= piv_mask[b];
                    piv_rhs[up]  ^= piv_rhs[b];
                }
            }
        }
        for (int b = 0; b < k_vars; ++b) {
            if (piv_has[b]) out.eqs[out.n_eqs++] = {piv_mask[b], piv_rhs[b]};
        }

        std::vector<uint8_t> sol;
        for (int v = 0; v < max_m; ++v) {
            bool sat = true;
            for (uint8_t e = 0; e < out.n_eqs; ++e) {
                if (static_cast<uint8_t>(__builtin_parity(v & out.eqs[e].mask)) != out.eqs[e].rhs) {
                    sat = false; break;
                }
            }
            if (sat) sol.push_back(static_cast<uint8_t>(v));
        }
        assert(sol == pts);
    }

    static void build_cpl10_from_truth(const std::vector<uint8_t>& truth8, std::array<CplRule, 10>& out) {
        assert(truth8.size() == 8u);
        int cnt = 0;
        for (uint8_t tm = 1; tm <= 15; ++tm) {
            for (uint8_t tr = 0; tr <= 1; ++tr) {
                std::vector<uint8_t> sub;
                for (uint8_t p : truth8) {
                    if (static_cast<uint8_t>(__builtin_parity(p & tm)) == tr) sub.push_back(p);
                }
                if (sub.empty() || sub.size() == 8u) continue;

                // Tetikleyiciyi pivot olarak koy, yeni bagimsiz lineer denklemleri cikar
                uint8_t piv_m[4] = {}, piv_r[4] = {};
                bool    piv_h[4] = {};
                auto ins = [&](uint8_t cm, uint8_t cr) -> bool {
                    for (int b = 3; b >= 0; --b) {
                        if ((cm >> b) & 1u) {
                            if (piv_h[b]) { cm ^= piv_m[b]; cr ^= piv_r[b]; }
                            else { piv_h[b] = true; piv_m[b] = cm; piv_r[b] = cr; return true; }
                        }
                    }
                    return false;
                };
                ins(tm, tr);

                CplRule rule{};
                rule.trig_mask = tm;
                rule.trig_rhs  = tr;
                for (uint8_t em = 1; em <= 15; ++em) {
                    uint8_t er = static_cast<uint8_t>(__builtin_parity(sub[0] & em));
                    bool ok = true;
                    for (size_t i = 1; i < sub.size(); ++i) {
                        if (static_cast<uint8_t>(__builtin_parity(sub[i] & em)) != er) { ok = false; break; }
                    }
                    if (!ok) continue;
                    if (ins(em, er)) {
                        assert(rule.n_out < 2);
                        rule.outs[rule.n_out++] = {em, er};
                    }
                }
                if (rule.n_out > 0) {
                    // Teorem S3.1: 10/10 tam-afin dogrulamasi (|sub| in {2, 4})
                    assert(sub.size() == 2u || sub.size() == 4u);
                    for (uint8_t u : sub)
                        for (uint8_t v : sub)
                            for (uint8_t w : sub)
                                assert(std::binary_search(sub.begin(), sub.end(), static_cast<uint8_t>(u ^ v ^ w)));
                    assert(cnt < 10);
                    out[static_cast<size_t>(cnt++)] = rule;
                }
            }
        }
        assert(cnt == 10);
    }

    static inline int idx4(int d0, int d1, int d2, int d3) {
        return (((d0 + 1) * 3 + (d1 + 1)) * 3 + (d2 + 1)) * 3 + (d3 + 1);
    }

    static inline int idx5(int d0, int d1, int d2, int d3, int d4) {
        return idx4(d0, d1, d2, d3) * 3 + (d4 + 1);
    }

    void init() {
        if (ready) return;

        // 1. MAJ + CPL_MAJ_10
        {
            std::array<std::vector<uint8_t>, 81> b{};
            std::vector<uint8_t> truth_maj;
            for (int m = 0; m < 64; ++m) {
                int a0=(m>>0)&1, a1=(m>>1)&1, b0=(m>>2)&1, b1=(m>>3)&1, c0=(m>>4)&1, c1=(m>>5)&1;
                int z0 = (a0 & b0) ^ (a0 & c0) ^ (b0 & c0);
                int z1 = (a1 & b1) ^ (a1 & c1) ^ (b1 & c1);
                int id = idx4(a1 - a0, b1 - b0, c1 - c0, z1 - z0);
                b[id].push_back(static_cast<uint8_t>(a0 | (b0 << 1) | (c0 << 2) | (z0 << 3)));
            }
            for (int x = 0; x < 8; ++x) {
                int a0=(x>>0)&1, b0=(x>>1)&1, c0=(x>>2)&1;
                int z0 = (a0 & b0) ^ (a0 & c0) ^ (b0 & c0);
                truth_maj.push_back(static_cast<uint8_t>(a0 | (b0 << 1) | (c0 << 2) | (z0 << 3)));
            }
            std::sort(truth_maj.begin(), truth_maj.end());
            build_cpl10_from_truth(truth_maj, cpl_maj);

            int pass_id = idx4(0, 0, 0, 0), cnt = 0;
            for (int i = 0; i < 81; ++i) {
                build_rule_from_bucket(4, b[i], i == pass_id, maj[i]);
                if (maj[i].realizable) cnt++;
            }
            assert(cnt == 33);
        }

        // 2. CH + CPL_CH_10
        {
            std::array<std::vector<uint8_t>, 81> b{};
            std::vector<uint8_t> truth_ch;
            for (int m = 0; m < 64; ++m) {
                int e0=(m>>0)&1, e1=(m>>1)&1, f0=(m>>2)&1, f1=(m>>3)&1, g0=(m>>4)&1, g1=(m>>5)&1;
                int z0 = (e0 & f0) ^ ((1 ^ e0) & g0);
                int z1 = (e1 & f1) ^ ((1 ^ e1) & g1);
                int id = idx4(e1 - e0, f1 - f0, g1 - g0, z1 - z0);
                b[id].push_back(static_cast<uint8_t>(e0 | (f0 << 1) | (g0 << 2) | (z0 << 3)));
            }
            for (int x = 0; x < 8; ++x) {
                int e0=(x>>0)&1, f0=(x>>1)&1, g0=(x>>2)&1;
                int z0 = (e0 & f0) ^ ((1 ^ e0) & g0);
                truth_ch.push_back(static_cast<uint8_t>(e0 | (f0 << 1) | (g0 << 2) | (z0 << 3)));
            }
            std::sort(truth_ch.begin(), truth_ch.end());
            build_cpl10_from_truth(truth_ch, cpl_ch);

            int pass_id = idx4(0, 0, 0, 0), cnt = 0;
            for (int i = 0; i < 81; ++i) {
                build_rule_from_bucket(4, b[i], i == pass_id, ch[i]);
                if (ch[i].realizable) cnt++;
            }
            assert(cnt == 45);
        }

        // 3. FA, FA_LSB, FA_MSB, FA_CONST0, FA_CONST1
        {
            std::array<std::vector<uint8_t>, 243> b_fa{}, b_lsb{}, b_msb{};
            std::array<std::vector<uint8_t>, 81>  b_c0{}, b_c1{};
            for (int m = 0; m < 64; ++m) {
                int x0=(m>>0)&1, x1=(m>>1)&1, y0=(m>>2)&1, y1=(m>>3)&1, c0=(m>>4)&1, c1=(m>>5)&1;
                int sum0 = x0 + y0 + c0, sum1 = x1 + y1 + c1;
                int s0 = sum0 & 1, co0 = sum0 >> 1;
                int s1 = sum1 & 1, co1 = sum1 >> 1;
                int id5 = idx5(x1 - x0, y1 - y0, c1 - c0, s1 - s0, co1 - co0);

                b_fa[id5].push_back(static_cast<uint8_t>(x0 | (y0 << 1) | (c0 << 2) | (s0 << 3) | (co0 << 4)));
                b_msb[id5].push_back(static_cast<uint8_t>(x0 | (y0 << 1) | (c0 << 2) | (s0 << 3)));
                if (c0 == 0 && c1 == 0) {
                    b_lsb[id5].push_back(static_cast<uint8_t>(x0 | (y0 << 1) | (s0 << 2) | (co0 << 3)));
                }
                if (y0 == 0 && y1 == 0) {
                    int id4 = idx4(x1 - x0, c1 - c0, s1 - s0, co1 - co0);
                    b_c0[id4].push_back(static_cast<uint8_t>(x0 | (c0 << 1) | (s0 << 2) | (co0 << 3)));
                }
                if (y0 == 1 && y1 == 1) {
                    int id4 = idx4(x1 - x0, c1 - c0, s1 - s0, co1 - co0);
                    b_c1[id4].push_back(static_cast<uint8_t>(x0 | (c0 << 1) | (s0 << 2) | (co0 << 3)));
                }
            }
            int pass5 = idx5(0, 0, 0, 0, 0), cnt5 = 0;
            for (int i = 0; i < 243; ++i) {
                build_rule_from_bucket(5, b_fa[i],  i == pass5, fa[i]);
                build_rule_from_bucket(4, b_lsb[i], i == pass5, fa_lsb[i]);
                build_rule_from_bucket(4, b_msb[i], i == pass5, fa_msb[i]);
                if (fa[i].realizable) cnt5++;
            }
            assert(cnt5 == 33);

            int pass4 = idx4(0, 0, 0, 0);
            for (int i = 0; i < 81; ++i) {
                build_rule_from_bucket(4, b_c0[i], i == pass4, fa_const0[i]);
                build_rule_from_bucket(4, b_c1[i], i == pass4, fa_const1[i]);
            }
        }
        ready = true;
    }
};

// -----------------------------------------------------------------------------
// Seviye-Sirali MSB F2-Farkas Tabani + Duz lit_pool (CPL Kaskad-Saglam & O(Delta))
// -----------------------------------------------------------------------------
struct EqRecord {
    uint32_t lit_off;
    uint16_t lit_len;
    uint32_t level;
};

struct IncF2Basis {
    int n_vars  = 0;
    int n_words = 0;

    std::vector<uint8_t>               piv_valid;
    std::vector<uint64_t>              piv_masks;
    std::vector<uint8_t>               piv_rhs;
    std::vector<std::vector<uint32_t>> piv_certs;

    std::vector<std::pair<uint32_t, uint32_t>> pivot_trail;
    std::vector<EqRecord>                      eq_store;
    std::vector<int32_t>                       lit_pool;

    std::vector<uint64_t> cur_vm;
    std::vector<uint32_t> cur_cert;
    std::vector<uint32_t> tmp_cert;

    void init(int num_vars) {
        n_vars  = std::max(1, num_vars);
        n_words = (n_vars + 63) / 64;
        piv_valid.assign(static_cast<size_t>(n_vars), 0u);
        piv_masks.assign(static_cast<size_t>(n_vars) * static_cast<size_t>(n_words), 0ULL);
        piv_rhs.assign(static_cast<size_t>(n_vars), 0u);
        piv_certs.assign(static_cast<size_t>(n_vars), {});
        pivot_trail.clear();
        pivot_trail.reserve(static_cast<size_t>(n_vars));
        eq_store.clear();
        eq_store.reserve(static_cast<size_t>(n_vars) * 2u);
        lit_pool.clear();
        lit_pool.reserve(static_cast<size_t>(n_vars) * 8u);
        cur_vm.assign(static_cast<size_t>(n_words), 0ULL);
        cur_cert.reserve(64);
        tmp_cert.reserve(64);
    }

    // Donus: 0 = REDUNDANT, 1 = INSERTED, -1 = CONFLICT
    int add_cur_equation(int top_w, uint8_t rhs,
                         const int32_t* rlits, uint16_t n_lits,
                         uint32_t level,
                         std::vector<int>& conflict_out) {
        uint32_t eid = static_cast<uint32_t>(eq_store.size());
        uint32_t off = static_cast<uint32_t>(lit_pool.size());
        for (uint16_t k = 0; k < n_lits; ++k) lit_pool.push_back(rlits[k]);
        eq_store.push_back({off, n_lits, level});

        cur_cert.clear();
        cur_cert.push_back(eid);

        int w = std::min(top_w, n_words - 1);
        while (w >= 0) {
            while (w >= 0 && cur_vm[static_cast<size_t>(w)] == 0ULL) --w;
            if (w < 0) break;

            int bit = 63 - __builtin_clzll(cur_vm[static_cast<size_t>(w)]);
            int piv = (w << 6) | bit;

            if (piv_valid[static_cast<size_t>(piv)]) {
                const uint64_t* pm = &piv_masks[static_cast<size_t>(piv) * static_cast<size_t>(n_words)];
                for (int j = 0; j <= w; ++j) cur_vm[static_cast<size_t>(j)] ^= pm[j];
                rhs ^= piv_rhs[static_cast<size_t>(piv)];

                tmp_cert.clear();
                const auto& pc = piv_certs[static_cast<size_t>(piv)];
                std::set_symmetric_difference(
                    cur_cert.begin(), cur_cert.end(),
                    pc.begin(), pc.end(),
                    std::back_inserter(tmp_cert));
                cur_cert.swap(tmp_cert);
            } else {
                uint64_t* dst = &piv_masks[static_cast<size_t>(piv) * static_cast<size_t>(n_words)];
                std::memcpy(dst, cur_vm.data(), static_cast<size_t>(w + 1) * sizeof(uint64_t));
                piv_rhs[static_cast<size_t>(piv)]   = rhs;
                piv_certs[static_cast<size_t>(piv)] = cur_cert;
                piv_valid[static_cast<size_t>(piv)] = 1u;
                pivot_trail.push_back({static_cast<uint32_t>(piv), level});

                std::memset(cur_vm.data(), 0, static_cast<size_t>(w + 1) * sizeof(uint64_t));
                return 1;
            }
        }

        if (rhs == 0u) {
            eq_store.pop_back();
            lit_pool.resize(off);
            return 0;
        }

        conflict_out.clear();
        for (uint32_t id : cur_cert) {
            const EqRecord& er = eq_store[id];
            for (uint16_t k = 0; k < er.lit_len; ++k) {
                conflict_out.push_back(-lit_pool[er.lit_off + k]);
            }
        }
        std::sort(conflict_out.begin(), conflict_out.end());
        conflict_out.erase(std::unique(conflict_out.begin(), conflict_out.end()), conflict_out.end());

        eq_store.pop_back();
        lit_pool.resize(off);
        return -1;
    }

    // Teorem S3.3 (canonRed_xor_linear): yukaridan-asagiya tam kanonik indirgeme
    int canonical_reduce_ref(const LinRef& ref,
                             uint64_t* out_rem,
                             uint8_t& out_rhs,
                             std::vector<uint32_t>& out_cert) {
        out_rhs = ref.c_rhs;
        out_cert.clear();
        int top_w = -1;
        for (uint8_t j = 0; j < ref.n; ++j) {
            int w = static_cast<int>(ref.vars[j] >> 6);
            if (w > top_w) top_w = w;
        }
        if (top_w < 0) return -1;

        std::memset(out_rem, 0, static_cast<size_t>(top_w + 1) * sizeof(uint64_t));
        for (uint8_t j = 0; j < ref.n; ++j) {
            uint16_t v = ref.vars[j];
            out_rem[v >> 6] ^= (1ULL << (v & 63u));
        }

        int max_rem_w = -1;
        for (int w = top_w; w >= 0; --w) {
            uint64_t word = out_rem[w];
            while (word != 0ULL) {
                int bit = 63 - __builtin_clzll(word);
                int piv = (w << 6) | bit;
                if (piv_valid[static_cast<size_t>(piv)]) {
                    const uint64_t* pm = &piv_masks[static_cast<size_t>(piv) * static_cast<size_t>(n_words)];
                    for (int j = 0; j <= w; ++j) out_rem[j] ^= pm[j];
                    out_rhs ^= piv_rhs[static_cast<size_t>(piv)];

                    tmp_cert.clear();
                    const auto& pc = piv_certs[static_cast<size_t>(piv)];
                    std::set_symmetric_difference(
                        out_cert.begin(), out_cert.end(),
                        pc.begin(), pc.end(),
                        std::back_inserter(tmp_cert));
                    out_cert.swap(tmp_cert);
                    word = out_rem[w] & ((bit == 0) ? 0ULL : ((1ULL << bit) - 1ULL));
                } else {
                    if (w > max_rem_w) max_rem_w = w;
                    word &= ~(1ULL << bit);
                }
            }
        }
        return max_rem_w;
    }

    inline void backtrack(uint32_t new_level) {
        while (!pivot_trail.empty() && pivot_trail.back().second > new_level) {
            uint32_t piv = pivot_trail.back().first;
            piv_valid[piv] = 0u;
            piv_certs[piv].clear();
            pivot_trail.pop_back();
        }
        while (!eq_store.empty() && eq_store.back().level > new_level) {
            uint32_t off = eq_store.back().lit_off;
            eq_store.pop_back();
            lit_pool.resize(off);
        }
    }
};

// -----------------------------------------------------------------------------
// Shared Read-Only ShadowNAF Gate Graph
// -----------------------------------------------------------------------------
enum class ShadowGateKind : uint8_t {
    UNARY,
    MAJ,
    CH,
    FA,
    FA_LSB,
    FA_MSB,
    FA_CONST0,
    FA_CONST1
};

struct ShadowGate {
    ShadowGateKind kind;
    uint8_t        n_bits;
    uint8_t        n_refs;
    uint32_t       bits[5];
    LinRef         refs[5];
};

struct BitEvent {
    uint32_t bid;
    int8_t   state;
};

struct Level0Eq {
    LinRef  refs[4];
    uint8_t n_refs;
    uint8_t rhs;
};

struct ShadowNAFGraph {
    int max_sat_var   = 1;
    int n_shadow_vars = 0;

    std::vector<SignedBit>             bits;
    std::vector<int8_t>                bit_fixed_state;
    std::vector<ShadowGate>            gates;
    std::vector<Level0Eq>              level0_eqs;
    std::vector<std::vector<uint32_t>> bit_to_gates;
    std::vector<std::vector<BitEvent>> lit_to_events;
    std::vector<int>                   observed_vars;

    std::map<std::tuple<int, int, int>, uint32_t> bit_intern_map;

    uint16_t alloc_shadow_var() {
        assert(n_shadow_vars < 65535);
        return static_cast<uint16_t>(n_shadow_vars++);
    }

    std::array<uint16_t, 32> alloc_shadow_word() {
        std::array<uint16_t, 32> w{};
        for (int i = 0; i < 32; ++i) w[i] = alloc_shadow_var();
        return w;
    }

    static inline size_t lit_idx(int lit) {
        return (static_cast<size_t>(std::abs(lit)) << 1) | (lit < 0 ? 1u : 0u);
    }

    uint32_t intern_bit(SignedBit b) {
        auto key = std::make_tuple(b.p, b.n, b.dx);
        auto it = bit_intern_map.find(key);
        if (it != bit_intern_map.end()) return it->second;

        uint32_t bid = static_cast<uint32_t>(bits.size());
        bit_intern_map.emplace(key, bid);
        bits.push_back(b);
        bit_to_gates.emplace_back();

        int8_t fst = -2;
        if (b.p == LIT_TRUE)        fst =  1;
        else if (b.n == LIT_TRUE)   fst = -1;
        else if (b.dx == LIT_FALSE) fst =  0;
        bit_fixed_state.push_back(fst);

        auto track_var = [&](int l) {
            int v = std::abs(l);
            if (v >= 2) max_sat_var = std::max(max_sat_var, v);
        };
        track_var(b.p); track_var(b.n); track_var(b.dx);
        return bid;
    }

    void add_gate(const ShadowGate& g) {
        uint32_t gid = static_cast<uint32_t>(gates.size());
        gates.push_back(g);
        for (uint8_t k = 0; k < g.n_bits; ++k) {
            auto& adj = bit_to_gates[g.bits[k]];
            if (std::find(adj.begin(), adj.end(), gid) == adj.end()) adj.push_back(gid);
        }
    }

    void add_unary_bit(SignedBit b, LinRef ref) {
        ShadowGate g{};
        g.kind   = ShadowGateKind::UNARY;
        g.n_bits = 1; g.n_refs = 1;
        g.bits[0] = intern_bit(b);
        g.refs[0] = ref;
        add_gate(g);
    }

    void add_unary_word(const SignedWord& sw, const std::array<LinRef, 32>& refs) {
        for (int i = 0; i < 32; ++i) add_unary_bit(sw[i], refs[i]);
    }

    void add_unary_word_vars(const SignedWord& sw, const std::array<uint16_t, 32>& sv) {
        for (int i = 0; i < 32; ++i) add_unary_bit(sw[i], LinRef::var(sv[i]));
    }

    static std::array<LinRef, 32> make_lin_refs(const std::array<uint16_t, 32>& sv,
                                                int r1, int r2, int r3, bool is_shr) {
        std::array<LinRef, 32> out{};
        for (int i = 0; i < 32; ++i) {
            uint16_t v1 = sv[(i + r1) & 31];
            uint16_t v2 = sv[(i + r2) & 31];
            if (is_shr && (i + r3) >= 32) {
                out[i] = LinRef::xor2(v1, v2);
            } else {
                uint16_t v3 = sv[is_shr ? (i + r3) : ((i + r3) & 31)];
                out[i] = LinRef::xor3(v1, v2, v3);
            }
        }
        return out;
    }

    static std::array<LinRef, 32> make_var_refs(const std::array<uint16_t, 32>& sv) {
        std::array<LinRef, 32> out{};
        for (int i = 0; i < 32; ++i) out[i] = LinRef::var(sv[i]);
        return out;
    }

    void add_maj_word(const SignedWord& sA, const SignedWord& sB, const SignedWord& sC, const SignedWord& sZ,
                      const std::array<uint16_t, 32>& vA, const std::array<uint16_t, 32>& vB,
                      const std::array<uint16_t, 32>& vC, const std::array<uint16_t, 32>& vZ) {
        for (int i = 0; i < 32; ++i) {
            ShadowGate g{};
            g.kind   = ShadowGateKind::MAJ;
            g.n_bits = 4; g.n_refs = 4;
            g.bits[0] = intern_bit(sA[i]); g.bits[1] = intern_bit(sB[i]);
            g.bits[2] = intern_bit(sC[i]); g.bits[3] = intern_bit(sZ[i]);
            g.refs[0] = LinRef::var(vA[i]); g.refs[1] = LinRef::var(vB[i]);
            g.refs[2] = LinRef::var(vC[i]); g.refs[3] = LinRef::var(vZ[i]);
            add_gate(g);
        }
    }

    void add_ch_word(const SignedWord& sE, const SignedWord& sF, const SignedWord& sG, const SignedWord& sZ,
                     const std::array<uint16_t, 32>& vE, const std::array<uint16_t, 32>& vF,
                     const std::array<uint16_t, 32>& vG, const std::array<uint16_t, 32>& vZ) {
        for (int i = 0; i < 32; ++i) {
            ShadowGate g{};
            g.kind   = ShadowGateKind::CH;
            g.n_bits = 4; g.n_refs = 4;
            g.bits[0] = intern_bit(sE[i]); g.bits[1] = intern_bit(sF[i]);
            g.bits[2] = intern_bit(sG[i]); g.bits[3] = intern_bit(sZ[i]);
            g.refs[0] = LinRef::var(vE[i]); g.refs[1] = LinRef::var(vF[i]);
            g.refs[2] = LinRef::var(vG[i]); g.refs[3] = LinRef::var(vZ[i]);
            add_gate(g);
        }
    }

    void add_add32(const SignedWord& sX, const SignedWord& sY, const SignedWord& sS,
                   const std::array<SignedBit, 32>& sCout,
                   const std::array<LinRef, 32>& rX, const std::array<LinRef, 32>& rY,
                   const std::array<LinRef, 32>& rS) {
        std::array<uint16_t, 31> vC{};
        for (int i = 0; i < 31; ++i) vC[i] = alloc_shadow_var();

        SignedBit zbit = {LIT_FALSE, LIT_FALSE, LIT_FALSE};
        for (int i = 0; i < 32; ++i) {
            SignedBit cin = (i == 0) ? zbit : sCout[i - 1];
            ShadowGate g{};
            g.n_bits = 5;
            g.bits[0] = intern_bit(sX[i]);
            g.bits[1] = intern_bit(sY[i]);
            g.bits[2] = intern_bit(cin);
            g.bits[3] = intern_bit(sS[i]);
            g.bits[4] = intern_bit(sCout[i]);

            if (i == 0) {
                level0_eqs.push_back({{rX[0], rY[0], rS[0], {}}, 3, 0});
                g.kind   = ShadowGateKind::FA_LSB;
                g.n_refs = 4;
                g.refs[0] = rX[0];
                g.refs[1] = rY[0];
                g.refs[2] = rS[0];
                g.refs[3] = LinRef::var(vC[0]);
            } else {
                level0_eqs.push_back({{rX[i], rY[i], LinRef::var(vC[i - 1]), rS[i]}, 4, 0});
                if (i == 31) {
                    g.kind   = ShadowGateKind::FA_MSB;
                    g.n_refs = 4;
                    g.refs[0] = rX[31];
                    g.refs[1] = rY[31];
                    g.refs[2] = LinRef::var(vC[30]);
                    g.refs[3] = rS[31];
                } else {
                    g.kind   = ShadowGateKind::FA;
                    g.n_refs = 5;
                    g.refs[0] = rX[i];
                    g.refs[1] = rY[i];
                    g.refs[2] = LinRef::var(vC[i - 1]);
                    g.refs[3] = rS[i];
                    g.refs[4] = LinRef::var(vC[i]);
                }
            }
            add_gate(g);
            if (i < 31) add_unary_bit(sCout[i], LinRef::var(vC[i]));
        }
    }

    void add_add_const32(const SignedWord& sX, uint32_t K, const SignedWord& sZ,
                         const std::array<SignedBit, 32>& sCout,
                         const std::array<LinRef, 32>& rX, const std::array<LinRef, 32>& rZ) {
        if (K == 0u) {
            for (int i = 0; i < 32; ++i) level0_eqs.push_back({{rX[i], rZ[i], {}, {}}, 2, 0});
            return;
        }
        int tz = __builtin_ctz(K);
        std::array<LinRef, 31> rC{};
        for (int i = 0; i < 31; ++i) {
            if (i < tz)       rC[i] = LinRef::constant(0);
            else if (i == tz) rC[i] = rX[tz];
            else              rC[i] = LinRef::var(alloc_shadow_var());
        }

        for (int i = 0; i < 32; ++i) {
            if (i < tz) {
                level0_eqs.push_back({{rX[i], rZ[i], {}, {}}, 2, 0});
            } else if (i == tz) {
                level0_eqs.push_back({{rX[i], rZ[i], {}, {}}, 2, 1});
            } else {
                level0_eqs.push_back({{rX[i], rC[i - 1], rZ[i], {}}, 3, static_cast<uint8_t>((K >> i) & 1u)});
                if (i < 31) {
                    ShadowGate g{};
                    g.kind   = (((K >> i) & 1u) != 0u) ? ShadowGateKind::FA_CONST1 : ShadowGateKind::FA_CONST0;
                    g.n_bits = 4; g.n_refs = 4;
                    g.bits[0] = intern_bit(sX[i]);
                    g.bits[1] = intern_bit(sCout[i - 1]);
                    g.bits[2] = intern_bit(sZ[i]);
                    g.bits[3] = intern_bit(sCout[i]);
                    g.refs[0] = rX[i];
                    g.refs[1] = rC[i - 1];
                    g.refs[2] = rZ[i];
                    g.refs[3] = rC[i];
                    add_gate(g);
                    add_unary_bit(sCout[i], rC[i]);
                }
            }
        }
    }

    void finalize() {
        lit_to_events.assign(static_cast<size_t>(max_sat_var + 1) * 2u, {});
        std::vector<uint8_t> obs_mark(static_cast<size_t>(max_sat_var + 1), 0u);
        observed_vars.clear();

        auto reg_ev = [&](int lit, uint32_t bid, int8_t st) {
            int v = std::abs(lit);
            if (v < 2) return;
            lit_to_events[lit_idx(lit)].push_back({bid, st});
            if (!obs_mark[static_cast<size_t>(v)]) {
                obs_mark[static_cast<size_t>(v)] = 1u;
                observed_vars.push_back(v);
            }
        };

        for (uint32_t bid = 0; bid < static_cast<uint32_t>(bits.size()); ++bid) {
            if (bit_fixed_state[bid] != -2) continue;
            const SignedBit& b = bits[bid];
            reg_ev(b.p,   bid,  1);
            reg_ev(b.n,   bid, -1);
            reg_ev(-b.dx, bid,  0);
        }
        std::sort(observed_vars.begin(), observed_vars.end());
    }
};

// -----------------------------------------------------------------------------
// CaDiCaL 3.1.0 ExternalPropagator: ShadowNAFPropagator v2.1 (Farkas + CPL 10+10)
// -----------------------------------------------------------------------------
struct PropStats {
    std::atomic<uint64_t> conflicts{0};
    std::atomic<uint64_t> conflict_lits_sum{0};
    std::atomic<uint64_t> eqs_added{0};
    std::atomic<uint64_t> cpl_eqs{0};
    std::atomic<uint64_t> cpl_conflicts{0};
};

class ShadowNAFPropagator : public CaDiCaL::ExternalPropagator {
public:
    const AffineGateTables& tables;
    const ShadowNAFGraph&   G;
    PropStats*              stats       = nullptr;
    bool                    cpl_enabled = true;
    bool                    cpl_lazy    = true;

    IncF2Basis basis;
    uint32_t   cur_level = 0;
    bool       cpl_dirty = false;

    std::vector<int8_t>                        bit_state;
    std::vector<std::pair<uint32_t, uint32_t>> bit_trail;
    std::vector<uint8_t>                       gate_fired;
    std::vector<std::pair<uint32_t, uint32_t>> gate_trail;

    // CPL 10+10 passive gate tracking stacks (O(Delta) backtracking)
    std::vector<std::pair<uint32_t, uint32_t>> passive_trail; // (gid, level)
    std::vector<uint8_t>                       cpl_fired_cnt;
    std::vector<std::pair<uint32_t, uint32_t>> cpl_cnt_trail; // (gid, level)

    // CPL gecici tamponlari (sifir ic-dongu tahsisi)
    std::vector<uint64_t> cpl_rem_buf;
    std::array<std::vector<uint32_t>, 4> cpl_certs;
    std::vector<uint32_t> cpl_cert_comb;
    std::vector<uint32_t> cpl_cert_tmp;
    std::vector<int32_t>  cpl_lits_buf;

    bool             has_conflict = false;
    std::vector<int> conflict_clause;
    size_t           cl_cursor = 0;

    ShadowNAFPropagator(const AffineGateTables& tbl, const ShadowNAFGraph& graph,
                        PropStats* st = nullptr, bool enable_cpl = true, bool lazy_cpl = true)
        : tables(tbl), G(graph), stats(st), cpl_enabled(enable_cpl), cpl_lazy(lazy_cpl) {
        is_lazy = false;
        are_reasons_forgettable = true;

        basis.init(G.n_shadow_vars);
        bit_state = G.bit_fixed_state;
        bit_trail.reserve(G.bits.size());
        gate_fired.assign(G.gates.size(), 0u);
        gate_trail.reserve(G.gates.size());
        passive_trail.reserve(G.gates.size());
        cpl_fired_cnt.assign(G.gates.size(), 0u);
        cpl_cnt_trail.reserve(G.gates.size());

        cpl_rem_buf.assign(static_cast<size_t>(4 * basis.n_words), 0ULL);
        for (int s = 0; s < 4; ++s) cpl_certs[s].reserve(32);
        cpl_cert_comb.reserve(64);
        cpl_cert_tmp.reserve(64);
        cpl_lits_buf.reserve(64);
        conflict_clause.reserve(64);

        init_level0();
    }

    void register_observed_vars(CaDiCaL::Solver& sat) const {
        for (int v : G.observed_vars) sat.add_observed_var(v);
    }

    static inline int state_witness_lit(const SignedBit& b, int8_t d) {
        if (d == 0) return -b.dx;
        if (d == 1) return  b.p;
        return b.n;
    }

    bool push_linear_eq(const LinRef* refs, int n_refs, uint8_t mask, uint8_t rhs,
                        const int32_t* rlits, uint16_t n_lits, bool is_cpl = false) {
        int top_w = -1;
        uint8_t eq_rhs = rhs;
        for (int s = 0; s < n_refs; ++s) {
            if (!((mask >> s) & 1u)) continue;
            const LinRef& ref = refs[s];
            eq_rhs ^= ref.c_rhs;
            for (uint8_t j = 0; j < ref.n; ++j) {
                uint16_t v = ref.vars[j];
                int w = static_cast<int>(v >> 6);
                basis.cur_vm[static_cast<size_t>(w)] ^= (1ULL << (v & 63u));
                if (w > top_w) top_w = w;
            }
        }
        if (stats) stats->eqs_added.fetch_add(1u, std::memory_order_relaxed);
        int st = basis.add_cur_equation(top_w, eq_rhs, rlits, n_lits, cur_level, conflict_clause);
        if (st == 1) {
            cpl_dirty = true;
            if (is_cpl && stats) stats->cpl_eqs.fetch_add(1u, std::memory_order_relaxed);
            return true;
        }
        if (st == -1) {
            has_conflict = true;
            if (stats) {
                stats->conflicts.fetch_add(1u, std::memory_order_relaxed);
                stats->conflict_lits_sum.fetch_add(conflict_clause.size(), std::memory_order_relaxed);
                if (is_cpl) stats->cpl_conflicts.fetch_add(1u, std::memory_order_relaxed);
            }
            return false;
        }
        return true;
    }

    static inline bool extract_passive_4refs(const ShadowGate& g, LinRef out[4], bool& is_ch) {
        if (g.kind == ShadowGateKind::MAJ) {
            for (int i = 0; i < 4; ++i) out[i] = g.refs[i];
            is_ch = false; return true;
        }
        if (g.kind == ShadowGateKind::CH) {
            for (int i = 0; i < 4; ++i) out[i] = g.refs[i];
            is_ch = true; return true;
        }
        if (g.kind == ShadowGateKind::FA) {
            out[0] = g.refs[0]; out[1] = g.refs[1]; out[2] = g.refs[2]; out[3] = g.refs[4];
            is_ch = false; return true;
        }
        if (g.kind == ShadowGateKind::FA_LSB) {
            out[0] = g.refs[0]; out[1] = g.refs[1]; out[2] = LinRef::constant(0); out[3] = g.refs[3];
            is_ch = false; return true;
        }
        if (g.kind == ShadowGateKind::FA_CONST0) {
            out[0] = g.refs[0]; out[1] = LinRef::constant(0); out[2] = g.refs[1]; out[3] = g.refs[3];
            is_ch = false; return true;
        }
        if (g.kind == ShadowGateKind::FA_CONST1) {
            out[0] = g.refs[0]; out[1] = LinRef::constant(1); out[2] = g.refs[1]; out[3] = g.refs[3];
            is_ch = false; return true;
        }
        return false;
    }

    bool eval_gate(uint32_t gid) {
        if (gate_fired[gid]) return true;
        const ShadowGate& g = G.gates[gid];

        int8_t ds[5];
        bool all_zero = true;
        for (uint8_t k = 0; k < g.n_bits; ++k) {
            ds[k] = bit_state[g.bits[k]];
            if (ds[k] == -2) return true;
            if (ds[k] != 0) all_zero = false;
        }

        gate_fired[gid] = 1u;
        gate_trail.push_back({gid, cur_level});

        if (g.kind == ShadowGateKind::UNARY) {
            if (ds[0] == 0) return true;
            int32_t rlits[1];
            uint16_t nl = 0;
            int w = state_witness_lit(G.bits[g.bits[0]], ds[0]);
            if (w != LIT_TRUE) rlits[nl++] = w;
            uint8_t rhs = (ds[0] == -1) ? 1u : 0u;
            return push_linear_eq(g.refs, 1, 0x1u, rhs, rlits, nl);
        }

        // Fully passive gate -> Synthesis #3 CPL 10+10 (MAJ/CH only: prevent passive FA carry bloat!)
        if (all_zero) {
            if (cpl_enabled && (g.kind == ShadowGateKind::MAJ || g.kind == ShadowGateKind::CH)) {
                passive_trail.push_back({gid, cur_level});
                cpl_dirty = true;
            }
            return true;
        }

        const GateRule* rule = nullptr;
        if (g.kind == ShadowGateKind::MAJ) {
            rule = &tables.maj[AffineGateTables::idx4(ds[0], ds[1], ds[2], ds[3])];
        } else if (g.kind == ShadowGateKind::CH) {
            rule = &tables.ch[AffineGateTables::idx4(ds[0], ds[1], ds[2], ds[3])];
        } else if (g.kind == ShadowGateKind::FA) {
            rule = &tables.fa[AffineGateTables::idx5(ds[0], ds[1], ds[2], ds[3], ds[4])];
        } else if (g.kind == ShadowGateKind::FA_LSB) {
            rule = &tables.fa_lsb[AffineGateTables::idx5(ds[0], ds[1], ds[2], ds[3], ds[4])];
        } else if (g.kind == ShadowGateKind::FA_MSB) {
            rule = &tables.fa_msb[AffineGateTables::idx5(ds[0], ds[1], ds[2], ds[3], ds[4])];
        } else if (g.kind == ShadowGateKind::FA_CONST0) {
            rule = &tables.fa_const0[AffineGateTables::idx4(ds[0], ds[1], ds[2], ds[3])];
        } else {
            rule = &tables.fa_const1[AffineGateTables::idx4(ds[0], ds[1], ds[2], ds[3])];
        }

        int32_t rlits[5];
        uint16_t nl = 0;
        for (uint8_t k = 0; k < g.n_bits; ++k) {
            int w = state_witness_lit(G.bits[g.bits[k]], ds[k]);
            if (w != LIT_TRUE) rlits[nl++] = w;
        }

        if (!rule->realizable) {
            conflict_clause.clear();
            for (uint16_t k = 0; k < nl; ++k) conflict_clause.push_back(-rlits[k]);
            std::sort(conflict_clause.begin(), conflict_clause.end());
            conflict_clause.erase(std::unique(conflict_clause.begin(), conflict_clause.end()), conflict_clause.end());
            has_conflict = true;
            if (stats) {
                stats->conflicts.fetch_add(1u, std::memory_order_relaxed);
                stats->conflict_lits_sum.fetch_add(conflict_clause.size(), std::memory_order_relaxed);
            }
            return false;
        }

        for (uint8_t e = 0; e < rule->n_eqs; ++e) {
            if (!push_linear_eq(g.refs, g.n_refs, rule->eqs[e].mask, rule->eqs[e].rhs, rlits, nl)) {
                return false;
            }
        }
        return true;
    }

    // Synthesis #3: 10+10 Conditional Passive Linearization (CPL) cascade (Theorem S3.1-S3.3)
    bool run_cpl_pass(int max_rounds) {
        if (!cpl_enabled || has_conflict || passive_trail.empty()) return !has_conflict;

        const int nw = basis.n_words;
        for (int round = 0; round < max_rounds; ++round) {
            bool progress = false;
            const size_t n_pass = passive_trail.size();

            for (size_t pi = 0; pi < n_pass; ++pi) {
                uint32_t gid = passive_trail[pi].first;
                if (cpl_fired_cnt[gid] >= 2u) continue;

                const ShadowGate& g = G.gates[gid];
                LinRef r4[4];
                bool is_ch = false;
                if (!extract_passive_4refs(g, r4, is_ch)) continue;

                // Fast pre-filter (~2 ns): if no shadow variable is a pivot, CPL cannot trigger!
                bool any_piv = false;
                for (int s = 0; s < 4 && !any_piv; ++s) {
                    for (uint8_t j = 0; j < r4[s].n; ++j) {
                        if (basis.piv_valid[r4[s].vars[j]]) { any_piv = true; break; }
                    }
                }
                if (!any_piv) continue;

                int max_w[4] = {-1, -1, -1, -1};
                uint8_t rhs4[4] = {};
                for (int s = 0; s < 4; ++s) {
                    max_w[s] = basis.canonical_reduce_ref(
                        r4[s], &cpl_rem_buf[static_cast<size_t>(s * nw)], rhs4[s], cpl_certs[s]);
                }

                const auto& cpl_rules = is_ch ? tables.cpl_ch : tables.cpl_maj;
                for (const CplRule& cr : cpl_rules) {
                    uint8_t comb_rhs = 0u;
                    int lim_w = -1;
                    for (int s = 0; s < 4; ++s) {
                        if ((cr.trig_mask >> s) & 1u) {
                            comb_rhs ^= rhs4[s];
                            if (max_w[s] > lim_w) lim_w = max_w[s];
                        }
                    }
                    if (comb_rhs != cr.trig_rhs) continue;

                    bool zero_rem = true;
                    for (int w = 0; w <= lim_w; ++w) {
                        uint64_t acc = 0ULL;
                        for (int s = 0; s < 4; ++s) {
                            if (((cr.trig_mask >> s) & 1u) && w <= max_w[s]) {
                                acc ^= cpl_rem_buf[static_cast<size_t>(s * nw + w)];
                            }
                        }
                        if (acc != 0ULL) { zero_rem = false; break; }
                    }
                    if (!zero_rem) continue;

                    // Trigger matched! Collect Farkas certificate + passive gate literals
                    cpl_cert_comb.clear();
                    for (int s = 0; s < 4; ++s) {
                        if (!((cr.trig_mask >> s) & 1u)) continue;
                        cpl_cert_tmp.clear();
                        std::set_symmetric_difference(
                            cpl_cert_comb.begin(), cpl_cert_comb.end(),
                            cpl_certs[s].begin(), cpl_certs[s].end(),
                            std::back_inserter(cpl_cert_tmp));
                        cpl_cert_comb.swap(cpl_cert_tmp);
                    }

                    cpl_lits_buf.clear();
                    for (uint32_t eid : cpl_cert_comb) {
                        const EqRecord& er = basis.eq_store[eid];
                        for (uint16_t k = 0; k < er.lit_len; ++k) {
                            cpl_lits_buf.push_back(basis.lit_pool[er.lit_off + k]);
                        }
                    }
                    for (uint8_t k = 0; k < g.n_bits; ++k) {
                        int wlit = state_witness_lit(G.bits[g.bits[k]], 0);
                        if (wlit != LIT_TRUE) cpl_lits_buf.push_back(wlit);
                    }
                    std::sort(cpl_lits_buf.begin(), cpl_lits_buf.end());
                    cpl_lits_buf.erase(std::unique(cpl_lits_buf.begin(), cpl_lits_buf.end()), cpl_lits_buf.end());
                    if (cpl_lits_buf.size() > 32u) continue; // Yaprak cirpinmasini (280+ lit) kes!

                    bool fired_any = false;
                    for (uint8_t o = 0; o < cr.n_out; ++o) {
                        size_t prev_pivs = basis.pivot_trail.size();
                        if (!push_linear_eq(r4, 4, cr.outs[o].mask, cr.outs[o].rhs,
                                            cpl_lits_buf.data(), static_cast<uint16_t>(cpl_lits_buf.size()),
                                            /*is_cpl=*/true)) {
                            return false;
                        }
                        if (basis.pivot_trail.size() > prev_pivs) {
                            fired_any = true;
                            progress = true;
                        }
                    }
                    if (fired_any) {
                        cpl_fired_cnt[gid]++;
                        cpl_cnt_trail.push_back({gid, cur_level});
                        break;
                    }
                }
            }
            if (!progress) break;
        }
        return true;
    }

    void init_level0() {
        for (const auto& eq : G.level0_eqs) {
            if (has_conflict) return;
            uint8_t mask = static_cast<uint8_t>((1u << eq.n_refs) - 1u);
            push_linear_eq(eq.refs, eq.n_refs, mask, eq.rhs, nullptr, 0u);
        }
        for (uint32_t gid = 0; gid < static_cast<uint32_t>(G.gates.size()) && !has_conflict; ++gid) {
            eval_gate(gid);
        }
        if (cpl_enabled && !has_conflict) run_cpl_pass(8);
        cpl_dirty = false;
    }

    // ---- CaDiCaL 3.1.0 IPASIR-UP Callbacks ----
    void notify_assignment(const std::vector<int>& lits) override {
        for (int lit : lits) {
            int v = std::abs(lit);
            if (v > G.max_sat_var) continue;
            const auto& evs = G.lit_to_events[ShadowNAFGraph::lit_idx(lit)];
            for (const BitEvent& ev : evs) {
                int8_t prev = bit_state[ev.bid];
                if (prev == ev.state) continue;
                if (prev != -2) {
                    if (!has_conflict) {
                        conflict_clause.clear();
                        int w1 = state_witness_lit(G.bits[ev.bid], prev);
                        int w2 = state_witness_lit(G.bits[ev.bid], ev.state);
                        if (w1 != LIT_TRUE) conflict_clause.push_back(-w1);
                        if (w2 != LIT_TRUE) conflict_clause.push_back(-w2);
                        has_conflict = true;
                    }
                    continue;
                }
                bit_state[ev.bid] = ev.state;
                bit_trail.push_back({ev.bid, cur_level});

                if (!has_conflict) {
                    for (uint32_t gid : G.bit_to_gates[ev.bid]) {
                        if (!eval_gate(gid)) break;
                    }
                }
            }
        }
    }

    void notify_new_decision_level() override { cur_level++; }

    void notify_backtrack(size_t new_level) override {
        uint32_t nl = static_cast<uint32_t>(new_level);
        cur_level = nl;
        has_conflict = false;
        cpl_dirty = false;
        cl_cursor = 0;

        while (!cpl_cnt_trail.empty() && cpl_cnt_trail.back().second > nl) {
            cpl_fired_cnt[cpl_cnt_trail.back().first]--;
            cpl_cnt_trail.pop_back();
        }
        while (!passive_trail.empty() && passive_trail.back().second > nl) {
            passive_trail.pop_back();
        }
        while (!gate_trail.empty() && gate_trail.back().second > nl) {
            gate_fired[gate_trail.back().first] = 0u;
            gate_trail.pop_back();
        }
        while (!bit_trail.empty() && bit_trail.back().second > nl) {
            bit_state[bit_trail.back().first] = -2;
            bit_trail.pop_back();
        }
        basis.backtrack(nl);
    }

    bool cb_check_found_model(const std::vector<int>& /*model*/) override {
        if (!has_conflict && cpl_enabled) run_cpl_pass(2);
        return !has_conflict;
    }

    bool cb_has_external_clause(bool& is_forgettable) override {
        if (!has_conflict && cpl_enabled && !cpl_lazy && cpl_dirty) {
            run_cpl_pass(4);
            cpl_dirty = false;
        }
        if (!has_conflict) return false;
        is_forgettable = true;
        cl_cursor = 0;
        return true;
    }

    int cb_add_external_clause_lit() override {
        if (cl_cursor < conflict_clause.size()) return conflict_clause[cl_cursor++];
        has_conflict = false;
        return 0;
    }

    int cb_decide() override { return 0; }
    int cb_propagate() override { return 0; }
    int cb_add_reason_clause_lit(int /*propagated_lit*/) override { return 0; }
};

// -----------------------------------------------------------------------------
// Self-Test at Open: M-Cross, Ch-EqChain, LSB-C2.3 and Synthesis #3 CPL 10+10 Cascade
// -----------------------------------------------------------------------------
inline void self_test_shadow_naf_prop(const AffineGateTables& tbl) {
    assert(tbl.ready);

    // 1. M-Cross 2-round ghost + O(Delta) backtracking
    {
        ShadowNAFGraph G;
        uint16_t a0 = G.alloc_shadow_var(), a1 = G.alloc_shadow_var(),
                 a2 = G.alloc_shadow_var(), a3 = G.alloc_shadow_var(),
                 m0 = G.alloc_shadow_var(), m1 = G.alloc_shadow_var();
        SignedBit bA0{2,3,4}, bA1{5,6,7}, bA2{8,9,10}, bA3{11,12,13}, bM0{14,15,16}, bM1{17,18,19};
        ShadowGate g0{ShadowGateKind::MAJ, 4, 4,
            {G.intern_bit(bA2), G.intern_bit(bA1), G.intern_bit(bA0), G.intern_bit(bM0)},
            {LinRef::var(a2), LinRef::var(a1), LinRef::var(a0), LinRef::var(m0)}};
        ShadowGate g1{ShadowGateKind::MAJ, 4, 4,
            {G.intern_bit(bA3), G.intern_bit(bA2), G.intern_bit(bA1), G.intern_bit(bM1)},
            {LinRef::var(a3), LinRef::var(a2), LinRef::var(a1), LinRef::var(m1)}};
        G.add_gate(g0); G.add_gate(g1);
        G.finalize();

        ShadowNAFPropagator prop(tbl, G);
        prop.notify_new_decision_level();
        prop.notify_assignment({2, -7, -10, 14});
        assert(!prop.has_conflict);
        prop.notify_new_decision_level();
        prop.notify_assignment({11, -19});
        assert(prop.has_conflict);
        prop.notify_backtrack(1);
        assert(!prop.has_conflict);
        prop.notify_new_decision_level();
        prop.notify_assignment({11, 17});
        assert(!prop.has_conflict);
    }

    // 2. Ch-EqChain 3-round ghost
    {
        ShadowNAFGraph G;
        uint16_t e[5], ch[3];
        for (int i = 0; i < 5; ++i) e[i]  = G.alloc_shadow_var();
        for (int i = 0; i < 3; ++i) ch[i] = G.alloc_shadow_var();
        int nv = 2;
        auto mk = [&]() -> SignedBit { SignedBit b{nv, nv + 1, nv + 2}; nv += 3; return b; };
        SignedBit bE[5] = {mk(), mk(), mk(), mk(), mk()};
        SignedBit bC[3] = {mk(), mk(), mk()};
        for (int r = 0; r < 3; ++r) {
            ShadowGate g{ShadowGateKind::CH, 4, 4,
                {G.intern_bit(bE[r + 2]), G.intern_bit(bE[r + 1]), G.intern_bit(bE[r]), G.intern_bit(bC[r])},
                {LinRef::var(e[r + 2]), LinRef::var(e[r + 1]), LinRef::var(e[r]), LinRef::var(ch[r])}};
            G.add_gate(g);
        }
        G.finalize();
        ShadowNAFPropagator prop(tbl, G);
        prop.notify_new_decision_level();
        prop.notify_assignment({bE[0].p, bE[1].n, -bE[2].dx, -bE[3].dx, bE[4].p, bC[0].n, bC[1].n, -bC[2].dx});
        assert(prop.has_conflict);
    }

    // 3. Synthesis #3 CPL 10+10 test: passive Maj(x,y,z)=m; x^y=0 => CPL: x^m=0; x=0, m=1 => CONFLICT!
    {
        ShadowNAFGraph G;
        uint16_t x = G.alloc_shadow_var(), y = G.alloc_shadow_var(),
                 z = G.alloc_shadow_var(), m = G.alloc_shadow_var();
        SignedBit bx{2,3,4}, by{5,6,7}, bz{8,9,10}, bm{11,12,13};
        SignedBit u1{14,15,16}, u2{17,18,19}, u3{20,21,22};
        ShadowGate gm{ShadowGateKind::MAJ, 4, 4,
            {G.intern_bit(bx), G.intern_bit(by), G.intern_bit(bz), G.intern_bit(bm)},
            {LinRef::var(x), LinRef::var(y), LinRef::var(z), LinRef::var(m)}};
        G.add_gate(gm);
        G.add_unary_bit(u1, LinRef::var(x)); // +1 -> x=0
        G.add_unary_bit(u2, LinRef::var(y)); // +1 -> y=0 (x^y=0 tetikleyici!)
        G.add_unary_bit(u3, LinRef::var(m)); // -1 -> m=1 (x^m=1 != 0 -> CONFLICT!)
        G.finalize();

        ShadowNAFPropagator prop(tbl, G, nullptr, true, false);
        prop.notify_new_decision_level();
        prop.notify_assignment({-bx.dx, -by.dx, -bz.dx, -bm.dx, u1.p, u2.p, u3.n});
        bool forg = false;
        assert(prop.cb_has_external_clause(forg));
        assert(prop.has_conflict);
        prop.notify_backtrack(0);
        assert(!prop.has_conflict);
    }
}

} // namespace shadow_prop
