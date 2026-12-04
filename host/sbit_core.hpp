// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
#pragma once

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

namespace sbit {

// Bit-pair encoding: 0=(0,0) '0', 1=(1,1) '1', 2=(0,1) 'u'(+1), 3=(1,0) 'n'(-1)
static constexpr uint8_t VAL0[4] = {0, 1, 0, 1};
static constexpr uint8_t VAL1[4] = {0, 1, 1, 0};
static constexpr uint8_t ENC[2][2] = {{0, 2}, {3, 1}};

static inline uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }
static inline uint32_t SIGMA0(uint32_t x) { return rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22); }
static inline uint32_t SIGMA1(uint32_t x) { return rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25); }
static inline uint32_t sigma0(uint32_t x) { return rotr32(x, 7) ^ rotr32(x, 18) ^ (x >> 3); }
static inline uint32_t sigma1(uint32_t x) { return rotr32(x, 17) ^ rotr32(x, 19) ^ (x >> 10); }

// Lean XorDiffLaw: 1-reachability test for XOR-difference validity
static inline bool xor_diff_valid(uint32_t S, uint32_t t) {
    uint32_t C = t ^ S;
    return ((C & 1u) == 0u) && ((((C >> 1) ^ C) & (~S) & 0x7FFFFFFFu) == 0u);
}

struct SWord {
    uint32_t m[4];
    uint32_t mod_d;
    uint8_t  has_d;

    static SWord any() {
        return {{0xFFFFFFFFu, 0xFFFFFFFFu, 0xFFFFFFFFu, 0xFFFFFFFFu}, 0u, 0u};
    }
    static SWord from_const(uint32_t c) {
        return {{~c, c, 0u, 0u}, 0u, 1u};
    }
    static SWord from_xor_diff(uint32_t S) {
        if (S == 0u)          return {{~0u, ~0u, 0u, 0u}, 0u, 1u};
        if (S == 0x80000000u) return {{~S, ~S, S, S}, 0x80000000u, 1u};
        return {{~S, ~S, S, S}, 0u, 0u};
    }

    inline uint8_t get(int i) const {
        return static_cast<uint8_t>(
            ((m[0] >> i) & 1u) |
            (((m[1] >> i) & 1u) << 1) |
            (((m[2] >> i) & 1u) << 2) |
            (((m[3] >> i) & 1u) << 3)
        );
    }

    inline void set(int i, uint8_t v) {
        uint32_t bit = 1u << i;
        uint32_t inv = ~bit;
        m[0] = (m[0] & inv) | ((v & 1u) ? bit : 0u);
        m[1] = (m[1] & inv) | ((v & 2u) ? bit : 0u);
        m[2] = (m[2] & inv) | ((v & 4u) ? bit : 0u);
        m[3] = (m[3] & inv) | ((v & 8u) ? bit : 0u);
    }

    inline bool is_contradiction() const {
        return (m[0] | m[1] | m[2] | m[3]) != 0xFFFFFFFFu;
    }

    inline bool is_fixed() const {
        uint32_t dup = (m[0] & m[1]) | (m[0] & m[2]) | (m[0] & m[3])
                     | (m[1] & m[2]) | (m[1] & m[3]) | (m[2] & m[3]);
        return dup == 0u && !is_contradiction();
    }

    inline int diff_unc_count() const {
        uint32_t eq = m[0] | m[1];
        uint32_t ne = m[2] | m[3];
        return __builtin_popcount((eq & ne) | (m[2] & m[3]));
    }

    inline int sign_only_unc_count() const {
        uint32_t eq = m[0] | m[1];
        uint32_t ne = m[2] | m[3];
        if ((eq & ne) != 0u) return -1;
        return __builtin_popcount(m[2] & m[3]);
    }

    inline bool is_diff_fixed() const {
        if (is_contradiction()) return false;
        uint32_t eq = m[0] | m[1];
        uint32_t ne = m[2] | m[3];
        return ((eq & ne) | (m[2] & m[3])) == 0u;
    }

    inline int fixed_bit_count() const {
        uint32_t dup = (m[0] & m[1]) | (m[0] & m[2]) | (m[0] & m[3])
                     | (m[1] & m[2]) | (m[1] & m[3]) | (m[2] & m[3]);
        return 32 - __builtin_popcount(dup);
    }

    inline void extract(uint32_t& x, uint32_t& xp) const {
        x  = m[1] | m[3];
        xp = m[1] | m[2];
    }

    inline bool try_extract_mod_diff() {
        if (has_d) return true;
        if (is_contradiction()) return false;
        uint32_t eq = m[0] | m[1];
        uint32_t ne = m[2] | m[3];
        if ((eq & ne) != 0u) return false;
        if ((m[2] & m[3] & 0x7FFFFFFFu) != 0u) return false;
        uint32_t pos = m[2] & 0x7FFFFFFFu;
        uint32_t neg = m[3] & 0x7FFFFFFFu;
        mod_d = pos - neg + ((ne & 0x80000000u) ? 0x80000000u : 0u);
        has_d = 1u;
        return true;
    }

    inline bool intersect_mod_diff(uint32_t d, bool& changed) {
        if (is_contradiction()) return false;
        if (d == 0u) {
            if (intersect_eq_ne(0u)) changed = true;
            return !is_contradiction();
        }
        uint8_t cin_m[33];
        cin_m[0] = 1u;
        for (int i = 0; i < 32; ++i) {
            uint8_t sz = get(i);
            uint8_t di = static_cast<uint8_t>((d >> i) & 1u);
            uint8_t co = 0u;
            for (uint8_t c = 0; c < 2; ++c) {
                if (!((cin_m[i] >> c) & 1u)) continue;
                for (uint8_t x0 = 0; x0 < 2; ++x0) {
                    uint8_t s = static_cast<uint8_t>(x0 + di + c);
                    uint8_t p = ENC[x0][s & 1u];
                    if ((sz >> p) & 1u) co |= static_cast<uint8_t>(1u << (s >> 1));
                }
            }
            if (co == 0u) return false;
            cin_m[i + 1] = co;
        }
        uint8_t cout_allow = 3u;
        for (int i = 31; i >= 0; --i) {
            uint8_t sz = get(i);
            uint8_t di = static_cast<uint8_t>((d >> i) & 1u);
            uint8_t nz = 0u, nci = 0u;
            for (uint8_t c = 0; c < 2; ++c) {
                if (!((cin_m[i] >> c) & 1u)) continue;
                for (uint8_t x0 = 0; x0 < 2; ++x0) {
                    uint8_t s = static_cast<uint8_t>(x0 + di + c);
                    uint8_t p = ENC[x0][s & 1u];
                    if (((sz >> p) & 1u) && ((cout_allow >> (s >> 1)) & 1u)) {
                        nz  |= static_cast<uint8_t>(1u << p);
                        nci |= static_cast<uint8_t>(1u << c);
                    }
                }
            }
            if (nz == 0u) return false;
            if (nz != sz) { set(i, nz); changed = true; }
            cout_allow = nci;
        }
        return true;
    }

    inline bool set_mod_diff(uint32_t d, bool& changed) {
        if (has_d) {
            if (mod_d != d) return false;
        } else {
            has_d = 1u;
            mod_d = d;
            changed = true;
        }
        return intersect_mod_diff(d, changed);
    }

    inline bool intersect_eq_ne(uint32_t S) {
        uint32_t n0 = m[0] & (~S), n1 = m[1] & (~S), n2 = m[2] & S, n3 = m[3] & S;
        bool ch = (n0 != m[0]) || (n1 != m[1]) || (n2 != m[2]) || (n3 != m[3]);
        m[0] = n0; m[1] = n1; m[2] = n2; m[3] = n3;
        return ch;
    }

    inline bool intersect_x(uint32_t x) {
        uint32_t n0 = m[0] & (~x), n2 = m[2] & (~x), n1 = m[1] & x, n3 = m[3] & x;
        bool ch = (n0 != m[0]) || (n1 != m[1]) || (n2 != m[2]) || (n3 != m[3]);
        m[0] = n0; m[1] = n1; m[2] = n2; m[3] = n3;
        return ch;
    }

    inline bool intersect_xp(uint32_t xp) {
        uint32_t n0 = m[0] & (~xp), n3 = m[3] & (~xp), n1 = m[1] & xp, n2 = m[2] & xp;
        bool ch = (n0 != m[0]) || (n1 != m[1]) || (n2 != m[2]) || (n3 != m[3]);
        m[0] = n0; m[1] = n1; m[2] = n2; m[3] = n3;
        return ch;
    }

    inline bool intersect_partial_dx(uint32_t mask, uint32_t val) {
        uint32_t eq_f = mask & (~val);
        uint32_t ne_f = mask & val;
        uint32_t n0 = m[0] & (~ne_f), n1 = m[1] & (~ne_f);
        uint32_t n2 = m[2] & (~eq_f), n3 = m[3] & (~eq_f);
        bool ch = (n0 != m[0]) || (n1 != m[1]) || (n2 != m[2]) || (n3 != m[3]);
        m[0] = n0; m[1] = n1; m[2] = n2; m[3] = n3;
        return ch;
    }

    inline bool intersect_partial_x(uint32_t mask, uint32_t val) {
        uint32_t z0 = mask & (~val);
        uint32_t z1 = mask & val;
        uint32_t n0 = m[0] & (~z1), n2 = m[2] & (~z1);
        uint32_t n1 = m[1] & (~z0), n3 = m[3] & (~z0);
        bool ch = (n0 != m[0]) || (n1 != m[1]) || (n2 != m[2]) || (n3 != m[3]);
        m[0] = n0; m[1] = n1; m[2] = n2; m[3] = n3;
        return ch;
    }

    inline bool intersect_partial_xp(uint32_t mask, uint32_t val) {
        uint32_t z0 = mask & (~val);
        uint32_t z1 = mask & val;
        uint32_t n0 = m[0] & (~z1), n3 = m[3] & (~z1);
        uint32_t n1 = m[1] & (~z0), n2 = m[2] & (~z0);
        bool ch = (n0 != m[0]) || (n1 != m[1]) || (n2 != m[2]) || (n3 != m[3]);
        m[0] = n0; m[1] = n1; m[2] = n2; m[3] = n3;
        return ch;
    }
};

struct Tables {
    std::vector<uint16_t> lut_xor3;     // 65536
    std::vector<uint16_t> lut_ch;       // 65536
    std::vector<uint16_t> lut_maj;      // 65536
    std::vector<uint8_t>  add_fwd_cout; // 65536
    uint8_t add_step64[64];

    std::array<uint32_t, 1024> inv_S0, inv_S1, inv_s0, inv_s1;
    std::array<uint32_t, 32>   row_S0, row_S1, row_s0, row_s1;
    bool ready = false;

    template <typename Fn>
    static std::array<uint32_t, 32> build_rows(Fn f) {
        std::array<uint32_t, 32> rows{};
        for (int k = 0; k < 32; ++k) {
            uint32_t col = f(1u << k);
            for (int j = 0; j < 32; ++j) if ((col >> j) & 1u) rows[j] |= (1u << k);
        }
        return rows;
    }

    template <typename Fn>
    static std::array<uint32_t, 1024> build_inv(Fn f) {
        uint32_t lhs[32], rhs[32];
        for (int i = 0; i < 32; ++i) { lhs[i] = f(1u << i); rhs[i] = (1u << i); }
        for (int bit = 0; bit < 32; ++bit) {
            int piv = -1;
            for (int r = bit; r < 32; ++r) if ((lhs[r] >> bit) & 1u) { piv = r; break; }
            assert(piv >= 0);
            std::swap(lhs[bit], lhs[piv]); std::swap(rhs[bit], rhs[piv]);
            for (int r = 0; r < 32; ++r)
                if (r != bit && ((lhs[r] >> bit) & 1u)) { lhs[r] ^= lhs[bit]; rhs[r] ^= rhs[bit]; }
        }
        for (int i = 0; i < 32; ++i) assert(f(rhs[i]) == (1u << i));
        std::array<uint32_t, 1024> lut{};
        for (int bi = 0; bi < 4; ++bi)
            for (uint32_t v = 0; v < 256; ++v) {
                uint32_t acc = 0;
                for (int b = 0; b < 8; ++b) if ((v >> b) & 1u) acc ^= rhs[bi * 8 + b];
                lut[bi * 256 + v] = acc;
            }
        return lut;
    }

    static inline uint32_t apply_lut(const std::array<uint32_t, 1024>& lut, uint32_t x) {
        return lut[x & 0xFFu] ^ lut[256 + ((x >> 8) & 0xFFu)]
             ^ lut[512 + ((x >> 16) & 0xFFu)] ^ lut[768 + (x >> 24)];
    }

    void init() {
        if (ready) return;
        lut_xor3.assign(65536, 0);
        lut_ch.assign(65536, 0);
        lut_maj.assign(65536, 0);
        add_fwd_cout.assign(65536, 0);

        auto build_tern = [](std::vector<uint16_t>& lut, auto fn) {
            uint8_t out64[64];
            for (int pa = 0; pa < 4; ++pa)
            for (int pb = 0; pb < 4; ++pb)
            for (int pc = 0; pc < 4; ++pc) {
                uint8_t z0 = fn(VAL0[pa], VAL0[pb], VAL0[pc]);
                uint8_t z1 = fn(VAL1[pa], VAL1[pb], VAL1[pc]);
                out64[(pa << 4) | (pb << 2) | pc] = ENC[z0][z1];
            }
            for (int sa = 0; sa < 16; ++sa)
            for (int sb = 0; sb < 16; ++sb)
            for (int sc = 0; sc < 16; ++sc)
            for (int sz = 0; sz < 16; ++sz) {
                uint16_t na = 0, nb = 0, nc = 0, nz = 0;
                for (int pa = 0; pa < 4; ++pa) if ((sa >> pa) & 1)
                for (int pb = 0; pb < 4; ++pb) if ((sb >> pb) & 1)
                for (int pc = 0; pc < 4; ++pc) if ((sc >> pc) & 1) {
                    uint8_t pz = out64[(pa << 4) | (pb << 2) | pc];
                    if ((sz >> pz) & 1) {
                        na |= (1u << pa); nb |= (1u << pb);
                        nc |= (1u << pc); nz |= (1u << pz);
                    }
                }
                lut[(sa << 12) | (sb << 8) | (sc << 4) | sz] =
                    static_cast<uint16_t>(na | (nb << 4) | (nc << 8) | (nz << 12));
            }
        };

        build_tern(lut_xor3, [](uint8_t a, uint8_t b, uint8_t c) -> uint8_t { return a ^ b ^ c; });
        build_tern(lut_ch,   [](uint8_t e, uint8_t f, uint8_t g) -> uint8_t { return (e & f) ^ ((1u ^ e) & g); });
        build_tern(lut_maj,  [](uint8_t a, uint8_t b, uint8_t c) -> uint8_t { return (a & b) ^ (a & c) ^ (b & c); });

        for (int px = 0; px < 4; ++px)
        for (int py = 0; py < 4; ++py)
        for (int pc = 0; pc < 4; ++pc) {
            uint8_t s0 = VAL0[px] + VAL0[py] + VAL0[pc];
            uint8_t s1 = VAL1[px] + VAL1[py] + VAL1[pc];
            uint8_t ps  = ENC[s0 & 1][s1 & 1];
            uint8_t pco = ENC[s0 >> 1][s1 >> 1];
            add_step64[(px << 4) | (py << 2) | pc] = static_cast<uint8_t>(ps | (pco << 2));
        }

        for (int sx = 0; sx < 16; ++sx)
        for (int sy = 0; sy < 16; ++sy)
        for (int sc = 0; sc < 16; ++sc)
        for (int ss = 0; ss < 16; ++ss) {
            uint8_t co = 0;
            for (int px = 0; px < 4; ++px) if ((sx >> px) & 1)
            for (int py = 0; py < 4; ++py) if ((sy >> py) & 1)
            for (int pc = 0; pc < 4; ++pc) if ((sc >> pc) & 1) {
                uint8_t pk = add_step64[(px << 4) | (py << 2) | pc];
                if ((ss >> (pk & 3)) & 1) co |= (1u << (pk >> 2));
            }
            add_fwd_cout[(sx << 12) | (sy << 8) | (sc << 4) | ss] = co;
        }

        inv_S0 = build_inv(SIGMA0); row_S0 = build_rows(SIGMA0);
        inv_S1 = build_inv(SIGMA1); row_S1 = build_rows(SIGMA1);
        inv_s0 = build_inv(sigma0); row_s0 = build_rows(sigma0);
        inv_s1 = build_inv(sigma1); row_s1 = build_rows(sigma1);
        ready = true;
    }
};

enum class ConType : uint8_t { ADD, CH, MAJ, LIN_S0, LIN_S1, LIN_s0, LIN_s1 };

struct Constraint {
    ConType type;
    int v[4];
};

// Partial-word 32x32 GF(2) RREF propagator: Z = f(X)
static inline bool gf2_lin_deduce(
    const std::array<uint32_t, 32>& f_rows,
    uint32_t xm, uint32_t xv,
    uint32_t zm, uint32_t zv,
    uint32_t& oxm, uint32_t& oxv,
    uint32_t& ozm, uint32_t& ozv
) {
    oxm = oxv = ozm = ozv = 0u;
    if (xm == 0u || zm == 0u || xm == 0xFFFFFFFFu || zm == 0xFFFFFFFFu) return true;

    uint64_t eqs[64];
    int neq = 0;
    for (uint32_t t = xm; t != 0u; t &= t - 1u) {
        int i = __builtin_ctz(t);
        eqs[neq++] = (1ULL << i) | (static_cast<uint64_t>((xv >> i) & 1u) << 32);
    }
    for (uint32_t t = zm; t != 0u; t &= t - 1u) {
        int j = __builtin_ctz(t);
        eqs[neq++] = static_cast<uint64_t>(f_rows[j]) | (static_cast<uint64_t>((zv >> j) & 1u) << 32);
    }

    int piv_col[32];
    int rank = 0;
    for (int col = 0; col < 32 && rank < neq; ++col) {
        uint64_t bit = 1ULL << col;
        int piv = -1;
        for (int r = rank; r < neq; ++r) {
            if (eqs[r] & bit) { piv = r; break; }
        }
        if (piv < 0) continue;
        std::swap(eqs[rank], eqs[piv]);
        uint64_t prow = eqs[rank];
        for (int r = 0; r < neq; ++r) {
            if (r != rank && (eqs[r] & bit)) eqs[r] ^= prow;
        }
        piv_col[rank++] = col;
    }
    for (int r = rank; r < neq; ++r) {
        if (eqs[r] >> 32) return false;
    }

    uint64_t piv_by_col[32] = {};
    uint32_t piv_mask = 0u;
    for (int r = 0; r < rank; ++r) {
        int c = piv_col[r];
        piv_by_col[c] = eqs[r];
        piv_mask |= (1u << c);
        uint32_t lhs = static_cast<uint32_t>(eqs[r]);
        if ((lhs & (lhs - 1u)) == 0u && !((xm >> c) & 1u)) {
            oxm |= lhs;
            if (eqs[r] >> 32) oxv |= lhs;
        }
    }

    for (uint32_t rem = ~zm; rem != 0u; rem &= rem - 1u) {
        int j = __builtin_ctz(rem);
        uint32_t row = f_rows[j];
        uint32_t hit = row & piv_mask;
        uint64_t acc = row;
        while (hit != 0u) {
            int c = __builtin_ctz(hit);
            hit &= hit - 1u;
            acc ^= piv_by_col[c];
        }
        if ((acc & 0xFFFFFFFFULL) == 0ULL) {
            ozm |= (1u << j);
            if (acc >> 32) ozv |= (1u << j);
        }
    }
    return true;
}

struct Solver {
    const Tables& T;
    std::vector<SWord> vars;
    std::vector<Constraint> cons;
    std::vector<std::vector<int>> adj;
    std::vector<uint32_t> conflict_score;

    uint64_t prop_steps  = 0;
    uint64_t a4inv_hits  = 0;
    uint64_t gf2_prunes  = 0;
    uint64_t mod_prunes  = 0;
    uint64_t backtracks  = 0;
    uint64_t restarts    = 0;
    uint64_t chars_found = 0;
    uint32_t rng = 0xCAFEBABEu;
    bool prefer_equal = false;

    explicit Solver(const Tables& tables) : T(tables) {}

    inline uint32_t next_rng() {
        uint32_t x = rng;
        x ^= x << 13; x ^= x >> 17; x ^= x << 5;
        rng = x; return x;
    }

    int add_var(SWord init = SWord::any()) {
        int id = static_cast<int>(vars.size());
        vars.push_back(init);
        adj.emplace_back();
        conflict_score.push_back(0u);
        return id;
    }

    void add_con(ConType type, int a, int b, int c = -1, int d = -1) {
        int cid = static_cast<int>(cons.size());
        cons.push_back({type, {a, b, c, d}});
        int ids[4] = {a, b, c, d};
        for (int k = 0; k < 4; ++k) {
            if (ids[k] >= 0) {
                auto& list = adj[ids[k]];
                if (std::find(list.begin(), list.end(), cid) == list.end()) list.push_back(cid);
            }
        }
    }

    bool eval_add(const Constraint& c, bool ch_v[4]) {
        SWord& X = vars[c.v[0]];
        SWord& Y = vars[c.v[1]];
        SWord& S = vars[c.v[2]];
        if (X.is_contradiction() || Y.is_contradiction() || S.is_contradiction()) return false;

        X.try_extract_mod_diff();
        Y.try_extract_mod_diff();
        S.try_extract_mod_diff();

        bool mc = false;
        if (X.has_d && Y.has_d) {
            if (!S.set_mod_diff(X.mod_d + Y.mod_d, mc)) { mod_prunes++; return false; }
            if (mc) { ch_v[2] = true; mod_prunes++; mc = false; }
        }
        if (X.has_d && S.has_d) {
            if (!Y.set_mod_diff(S.mod_d - X.mod_d, mc)) { mod_prunes++; return false; }
            if (mc) { ch_v[1] = true; mod_prunes++; mc = false; }
        }
        if (Y.has_d && S.has_d) {
            if (!X.set_mod_diff(S.mod_d - Y.mod_d, mc)) { mod_prunes++; return false; }
            if (mc) { ch_v[0] = true; mod_prunes++; mc = false; }
        }

        uint8_t cin_m[33];
        cin_m[0] = 0x1;
        for (int i = 0; i < 32; ++i) {
            uint8_t co = T.add_fwd_cout[(X.get(i) << 12) | (Y.get(i) << 8) | (cin_m[i] << 4) | S.get(i)];
            if (co == 0) return false;
            cin_m[i + 1] = co;
        }

        uint8_t cout_allow = 0xF;
        for (int i = 31; i >= 0; --i) {
            uint8_t sx = X.get(i), sy = Y.get(i), ss = S.get(i), sci = cin_m[i];
            uint8_t nx = 0, ny = 0, nci = 0, ns = 0;
            for (int px = 0; px < 4; ++px) if ((sx >> px) & 1)
            for (int py = 0; py < 4; ++py) if ((sy >> py) & 1)
            for (int pc = 0; pc < 4; ++pc) if ((sci >> pc) & 1) {
                uint8_t pk = T.add_step64[(px << 4) | (py << 2) | pc];
                uint8_t ps = pk & 3, pco = pk >> 2;
                if (((ss >> ps) & 1) && ((cout_allow >> pco) & 1)) {
                    nx |= (1u << px); ny |= (1u << py);
                    nci |= (1u << pc); ns |= (1u << ps);
                }
            }
            if (ns == 0) return false;
            if (nx != sx) { X.set(i, nx); ch_v[0] = true; }
            if (ny != sy) { Y.set(i, ny); ch_v[1] = true; }
            if (ns != ss) { S.set(i, ns); ch_v[2] = true; }
            cout_allow = nci;
        }

        if (!X.has_d && X.try_extract_mod_diff()) ch_v[0] = true;
        if (!Y.has_d && Y.try_extract_mod_diff()) ch_v[1] = true;
        if (!S.has_d && S.try_extract_mod_diff()) ch_v[2] = true;
        return true;
    }

    bool eval_tern(const Constraint& c, const std::vector<uint16_t>& lut, bool ch_v[4]) {
        SWord& A = vars[c.v[0]];
        SWord& B = vars[c.v[1]];
        SWord& C = vars[c.v[2]];
        SWord& Z = vars[c.v[3]];
        for (int i = 0; i < 32; ++i) {
            uint8_t sa = A.get(i), sb = B.get(i), sc = C.get(i), sz = Z.get(i);
            uint16_t res = lut[(sa << 12) | (sb << 8) | (sc << 4) | sz];
            uint8_t na = res & 0xF, nb = (res >> 4) & 0xF, nc = (res >> 8) & 0xF, nz = (res >> 12) & 0xF;
            if (nz == 0) return false;
            if (na != sa) { A.set(i, na); ch_v[0] = true; }
            if (nb != sb) { B.set(i, nb); ch_v[1] = true; }
            if (nc != sc) { C.set(i, nc); ch_v[2] = true; }
            if (nz != sz) { Z.set(i, nz); ch_v[3] = true; }
        }
        return true;
    }

    bool eval_lin(const Constraint& c, bool ch_v[4]) {
        SWord& X = vars[c.v[0]];
        SWord& Z = vars[c.v[1]];

        int r1, r2, r3;
        bool is_shr = false;
        uint32_t (*fn)(uint32_t) = nullptr;
        const std::array<uint32_t, 1024>* inv_lut = nullptr;
        const std::array<uint32_t, 32>*   f_rows  = nullptr;

        if (c.type == ConType::LIN_S0)      { r1=2;  r2=13; r3=22; fn=SIGMA0; inv_lut=&T.inv_S0; f_rows=&T.row_S0; }
        else if (c.type == ConType::LIN_S1) { r1=6;  r2=11; r3=25; fn=SIGMA1; inv_lut=&T.inv_S1; f_rows=&T.row_S1; }
        else if (c.type == ConType::LIN_s0) { r1=7;  r2=18; r3=3;  is_shr=true; fn=sigma0; inv_lut=&T.inv_s0; f_rows=&T.row_s0; }
        else                                { r1=17; r2=19; r3=10; is_shr=true; fn=sigma1; inv_lut=&T.inv_s1; f_rows=&T.row_s1; }

        // 1. Tam-kelime A4Inverse
        {
            uint32_t x_eq = X.m[0] | X.m[1], x_ne = X.m[2] | X.m[3];
            if ((x_eq & x_ne) == 0u) {
                if (Z.intersect_eq_ne(fn(x_ne))) { ch_v[1] = true; a4inv_hits++; }
                if (Z.is_contradiction()) return false;
            }
            uint32_t z_eq = Z.m[0] | Z.m[1], z_ne = Z.m[2] | Z.m[3];
            if ((z_eq & z_ne) == 0u) {
                if (X.intersect_eq_ne(Tables::apply_lut(*inv_lut, z_ne))) { ch_v[0] = true; a4inv_hits++; }
                if (X.is_contradiction()) return false;
            }
            uint32_t x0 = X.m[0] | X.m[2], x1 = X.m[1] | X.m[3];
            if ((x0 & x1) == 0u) {
                if (Z.intersect_x(fn(x1))) { ch_v[1] = true; a4inv_hits++; }
                if (Z.is_contradiction()) return false;
            }
            uint32_t xp0 = X.m[0] | X.m[3], xp1 = X.m[1] | X.m[2];
            if ((xp0 & xp1) == 0u) {
                if (Z.intersect_xp(fn(xp1))) { ch_v[1] = true; a4inv_hits++; }
                if (Z.is_contradiction()) return false;
            }
            uint32_t z0 = Z.m[0] | Z.m[2], z1 = Z.m[1] | Z.m[3];
            if ((z0 & z1) == 0u) {
                if (X.intersect_x(Tables::apply_lut(*inv_lut, z1))) { ch_v[0] = true; a4inv_hits++; }
                if (X.is_contradiction()) return false;
            }
            uint32_t zp0 = Z.m[0] | Z.m[3], zp1 = Z.m[1] | Z.m[2];
            if ((zp0 & zp1) == 0u) {
                if (X.intersect_xp(Tables::apply_lut(*inv_lut, zp1))) { ch_v[0] = true; a4inv_hits++; }
                if (X.is_contradiction()) return false;
            }
        }

        // 2. Bit-seviyesi XOR3
        for (int i = 0; i < 32; ++i) {
            int i1 = (i + r1) & 31;
            int i2 = (i + r2) & 31;
            int i3 = is_shr ? (i + r3) : ((i + r3) & 31);
            uint8_t sa = X.get(i1), sb = X.get(i2);
            uint8_t sc = (is_shr && i3 >= 32) ? 0x1 : X.get(i3);
            uint8_t sz = Z.get(i);

            uint16_t res = T.lut_xor3[(sa << 12) | (sb << 8) | (sc << 4) | sz];
            uint8_t na = res & 0xF, nb = (res >> 4) & 0xF, nc = (res >> 8) & 0xF, nz = (res >> 12) & 0xF;
            if (nz == 0) return false;
            if (na != sa) { X.set(i1, na); ch_v[0] = true; }
            if (nb != sb) { X.set(i2, nb); ch_v[0] = true; }
            if ((!is_shr || i3 < 32) && nc != sc) { X.set(i3, nc); ch_v[0] = true; }
            if (nz != sz) { Z.set(i, nz); ch_v[1] = true; }
        }

        // 3. Kismi-kelime 32x32 GF(2) RREF
        {
            uint32_t oxm, oxv, ozm, ozv;

            uint32_t x_eq = X.m[0] | X.m[1], x_ne = X.m[2] | X.m[3];
            uint32_t z_eq = Z.m[0] | Z.m[1], z_ne = Z.m[2] | Z.m[3];
            uint32_t xm = x_eq ^ x_ne, zm = z_eq ^ z_ne;
            if (!gf2_lin_deduce(*f_rows, xm, x_ne & xm, zm, z_ne & zm, oxm, oxv, ozm, ozv)) {
                gf2_prunes++; return false;
            }
            if (oxm && X.intersect_partial_dx(oxm, oxv)) { ch_v[0] = true; gf2_prunes++; if (X.is_contradiction()) return false; }
            if (ozm && Z.intersect_partial_dx(ozm, ozv)) { ch_v[1] = true; gf2_prunes++; if (Z.is_contradiction()) return false; }

            uint32_t x0 = X.m[0] | X.m[2], x1 = X.m[1] | X.m[3];
            uint32_t z0 = Z.m[0] | Z.m[2], z1 = Z.m[1] | Z.m[3];
            xm = x0 ^ x1; zm = z0 ^ z1;
            if (!gf2_lin_deduce(*f_rows, xm, x1 & xm, zm, z1 & zm, oxm, oxv, ozm, ozv)) {
                gf2_prunes++; return false;
            }
            if (oxm && X.intersect_partial_x(oxm, oxv)) { ch_v[0] = true; gf2_prunes++; if (X.is_contradiction()) return false; }
            if (ozm && Z.intersect_partial_x(ozm, ozv)) { ch_v[1] = true; gf2_prunes++; if (Z.is_contradiction()) return false; }

            uint32_t xp0 = X.m[0] | X.m[3], xp1 = X.m[1] | X.m[2];
            uint32_t zp0 = Z.m[0] | Z.m[3], zp1 = Z.m[1] | Z.m[2];
            xm = xp0 ^ xp1; zm = zp0 ^ zp1;
            if (!gf2_lin_deduce(*f_rows, xm, xp1 & xm, zm, zp1 & zm, oxm, oxv, ozm, ozv)) {
                gf2_prunes++; return false;
            }
            if (oxm && X.intersect_partial_xp(oxm, oxv)) { ch_v[0] = true; gf2_prunes++; if (X.is_contradiction()) return false; }
            if (ozm && Z.intersect_partial_xp(ozm, ozv)) { ch_v[1] = true; gf2_prunes++; if (Z.is_contradiction()) return false; }
        }
        return true;
    }

    bool propagate(const std::vector<int>* seed_vars = nullptr, int* out_conflict_cid = nullptr) {
        std::vector<uint8_t> in_q(cons.size(), 0);
        std::vector<int> q;
        q.reserve(cons.size() * 2);

        if (!seed_vars) {
            for (int cid = 0; cid < static_cast<int>(cons.size()); ++cid) {
                in_q[cid] = 1; q.push_back(cid);
            }
        } else {
            for (int vid : *seed_vars) {
                if (vars[vid].has_d) {
                    bool dummy = false;
                    if (!vars[vid].intersect_mod_diff(vars[vid].mod_d, dummy)) {
                        mod_prunes++;
                        return false;
                    }
                } else {
                    vars[vid].try_extract_mod_diff();
                }
                for (int cid : adj[vid]) {
                    if (!in_q[cid]) { in_q[cid] = 1; q.push_back(cid); }
                }
            }
        }

        size_t head = 0;
        while (head < q.size()) {
            int cid = q[head++];
            in_q[cid] = 0;
            prop_steps++;

            const Constraint& c = cons[cid];
            bool ch_v[4] = {false, false, false, false};
            bool ok = true;
            if      (c.type == ConType::ADD) ok = eval_add(c, ch_v);
            else if (c.type == ConType::CH)  ok = eval_tern(c, T.lut_ch, ch_v);
            else if (c.type == ConType::MAJ) ok = eval_tern(c, T.lut_maj, ch_v);
            else                             ok = eval_lin(c, ch_v);

            if (!ok) {
                if (out_conflict_cid) *out_conflict_cid = cid;
                return false;
            }
            for (int k = 0; k < 4; ++k) {
                if (ch_v[k] && c.v[k] >= 0) {
                    SWord& w = vars[c.v[k]];
                    if (w.has_d) {
                        bool mc = false;
                        if (!w.intersect_mod_diff(w.mod_d, mc)) {
                            mod_prunes++;
                            if (out_conflict_cid) *out_conflict_cid = cid;
                            return false;
                        }
                        if (mc) mod_prunes++;
                    } else {
                        w.try_extract_mod_diff();
                    }
                    for (int ncid : adj[c.v[k]]) {
                        if (!in_q[ncid]) { in_q[ncid] = 1; q.push_back(ncid); }
                    }
                }
            }
        }
        return true;
    }

    static inline uint64_t luby(uint64_t i) {
        uint64_t k = 1;
        while (((1ULL << k) - 1ULL) < i) k++;
        if (i == ((1ULL << k) - 1ULL)) return 1ULL << (k - 1ULL);
        return luby(i - (1ULL << (k - 1ULL)) + 1ULL);
    }

    // FAZ 2 / Somut deger cozucusu (1=COZULDU, 0=UNSAT, -1=LIMIT)
    int solve_rec(
        const std::vector<int>& decision_vars,
        int active_vid,
        uint64_t& run_bt,
        uint64_t run_limit,
        uint64_t max_bt
    ) {
        int best_v = -1;
        if (active_vid >= 0 && !vars[active_vid].is_fixed()) {
            best_v = active_vid;
        } else {
            uint32_t best_sc = 0;
            int best_rem = 99;
            for (int vid : decision_vars) {
                if (vars[vid].is_fixed()) continue;
                int rem = 32 - vars[vid].fixed_bit_count();
                uint32_t sc = conflict_score[vid];
                if (best_v < 0 || sc > best_sc || (sc == best_sc && rem < best_rem)) {
                    best_v = vid; best_sc = sc; best_rem = rem;
                }
            }
        }
        if (best_v < 0) return 1;

        int best_i = -1, best_cnt = 99;
        const SWord& w = vars[best_v];
        for (int i = 0; i < 32; ++i) {
            uint8_t m = w.get(i);
            int cnt = __builtin_popcount(m);
            if (cnt == 0) return 0;
            if (cnt > 1 && cnt < best_cnt) {
                best_cnt = cnt;
                best_i = i;
                if (cnt == 2) break;
            }
        }
        if (best_i < 0) return 0;

        uint8_t mask = w.get(best_i);
        uint8_t order[4] = {0, 1, 2, 3};
        uint32_t r = next_rng();
        if (prefer_equal) {
            if (r & 1u) std::swap(order[0], order[1]);
            if (r & 2u) std::swap(order[2], order[3]);
        } else {
            std::swap(order[0], order[r & 3]);
            std::swap(order[1], order[1 + ((r >> 2) % 3)]);
        }

        std::vector<SWord> snap = vars;
        std::vector<int> seed = {best_v};

        for (int k = 0; k < 4; ++k) {
            uint8_t val = order[k];
            if (!((mask >> val) & 1)) continue;
            vars[best_v].set(best_i, static_cast<uint8_t>(1u << val));

            int conflict_cid = -1;
            if (propagate(&seed, &conflict_cid)) {
                int st = solve_rec(decision_vars, best_v, run_bt, run_limit, max_bt);
                if (st != 0) return st;
            } else if (conflict_cid >= 0) {
                const Constraint& cc = cons[conflict_cid];
                for (int j = 0; j < 4; ++j) {
                    if (cc.v[j] >= 0) conflict_score[cc.v[j]] += 1u;
                }
            }

            vars = snap;
            conflict_score[best_v] += 1u;
            backtracks++;
            run_bt++;
            if (backtracks >= max_bt || run_bt >= run_limit) return -1;
        }
        return 0;
    }

    bool solve_backtrack(const std::vector<int>& decision_vars, uint64_t max_bt = 200000) {
        std::vector<SWord> root_snap = vars;
        uint64_t luby_idx = 1;
        constexpr uint64_t BASE_UNIT = 64;

        while (backtracks < max_bt) {
            uint64_t run_bt = 0;
            uint64_t limit = luby(luby_idx++) * BASE_UNIT;
            int st = solve_rec(decision_vars, -1, run_bt, limit, max_bt);
            if (st == 1) return true;
            if (st == 0) return false;
            vars = root_snap;
            restarts++;
            if ((restarts & 7ULL) == 0ULL) {
                for (auto& sc : conflict_score) sc >>= 1;
            }
        }
        return false;
    }

    // FAZ 1: Temiz 3-Kademeli Nedensel Karakteristik Cozucusu (Tier 0c/0d kaldirildi)
    int solve_diff_tiered(
        const std::vector<int>& tier1_vars,
        const std::vector<int>& tier2_vars,
        const std::vector<int>& sign_aux_vars,
        int active_vid,
        uint32_t eq_bias_pct,
        bool use_vsids_t1,
        uint64_t& run_bt,
        uint64_t run_limit,
        uint64_t max_bt
    ) {
        int best_v = -1;

        // Tier 0a: XOR difference exact, only u/n signs remain and !has_d nodes
        int best_su = 33;
        for (int vid : sign_aux_vars) {
            if (vars[vid].has_d) continue;
            int su = vars[vid].sign_only_unc_count();
            if (su > 0 && su < best_su) { best_su = su; best_v = vid; }
        }
        if (best_v < 0) {
            for (int vid : tier1_vars) {
                if (vars[vid].has_d) continue;
                int su = vars[vid].sign_only_unc_count();
                if (su > 0 && su < best_su) { best_su = su; best_v = vid; }
            }
        }

        // Tier 0b: !has_d ve 1..8 belirsiz biti kalan kucuk Ch/Maj/lineer dugumler
        if (best_v < 0) {
            int best_small = 9;
            for (int vid : sign_aux_vars) {
                if (vars[vid].has_d) continue;
                int unc = vars[vid].diff_unc_count();
                if (unc > 0 && unc < best_small) { best_small = unc; best_v = vid; }
            }
        }

        // Tier 1: A-priority state backbone (reverse-order / VSIDS-compatible)
        if (best_v < 0) {
            bool active_in_t1 = false;
            if (active_vid >= 0 && !vars[active_vid].is_diff_fixed()) {
                for (int vid : tier1_vars) if (vid == active_vid) { active_in_t1 = true; break; }
            }
            if (active_in_t1) {
                best_v = active_vid;
            } else if (!use_vsids_t1) {
                for (int vid : tier1_vars) {
                    if (!vars[vid].is_diff_fixed()) { best_v = vid; break; }
                }
            } else {
                uint32_t best_sc = 0;
                int best_unc = 99;
                for (int vid : tier1_vars) {
                    int unc = vars[vid].diff_unc_count();
                    if (unc == 0) continue;
                    uint32_t sc = conflict_score[vid];
                    if (best_v < 0 || sc > best_sc || (sc == best_sc && unc < best_unc)) {
                        best_v = vid; best_sc = sc; best_unc = unc;
                    }
                }
            }
        }

        // Tier 1.5: Kalan tum S0/S1/Ch/Maj/s0_W/s1_W dugumleri W[t] ONCESINDE cozulur
        if (best_v < 0) {
            int best_unc = 99;
            for (int vid : sign_aux_vars) {
                int unc = vars[vid].diff_unc_count();
                if (unc > 0 && unc < best_unc) { best_unc = unc; best_v = vid; }
            }
        }

        // Tier 2: En son kalan W[t] kelimeleri
        if (best_v < 0) {
            if (active_vid >= 0 && !vars[active_vid].is_diff_fixed()) {
                best_v = active_vid;
            } else {
                int best_unc = 99;
                for (int vid : tier2_vars) {
                    int unc = vars[vid].diff_unc_count();
                    if (unc > 0 && unc < best_unc) { best_unc = unc; best_v = vid; }
                }
            }
        }
        if (best_v < 0) return 1;

        int best_i = -1, best_prio = 99;
        const SWord& w = vars[best_v];
        for (int i = 0; i < 32; ++i) {
            uint8_t m = w.get(i);
            if (m == 0) return 0;
            bool has_eq = (m & 0x3u) != 0u;
            int nopt = (has_eq ? 1 : 0) + ((m & 0x4u) ? 1 : 0) + ((m & 0x8u) ? 1 : 0);
            if (nopt <= 1) continue;
            int prio = (!has_eq) ? 0 : nopt;
            if (prio < best_prio) {
                best_prio = prio;
                best_i = i;
                if (prio == 0) break;
            }
        }
        if (best_i < 0) return 0;

        uint8_t mask = w.get(best_i);
        uint8_t eq_m = mask & 0x3u;
        uint8_t u_m  = mask & 0x4u;
        uint8_t n_m  = mask & 0x8u;

        uint8_t diff_opts[2];
        int n_diff = 0;
        uint32_t r = next_rng();
        if (u_m && n_m) {
            if (r & 1u) { diff_opts[0] = u_m; diff_opts[1] = n_m; }
            else        { diff_opts[0] = n_m; diff_opts[1] = u_m; }
            n_diff = 2;
        } else if (u_m) { diff_opts[0] = u_m; n_diff = 1; }
          else if (n_m) { diff_opts[0] = n_m; n_diff = 1; }

        uint8_t opts[3];
        int n_opts = 0;
        bool try_eq_first = (eq_m != 0u) && ((eq_bias_pct >= 100u) || (((r >> 1) % 100u) < eq_bias_pct));
        if (try_eq_first) {
            opts[n_opts++] = eq_m;
            for (int j = 0; j < n_diff; ++j) opts[n_opts++] = diff_opts[j];
        } else {
            for (int j = 0; j < n_diff; ++j) opts[n_opts++] = diff_opts[j];
            if (eq_m) opts[n_opts++] = eq_m;
        }

        std::vector<SWord> snap = vars;
        std::vector<int> seed = {best_v};

        for (int k = 0; k < n_opts; ++k) {
            vars[best_v].set(best_i, opts[k]);

            int conflict_cid = -1;
            if (propagate(&seed, &conflict_cid)) {
                int st = solve_diff_tiered(tier1_vars, tier2_vars, sign_aux_vars,
                                           best_v, eq_bias_pct, use_vsids_t1, run_bt, run_limit, max_bt);
                if (st != 0) return st;
            } else if (conflict_cid >= 0) {
                const Constraint& cc = cons[conflict_cid];
                for (int j = 0; j < 4; ++j) {
                    if (cc.v[j] >= 0) conflict_score[cc.v[j]] += 1u;
                }
            }

            vars = snap;
            conflict_score[best_v] += 1u;
            backtracks++;
            run_bt++;
            if (backtracks >= max_bt || run_bt >= run_limit) return -1;
        }
        return 0;
    }

    // 2-Fazli 3-Kademeli Cozucu (hem seyrek hem yogun kopru bandi tarar)
    bool solve_two_phase(
        const std::vector<int>& tier1_vars,
        const std::vector<int>& tier2_vars,
        const std::vector<int>& sign_aux_vars,
        const std::vector<int>& val_vars,
        uint64_t max_total_bt = 500000,
        uint64_t p2_budget_per_char = 16384
    ) {
        static constexpr uint32_t BIAS_SCHED[8] = {100u, 96u, 90u, 75u, 55u, 94u, 85u, 65u};
        std::vector<SWord> root_snap = vars;
        uint64_t luby_idx = 1;
        constexpr uint64_t BASE_UNIT = 128;

        while (backtracks < max_total_bt) {
            uint64_t run_bt = 0;
            uint64_t limit  = luby(luby_idx) * BASE_UNIT;
            uint32_t bias   = BIAS_SCHED[(luby_idx - 1ULL) % 8ULL];
            bool use_vsids  = ((luby_idx & 1ULL) == 0ULL);
            luby_idx++;

            int st = solve_diff_tiered(tier1_vars, tier2_vars, sign_aux_vars,
                                       -1, bias, use_vsids, run_bt, limit, max_total_bt);

            if (st == 0) return false;
            if (st == 1) {
                chars_found++;
                std::vector<uint32_t> saved_sc = conflict_score;
                std::fill(conflict_score.begin(), conflict_score.end(), 0u);
                uint64_t p2_cap = std::min(max_total_bt, backtracks + p2_budget_per_char);
                bool ok2 = solve_backtrack(val_vars, p2_cap);
                if (ok2) return true;
                conflict_score = std::move(saved_sc);
            }

            vars = root_snap;
            restarts++;
            if ((restarts & 7ULL) == 0ULL) {
                for (auto& sc : conflict_score) sc >>= 1;
            }
        }
        return false;
    }
};

} // namespace sbit
