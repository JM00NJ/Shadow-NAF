// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
#define ROTR(x, n)     rotate((x), (32u - (n)))
#define CH(e, f, g)    bitselect((g), (f), (e))
#define MAJ(a, b, c)   bitselect((a), (c), ((a) ^ (b)))
#define SIGMA0(x)      (ROTR((x), 2u)  ^ ROTR((x), 13u) ^ ROTR((x), 22u))
#define SIGMA1(x)      (ROTR((x), 6u)  ^ ROTR((x), 11u) ^ ROTR((x), 25u))
#define sigma0(x)      (ROTR((x), 7u)  ^ ROTR((x), 18u) ^ ((x) >> 3u))
#define sigma1(x)      (ROTR((x), 17u) ^ ROTR((x), 19u) ^ ((x) >> 10u))

__constant uint K_SHA256[40] = {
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

inline uint xorshift32(uint* st) {
    uint x = *st;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    *st = x; return x;
}

inline void fwd_round(
    uint* a, uint* b, uint* c, uint* d,
    uint* e, uint* f, uint* g, uint* h,
    uint kw
) {
    uint t1 = *h + SIGMA1(*e) + CH(*e, *f, *g) + kw;
    uint t2 = SIGMA0(*a) + MAJ(*a, *b, *c);
    *h = *g; *g = *f; *f = *e; *e = *d + t1;
    *d = *c; *c = *b; *b = *a; *a = t1 + t2;
}

inline void bwd_round(
    uint* a, uint* b, uint* c, uint* d,
    uint* e, uint* f, uint* g, uint* h,
    uint kw
) {
    uint A = *b, B = *c, C = *d, E = *f, F = *g, G = *h;
    uint t2 = SIGMA0(A) + MAJ(A, B, C);
    uint t1 = *a - t2;
    uint D  = *e - t1;
    uint H  = t1 - SIGMA1(E) - CH(E, F, G) - kw;
    *a = A; *b = B; *c = C; *d = D;
    *e = E; *f = F; *g = G; *h = H;
}

typedef struct {
    uint round_idx; // R_base .. R_base + 8 (inclusive)
    uint hw;
    uint gid;
    uint iter;
} HybridHit;

// General R_base -> R_base+8 neutral-bit extender (AMD gfx1201 / NVIDIA OpenCL 1.2+)
__kernel void hybrid_neutral_search(
    __constant const uint* base_SkL,    // [8] S[kL] == S'[kL]
    __constant const uint* base_W,      // [16]
    __constant const uint* base_Wp,     // [16]
    __constant const uint* nb_word,     // [32] inner neutral-bit word index (0..15)
    __constant const uint* nb_mask,     // [32] bit mask
    const uint nb_count,
    const uint kL,
    const uint free_prefix_kL,          // 1: W[0..kL-1] fully free neutral; 0: base_W[0..kL-1] fixed
    const uint R_base,                  // Exact SFS round count solved by CaDiCaL (16..32)
    const uint base_seed,
    const uint iters_per_thread,
    __global uint* sfs_ok,
    __global uint* sfs_fail,
    __global uint* min_dm_hw,           // [9] -> R_base .. R_base + 8
    __global uint* log_cnt,
    __global HybridHit* log_buf,
    const uint max_log
) {
    uint gid = (uint)get_global_id(0);
    uint rng = (gid + 1u) * 0x9E3779B9u ^ (base_seed * 0x85EBCA6Bu);
    if (rng == 0u) rng = 0x12345678u;

    uint l_ok = 0u, l_fail = 0u;
    uint R_ext = R_base + 8u;
    if (R_ext > 40u) R_ext = 40u;

    for (uint iter = 0u; iter < iters_per_thread; ++iter) {
        uint W[40], Wp[40];

        #pragma unroll
        for (int t = 0; t < 16; ++t) {
            W[t]  = base_W[t];
            Wp[t] = base_Wp[t];
        }

        // Fixed 12 RNG calls per iteration (matches CPU deterministic replay exactly)
        #pragma unroll
        for (int t = 0; t < 11; ++t) {
            uint rv = xorshift32(&rng);
            if (free_prefix_kL != 0u && (uint)t < kL) {
                W[t]  = rv;
                Wp[t] = rv;
            }
        }
        uint nb_bits = xorshift32(&rng);

        // Apply discovered mutually-compatible inner neutral bits
        for (uint k = 0u; k < nb_count; ++k) {
            if ((nb_bits >> k) & 1u) {
                uint wi = nb_word[k];
                uint bm = nb_mask[k];
                W[wi]  ^= bm;
                Wp[wi] ^= bm;
            }
        }

        // 1. Backward t = kL-1 .. 0: recover IV = S[0] (dW[0..kL-1]=0 and dS[kL]=0 -> IV' == IV exactly)
        uint iv0 = base_SkL[0], iv1 = base_SkL[1], iv2 = base_SkL[2], iv3 = base_SkL[3];
        uint iv4 = base_SkL[4], iv5 = base_SkL[5], iv6 = base_SkL[6], iv7 = base_SkL[7];
        for (int t = (int)kL - 1; t >= 0; --t) {
            bwd_round(&iv0, &iv1, &iv2, &iv3, &iv4, &iv5, &iv6, &iv7, K_SHA256[t] + W[t]);
        }

        // 2. Message schedule expansion t = 16 .. R_ext - 1
        for (uint t = 16u; t < R_ext; ++t) {
            W[t]  = sigma1(W[t - 2u])  + W[t - 7u]  + sigma0(W[t - 15u])  + W[t - 16u];
            Wp[t] = sigma1(Wp[t - 2u]) + Wp[t - 7u] + sigma0(Wp[t - 15u]) + Wp[t - 16u];
        }

        // 3. Forward t = kL .. R_base - 1: exact R_base-round SFS collision check
        uint a  = base_SkL[0], b  = base_SkL[1], c  = base_SkL[2], d  = base_SkL[3];
        uint e  = base_SkL[4], f  = base_SkL[5], g  = base_SkL[6], h  = base_SkL[7];
        uint ap = a, bp = b, cp = c, dp = d, ep = e, fp = f, gp = g, hp = h;

        for (uint t = kL; t < R_base; ++t) {
            fwd_round(&a,  &b,  &c,  &d,  &e,  &f,  &g,  &h,  K_SHA256[t] + W[t]);
            fwd_round(&ap, &bp, &cp, &dp, &ep, &fp, &gp, &hp, K_SHA256[t] + Wp[t]);
        }

        uint diff_base = (a ^ ap) | (b ^ bp) | (c ^ cp) | (d ^ dp)
                       | (e ^ ep) | (f ^ fp) | (g ^ gp) | (h ^ hp);
        if (diff_base != 0u) {
            l_fail += 1u;
            continue;
        }
        l_ok += 1u;

        // Record R_base -> DM_HW=0/256 exact SFS collision
        if (0u < min_dm_hw[0]) {
            uint old = atomic_min((volatile __global uint*)&min_dm_hw[0], 0u);
            if (0u < old) {
                uint idx = atomic_inc((volatile __global uint*)log_cnt);
                if (idx < max_log) log_buf[idx] = (HybridHit){R_base, 0u, gid, iter};
            }
        }

        // 4. Forward extension: R_base .. R_ext - 1 (rounds R_base+1 .. R_base+8)
        for (uint t = R_base; t < R_ext; ++t) {
            fwd_round(&a,  &b,  &c,  &d,  &e,  &f,  &g,  &h,  K_SHA256[t] + W[t]);
            fwd_round(&ap, &bp, &cp, &dp, &ep, &fp, &gp, &hp, K_SHA256[t] + Wp[t]);

            uint dm = popcount((a + iv0) ^ (ap + iv0)) + popcount((b + iv1) ^ (bp + iv1))
                    + popcount((c + iv2) ^ (cp + iv2)) + popcount((d + iv3) ^ (dp + iv3))
                    + popcount((e + iv4) ^ (ep + iv4)) + popcount((f + iv5) ^ (fp + iv5))
                    + popcount((g + iv6) ^ (gp + iv6)) + popcount((h + iv7) ^ (hp + iv7));

            uint slot = (t - R_base) + 1u; // 1..8
            if (dm < min_dm_hw[slot]) {
                uint old = atomic_min((volatile __global uint*)&min_dm_hw[slot], dm);
                if (dm < old) {
                    uint idx = atomic_inc((volatile __global uint*)log_cnt);
                    if (idx < max_log) log_buf[idx] = (HybridHit){t + 1u, dm, gid, iter};
                }
            }
        }
    }

    __local uint s_ok[256], s_fail[256];
    uint lid = (uint)get_local_id(0);
    s_ok[lid] = l_ok; s_fail[lid] = l_fail;
    barrier(CLK_LOCAL_MEM_FENCE);
    for (uint s = 128u; s > 0u; s >>= 1) {
        if (lid < s) { s_ok[lid] += s_ok[lid + s]; s_fail[lid] += s_fail[lid + s]; }
        barrier(CLK_LOCAL_MEM_FENCE);
    }
    if (lid == 0u) {
        atomic_add((volatile __global uint*)sfs_ok,   s_ok[0]);
        atomic_add((volatile __global uint*)sfs_fail, s_fail[0]);
    }
}
