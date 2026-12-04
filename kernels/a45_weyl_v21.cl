// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
// kernels/a45_weyl_v21.cl
// gfx1201 (RDNA 4, Wave32) — Mod A (Weyl-gamma Parity-Decoupled) & Mod B (K_f(S) Base-XOR + Mod-Add)

#define ROTR(x, n) (((x) >> (n)) | ((x) << (32u - (n))))
#define SIGMA0(x)  (ROTR((x), 2u)  ^ ROTR((x), 13u) ^ ROTR((x), 22u))
#define SIGMA1(x)  (ROTR((x), 6u)  ^ ROTR((x), 11u) ^ ROTR((x), 25u))
#define sigma0(x)  (ROTR((x), 7u)  ^ ROTR((x), 18u) ^ ((x) >> 3u))
#define sigma1(x)  (ROTR((x), 17u) ^ ROTR((x), 19u) ^ ((x) >> 10u))
#define CH(e,f,g)  (((e) & (f)) ^ ((~(e)) & (g)))
#define MAJ(a,b,c) (((a) & (b)) ^ ((a) & (c)) ^ ((b) & (c)))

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

inline void sha256_step(uint s[8], uint kw) {
    uint t1 = s[7] + SIGMA1(s[4]) + CH(s[4], s[5], s[6]) + kw;
    uint t2 = SIGMA0(s[0]) + MAJ(s[0], s[1], s[2]);
    s[7] = s[6]; s[6] = s[5]; s[5] = s[4]; s[4] = s[3] + t1;
    s[3] = s[2]; s[2] = s[1]; s[1] = s[0]; s[0] = t1 + t2;
}

// -----------------------------------------------------------------------------
// MOD A: Synthesis #1 — Parity-Decoupled Weyl-gamma A4.5 Injector (beta_msg = 0)
// -----------------------------------------------------------------------------
__kernel void a45_weyl_injector(
    __global const uint* base_Ssplit, // 8 uint: (a^c)[31]==0 pinned by SAT
    const uint w0_base,
    const uint w1_fix,
    const uint w3_fix,
    const uint b2,                    // W[t_split+2] - sigma1(W[t_split])
    const uint b4,                    // W[t_split+4] - sigma1(W[t_split+2])
    const uint t_split,
    const uint target_sig,            // sub_3 & 0x02100040u
    const uint target_ch,             // c_b << 31
    const uint base_offset,
    const uint iters,
    __global uint* hit_count,
    __global uint* hit_gammas,
    const uint max_hits,
    __global uint* surv_count
) {
    const uint gid   = get_global_id(0);
    const uint lid   = get_local_id(0);
    const uint gsize = get_global_size(0);

    // 10 KB LDS compression buffer (Wave32 ~50% survival -> full capacity)
    __local uint l_count;
    __local uint l_st[256 * 8];
    __local uint l_g0[256];
    __local uint l_gam[256];

    uint s0[8];
    for (uint j = 0u; j < 8u; ++j) s0[j] = base_Ssplit[j];

    const uint k0 = K_SHA256[t_split + 0u];
    const uint k1w1 = K_SHA256[t_split + 1u] + w1_fix;
    const uint k2 = K_SHA256[t_split + 2u];
    const uint k3w3 = K_SHA256[t_split + 3u] + w3_fix;
    const uint k4 = K_SHA256[t_split + 4u];

    for (uint it = 0u; it < iters; ++it) {
        if (lid == 0u) l_count = 0u;
        barrier(CLK_LOCAL_MEM_FENCE);

        uint idx   = base_offset + it * gsize + gid;
        uint gamma = idx * 0x9E3779B9u;
        uint g0    = w0_base + gamma;

        uint st[8];
        for (uint j = 0u; j < 8u; ++j) st[j] = s0[j];

        // Round t_split (r=0): (a^c)[31]==0 guaranteed
        sha256_step(st, k0 + g0);

        // Round t_split+1 (Maj C, ~50% early exit)
        if (((st[0] ^ st[1]) & 0x80000000u) == 0u) {
            sha256_step(st, k1w1);
            uint pos = atomic_inc(&l_count);
            uint b8 = pos * 8u;
            for (uint j = 0u; j < 8u; ++j) l_st[b8 + j] = st[j];
            l_g0[pos]  = g0;
            l_gam[pos] = gamma;
        }

        barrier(CLK_LOCAL_MEM_FENCE);

        uint n_surv = l_count;
        if (lid == 0u && n_surv > 0u) atomic_add(surv_count, n_surv);

        if (lid < n_surv) {
            uint st2[8];
            uint b8 = lid * 8u;
            for (uint j = 0u; j < 8u; ++j) st2[j] = l_st[b8 + j];
            uint g0_s  = l_g0[lid];
            uint gam_s = l_gam[lid];

            // Round t_split+2 (D -> E, p=1 deterministic)
            uint g2 = sigma1(g0_s) + b2;
            sha256_step(st2, k2 + g2);

            // Round t_split+3 (Sigma1 + Ch, p = 2^-4)
            if (((SIGMA1(st2[4]) & 0x02100040u) == target_sig) &&
                (((st2[5] ^ st2[6]) & 0x80000000u) == target_ch)) {
                sha256_step(st2, k3w3);

                // Round t_split+4 (Ch F, e31 == 0, p = 2^-1)
                if ((st2[4] & 0x80000000u) == 0u) {
                    uint g4 = sigma1(g2) + b4;
                    sha256_step(st2, k4 + g4);

                    // Round t_split+5 (Ch G, e31 == 1, p = 2^-1) -> 7th round deterministic!
                    if ((st2[4] & 0x80000000u) != 0u) {
                        uint slot = atomic_inc(hit_count);
                        if (slot < max_hits) hit_gammas[slot] = gam_s;
                    }
                }
            }
        }

        barrier(CLK_LOCAL_MEM_FENCE);
    }
}

// -----------------------------------------------------------------------------
// MOD B: Synthesis #2 — K_f(S) Base-XOR + Mod-Add Hybrid LDS Tail Kernel
// -----------------------------------------------------------------------------
__kernel void a45_kf_subspace_tail(
    __global const uint* base_SkL,
    __global const uint* base_Ssplit,
    __global const uint* base_W,
    __global const uint* nb_word,     // 32 uint: word index
    __global const uint* nb_mask,     // 32 uint: XOR basis vector or Mod-Add mask
    __global const uint* nb_is_xor,   // 32 uint: 1 = K_f(S) XOR, 0 = Mod-Add
    const uint nb_count,
    const uint kL,
    const uint t_split,
    const uint run_bridge,
    const uint target_sig,
    const uint target_ch,
    const uint base_offset,
    const uint total_limit,
    const uint iters,
    __global uint* hit_count,
    __global uint* hit_masks,
    const uint max_hits,
    __global uint* surv_count
) {
    const uint gid   = get_global_id(0);
    const uint lid   = get_local_id(0);
    const uint gsize = get_global_size(0);

    __local uint l_count;
    __local uint l_st[256 * 8];
    __local uint l_wt[256 * 3];
    __local uint l_mask[256];

    uint bw[16];
    for (uint i = 0u; i < 16u; ++i) bw[i] = base_W[i];

    uint nw[32], nm[32], nx[32];
    for (uint k = 0u; k < nb_count; ++k) {
        nw[k] = nb_word[k];
        nm[k] = nb_mask[k];
        nx[k] = nb_is_xor[k];
    }

    uint s_init[8];
    for (uint j = 0u; j < 8u; ++j) {
        s_init[j] = (run_bridge != 0u) ? base_SkL[j] : base_Ssplit[j];
    }

    const uint w_max = t_split + 5u;

    for (uint it = 0u; it < iters; ++it) {
        if (lid == 0u) l_count = 0u;
        barrier(CLK_LOCAL_MEM_FENCE);

        uint idx = base_offset + it * gsize + gid;
        if (idx < total_limit) {
            uint mask = (nb_count == 32u) ? (idx * 0x9E3779B9u ^ (idx >> 16u)) : idx;

            uint W[32];
            for (uint i = 0u; i < 16u; ++i) W[i] = bw[i];
            for (uint k = 0u; k < nb_count; ++k) {
                if ((mask >> k) & 1u) {
                    if (nx[k] != 0u) W[nw[k]] ^= nm[k];
                    else             W[nw[k]] += nm[k];
                }
            }
            for (uint t = 16u; t < w_max; ++t) {
                W[t] = sigma1(W[t - 2u]) + W[t - 7u] + sigma0(W[t - 15u]) + W[t - 16u];
            }

            uint st[8];
            for (uint j = 0u; j < 8u; ++j) st[j] = s_init[j];
            if (run_bridge != 0u) {
                for (uint t = kL; t < t_split; ++t) sha256_step(st, K_SHA256[t] + W[t]);
            }

            if (((st[0] ^ st[2]) & 0x80000000u) == 0u) {
                sha256_step(st, K_SHA256[t_split] + W[t_split]);
                if (((st[0] ^ st[1]) & 0x80000000u) == 0u) {
                    sha256_step(st, K_SHA256[t_split + 1u] + W[t_split + 1u]);
                    uint pos = atomic_inc(&l_count);
                    uint b8 = pos * 8u;
                    for (uint j = 0u; j < 8u; ++j) l_st[b8 + j] = st[j];
                    uint b3 = pos * 3u;
                    l_wt[b3 + 0u] = W[t_split + 2u];
                    l_wt[b3 + 1u] = W[t_split + 3u];
                    l_wt[b3 + 2u] = W[t_split + 4u];
                    l_mask[pos]   = mask;
                }
            }
        }

        barrier(CLK_LOCAL_MEM_FENCE);

        uint n_surv = l_count;
        if (lid == 0u && n_surv > 0u) atomic_add(surv_count, n_surv);

        if (lid < n_surv) {
            uint st[8];
            uint b8 = lid * 8u;
            for (uint j = 0u; j < 8u; ++j) st[j] = l_st[b8 + j];
            uint b3 = lid * 3u;
            uint wt2 = l_wt[b3 + 0u], wt3 = l_wt[b3 + 1u], wt4 = l_wt[b3 + 2u];
            uint smask = l_mask[lid];

            sha256_step(st, K_SHA256[t_split + 2u] + wt2);
            if (((SIGMA1(st[4]) & 0x02100040u) == target_sig) &&
                (((st[5] ^ st[6]) & 0x80000000u) == target_ch)) {
                sha256_step(st, K_SHA256[t_split + 3u] + wt3);
                if ((st[4] & 0x80000000u) == 0u) {
                    sha256_step(st, K_SHA256[t_split + 4u] + wt4);
                    if ((st[4] & 0x80000000u) != 0u) {
                        uint slot = atomic_inc(hit_count);
                        if (slot < max_hits) hit_masks[slot] = smask;
                    }
                }
            }
        }

        barrier(CLK_LOCAL_MEM_FENCE);
    }
}
