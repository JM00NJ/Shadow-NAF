# Shadow-NAF

**Formally verified (Lean 4) signed-bit algebra and hybrid CPU/GPU (CaDiCaL IPASIR-UP + OpenCL `gfx1201`) SHA-256 Semi-Free-Start (SFS) collision engine. Verified 24–26 round SFS collisions at 20+ B pairs/s.**

[![License: AGPL v3](https://img.shields.io/badge/License-AGPL_v3-blue.svg)](https://www.gnu.org/licenses/agpl-3.0)
[![Lean 4](https://img.shields.io/badge/Lean_4-0_sorry_%7C_0_sorryAx-brightgreen.svg)](#formal-verification-lean-4)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24816535.svg)](https://doi.org/10.5281/zenodo.24816535)

---

## Overview

**Shadow-NAF (v2.1 / Engine v4.2)** is a formally verified algebraic framework and end-to-end hybrid cryptanalysis pipeline targeting Semi-Free-Start (SFS) collisions ($IV = IV'$, $M \ne M'$, $H(IV, M) = H(IV, M')$) on step-reduced FIPS 180-4 SHA-256.

By modeling the interaction between $\bmod\; 2^{32}$ modular addition and $\mathbb{F}_2^{32}$ linear diffusion layers ($\Sigma_0, \Sigma_1, \sigma_0, \sigma_1$) in signed-bit (NAF) algebra, Shadow-NAF couples machine-checked mathematical reductions (six Lean 4 modules with `0 sorry` and `0 sorryAx`) with a three-layer C++20 / OpenCL solver stack:

1. **Layer 1 — Signed-Bit Algebraic Propagation & Reduction (`host/sbit_core.hpp`)**
   4-state signed-bit propagation (`SWord`), $O(1)$ linear inverses (`A4Inverse`) with $32 \times 32$ $\mathbb{F}_2$ RREF, `XorDiffLaw` carry-pinning identities, Theorem 34c tail XOR reductions, Semi-Bijective $U_t$ message-schedule elimination ($+2$ rounds into the active region, sharp at $k_L = R - 17$ for $R \le 24$), and the A4.5 Backward Mirror Lock (Synthesis #4, $2^{28}\times$ state-space reduction at $t_{\text{end}}-7$).
2. **Layer 2 — CDCL(T) / IPASIR-UP Bridge Solver (`host/sfs_trail.cpp`, `host/shadow_naf_prop.hpp`, `host/sfs_hybrid.cpp`)**
   - **Phase 1 (`sfs_trail`):** Exact signed-bit differential trail solver powered by CaDiCaL 3.1.0 `ExternalPropagator` (`ShadowNAFPropagator`). Implements Active-Affine Collapse tables, a level-ordered MSB $\mathbb{F}_2$-Farkas basis (`IncF2Basis`) with XOR pivot cancellation and $O(\Delta)$ zero-re-elimination backtracking, and exact $\bmod\; 2^{32}$ signed difference injection. Production default uses **Pure UNIFIED XOR-Farkas (`shadow_scope=2`)**, avoiding the ~283-literal leaf thrashing observed under unbounded Full-Adder CPL cascades; an optional **MAJ/CH-guarded CPL mode (`shadow_scope=3`, $\le 32$ literals)** is also provided.
   - **Phase 2 (`sfs_hybrid` v4.2):** Concrete $(IV, M, M')$ bridge solver using Lean CNF, bijective/semi-bijective $U_t$ elimination, and deterministic backward reconstruction. Under `anchor=4`, the final 7 compression rounds are completely removed from the SAT graph.
3. **Layer 3 — `gfx1201` OpenCL 7-Round A4.5 Tail Engine (`host/sfs_gpu_tail.hpp`, `kernels/a45_weyl_v21.cl`)**
   - **Mode A (Synthesis #1 — Parity-Decoupled Weyl-$\gamma$ Injector):** When $0 \le j^* \le \min(8, k_L - 1)$ and $k_R \le 1$, triangular prefix compensation decouples even/odd tail offsets so every $\gamma \in \mathbb{Z}_{2^{32}}$ preserves all 7 tail message differences with probability $1.000$ ($\beta_{\text{msg}} = 0$, $D_{i,j} = 0$, $\eta = 1.000$). A single SAT bridge yields **$2^{25}$ distinct full $R$-round SFS collisions** at an expected GPU cost of **2.047 single-copy rounds per candidate pair** (Wave32 + LDS compaction, ~20–21.6 B pairs/s).
   - **Mode B (Synthesis #2 — $\mathcal{K}_f(S)$ Subspace Engine):** For non-decoupled tails, computes 20- to 29-dimensional exact $\mathbb{F}_2$-neutral bases $\mathcal{K}_f(S)$ combined with `Mod-Add` neutral bits, second-order degradation filtering ($D_{i,j}$), and Jacobian tail rank checks ($r_{\text{tail}}$).

---

## Verified Experimental Results (24–26 Rounds)

All runs below were executed on a **24-core CPU (CaDiCaL 3.1.0 portfolio)** paired with an **AMD RDNA 4 (`gfx1201`) OpenCL GPU** using `anchor=4`, `shadow_scope=2` (Pure UNIFIED XOR-Farkas), and Mode A Weyl-$\gamma$ tail injection. Every reported configuration passed **4096 / 4096 independent CPU FIPS 180-4 SHA-256 verifications** (`DM_HW = 0/256`, `IV == IV'`, `M != M'`, `CEGARRed = 0`).

| Configuration $(R, k_L, k_R)$ | Bridge Rounds | $j^*$ | Phase 1 (`sfs_trail`, $K=85$) | Phase 2 (`sfs_hybrid`) | GPU Mode A (`gfx1201`) | Full Collisions Found (16.78M $\gamma$) | CPU FIPS 180-4 |
| :--- | :---: | :---: | :--- | :---: | :--- | :---: | :---: |
| **`24 (9, 0)`** | 8 (`t=9..16`) | 1 | `16.73 s` (`StateHW=80`, `MsgHW=52`, `AvgLit=9.2`) | `252.6 ms` | `0.79 ms` (`21.31 B/s`) | `130,563` | **4096 / 4096** |
| **`25 (10, 0)`** | 8 (`t=10..17`) | 2 | `31.10 s` (`StateHW=80`, `MsgHW=64`, `AvgLit=10.4`) | `603.9 ms` | `0.78 ms` (`21.57 B/s`) | `130,978` | **4096 / 4096** |
| **`26 (11, 0)`** | 8 (`t=11..18`) | 3 | `34.73 s` (`StateHW=85`, `MsgHW=71`, `AvgLit=10.4`) | `504.5 ms` | `0.82 ms` (`20.42 B/s`) | `131,197` | **4096 / 4096** |

### Sample Verified Collision Witnesses (`DM_HW = 0/256`)

<details>
<summary>Click to expand verified 24-, 25-, and 26-round SFS collision digests &amp; parameters</summary>

#### 24-Round SFS Collision (`24 9 0`, `gamma = 0xF5C7CC8D`, $j^* = 1$)
```text
IV == IV' : 9D26BD02 6361B06C 1B7A5AD6 A9EF1852 B3B50702 E047995A A178C0F8 FC373B1F
H(IV, M)  : 652B5083 546108F2 D998235C 62634429 CF114E95 EB68D01A 5BA0A9FA 26F506B8
H(IV, M') : 652B5083 546108F2 D998235C 62634429 CF114E95 EB68D01A 5BA0A9FA 26F506B8
dM[9..15] : 80000000 8A17FE40 FFE05000 00000000 02100040 00000000 00F8BBC1
```

#### 25-Round SFS Collision (`25 10 0`, `gamma = 0xBB9DBD2E`, $j^* = 2$)
```text
IV == IV' : C9A80497 07D2166D 9C9DA306 B52C2814 50AAC659 FAC2A02A 9EC6D57A A0212BB6
H(IV, M)  : 1193CD74 C4EFEA39 487ED364 B69B6C59 561BD4AC 56866223 63CA763E F64EF68D
H(IV, M') : 1193CD74 C4EFEA39 487ED364 B69B6C59 561BD4AC 56866223 63CA763E F64EF68D
dM[10..15]: 80000000 5DEC3240 00205000 00000000 02100040 00000000
```

#### 26-Round SFS Collision (`26 11 0`, `gamma = 0x35898DE9`, $j^* = 3$)
```text
IV == IV' : 03C06ED5 D88D9556 971E96AD CC51041D 7123CF42 2AC308EF AFCA2194 3404F54B
H(IV, M)  : 2B0BD31F 5C4FFCD1 EAD291C6 6F3561D6 C59427C3 008E36AC 749226E5 5A40ADA3
H(IV, M') : 2B0BD31F 5C4FFCD1 EAD291C6 6F3561D6 C59427C3 008E36AC 749226E5 5A40ADA3
dM[11..15]: 80000000 86141C40 00203000 00000000 02100040
```

</details>

---

## Repository Structure

```text
Shadow-NAF/
├── host/
│   ├── sbit_core.hpp            # Layer 1: Signed-bit algebra, A4Inverse, XorDiffLaw, F2 RREF
│   ├── shadow_naf_prop.hpp      # Layer 2: CaDiCaL 3.1.0 IPASIR-UP F2-Farkas + guarded CPL
│   ├── sfs_trail.cpp            # Phase 1: Signed differential trail solver
│   ├── sfs_hybrid.cpp           # Phase 2: Concrete bridge solver (v4.2) & FIPS 180-4 verifier
│   └── sfs_gpu_tail.hpp         # Layer 3 host: Mode A (Weyl-gamma) & Mode B (K_f(S)) driver
├── kernels/
│   ├── a45_weyl_v21.cl          # OpenCL Wave32 + LDS kernels (a45_weyl_injector, a45_kf_subspace_tail)
│   └── hybrid_neutral.cl        # Optional near-collision extension kernel (anchor != 4)
├── lean/
│   ├── lean-toolchain           # Pinned Lean 4 toolchain version
│   ├── lakefile.lean            # Lake build configuration
│   ├── ShadowNAF.lean           # Root module
│   └── ShadowNAF/
│       ├── CrossGate.lean       # Track 1: M-Cross, Ch-EqChain (484/484), Active-Affine Collapse
│       ├── LowNAF.lean          # Track 2: Run-NAF equivalence, carry-pinning, Q_sigma kernels
│       ├── SemiBijective.lean   # Track 3: Semi-bijective U_t (+2 rounds, sharpness theorem)
│       ├── ProbTail.lean        # Track 4: Exact gate probabilities, 7-round A4.5 tail, Mod-Add NB
│       ├── CDCLT.lean           # Track 5: F2-Farkas soundness, XOR cancellation, MSB basis
│       ├── ParityInjector.lean  # Syntheses #1-#4: Weyl-gamma, K_f(S), 10+10 CPL, Mirror Lock
│       └── Audit.lean           # Zero-sorry / zero-sorryAx kernel axiom audit
├── trails/
│   ├── sfs24_9_0.trail          # Verified 24-round shadow-consistent signed trail
│   ├── sfs25_10_0.trail         # Verified 25-round shadow-consistent signed trail
│   └── sfs26_11_0.trail         # Verified 26-round shadow-consistent signed trail
├── scripts/
│   └── setup_cadical.sh         # Fetches and builds CaDiCaL 3.1.0 into third_party/cadical
├── paper/                       # Zenodo preprint PDF (ShadowNAF v2.1)
├── Makefile                     # Builds sfs_trail and sfs_hybrid
└── LICENSE                      # GNU AGPLv3
```

---

## Quick Start & Reproducibility

### Prerequisites
- Linux x86-64 with `g++` (C++20 support) and `make`
- OpenCL headers & ICD loader (`ocl-icd-opencl-dev`, `opencl-headers`) + an OpenCL-capable GPU (benchmarked on AMD ROCm / `gfx1201`)
- [Lean 4 / elan](https://github.com/leanprover/elan) *(only required to rebuild formal proofs)*

### 1. Fetch CaDiCaL 3.1.0 & Build
```bash
./scripts/setup_cadical.sh
make
```

### 2. Instant Reproduction from Included Trails (< 2 seconds total)
Verify the 24-, 25-, and 26-round SFS collisions using the pre-generated shadow-consistent trails:
```bash
./sfs_hybrid trails/sfs24_9_0.trail 0 2026 1
./sfs_hybrid trails/sfs25_10_0.trail 0 2026 1
./sfs_hybrid trails/sfs26_11_0.trail 0 2026 1
```

### 3. Full End-to-End Pipeline from Scratch (Phase 1 $\to$ Phase 2 $\to$ GPU)
```bash
# 24-round SFS collision (~17 s)
./sfs_trail 24 9 0 2026 4 0 85 trails/sfs24_9_0.trail 2
./sfs_hybrid trails/sfs24_9_0.trail 0 2026 1

# 25-round SFS collision (~32 s)
./sfs_trail 25 10 0 2026 4 0 85 trails/sfs25_10_0.trail 2
./sfs_hybrid trails/sfs25_10_0.trail 0 2026 1

# 26-round SFS collision (~35 s)
./sfs_trail 26 11 0 2026 4 0 85 trails/sfs26_11_0.trail 2
./sfs_hybrid trails/sfs26_11_0.trail 0 2026 1
```

---

## Formal Verification (Lean 4)

All algebraic theorems across Tracks 1–5 and Syntheses #1–#4 are machine-checked in Lean 4 with **zero `sorry` and zero `sorryAx`** dependencies:

```bash
cd lean
lake build
```

| Module | Scope | Highlighted Machine-Checked Theorems |
| :--- | :--- | :--- |
| `CrossGate.lean` | Track 1 | `maj_2round_closed_form_exact`, `ch_3round_closed_form_exact` (484/484), `active_affine_collapse_{maj,ch,fa}` |
| `LowNAF.lean` | Track 2 | `runCount_le_signed_weight`, `xor_diff_pinning_iff`, `Q_sigma1_carry_run_collapse_exact`, `no_weight1_Q_*_cancel` |
| `SemiBijective.lean` | Track 3 | `sparse_sigma0_mod_diff`, `prefix_boundary_sparse_iff`, `state_absorbed_sigma0_inv_semibijection`, `sharpness_f_kL_breaks_absorption` |
| `ProbTail.lean` | Track 4 | `{maj,ch,xor3,fa}_exact_prob_law`, `a45_7round_tail_path_iff`, `a45_msg_sigma1_budget_exact`, `mod_add_nb_preserves_diff` |
| `CDCLT.lean` | Track 5 | `farkas_conflict_sound`, `farkas_unit_prop_sound`, `incBasis_conflict_complete`, `incBasis_backtrack_exact` |
| `ParityInjector.lean` | Syntheses #1–#4 | `parity_decoupled_7round_tail`, `fixed_diff_kernel_exact_dims`, `{maj,ch}_cpl_exact_10_and_zero_2eq`, `a45_backward_mirror_iff` |

---

## Scaling Limits & Ongoing Work (27–28+ Rounds)

- **Algebraic Schedule Boundaries:** Under the fixed single target $\Delta W^* = \texttt{0x02100040}$, `27 (12, 0)` hits a message-schedule collision on $W_{14}$, and `28 (11, 0)` reduces to an algebraic UNSAT via a 6-step zero-chain proving $\Delta W_{24} = 0 \ne \texttt{0x02100040}$ (detected in `0.26 ms` by Layer 1 `sbit_core`).
- **Active Research Directions:** Concretizing 9–10 bridge-round trails (`27 (11, 0)`, `27 (10, 1)`, `27 (10, 0)`, `28 (10, 1)`) via relaxed Phase 2 modes (`relax >= 1`) and replacing the single fixed `DW_STAR` constant with a 4-bit parametric encoding covering all 16 valid targets in $\mathcal{T}_{\Sigma_1}^{(16)}$.

---

## Citation

If you use Shadow-NAF or its Lean 4 formalizations in academic work, please cite the Zenodo preprint:

```bibtex
@misc{ozkan2026shadownaf,
  author       = {Ozkan, Erenay},
  title        = {ShadowNAF: Formally Verified Signed-Bit Algebra and Hybrid CPU--GPU Cryptanalysis for Step-Reduced SHA-256 SFS Collisions},
  year         = {2026},
  month        = dec,
  version      = {v2.1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24816535},
  url          = {https://doi.org/10.5281/zenodo.24816535}
}
```

---

## License

- **Source Code (`host/`, `kernels/`, `lean/`, `scripts/`):** Licensed under the **GNU Affero General Public License v3.0 or later (`AGPL-3.0-or-later`)**. See [LICENSE](LICENSE) for full terms. Any derivative work or network service incorporating this code must disclose complete corresponding source code under AGPLv3. For commercial or proprietary dual-licensing inquiries, contact the author directly via [netacoding.com](https://netacoding.com).
- **Preprint & Documentation (`paper/`):** Licensed under **Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC BY-NC-SA 4.0`)**.
- **Third-Party Dependency:** CaDiCaL 3.1.0 is fetched externally via `scripts/setup_cadical.sh` and remains under its original MIT License.

---

**Author:** Erenay Ozkan (`JM00NJ` / `Vesqer`) — Independent Security Researcher | [netacoding.com](https://netacoding.com) | [github.com/JM00NJ](https://github.com/JM00NJ)
