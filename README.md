# Shadow-NAF

**Formally verified (Lean 4) signed-bit algebra and hybrid CPU/GPU (CaDiCaL IPASIR-UP + OpenCL `gfx1201`) SHA-256 Semi-Free-Start (SFS) collision engine. Verified 24–26 round SFS collisions at 20–22+ B pairs/s.**

[![License: AGPL v3](https://img.shields.io/badge/License-AGPL_v3-blue.svg)](https://www.gnu.org/licenses/agpl-3.0)
[![Lean 4](https://img.shields.io/badge/Lean_4-0_sorry_%7C_0_sorryAx-brightgreen.svg)](#formal-verification-lean-4)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24816535.svg)](https://doi.org/10.5281/zenodo.24816535)

---

## Overview

**Shadow-NAF (v2.1 / Engine v4.2)** is a formally verified algebraic framework and end-to-end hybrid cryptanalysis pipeline targeting Semi-Free-Start (SFS) collisions ($IV = IV'$, $M \ne M'$, $H(IV, M) = H(IV, M')$) on step-reduced FIPS 180-4 SHA-256.

By modeling the interaction between $\bmod\; 2^{32}$ modular addition and $\mathbb{F}_2^{32}$ linear diffusion layers ($\Sigma_0, \Sigma_1, \sigma_0, \sigma_1$) in signed-bit (NAF) algebra, Shadow-NAF couples machine-checked mathematical reductions (17 Lean 4 theory modules + `Audit.lean` with `0 sorry` and `0 sorryAx`) with a three-layer C++17 / OpenCL solver stack:

1. **Layer 1 — Signed-Bit Algebraic Propagation & Reduction (`host/sbit_core.hpp`)**
   4-state signed-bit propagation (`SWord`), $O(1)$ linear inverses (`A4Inverse`) with $32 \times 32$ $\mathbb{F}_2$ RREF, `XorDiffLaw` carry-pinning identities, Theorem 34c tail XOR reductions, Semi-Bijective $U_t$ message-schedule elimination ($+2$ rounds into the active region, sharp at $k_L = R - 17$ for $R \le 24$), and the A4.5 Backward Mirror Lock (Synthesis #4, $2^{28}\times$ state-space reduction at $t_{\text{end}}-7$).
2. **Layer 2 — CDCL(T) / IPASIR-UP Bridge Solver (`host/sfs_trail.cpp`, `host/shadow_naf_prop.hpp`, `host/sfs_hybrid.cpp`)**
   - **Phase 1 (`sfs_trail`):** Exact signed-bit differential trail solver powered by CaDiCaL 3.1.0 `ExternalPropagator` (`ShadowNAFPropagator`). Implements Active-Affine Collapse tables, a level-ordered MSB $\mathbb{F}_2$-Farkas basis (`IncF2Basis`) with XOR pivot cancellation and $O(\Delta)$ zero-re-elimination backtracking, and exact $\bmod\; 2^{32}$ signed difference injection. Production default uses **Pure UNIFIED XOR-Farkas (`shadow_scope=2`)**, avoiding the ~283-literal leaf thrashing observed under unbounded Full-Adder CPL cascades; an optional **MAJ/CH-guarded CPL mode (`shadow_scope=3`, $\le 32$ literals)** is also provided.
   - **Phase 2 (`sfs_hybrid` v4.2):** Concrete $(IV, M, M')$ bridge solver using Lean CNF, bijective/semi-bijective $U_t$ elimination, and deterministic backward reconstruction. Under `anchor=4`, the final 7 compression rounds are completely removed from the SAT graph.
3. **Layer 3 — `gfx1201` OpenCL 7-Round A4.5 Tail Engine (`host/sfs_gpu_tail.hpp`, `kernels/a45_weyl_v21.cl`)**
   - **Mode A (Synthesis #1 — Parity-Decoupled Weyl-$\gamma$ Injector):** When $0 \le j^* \le \min(8, k_L - 1)$ and $k_R \le 1$, triangular prefix compensation decouples even/odd tail offsets so every $\gamma \in \mathbb{Z}_{2^{32}}$ preserves all 7 tail message differences with probability $1.000$ ($\beta_{\text{msg}} = 0$, $D_{i,j} = 0$, $\eta = 1.000$). A single SAT bridge yields **$2^{25}$ distinct full $R$-round SFS collisions** at an expected GPU cost of **2.047 single-copy rounds per candidate pair** (Wave32 + LDS compaction, ~20–22.6 B pairs/s).
   - **Mode B (Synthesis #2 — $\mathcal{K}_f(S)$ Subspace Engine):** For non-decoupled tails, computes 20- to 29-dimensional exact $\mathbb{F}_2$-neutral bases $\mathcal{K}_f(S)$ combined with `Mod-Add` neutral bits, second-order degradation filtering ($D_{i,j}$), and Jacobian tail rank checks ($r_{\text{tail}}$).

---

## Verified Experimental Results (24–26 Rounds)

All runs below were executed on a **24-core CPU (CaDiCaL 3.1.0 portfolio)** paired with an **AMD RDNA 4 (`gfx1201`) OpenCL GPU** using `anchor=4`, `shadow_scope=2` (Pure UNIFIED XOR-Farkas), and Mode A Weyl-$\gamma$ tail injection. Every reported configuration passed **4096 / 4096 independent CPU FIPS 180-4 SHA-256 verifications** (`DM_HW = 0/256`, `IV == IV'`, `M != M'`, `CEGARRed = 0`).

| Configuration $(R, k_L, k_R)$ | Bridge Rounds | $j^*$ | Phase 1 (`sfs_trail`, $K=85$) | Phase 2 (`sfs_hybrid`) | GPU Mode A (`gfx1201`) | Full Collisions Found (16.78M $\gamma$) | CPU FIPS 180-4 |
| :--- | :---: | :---: | :--- | :---: | :--- | :---: | :---: |
| **`24 (9, 0)`** | 8 (`t=9..16`) | 1 | `16.28 s` (`StateHW=80`, `MsgHW=52`, `AvgLit=9.1`) | `252.7 ms` | `0.81 ms` (`20.83 B/s`) | `130,563` | **4096 / 4096** |
| **`25 (10, 0)`** | 8 (`t=10..17`) | 2 | `31.62 s` (`StateHW=80`, `MsgHW=64`, `AvgLit=10.4`) | `603.3 ms` | `0.74 ms` (`22.60 B/s`) | `130,978` | **4096 / 4096** |
| **`26 (11, 0)`** | 8 (`t=11..18`) | 3 | `34.61 s` (`StateHW=85`, `MsgHW=71`, `AvgLit=10.5`) | `503.3 ms` | `0.76 ms` (`22.20 B/s`) | `131,197` | **4096 / 4096** |

### Sample Verified Collision Witnesses (`DM_HW = 0/256`)

<details>
<summary>Click to expand verified 24-, 25-, and 26-round SFS collision digests &amp; parameters</summary>

#### 24-Round SFS Collision (`24 9 0`, `gamma = 0x3A00FEFA`, $j^* = 1$)
```text
IV == IV' : 146C4D84 831FD5A4 D929AB6B 97ED6F54 85439D5F AD23799B 2B4D9D0B 972D34FC
H(IV, M)  : A71B623A 71124042 1BF14B8D DCC5AD41 E90442C0 D0CEFD36 DBBA96CC 125F88DB
H(IV, M') : A71B623A 71124042 1BF14B8D DCC5AD41 E90442C0 D0CEFD36 DBBA96CC 125F88DB
dM[9..15] : 80000000 8A17FE40 FFE05000 00000000 02100040 00000000 00F8BBC1
```

#### 25-Round SFS Collision (`25 10 0`, `gamma = 0xBB9DBD2E`, $j^* = 2$)
```text
IV == IV' : C9A80497 07D2166D 9C9DA306 B52C2814 50AAC659 FAC2A02A 9EC6D57A A0212BB6
H(IV, M)  : 1193CD74 C4EFEA39 487ED364 B69B6C59 561BD4AC 56866223 63CA763E F64EF68D
H(IV, M') : 1193CD74 C4EFEA39 487ED364 B69B6C59 561BD4AC 56866223 63CA763E F64EF68D
dM[10..15]: 80000000 5DEC3240 00205000 00000000 02100040 00000000
```

#### 26-Round SFS Collision (`26 11 0`, `gamma = 0x5C67D989`, $j^* = 3$)
```text
IV == IV' : 03C06ED5 D88D9556 971E96AD CC51041D 4A4583A2 12AE7783 94363C95 C742EEF3
H(IV, M)  : 3305EDB6 E04DE822 224B59CE FA28AFC7 A59E1B23 FC9D991F 8FBB4931 2CBFFD1E
H(IV, M') : 3305EDB6 E04DE822 224B59CE FA28AFC7 A59E1B23 FC9D991F 8FBB4931 2CBFFD1E
dM[11..15]: 80000000 86141C40 00203000 00000000 02100040
```

</details>

<details>
<summary>Click to expand live 26-round end-to-end terminal output (Phase 1 &rarr; Phase 2 &rarr; gfx1201 GPU)</summary>

```text
$ ./sfs_trail 26 11 0 2026 4 0 85 trails/sfs26_11_0.trail 2
================================================================================
[ShadowNAF Phase 1 v3: Signed-Bit + IPASIR-UP F2-Farkas] R=26 | kL=11, kR=0 | Active=[11..25] (15 rounds)
  SelfTest(Affine/Farkas/M-Cross/Ch-EqChain/LSB): PASS | ShadowProp=UNIFIED (PureFarkas) | Anchor=4 | Threads=24
[ShadowNAF Pre-Propagation] OK (0.31 ms) | Steps:345 | A4Inv:27 | GF2:0 | Mod:39
[Signed CNF] Vars:19837 | Clauses:129961 | FixedBits:1329 | Th34c:130 | StateFreeDx:145 (+5 fixed)
[ShadowNAFPropagator] ShadowVars:6683 (105 uint64/row) | Gates:11076 | ObservedSATVars:19764 | L0Eqs:2753
...
  [T07 | 34584.8 ms] SHADOW-CONSISTENT TRAIL! StateHW=85 | MsgHW=71 | sbitFixed=592 | K=85

=== [SHADOW-CONSISTENT 26-ROUND SIGNED TRAIL (v3) | Time: 34610.03 ms (First: 34584.80 ms)] ===
  Winner: T07 (K=85) | StateHW=85 | MsgHW=71 | sbitFixed=592 | FarkasConf=870940 (AvgLit:10.5) | CEGARRed=0

  Round |   ΔW[t]  (hw) |   ΔA[t]  (hw) |   ΔE[t]  (hw)
  ----+---------------+---------------+--------------
  11  | 80000000 ( 1) | 00000000 ( 0) | 00000000 ( 0)
  12  | 86141C40 (12) | 80000000 ( 1) | 80000000 ( 1)
  13  | 00203000 (10) | E8001A00 ( 7) | 88041C00 (14)
  14  | 00000000 ( 0) | FA330E00 ( 9) | 7FFA4A20 (14)
  15  | 02100040 (17) | 6003FE00 (21) | 1FFC0200 (17)
  16  | 00000000 ( 0) | 00000000 ( 0) | 00000000 ( 0)
  17  | 7FF689E0 (12) | 00000000 ( 0) | 00000000 ( 0)
  18  | 80000000 ( 1) | 80000000 ( 1) | 00000000 ( 0)
  19  | 00000000 ( 0) | 00000000 ( 0) | 00000000 ( 0)

$ ./sfs_hybrid trails/sfs26_11_0.trail 0 2026 1
[Trail Loaded] trails/sfs26_11_0.trail | relax=0
================================================================================
[ShadowNAF Hybrid v4.2] R=26 | kL=11, kR=0 | Active=[11..25] (15 rounds) | Anchor=4 | Threads=24 | MaxHW=UNLIMITED
[v4.2 SemiBijective] LeanCNF=ON | U_comp=9 (Decoupled:6) | Thm32=OFF | Thm33=OFF | EliminatedW=[0..8] | PrefixSAT:2/11 | Sink:0
[Layer 1: ShadowNAF] Propagation: OK (0.27 ms) | Steps:269 | A4Inv:22 | GF2:2 | Mod:51
[Layer 2: CNF+Portfolio] BaseVars:9575 | BaseClauses:66172 | Shared:3193 | Th34c:93 | XorDiff:61
[Layer 2: CaDiCaL Portfolio] SOLVED (SAT)! Time: 503.25 ms | Winner: T04 (sat, K=inf, seed=42054) | StateHW=85 | TotalLearned=139891

[Bridge Verified] t=11..18 (8 rounds) -> dB[19]=2^31 exact, handing off last 7 rounds to gfx1201 A4.5 tail!

[Module 3 Mod A: Synthesis #1 Weyl-gamma Parity-Decoupled Injector]
  R=26 | kL=11 | t_split=19 -> t_end=25 | j*=3 (beta_msg=0, D_ij=0, eta=1.000)
[GPU gfx1201 | Mod A Weyl-gamma LDS] 0.76 ms | Tried: 16.78M | 1-bit Survived: 8388605 (50.0%) | Full Hits: 131197 | Rate: 22.20 B pairs/s

=== [CPU INDEPENDENT FIPS 180-4 VERIFICATION: 26-ROUND WEYL-GAMMA SFS COLLISION! | DM_HW=0/256] ===
  gamma    : 5C67D989 (j*=3)
  IV == IV': 03C06ED5 D88D9556 971E96AD CC51041D 4A4583A2 12AE7783 94363C95 C742EEF3
  H(IV,M)  : 3305EDB6 E04DE822 224B59CE FA28AFC7 A59E1B23 FC9D991F 8FBB4931 2CBFFD1E
  H(IV,M') : 3305EDB6 E04DE822 224B59CE FA28AFC7 A59E1B23 FC9D991F 8FBB4931 2CBFFD1E
  dM[0..15]:
    00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000
    00000000 00000000 00000000 80000000 86141C40 00203000 00000000 02100040
  [Verification Summary] 4096 / 4096 Weyl-gamma hits passed independent CPU FIPS 180-4 (26-round DM_HW=0/256)
```

</details>

---

## Quick Start & Reproducibility

### Prerequisites
- Linux x86-64 with `g++` (C++17 support), `make`, and `curl`
- OpenCL headers & ICD loader (`ocl-icd-opencl-dev`, `opencl-headers`) + an OpenCL-capable GPU (benchmarked on AMD ROCm / `gfx1201`)
- [Lean 4 / elan](https://github.com/leanprover/elan) *(only required to rebuild formal proofs)*

### 1. Fetch CaDiCaL 3.1.0 & Build
```bash
bash scripts/setup_cadical.sh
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

## CLI Usage & Parameters

### Phase 1: Signed Differential Trail Solver (`./sfs_trail`)
```bash
./sfs_trail <R> <kL> <kR> [seed] [anchor] [threads] [max_hw] [out_file] [shadow_scope] [hw_cap] [msg_hw_cap]
```

| Positional Arg | Default | Values / Description |
| :--- | :---: | :--- |
| `R` | `20` | Total SHA-256 rounds (`16..32`). |
| `kL`, `kR` | `4`, `4` | Zero-difference prefix length (`0..11`) and suffix length (`kL + kR < R - 8`). |
| `seed` | `2026` | Base PRNG seed for the multi-threaded CaDiCaL portfolio. |
| `anchor` | `0` | Tail anchor mode: `0` = standard A4.5, `1` = relaxed, `2` = tight A4.5, **`4` = Synthesis #1 7-round tail split** (required for Mode A Weyl-$\gamma$). |
| `threads` | `0` | Worker threads (`0` = auto-detect hardware concurrency). |
| `max_hw` | `-1` | State Hamming weight target: `-1` = portfolio ladder, `0` = unlimited, `K > 0` = fixed cap (e.g., `85`). |
| `out_file` | `""` | Output `.trail` path (omitted = print only). |
| `shadow_scope` | `2` | IPASIR-UP propagator mode: `0` = off, `1` = A/E only, **`2` = Pure UNIFIED XOR-Farkas (default)**, `3` = MAJ/CH-guarded CPL ($\le 32$ lits). |
| `hw_cap`, `msg_hw_cap` | `84`, `0` | Optional cardinality ceilings for state / message differential weight (`0` = disabled). |

### Phase 2 + Layer 3: Concrete Bridge & GPU Tail Engine (`./sfs_hybrid`)

**Mode 1 — Guided Trail Mode (from Phase 1 `.trail` file):**
```bash
./sfs_hybrid <file.trail> [relax] [seed] [run_gpu] [threads]
```

**Mode 2 — Standalone Semi-Bijective v4.2 Mode (direct bridge solve):**
```bash
./sfs_hybrid <R> <kL> <kR> [seed] [run_gpu] [anchor] [threads] [max_hw] [sb3_mode]
```

| Parameter | Default | Values / Description |
| :--- | :---: | :--- |
| `relax` *(Mode 1)* | `0` | Trail constraint relaxation: `0` = exact signed trail, `1` = modular $\Delta$ only, `2` = exact state only, `3` = modular state only. |
| `run_gpu` | `1` | `1` = run OpenCL Layer 3 engine (Mode A Weyl-$\gamma$ if `anchor=4`, neutral-bit extension otherwise), `0` = CPU bridge only. |
| `anchor` *(Mode 2)* | `2` | `0` / `1` / `2` = full-round bridge, `4` = 7-round A4.5 tail split (`t_end - 6 >= kL + 4`). |
| `sb3_mode` *(Mode 2)* | `0` | Semi-bijective elimination mode: `0` = Theorem 3.2 only, `1` = Corollary 3A, `2` = Corollary 3B, `3` = Corollary 3C. |

*(Running `./sfs_hybrid` with no arguments executes a self-contained 18-round SFS collision + GPU neutral-bit near-collision extension up to 26 rounds.)*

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
│   └── hybrid_neutral.cl        # Near-collision extension kernel (anchor != 4)
├── lean/
│   ├── lean-toolchain           # Pinned Lean 4 toolchain version
│   ├── lakefile.toml            # Lake build configuration
│   ├── lake-manifest.json       # Pinned dependency manifest
│   ├── ShadowNAF.lean           # Root module (imports all 17 theory modules)
│   └── ShadowNAF/
│       ├── XorDiffLaw.lean      # Core signed-bit / XOR-difference reachability law
│       ├── Core.lean            # Core SHA-256 bit-vector definitions
│       ├── Trichotomy.lean      # Signed-bit trichotomy & carry invariants
│       ├── Theorem34c.lean      # Tail 2-input XOR reductions for sigma0/sigma1
│       ├── Ladder.lean          # Carry-ladder propagation identities
│       ├── Theorem7_29.lean     # Rank bounds & differential image theorems
│       ├── B4Rank.lean          # Linear rank bounds for message schedule operators
│       ├── Chains.lean          # Multi-step q1-chain invariants
│       ├── Fermat.lean          # Modular residue & wrap-around analysis
│       ├── A4Inverse.lean       # Exact inverses of Sigma0/Sigma1/sigma0/sigma1 & A4.5 mirror
│       ├── Supplements.lean     # Auxiliary bit-vector & algebraic lemmas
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
├── Makefile                     # Builds sfs_trail and sfs_hybrid
├── .gitignore
├── README.md
└── LICENSE                      # GNU AGPLv3
```

---

## Formal Verification (Lean 4)

All 17 theory modules covering v1–v3.1 foundations, Tracks 1–5, and Syntheses #1–#4 build cleanly (`39/39` Lake jobs) and pass `Audit.lean` with **zero `sorry` and zero `sorryAx`** dependencies:

```bash
cd lean
lake build
lake env lean ShadowNAF/Audit.lean
```

| Core v2.1 Module | Scope | Highlighted Machine-Checked Theorems |
| :--- | :--- | :--- |
| `CrossGate.lean` | Track 1 | `maj_2round_closed_form_exact`, `ch_3round_closed_form_exact` (484/484), `active_affine_collapse_{maj,ch,fa}` |
| `LowNAF.lean` | Track 2 | `runCount_le_signed_weight`, `xor_diff_pinning_iff`, `Q_sigma1_carry_run_collapse_exact`, `no_weight1_Q_*_cancel` |
| `SemiBijective.lean` | Track 3 | `sparse_sigma0_mod_diff`, `prefix_boundary_sparse_iff`, `state_absorbed_sigma0_inv_semibijection`, `sharpness_f_kL_breaks_absorption` |
| `ProbTail.lean` | Track 4 | `{maj,ch,xor3,fa}_exact_prob_law`, `a45_7round_tail_path_iff`, `a45_msg_sigma1_budget_exact`, `mod_add_nb_preserves_diff` |
| `CDCLT.lean` | Track 5 | `farkas_conflict_sound`, `farkas_unit_prop_sound`, `incBasis_conflict_complete`, `incBasis_backtrack_exact` |
| `ParityInjector.lean` | Syntheses #1–#4 | `parity_decoupled_7round_tail`, `fixed_diff_kernel_exact_dims`, `{maj,ch}_cpl_exact_10_and_zero_2eq`, `a45_backward_mirror_iff` |

---

## Scaling Limits & Ongoing Work (27–28+ Rounds)

- **Algebraic Schedule Boundaries:** Under the fixed single target $\Delta W^* = \texttt{0x02100040}$, `27 (12, 0)` hits a message-schedule collision on $W_{14}$, and `28 (11, 0)` reduces to an algebraic UNSAT via a 6-step zero-chain proving $\Delta W_{24} = 0 \ne \texttt{0x02100040}$ (detected in `0.28 ms` by Layer 1 `sbit_core`).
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
  url          = {[https://doi.org/10.5281/zenodo.24816535](https://doi.org/10.5281/zenodo.24816535)}
}
```

---

## License

- **Source Code (`host/`, `kernels/`, `lean/`, `scripts/`, `Makefile`):** Licensed under the **GNU Affero General Public License v3.0 or later (`AGPL-3.0-or-later`)**. See [LICENSE](LICENSE) for full terms. Any derivative work or network service incorporating this code must disclose complete corresponding source code under AGPLv3. For commercial or proprietary dual-licensing inquiries, contact the author via [netacoding.com](https://netacoding.com).
- **Preprint (Zenodo):** Licensed under **Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC BY-NC-SA 4.0`)**.
- **Third-Party Dependency:** CaDiCaL 3.1.0 is fetched externally via `scripts/setup_cadical.sh` and remains under its original MIT License.

---

**Author:** Erenay Ozkan (`JM00NJ` / `Vesqer`) — Independent Security Researcher | [netacoding.com](https://netacoding.com) | [github.com/JM00NJ](https://github.com/JM00NJ)
