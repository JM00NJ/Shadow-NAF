-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.ProbTail
import ShadowNAF.CDCLT

namespace ShadowNAF

/-! ### 1. Synthesis #1 — Parity-Decoupled Prefix-Compensated A4.5 Tail Injector (Track 3 × Track 4) -/

private theorem bv32_sub_cancel_add (a b c : BitVec 32) :
    b + (c - (b - a)) = a + c := by
  bv_decide

/-- **Single-Step Prefix Compensation:** When `γ` (or arbitrary `w1'`) is applied to `W_{j+1}`,
    the assignment `W_j' := W_j - (σ₀(w1') - σ₀(w1))` keeps the sum `P₂(j + 16) = σ₀(W_{j+1}) + W_j`
    bit-exact. -/
theorem prefix_comp_step_invariance (w1 w1' w0 : BitVec 32) :
    sigma0 w1' + (w0 - (sigma0 w1' - sigma0 w1)) = sigma0 w1 + w0 := by
  exact bv32_sub_cancel_add (sigma0 w1) (sigma0 w1') w0

/-- **24-Round (`k_L = 7, j* = 1`) Prefix Compensation:** The assignments `W₁' := W₁ + γ` and
    `W₀' := W₀ - (σ₀(W₁ + γ) - σ₀(W₁))` keep `W₁₆` bit-exact while shifting
    `W₁₇` by exactly `+γ`. -/
theorem prefix_comp_24r_exact (p1_16 p1_17 w0 w1 w2 gamma : BitVec 32) :
    let w1' := w1 + gamma
    let w0' := w0 - (sigma0 w1' - sigma0 w1)
    let w16  := p1_16 + sigma0 w1  + w0
    let w16' := p1_16 + sigma0 w1' + w0'
    let w17  := p1_17 + sigma0 w2  + w1
    let w17' := p1_17 + sigma0 w2  + w1'
    w16' = w16 ∧ w17' = w17 + gamma := by
  dsimp only
  constructor
  · have hstep := prefix_comp_step_invariance w1 (w1 + gamma) w0
    calc
      p1_16 + sigma0 (w1 + gamma) + (w0 - (sigma0 (w1 + gamma) - sigma0 w1))
          = p1_16 + (sigma0 (w1 + gamma) + (w0 - (sigma0 (w1 + gamma) - sigma0 w1))) := by ac_rfl
      _ = p1_16 + (sigma0 w1 + w0) := by rw [hstep]
      _ = p1_16 + sigma0 w1 + w0 := by ac_rfl
  · ac_rfl

/-- **Theorem S1 (Parity-Decoupled 7-Round A4.5 Tail Preservation — `β_msg = 0, η = 1`):**
    When `W_{t_split}` is shifted by a common `+γ` in both copies (`W_{t_split - 1 ..}` fixed):
    1. All odd relative offsets `{+1, +3 (W_{t_end - 3}), +5}` remain bit-exact.
    2. Even offsets propagate only through `σ₁` (in steps of +2); `W_{t-7}` first activates
       at round `t_end + 1`.
    3. For every `γ : BitVec 32`, all 7 tail message differences `[0, 0, 0, d*, 0, 0, 2³¹]`
       are preserved with **probability 1.000**. -/
theorem parity_decoupled_7round_tail
    -- Fixed residuals of rounds t_split .. t_split + 6 (p1_rest_r := W_{r-7} + σ₀(W_{r-15}) + W_{r-16})
    (w0 w1 w2 w3 w4 w5 w6 d_star gamma : BitVec 32)
    (b2 b3 b4 b5 b6 b3' b6' : BitVec 32)
    -- Base 7-round message expansion (copy 1 and copy 2: ΔW = [0, 0, 0, d*, 0, 0, 2³¹])
    (hw2  : w2 = sigma1 w0 + b2)
    (hw3  : w3 = sigma1 w1 + b3)
    (hw4  : w4 = sigma1 w2 + b4)
    (hw5  : w5 = sigma1 w3 + b5)
    (hw6  : w6 = sigma1 w4 + b6)
    (hw3p : w3 + d_star = sigma1 w1 + b3')
    (hw5p : w5 = sigma1 (w3 + d_star) + b5)
    (hw6p : w6 + msb32 = sigma1 w4 + b6') :
    -- Tail words for copy 1 and copy 2 after +γ injection
    let g0  := w0 + gamma
    let g1  := w1
    let g2  := sigma1 g0 + b2
    let g3  := sigma1 g1 + b3
    let g4  := sigma1 g2 + b4
    let g5  := sigma1 g3 + b5
    let g6  := sigma1 g4 + b6
    let g0' := w0 + gamma
    let g1' := w1
    let g2' := sigma1 g0' + b2
    let g3' := sigma1 g1' + b3'
    let g4' := sigma1 g2' + b4
    let g5' := sigma1 g3' + b5
    let g6' := sigma1 g4' + b6'
    -- (1) All odd offsets (+1, +3, +5) are bit-exact!
    (g1 = w1 ∧ g3 = w3 ∧ g5 = w5 ∧ g3' = w3 + d_star ∧ g5' = w5) ∧
    -- (2) All 7 tail message differences [0, 0, 0, d*, 0, 0, 2³¹] are preserved 100% for every γ!
    (g0' - g0 = 0#32 ∧ g1' - g1 = 0#32 ∧ g2' - g2 = 0#32 ∧
     g3' - g3 = d_star ∧ g4' - g4 = 0#32 ∧ g5' - g5 = 0#32 ∧
     g6' - g6 = msb32) := by
  dsimp only
  have hsub0 : ∀ x : BitVec 32, x - x = 0#32 := by bv_decide
  have hsub_add : ∀ x y : BitVec 32, (x + y) - x = y := by bv_decide
  have hg3 : sigma1 w1 + b3 = w3 := hw3.symm
  have hg3' : sigma1 w1 + b3' = w3 + d_star := hw3p.symm
  have hg5 : sigma1 (sigma1 w1 + b3) + b5 = w5 := by rw [hg3, ← hw5]
  have hg5' : sigma1 (sigma1 w1 + b3') + b5 = w5 := by rw [hg3', ← hw5p]
  have hb6diff : b6' - b6 = msb32 := by
    have h1 : (sigma1 w4 + b6') - (sigma1 w4 + b6) = (w6 + msb32) - w6 := by
      rw [← hw6, ← hw6p]
    have h2 : (sigma1 w4 + b6') - (sigma1 w4 + b6) = b6' - b6 := by bv_decide
    rw [h2, hsub_add] at h1
    exact h1
  have hg6diff :
      (sigma1 (sigma1 (sigma1 (w0 + gamma) + b2) + b4) + b6') -
      (sigma1 (sigma1 (sigma1 (w0 + gamma) + b2) + b4) + b6) = msb32 := by
    have h2 : ∀ u x y : BitVec 32, (u + x) - (u + y) = x - y := by bv_decide
    rw [h2, hb6diff]
  refine ⟨⟨rfl, hg3, hg5, hg3', hg5'⟩,
    hsub0 _, hsub0 _, hsub0 _, ?_, hsub0 _, ?_, hg6diff⟩
  · rw [hg3, hg3', hsub_add]
  · rw [hg5, hg5', hsub0]

/-! ### 2. Synthesis #2 — Fixed-Difference Neutral Subspace `K_f(S)` (Track 2 × Track 3 × Track 4) -/

/-- `K_f(S)` fixed-difference neutral subspace membership condition. -/
def inFixedDiffKernel (f : BitVec 32 → BitVec 32) (S delta : BitVec 32) : Bool :=
  ((delta &&& S &&& 0x7FFFFFFF#32) == 0#32) &&
  ((f delta &&& f S &&& 0x7FFFFFFF#32) == 0#32)

private theorem xorDiffPinning_xor_invar (W S d delta : BitVec 32)
    (hdisj : delta &&& S &&& 0x7FFFFFFF#32 = 0#32) :
    xorDiffPinning (W ^^^ delta) S d = xorDiffPinning W S d := by
  unfold xorDiffPinning; bv_decide

private theorem and_xor_zero_mask31 (a b y : BitVec 32)
    (hb : b &&& y &&& 0x7FFFFFFF#32 = 0#32) :
    (a ^^^ b) &&& (y &&& 0x7FFFFFFF#32) = a &&& (y &&& 0x7FFFFFFF#32) := by
  bv_decide

/-- **Theorem S2.1 (Carry-Break-Free XOR Neutrality):** When `(W + d) ⊕ W = S` and `δ ∧ S_{<31} = 0`,
    `(W ⊕ δ) + d = (W + d) ⊕ δ` holds with probability `1`. -/
theorem fixed_diff_xor_invariance (W S d delta : BitVec 32)
    (hS : (W + d) ^^^ W = S)
    (hdisj : delta &&& S &&& 0x7FFFFFFF#32 = 0#32) :
    (W ^^^ delta) + d = (W + d) ^^^ delta ∧
    ((W ^^^ delta) + d) ^^^ (W ^^^ delta) = S := by
  have ⟨hv, hp⟩ := (xor_diff_pinning_iff W S d).mp hS
  have hp' : xorDiffPinning (W ^^^ delta) S d = true := by
    rw [xorDiffPinning_xor_invar W S d delta hdisj]; exact hp
  have hS' : ((W ^^^ delta) + d) ^^^ (W ^^^ delta) = S :=
    (xor_diff_pinning_iff (W ^^^ delta) S d).mpr ⟨hv, hp'⟩
  refine ⟨?_, hS'⟩
  have hcomb : ((W ^^^ delta) + d) ^^^ (W ^^^ delta) = (W + d) ^^^ W := hS'.trans hS.symm
  have hfin : ∀ a b c d' : BitVec 32, a ^^^ (b ^^^ c) = d' ^^^ b → a = d' ^^^ c := by bv_decide
  exact hfin ((W ^^^ delta) + d) W delta (W + d) hcomb

/-- **Theorem S2.2 (`K_f(S)` Fixed-Difference Neutral Subspace Theorem):**
    For every GF(2)-linear `f` and `δ ∈ K_f(S)`, both the modular difference `d` and
    `Δf(W) = f(W + d) - f(W)` remain invariant with probability `1.000`. -/
theorem fixed_diff_kernel_preserves_f
    (f : BitVec 32 → BitVec 32) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (W S d delta : BitVec 32)
    (hS : (W + d) ^^^ W = S)
    (hker : inFixedDiffKernel f S delta = true) :
    (W ^^^ delta) + d = (W + d) ^^^ delta ∧
    f ((W ^^^ delta) + d) - f (W ^^^ delta) = f (W + d) - f W := by
  have hker' : (delta &&& S &&& 0x7FFFFFFF#32 = 0#32) ∧
               (f delta &&& f S &&& 0x7FFFFFFF#32 = 0#32) := by
    unfold inFixedDiffKernel at hker
    simp only [Bool.and_eq_true, beq_iff_eq] at hker
    exact hker
  have ⟨hadd, hS'⟩ := fixed_diff_xor_invariance W S d delta hS hker'.1
  refine ⟨hadd, ?_⟩
  have h1 := sparse_linear_mod_diff f hf W (W + d)
  have h2 := sparse_linear_mod_diff f hf (W ^^^ delta) ((W ^^^ delta) + d)
  dsimp only at h1 h2
  have hS_comm : W ^^^ (W + d) = S := by rw [BitVec.xor_comm]; exact hS
  have hS'_comm : (W ^^^ delta) ^^^ ((W ^^^ delta) + d) = S := by rw [BitVec.xor_comm]; exact hS'
  rw [hS_comm] at h1
  rw [hS'_comm, hf W delta] at h2
  rw [hf W delta, h1, h2]
  have hm1 : ∀ a y : BitVec 32, (a &&& y) <<< 1 = (a &&& (y &&& 0x7FFFFFFF#32)) <<< 1 := by
    bv_decide
  rw [hm1 (f W) (f S), hm1 (f W ^^^ f delta) (f S), and_xor_zero_mask31 (f W) (f delta) (f S) hker'.2]

/-- **Theorem S2.3 (`K_f(S)` Subspace Closure — `D_{i,j} = 0`, `η(k) = 1`):**
    `K_f(S)` contains zero and is closed under XOR; hence the second-order distortion matrix
    is identically zero over all subset combinations of basis vectors. -/
theorem fixed_diff_kernel_subspace
    (f : BitVec 32 → BitVec 32) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (S d1 d2 : BitVec 32)
    (h1 : inFixedDiffKernel f S d1 = true)
    (h2 : inFixedDiffKernel f S d2 = true) :
    inFixedDiffKernel f S 0#32 = true ∧
    inFixedDiffKernel f S (d1 ^^^ d2) = true := by
  have hf0 : f 0#32 = 0#32 := by
    have t := hf 0#32 0#32; rw [BitVec.xor_self, BitVec.xor_self] at t; exact t
  have h_xor_zero : ∀ a b m : BitVec 32,
      a &&& m &&& 0x7FFFFFFF#32 = 0#32 → b &&& m &&& 0x7FFFFFFF#32 = 0#32 →
      (a ^^^ b) &&& m &&& 0x7FFFFFFF#32 = 0#32 := by
    bv_decide
  unfold inFixedDiffKernel at h1 h2 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
  refine ⟨⟨by bv_decide, by rw [hf0]; bv_decide⟩, ?_⟩
  rw [hf]
  exact ⟨h_xor_zero d1 d2 S h1.1 h2.1, h_xor_zero (f d1) (f d2) (f S) h1.2 h2.2⟩

def sigma0OutRows31 (Y : BitVec 32) : List (BitVec 32) :=
  (List.range 31).filterMap fun i =>
    if bitAt32 Y i then some (linRowMask32 sigma0 i) else none

/-- **Theorem S2.4 (Exact `dim K_f(S)` Table for the 6 Main Families):**
    A4.5 `W_{t-3}` (`cb=0 ⇒ 21`, `cb=1 ⇒ 20`), MSB `σ₀∩σ₁` (`26`), `Q_{σ₁}` run-collapse (`26`),
    `SHR0` `σ₁` (`29`) and `SHR0` `σ₀` (`29`). -/
theorem fixed_diff_kernel_exact_dims :
    (32 - gf2Rank (pinRows31 0x02100040#32 ++ sigma1OutRows31 (sigma1 0x02100040#32)) = 21) ∧
    (32 - gf2Rank (pinRows31 0x82100040#32 ++ sigma1OutRows31 (sigma1 0x82100040#32)) = 20) ∧
    (32 - gf2Rank (sigma0OutRows31 (sigma0 msb32) ++ sigma1OutRows31 (sigma1 msb32)) = 26) ∧
    (∀ p : Fin 9,
      let S := 3#32 <<< p.val
      32 - gf2Rank (pinRows31 S ++ sigma1OutRows31 (sigma1 S)) = 26) ∧
    (∀ p : Fin 10,
      let S := 1#32 <<< p.val
      32 - gf2Rank (pinRows31 S ++ sigma1OutRows31 (sigma1 S)) = 29) ∧
    (∀ p : Fin 3,
      let S := 1#32 <<< p.val
      32 - gf2Rank (pinRows31 S ++ sigma0OutRows31 (sigma0 S)) = 29) := by
  decide +kernel

/-! ### 3. Synthesis #3 — Conditional Passive Linearization (CPL: 10/30 Fully-Affine & 0 Irreducible 2-Eq) -/

def parity4 (x : Nat) : Bool :=
  ((((x &&& 1) ^^^ ((x >>> 1) &&& 1)) ^^^ ((x >>> 2) &&& 1)) ^^^ ((x >>> 3) &&& 1)) == 1

def cplMajTups : List Nat := [0, 1, 2, 4, 11, 13, 14, 15]
def cplChTups  : List Nat := [0, 2, 12, 14, 1, 5, 11, 15]

/-- Exact agreement of the `cplMajTups` and `cplChTups` lists with the `maj1` and `ch1` truth tables. -/
theorem cpl_truth_tables_exact :
    (∀ x y z m : Bool,
      let code := (if x then 1 else 0) + (if y then 2 else 0) +
                  (if z then 4 else 0) + (if m then 8 else 0)
      (m == maj1 x y z) == cplMajTups.contains code) ∧
    (∀ e f g c : Bool,
      let code := (if e then 1 else 0) + (if f then 2 else 0) +
                  (if g then 4 else 0) + (if c then 8 else 0)
      (c == ch1 e f g) == cplChTups.contains code) := by
  decide

def filterEq4 (tups : List Nat) (m : Nat) (r : Bool) : List Nat :=
  tups.filter fun t => parity4 (m &&& t) == r

def isConstPar4 (tups : List Nat) (m : Nat) : Bool :=
  match tups with
  | [] => true
  | t0 :: rest =>
    let p0 := parity4 (m &&& t0)
    rest.all fun t => parity4 (m &&& t) == p0

def isExactAffine4 (tups : List Nat) : Bool :=
  tups.all fun u => tups.all fun v => tups.all fun w =>
    tups.contains ((u ^^^ v) ^^^ w)

def hasNewLinEq4 (tups : List Nat) (known : List Nat) : Bool :=
  tups.isEmpty ||
  (List.range 15).any fun idx =>
    let m := idx + 1
    !(known.contains m) && isConstPar4 tups m

def maj1EqTrig (m : Nat) (r : Bool) : Bool :=
  hasNewLinEq4 (filterEq4 cplMajTups m r) [m]

def ch1EqTrig (m : Nat) (r : Bool) : Bool :=
  hasNewLinEq4 (filterEq4 cplChTups m r) [m]

def count1EqTrigs (trig : Nat → Bool → Bool) : Nat :=
  (List.range 15).foldl (fun acc idx =>
    let m := idx + 1
    acc + (if trig m false then 1 else 0) + (if trig m true then 1 else 0)) 0

/-- **Theorem S3.1 (`Maj` / Passive `FA` CPL Full Characterization):**
    Of the 30 possible 1-equation triggers, exactly `10` produce a new linear equation,
    all `10` are FULLY AFFINE (`u ⊕ v ⊕ w ∈ S`), and the count of irreducible 2-equation rules
    is exactly `0`. -/
theorem maj_cpl_exact_10_and_zero_2eq :
    count1EqTrigs maj1EqTrig = 10 ∧
    (∀ m : Fin 15, ∀ r : Bool,
      maj1EqTrig (m.val + 1) r = true →
        isExactAffine4 (filterEq4 cplMajTups (m.val + 1) r) = true) ∧
    (∀ m1 m2 : Fin 15, ∀ r1 r2 : Bool,
      let a := m1.val + 1; let b := m2.val + 1; let c := a ^^^ b
      a < b →
      maj1EqTrig a r1 = false → maj1EqTrig b r2 = false → maj1EqTrig c (r1 ^^ r2) = false →
      hasNewLinEq4 (filterEq4 (filterEq4 cplMajTups a r1) b r2) [a, b, c] = false) := by
  decide +kernel

/-- **Theorem S3.2 (`Ch` CPL Full Characterization):**
    Of the 30 possible 1-equation triggers, exactly `10` produce a new linear equation,
    all `10` are FULLY AFFINE, and the count of irreducible 2-equation rules is exactly `0`. -/
theorem ch_cpl_exact_10_and_zero_2eq :
    count1EqTrigs ch1EqTrig = 10 ∧
    (∀ m : Fin 15, ∀ r : Bool,
      ch1EqTrig (m.val + 1) r = true →
        isExactAffine4 (filterEq4 cplChTups (m.val + 1) r) = true) ∧
    (∀ m1 m2 : Fin 15, ∀ r1 r2 : Bool,
      let a := m1.val + 1; let b := m2.val + 1; let c := a ^^^ b
      a < b →
      ch1EqTrig a r1 = false → ch1EqTrig b r2 = false → ch1EqTrig c (r1 ^^ r2) = false →
      hasNewLinEq4 (filterEq4 (filterEq4 cplChTups a r1) b r2) [a, b, c] = false) := by
  decide +kernel

/-- **10+10 Closed-Form CPL Rules — Explicit Bit Soundness (Hidden Parity Rules):** -/
theorem cpl_hidden_parity_rules_sound (x y z e f g : Bool) :
    -- Maj / FA carry: x⊕y⊕z⊕m=0 ⇒ x=y=z, x⊕m=1 ⇒ y=z=¬x
    ((x ^^ y ^^ z ^^ maj1 x y z) = false → x = y ∧ y = z) ∧
    ((x ^^ maj1 x y z) = true → y = !x ∧ z = !x) ∧
    -- Ch: f⊕g=1 ⇒ c = ¬(e⊕f), e⊕f⊕g=1 ⇒ e⊕f⊕c=1, e⊕f⊕c=0 ⇒ e=false ∧ f=g
    ((f ^^ g) = true → (e ^^ f ^^ ch1 e f g) = true) ∧
    ((e ^^ f ^^ g) = true → (e ^^ f ^^ ch1 e f g) = true) ∧
    ((e ^^ f ^^ ch1 e f g) = false → e = false ∧ f = g) ∧
    ((e ^^ g ^^ ch1 e f g) = true → e = true ∧ f = g) := by
  revert x y z e f g; decide

/-! #### Theorem S3.3 — MSB Canonical Reduction Arbitrary-`w` `GF(2)`-Linearity -/

def canonRedAux {w : Nat} (pivs : List (PivotRow w)) :
    Nat → BitVec w → Bool → Nat → BitVec w × Bool × Nat
  | 0, vm, rhs, cert => (vm, rhs, cert)
  | k + 1, vm, rhs, cert =>
    if vm.toNat.testBit k then
      match findPivot k pivs with
      | none => canonRedAux pivs k vm rhs cert
      | some p => canonRedAux pivs k (vm ^^^ p.eq.mask) (rhs ^^ p.eq.rhs) (cert ^^^ p.cert)
    else
      canonRedAux pivs k vm rhs cert

def canonRed {w : Nat} (pivs : List (PivotRow w)) (vm : BitVec w) :
    BitVec w × Bool × Nat :=
  canonRedAux pivs w vm false 0

private theorem bv_xor_lin_l {w : Nat} (a b p : BitVec w) :
    (a ^^^ b) ^^^ p = (a ^^^ p) ^^^ b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> cases p.toNat.testBit i <;> rfl

private theorem bv_xor_lin_r {w : Nat} (a b p : BitVec w) :
    (a ^^^ b) ^^^ p = a ^^^ (b ^^^ p) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> cases p.toNat.testBit i <;> rfl

private theorem bv_xor_lin_both {w : Nat} (a b p : BitVec w) :
    a ^^^ b = (a ^^^ p) ^^^ (b ^^^ p) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> cases p.toNat.testBit i <;> rfl

private theorem nat_xor_lin_l (a b p : Nat) : (a ^^^ b) ^^^ p = (a ^^^ p) ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases p.testBit i <;> rfl

private theorem nat_xor_lin_r (a b p : Nat) : (a ^^^ b) ^^^ p = a ^^^ (b ^^^ p) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases p.testBit i <;> rfl

private theorem nat_xor_lin_both (a b p : Nat) : a ^^^ b = (a ^^^ p) ^^^ (b ^^^ p) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases p.testBit i <;> rfl

private theorem bool_xor_lin_l (a b p : Bool) : ((a ^^ b) ^^ p) = ((a ^^ p) ^^ b) := by
  cases a <;> cases b <;> cases p <;> rfl

private theorem bool_xor_lin_r (a b p : Bool) : ((a ^^ b) ^^ p) = (a ^^ (b ^^ p)) := by
  cases a <;> cases b <;> cases p <;> rfl

private theorem bool_xor_lin_both (a b p : Bool) : (a ^^ b) = ((a ^^ p) ^^ (b ^^ p)) := by
  cases a <;> cases b <;> cases p <;> rfl

private theorem canonRedAux_xor {w : Nat} (pivs : List (PivotRow w)) :
    ∀ k (a b : BitVec w) (ra rb : Bool) (ca cb : Nat),
      let r1 := canonRedAux pivs k a ra ca
      let r2 := canonRedAux pivs k b rb cb
      canonRedAux pivs k (a ^^^ b) (ra ^^ rb) (ca ^^^ cb) =
        (r1.1 ^^^ r2.1, r1.2.1 ^^ r2.2.1, r1.2.2 ^^^ r2.2.2)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, a, b, ra, rb, ca, cb => by
    simp only [canonRedAux, BitVec.toNat_xor, Nat.testBit_xor]
    cases ha : a.toNat.testBit k <;> cases hb : b.toNat.testBit k
    · simpa using canonRedAux_xor pivs k a b ra rb ca cb
    · simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true]
      cases findPivot k pivs with
      | none => dsimp only; exact canonRedAux_xor pivs k a b ra rb ca cb
      | some p =>
        dsimp only
        rw [bv_xor_lin_r a b p.eq.mask, bool_xor_lin_r ra rb p.eq.rhs, nat_xor_lin_r ca cb p.cert]
        exact canonRedAux_xor pivs k a (b ^^^ p.eq.mask) ra (rb ^^ p.eq.rhs) ca (cb ^^^ p.cert)
    · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      cases findPivot k pivs with
      | none => dsimp only; exact canonRedAux_xor pivs k a b ra rb ca cb
      | some p =>
        dsimp only
        rw [bv_xor_lin_l a b p.eq.mask, bool_xor_lin_l ra rb p.eq.rhs, nat_xor_lin_l ca cb p.cert]
        exact canonRedAux_xor pivs k (a ^^^ p.eq.mask) b (ra ^^ p.eq.rhs) rb (ca ^^^ p.cert) cb
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases findPivot k pivs with
      | none => dsimp only; exact canonRedAux_xor pivs k a b ra rb ca cb
      | some p =>
        dsimp only
        rw [bv_xor_lin_both a b p.eq.mask, bool_xor_lin_both ra rb p.eq.rhs, nat_xor_lin_both ca cb p.cert]
        exact canonRedAux_xor pivs k (a ^^^ p.eq.mask) (b ^^^ p.eq.mask)
          (ra ^^ p.eq.rhs) (rb ^^ p.eq.rhs) (ca ^^^ p.cert) (cb ^^^ p.cert)

/-- **Theorem S3.3 (Canonical MSB Reduction Linearity):**
    `canonRed` is `GF(2)`-linear over arbitrary `w`-bit vectors; consequently, once the
    4 terminals of a passive gate have been reduced, all 15 XOR combinations are computed
    in `O(1)` time via `rem_a ⊕ rem_b` with an exact Farkas certificate. -/
theorem canonRed_xor_linear {w : Nat} (pivs : List (PivotRow w)) (a b : BitVec w) :
    let r1 := canonRed pivs a
    let r2 := canonRed pivs b
    canonRed pivs (a ^^^ b) = (r1.1 ^^^ r2.1, r1.2.1 ^^ r2.2.1, r1.2.2 ^^^ r2.2.2) := by
  unfold canonRed
  simpa using canonRedAux_xor pivs w a b false false 0 0

/-! ### 4. Synthesis #4 — A4.5 Backward-Mirror Lock (`t_end - 7` Turunda `2²⁸×` Daralma) -/

private theorem sigma0_msb_const : Sigma0 msb32 = 0x20040200#32 := by decide

private theorem maj_msb_a_diff (a b c : BitVec 32) :
    Maj (a ^^^ msb32) b c - Maj a b c = (b ^^^ c) &&& msb32 := by
  unfold Maj msb32; bv_decide

private theorem bv32_t1_cancel_eq (h h' s c k w w' : BitVec 32) :
    (h' + s + c + k + w') - (h + s + c + k + w) = (h' - h) + (w' - w) := by
  have hsub : ∀ x y : BitVec 32, x - y = x + (-y) := by bv_decide
  have hneg : ∀ x y : BitVec 32, -(x + y) = -x + -y := by bv_decide
  have hcan : ∀ x : BitVec 32, (-x) + x = 0#32 := by bv_decide
  simp only [hsub, hneg]
  calc
    h' + s + c + k + w' + (-h + -s + -c + -k + -w)
        = (h' + -h) + (w' + -w) + (-s + s) + (-c + c) + (-k + k) := by ac_rfl
    _ = (h' + -h) + (w' + -w) := by simp [hcan]

private theorem bv32_mirror_pair_iff (t1 t1' t2 t2' d d' dt2 : BitVec 32)
    (ht2 : t2' - t2 = dt2) :
    (t1' + t2' = t1 + t2 ∧ d' + t1' = d + t1) ↔
    (d' - d = dt2 ∧ t1' - t1 = -dt2) := by
  bv_decide

/-- **Theorem S4.1 (`Σ₀(2³¹)` Passive Tap Disjointness — `rank = 3`):**
    The 6 passive `A` taps at bit positions `{9, 18, 29}` (`{11,22}, {8,20}, {10,19}`) are pairwise disjoint. -/
theorem a45_Sigma0_msb_taps_disjoint :
    let r9  := linRowMask32 Sigma0 9  &&& 0x7FFFFFFF#32
    let r18 := linRowMask32 Sigma0 18 &&& 0x7FFFFFFF#32
    let r29 := linRowMask32 Sigma0 29 &&& 0x7FFFFFFF#32
    (r9 &&& r18 = 0#32) ∧ (r9 &&& r29 = 0#32) ∧ (r18 &&& r29 = 0#32) ∧
    gf2Rank [r9, r18, r29] = 3 := by
  decide +kernel

/-- **Theorem S4.2 (16-Target Injectivity — `T_{Σ₀}^{(16)}`):**
    The `ΔT₂` set at round `t_end - 7` consists of exactly 16 distinct 32-bit values (`2²⁸×` compression). -/
theorem a45_mirror_target_injective_iff (u v c1 c2 : BitVec 32) :
    ((0x20040200#32 - ((u &&& 0x20040200#32) <<< 1)) + (c1 &&& msb32) =
     (0x20040200#32 - ((v &&& 0x20040200#32) <<< 1)) + (c2 &&& msb32)) ↔
    ((u &&& 0x20040200#32) = (v &&& 0x20040200#32) ∧ (c1 &&& msb32) = (c2 &&& msb32)) := by
  unfold msb32; bv_decide

/-- **Theorem S4.3 (A4.5 Backward-Mirror Lock — Bidirectional Characterization):**
    The bridge-exit round `t_end - 7` falling into the A4.5 entry (`ΔB_next = 2³¹`, remaining 7 registers `Δ = 0`)
    is exactly equivalent to the conditions `Δa = 2³¹`, `b'=b, c'=c, e'=e, f'=f, g'=g`,
    `Δd = ΔT₂ ∈ T_{Σ₀}^{(16)}` and `Δh + ΔW = -ΔT₂`. -/
theorem a45_backward_mirror_iff (st st' : Sha256State) (w w' k : BitVec 32) :
    let nxt := sha256RoundFwd st w k
    let dt2 := (Sigma0 msb32 - ((Sigma0 st.a &&& Sigma0 msb32) <<< 1)) +
               ((st.b ^^^ st.c) &&& msb32)
    (sha256RoundFwd st' w' k = { nxt with b := nxt.b ^^^ msb32 }) ↔
    (st'.a = st.a ^^^ msb32 ∧ st'.b = st.b ∧ st'.c = st.c ∧
     st'.e = st.e ∧ st'.f = st.f ∧ st'.g = st.g ∧
     st'.d - st.d = dt2 ∧ (st'.h - st.h) + (w' - w) = -dt2) := by
  cases st with
  | mk a b c d e f g h =>
    cases st' with
    | mk a' b' c' d' e' f' g' h' =>
      dsimp only
      simp only [sha256RoundFwd, Sha256State.mk.injEq]
      constructor
      · rintro ⟨ha_nxt, ha', hb', hc', he_nxt, he', hf', hg'⟩
        rw [ha', hb', hc', he', hf', hg'] at ha_nxt
        rw [he', hf', hg'] at he_nxt
        have hsig : Sigma0 (a ^^^ msb32) - Sigma0 a =
            Sigma0 msb32 - ((Sigma0 a &&& Sigma0 msb32) <<< 1) := by
          have hsp := sparse_linear_mod_diff Sigma0 Sigma0_xor a (a ^^^ msb32)
          dsimp only at hsp
          have hxc : a ^^^ (a ^^^ msb32) = msb32 := by bv_decide
          rw [hxc] at hsp
          exact hsp
        have ht2 : (Sigma0 (a ^^^ msb32) + Maj (a ^^^ msb32) b c) - (Sigma0 a + Maj a b c) =
            (Sigma0 msb32 - ((Sigma0 a &&& Sigma0 msb32) <<< 1)) + ((b ^^^ c) &&& msb32) := by
          rw [mod_add_diff_exact, hsig, maj_msb_a_diff]
        have ⟨hd_eq, ht1_eq⟩ := (bv32_mirror_pair_iff _ _ _ _ d d' _ ht2).mp ⟨ha_nxt, he_nxt⟩
        rw [bv32_t1_cancel_eq] at ht1_eq
        exact ⟨ha', hb', hc', he', hf', hg', hd_eq, ht1_eq⟩
      · rintro ⟨ha', hb', hc', he', hf', hg', hd_eq, hhw⟩
        rw [ha', hb', hc', he', hf', hg']
        have hsig : Sigma0 (a ^^^ msb32) - Sigma0 a =
            Sigma0 msb32 - ((Sigma0 a &&& Sigma0 msb32) <<< 1) := by
          have hsp := sparse_linear_mod_diff Sigma0 Sigma0_xor a (a ^^^ msb32)
          dsimp only at hsp
          have hxc : a ^^^ (a ^^^ msb32) = msb32 := by bv_decide
          rw [hxc] at hsp
          exact hsp
        have ht2 : (Sigma0 (a ^^^ msb32) + Maj (a ^^^ msb32) b c) - (Sigma0 a + Maj a b c) =
            (Sigma0 msb32 - ((Sigma0 a &&& Sigma0 msb32) <<< 1)) + ((b ^^^ c) &&& msb32) := by
          rw [mod_add_diff_exact, hsig, maj_msb_a_diff]
        have ht1_eq : (h' + Sigma1 e + Ch e f g + k + w') - (h + Sigma1 e + Ch e f g + k + w) =
            -((Sigma0 msb32 - ((Sigma0 a &&& Sigma0 msb32) <<< 1)) + ((b ^^^ c) &&& msb32)) := by
          rw [bv32_t1_cancel_eq]; exact hhw
        have ⟨ha_nxt, he_nxt⟩ := (bv32_mirror_pair_iff _ _ _ _ d d' _ ht2).mpr ⟨hd_eq, ht1_eq⟩
        exact ⟨ha_nxt, rfl, rfl, rfl, he_nxt, rfl, rfl, rfl⟩

end ShadowNAF