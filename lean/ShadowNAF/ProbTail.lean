-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.CrossGate
import ShadowNAF.SemiBijective

namespace ShadowNAF

/-! ### 1. Gate-Based Exact Transition Probabilities (`p = 2⁻ʳ`) and `Theorem P-Rank` -/

def inputSpace3 (dx dy dz : Sign) : Nat :=
  dx.pairs.length * dy.pairs.length * dz.pairs.length

def countGate1 (g : Bool → Bool → Bool → Bool) (dx dy dz dout : Sign) : Nat :=
  dx.pairs.foldl (fun acc (x, x') =>
    dy.pairs.foldl (fun acc2 (y, y') =>
      dz.pairs.foldl (fun acc3 (z, z') =>
        acc3 + (if sdiff (g x y z) (g x' y' z') == dout then 1 else 0)
      ) acc2
    ) acc
  ) 0

def countFA1 (dx dy dc ds dco : Sign) : Nat :=
  dx.pairs.foldl (fun acc (x, x') =>
    dy.pairs.foldl (fun acc2 (y, y') =>
      dc.pairs.foldl (fun acc3 (c, c') =>
        acc3 + (if sdiff (faSum x y c) (faSum x' y' c') == ds &&
                   sdiff (faCarry x y c) (faCarry x' y' c') == dco then 1 else 0)
      ) acc2
    ) acc
  ) 0

def activeWt3 (dx dy dz : Sign) : Nat :=
  (if dx.isActive then 1 else 0) +
  (if dy.isActive then 1 else 0) +
  (if dz.isActive then 1 else 0)

def majRank (dx dy dz : Sign) : Nat :=
  if activeWt3 dx dy dz == 1 then 1 else 0

def xor3Rank (dx dy dz : Sign) : Nat :=
  if activeWt3 dx dy dz == 1 then 1 else 0

def faRank (dx dy dc : Sign) : Nat :=
  if activeWt3 dx dy dc == 1 then 1 else 0

def chRank (de df dg dch : Sign) : Nat :=
  if de.isActive && !df.isActive && !dg.isActive then
    if dch.isActive then 2 else 1
  else if (!de.isActive && df != dg) ||
          (de.isActive && (df.isActive != dg.isActive)) then
    1
  else
    0

/-- **Theorem 4.1 (`Maj` Exact Probability Law):** Over all 33 valid 1-bit `Maj` transitions,
    `count * 2^{majRank} = |Input Space|` (`wt = 1 ⇒ p = 2⁻¹`, otherwise `p = 1`). -/
theorem maj_exact_prob_law :
    allSigns.all (fun dx => allSigns.all (fun dy => allSigns.all (fun dz =>
      allSigns.all (fun dm =>
        let c := countGate1 maj1 dx dy dz dm
        c == 0 || c * (2 ^ majRank dx dy dz) == inputSpace3 dx dy dz
      )))) = true := by
  decide +kernel

/-- **Theorem 4.2 (`Ch` Exact Probability Law):** Over all 45 valid 1-bit `Ch` transitions,
    `p ∈ {1, 2⁻¹, 2⁻²}` matches the closed-form `chRank` exactly. -/
theorem ch_exact_prob_law :
    allSigns.all (fun de => allSigns.all (fun df => allSigns.all (fun dg =>
      allSigns.all (fun dc =>
        let c := countGate1 ch1 de df dg dc
        c == 0 || c * (2 ^ chRank de df dg dc) == inputSpace3 de df dg
      )))) = true := by
  decide +kernel

/-- **Theorem 4.3 (`XOR3` Exact Probability Law):** Over all 33 valid 1-bit `XOR3` transitions,
    `wt = 1 ⇒ p = 2⁻¹`, aksi hâlde `p = 1`. -/
theorem xor3_exact_prob_law :
    allSigns.all (fun da => allSigns.all (fun db => allSigns.all (fun dc =>
      allSigns.all (fun dz =>
        let c := countGate1 xor3 da db dc dz
        c == 0 || c * (2 ^ xor3Rank da db dc) == inputSpace3 da db dc
      )))) = true := by
  decide +kernel

/-- **Theorem 4.4 (`FA` Exact Probability Law):** Over all 33 valid 1-bit full-adder
    transitions: `wt = 1 ⇒ p = 2⁻¹`, otherwise `p = 1`. -/
theorem fa_exact_prob_law :
    allSigns.all (fun dx => allSigns.all (fun dy => allSigns.all (fun dc =>
      allSigns.all (fun ds => allSigns.all (fun dco =>
        let c := countFA1 dx dy dc ds dco
        c == 0 || c * (2 ^ faRank dx dy dc) == inputSpace3 dx dy dc
      ))))) = true := by
  decide +kernel

/-- **Theorem 4.5 (`Theorem P-Rank` — Multi-Round Probability Gain):**
    Linearly dependent joint locks raise the actual joint probability above the naive product:
    - 2-round `Maj` (`-00+ → (-, +)`): `p_joint = 2/4 = 2⁻¹` (2× gain over `p_naive = 2⁻²`)
    - 3-round `Ch` (`0+0+- → (+, +, +)`): `p_joint = 2/4 = 2⁻¹` (4× gain over `p_naive = 2⁻³`). -/
theorem prank_multiturn_gain :
    let bools : List Bool := [false, true]
    let majJoint :=
      bools.foldl (fun acc a1 =>
        bools.foldl (fun acc2 a2 =>
          acc2 + (if sdiff (maj1 a2 a1 true) (maj1 a2 a1 false) == .neg &&
                     sdiff (maj1 false a2 a1) (maj1 true a2 a1) == .pos then 1 else 0)
        ) acc) 0
    let chJoint :=
      bools.foldl (fun acc e0 =>
        bools.foldl (fun acc2 v =>
          acc2 + (if sdiff (ch1 v false e0) (ch1 v true e0) == .pos &&
                     sdiff (ch1 false v false) (ch1 true v true) == .pos &&
                     sdiff (ch1 true false v) (ch1 false true v) == .pos then 1 else 0)
        ) acc) 0
    majJoint = 2 ∧ chJoint = 2 := by
  decide

/-! ### 2. Modular Carry-Freeness (`p_mod = 1`) and Mod-Add vs. XOR-Flip Neutral-Bit Law -/

/-- **Modular Addition Difference Identity (`p_mod = 1`):** When the signed bit of the intermediate sum is not locked,
    addition pays zero carry cost exactly when the modular difference is preserved. -/
theorem mod_add_diff_exact (x x' y y' : BitVec 32) :
    (x' + y') - (x + y) = (x' - x) + (y' - y) := by
  bv_decide

/-- **Mod-Add Neutral-Bit Difference Preservation (`p = 1`):** Adding a common `+δ` to an active message word
    in both copies preserves the modular difference `d` unconditionally for all `W, d, δ : BitVec 32`. -/
theorem mod_add_nb_preserves_diff (W d delta : BitVec 32) :
    ((W + d) + delta) - (W + delta) = d := by
  bv_decide

/-- **XOR-Flip Counterexample:** XOR neutral-bit flipping on the same active word reverses
    the carry direction and corrupts the modular difference (`(2 ⊕ 1) - (1 ⊕ 1) = 3 ≠ 1`). -/
theorem xor_nb_breaks_active_diff_witness :
    (((1#32 + 1#32) ^^^ 1#32) - (1#32 ^^^ 1#32)) ≠ 1#32 := by
  decide

/-- **Low-Bit NB Rank-Deficiency Theorem (`r_tail < 8` Mechanism):**
    When `δ < 2¹²`, if not all bits `[12..30]` of `a` are `1`, then `(a + δ) ⊕ a` can never
    leak carry to the MSB (bit 31); hence a NB cube built only from low bits cannot
    flip `C_tail` bit 0 and loses rank. -/
theorem low12_nb_no_msb_carry (a delta : BitVec 32)
    (hd : delta < 0x1000#32) (ha : (a &&& 0x7FFFF000#32) ≠ 0x7FFFF000#32) :
    ((a + delta) ^^^ a) &&& 0x80000000#32 = 0#32 := by
  bv_decide

/-! ### 3. 7-Round A4.5 MSB State Tail (`C_tail = 0 ↔ A4.5 Path ⇒ Full 256-Bit Collision`) -/

def msb32 : BitVec 32 := 0x80000000#32

/-- 16 distinct A4.5 target message differences `ΔW_{t_end - 3}` for round `t_end - 3`. -/
def a45TargetWord (subMask chMask : BitVec 32) : BitVec 32 :=
  -((Sigma1 msb32 - ((subMask &&& Sigma1 msb32) <<< 1)) + (chMask &&& msb32))

private theorem bv32_xor_msb_eq_add (x : BitVec 32) :
    x ^^^ msb32 = x + msb32 := by
  unfold msb32; bv_decide

private theorem bv32_msb_add_msb : msb32 + msb32 = 0#32 := by decide

private theorem bv32_add_left_cancel_iff (a x y : BitVec 32) :
    a + x = a + y ↔ x = y := by
  bv_decide

private theorem bv32_add_right_cancel_iff (a x y : BitVec 32) :
    x + a = y + a ↔ x = y := by
  bv_decide

private theorem bv32_add_eq_self_iff (a x : BitVec 32) :
    a + x = a ↔ x = 0#32 := by
  bv_decide

private theorem bv32_diff_split (x x' : BitVec 32) :
    x' = x + (x' - x) := by
  bv_decide

private theorem bv32_add_neg_zero_iff (a b : BitVec 32) :
    a + (-b) = 0#32 ↔ a = b := by
  bv_decide

private theorem bv32_xor_cancel_left (x y : BitVec 32) :
    x ^^^ (x ^^^ y) = y := by
  bv_decide

private theorem maj_msb_b_eq_iff (a b c : BitVec 32) :
    Maj a (b ^^^ msb32) c = Maj a b c ↔ ((a ^^^ c) &&& msb32 = 0#32) := by
  unfold Maj msb32; bv_decide

private theorem maj_msb_c_eq_iff (a b c : BitVec 32) :
    Maj a b (c ^^^ msb32) = Maj a b c ↔ ((a ^^^ b) &&& msb32 = 0#32) := by
  unfold Maj msb32; bv_decide

private theorem ch_msb_e_diff (e f g : BitVec 32) :
    Ch (e ^^^ msb32) f g - Ch e f g = (f ^^^ g) &&& msb32 := by
  unfold Ch msb32; bv_decide

private theorem ch_msb_f_eq_iff (e f g : BitVec 32) :
    Ch e (f ^^^ msb32) g = Ch e f g ↔ (e &&& msb32 = 0#32) := by
  unfold Ch msb32; bv_decide

private theorem ch_msb_g_eq_iff (e f g : BitVec 32) :
    Ch e f (g ^^^ msb32) = Ch e f g ↔ (e &&& msb32 = msb32) := by
  unfold Ch msb32; bv_decide

private theorem sigma1_msb_const : Sigma1 msb32 = 0x02100040#32 := by decide

/-- All `16` target values at round `t_end - 3` are injective over `(subMask ∧ Y, chMask ∧ msb)`. -/
theorem a45_target_injective_iff (u v c1 c2 : BitVec 32) :
    ((0x02100040#32 - ((u &&& 0x02100040#32) <<< 1)) + (c1 &&& msb32) =
     (0x02100040#32 - ((v &&& 0x02100040#32) <<< 1)) + (c2 &&& msb32)) ↔
    ((u &&& 0x02100040#32) = (v &&& 0x02100040#32) ∧ (c1 &&& msb32) = (c2 &&& msb32)) := by
  unfold msb32; bv_decide

/-- Round 0 (`t_end - 6`, `ΔB = 2³¹`): `ΔC_next = 2³¹ ↔ (a ⊕ c)₃₁ = 0` (`p = 2⁻¹`). -/
theorem a45_round0_iff (st : Sha256State) (w k : BitVec 32) :
    let st' : Sha256State := { st with b := st.b ^^^ msb32 }
    let nxt := sha256RoundFwd st w k
    (sha256RoundFwd st' w k = { nxt with c := nxt.c ^^^ msb32 }) ↔
    ((st.a ^^^ st.c) &&& msb32 = 0#32) := by
  cases st with
  | mk a b c d e f g h =>
    simp only [sha256RoundFwd, Sha256State.mk.injEq, and_true,
      bv32_add_left_cancel_iff]
    exact maj_msb_b_eq_iff a b c

/-- Round 1 (`t_end - 5`, `ΔC = 2³¹`): `ΔD_next = 2³¹ ↔ (a ⊕ b)₃₁ = 0` (`p = 2⁻¹`). -/
theorem a45_round1_iff (st : Sha256State) (w k : BitVec 32) :
    let st' : Sha256State := { st with c := st.c ^^^ msb32 }
    let nxt := sha256RoundFwd st w k
    (sha256RoundFwd st' w k = { nxt with d := nxt.d ^^^ msb32 }) ↔
    ((st.a ^^^ st.b) &&& msb32 = 0#32) := by
  cases st with
  | mk a b c d e f g h =>
    simp only [sha256RoundFwd, Sha256State.mk.injEq, and_true,
      bv32_add_left_cancel_iff]
    exact maj_msb_c_eq_iff a b c

/-- Tur 2 (`t_end - 4`, `ΔD = 2³¹`): deterministik olarak `ΔE_next = 2³¹` (`p = 1`). -/
theorem a45_round2_det (st : Sha256State) (w k : BitVec 32) :
    let st' : Sha256State := { st with d := st.d ^^^ msb32 }
    let nxt := sha256RoundFwd st w k
    sha256RoundFwd st' w k = { nxt with e := nxt.e ^^^ msb32 } := by
  cases st with
  | mk a b c d e f g h =>
    simp only [sha256RoundFwd, Sha256State.mk.injEq, true_and, and_true, bv32_xor_msb_eq_add]
    ac_rfl

/-- Round 3 (`t_end - 3`, `ΔE = 2³¹`, `ΔW = a45TargetWord`): `ΔF_next = 2³¹ ↔`
    matching `3` `Σ₁`-parity bits + `1` `Ch`-parity bit (`p = 2⁻⁴`). -/
theorem a45_round3_iff (st : Sha256State) (w k subMask chMask : BitVec 32) :
    let dW := a45TargetWord subMask chMask
    let st' : Sha256State := { st with e := st.e ^^^ msb32 }
    let nxt := sha256RoundFwd st w k
    (sha256RoundFwd st' (w + dW) k = { nxt with f := nxt.f ^^^ msb32 }) ↔
    ((Sigma1 st.e &&& Sigma1 msb32) = (subMask &&& Sigma1 msb32) ∧
     ((st.f ^^^ st.g) &&& msb32) = (chMask &&& msb32)) := by
  cases st with
  | mk a b c d e f g h =>
    dsimp only
    let dW := a45TargetWord subMask chMask
    let t1 := h + Sigma1 e + Ch e f g + k + w
    let t1' := h + Sigma1 (e ^^^ msb32) + Ch (e ^^^ msb32) f g + k + (w + dW)
    have ht1_eq : t1' = t1 + ((Sigma1 (e ^^^ msb32) - Sigma1 e) +
                              (Ch (e ^^^ msb32) f g - Ch e f g) + dW) := by
      dsimp only [t1, t1']
      have hs := bv32_diff_split (Sigma1 e) (Sigma1 (e ^^^ msb32))
      have hc := bv32_diff_split (Ch e f g) (Ch (e ^^^ msb32) f g)
      calc
        h + Sigma1 (e ^^^ msb32) + Ch (e ^^^ msb32) f g + k + (w + dW)
            = h + (Sigma1 e + (Sigma1 (e ^^^ msb32) - Sigma1 e)) +
              (Ch e f g + (Ch (e ^^^ msb32) f g - Ch e f g)) + k + (w + dW) := by
                rw [← hs, ← hc]
        _ = (h + Sigma1 e + Ch e f g + k + w) +
            ((Sigma1 (e ^^^ msb32) - Sigma1 e) + (Ch (e ^^^ msb32) f g - Ch e f g) + dW) := by
              ac_rfl
    have hsig_diff :
        Sigma1 (e ^^^ msb32) - Sigma1 e =
        Sigma1 msb32 - ((Sigma1 e &&& Sigma1 msb32) <<< 1) := by
      have hsp := sparse_linear_mod_diff Sigma1 Sigma1_xor e (e ^^^ msb32)
      dsimp only at hsp
      rw [bv32_xor_cancel_left] at hsp
      exact hsp
    simp only [sha256RoundFwd, Sha256State.mk.injEq, true_and, and_true,
      bv32_add_right_cancel_iff, bv32_add_left_cancel_iff, and_self]
    change t1' = t1 ↔ _
    rw [ht1_eq, bv32_add_eq_self_iff, hsig_diff, ch_msb_e_diff]
    dsimp only [dW, a45TargetWord]
    rw [bv32_add_neg_zero_iff, sigma1_msb_const]
    exact a45_target_injective_iff (Sigma1 e) subMask (f ^^^ g) chMask

/-- Tur 4 (`t_end - 2`, `ΔF = 2³¹`): `ΔG_next = 2³¹ ↔ e₃₁ = 0` (`p = 2⁻¹`). -/
theorem a45_round4_iff (st : Sha256State) (w k : BitVec 32) :
    let st' : Sha256State := { st with f := st.f ^^^ msb32 }
    let nxt := sha256RoundFwd st w k
    (sha256RoundFwd st' w k = { nxt with g := nxt.g ^^^ msb32 }) ↔
    (st.e &&& msb32 = 0#32) := by
  cases st with
  | mk a b c d e f g h =>
    simp only [sha256RoundFwd, Sha256State.mk.injEq, true_and, and_true,
      bv32_add_right_cancel_iff, bv32_add_left_cancel_iff, and_self]
    exact ch_msb_f_eq_iff e f g

/-- Tur 5 (`t_end - 1`, `ΔG = 2³¹`): `ΔH_next = 2³¹ ↔ e₃₁ = 1` (`p = 2⁻¹`). -/
theorem a45_round5_iff (st : Sha256State) (w k : BitVec 32) :
    let st' : Sha256State := { st with g := st.g ^^^ msb32 }
    let nxt := sha256RoundFwd st w k
    (sha256RoundFwd st' w k = { nxt with h := nxt.h ^^^ msb32 }) ↔
    (st.e &&& msb32 = msb32) := by
  cases st with
  | mk a b c d e f g h =>
    simp only [sha256RoundFwd, Sha256State.mk.injEq, true_and, and_true,
      bv32_add_right_cancel_iff, bv32_add_left_cancel_iff, and_self]
    exact ch_msb_g_eq_iff e f g

/-- Round 6 (`t_end`, `ΔH = 2³¹`, `ΔW = 2³¹`): deterministic full 256-bit collision (`p = 1`). -/
theorem a45_round6_det (st : Sha256State) (w k : BitVec 32) :
    let st' : Sha256State := { st with h := st.h ^^^ msb32 }
    sha256RoundFwd st' (w + msb32) k = sha256RoundFwd st w k := by
  cases st with
  | mk a b c d e f g h =>
    have ht1 : (h ^^^ msb32) + Sigma1 e + Ch e f g + k + (w + msb32) =
        h + Sigma1 e + Ch e f g + k + w := by
      rw [bv32_xor_msb_eq_add]
      calc
        h + msb32 + Sigma1 e + Ch e f g + k + (w + msb32)
            = (h + Sigma1 e + Ch e f g + k + w) + (msb32 + msb32) := by ac_rfl
        _ = h + Sigma1 e + Ch e f g + k + w := by rw [bv32_msb_add_msb, BitVec.add_zero]
    simp only [sha256RoundFwd, ht1]

/-- **Theorem 4.6 (7-Round A4.5 MSB Tail Full Characterization — `C_tail = 0 ↔ A4.5 Path`):**
    Starting from `ΔB = 2³¹`, completing the A4.5 path over 7 SHA-256 rounds and
    closing to a full collision is exactly equivalent to the 8-bit analytic condition `C_tail = 0`. -/
theorem a45_7round_tail_path_iff
    (s0 : Sha256State)
    (w0 w1 w2 w3 w4 w5 w6 k0 k1 k2 k3 k4 k5 k6 subMask chMask : BitVec 32) :
    let dW3 := a45TargetWord subMask chMask
    -- Copy 1 trajectory
    let s1 := sha256RoundFwd s0 w0 k0
    let s2 := sha256RoundFwd s1 w1 k1
    let s3 := sha256RoundFwd s2 w2 k2
    let s4 := sha256RoundFwd s3 w3 k3
    let s5 := sha256RoundFwd s4 w4 k4
    let s6 := sha256RoundFwd s5 w5 k5
    let s7 := sha256RoundFwd s6 w6 k6
    -- Copy 2 trajectory (ΔB₀ = 2³¹, ΔW = [0, 0, 0, dW₃, 0, 0, 2³¹])
    let s0' : Sha256State := { s0 with b := s0.b ^^^ msb32 }
    let s1' := sha256RoundFwd s0' w0 k0
    let s2' := sha256RoundFwd s1' w1 k1
    let s3' := sha256RoundFwd s2' w2 k2
    let s4' := sha256RoundFwd s3' (w3 + dW3) k3
    let s5' := sha256RoundFwd s4' w4 k4
    let s6' := sha256RoundFwd s5' w5 k5
    let s7' := sha256RoundFwd s6' (w6 + msb32) k6
    -- 7-round A4.5 differential path + full 256-bit collision
    (s1' = { s1 with c := s1.c ^^^ msb32 } ∧
     s2' = { s2 with d := s2.d ^^^ msb32 } ∧
     s3' = { s3 with e := s3.e ^^^ msb32 } ∧
     s4' = { s4 with f := s4.f ^^^ msb32 } ∧
     s5' = { s5 with g := s5.g ^^^ msb32 } ∧
     s6' = { s6 with h := s6.h ^^^ msb32 } ∧
     s7' = s7) ↔
    -- 8-bit analytic C_tail = 0 condition (p_state = 2⁻⁸)
    (((s0.a ^^^ s0.c) &&& msb32 = 0#32) ∧
     ((s1.a ^^^ s1.b) &&& msb32 = 0#32) ∧
     ((Sigma1 s3.e &&& Sigma1 msb32) = (subMask &&& Sigma1 msb32)) ∧
     (((s3.f ^^^ s3.g) &&& msb32) = (chMask &&& msb32)) ∧
     (s4.e &&& msb32 = 0#32) ∧
     (s5.e &&& msb32 = msb32)) := by
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, _⟩
    have c0 := (a45_round0_iff s0 w0 k0).mp h1
    have h2' := h2; rw [h1] at h2'
    have c1 := (a45_round1_iff _ w1 k1).mp h2'
    have h4' := h4; rw [h3] at h4'
    have ⟨c3a, c3b⟩ := (a45_round3_iff _ w3 k3 subMask chMask).mp h4'
    have h5' := h5; rw [h4] at h5'
    have c4 := (a45_round4_iff _ w4 k4).mp h5'
    have h6' := h6; rw [h5] at h6'
    have c5 := (a45_round5_iff _ w5 k5).mp h6'
    exact ⟨c0, c1, c3a, c3b, c4, c5⟩
  · rintro ⟨c0, c1, c3a, c3b, c4, c5⟩
    have h1 := (a45_round0_iff s0 w0 k0).mpr c0
    have h2 : sha256RoundFwd (sha256RoundFwd { s0 with b := s0.b ^^^ msb32 } w0 k0) w1 k1 =
        { sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1 with
          d := (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1).d ^^^ msb32 } := by
      rw [h1]; exact (a45_round1_iff _ w1 k1).mpr c1
    have h3 : sha256RoundFwd (sha256RoundFwd (sha256RoundFwd { s0 with b := s0.b ^^^ msb32 } w0 k0) w1 k1) w2 k2 =
        { sha256RoundFwd (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1) w2 k2 with
          e := (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1) w2 k2).e ^^^ msb32 } := by
      rw [h2]; exact a45_round2_det _ w2 k2
    have h4 : sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd { s0 with b := s0.b ^^^ msb32 } w0 k0) w1 k1) w2 k2) (w3 + a45TargetWord subMask chMask) k3 =
        { sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1) w2 k2) w3 k3 with
          f := (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1) w2 k2) w3 k3).f ^^^ msb32 } := by
      rw [h3]; exact (a45_round3_iff _ w3 k3 subMask chMask).mpr ⟨c3a, c3b⟩
    have h5 : sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd { s0 with b := s0.b ^^^ msb32 } w0 k0) w1 k1) w2 k2) (w3 + a45TargetWord subMask chMask) k3) w4 k4 =
        { sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4 with
          g := (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4).g ^^^ msb32 } := by
      rw [h4]; exact (a45_round4_iff _ w4 k4).mpr c4
    have h6 : sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd { s0 with b := s0.b ^^^ msb32 } w0 k0) w1 k1) w2 k2) (w3 + a45TargetWord subMask chMask) k3) w4 k4) w5 k5 =
        { sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5 with
          h := (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5).h ^^^ msb32 } := by
      rw [h5]; exact (a45_round5_iff _ w5 k5).mpr c5
    have h7 : sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd { s0 with b := s0.b ^^^ msb32 } w0 k0) w1 k1) w2 k2) (w3 + a45TargetWord subMask chMask) k3) w4 k4) w5 k5) (w6 + msb32) k6 =
        sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd (sha256RoundFwd s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6 := by
      rw [h6]; exact a45_round6_det _ w6 k6
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ### 4. `Σ₁(2³¹)` Tap Independence (`rank = 3`) and 2-LC Message-Tail Budget (`β_msg = 11/12`) -/

/-- **Theorem 4.7 (`Σ₁(2³¹)` Passive Tap Disjointness):** The three taps at bit positions `{6, 20, 25}`
    the 6 passive `E` taps (`{12,17}, {13,26}, {4,18}`) are pairwise disjoint (`gf2Rank = 3`, exact `2⁻³`). -/
theorem a45_sigma1_msb_taps_disjoint :
    let r6  := linRowMask32 Sigma1 6  &&& 0x7FFFFFFF#32
    let r20 := linRowMask32 Sigma1 20 &&& 0x7FFFFFFF#32
    let r25 := linRowMask32 Sigma1 25 &&& 0x7FFFFFFF#32
    (r6 &&& r20 = 0#32) ∧ (r6 &&& r25 = 0#32) ∧ (r20 &&& r25 = 0#32) ∧
    gf2Rank [r6, r20, r25] = 3 := by
  decide +kernel

def a45SubMask3 (sb : Nat) : BitVec 32 :=
  (if (sb &&& 1) != 0 then 1#32 <<< 6 else 0#32) |||
  (if (sb &&& 2) != 0 then 1#32 <<< 20 else 0#32) |||
  (if (sb &&& 4) != 0 then 1#32 <<< 25 else 0#32)

def pinRows31 (S : BitVec 32) : List (BitVec 32) :=
  (List.range 31).filterMap fun j =>
    if bitAt32 S j then some (1#32 <<< j) else none

def sigma1OutRows31 (Y : BitVec 32) : List (BitVec 32) :=
  (List.range 31).filterMap fun i =>
    if bitAt32 Y i then some (linRowMask32 sigma1 i) else none

/-- **Theorem 4.8 (A4.5 Message-Tail Budget — `β_msg = 11` or `12` bits):**
    All 16 A4.5 targets satisfy `XorDiffLaw` with the minimal carry-free XOR mask, and when
    `W_{t-3}` is perturbed with neutral bits, the `σ₁(W_{t-3})` locking rank is exactly
    `cb = false ⇒ 11` bits (`p_total = 2⁻¹⁹`); `cb = true ⇒ 12` bits (`p_total = 2⁻²⁰`). -/
theorem a45_msg_sigma1_budget_exact :
    (∀ sb : Fin 8, ∀ cb : Bool,
      let S := 0x02100040#32 ||| (if cb then msb32 else 0#32)
      let dW := a45TargetWord (a45SubMask3 sb.val) (if cb then msb32 else 0#32)
      nafXorValid S dW = true) ∧
    gf2Rank (pinRows31 0x02100040#32 ++ sigma1OutRows31 (sigma1 0x02100040#32)) = 11 ∧
    gf2Rank (pinRows31 0x82100040#32 ++ sigma1OutRows31 (sigma1 0x82100040#32)) = 12 := by
  decide +kernel

end ShadowNAF