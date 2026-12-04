-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Chains
import ShadowNAF.B4Rank

namespace ShadowNAF

/-! ### 1. Lemma 13 & 13a — 2-Step Chain Differential (`Q₂ = Q_{f₁} ∘ Q_{f₀}`) -/

/-- Two-step ARX composition: `Q₂(x) = Q_{f₁}(Q_{f₀}(x))`. -/
def Q2 {w : Nat} (f0 f1 : BitVec w → BitVec w) (x : BitVec w) : BitVec w :=
  Q f1 (Q f0 x)

private theorem supp_add_cancel_right {w : Nat} {a b c : BitVec w} (h : a + c = b + c) :
    a = b := by
  calc
    a = a + c - c := (BitVec.add_sub_cancel a c).symm
    _ = b + c - c := by rw [h]
    _ = b := BitVec.add_sub_cancel b c

/-- **Lemma 13 (Reduction):** `Q₂(x + S) - Q₂(x) = ΔQ_{f₁}(Q_{f₀}(x), ΔQ_{f₀}(x, S))`. -/
theorem lemma13_Q2_eq_deltaQ {w : Nat}
    (f0 f1 : BitVec w → BitVec w) (x S : BitVec w) :
    Q2 f0 f1 (x + S) - Q2 f0 f1 x = deltaQ f1 (Q f0 x) (deltaQ f0 x S) := by
  unfold Q2 deltaQ
  rw [BitVec.add_comm (Q f0 x), BitVec.sub_add_cancel]

/-- **Lemma 13 (Explicit 2-Step Difference):** For `y = Q_{f₀}(x)`, `δ = ΔQ_{f₀}(x, S)`,
    `ΔR(x, S) = δ + (f₁(y + δ) - f₁(y))`. -/
theorem lemma13_two_step_diff {w : Nat}
    (f0 f1 : BitVec w → BitVec w) (x S : BitVec w) :
    let y := Q f0 x
    let δ := deltaQ f0 x S
    Q2 f0 f1 (x + S) - Q2 f0 f1 x = δ + (f1 (y + δ) - f1 y) := by
  dsimp only
  rw [lemma13_Q2_eq_deltaQ]
  unfold deltaQ Q
  let y := x + f0 x
  let δ := x + S + f0 (x + S) - (x + f0 x)
  apply supp_add_cancel_right (c := y + f1 y)
  rw [BitVec.sub_add_cancel]
  symm
  calc
    δ + (f1 (y + δ) - f1 y) + (y + f1 y)
        = (y + δ) + ((f1 (y + δ) - f1 y) + f1 y) := by ac_rfl
    _ = y + δ + f1 (y + δ) := by rw [BitVec.sub_add_cancel]

/-- **Lemma 13a (2-Step Carry-Free Decomposition):** When `Q_{f₀}(x) ∧ ΔQ_{f₀}(x, S) = 0`,
    `ΔR(x, S) = C_{f₁}(δ) - 2 * (f₁(y) ∧ f₁(δ))`. -/
theorem lemma13a_two_step_carry_free {w : Nat}
    (f0 f1 : BitVec w → BitVec w) (hf1 : ∀ u v, f1 (u ^^^ v) = f1 u ^^^ f1 v)
    (x S : BitVec w) (hcf : Q f0 x &&& deltaQ f0 x S = 0#w) :
    Q2 f0 f1 (x + S) - Q2 f0 f1 x =
      Cval f1 (deltaQ f0 x S) - 2#w * (f1 (Q f0 x) &&& f1 (deltaQ f0 x S)) := by
  rw [lemma13_Q2_eq_deltaQ]
  exact theorem10_carry_free f1 hf1 _ _ hcf

/-! ### 2. Theorem 2bis & Theorem 5 — 2-Term Query-Bit Formula and Exactly 4 Values -/

private theorem supp_and_xor_left {w : Nat} (a b c : BitVec w) :
    a &&& (b ^^^ c) = (a &&& b) ^^^ (a &&& c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> cases c.toNat.testBit i <;> rfl

private theorem bv_and_bitVal {w q : Nat} (hw : 0 < w) (hq : q < w) (y : BitVec w) :
    y &&& bitVal w q = if y.toNat.testBit q then bitVal w q else 0#w := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_and, Nat.testBit_and, bitVal_toNat hw, Nat.mod_eq_of_lt hq,
    Nat.testBit_two_pow]
  by_cases hqi : q = i
  · subst hqi
    cases hy : y.toNat.testBit q
    · simp
    · simp [bitVal_toNat hw, Nat.mod_eq_of_lt hq]
  · cases hy : y.toNat.testBit q
    · simp [hqi]
    · simp [bitVal_toNat hw, Nat.mod_eq_of_lt hq, hqi]

private theorem bitVal_and_zero_of_ne {w q1 q2 : Nat} (hw : 0 < w)
    (hq1 : q1 < w) (hq2 : q2 < w) (hne : q1 ≠ q2) :
    bitVal w q1 &&& bitVal w q2 = 0#w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, bitVal_toNat hw, bitVal_toNat hw,
    Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases h1 : q1 = i
  · subst h1; simp [Ne.symm hne]
  · simp [h1]

private theorem dropMSB_bitVal {w q : Nat} (hq : q < w - 1) :
    dropMSB (bitVal w q) = bitVal (w - 1) q := by
  apply BitVec.eq_of_toNat_eq
  rw [dropMSB_toNat, bitVal_toNat (by omega), bitVal_toNat (by omega),
    Nat.mod_eq_of_lt (by omega : q < w), Nat.mod_eq_of_lt hq]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hq)

private theorem ite_bitVal_testBit {m r q : Nat} (hm : 0 < m) (hr : r < m) (b : Bool) :
    (if b then bitVal m r else 0#m).toNat.testBit q = (b && decide (r = q)) := by
  cases b
  · simp
  · by_cases h : r = q
    · subst h; simp [bitVal_toNat hm, Nat.mod_eq_of_lt hr]
    · simp [bitVal_toNat hm, Nat.mod_eq_of_lt hr, h]

/-- **Theorem 2bis (Explicit 2-Term Query-Bit Formula):**
    When `f(2^p) = 2^{q₁} ⊕ 2^{q₂}` (`q₁ ≠ q₂`), for carry-free `x`, `ΔQ(x, 2^p)`
    depends only on the bits `f(x)_{q₁}` and `f(x)_{q₂}`. -/
theorem theorem2bis_explicit_two_term {w p q1 q2 : Nat} (hw : 0 < w)
    (hq1 : q1 < w) (hq2 : q2 < w) (hqne : q1 ≠ q2)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : f (bitVal w p) = bitVal w q1 ^^^ bitVal w q2)
    (x : BitVec w) (hcf : x &&& bitVal w p = 0#w) :
    deltaQ f x (bitVal w p) =
      Cval f (bitVal w p) -
        2#w * ((if (f x).toNat.testBit q1 then bitVal w q1 else 0#w) +
               (if (f x).toNat.testBit q2 then bitVal w q2 else 0#w)) := by
  rw [theorem10_carry_free f hf_xor x (bitVal w p) hcf, hf_bit,
    supp_and_xor_left, bv_and_bitVal hw hq1, bv_and_bitVal hw hq2]
  have hdisj :
      (if (f x).toNat.testBit q1 then bitVal w q1 else 0#w) &&&
      (if (f x).toNat.testBit q2 then bitVal w q2 else 0#w) = 0#w := by
    cases (f x).toNat.testBit q1 <;> cases (f x).toNat.testBit q2
    · simp
    · simp
    · simp
    · exact bitVal_and_zero_of_ne hw hq1 hq2 hqne
  rw [bv_add_eq_xor_of_and_eq_zero hdisj]

/-- **Theorem 5 (2-Bit Characterization):** For `q₁, q₂ < w - 1` (`q₁ ≠ q₂`) and carry-free `x, y`,
    `ΔQ(x, 2^p) = ΔQ(y, 2^p) ↔ f(x)_{q₁} = f(y)_{q₁} ∧ f(x)_{q₂} = f(y)_{q₂}`. -/
theorem theorem5_eq_iff_query_bits {w p q1 q2 : Nat} (hw : 1 ≤ w)
    (hq1 : q1 < w - 1) (hq2 : q2 < w - 1) (hqne : q1 ≠ q2)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : f (bitVal w p) = bitVal w q1 ^^^ bitVal w q2)
    (x y : BitVec w)
    (hx : x &&& bitVal w p = 0#w) (hy : y &&& bitVal w p = 0#w) :
    deltaQ f x (bitVal w p) = deltaQ f y (bitVal w p) ↔
      (f x).toNat.testBit q1 = (f y).toNat.testBit q1 ∧
      (f x).toNat.testBit q2 = (f y).toNat.testBit q2 := by
  have hw0 : 0 < w := by omega
  have hm0 : 0 < w - 1 := by omega
  have hdrop : ∀ u : BitVec w,
      dropMSB (f u &&& f (bitVal w p)) =
        (if (f u).toNat.testBit q1 then bitVal (w - 1) q1 else 0#(w - 1)) ^^^
        (if (f u).toNat.testBit q2 then bitVal (w - 1) q2 else 0#(w - 1)) := by
    intro u
    rw [hf_bit, supp_and_xor_left, bv_and_bitVal hw0 (by omega), bv_and_bitVal hw0 (by omega),
      dropMSB_xor]
    have hd0 : dropMSB (0#w) = 0#(w - 1) := by
      apply BitVec.eq_of_toNat_eq; simp [dropMSB_toNat]
    cases (f u).toNat.testBit q1 <;> cases (f u).toNat.testBit q2 <;>
      simp [dropMSB_bitVal hq1, dropMSB_bitVal hq2, hd0]
  rw [lemma14a_eq_iff hw f hf_xor x y (bitVal w p) hx hy, hdrop x, hdrop y]
  constructor
  · intro heq
    have hq1_eval := congrArg (fun z : BitVec (w - 1) => z.toNat.testBit q1) heq
    have hq2_eval := congrArg (fun z : BitVec (w - 1) => z.toNat.testBit q2) heq
    simp only [BitVec.toNat_xor, Nat.testBit_xor,
      ite_bitVal_testBit hm0 hq1, ite_bitVal_testBit hm0 hq2] at hq1_eval hq2_eval
    have hne' : q2 ≠ q1 := Ne.symm hqne
    simp only [decide_true, Bool.and_true, hqne, hne', decide_false,
      Bool.and_false, Bool.xor_false, Bool.false_xor] at hq1_eval hq2_eval
    exact ⟨hq1_eval, hq2_eval⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- **Theorem 5 (Range Surjectivity — Exactly 4 Distinct Outputs):**
    When all 4 carry-free inputs cover all 4 combinations of `(f(x)_{q₁}, f(x)_{q₂}) ∈ {0,1}²`,
    the image of `ΔQ(·, 2^p)` reaches exactly 4 distinct values. -/
theorem theorem5_four_distinct {w p q1 q2 : Nat} (hw : 1 ≤ w)
    (hq1 : q1 < w - 1) (hq2 : q2 < w - 1) (hqne : q1 ≠ q2)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : f (bitVal w p) = bitVal w q1 ^^^ bitVal w q2)
    (x00 x01 x10 x11 : BitVec w)
    (hcf00 : x00 &&& bitVal w p = 0#w) (hcf01 : x01 &&& bitVal w p = 0#w)
    (hcf10 : x10 &&& bitVal w p = 0#w) (hcf11 : x11 &&& bitVal w p = 0#w)
    (hb00 : (f x00).toNat.testBit q1 = false ∧ (f x00).toNat.testBit q2 = false)
    (hb01 : (f x01).toNat.testBit q1 = false ∧ (f x01).toNat.testBit q2 = true)
    (hb10 : (f x10).toNat.testBit q1 = true ∧ (f x10).toNat.testBit q2 = false)
    (hb11 : (f x11).toNat.testBit q1 = true ∧ (f x11).toNat.testBit q2 = true) :
    (distinctList ([x00, x01, x10, x11].map (fun x => deltaQ f x (bitVal w p)))).length = 4 := by
  let g := fun x => deltaQ f x (bitVal w p)
  have hne : ∀ u v, u &&& bitVal w p = 0#w → v &&& bitVal w p = 0#w →
      ((f u).toNat.testBit q1 ≠ (f v).toNat.testBit q1 ∨
       (f u).toNat.testBit q2 ≠ (f v).toNat.testBit q2) → g u ≠ g v := by
    intro u v hu hv hdiff heq
    have ⟨h1, h2⟩ := (theorem5_eq_iff_query_bits hw hq1 hq2 hqne f hf_xor hf_bit u v hu hv).mp heq
    rcases hdiff with d1 | d2
    · exact d1 h1
    · exact d2 h2
  have h01 : g x00 ≠ g x01 := hne x00 x01 hcf00 hcf01 (Or.inr (by rw [hb00.2, hb01.2]; decide))
  have h02 : g x00 ≠ g x10 := hne x00 x10 hcf00 hcf10 (Or.inl (by rw [hb00.1, hb10.1]; decide))
  have h03 : g x00 ≠ g x11 := hne x00 x11 hcf00 hcf11 (Or.inl (by rw [hb00.1, hb11.1]; decide))
  have h12 : g x01 ≠ g x10 := hne x01 x10 hcf01 hcf10 (Or.inl (by rw [hb01.1, hb10.1]; decide))
  have h13 : g x01 ≠ g x11 := hne x01 x11 hcf01 hcf11 (Or.inl (by rw [hb01.1, hb11.1]; decide))
  have h23 : g x10 ≠ g x11 := hne x10 x11 hcf10 hcf11 (Or.inr (by rw [hb10.2, hb11.2]; decide))
  change (distinctList [g x00, g x01, g x10, g x11]).length = 4
  simp [distinctList, h01, h02, h03, h12, h13, h23]

/-! ### 3. Lemma 19 & Corollary 19a — `v₂` Valuation Shift (General `w`-bit & SHA-256) -/

/-- **Lemma 19 (2-Term General Valuation Shift):**
    When `a < b ≤ v₂(S)`, right-shifting produces no wrap-around and
    `v₂((S / 2^a) ⊕ (S / 2^b)) = v₂(S) - b`. -/
theorem lemma19_v2_two_term {w a b : Nat} (hab : a < b)
    {S : BitVec w} (hS : S ≠ 0#w) (hge : b ≤ v2 S.toNat) :
    let qa := BitVec.ofNat w (S.toNat / 2 ^ a)
    let qb := BitVec.ofNat w (S.toNat / 2 ^ b)
    (qa ^^^ qb) ≠ 0#w ∧ v2 (qa ^^^ qb).toNat = v2 S.toNat - b := by
  dsimp only
  obtain ⟨m, hm⟩ := v2_spec (bv_toNat_ne_zero hS)
  let s := v2 S.toNat
  have hqa_nat : S.toNat / 2 ^ a = 2 ^ (s - a) * (2 * m + 1) := by
    have h1 : S.toNat = 2 ^ a * (2 ^ (s - a) * (2 * m + 1)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      have hs : a + (s - a) = s := by omega
      rw [hs]; exact hm
    rw [h1, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
  have hqb_nat : S.toNat / 2 ^ b = 2 ^ (s - b) * (2 * m + 1) := by
    have h1 : S.toNat = 2 ^ b * (2 ^ (s - b) * (2 * m + 1)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      have hs : b + (s - b) = s := by omega
      rw [hs]; exact hm
    rw [h1, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
  have hqa_lt : S.toNat / 2 ^ a < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) S.isLt
  have hqb_lt : S.toNat / 2 ^ b < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) S.isLt
  have hxor_toNat :
      (BitVec.ofNat w (S.toNat / 2 ^ a) ^^^ BitVec.ofNat w (S.toNat / 2 ^ b)).toNat =
      (S.toNat / 2 ^ a) ^^^ (S.toNat / 2 ^ b) := by
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hqa_lt, Nat.mod_eq_of_lt hqb_lt]
  let k := s - b
  have hqa_mod : (S.toNat / 2 ^ a) % 2 ^ (k + 1) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [hqa_nat]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ s - a)) (Nat.dvd_mul_right _ _)
  have hqb_mod : (S.toNat / 2 ^ b) % 2 ^ (k + 1) = 2 ^ k := by
    have hqb_ne : S.toNat / 2 ^ b ≠ 0 := by
      rw [hqb_nat]
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
    exact mod_pow_succ_of_v2_eq hqb_ne (by rw [hqb_nat]; exact v2_unique k m)
  have hmod :
      (BitVec.ofNat w (S.toNat / 2 ^ a) ^^^ BitVec.ofNat w (S.toNat / 2 ^ b)).toNat % 2 ^ (k + 1) =
      2 ^ k := by
    rw [hxor_toNat, Nat.xor_mod_two_pow, hqa_mod, hqb_mod]
    simp
  have ⟨hne, hv⟩ := v2_eq_of_mod_pow_succ hmod
  exact ⟨fun h0 => hne (by rw [h0]; rfl), hv⟩

/-- **Lemma 19 (3-Term General Valuation Shift):**
    When `a < b < c ≤ v₂(S)`, `v₂((S / 2^a) ⊕ (S / 2^b) ⊕ (S / 2^c)) = v₂(S) - c`. -/
theorem lemma19_v2_three_term {w a b c : Nat} (hab : a < b) (hbc : b < c)
    {S : BitVec w} (hS : S ≠ 0#w) (hge : c ≤ v2 S.toNat) :
    let qa := BitVec.ofNat w (S.toNat / 2 ^ a)
    let qb := BitVec.ofNat w (S.toNat / 2 ^ b)
    let qc := BitVec.ofNat w (S.toNat / 2 ^ c)
    (qa ^^^ qb ^^^ qc) ≠ 0#w ∧ v2 (qa ^^^ qb ^^^ qc).toNat = v2 S.toNat - c := by
  dsimp only
  obtain ⟨m, hm⟩ := v2_spec (bv_toNat_ne_zero hS)
  let s := v2 S.toNat
  have hdiv : ∀ r, r ≤ s → S.toNat / 2 ^ r = 2 ^ (s - r) * (2 * m + 1) := by
    intro r hr
    have h1 : S.toNat = 2 ^ r * (2 ^ (s - r) * (2 * m + 1)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      have hs : r + (s - r) = s := by omega
      rw [hs]; exact hm
    rw [h1, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
  have hqa_nat := hdiv a (by omega)
  have hqb_nat := hdiv b (by omega)
  have hqc_nat := hdiv c hge
  have hqa_lt : S.toNat / 2 ^ a < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) S.isLt
  have hqb_lt : S.toNat / 2 ^ b < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) S.isLt
  have hqc_lt : S.toNat / 2 ^ c < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) S.isLt
  have hxor_toNat :
      (BitVec.ofNat w (S.toNat / 2 ^ a) ^^^
       BitVec.ofNat w (S.toNat / 2 ^ b) ^^^
       BitVec.ofNat w (S.toNat / 2 ^ c)).toNat =
      (S.toNat / 2 ^ a) ^^^ (S.toNat / 2 ^ b) ^^^ (S.toNat / 2 ^ c) := by
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hqa_lt, Nat.mod_eq_of_lt hqb_lt, Nat.mod_eq_of_lt hqc_lt]
  let k := s - c
  have hqa_mod : (S.toNat / 2 ^ a) % 2 ^ (k + 1) = 0 := by
    apply Nat.mod_eq_zero_of_dvd; rw [hqa_nat]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ s - a)) (Nat.dvd_mul_right _ _)
  have hqb_mod : (S.toNat / 2 ^ b) % 2 ^ (k + 1) = 0 := by
    apply Nat.mod_eq_zero_of_dvd; rw [hqb_nat]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ s - b)) (Nat.dvd_mul_right _ _)
  have hqc_mod : (S.toNat / 2 ^ c) % 2 ^ (k + 1) = 2 ^ k := by
    have hqc_ne : S.toNat / 2 ^ c ≠ 0 := by
      rw [hqc_nat]
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
    exact mod_pow_succ_of_v2_eq hqc_ne (by rw [hqc_nat]; exact v2_unique k m)
  have hmod :
      (BitVec.ofNat w (S.toNat / 2 ^ a) ^^^
       BitVec.ofNat w (S.toNat / 2 ^ b) ^^^
       BitVec.ofNat w (S.toNat / 2 ^ c)).toNat % 2 ^ (k + 1) = 2 ^ k := by
    rw [hxor_toNat, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, hqa_mod, hqb_mod, hqc_mod]
    simp
  have ⟨hne, hv⟩ := v2_eq_of_mod_pow_succ hmod
  exact ⟨fun h0 => hne (by rw [h0]; rfl), hv⟩

/-! #### 32-Bit Wrap-Free Rotation Bridges and SHA-256 Corollary 19a -/

private theorem bv32_shl_zero_of_v2_ge {S : BitVec 32} {r : Nat}
    (hr : r ≤ 32) (hS : S ≠ 0#32) (hge : r ≤ v2 S.toNat) :
    S <<< (32 - r) = 0#32 := by
  obtain ⟨t, ht⟩ := pow_two_dvd_of_le_v2 (bv_toNat_ne_zero hS) hge
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.zero_mod]
  have hpow : 2 ^ r * 2 ^ (32 - r) = 2 ^ 32 := by
    rw [← Nat.pow_add]; congr 1; omega
  have heq : S.toNat * 2 ^ (32 - r) = 2 ^ 32 * t := by
    rw [ht]
    calc
      2 ^ r * t * 2 ^ (32 - r) = (2 ^ r * 2 ^ (32 - r)) * t := by ac_rfl
      _ = 2 ^ 32 * t := by rw [hpow]
  rw [heq]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right (2 ^ 32) t)

private theorem bv32_eq_ofNat_div {S y : BitVec 32} {r : Nat}
    (hr1 : 1 ≤ r) (hr2 : r < 32)
    (hylt : y < BitVec.ofNat 32 (2 ^ (32 - r))) (hshl : y <<< r = S) :
    y = BitVec.ofNat 32 (S.toNat / 2 ^ r) := by
  have hpow_lt : 2 ^ (32 - r) < 2 ^ 32 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hylt_nat : y.toNat < 2 ^ (32 - r) := by
    have h1 : y.toNat < (BitVec.ofNat 32 (2 ^ (32 - r))).toNat := hylt
    simpa [Nat.mod_eq_of_lt hpow_lt] using h1
  have hmul_lt : y.toNat * 2 ^ r < 2 ^ 32 := by
    have hle : y.toNat + 1 ≤ 2 ^ (32 - r) := hylt_nat
    have hmul_le : 2 ^ r * (y.toNat + 1) ≤ 2 ^ r * 2 ^ (32 - r) :=
      Nat.mul_le_mul_left (2 ^ r) hle
    have hpow : 2 ^ r * 2 ^ (32 - r) = 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ r) y.toNat, hpow] at hmul_le
    omega
  have hS_nat : S.toNat = y.toNat * 2 ^ r := by
    have h1 := congrArg BitVec.toNat hshl
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h1
    rw [Nat.mod_eq_of_lt hmul_lt] at h1
    exact h1.symm
  have hdiv : S.toNat / 2 ^ r = y.toNat := by
    rw [hS_nat, Nat.mul_comm, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
  apply BitVec.eq_of_toNat_eq
  rw [hdiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.isLt]

private theorem rotR_2_nw (S : BitVec 32) (h : S <<< 30 = 0#32) :
    (S.rotateRight 2) <<< 2 = S ∧ S.rotateRight 2 < 0x40000000#32 := by bv_decide
private theorem rotR_6_nw (S : BitVec 32) (h : S <<< 26 = 0#32) :
    (S.rotateRight 6) <<< 6 = S ∧ S.rotateRight 6 < 0x04000000#32 := by bv_decide
private theorem rotR_7_nw (S : BitVec 32) (h : S <<< 25 = 0#32) :
    (S.rotateRight 7) <<< 7 = S ∧ S.rotateRight 7 < 0x02000000#32 := by bv_decide
private theorem rotR_11_nw (S : BitVec 32) (h : S <<< 21 = 0#32) :
    (S.rotateRight 11) <<< 11 = S ∧ S.rotateRight 11 < 0x00200000#32 := by bv_decide
private theorem rotR_13_nw (S : BitVec 32) (h : S <<< 19 = 0#32) :
    (S.rotateRight 13) <<< 13 = S ∧ S.rotateRight 13 < 0x00080000#32 := by bv_decide
private theorem rotR_18_nw (S : BitVec 32) (h : S <<< 14 = 0#32) :
    (S.rotateRight 18) <<< 18 = S ∧ S.rotateRight 18 < 0x00004000#32 := by bv_decide
private theorem rotR_22_nw (S : BitVec 32) (h : S <<< 10 = 0#32) :
    (S.rotateRight 22) <<< 22 = S ∧ S.rotateRight 22 < 0x00000400#32 := by bv_decide
private theorem rotR_25_nw (S : BitVec 32) (h : S <<< 7 = 0#32) :
    (S.rotateRight 25) <<< 25 = S ∧ S.rotateRight 25 < 0x00000080#32 := by bv_decide

/-- **Corollary 19a (`ROTR 7 ⊕ ROTR 18`):** When `v₂(S) ≥ 18` and `x ∧ S = 0`,
    `v₂(ΔQ(x, S)) = v₂(S) - 18` (`EXACT`). -/
theorem corollary19a_rot7_18 {S x : BitVec 32}
    (hS : S ≠ 0#32) (hge : 18 ≤ v2 S.toNat) (hcf : x &&& S = 0#32) :
    deltaQ rot7_18 x S ≠ 0#32 ∧ v2 (deltaQ rot7_18 x S).toNat = v2 S.toNat - 18 := by
  have ⟨h7s, h7l⟩ := rotR_7_nw S (bv32_shl_zero_of_v2_ge (r := 7) (by decide) hS (by omega))
  have ⟨h18s, h18l⟩ := rotR_18_nw S (bv32_shl_zero_of_v2_ge (r := 18) (by decide) hS hge)
  have hf_eq : rot7_18 S =
      BitVec.ofNat 32 (S.toNat / 2 ^ 7) ^^^ BitVec.ofNat 32 (S.toNat / 2 ^ 18) := by
    unfold rot7_18
    rw [bv32_eq_ofNat_div (r := 7) (by decide) (by decide) h7l h7s,
      bv32_eq_ofNat_div (r := 18) (by decide) (by decide) h18l h18s]
  have ⟨hfS, hvf⟩ := lemma19_v2_two_term (a := 7) (b := 18) (by decide) hS hge
  rw [← hf_eq] at hfS hvf
  have ⟨hdq_ne, hdq_v⟩ := theorem12b_exact rot7_18 rot7_18_xor x S hcf hS hfS (by omega)
  exact ⟨hdq_ne, by rw [hdq_v, hvf]; omega⟩

/-- **Corollary 19a (SHA-256 `Σ₀`):** When `v₂(S) ≥ 22` and `x ∧ S = 0`,
    `v₂(ΔQ_Σ₀(x, S)) = v₂(S) - 22` (`EXACT`). -/
theorem corollary19a_Sigma0 {S x : BitVec 32}
    (hS : S ≠ 0#32) (hge : 22 ≤ v2 S.toNat) (hcf : x &&& S = 0#32) :
    deltaQ Sigma0 x S ≠ 0#32 ∧ v2 (deltaQ Sigma0 x S).toNat = v2 S.toNat - 22 := by
  have ⟨h2s, h2l⟩ := rotR_2_nw S (bv32_shl_zero_of_v2_ge (r := 2) (by decide) hS (by omega))
  have ⟨h13s, h13l⟩ := rotR_13_nw S (bv32_shl_zero_of_v2_ge (r := 13) (by decide) hS (by omega))
  have ⟨h22s, h22l⟩ := rotR_22_nw S (bv32_shl_zero_of_v2_ge (r := 22) (by decide) hS hge)
  have hf_eq : Sigma0 S =
      BitVec.ofNat 32 (S.toNat / 2 ^ 2) ^^^
      BitVec.ofNat 32 (S.toNat / 2 ^ 13) ^^^
      BitVec.ofNat 32 (S.toNat / 2 ^ 22) := by
    unfold Sigma0
    rw [bv32_eq_ofNat_div (r := 2) (by decide) (by decide) h2l h2s,
      bv32_eq_ofNat_div (r := 13) (by decide) (by decide) h13l h13s,
      bv32_eq_ofNat_div (r := 22) (by decide) (by decide) h22l h22s]
  have ⟨hfS, hvf⟩ := lemma19_v2_three_term (a := 2) (b := 13) (c := 22)
    (by decide) (by decide) hS hge
  rw [← hf_eq] at hfS hvf
  have ⟨hdq_ne, hdq_v⟩ := theorem12b_exact Sigma0 Sigma0_xor x S hcf hS hfS (by omega)
  exact ⟨hdq_ne, by rw [hdq_v, hvf]; omega⟩

/-- **Corollary 19a (SHA-256 `Σ₁`):** When `v₂(S) ≥ 25` and `x ∧ S = 0`,
    `v₂(ΔQ_Σ₁(x, S)) = v₂(S) - 25` (`EXACT`). -/
theorem corollary19a_Sigma1 {S x : BitVec 32}
    (hS : S ≠ 0#32) (hge : 25 ≤ v2 S.toNat) (hcf : x &&& S = 0#32) :
    deltaQ Sigma1 x S ≠ 0#32 ∧ v2 (deltaQ Sigma1 x S).toNat = v2 S.toNat - 25 := by
  have ⟨h6s, h6l⟩ := rotR_6_nw S (bv32_shl_zero_of_v2_ge (r := 6) (by decide) hS (by omega))
  have ⟨h11s, h11l⟩ := rotR_11_nw S (bv32_shl_zero_of_v2_ge (r := 11) (by decide) hS (by omega))
  have ⟨h25s, h25l⟩ := rotR_25_nw S (bv32_shl_zero_of_v2_ge (r := 25) (by decide) hS hge)
  have hf_eq : Sigma1 S =
      BitVec.ofNat 32 (S.toNat / 2 ^ 6) ^^^
      BitVec.ofNat 32 (S.toNat / 2 ^ 11) ^^^
      BitVec.ofNat 32 (S.toNat / 2 ^ 25) := by
    unfold Sigma1
    rw [bv32_eq_ofNat_div (r := 6) (by decide) (by decide) h6l h6s,
      bv32_eq_ofNat_div (r := 11) (by decide) (by decide) h11l h11s,
      bv32_eq_ofNat_div (r := 25) (by decide) (by decide) h25l h25s]
  have ⟨hfS, hvf⟩ := lemma19_v2_three_term (a := 6) (b := 11) (c := 25)
    (by decide) (by decide) hS hge
  rw [← hf_eq] at hfS hvf
  have ⟨hdq_ne, hdq_v⟩ := theorem12b_exact Sigma1 Sigma1_xor x S hcf hS hfS (by omega)
  exact ⟨hdq_ne, by rw [hdq_v, hvf]; omega⟩

/-! ### 4. Lemma 23 — 3-Term `max_gap` Formula and SHA-256 `Σ₀ → 11`, `Σ₁ → 13` -/

/-- Lowest active bit position of a 3-term rotation: `min((p-a), (p-b), (p-c)) mod n`. -/
def ladderF3 (n a b c p : Nat) : Nat :=
  min (circSub n p a) (min (circSub n p b) (circSub n p c))

/-- 3-term circular maximum gap formula: `max(b - a, c - b, n + a - c) - 1`. -/
def maxGap3 (n a b c : Nat) : Nat :=
  max (b - a) (max (c - b) (n + a - c)) - 1

/-- **Lemma 23 (Upper Bound):** For `0 < a < b < c < n` and every `p < n`,
    `ladderF3 n a b c p ≤ maxGap3 n a b c`. -/
theorem lemma23_le_maxGap3 {n a b c p : Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < n) (hp : p < n) :
    ladderF3 n a b c p ≤ maxGap3 n a b c := by
  unfold ladderF3 maxGap3
  by_cases h1 : p < a
  · rw [circSub_of_lt (by omega) h1, circSub_of_lt (by omega) (by omega),
      circSub_of_lt hc (by omega)]
    omega
  · by_cases h2 : p < b
    · rw [circSub_of_ge hp (by omega), circSub_of_lt (by omega) h2,
        circSub_of_lt hc (by omega)]
      omega
    · by_cases h3 : p < c
      · rw [circSub_of_ge hp (by omega), circSub_of_ge hp (by omega),
          circSub_of_lt hc h3]
        omega
      · rw [circSub_of_ge hp (by omega), circSub_of_ge hp (by omega),
          circSub_of_ge hp (by omega)]
        omega

/-- **Lemma 23 (Sharpness):** There exists a `p < n` achieving the value `maxGap3 n a b c`. -/
theorem lemma23_attained_maxGap3 {n a b c : Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < n) :
    ∃ p, p < n ∧ ladderF3 n a b c p = maxGap3 n a b c := by
  unfold ladderF3 maxGap3
  by_cases h1 : c - b ≤ b - a ∧ n + a - c ≤ b - a
  · refine ⟨b - 1, by omega, ?_⟩
    rw [circSub_of_ge (by omega) (by omega), circSub_of_lt (by omega) (by omega),
      circSub_of_lt hc (by omega)]
    omega
  · by_cases h2 : n + a - c ≤ c - b
    · refine ⟨c - 1, by omega, ?_⟩
      rw [circSub_of_ge (by omega) (by omega), circSub_of_ge (by omega) (by omega),
        circSub_of_lt hc (by omega)]
      omega
    · refine ⟨a - 1, by omega, ?_⟩
      rw [circSub_of_lt (by omega) (by omega), circSub_of_lt (by omega) (by omega),
        circSub_of_lt hc (by omega)]
      omega

private theorem lemma23_sha256_check :
    (∀ p : Fin 32, Sigma0 (1#32 <<< p.val) ≠ 0#32 ∧
      v2Aux 32 (Sigma0 (1#32 <<< p.val)).toNat = ladderF3 32 2 13 22 p.val ∧
      min p.val (v2Aux 32 (Sigma0 (1#32 <<< p.val)).toNat) ≤ 10) ∧
    (∀ p : Fin 32, Sigma1 (1#32 <<< p.val) ≠ 0#32 ∧
      v2Aux 32 (Sigma1 (1#32 <<< p.val)).toNat = ladderF3 32 6 11 25 p.val ∧
      min p.val (v2Aux 32 (Sigma1 (1#32 <<< p.val)).toNat) ≤ 13) ∧
    maxGap3 32 2 13 22 = 11 ∧ maxGap3 32 6 11 25 = 13 ∧
    v2Aux 32 (Sigma0 (1#32 <<< 1)).toNat = 11 ∧
    v2Aux 32 (Sigma1 (1#32 <<< 24)).toNat = 13 := by
  decide

/-- **Lemma 23 (SHA-256 `Σ₀` and `Σ₁` Maximum Gap & Single-Bit Extinction Ceiling):**
    - `max_p v₂(Σ₀(2^p)) = 11` (`p = 1`) and single-bit carry-free `v₂(ΔQ_Σ₀) ≤ 10` (`2048 ∤ ΔQ_Σ₀`)
    - `max_p v₂(Σ₁(2^p)) = 13` (`p = 24`) and single-bit carry-free `v₂(ΔQ_Σ₁) ≤ 13` (`16384 ∤ ΔQ_Σ₁`). -/
theorem lemma23_Sigma0_max_and_extinction (p : Fin 32) (x : BitVec 32)
    (hcf : x &&& (1#32 <<< p.val) = 0#32) :
    v2 (Sigma0 (1#32 <<< p.val)).toNat ≤ 11 ∧
    v2 (Sigma0 (1#32 <<< 1)).toNat = 11 ∧
    v2 (deltaQ Sigma0 x (1#32 <<< p.val)).toNat ≤ 10 ∧
    ¬ (2048 ∣ (deltaQ Sigma0 x (1#32 <<< p.val)).toNat) := by
  have ⟨hfS, hv, hle10⟩ := lemma23_sha256_check.1 p
  have h1ne : Sigma0 (1#32 <<< 1) ≠ 0#32 := (lemma23_sha256_check.1 ⟨1, by decide⟩).1
  have hv1 : v2 (Sigma0 (1#32 <<< 1)).toNat = 11 := by
    rw [← v2Aux32_eq_v2 h1ne]; exact lemma23_sha256_check.2.2.2.2.1
  rw [v2Aux32_eq_v2 hfS] at hv hle10
  have hle11 : v2 (Sigma0 (1#32 <<< p.val)).toNat ≤ 11 := by
    rw [hv, ← lemma23_sha256_check.2.2.1]
    exact lemma23_le_maxGap3 (by decide) (by decide) (by decide) (by decide) p.isLt
  have ⟨hdq_ne, hdq_v⟩ := theorem23_Sigma0 p x hcf
  refine ⟨hle11, hv1, by omega, ?_⟩
  intro hdvd
  have h2048 : (2048 : Nat) = 2 ^ 11 := by decide
  rw [h2048] at hdvd
  have hge := le_v2_of_pow_two_dvd (bv_toNat_ne_zero hdq_ne) hdvd
  omega

theorem lemma23_Sigma1_max_and_extinction (p : Fin 32) (x : BitVec 32)
    (hcf : x &&& (1#32 <<< p.val) = 0#32) :
    v2 (Sigma1 (1#32 <<< p.val)).toNat ≤ 13 ∧
    v2 (Sigma1 (1#32 <<< 24)).toNat = 13 ∧
    v2 (deltaQ Sigma1 x (1#32 <<< p.val)).toNat ≤ 13 ∧
    ¬ (16384 ∣ (deltaQ Sigma1 x (1#32 <<< p.val)).toNat) := by
  have ⟨hfS, hv, hle13⟩ := lemma23_sha256_check.2.1 p
  have h24ne : Sigma1 (1#32 <<< 24) ≠ 0#32 := (lemma23_sha256_check.2.1 ⟨24, by decide⟩).1
  have hv24 : v2 (Sigma1 (1#32 <<< 24)).toNat = 13 := by
    rw [← v2Aux32_eq_v2 h24ne]; exact lemma23_sha256_check.2.2.2.2.2
  rw [v2Aux32_eq_v2 hfS] at hv hle13
  have hle13' : v2 (Sigma1 (1#32 <<< p.val)).toNat ≤ 13 := by
    rw [hv, ← lemma23_sha256_check.2.2.2.1]
    exact lemma23_le_maxGap3 (by decide) (by decide) (by decide) (by decide) p.isLt
  have ⟨hdq_ne, hdq_v⟩ := theorem23_Sigma1 p x hcf
  refine ⟨hle13', hv24, by omega, ?_⟩
  intro hdvd
  have h16384 : (16384 : Nat) = 2 ^ 14 := by decide
  rw [h16384] at hdvd
  have hge := le_v2_of_pow_two_dvd (bv_toNat_ne_zero hdq_ne) hdvd
  omega

/-! ### 5. Theorem B4 Additional Verification — Weight `w = 31` (`S = ¬(2^p)`, 32 Cases) -/

/-- **B4 (`w = 31`, `Q_Σ₀`):** For all 32 weight-31 masks, `rank(L_S) ≥ 3`. -/
theorem B4_weight31_Sigma0_ge_3 :
    ∀ p : Fin 32, 3 ≤ gf2Rank (secDerivRows (Q Sigma0) (~~~(1#32 <<< p.val))) := by
  decide +kernel

/-- **B4 (`w = 31`, `Q_Σ₁`):** For all 32 weight-31 masks, `rank(L_S) ≥ 3`. -/
theorem B4_weight31_Sigma1_ge_3 :
    ∀ p : Fin 32, 3 ≤ gf2Rank (secDerivRows (Q Sigma1) (~~~(1#32 <<< p.val))) := by
  decide +kernel

end ShadowNAF