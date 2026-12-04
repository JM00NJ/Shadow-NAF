-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Theorem7_29

namespace ShadowNAF

/-! ### 1. `bitVal` and 2-adic / XOR Auxiliary Infrastructure (Arbitrary `w`-bit) -/

/-- Singleton bit mask at position `p mod w` in a `w`-bit word: `2^(p mod w)`. -/
def bitVal (w p : Nat) : BitVec w :=
  BitVec.ofNat w (2 ^ (p % w))

theorem bitVal_mod (w p : Nat) : bitVal w (p % w) = bitVal w p := by
  unfold bitVal
  rw [Nat.mod_mod]

theorem bitVal_toNat {w : Nat} (hw : 0 < w) (p : Nat) :
    (bitVal w p).toNat = 2 ^ (p % w) := by
  have hlt : p % w < w := Nat.mod_lt p hw
  have hpow : 2 ^ (p % w) < 2 ^ w := Nat.pow_lt_pow_right (by decide) hlt
  simp [bitVal, Nat.mod_eq_of_lt hpow]

theorem bitVal_ne_zero {w : Nat} (hw : 0 < w) (p : Nat) : bitVal w p ≠ 0#w := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [bitVal_toNat hw] at hn
  simp at hn

private theorem two_pow_inj {x y : Nat} (h : 2 ^ x = 2 ^ y) : x = y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ y' =>
      have : 0 < 2 ^ y' := Nat.pow_pos (by decide)
      rw [Nat.pow_zero, Nat.pow_succ'] at h
      omega
  | succ x' ih =>
    cases y with
    | zero =>
      have : 0 < 2 ^ x' := Nat.pow_pos (by decide)
      rw [Nat.pow_zero, Nat.pow_succ'] at h
      omega
    | succ y' =>
      have hx : 2 ^ (x' + 1) = 2 * 2 ^ x' := by rw [Nat.pow_succ']
      have hy : 2 ^ (y' + 1) = 2 * 2 ^ y' := by rw [Nat.pow_succ']
      have h' : 2 ^ x' = 2 ^ y' := by omega
      exact congrArg Nat.succ (ih h')

theorem bitVal_inj {w : Nat} (hw : 0 < w) {u v : Nat}
    (h : bitVal w u = bitVal w v) : u % w = v % w := by
  have hn := congrArg BitVec.toNat h
  rw [bitVal_toNat hw, bitVal_toNat hw] at hn
  exact two_pow_inj hn

private theorem two_pow_and_zero_of_lt (x y : Nat) (hlt : x < y) :
    (2 ^ x &&& 2 ^ y) = 0 := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => omega
    | succ y' =>
      have hy : 2 ^ (y' + 1) = 2 * 2 ^ y' := by rw [Nat.pow_succ']
      have hdiv : (1 &&& 2 ^ (y' + 1)) / 2 = 0 := by
        rw [← Nat.pow_one 2, Nat.and_div_two_pow]
        simp
      have hmod : (1 &&& 2 ^ (y' + 1)) % 2 = 0 := by
        rw [← Nat.pow_one 2, Nat.and_mod_two_pow, Nat.pow_one]
        have hmy : 2 ^ (y' + 1) % 2 = 0 := by omega
        rw [hmy] ; rfl
      rw [Nat.pow_zero]
      omega
  | succ x' ih =>
    cases y with
    | zero => omega
    | succ y' =>
      have ih' := ih y' (by omega)
      have hx : 2 ^ (x' + 1) = 2 * 2 ^ x' := by rw [Nat.pow_succ']
      have hy : 2 ^ (y' + 1) = 2 * 2 ^ y' := by rw [Nat.pow_succ']
      have hd : (2 ^ (x' + 1) &&& 2 ^ (y' + 1)) / 2 = 0 := by
        rw [← Nat.pow_one 2, Nat.and_div_two_pow, Nat.pow_one]
        have hdx : 2 ^ (x' + 1) / 2 = 2 ^ x' := by omega
        have hdy : 2 ^ (y' + 1) / 2 = 2 ^ y' := by omega
        rw [hdx, hdy, ih']
      have hm : (2 ^ (x' + 1) &&& 2 ^ (y' + 1)) % 2 = 0 := by
        rw [← Nat.pow_one 2, Nat.and_mod_two_pow, Nat.pow_one]
        have hmx : 2 ^ (x' + 1) % 2 = 0 := by omega
        have hmy : 2 ^ (y' + 1) % 2 = 0 := by omega
        rw [hmx, hmy] ;rfl
      omega

theorem two_pow_xor_eq_add_of_lt {x y : Nat} (hlt : x < y) :
    (2 ^ x ^^^ 2 ^ y) = 2 ^ x + 2 ^ y := by
  have h := nat_xor_add_two_and (2 ^ x) (2 ^ y)
  rw [two_pow_and_zero_of_lt x y hlt] at h
  omega

theorem v2_bitVal {w : Nat} (hw : 0 < w) (p : Nat) :
    v2 (bitVal w p).toNat = p % w := by
  rw [bitVal_toNat hw]
  have h : 2 ^ (p % w) = 2 ^ (p % w) * (2 * 0 + 1) := by simp
  rw [h]
  exact v2_unique (p % w) 0

theorem v2_bitVal_xor {w : Nat} (hw : 0 < w) {u v : Nat}
    (hu : u < w) (hv : v < w) (hne : u ≠ v) :
    (bitVal w u ^^^ bitVal w v) ≠ 0#w ∧
    v2 (bitVal w u ^^^ bitVal w v).toNat = min u v := by
  have haux : ∀ a b : Nat, a < b → b < w →
      (bitVal w a ^^^ bitVal w b) ≠ 0#w ∧
      v2 (bitVal w a ^^^ bitVal w b).toNat = a := by
    intro a b hab hb
    have ha : a < w := Nat.lt_trans hab hb
    have htoNat : (bitVal w a ^^^ bitVal w b).toNat = 2 ^ a + 2 ^ b := by
      rw [BitVec.toNat_xor, bitVal_toNat hw, bitVal_toNat hw,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, two_pow_xor_eq_add_of_lt hab]
    have hne0 : (bitVal w a ^^^ bitVal w b) ≠ 0#w := by
      intro h0
      have hn : 2 ^ a + 2 ^ b = 0 := by
        calc
          2 ^ a + 2 ^ b = (bitVal w a ^^^ bitVal w b).toNat := htoNat.symm
          _ = (0#w).toNat := congrArg BitVec.toNat h0
          _ = 0 := by simp
      have hpos : 0 < 2 ^ a + 2 ^ b := Nat.add_pos_left (Nat.pow_pos (by decide)) (2 ^ b)
      exact Nat.ne_of_gt hpos hn
    let d := b - a - 1
    have hbeq : b = a + (d + 1) := by omega
    have hpow_b : 2 ^ b = 2 ^ a * (2 * 2 ^ d) := by
      rw [hbeq, Nat.pow_add, Nat.pow_succ']
    have hdecomp : 2 ^ a + 2 ^ b = 2 ^ a * (2 * 2 ^ d + 1) := by
      calc
        2 ^ a + 2 ^ b = 2 ^ a * 1 + 2 ^ a * (2 * 2 ^ d) := by
          rw [Nat.mul_one, hpow_b]
        _ = 2 ^ a * (1 + 2 * 2 ^ d) := (Nat.mul_add _ _ _).symm
        _ = 2 ^ a * (2 * 2 ^ d + 1) := by rw [Nat.add_comm 1]
    refine ⟨hne0, ?_⟩
    rw [htoNat, hdecomp]
    exact v2_unique a (2 ^ d)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have ⟨h1, h2⟩ := haux u v hlt hv
    exact ⟨h1, h2.trans (Nat.min_eq_left (Nat.le_of_lt hlt)).symm⟩
  · have ⟨h1, h2⟩ := haux v u hgt hu
    rw [BitVec.xor_comm] at h1 h2
    exact ⟨h1, h2.trans (Nat.min_eq_right (Nat.le_of_lt hgt)).symm⟩

private theorem two_pow_div_two_pow_mod_two (e k : Nat) :
    (2 ^ e / 2 ^ k) % 2 = if e = k then 1 else 0 := by
  split
  · rename_i hek
    subst hek
    have hpos : 0 < 2 ^ e := Nat.pow_pos (by decide)
    rw [Nat.div_self hpos]
  · rename_i hek
    rcases Nat.lt_or_gt_of_ne hek with hlt | hgt
    · have hpow : 2 ^ e < 2 ^ k := Nat.pow_lt_pow_right (by decide) hlt
      rw [Nat.div_eq_of_lt hpow]
    · let d := e - k - 1
      have heq : e = k + (d + 1) := by omega
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hmul : 2 ^ e = 2 ^ k * (2 * 2 ^ d) := by
        rw [heq, Nat.pow_add, Nat.pow_succ']
      rw [hmul, Nat.mul_div_right _ hpos]
      omega

private theorem xor_div_pow_mod_two (a b k : Nat) :
    ((a ^^^ b) / 2 ^ k) % 2 = ((a / 2 ^ k) % 2) ^^^ ((b / 2 ^ k) % 2) := by
  rw [Nat.xor_div_two_pow, ← Nat.pow_one 2, Nat.xor_mod_two_pow]

private theorem bool_xor_four_13 {a b c : Bool} (h : (((a ^^ b) ^^ a) ^^ c) = false) :
    (b ^^ c) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem bool_xor_four_14 {a b c : Bool} (h : (((a ^^ b) ^^ c) ^^ a) = false) :
    (b ^^ c) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem bv_xor_four_eq_of_13 {w : Nat} {a b c : BitVec w}
    (h : a ^^^ b ^^^ a ^^^ c = 0#w) : b ^^^ c = 0#w := by
  have hn := congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.zero_mod] at hn ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have hz : (0 : Nat).testBit i = false := by simp
  have hi := congrArg (fun n => n.testBit i) hn
  simp only [Nat.testBit_xor, hz] at hi ⊢
  exact bool_xor_four_13 hi

private theorem bv_xor_four_eq_of_14 {w : Nat} {a b c : BitVec w}
    (h : a ^^^ b ^^^ c ^^^ a = 0#w) : b ^^^ c = 0#w := by
  have hn := congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.zero_mod] at hn ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have hz : (0 : Nat).testBit i = false := by simp
  have hi := congrArg (fun n => n.testBit i) hn
  simp only [Nat.testBit_xor, hz] at hi ⊢
  exact bool_xor_four_14 hi

private theorem bv_xor_four_13_zero {w : Nat} (a b : BitVec w) :
    a ^^^ b ^^^ a ^^^ b = 0#w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.zero_mod]
  apply Nat.eq_of_testBit_eq; intro i
  have hz : (0 : Nat).testBit i = false := by simp
  simp only [Nat.testBit_xor, hz]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> rfl

private theorem bv_xor_four_14_zero {w : Nat} (a b : BitVec w) :
    a ^^^ b ^^^ b ^^^ a = 0#w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.zero_mod]
  apply Nat.eq_of_testBit_eq; intro i
  have hz : (0 : Nat).testBit i = false := by simp
  simp only [Nat.testBit_xor, hz]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> rfl

/-- **Four-Bit XOR Cancellation Characterization:**
    the XOR sum of 4 singleton bits is 0 if and only if they match in pairs. -/
theorem four_bitVal_xor_zero_iff {w : Nat} (hw : 0 < w) {e1 e2 e3 e4 : Nat}
    (h1 : e1 < w) (h2 : e2 < w) (h3 : e3 < w) (h4 : e4 < w) :
    (bitVal w e1 ^^^ bitVal w e2 ^^^ bitVal w e3 ^^^ bitVal w e4 = 0#w) ↔
      (e1 = e2 ∧ e3 = e4) ∨ (e1 = e3 ∧ e2 = e4) ∨ (e1 = e4 ∧ e2 = e3) := by
  have xor_eq_zero_imp : ∀ a b : BitVec w, a ^^^ b = 0#w → a = b := by
    intro a b hab
    calc
      a = a ^^^ (b ^^^ b) := by rw [BitVec.xor_self, BitVec.xor_zero]
      _ = (a ^^^ b) ^^^ b := (BitVec.xor_assoc a b b).symm
      _ = 0#w ^^^ b := by rw [hab]
      _ = b := BitVec.zero_xor
  constructor
  · intro h
    by_cases h12 : e1 = e2
    · subst h12
      rw [BitVec.xor_self, BitVec.zero_xor] at h
      have h34 := bitVal_inj hw (xor_eq_zero_imp _ _ h)
      rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h34
      exact Or.inl ⟨rfl, h34⟩
    · by_cases h13 : e1 = e3
      · subst h13
        have h24 := bitVal_inj hw (xor_eq_zero_imp _ _ (bv_xor_four_eq_of_13 h))
        rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h4] at h24
        exact Or.inr (Or.inl ⟨rfl, h24⟩)
      · by_cases h14 : e1 = e4
        · subst h14
          have h23 := bitVal_inj hw (xor_eq_zero_imp _ _ (bv_xor_four_eq_of_14 h))
          rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at h23
          exact Or.inr (Or.inr ⟨rfl, h23⟩)
        · have hn := congrArg (fun x : BitVec w => (x.toNat / 2 ^ e1) % 2) h
          simp only [BitVec.toNat_xor, bitVal_toNat hw,
            Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
            Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4,
            xor_div_pow_mod_two, two_pow_div_two_pow_mod_two] at hn
          have hn2 : e2 ≠ e1 := fun t => h12 t.symm
          have hn3 : e3 ≠ e1 := fun t => h13 t.symm
          have hn4 : e4 ≠ e1 := fun t => h14 t.symm
          simp [hn2, hn3, hn4] at hn
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [BitVec.xor_self, BitVec.zero_xor, BitVec.xor_self]
    · exact bv_xor_four_13_zero _ _
    · exact bv_xor_four_14_zero _ _

/-! ### 2. Theorem 8 — k-Cell Generalization, Telescoping and Pairwise Interaction -/

private theorem bv_add_cancel_right {w : Nat} {a b c : BitVec w} (h : a + c = b + c) : a = b := by
  calc
    a = a + c - c := (BitVec.add_sub_cancel a c).symm
    _ = b + c - c := by rw [h]
    _ = b := BitVec.add_sub_cancel b c

private theorem bv_and_xor_left {w : Nat} (a b c : BitVec w) :
    a &&& (b ^^^ c) = (a &&& b) ^^^ (a &&& c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> cases c.toNat.testBit i <;> rfl

private theorem bool_and_disj_mul {x a b : Bool} (h : (a && b) = false) :
    ((x && a) && (x && b)) = false := by
  cases x <;> cases a <;> cases b <;> simp_all

/-- **Theorem 8 (Telescoping):** For every `x, S₁, S₂`,
    `ΔQ(x, S₁ + S₂) = ΔQ(x, S₁) + ΔQ(x + S₁, S₂)`. -/
theorem theorem8_telescope {w : Nat} (f : BitVec w → BitVec w) (x S1 S2 : BitVec w) :
    deltaQ f x (S1 + S2) = deltaQ f x S1 + deltaQ f (x + S1) S2 := by
  unfold deltaQ
  apply bv_add_cancel_right (c := Q f x)
  rw [BitVec.sub_add_cancel, BitVec.add_comm (Q f (x + S1) - Q f x),
    BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel, BitVec.add_assoc]

/-- Pairwise interaction operator: `E(S₁, S₂) = 2 * (f(S₁) ∧ f(S₂))`. -/
def interactE {w : Nat} (f : BitVec w → BitVec w) (S1 S2 : BitVec w) : BitVec w :=
  2#w * (f S1 &&& f S2)

/-- **Theorem 8 (Interaction Symmetry):** `E(S₁, S₂) = E(S₂, S₁)`. -/
theorem interactE_symm {w : Nat} (f : BitVec w → BitVec w) (S1 S2 : BitVec w) :
    interactE f S1 S2 = interactE f S2 S1 := by
  unfold interactE
  rw [BitVec.and_comm]

/-- **Theorem 8 (Pair `C(S)` Identity):** When `S₁ ∧ S₂ = 0` (disjoint),
    `C(S₁ + S₂) = C(S₁) + C(S₂) - E(S₁, S₂)`. -/
theorem theorem8_Cval_pair {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (S1 S2 : BitVec w) (hdisj : S1 &&& S2 = 0#w) :
    Cval f (S1 + S2) = Cval f S1 + Cval f S2 - interactE f S1 S2 := by
  unfold Cval interactE
  have hadd : S1 + S2 = S1 ^^^ S2 := bv_add_eq_xor_of_and_eq_zero hdisj
  have hfadd : f (S1 + S2) = f S1 ^^^ f S2 := by rw [hadd, hf]
  have hxor := bv_add_eq_xor_add_two_and (f S1) (f S2)
  apply bv_add_cancel_right (c := 2#w * (f S1 &&& f S2))
  rw [BitVec.sub_add_cancel, hfadd, BitVec.add_assoc, ← hxor]
  ac_rfl

/-- **Theorem 8 (Pair `ΔQ` Decomposition and Interaction-Free Additivity):**
    For disjoint carry-free `S₁, S₂`, if `E(S₁, S₂) = 0` (`f(S₁) ∧ f(S₂) = 0`) then
    `ΔQ(x, S₁ + S₂) = ΔQ(x, S₁) + ΔQ(x, S₂)`. -/
theorem theorem8_additive_pair {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (x S1 S2 : BitVec w)
    (h1 : x &&& S1 = 0#w) (h2 : x &&& S2 = 0#w) (hdisj : S1 &&& S2 = 0#w)
    (hnoE : f S1 &&& f S2 = 0#w) :
    deltaQ f x (S1 + S2) = deltaQ f x S1 + deltaQ f x S2 := by
  have hx12 : x &&& (S1 + S2) = 0#w := by
    rw [bv_add_eq_xor_of_and_eq_zero hdisj, bv_and_xor_left, h1, h2, BitVec.xor_zero]
  have hS12 : S1 + S2 = S1 ^^^ S2 := bv_add_eq_xor_of_and_eq_zero hdisj
  have hC := theorem8_Cval_pair f hf S1 S2 hdisj
  have hE0 : interactE f S1 S2 = 0#w := by unfold interactE; rw [hnoE]; simp
  rw [hE0, BitVec.sub_zero] at hC
  have hfx_disj : (f x &&& f S1) &&& (f x &&& f S2) = 0#w := by
    apply BitVec.eq_of_toNat_eq
    have hn0 : (f S1).toNat &&& (f S2).toNat = 0 := by
      simpa [BitVec.toNat_and] using congrArg BitVec.toNat hnoE
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod]
    apply Nat.eq_of_testBit_eq; intro i
    have hz : (0 : Nat).testBit i = false := by simp
    have h0 : ((f S1).toNat.testBit i && (f S2).toNat.testBit i) = false := by
      have t := congrArg (fun n => n.testBit i) hn0
      rw [Nat.testBit_and, hz] at t; exact t
    simp only [Nat.testBit_and, hz]
    exact bool_and_disj_mul h0
  have hT : f x &&& f (S1 + S2) = (f x &&& f S1) + (f x &&& f S2) := by
    rw [hS12, hf, bv_and_xor_left, bv_add_eq_xor_of_and_eq_zero hfx_disj]
  rw [theorem10_carry_free f hf x (S1 + S2) hx12,
    theorem10_carry_free f hf x S1 h1,
    theorem10_carry_free f hf x S2 h2, hC, hT, bv_two_mul_add]
  apply bv_add_cancel_right (c := 2#w * (f x &&& f S1) + 2#w * (f x &&& f S2))
  rw [BitVec.sub_add_cancel]
  symm
  calc
    (Cval f S1 - 2#w * (f x &&& f S1)) + (Cval f S2 - 2#w * (f x &&& f S2)) +
      (2#w * (f x &&& f S1) + 2#w * (f x &&& f S2))
        = ((Cval f S1 - 2#w * (f x &&& f S1)) + 2#w * (f x &&& f S1)) +
          ((Cval f S2 - 2#w * (f x &&& f S2)) + 2#w * (f x &&& f S2)) := by ac_rfl
    _ = Cval f S1 + Cval f S2 := by rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]

/-- List sum, XOR, pairwise disjointness and no-triple-intersection definitions. -/
def bvListSum {w : Nat} : List (BitVec w) → BitVec w
  | [] => 0#w
  | a :: l => a + bvListSum l

def bvListXor {w : Nat} : List (BitVec w) → BitVec w
  | [] => 0#w
  | a :: l => a ^^^ bvListXor l

def PairwiseDisjoint {w : Nat} : List (BitVec w) → Prop
  | [] => True
  | a :: l => (∀ b ∈ l, a &&& b = 0#w) ∧ PairwiseDisjoint l

def NoTripleInter {w : Nat} : List (BitVec w) → Prop
  | [] => True
  | a :: l => PairwiseDisjoint (l.map (fun b => a &&& b)) ∧ NoTripleInter l

def pairInteractSum {w : Nat} (f : BitVec w → BitVec w) : List (BitVec w) → BitVec w
  | [] => 0#w
  | s :: rest => bvListSum (rest.map (fun t => interactE f s t)) + pairInteractSum f rest

private theorem bv_and_listXor {w : Nat} (a : BitVec w) (l : List (BitVec w)) :
    a &&& bvListXor l = bvListXor (l.map (fun b => a &&& b)) := by
  induction l with
  | nil => simp [bvListXor]
  | cons b rest ih => simp [bvListXor, bv_and_xor_left, ih]

private theorem bv_and_listXor_zero {w : Nat} (a : BitVec w) (l : List (BitVec w))
    (h : ∀ b ∈ l, a &&& b = 0#w) : a &&& bvListXor l = 0#w := by
  induction l with
  | nil => simp [bvListXor]
  | cons b rest ih =>
    simp only [bvListXor, bv_and_xor_left]
    rw [h b (by simp), ih (fun c hc => h c (by simp [hc])), BitVec.xor_zero]

private theorem bvListSum_eq_bvListXor {w : Nat} (l : List (BitVec w))
    (h : PairwiseDisjoint l) : bvListSum l = bvListXor l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rcases h with ⟨ha, hrest⟩
    simp only [bvListSum, bvListXor]
    rw [ih hrest]
    exact bv_add_eq_xor_of_and_eq_zero (bv_and_listXor_zero a rest ha)

private theorem bv_two_mul_listSum {w : Nat} (l : List (BitVec w)) :
    2#w * bvListSum l = bvListSum (l.map (fun x => 2#w * x)) := by
  induction l with
  | nil => simp [bvListSum]
  | cons a rest ih => simp [bvListSum, bv_two_mul_add, ih]

private theorem f_bvListXor {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (l : List (BitVec w)) :
    f (bvListXor l) = bvListXor (l.map f) := by
  have hf0 : f 0#w = 0#w := by
    have h := hf 0#w 0#w; rw [BitVec.xor_self, BitVec.xor_self] at h; exact h
  induction l with
  | nil => simpa [bvListXor] using hf0
  | cons a rest ih => simp [bvListXor, hf, ih]

/-- **Theorem 8 (k-Cell `C(S)` — Binary Interactions Only):**
    When `f(L)` has no triple intersection over a disjoint list `L` (always holds for 2-term `f`):
    `C(∑ Sᵢ) = ∑ C(Sᵢ) - ∑_{i<j} E(Sᵢ, Sⱼ)`. -/
theorem theorem8_Cval_no_triple {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (L : List (BitVec w))
    (hdisj : PairwiseDisjoint L) (hno3 : NoTripleInter (L.map f)) :
    Cval f (bvListSum L) = bvListSum (L.map (Cval f)) - pairInteractSum f L := by
  have hf0 : f 0#w = 0#w := by
    have h := hf 0#w 0#w; rw [BitVec.xor_self, BitVec.xor_self] at h; exact h
  induction L with
  | nil =>
    simp [bvListSum, pairInteractSum, Cval, hf0]
  | cons s rest ih =>
    rcases hdisj with ⟨hs, hrest⟩
    rcases hno3 with ⟨h3s, h3rest⟩
    have hsum_rest := bvListSum_eq_bvListXor rest hrest
    have hs_disj : s &&& bvListSum rest = 0#w := by
      rw [hsum_rest]; exact bv_and_listXor_zero s rest hs
    have hpair := theorem8_Cval_pair f hf s (bvListSum rest) hs_disj
    have hE_eq : interactE f s (bvListSum rest) =
        bvListSum (rest.map (fun t => interactE f s t)) := by
      unfold interactE
      rw [hsum_rest, f_bvListXor f hf rest, bv_and_listXor,
        ← bvListSum_eq_bvListXor _ h3s, bv_two_mul_listSum]
      simp only [List.map_map]
      rfl
    have hih := ih hrest h3rest
    simp only [bvListSum, List.map_cons, pairInteractSum]
    rw [hpair, hE_eq, hih]
    apply bv_add_cancel_right
      (c := bvListSum (rest.map (fun t => interactE f s t)) + pairInteractSum f rest)
    rw [BitVec.sub_add_cancel]
    calc
      Cval f s + (bvListSum (rest.map (Cval f)) - pairInteractSum f rest) -
        bvListSum (rest.map (fun t => interactE f s t)) +
        (bvListSum (rest.map (fun t => interactE f s t)) + pairInteractSum f rest)
          = (Cval f s + (bvListSum (rest.map (Cval f)) - pairInteractSum f rest) -
              bvListSum (rest.map (fun t => interactE f s t)) +
              bvListSum (rest.map (fun t => interactE f s t))) + pairInteractSum f rest := by
                rw [BitVec.add_assoc]
      _ = Cval f s + (bvListSum (rest.map (Cval f)) - pairInteractSum f rest) +
            pairInteractSum f rest := by rw [BitVec.sub_add_cancel]
      _ = Cval f s + bvListSum (rest.map (Cval f)) := by
            rw [BitVec.add_assoc, BitVec.sub_add_cancel]

/-! ### 3. Lemma 10b & 10b' and Theorem 10c & 10c' (`q₁`- and `q₂`-Chains) -/

/-- `q₁`-chain (`d = b - a mod w`) XOR bitmask value (length `k`). -/
def q1ChainVal (w a b p0 : Nat) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 => q1ChainVal w a b p0 k ^^^ bitVal w (p0 + k * (b + w - a))

/-- `q₂`-chain (`d' = a - b mod w`) XOR bitmask value (length `k`). -/
def q2ChainVal (w a b p0 : Nat) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 => q2ChainVal w a b p0 k ^^^ bitVal w (p0 + k * (a + w - b))

theorem q1ChainVal_succ (w a b p0 k : Nat) :
    q1ChainVal w a b p0 (k + 1) =
    q1ChainVal w a b p0 k ^^^ bitVal w (p0 + k * (b + w - a)) := rfl

theorem q2ChainVal_eq_q1ChainVal (w a b p0 k : Nat) :
    q2ChainVal w a b p0 k = q1ChainVal w b a p0 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [q2ChainVal, q1ChainVal, ih]

private theorem bv_xor_cancel_mid {w : Nat} (u v z : BitVec w) :
    (u ^^^ v) ^^^ (z ^^^ u) = z ^^^ v := by
  rw [BitVec.xor_comm z u, ← BitVec.xor_assoc, BitVec.xor_comm u v,
    BitVec.xor_assoc v u u, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_comm]

/-- **Lemma 10b (`q₁`-Chain Two-Term Telescopic Formula):**
    For a pure `q₁`-chain of length `k + 1 ≥ 1`, the inner terms cancel exactly:
    `f(S) = 2^((p_k - a) mod w) ⊕ 2^((p₀ - b) mod w)`. -/
theorem lemma10b_q1_two_term {w a b : Nat}
    (ha : a < w) (hb : b < w)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : ∀ p, f (bitVal w p) = bitVal w (p + w - a) ^^^ bitVal w (p + w - b))
    (p0 k : Nat) :
    f (q1ChainVal w a b p0 (k + 1)) =
      bitVal w (p0 + k * (b + w - a) + w - a) ^^^ bitVal w (p0 + w - b) := by
  induction k with
  | zero =>
    rw [q1ChainVal_succ]
    change f (0#w ^^^ bitVal w (p0 + 0 * (b + w - a))) = _
    rw [BitVec.zero_xor, Nat.zero_mul, Nat.add_zero, hf_bit]
  | succ k ih =>
    rw [q1ChainVal_succ, hf_xor, ih, hf_bit]
    have hcancel :
        bitVal w (p0 + (k + 1) * (b + w - a) + w - b) =
        bitVal w (p0 + k * (b + w - a) + w - a) := by
      unfold bitVal
      have hmul : (k + 1) * (b + w - a) = k * (b + w - a) + (b + w - a) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hmod : (p0 + (k + 1) * (b + w - a) + w - b) % w =
          (p0 + k * (b + w - a) + w - a) % w := by
        have heq : p0 + (k + 1) * (b + w - a) + w - b =
            (p0 + k * (b + w - a) + w - a) + w := by omega
        rw [heq, Nat.add_mod_right]
      rw [hmod]
    rw [hcancel]
    exact bv_xor_cancel_mid _ _ _

/-- **Lemma 10b' (`q₂`-Chain Two-Term Telescopic Formula — Symmetric Case):**
    `f(S) = 2^((p₀ - a) mod w) ⊕ 2^((p_k - b) mod w)`. -/
theorem lemma10b'_q2_two_term {w a b : Nat}
    (ha : a < w) (hb : b < w)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : ∀ p, f (bitVal w p) = bitVal w (p + w - a) ^^^ bitVal w (p + w - b))
    (p0 k : Nat) :
    f (q2ChainVal w a b p0 (k + 1)) =
      bitVal w (p0 + w - a) ^^^ bitVal w (p0 + k * (a + w - b) + w - b) := by
  rw [q2ChainVal_eq_q1ChainVal]
  have hf_bit_swap : ∀ p, f (bitVal w p) = bitVal w (p + w - b) ^^^ bitVal w (p + w - a) :=
    fun p => (hf_bit p).trans (BitVec.xor_comm _ _)
  exact (lemma10b_q1_two_term hb ha f hf_xor hf_bit_swap p0 k).trans (BitVec.xor_comm _ _)

/-- **Lemma 10b (`v₂` Formula):** when `α ≠ β`, `v₂(f(S)) = min(α, β)`. -/
theorem lemma10b_q1_v2 {w a b : Nat} (hw : 0 < w)
    (ha : a < w) (hb : b < w)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : ∀ p, f (bitVal w p) = bitVal w (p + w - a) ^^^ bitVal w (p + w - b))
    (p0 k : Nat)
    (hne : (p0 + k * (b + w - a) + w - a) % w ≠ (p0 + w - b) % w) :
    f (q1ChainVal w a b p0 (k + 1)) ≠ 0#w ∧
    v2 (f (q1ChainVal w a b p0 (k + 1))).toNat =
      min ((p0 + k * (b + w - a) + w - a) % w) ((p0 + w - b) % w) := by
  rw [lemma10b_q1_two_term ha hb f hf_xor hf_bit p0 k,
    ← bitVal_mod w (p0 + k * (b + w - a) + w - a), ← bitVal_mod w (p0 + w - b)]
  exact v2_bitVal_xor hw (Nat.mod_lt _ hw) (Nat.mod_lt _ hw) hne

/-- **Lemma 10b' (`v₂` Formula):** when `α ≠ β`, `v₂(f(S)) = min(α, β)`. -/
theorem lemma10b'_q2_v2 {w a b : Nat} (hw : 0 < w)
    (ha : a < w) (hb : b < w)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : ∀ p, f (bitVal w p) = bitVal w (p + w - a) ^^^ bitVal w (p + w - b))
    (p0 k : Nat)
    (hne : (p0 + w - a) % w ≠ (p0 + k * (a + w - b) + w - b) % w) :
    f (q2ChainVal w a b p0 (k + 1)) ≠ 0#w ∧
    v2 (f (q2ChainVal w a b p0 (k + 1))).toNat =
      min ((p0 + w - a) % w) ((p0 + k * (a + w - b) + w - b) % w) := by
  rw [lemma10b'_q2_two_term ha hb f hf_xor hf_bit p0 k,
    ← bitVal_mod w (p0 + w - a), ← bitVal_mod w (p0 + k * (a + w - b) + w - b)]
  exact v2_bitVal_xor hw (Nat.mod_lt _ hw) (Nat.mod_lt _ hw) hne

/-- **Theorem 10c (`q₁`-Chain Gap Criterion):**
    Setting `λ := min((p_k - a) mod w, (p₀ - b) mod w)`, we have `v₂(S) ≠ λ ↔ EXACT`. -/
theorem theorem10c_q1_gap_iff {w a b : Nat} (hw : 0 < w)
    (ha : a < w) (hb : b < w)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : ∀ p, f (bitVal w p) = bitVal w (p + w - a) ^^^ bitVal w (p + w - b))
    (p0 k : Nat)
    (hS : q1ChainVal w a b p0 (k + 1) ≠ 0#w)
    (hC : Cval f (q1ChainVal w a b p0 (k + 1)) ≠ 0#w)
    (hne : (p0 + k * (b + w - a) + w - a) % w ≠ (p0 + w - b) % w) :
    v2 (q1ChainVal w a b p0 (k + 1)).toNat ≠
      min ((p0 + k * (b + w - a) + w - a) % w) ((p0 + w - b) % w) ↔
    v2 (Cval f (q1ChainVal w a b p0 (k + 1))).toNat ≤
      v2 (f (q1ChainVal w a b p0 (k + 1))).toNat := by
  have ⟨hfS, hv⟩ := lemma10b_q1_v2 hw ha hb f hf_xor hf_bit p0 k hne
  rw [← hv]
  exact theorem12b_iff f hS hfS hC

/-- **Theorem 10c' (`q₂`-Chain Gap Criterion):** Symmetric case. -/
theorem theorem10c'_q2_gap_iff {w a b : Nat} (hw : 0 < w)
    (ha : a < w) (hb : b < w)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : ∀ p, f (bitVal w p) = bitVal w (p + w - a) ^^^ bitVal w (p + w - b))
    (p0 k : Nat)
    (hS : q2ChainVal w a b p0 (k + 1) ≠ 0#w)
    (hC : Cval f (q2ChainVal w a b p0 (k + 1)) ≠ 0#w)
    (hne : (p0 + w - a) % w ≠ (p0 + k * (a + w - b) + w - b) % w) :
    v2 (q2ChainVal w a b p0 (k + 1)).toNat ≠
      min ((p0 + w - a) % w) ((p0 + k * (a + w - b) + w - b) % w) ↔
    v2 (Cval f (q2ChainVal w a b p0 (k + 1))).toNat ≤
      v2 (f (q2ChainVal w a b p0 (k + 1))).toNat := by
  have ⟨hfS, hv⟩ := lemma10b'_q2_v2 hw ha hb f hf_xor hf_bit p0 k hne
  rw [← hv]
  exact theorem12b_iff f hS hfS hC

/-! ### 4. Theorem 9 — `C(S) = Q(S)`, Super-Extinction and SHA-256 Boundary Analysis -/

/-- **Theorem 9 (Base Identity):** `C(S) = Q(S) = ΔQ(0, S)`. -/
theorem theorem9_Cval_eq_Q {w : Nat} (f : BitVec w → BitVec w) (S : BitVec w) :
    Cval f S = Q f S := rfl

theorem theorem9_Cval_eq_deltaQ_zero {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ u v, f (u ^^^ v) = f u ^^^ f v) (S : BitVec w) :
    Cval f S = deltaQ f 0#w S := by
  have hf0 : f 0#w = 0#w := by
    have h := hf 0#w 0#w; rw [BitVec.xor_self, BitVec.xor_self] at h; exact h
  unfold deltaQ Q Cval
  rw [BitVec.zero_add, hf0, BitVec.add_zero, BitVec.sub_zero]

/-- **Theorem 9 (SHA-256 Super-Extinction, `S = {17, 28}`):**
    With single-bit ceiling `M* = 12`, the `q₁`-chain `S = 2^17 + 2^28` produces
    exact `v₂(ΔQ) = 17 > 12` for every carry-free `x`. -/
theorem theorem9_sha256_super_extinction (x : BitVec 32)
    (hcf : x &&& q1ChainVal 32 7 18 17 2 = 0#32) :
    deltaQ rot7_18 x (q1ChainVal 32 7 18 17 2) ≠ 0#32 ∧
    v2 (deltaQ rot7_18 x (q1ChainVal 32 7 18 17 2)).toNat = 17 := by
  have hS : q1ChainVal 32 7 18 17 2 ≠ 0#32 := by decide
  have hfS : rot7_18 (q1ChainVal 32 7 18 17 2) ≠ 0#32 := by decide
  have hvS : v2Aux 32 (q1ChainVal 32 7 18 17 2).toNat = 17 := by decide
  have hvf : v2Aux 32 (rot7_18 (q1ChainVal 32 7 18 17 2)).toNat = 21 := by decide
  rw [v2Aux32_eq_v2 hS] at hvS
  rw [v2Aux32_eq_v2 hfS] at hvf
  have h := theorem12b_exact rot7_18 rot7_18_xor x (q1ChainVal 32 7 18 17 2) hcf hS hfS (by omega)
  rw [hvS, hvf] at h
  simpa using h

/-- `n = 8, (a, b) = (2, 5)` reference example (`M* = 2`). -/
def rot2_5_8 (x : BitVec 8) : BitVec 8 :=
  x.rotateRight 2 ^^^ x.rotateRight 5

theorem rot2_5_8_xor (u v : BitVec 8) : rot2_5_8 (u ^^^ v) = rot2_5_8 u ^^^ rot2_5_8 v := by
  unfold rot2_5_8; bv_decide

private theorem v2Aux8_eq_v2 {x : BitVec 8} (hx : x ≠ 0#8) :
    v2Aux 8 x.toNat = v2 x.toNat :=
  v2Aux_eq_v2_of_lt (bv_toNat_ne_zero hx) x.isLt

/-- **Theorem 9 (`n = 8` Super-Extinction, `S = {4, 7}`):** `M*(S) = 4 > M* = 2`. -/
theorem theorem9_n8_super_extinction (x : BitVec 8)
    (hcf : x &&& q1ChainVal 8 2 5 4 2 = 0#8) :
    deltaQ rot2_5_8 x (q1ChainVal 8 2 5 4 2) ≠ 0#8 ∧
    v2 (deltaQ rot2_5_8 x (q1ChainVal 8 2 5 4 2)).toNat = 4 := by
  have hS : q1ChainVal 8 2 5 4 2 ≠ 0#8 := by decide
  have hfS : rot2_5_8 (q1ChainVal 8 2 5 4 2) ≠ 0#8 := by decide
  have hvS : v2Aux 8 (q1ChainVal 8 2 5 4 2).toNat = 4 := by decide
  have hvf : v2Aux 8 (rot2_5_8 (q1ChainVal 8 2 5 4 2)).toNat = 5 := by decide
  rw [v2Aux8_eq_v2 hS] at hvS
  rw [v2Aux8_eq_v2 hfS] at hvf
  have h := theorem12b_exact rot2_5_8 rot2_5_8_xor x (q1ChainVal 8 2 5 4 2) hcf hS hfS (by omega)
  rw [hvS, hvf] at h
  simpa using h

/-- **Theorem 10c Violation Example (`n = 8`, `S = {5, 0}`):** `v₂(S) = λ = 0 ⇒ v₂(C(S)) = 1` (`NO_BELOW`). -/
theorem theorem9_n8_gap_fail :
    let S := q1ChainVal 8 2 5 5 2
    v2Aux 8 S.toNat = 0 ∧
    v2Aux 8 (rot2_5_8 S).toNat = 0 ∧
    v2Aux 8 (Cval rot2_5_8 S).toNat = 1 := by
  decide

private theorem sha256_q1_short_cond :
    ∀ p0 : Fin 32, ∀ k : Fin 9,
      let S := q1ChainVal 32 7 18 p0.val (k.val + 2)
      S ≠ 0#32 ∧ rot7_18 S ≠ 0#32 ∧ v2Aux 32 S.toNat ≠ v2Aux 32 (rot7_18 S).toNat := by
  decide +kernel

/-- **Theorem 9 (SHA-256 Short Chains — Exact Coverage `2 ≤ k ≤ 10`):**
    For all SHA-256 `q₁`-chains of length `2..10`, `v₂(S) ≠ λ` always holds (`EXACT`). -/
theorem theorem9_sha256_q1_short_exact (p0 : Fin 32) (k : Fin 9) (x : BitVec 32)
    (hcf : x &&& q1ChainVal 32 7 18 p0.val (k.val + 2) = 0#32) :
    deltaQ rot7_18 x (q1ChainVal 32 7 18 p0.val (k.val + 2)) ≠ 0#32 ∧
    v2 (deltaQ rot7_18 x (q1ChainVal 32 7 18 p0.val (k.val + 2))).toNat =
      min (v2 (q1ChainVal 32 7 18 p0.val (k.val + 2)).toNat)
          (v2 (rot7_18 (q1ChainVal 32 7 18 p0.val (k.val + 2))).toNat) := by
  have ⟨hS, hfS, hne⟩ := sha256_q1_short_cond p0 k
  rw [v2Aux32_eq_v2 hS, v2Aux32_eq_v2 hfS] at hne
  exact theorem12b_exact rot7_18 rot7_18_xor x _ hcf hS hfS hne

/-- **Theorem 9 Sharpness Witness (`k = 11`, `p₀ = 18`):**
    The 11-element `q₁`-chain wraps to bit 0 and yields `v₂(S) = λ = 0 ⇒ v₂(C(S)) = 1` (`NO_BELOW`). -/
theorem theorem9_sha256_q1_k11_boundary :
    let S := q1ChainVal 32 7 18 18 11
    v2Aux 32 S.toNat = 0 ∧
    v2Aux 32 (rot7_18 S).toNat = 0 ∧
    v2Aux 32 (Cval rot7_18 S).toNat = 1 := by
  decide

/-! ### 5. Lemma 11a–c and Theorem 11 & 11c (Ladder Chains & Super-Extinction) -/

/-- **Lemma 11a (Decomposition):** When `S₁ ∧ S₂ = 0`, `f(S₁ + S₂) = f(S₁) ⊕ f(S₂)`. -/
theorem lemma11a_decomp {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (S1 S2 : BitVec w) (hdisj : S1 &&& S2 = 0#w) :
    f (S1 + S2) = f S1 ^^^ f S2 := by
  rw [bv_add_eq_xor_of_and_eq_zero hdisj, hf]

/-- **Lemma 11b (Ladder Four-Term Formula):**
    For disjoint `q₁`-chain `S₁` and `q₂`-chain `S₂`, `f(S₁ + S₂)` consists of exactly 4 endpoint terms. -/
theorem lemma11b_four_term {w a b : Nat}
    (ha : a < w) (hb : b < w)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : ∀ p, f (bitVal w p) = bitVal w (p + w - a) ^^^ bitVal w (p + w - b))
    (p0 k1 q0 k2 : Nat)
    (hdisj : q1ChainVal w a b p0 (k1 + 1) &&& q2ChainVal w a b q0 (k2 + 1) = 0#w) :
    f (q1ChainVal w a b p0 (k1 + 1) + q2ChainVal w a b q0 (k2 + 1)) =
      bitVal w (p0 + k1 * (b + w - a) + w - a) ^^^
      bitVal w (p0 + w - b) ^^^
      bitVal w (q0 + w - a) ^^^
      bitVal w (q0 + k2 * (a + w - b) + w - b) := by
  rw [lemma11a_decomp f hf_xor _ _ hdisj,
    lemma10b_q1_two_term ha hb f hf_xor hf_bit p0 k1,
    lemma10b'_q2_two_term ha hb f hf_xor hf_bit q0 k2,
    ← BitVec.xor_assoc]

/-- **Lemma 11c (Super-Extinction Condition — Disjoint Ladder Chain):**
    Since `S₁ ∩ S₂ = ∅` implies `p_last ≢ q₀ (mod w)`, we have `α₁ ≠ α₂`; consequently
    `f(S₁ + S₂) = 0 ↔` **Case A** (`α₁ = β₂ ∧ β₁ = α₂`) or **Case B** (`α₁ = β₁ ∧ α₂ = β₂`). -/
theorem lemma11c_super_extinction_iff {w a b : Nat} (hw : 0 < w)
    (ha : a < w) (hb : b < w)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : ∀ p, f (bitVal w p) = bitVal w (p + w - a) ^^^ bitVal w (p + w - b))
    (p0 k1 q0 k2 : Nat)
    (hdisj : q1ChainVal w a b p0 (k1 + 1) &&& q2ChainVal w a b q0 (k2 + 1) = 0#w)
    (hno_meet : (p0 + k1 * (b + w - a)) % w ≠ q0 % w) :
    let α1 := (p0 + k1 * (b + w - a) + w - a) % w
    let β1 := (p0 + w - b) % w
    let α2 := (q0 + w - a) % w
    let β2 := (q0 + k2 * (a + w - b) + w - b) % w
    f (q1ChainVal w a b p0 (k1 + 1) + q2ChainVal w a b q0 (k2 + 1)) = 0#w ↔
      (α1 = β2 ∧ β1 = α2) ∨ (α1 = β1 ∧ α2 = β2) := by
  dsimp only
  rw [lemma11b_four_term ha hb f hf_xor hf_bit p0 k1 q0 k2 hdisj,
    ← bitVal_mod w (p0 + k1 * (b + w - a) + w - a),
    ← bitVal_mod w (p0 + w - b),
    ← bitVal_mod w (q0 + w - a),
    ← bitVal_mod w (q0 + k2 * (a + w - b) + w - b),
    four_bitVal_xor_zero_iff hw (Nat.mod_lt _ hw) (Nat.mod_lt _ hw)
      (Nat.mod_lt _ hw) (Nat.mod_lt _ hw)]
  have hα_ne : (p0 + k1 * (b + w - a) + w - a) % w ≠ (q0 + w - a) % w := by
    intro heq
    apply hno_meet
    have h1 : (p0 + k1 * (b + w - a) + w - a + a) % w = (p0 + k1 * (b + w - a)) % w := by
      have : p0 + k1 * (b + w - a) + w - a + a = (p0 + k1 * (b + w - a)) + w := by omega
      rw [this, Nat.add_mod_right]
    have h2 : (q0 + w - a + a) % w = q0 % w := by
      have : q0 + w - a + a = q0 + w := by omega
      rw [this, Nat.add_mod_right]
    rw [← h1, ← h2, Nat.add_mod, Nat.add_mod (q0 + w - a), heq]
  constructor
  · rintro (hB | hC | hA)
    · exact Or.inr hB
    · exact absurd hC.1 hα_ne
    · exact Or.inl hA
  · rintro (hA | hB)
    · exact Or.inr (Or.inr hA)
    · exact Or.inl hB

/-- **Theorem 11(a) (Super-Extinction / `EXACT-SE`):**
    When `f(S) = 0`, for every carry-free `x`: `ΔQ(x, S) = S` (completely independent of `x`)
    and `v₂(ΔQ(x, S)) = v₂(S)`. -/
theorem theorem11a_super_extinction {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (x S : BitVec w) (hcf : x &&& S = 0#w) (hf0 : f S = 0#w) :
    deltaQ f x S = S ∧ v2 (deltaQ f x S).toNat = v2 S.toNat := by
  have hdq : deltaQ f x S = S := by
    rw [theorem10_carry_free f hf x S hcf, hf0]
    unfold Cval
    rw [hf0]
    simp
  exact ⟨hdq, by rw [hdq]⟩

/-- **Theorem 11(b) & 11c (General Ladder Gap Condition):**
    When `v₂(S) ≠ v₂(f(S))` for every `S` with `f(S) ≠ 0`, the result is `EXACT` for every carry-free `x`. -/
theorem theorem11c_ladder_gap_exact {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (x S : BitVec w) (hcf : x &&& S = 0#w)
    (hS : S ≠ 0#w) (hfS : f S ≠ 0#w) (hne : v2 S.toNat ≠ v2 (f S).toNat) :
    deltaQ f x S ≠ 0#w ∧ v2 (deltaQ f x S).toNat = min (v2 S.toNat) (v2 (f S).toNat) :=
  theorem12b_exact f hf x S hcf hS hfS hne

/-! ### 6. Lemma 12c — 3-Term AP-Rotation Toggle Formula -/

/-- `k`-element arithmetic progression chain `S = {p₀, p₀ + d, ..., p₀ + (k-1)d}`. -/
def apChainVal (w p0 d : Nat) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 => apChainVal w p0 d k ^^^ bitVal w (p0 + k * d)

theorem apChainVal_succ (w p0 d k : Nat) :
    apChainVal w p0 d (k + 1) = apChainVal w p0 d k ^^^ bitVal w (p0 + k * d) := rfl

/-- XOR sum of inner positions (`r = 0..m-1`, i.e., `j = 0..k-3`). -/
def apInnerXor (w base d : Nat) : Nat → BitVec w
  | 0 => 0#w
  | m + 1 => apInnerXor w base d m ^^^ bitVal w (base + (m + 2) * d)

/-- **Lemma 12c Toggle Formula** (`base = p₀ + 3w - a - 2d`, i.e. `t = j + 2`):
    - `k = 1`: `j ∈ {-2, -1, 0}` (`t ∈ {0, 1, 2}`)
    - `k ≥ 2`: `j = -2` (`t = 0`), `j = 0..k-3` (`t = 2..k-1`) and `j = k-1` (`t = k+1`). -/
def apToggleFormula (w base d : Nat) : Nat → BitVec w
  | 0 => 0#w
  | 1 => bitVal w base ^^^ bitVal w (base + d) ^^^ bitVal w (base + 2 * d)
  | k + 2 =>
    bitVal w base ^^^ apInnerXor w base d k ^^^ bitVal w (base + (k + 3) * d)

private theorem bv_xor_ap2 {w : Nat} (x0 x1 x2 x3 : BitVec w) :
    (x0 ^^^ x1 ^^^ x2) ^^^ (x1 ^^^ x2 ^^^ x3) = x0 ^^^ x3 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases x0.toNat.testBit i <;> cases x1.toNat.testBit i <;>
  cases x2.toNat.testBit i <;> cases x3.toNat.testBit i <;> rfl

private theorem bv_xor_ap_step {w : Nat} (A B C D : BitVec w) :
    (A ^^^ C) ^^^ (B ^^^ C ^^^ D) = A ^^^ B ^^^ D := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases A.toNat.testBit i <;> cases B.toNat.testBit i <;>
  cases C.toNat.testBit i <;> cases D.toNat.testBit i <;> rfl

/-- **Lemma 12c (AP-Rotation `f(S_val)` Toggle Formula):**
    For `f = ROTR_a ⊕ ROTR_{a+d} ⊕ ROTR_{a+2d}` and a `k`-element AP chain,
    `f(apChainVal w p₀ d k) = apToggleFormula w (p₀ + 3w - a - 2d) d k`. -/
theorem lemma12c_ap_toggle {w a d : Nat}
    (ha : a < w) (hd : d < w)
    (f : BitVec w → BitVec w) (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : ∀ p,
      f (bitVal w p) =
        bitVal w (p + w - a) ^^^
        bitVal w (p + 2 * w - a - d) ^^^
        bitVal w (p + 3 * w - a - 2 * d))
    (p0 k : Nat) :
    f (apChainVal w p0 d k) = apToggleFormula w (p0 + 3 * w - a - 2 * d) d k := by
  let base := p0 + 3 * w - a - 2 * d
  have hf0 : f 0#w = 0#w := by
    have h := hf_xor 0#w 0#w; rw [BitVec.xor_self, BitVec.xor_self] at h; exact h
  have hstep : ∀ i : Nat,
      f (bitVal w (p0 + i * d)) =
        bitVal w (base + i * d) ^^^
        bitVal w (base + (i + 1) * d) ^^^
        bitVal w (base + (i + 2) * d) := by
    intro i
    rw [hf_bit]
    have h0 : bitVal w (p0 + i * d + 3 * w - a - 2 * d) = bitVal w (base + i * d) := by
      unfold bitVal
      have : p0 + i * d + 3 * w - a - 2 * d = base + i * d := by dsimp only [base]; omega
      rw [this]
    have h1 : bitVal w (p0 + i * d + 2 * w - a - d) = bitVal w (base + (i + 1) * d) := by
      unfold bitVal
      have hmul : (i + 1) * d = i * d + d := by rw [Nat.add_mul, Nat.one_mul]
      have heq : base + (i + 1) * d = (p0 + i * d + 2 * w - a - d) + w := by
        dsimp only [base]; omega
      rw [heq, Nat.add_mod_right]
    have h2 : bitVal w (p0 + i * d + w - a) = bitVal w (base + (i + 2) * d) := by
      unfold bitVal
      have hmul : (i + 2) * d = i * d + 2 * d := by rw [Nat.add_mul]
      have heq : base + (i + 2) * d = (p0 + i * d + w - a) + w + w := by
        dsimp only [base]; omega
      rw [heq, Nat.add_mod_right, Nat.add_mod_right]
    rw [h0, h1, h2]
    rw [BitVec.xor_comm (bitVal w (base + (i + 2) * d)),
      BitVec.xor_assoc, BitVec.xor_comm (bitVal w (base + (i + 2) * d)),
      ← BitVec.xor_assoc, BitVec.xor_comm (bitVal w (base + (i + 1) * d))]
  match k with
  | 0 => simpa [apChainVal, apToggleFormula] using hf0
  | 1 =>
    rw [apChainVal_succ]
    change f (0#w ^^^ bitVal w (p0 + 0 * d)) = apToggleFormula w base d 1
    rw [BitVec.zero_xor, hstep 0]
    unfold apToggleFormula
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  | 2 =>
    rw [apChainVal_succ, apChainVal_succ]
    change f ((0#w ^^^ bitVal w (p0 + 0 * d)) ^^^ bitVal w (p0 + 1 * d)) =
      bitVal w base ^^^ 0#w ^^^ bitVal w (base + 3 * d)
    rw [BitVec.zero_xor, hf_xor, hstep 0, hstep 1, BitVec.xor_zero]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul]
    have h2 : (1 + 1) * d = 2 * d := rfl
    have h3 : (1 + 2) * d = 3 * d := rfl
    rw [h2, h3]
    exact bv_xor_ap2 _ _ _ _
  | m + 3 =>
    have ih := lemma12c_ap_toggle ha hd f hf_xor hf_bit p0 (m + 2)
    rw [apChainVal_succ, hf_xor, ih, hstep (m + 2)]
    change (bitVal w base ^^^ apInnerXor w base d m ^^^ bitVal w (base + (m + 3) * d)) ^^^
      (bitVal w (base + (m + 2) * d) ^^^ bitVal w (base + (m + 3) * d) ^^^
        bitVal w (base + (m + 4) * d)) =
      (bitVal w base ^^^ (apInnerXor w base d m ^^^ bitVal w (base + (m + 2) * d))) ^^^
        bitVal w (base + (m + 4) * d)
    have hstep_xor := bv_xor_ap_step
      (bitVal w base ^^^ apInnerXor w base d m)
      (bitVal w (base + (m + 2) * d))
      (bitVal w (base + (m + 3) * d))
      (bitVal w (base + (m + 4) * d))
    rw [hstep_xor, BitVec.xor_assoc (bitVal w base)]

end ShadowNAF