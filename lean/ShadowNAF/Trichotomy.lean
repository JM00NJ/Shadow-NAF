-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Core

namespace ShadowNAF

/-! ### 1. Basic Bitwise & 2-adic Valuation (`v2`) Infrastructure -/

/-- For any pair of natural numbers: `a + b = (a ^^^ b) + 2 * (a &&& b)`. -/
theorem nat_xor_add_two_and (a b : Nat) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  by_cases h : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  · have hlt : a / 2 + b / 2 < a + b := by omega
    have ih := nat_xor_add_two_and (a / 2) (b / 2)
    have hxd : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
      rw [← Nat.pow_one 2, Nat.xor_div_two_pow]
    have had : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
      rw [← Nat.pow_one 2, Nat.and_div_two_pow]
    have hxm : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
      rw [← Nat.pow_one 2, Nat.xor_mod_two_pow]
    have ham : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
      rw [← Nat.pow_one 2, Nat.and_mod_two_pow]
    have hmod : (a % 2 ^^^ b % 2) + 2 * (a % 2 &&& b % 2) = a % 2 + b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp [ha, hb]
    omega
termination_by a + b

theorem toNat_two_mul {w : Nat} (x : BitVec w) :
    (2#w * x).toNat = (2 * x.toNat) % 2 ^ w := by
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

theorem bv_add_eq_xor_add_two_and {w : Nat} (a b : BitVec w) :
    a + b = (a ^^^ b) + 2#w * (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, toNat_two_mul, BitVec.toNat_xor, BitVec.toNat_and]
  symm
  calc
    ((a.toNat ^^^ b.toNat) + 2 * (a.toNat &&& b.toNat) % 2 ^ w) % 2 ^ w
        = ((a.toNat ^^^ b.toNat) % 2 ^ w + (2 * (a.toNat &&& b.toNat) % 2 ^ w) % 2 ^ w) % 2 ^ w :=
            Nat.add_mod _ _ _
    _ = ((a.toNat ^^^ b.toNat) % 2 ^ w + 2 * (a.toNat &&& b.toNat) % 2 ^ w) % 2 ^ w := by
            rw [Nat.mod_mod]
    _ = ((a.toNat ^^^ b.toNat) + 2 * (a.toNat &&& b.toNat)) % 2 ^ w :=
            (Nat.add_mod _ _ _).symm
    _ = (a.toNat + b.toNat) % 2 ^ w := by
            rw [nat_xor_add_two_and]

theorem bv_add_eq_xor_of_and_eq_zero {w : Nat} {a b : BitVec w} (h : a &&& b = 0#w) :
    a + b = a ^^^ b := by
  rw [bv_add_eq_xor_add_two_and, h]
  simp

private theorem bv_add_right_cancel {w : Nat} {u v z : BitVec w} (h : u + z = v + z) :
    u = v := by
  calc
    u = u + z - z := (BitVec.add_sub_cancel u z).symm
    _ = v + z - z := by rw [h]
    _ = v := BitVec.add_sub_cancel v z

/-- 2-adic valuation `v₂(n)` (defined as 0 for `n = 0`; theorems stated under `n ≠ 0`). -/
def v2 (n : Nat) : Nat :=
  if n > 0 ∧ n % 2 = 0 then
    v2 (n / 2) + 1
  else
    0
termination_by n

/-- Structurally recursive `v2` auxiliary for kernel `decide` reduction. -/
def v2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n > 0 ∧ n % 2 = 0 then v2Aux fuel (n / 2) + 1 else 0

theorem v2Aux_eq_v2_of_lt {fuel n : Nat} (hn : n ≠ 0) (hlt : n < 2 ^ fuel) :
    v2Aux fuel n = v2 n := by
  induction fuel generalizing n with
  | zero => simp at hlt; omega
  | succ fuel ih =>
    simp only [v2Aux]
    unfold v2
    by_cases h : n > 0 ∧ n % 2 = 0
    · simp only [h]
      have hdiv_ne : n / 2 ≠ 0 := by omega
      have hdiv_lt : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ'] at hlt; omega
      rw [ih hdiv_ne hdiv_lt]
    · simp only [h, ↓reduceIte]

theorem v2_spec {n : Nat} (hn : n ≠ 0) : ∃ q, n = 2 ^ v2 n * (2 * q + 1) := by
  unfold v2
  split
  · rename_i h
    have hdiv : n / 2 ≠ 0 := by omega
    obtain ⟨q, hq⟩ := v2_spec hdiv
    refine ⟨q, ?_⟩
    rw [Nat.pow_succ', Nat.mul_assoc, ← hq]
    omega
  · rename_i h
    refine ⟨n / 2, ?_⟩
    simp only [Nat.pow_zero, Nat.one_mul]
    omega
termination_by n

theorem v2_unique (k q : Nat) : v2 (2 ^ k * (2 * q + 1)) = k := by
  induction k with
  | zero =>
    have hnot : ¬ (2 ^ 0 * (2 * q + 1) > 0 ∧ (2 ^ 0 * (2 * q + 1)) % 2 = 0) := by
      simp
    unfold v2
    simp only [hnot, ↓reduceIte]
  | succ k ih =>
    have hpos : 2 ^ (k + 1) * (2 * q + 1) > 0 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have heq : 2 ^ (k + 1) * (2 * q + 1) = 2 * (2 ^ k * (2 * q + 1)) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    have hmod : (2 ^ (k + 1) * (2 * q + 1)) % 2 = 0 := by
      rw [heq]; omega
    have hdiv : (2 ^ (k + 1) * (2 * q + 1)) / 2 = 2 ^ k * (2 * q + 1) := by
      rw [heq]; omega
    unfold v2
    split
    · rw [hdiv, ih]
    · rename_i h
      exact absurd ⟨hpos, hmod⟩ h

theorem v2_eq_of_mod_pow_succ {n k : Nat} (h : n % 2 ^ (k + 1) = 2 ^ k) :
    n ≠ 0 ∧ v2 n = k := by
  have hpow : 2 ^ k > 0 := Nat.pow_pos (by decide)
  have hne : n ≠ 0 := by
    intro h0; subst h0; simp at h; omega
  refine ⟨hne, ?_⟩
  have hdecomp : n = 2 ^ k * (2 * (n / 2 ^ (k + 1)) + 1) := by
    have hdm := Nat.div_add_mod n (2 ^ (k + 1))
    rw [h, Nat.pow_succ] at hdm
    calc
      n = 2 ^ k * 2 * (n / 2 ^ (k + 1)) + 2 ^ k := hdm.symm
      _ = 2 ^ k * (2 * (n / 2 ^ (k + 1))) + 2 ^ k * 1 := by rw [Nat.mul_assoc, Nat.mul_one]
      _ = 2 ^ k * (2 * (n / 2 ^ (k + 1)) + 1) := by rw [← Nat.mul_add]
  rw [hdecomp]
  exact v2_unique k (n / 2 ^ (k + 1))

theorem mod_pow_succ_of_v2_eq {n k : Nat} (hn : n ≠ 0) (hv : v2 n = k) :
    n % 2 ^ (k + 1) = 2 ^ k := by
  obtain ⟨q, hq⟩ := v2_spec hn
  rw [hv] at hq
  have hq' : n = 2 ^ (k + 1) * q + 2 ^ k := by
    calc
      n = 2 ^ k * (2 * q + 1) := hq
      _ = 2 ^ k * (2 * q) + 2 ^ k * 1 := Nat.mul_add _ _ _
      _ = 2 ^ (k + 1) * q + 2 ^ k := by rw [← Nat.mul_assoc, ← Nat.pow_succ, Nat.mul_one]
  rw [hq', Nat.mul_add_mod]
  have hlt : 2 ^ k < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  exact Nat.mod_eq_of_lt hlt

theorem pow_two_dvd_of_le_v2 {n k : Nat} (hn : n ≠ 0) (h : k ≤ v2 n) : 2 ^ k ∣ n := by
  obtain ⟨q, hq⟩ := v2_spec hn
  rw [hq]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_right _ _)

theorem le_v2_of_pow_two_dvd {n k : Nat} (hn : n ≠ 0) (h : 2 ^ k ∣ n) : k ≤ v2 n := by
  by_cases hle : k ≤ v2 n
  · exact hle
  · have hle' : v2 n + 1 ≤ k := by omega
    have hdvd : 2 ^ (v2 n + 1) ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 2 hle') h
    have hmod0 : n % 2 ^ (v2 n + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmod1 : n % 2 ^ (v2 n + 1) = 2 ^ v2 n := mod_pow_succ_of_v2_eq hn rfl
    have hpos : 0 < 2 ^ v2 n := Nat.pow_pos (by decide)
    omega

theorem bv_toNat_ne_zero {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) : x.toNat ≠ 0 := by
  intro h0
  apply hx
  apply BitVec.eq_of_toNat_eq
  simpa using h0

theorem v2_toNat_lt {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) : v2 x.toNat < w := by
  have hne := bv_toNat_ne_zero hx
  obtain ⟨q, hq⟩ := v2_spec hne
  have hle : 2 ^ v2 x.toNat ≤ x.toNat := by
    calc
      2 ^ v2 x.toNat ≤ 2 ^ v2 x.toNat * (2 * q + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ = x.toNat := hq.symm  
  have hlt : 2 ^ v2 x.toNat < 2 ^ w := Nat.lt_of_le_of_lt hle x.isLt
  by_cases h : v2 x.toNat < w
  · exact h
  · have hwle : w ≤ v2 x.toNat := by omega
    have hpow : 2 ^ w ≤ 2 ^ v2 x.toNat := Nat.pow_le_pow_right (by decide : 0 < 2) hwle
    omega

theorem v2Aux32_eq_v2 {x : BitVec 32} (hx : x ≠ 0#32) :
    v2Aux 32 x.toNat = v2 x.toNat :=
  v2Aux_eq_v2_of_lt (bv_toNat_ne_zero hx) x.isLt

theorem bv_sub_add_mod_eq {w k : Nat} (a b : BitVec w) (hkw : k ≤ w) :
    ((a - b).toNat + b.toNat) % 2 ^ k = a.toNat % 2 ^ k := by
  have hcancel : (a - b) + b = a := BitVec.sub_add_cancel a b
  have htoNat : ((a - b).toNat + b.toNat) % 2 ^ w = a.toNat := by
    rw [← BitVec.toNat_add, hcancel]
  have hdvd : 2 ^ k ∣ 2 ^ w := Nat.pow_dvd_pow 2 hkw
  rw [← htoNat, Nat.mod_mod_of_dvd _ hdvd]

/-! ### 2. Theorem 10 — Carry-Free ΔQ = C(S) - 2T and Trichotomy (Arbitrary w-bit) -/

/-- **Theorem 10 (Decomposition):** If `f` is GF(2)-linear and `x &&& S = 0`, then `ΔQ(x, S) = C(S) - 2*(f(x) &&& f(S))`. -/
theorem theorem10_carry_free {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (x S : BitVec w) (hcf : x &&& S = 0#w) :
    deltaQ f x S = Cval f S - 2#w * (f x &&& f S) := by
  unfold deltaQ Q Cval
  have hadd : x + S = x ^^^ S := bv_add_eq_xor_of_and_eq_zero hcf
  have hfx : f (x + S) = f x ^^^ f S := by rw [hadd, hf]
  have hxor : f x + f S = (f x ^^^ f S) + 2#w * (f x &&& f S) :=
    bv_add_eq_xor_add_two_and (f x) (f S)
  apply bv_add_right_cancel (z := (x + f x) + 2#w * (f x &&& f S))
  have hlhs :
      (x + S + f (x + S) - (x + f x)) + ((x + f x) + 2#w * (f x &&& f S)) =
        (x + S) + (f x + f S) := by
    rw [← BitVec.add_assoc, BitVec.sub_add_cancel, hfx, BitVec.add_assoc, ← hxor]
  have hrhs :
      (S + f S - 2#w * (f x &&& f S)) + ((x + f x) + 2#w * (f x &&& f S)) =
        (x + S) + (f x + f S) := by
    rw [BitVec.add_comm (x + f x), ← BitVec.add_assoc, BitVec.sub_add_cancel]
    ac_rfl
  rw [hlhs, hrhs]

/-- **Lemma 10a (Data Cut):** `2 ^ v₂(f(S)) ∣ (f(x) &&& f(S))`. -/
theorem lemma10a_data_cut {w : Nat} (f : BitVec w → BitVec w)
    (x S : BitVec w) (hfS : f S ≠ 0#w) :
    2 ^ v2 (f S).toNat ∣ (f x &&& f S).toNat := by
  have hdvd : 2 ^ v2 (f S).toNat ∣ (f S).toNat :=
    pow_two_dvd_of_le_v2 (bv_toNat_ne_zero hfS) (Nat.le_refl _)
  have hmod0 : (f S).toNat % 2 ^ v2 (f S).toNat = 0 := Nat.mod_eq_zero_of_dvd hdvd
  apply Nat.dvd_of_mod_eq_zero
  rw [BitVec.toNat_and, Nat.and_mod_two_pow, hmod0, Nat.and_zero]

/-- **Theorem 10 — EXACT Class (`m ≤ λ`):** `v₂(ΔQ) = m` (exact for all carry-free `x`). -/
theorem theorem10_exact {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (x S : BitVec w) (hcf : x &&& S = 0#w)
    (hC : Cval f S ≠ 0#w) (hfS : f S ≠ 0#w)
    (hge : v2 (Cval f S).toNat ≤ v2 (f S).toNat) :
    deltaQ f x S ≠ 0#w ∧ v2 (deltaQ f x S).toNat = v2 (Cval f S).toNat := by
  let m := v2 (Cval f S).toNat
  have hmw : m + 1 ≤ w := v2_toNat_lt hC
  have hT_dvd : 2 ^ m ∣ (f x &&& f S).toNat :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hge) (lemma10a_data_cut f x S hfS)
  have h2T_mod : (2#w * (f x &&& f S)).toNat % 2 ^ (m + 1) = 0 := by
    rw [toNat_two_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hmw)]
    apply Nat.mod_eq_zero_of_dvd
    rw [Nat.pow_succ']
    exact Nat.mul_dvd_mul_left 2 hT_dvd
  have hC_mod : (Cval f S).toNat % 2 ^ (m + 1) = 2 ^ m :=
    mod_pow_succ_of_v2_eq (bv_toNat_ne_zero hC) rfl
  have hsub := bv_sub_add_mod_eq (Cval f S) (2#w * (f x &&& f S)) hmw
  rw [← theorem10_carry_free f hf x S hcf, hC_mod] at hsub
  have hDQ_mod : (deltaQ f x S).toNat % 2 ^ (m + 1) = 2 ^ m := by
    rw [Nat.add_mod, h2T_mod, Nat.add_zero, Nat.mod_mod] at hsub
    exact hsub
  have ⟨hne, hv⟩ := v2_eq_of_mod_pow_succ hDQ_mod
  refine ⟨?_, hv⟩
  intro h0; apply hne; rw [h0]; rfl

/-- **Theorem 10 — NO_BELOW Class (`m = λ + 1`):** `2^m ∣ ΔQ`, hence `ΔQ ≠ 0 ⇒ v₂(ΔQ) ≥ m`. -/
theorem theorem10_no_below {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (x S : BitVec w) (hcf : x &&& S = 0#w)
    (hC : Cval f S ≠ 0#w) (hfS : f S ≠ 0#w)
    (heq : v2 (Cval f S).toNat = v2 (f S).toNat + 1) :
    2 ^ v2 (Cval f S).toNat ∣ (deltaQ f x S).toNat ∧
    (deltaQ f x S ≠ 0#w → v2 (Cval f S).toNat ≤ v2 (deltaQ f x S).toNat) := by
  let m := v2 (Cval f S).toNat
  have hmw : m ≤ w := Nat.le_of_lt (v2_toNat_lt hC)
  have hmeq : m = v2 (f S).toNat + 1 := heq
  have hC_mod : (Cval f S).toNat % 2 ^ m = 0 :=
    Nat.mod_eq_zero_of_dvd (pow_two_dvd_of_le_v2 (bv_toNat_ne_zero hC) (Nat.le_refl _))
  have h2T_mod : (2#w * (f x &&& f S)).toNat % 2 ^ m = 0 := by
    rw [toNat_two_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hmw)]
    apply Nat.mod_eq_zero_of_dvd
    rw [hmeq, Nat.pow_succ']
    exact Nat.mul_dvd_mul_left 2 (lemma10a_data_cut f x S hfS)
  have hsub := bv_sub_add_mod_eq (Cval f S) (2#w * (f x &&& f S)) hmw
  rw [← theorem10_carry_free f hf x S hcf, hC_mod] at hsub
  have hdvd : 2 ^ m ∣ (deltaQ f x S).toNat := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, h2T_mod, Nat.add_zero, Nat.mod_mod] at hsub
    exact hsub
  exact ⟨hdvd, fun hne => le_v2_of_pow_two_dvd (bv_toNat_ne_zero hne) hdvd⟩

/-- **Theorem 10 — HAS_BELOW Class (`λ + 2 ≤ m`):** For witness `x` with `v₂(T) = λ`, `v₂(ΔQ) = λ + 1 < m`. -/
theorem theorem10_has_below {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (x S : BitVec w) (hcf : x &&& S = 0#w)
    (hC : Cval f S ≠ 0#w) (hT : f x &&& f S ≠ 0#w)
    (hvT : v2 (f x &&& f S).toNat = v2 (f S).toNat)
    (hgap : v2 (f S).toNat + 2 ≤ v2 (Cval f S).toNat) :
    deltaQ f x S ≠ 0#w ∧ v2 (deltaQ f x S).toNat = v2 (f S).toNat + 1 := by
  let lam := v2 (f S).toNat
  have hmw : v2 (Cval f S).toNat < w := v2_toNat_lt hC
  have hlw : lam + 2 ≤ w := by omega
  have hC_mod : (Cval f S).toNat % 2 ^ (lam + 2) = 0 :=
    Nat.mod_eq_zero_of_dvd (pow_two_dvd_of_le_v2 (bv_toNat_ne_zero hC) hgap)
  have hT_mod : (f x &&& f S).toNat % 2 ^ (lam + 1) = 2 ^ lam :=
    mod_pow_succ_of_v2_eq (bv_toNat_ne_zero hT) hvT
  have h2T_mod : (2#w * (f x &&& f S)).toNat % 2 ^ (lam + 2) = 2 ^ (lam + 1) := by
    rw [toNat_two_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hlw)]
    calc
      (2 * (f x &&& f S).toNat) % 2 ^ (lam + 2)
          = (2 * (f x &&& f S).toNat) % (2 * 2 ^ (lam + 1)) := by rw [Nat.pow_succ']
      _ = 2 * ((f x &&& f S).toNat % 2 ^ (lam + 1)) := Nat.mul_mod_mul_left _ _ _
      _ = 2 * 2 ^ lam := by rw [hT_mod]
      _ = 2 ^ (lam + 1) := by rw [Nat.pow_succ']
  have hsub := bv_sub_add_mod_eq (Cval f S) (2#w * (f x &&& f S)) hlw
  rw [← theorem10_carry_free f hf x S hcf, hC_mod] at hsub
  rw [Nat.add_mod, h2T_mod] at hsub
  have hr_lt : (deltaQ f x S).toNat % 2 ^ (lam + 2) < 2 ^ (lam + 2) :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hpow_rel : 2 ^ (lam + 2) = 2 * 2 ^ (lam + 1) := by rw [Nat.pow_succ']
  have hpow_pos : 0 < 2 ^ (lam + 1) := Nat.pow_pos (by decide)
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsub
  have hr_eq : (deltaQ f x S).toNat % 2 ^ (lam + 2) = 2 ^ (lam + 1) := by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ k'' =>
        have hge2 : 2 ^ (lam + 2) * 2 ≤ 2 ^ (lam + 2) * (k'' + 1 + 1) :=
          Nat.mul_le_mul_left (2 ^ (lam + 2)) (by omega)
        omega
  have ⟨hne, hv⟩ := v2_eq_of_mod_pow_succ hr_eq
  refine ⟨?_, hv⟩
  intro h0; apply hne; rw [h0]; rfl

/-! ### 3. Theorem 12b (Revised) — Generalized Gap Condition -/

/-- If `v₂(S) ≠ v₂(f(S))`, then `C(S) ≠ 0` and `v₂(C(S)) = min(v₂(S), v₂(f(S))) ≤ v₂(f(S))`. -/
theorem theorem12b_of_ne {w : Nat} (f : BitVec w → BitVec w) {S : BitVec w}
    (hS : S ≠ 0#w) (hfS : f S ≠ 0#w)
    (hne : v2 S.toNat ≠ v2 (f S).toNat) :
    Cval f S ≠ 0#w ∧
    v2 (Cval f S).toNat = min (v2 S.toNat) (v2 (f S).toNat) ∧
    v2 (Cval f S).toNat ≤ v2 (f S).toNat := by
  let s0 := v2 S.toNat
  let lam := v2 (f S).toNat
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hsw : s0 + 1 ≤ w := v2_toNat_lt hS
    have hS_mod : S.toNat % 2 ^ (s0 + 1) = 2 ^ s0 :=
      mod_pow_succ_of_v2_eq (bv_toNat_ne_zero hS) rfl
    have hf_mod : (f S).toNat % 2 ^ (s0 + 1) = 0 :=
      Nat.mod_eq_zero_of_dvd (pow_two_dvd_of_le_v2 (bv_toNat_ne_zero hfS) (by omega))
    have hC_mod : (Cval f S).toNat % 2 ^ (s0 + 1) = 2 ^ s0 := by
      unfold Cval
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hsw)]
      rw [Nat.add_mod, hS_mod, hf_mod, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by
        rw [Nat.pow_succ]; have : 0 < 2 ^ s0 := Nat.pow_pos (by decide); omega)
    have ⟨hCne, hCv⟩ := v2_eq_of_mod_pow_succ hC_mod
    refine ⟨fun h0 => hCne (by rw [h0]; rfl),
      hCv.trans (Nat.min_eq_left (Nat.le_of_lt hlt)).symm, by rw [hCv]; omega⟩
  · have hlw : lam + 1 ≤ w := v2_toNat_lt hfS
    have hf_mod : (f S).toNat % 2 ^ (lam + 1) = 2 ^ lam :=
      mod_pow_succ_of_v2_eq (bv_toNat_ne_zero hfS) rfl
    have hS_mod : S.toNat % 2 ^ (lam + 1) = 0 :=
      Nat.mod_eq_zero_of_dvd (pow_two_dvd_of_le_v2 (bv_toNat_ne_zero hS) (by omega))
    have hC_mod : (Cval f S).toNat % 2 ^ (lam + 1) = 2 ^ lam := by
      unfold Cval
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hlw)]
      rw [Nat.add_mod, hS_mod, hf_mod, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by
        rw [Nat.pow_succ]; have : 0 < 2 ^ lam := Nat.pow_pos (by decide); omega)
    have ⟨hCne, hCv⟩ := v2_eq_of_mod_pow_succ hC_mod
    refine ⟨fun h0 => hCne (by rw [h0]; rfl),
      hCv.trans (Nat.min_eq_right (Nat.le_of_lt hgt)).symm, by rw [hCv]; omega⟩

/-- **Theorem 12b (Necessary and Sufficient):** When `C(S) ≠ 0`: `v₂(S) ≠ λ ↔ v₂(C(S)) ≤ λ` (`EXACT`). -/
theorem theorem12b_iff {w : Nat} (f : BitVec w → BitVec w) {S : BitVec w}
    (hS : S ≠ 0#w) (hfS : f S ≠ 0#w) (hC : Cval f S ≠ 0#w) :
    v2 S.toNat ≠ v2 (f S).toNat ↔ v2 (Cval f S).toNat ≤ v2 (f S).toNat := by
  constructor
  · intro hne
    exact (theorem12b_of_ne f hS hfS hne).2.2
  · intro hle heq
    let lam := v2 (f S).toNat
    have hle' : v2 (Cval f S).toNat ≤ lam := hle
    have hlw : lam + 1 ≤ w := v2_toNat_lt hfS
    have hS_mod : S.toNat % 2 ^ (lam + 1) = 2 ^ lam :=
      mod_pow_succ_of_v2_eq (bv_toNat_ne_zero hS) heq
    have hf_mod : (f S).toNat % 2 ^ (lam + 1) = 2 ^ lam :=
      mod_pow_succ_of_v2_eq (bv_toNat_ne_zero hfS) rfl
    have hC_dvd : 2 ^ (lam + 1) ∣ (Cval f S).toNat := by
      apply Nat.dvd_of_mod_eq_zero
      unfold Cval
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hlw)]
      rw [Nat.add_mod, hS_mod, hf_mod]
      have : 2 ^ lam + 2 ^ lam = 2 ^ (lam + 1) := by rw [Nat.pow_succ']; omega
      rw [this, Nat.mod_self]
    have hgt := le_v2_of_pow_two_dvd (bv_toNat_ne_zero hC) hC_dvd
    omega

/-- **Theorem 12b → EXACT Bridge:** If `v₂(S) ≠ v₂(f(S))`, then for all carry-free `x`, `v₂(ΔQ) = min(v₂(S), v₂(f(S)))`. -/
theorem theorem12b_exact {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (x S : BitVec w) (hcf : x &&& S = 0#w)
    (hS : S ≠ 0#w) (hfS : f S ≠ 0#w)
    (hne : v2 S.toNat ≠ v2 (f S).toNat) :
    deltaQ f x S ≠ 0#w ∧ v2 (deltaQ f x S).toNat = min (v2 S.toNat) (v2 (f S).toNat) := by
  have ⟨hC, hmin, hle⟩ := theorem12b_of_ne f hS hfS hne
  have ⟨hDQne, hDQv⟩ := theorem10_exact f hf x S hcf hC hfS hle
  exact ⟨hDQne, hDQv.trans hmin⟩

/-! ### 4. Theorem 23 (Revised) — SHA-256 Σ₀ and Σ₁ Single-Bit EXACT -/

private theorem sigma0_single_bit_cond :
    ∀ p : Fin 32,
      v2Aux 32 (1#32 <<< p.val).toNat = p.val ∧
      (1#32 <<< p.val) ≠ 0#32 ∧
      Sigma0 (1#32 <<< p.val) ≠ 0#32 ∧
      v2Aux 32 (1#32 <<< p.val).toNat ≠ v2Aux 32 (Sigma0 (1#32 <<< p.val)).toNat := by
  decide

private theorem sigma1_single_bit_cond :
    ∀ p : Fin 32,
      v2Aux 32 (1#32 <<< p.val).toNat = p.val ∧
      (1#32 <<< p.val) ≠ 0#32 ∧
      Sigma1 (1#32 <<< p.val) ≠ 0#32 ∧
      v2Aux 32 (1#32 <<< p.val).toNat ≠ v2Aux 32 (Sigma1 (1#32 <<< p.val)).toNat := by
  decide

/-- **Theorem 23 (SHA-256 Σ₀):** For all `p ∈ {0..31}` and `bit_p(x) = 0`, `v₂(ΔQ) = min(p, v₂(Σ₀(2^p)))` (EXACT). -/
theorem theorem23_Sigma0 (p : Fin 32) (x : BitVec 32)
    (hcf : x &&& (1#32 <<< p.val) = 0#32) :
    deltaQ Sigma0 x (1#32 <<< p.val) ≠ 0#32 ∧
    v2 (deltaQ Sigma0 x (1#32 <<< p.val)).toNat =
      min p.val (v2 (Sigma0 (1#32 <<< p.val)).toNat) := by
  have ⟨hv, hS, hfS, hne⟩ := sigma0_single_bit_cond p
  rw [v2Aux32_eq_v2 hS] at hv hne
  rw [v2Aux32_eq_v2 hfS] at hne
  have h := theorem12b_exact Sigma0 Sigma0_xor x (1#32 <<< p.val) hcf hS hfS hne
  rw [hv] at h
  exact h

/-- **Theorem 23 (SHA-256 Σ₁):** For all `p ∈ {0..31}` and `bit_p(x) = 0`, `v₂(ΔQ) = min(p, v₂(Σ₁(2^p)))` (EXACT). -/
theorem theorem23_Sigma1 (p : Fin 32) (x : BitVec 32)
    (hcf : x &&& (1#32 <<< p.val) = 0#32) :
    deltaQ Sigma1 x (1#32 <<< p.val) ≠ 0#32 ∧
    v2 (deltaQ Sigma1 x (1#32 <<< p.val)).toNat =
      min p.val (v2 (Sigma1 (1#32 <<< p.val)).toNat) := by
  have ⟨hv, hS, hfS, hne⟩ := sigma1_single_bit_cond p
  rw [v2Aux32_eq_v2 hS] at hv hne
  rw [v2Aux32_eq_v2 hfS] at hne
  have h := theorem12b_exact Sigma1 Sigma1_xor x (1#32 <<< p.val) hcf hS hfS hne
  rw [hv] at h
  exact h

end ShadowNAF