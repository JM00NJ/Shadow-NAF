-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Trichotomy

namespace ShadowNAF

/-! ### 1. General Ladder Structure — Theorem 4 & Theorem 6 (Arbitrary `n, a, b`) -/

/-- Circular difference `(p - a) mod n` (`0 ≤ p < n`, `0 < a < n`). -/
def circSub (n p a : Nat) : Nat :=
  (p + n - a) % n

/-- Ladder function `F(p) = min(p, (p - a) mod n, (p - b) mod n)`. -/
def ladderF (n a b p : Nat) : Nat :=
  min p (min (circSub n p a) (circSub n p b))

/-- **Theorem 6 Closed Form:** `M* = max(a, b - a, n - 1 - b) - 1` (`1 ≤ a < b ≤ n - 1`). -/
def Mstar (n a b : Nat) : Nat :=
  max (max a (b - a)) (n - 1 - b) - 1

theorem circSub_of_lt {n p a : Nat} (ha : a < n) (hlt : p < a) :
    circSub n p a = p + n - a := by
  unfold circSub
  exact Nat.mod_eq_of_lt (by omega)

theorem circSub_of_ge {n p a : Nat} (hp : p < n) (hge : a ≤ p) :
    circSub n p a = p - a := by
  unfold circSub
  have heq : p + n - a = (p - a) + n := by omega
  rw [heq, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem ladderF_lt_a {n a b p : Nat} (_ha : 0 < a) (hab : a < b) (hb : b < n) (hp : p < a) :
    ladderF n a b p = p := by
  unfold ladderF
  rw [circSub_of_lt (by omega) hp, circSub_of_lt hb (by omega)]
  omega

theorem ladderF_between {n a b p : Nat} (_hab : a < b) (hb : b < n) (hge : a ≤ p) (hlt : p < b) :
    ladderF n a b p = p - a := by
  unfold ladderF
  rw [circSub_of_ge (by omega) hge, circSub_of_lt hb hlt]
  omega

theorem ladderF_ge_b {n a b p : Nat} (hab : a < b) (_hb : b < n) (hge : b ≤ p) (hp : p < n) :
    ladderF n a b p = p - b := by
  unfold ladderF
  rw [circSub_of_ge hp (by omega), circSub_of_ge hp hge]
  omega

/-- **Theorem 4 (Step Property):** When `p + 1 = a` or `b`, `F(p + 1) = 0`; otherwise `F(p) + 1`. -/
theorem theorem4_step {n a b p : Nat}
    (ha : 0 < a) (hab : a < b) (hb : b < n) (hp : p + 1 < n) :
    ((p + 1 = a ∨ p + 1 = b) → ladderF n a b (p + 1) = 0) ∧
    ((p + 1 ≠ a ∧ p + 1 ≠ b) → ladderF n a b (p + 1) = ladderF n a b p + 1) := by
  constructor
  · rintro (h | h)
    · rw [ladderF_between hab hb (by omega) (by omega)]; omega
    · rw [ladderF_ge_b hab hb (by omega) hp]; omega
  · rintro ⟨hna, hnb⟩
    by_cases h1 : p + 1 < a
    · rw [ladderF_lt_a ha hab hb h1, ladderF_lt_a ha hab hb (by omega)]
    · by_cases h2 : p + 1 < b
      · rw [ladderF_between hab hb (by omega) h2, ladderF_between hab hb (by omega) (by omega)]
        omega
      · rw [ladderF_ge_b hab hb (by omega) hp, ladderF_ge_b hab hb (by omega) (by omega)]
        omega

/-- **Theorem 6 (Upper Bound / Extinction Side):** For `p ≤ n - 2`, `F(p) ≤ M*`. -/
theorem theorem6_le_Mstar {n a b p : Nat}
    (ha : 0 < a) (hab : a < b) (hb : b < n) (hp : p ≤ n - 2) :
    ladderF n a b p ≤ Mstar n a b := by
  unfold Mstar
  by_cases h1 : p < a
  · rw [ladderF_lt_a ha hab hb h1]; omega
  · by_cases h2 : p < b
    · rw [ladderF_between hab hb (by omega) h2]; omega
    · rw [ladderF_ge_b hab hb (by omega) (by omega)]; omega

/-- **Theorem 4 & 6 (Ladder Completeness + Duality):**
    For every `m ≤ M*`, there exists a `p ≤ n - 2` with `F(p) = m`. -/
theorem theorem4_6_surjective {n a b m : Nat}
    (ha : 0 < a) (hab : a < b) (hb : b < n) (hm : m ≤ Mstar n a b) :
    ∃ p, p ≤ n - 2 ∧ ladderF n a b p = m := by
  unfold Mstar at hm
  by_cases h1 : m < a
  · refine ⟨m, by omega, ?_⟩
    exact ladderF_lt_a ha hab hb h1
  · by_cases h2 : m < b - a
    · refine ⟨a + m, by omega, ?_⟩
      rw [ladderF_between hab hb (by omega) (by omega)]
      omega
    · refine ⟨b + m, by omega, ?_⟩
      rw [ladderF_ge_b hab hb (by omega) (by omega)]
      omega

/-! ### 2. Theorem 3 (Extinction at mod 8192) — SHA-256 `ROTR 7 ⊕ ROTR 18` and `σ₀` -/

/-- Pure 2-term rotation core of `σ₀`: `ROTR 7 ⊕ ROTR 18`. -/
def rot7_18 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18

theorem rot7_18_xor (a b : BitVec 32) : rot7_18 (a ^^^ b) = rot7_18 a ^^^ rot7_18 b := by
  unfold rot7_18; bv_decide

private theorem rot7_18_single_bit_cond :
    ∀ p : Fin 31,
      v2Aux 32 (1#32 <<< p.val).toNat = p.val ∧
      (1#32 <<< p.val) ≠ 0#32 ∧
      rot7_18 (1#32 <<< p.val) ≠ 0#32 ∧
      v2Aux 32 (1#32 <<< p.val).toNat ≠ v2Aux 32 (rot7_18 (1#32 <<< p.val)).toNat ∧
      min p.val (v2Aux 32 (rot7_18 (1#32 <<< p.val)).toNat) = ladderF 32 7 18 p.val := by
  decide

private theorem sigma0_msg_single_bit_cond :
    ∀ p : Fin 31,
      v2Aux 32 (1#32 <<< p.val).toNat = p.val ∧
      (1#32 <<< p.val) ≠ 0#32 ∧
      sigma0 (1#32 <<< p.val) ≠ 0#32 ∧
      v2Aux 32 (1#32 <<< p.val).toNat ≠ v2Aux 32 (sigma0 (1#32 <<< p.val)).toNat ∧
      min p.val (v2Aux 32 (sigma0 (1#32 <<< p.val)).toNat) ≤ 12 := by
  decide

/-- **Theorem 2ter + Theorem 3 (`ROTR 7 ⊕ ROTR 18`, `M* = 12`):**
    For all `p ∈ {0..30}` and `bit_p(x) = 0`: exact equality `v₂(ΔQ) = F(p)` and `8192 ∤ ΔQ`. -/
theorem theorem3_extinction_rot7_18 (p : Fin 31) (x : BitVec 32)
    (hcf : x &&& (1#32 <<< p.val) = 0#32) :
    deltaQ rot7_18 x (1#32 <<< p.val) ≠ 0#32 ∧
    v2 (deltaQ rot7_18 x (1#32 <<< p.val)).toNat = ladderF 32 7 18 p.val ∧
    ¬ (8192 ∣ (deltaQ rot7_18 x (1#32 <<< p.val)).toNat) := by
  have ⟨hv, hS, hfS, hne, hlad⟩ := rot7_18_single_bit_cond p
  rw [v2Aux32_eq_v2 hS] at hv hne
  rw [v2Aux32_eq_v2 hfS] at hne hlad
  have ⟨hDQne, hDQv⟩ := theorem12b_exact rot7_18 rot7_18_xor x (1#32 <<< p.val) hcf hS hfS hne
  rw [hv, hlad] at hDQv
  have hle12 : ladderF 32 7 18 p.val ≤ 12 := by
    have hp : p.val ≤ 32 - 2 := by have := p.isLt; omega
    have h := theorem6_le_Mstar (n := 32) (a := 7) (b := 18) (p := p.val)
      (by decide) (by decide) (by decide) hp
    have hM : Mstar 32 7 18 = 12 := by decide
    rw [hM] at h
    exact h
  refine ⟨hDQne, hDQv, ?_⟩
  intro hdvd
  have h8192 : (8192 : Nat) = 2 ^ 13 := by decide
  rw [h8192] at hdvd
  have hge13 := le_v2_of_pow_two_dvd (bv_toNat_ne_zero hDQne) hdvd
  omega

/-- **Theorem 3 (Full SHA-256 `σ₀` — `SHR 3` Independence):**
    The additional `SHR 3` term does not change the extinction depth: for all `p ∈ {0..30}` and `bit_p(x) = 0`, `8192 ∤ ΔQ_σ₀`. -/
theorem theorem3_extinction_sigma0 (p : Fin 31) (x : BitVec 32)
    (hcf : x &&& (1#32 <<< p.val) = 0#32) :
    deltaQ sigma0 x (1#32 <<< p.val) ≠ 0#32 ∧
    v2 (deltaQ sigma0 x (1#32 <<< p.val)).toNat ≤ 12 ∧
    ¬ (8192 ∣ (deltaQ sigma0 x (1#32 <<< p.val)).toNat) := by
  have ⟨hv, hS, hfS, hne, hle12⟩ := sigma0_msg_single_bit_cond p
  rw [v2Aux32_eq_v2 hS] at hv hne
  rw [v2Aux32_eq_v2 hfS] at hne hle12
  have ⟨hDQne, hDQv⟩ := theorem12b_exact sigma0 sigma0_xor x (1#32 <<< p.val) hcf hS hfS hne
  rw [hv] at hDQv
  refine ⟨hDQne, by omega, ?_⟩
  intro hdvd
  have h8192 : (8192 : Nat) = 2 ^ 13 := by decide
  rw [h8192] at hdvd
  have hge13 := le_v2_of_pow_two_dvd (bv_toNat_ne_zero hDQne) hdvd
  omega

end ShadowNAF