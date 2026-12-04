-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Trichotomy

namespace ShadowNAF

/-! ### 1. §28 Lemma — Fermat Ladder (`gcd(2^d + 1, 2^(2^k) - 1) = 2^(gcd(d, 2^k)) + 1`) -/

private theorem dvd_mul_left_of_dvd {a b : Nat} (h : a ∣ b) (c : Nat) : a ∣ c * b := by
  obtain ⟨k, hk⟩ := h
  refine ⟨c * k, ?_⟩
  rw [hk, ← Nat.mul_assoc, Nat.mul_comm c a, Nat.mul_assoc]

private theorem dvd_of_gcd_one_mul {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 hdvd
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

private theorem sub_one_dvd_pow_sub_one (x m : Nat) (hx : 1 ≤ x) :
    (x - 1) ∣ (x ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 1 ≤ x ^ m := Nat.one_le_pow m x hx
    have h1 : x * (x ^ m - 1) + x = x * x ^ m := by
      calc
        x * (x ^ m - 1) + x = x * (x ^ m - 1) + x * 1 := by rw [Nat.mul_one]
        _ = x * ((x ^ m - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = x * x ^ m := by rw [Nat.sub_add_cancel hpow]
    have heq : x ^ (m + 1) - 1 = x * (x ^ m - 1) + (x - 1) := by
      rw [Nat.pow_succ']; omega
    rw [heq]
    exact Nat.dvd_add (dvd_mul_left_of_dvd ih x) (Nat.dvd_refl _)

private theorem succ_sq_eq (y : Nat) :
    (y + 1) * (y + 1) = (y + 1 + 1) * y + 1 := by
  rw [Nat.mul_succ (y + 1) y, Nat.succ_mul (y + 1) y]
  omega

private theorem add_one_dvd_pow_odd_add_one (x q : Nat) :
    (x + 1) ∣ (x ^ (2 * q + 1) + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    cases x with
    | zero => exact Nat.one_dvd _
    | succ y =>
      have hsq := succ_sq_eq y
      have hpow_step : (y + 1) ^ (2 * (q + 1) + 1) =
          (y + 1) * (y + 1) * (y + 1) ^ (2 * q + 1) := by
        have he : 2 * (q + 1) + 1 = (2 * q + 1) + 2 := by omega
        rw [he, Nat.pow_add, Nat.pow_two, Nat.mul_comm]
      have hsum_eq :
          ((y + 1) ^ (2 * (q + 1) + 1) + 1) + (y + 1 + 1) * y =
          (y + 1) * (y + 1) * ((y + 1) ^ (2 * q + 1) + 1) := by
        calc
          ((y + 1) ^ (2 * (q + 1) + 1) + 1) + (y + 1 + 1) * y
              = (y + 1) * (y + 1) * (y + 1) ^ (2 * q + 1) + ((y + 1 + 1) * y + 1) := by
                  rw [hpow_step]; omega
          _ = (y + 1) * (y + 1) * (y + 1) ^ (2 * q + 1) + (y + 1) * (y + 1) * 1 := by
                  rw [← hsq, Nat.mul_one]
          _ = (y + 1) * (y + 1) * ((y + 1) ^ (2 * q + 1) + 1) :=
                  (Nat.mul_add _ _ _).symm
      have hsum_dvd : (y + 1 + 1) ∣ ((y + 1) ^ (2 * (q + 1) + 1) + 1) + (y + 1 + 1) * y := by
        rw [hsum_eq]
        exact dvd_mul_left_of_dvd ih _
      exact (Nat.dvd_add_left (Nat.dvd_mul_right (y + 1 + 1) y)).mp hsum_dvd

private theorem add_one_dvd_pow_even_sub_one (x m : Nat) (hx : 1 ≤ x) :
    (x + 1) ∣ (x ^ (2 * m) - 1) := by
  have hx2 : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx
  have h1 : (x ^ 2 - 1) ∣ ((x ^ 2) ^ m - 1) := sub_one_dvd_pow_sub_one (x ^ 2) m hx2
  rw [← Nat.pow_mul] at h1
  have h2 : (x + 1) ∣ (x ^ 2 - 1) := by
    cases x with
    | zero => omega
    | succ y =>
      have hsq : (y + 1) ^ 2 = (y + 1 + 1) * y + 1 := by
        rw [Nat.pow_two]; exact succ_sq_eq y
      have heq : (y + 1) ^ 2 - 1 = (y + 1 + 1) * y := by rw [hsq]; omega
      rw [heq]
      exact Nat.dvd_mul_right _ _
  exact Nat.dvd_trans h2 h1

private theorem pow_mul_mod_one {c b : Nat} (hb : 2 ^ b % c = 1) (q : Nat) (hc : 1 < c) :
    2 ^ (b * q) % c = 1 := by
  induction q with
  | zero => simp [Nat.mod_eq_of_lt hc]
  | succ q ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hb, Nat.mul_one, Nat.mod_eq_of_lt hc]

private theorem pow_mod_one_gcd (c a b : Nat) (hc : 1 < c)
    (ha : 2 ^ a % c = 1) (hb : 2 ^ b % c = 1) :
    2 ^ Nat.gcd a b % c = 1 := by
  by_cases hb0 : b = 0
  · subst hb0; simpa using ha
  · have hlt : a % b < b := Nat.mod_lt a (by omega)
    have hbq : 2 ^ (b * (a / b)) % c = 1 := pow_mul_mod_one hb (a / b) hc
    have hrem : 2 ^ (a % b) % c = 1 := by
      have hdecomp : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
      have h1 := ha
      rw [hdecomp, Nat.pow_add, Nat.mul_mod, hbq, Nat.one_mul, Nat.mod_mod] at h1
      exact h1
    have ih := pow_mod_one_gcd c b (a % b) hc hb hrem
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd]
    exact ih
termination_by b

private theorem dvd_pow_gcd_sub_one {c a b : Nat}
    (ha : c ∣ 2 ^ a - 1) (hb : c ∣ 2 ^ b - 1) :
    c ∣ 2 ^ Nat.gcd a b - 1 := by
  by_cases hc0 : c = 0
  · subst hc0
    have hzero : ∀ m, 0 ∣ 2 ^ m - 1 → m = 0 := by
      intro m hm
      have hm0 : 2 ^ m - 1 = 0 := Nat.zero_dvd.mp hm
      cases m with
      | zero => rfl
      | succ m' =>
        have : 0 < 2 ^ m' := Nat.pow_pos (by decide)
        rw [Nat.pow_succ'] at hm0; omega
    rw [hzero a ha, hzero b hb]; simp
  · by_cases hc1 : c = 1
    · subst hc1; exact Nat.one_dvd _
    · have hc : 1 < c := by omega
      have htoMod : ∀ m, c ∣ 2 ^ m - 1 → 2 ^ m % c = 1 := by
        intro m hm
        obtain ⟨t, ht⟩ := hm
        have hge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        have hm' : 2 ^ m = c * t + 1 := by omega
        rw [hm', Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hmod := pow_mod_one_gcd c a b hc (htoMod a ha) (htoMod b hb)
      have hge : 1 ≤ 2 ^ Nat.gcd a b := Nat.one_le_pow _ 2 (by decide)
      have hdm := Nat.div_add_mod (2 ^ Nat.gcd a b) c
      rw [hmod] at hdm
      exact ⟨2 ^ Nat.gcd a b / c, by omega⟩

private theorem gcd_odd_pow_two (q k : Nat) : Nat.gcd (2 * q + 1) (2 ^ k) = 1 := by
  induction k with
  | zero => exact Nat.gcd_one_right _
  | succ k ih =>
    let g := Nat.gcd (2 * q + 1) (2 ^ (k + 1))
    have hg1 : g ∣ 2 * q + 1 := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ 2 * 2 ^ k := by
      rw [← Nat.pow_succ']
      exact Nat.gcd_dvd_right _ _
    have hg_odd : g % 2 = 1 := by
      obtain ⟨t, ht⟩ := hg1
      by_cases he : g % 2 = 0
      · obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero he
        rw [hs, Nat.mul_assoc] at ht; omega
      · omega
    have hcop2 : Nat.gcd g 2 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, hg_odd, Nat.gcd_one_left]
    have hgk : g ∣ 2 ^ k := dvd_of_gcd_one_mul hcop2 hg2
    have hgd : g ∣ Nat.gcd (2 * q + 1) (2 ^ k) := Nat.dvd_gcd hg1 hgk
    rw [ih] at hgd
    exact Nat.eq_one_of_dvd_one hgd

private theorem gcd_d_pow_two_pair {d k : Nat} (hd1 : 1 ≤ d) (hdk : d < 2 ^ k) :
    Nat.gcd d (2 ^ k) = 2 ^ v2 d ∧ Nat.gcd (2 * d) (2 ^ k) = 2 * 2 ^ v2 d := by
  obtain ⟨q, hq⟩ := v2_spec (by omega : d ≠ 0)
  let e := v2 d
  have he_lt : e < k := by
    have hle : 2 ^ e ≤ d := by
      calc
        2 ^ e ≤ 2 ^ e * (2 * q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        _ = d := hq.symm
    have hlt : 2 ^ e < 2 ^ k := Nat.lt_of_le_of_lt hle hdk
    by_cases h : e < k
    · exact h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ e)
      omega
  have hk1 : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hk2 : 2 ^ k = (2 * 2 ^ e) * 2 ^ (k - e - 1) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  constructor
  · calc
      Nat.gcd d (2 ^ k) = Nat.gcd (2 ^ e * (2 * q + 1)) (2 ^ e * 2 ^ (k - e)) := by
        rw [hq, hk1]
      _ = 2 ^ e * Nat.gcd (2 * q + 1) (2 ^ (k - e)) := Nat.gcd_mul_left _ _ _
      _ = 2 ^ e := by rw [gcd_odd_pow_two, Nat.mul_one]
  · have h2d : 2 * d = (2 * 2 ^ e) * (2 * q + 1) := by
      calc
        2 * d = 2 * (2 ^ e * (2 * q + 1)) := by rw [hq]
        _ = (2 * 2 ^ e) * (2 * q + 1) := (Nat.mul_assoc _ _ _).symm
    calc
      Nat.gcd (2 * d) (2 ^ k) = Nat.gcd ((2 * 2 ^ e) * (2 * q + 1)) ((2 * 2 ^ e) * 2 ^ (k - e - 1)) := by
        rw [h2d, hk2]
      _ = (2 * 2 ^ e) * Nat.gcd (2 * q + 1) (2 ^ (k - e - 1)) := Nat.gcd_mul_left _ _ _
      _ = 2 * 2 ^ e := by rw [gcd_odd_pow_two, Nat.mul_one]

/-- **§28 Lemma — Fermat Ladder (General Proof):**
    For every `n = 2^k` and `1 ≤ d < n`, `gcd(2^d + 1, 2^n - 1) = 2^(gcd(d, n)) + 1 = 2^(2^(v₂(d))) + 1`. -/
theorem fermat_ladder_gcd {k d : Nat} (hd1 : 1 ≤ d) (hdk : d < 2 ^ k) :
    Nat.gcd (2 ^ d + 1) (2 ^ (2 ^ k) - 1) = 2 ^ (Nat.gcd d (2 ^ k)) + 1 := by
  have ⟨hg1, hg2⟩ := gcd_d_pow_two_pair hd1 hdk
  obtain ⟨q, hq⟩ := v2_spec (by omega : d ≠ 0)
  let e := v2 d
  let g := 2 ^ e
  have he_lt : e < k := by
    have hle : g ≤ d := by
      calc
        g ≤ g * (2 * q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        _ = d := hq.symm
    have hlt : 2 ^ e < 2 ^ k := Nat.lt_of_le_of_lt hle hdk
    by_cases h : e < k
    · exact h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ e)
      omega
  have hdvd_left : (2 ^ g + 1) ∣ (2 ^ d + 1) := by
    have hpow : 2 ^ d = (2 ^ g) ^ (2 * q + 1) := by rw [← Nat.pow_mul, ← hq]
    rw [hpow]
    exact add_one_dvd_pow_odd_add_one (2 ^ g) q
  have hdvd_right : (2 ^ g + 1) ∣ (2 ^ (2 ^ k) - 1) := by
    have hkeq : 2 ^ k = g * (2 * 2 ^ (k - e - 1)) := by
      dsimp only [g]
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    have hpow : 2 ^ (2 ^ k) = (2 ^ g) ^ (2 * 2 ^ (k - e - 1)) := by
      rw [← Nat.pow_mul, ← hkeq]
    rw [hpow]
    exact add_one_dvd_pow_even_sub_one (2 ^ g) (2 ^ (k - e - 1)) (Nat.one_le_pow g 2 (by decide))
  let c := Nat.gcd (2 ^ d + 1) (2 ^ (2 ^ k) - 1)
  have h1 : (2 ^ g + 1) ∣ c := Nat.dvd_gcd hdvd_left hdvd_right
  have hc_2d : c ∣ 2 ^ (2 * d) - 1 := by
    have hsq : 2 ^ (2 * d) - 1 = (2 ^ d + 1) * (2 ^ d - 1) := by
      have hge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have h1' : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [Nat.two_mul, Nat.pow_add]
      have h2' : (2 ^ d + 1) * (2 ^ d - 1) + 1 = 2 ^ d * 2 ^ d := by
        calc
          (2 ^ d + 1) * (2 ^ d - 1) + 1
              = 2 ^ d * (2 ^ d - 1) + (2 ^ d - 1) + 1 := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 ^ d * (2 ^ d - 1) + 2 ^ d := by rw [Nat.add_assoc, Nat.sub_add_cancel hge]
          _ = 2 ^ d * (2 ^ d - 1) + 2 ^ d * 1 := by rw [Nat.mul_one]
          _ = 2 ^ d * ((2 ^ d - 1) + 1) := (Nat.mul_add _ _ _).symm
          _ = 2 ^ d * 2 ^ d := by rw [Nat.sub_add_cancel hge]
      rw [h1']; omega
    rw [hsq]
    exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _)
  have hc_2g : c ∣ 2 ^ (2 * g) - 1 := by
    have h := dvd_pow_gcd_sub_one hc_2d (Nat.gcd_dvd_right _ _)
    rw [hg2] at h
    exact h
  have hc_prod : c ∣ (2 ^ g - 1) * (2 ^ g + 1) := by
    have hsq : 2 ^ (2 * g) - 1 = (2 ^ g - 1) * (2 ^ g + 1) := by
      have hge : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by decide)
      have h1' : 2 ^ (2 * g) = 2 ^ g * 2 ^ g := by rw [Nat.two_mul, Nat.pow_add]
      have h2' : (2 ^ g - 1) * (2 ^ g + 1) + 1 = 2 ^ g * 2 ^ g := by
        calc
          (2 ^ g - 1) * (2 ^ g + 1) + 1
              = (2 ^ g - 1) * 2 ^ g + (2 ^ g - 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]
          _ = (2 ^ g - 1) * 2 ^ g + 2 ^ g := by rw [Nat.add_assoc, Nat.sub_add_cancel hge]
          _ = (2 ^ g - 1) * 2 ^ g + 1 * 2 ^ g := by rw [Nat.one_mul]
          _ = ((2 ^ g - 1) + 1) * 2 ^ g := (Nat.add_mul _ _ _).symm
          _ = 2 ^ g * 2 ^ g := by rw [Nat.sub_add_cancel hge]
      rw [h1']; omega
    rw [← hsq]
    exact hc_2g
  have hcop : Nat.gcd c (2 ^ g - 1) = 1 := by
    let r := Nat.gcd c (2 ^ g - 1)
    have hr_plus : r ∣ 2 ^ d + 1 := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hr_minus : r ∣ 2 ^ d - 1 := by
      have hpow : 2 ^ d = (2 ^ g) ^ (2 * q + 1) := by rw [← Nat.pow_mul, ← hq]
      rw [hpow]
      exact Nat.dvd_trans (Nat.gcd_dvd_right _ _)
        (sub_one_dvd_pow_sub_one (2 ^ g) (2 * q + 1) (Nat.one_le_pow g 2 (by decide)))
    have hge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hr2 : r ∣ 2 := by
      have hsum : (2 ^ d - 1) + 2 = 2 ^ d + 1 := by omega
      rw [← hsum] at hr_plus
      exact (Nat.dvd_add_right hr_minus).mp hr_plus
    have hodd : (2 ^ d + 1) % 2 = 1 := by
      cases d with
      | zero => omega
      | succ d' => rw [Nat.pow_succ']; omega
    obtain ⟨t, ht⟩ := hr2
    have hr_ne0 : r ≠ 0 := by intro h0; rw [h0] at ht; simp at ht
    have hr_ne2 : r ≠ 2 := by
      intro h2
      obtain ⟨s, hs⟩ := hr_plus
      rw [h2] at hs; omega
    have hr_le2 : r ≤ 2 := by
      cases t with
      | zero => simp at ht
      | succ t' =>
        have : r * 1 ≤ r * (t' + 1) := Nat.mul_le_mul_left r (by omega)
        omega
    omega
  have h2 : c ∣ 2 ^ g + 1 := dvd_of_gcd_one_mul hcop hc_prod
  rw [hg1]
  exact Nat.dvd_antisymm h2 h1

/-- Fermat Ladder for `n = 32` (`F_0=3, F_1=5, F_2=17, F_3=257, F_4=65537`) and SHA-256 pairs. -/
theorem fermat_ladder_n32_sha256_pairs :
    Nat.gcd (2 ^ 20 + 1) (2 ^ 32 - 1) = 17 ∧
    Nat.gcd (2 ^ 14 + 1) (2 ^ 32 - 1) = 5 ∧
    Nat.gcd (2 ^ 11 + 1) (2 ^ 32 - 1) = 3 ∧
    Nat.gcd (2 ^ 5 + 1) (2 ^ 32 - 1) = 3 ∧
    Nat.gcd (2 ^ 19 + 1) (2 ^ 32 - 1) = 3 ∧
    Nat.gcd (2 ^ 8 + 1) (2 ^ 32 - 1) = 257 ∧
    Nat.gcd (2 ^ 16 + 1) (2 ^ 32 - 1) = 65537 := by
  decide

/-! ### 2. Theorem 28 (Corrected) — Carry-Free `D(x, 2^p) mod q` ≤ 6 Classes and `n = 2d` Collapse -/

/-- Carry-free integer operator `Q_ℤ(x) = x + f(x)` and XOR-input difference `D_ℤ(x, S)`. -/
def Q_int {n : Nat} (f : BitVec n → BitVec n) (x : BitVec n) : Int :=
  (x.toNat : Int) + ((f x).toNat : Int)

def D_int {n : Nat} (f : BitVec n → BitVec n) (x S : BitVec n) : Int :=
  Q_int f (x ^^^ S) - Q_int f x

private theorem nat_and_two_pow (x p : Nat) :
    (x &&& 2 ^ p) = if x.testBit p then 2 ^ p else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hpi : p = i
  · subst hpi
    cases hx : x.testBit p <;> simp
  · cases hx : x.testBit p <;> simp [hpi]

private theorem int_xor_two_pow_sub (x p : Nat) :
    ((x ^^^ 2 ^ p : Nat) : Int) - (x : Int) =
      if x.testBit p then -((2 ^ p : Nat) : Int) else ((2 ^ p : Nat) : Int) := by
  have h := nat_xor_add_two_and x (2 ^ p)
  rw [nat_and_two_pow] at h
  cases hx : x.testBit p
  · rw [hx] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h ⊢
    omega
  · rw [hx] at h
    simp only [↓reduceIte] at h ⊢
    omega

private theorem nat_xor_two_pow_testBit_ne (x p q : Nat) (hne : p ≠ q) :
    (x ^^^ 2 ^ p).testBit q = x.testBit q := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  simp [hne]

private theorem int_xor_two_bits_sub (x j1 j2 : Nat) (hne : j1 ≠ j2) :
    ((x ^^^ 2 ^ j1 ^^^ 2 ^ j2 : Nat) : Int) - (x : Int) =
      (if x.testBit j1 then -((2 ^ j1 : Nat) : Int) else ((2 ^ j1 : Nat) : Int)) +
      (if x.testBit j2 then -((2 ^ j2 : Nat) : Int) else ((2 ^ j2 : Nat) : Int)) := by
  have h1 := int_xor_two_pow_sub x j1
  have h2 := int_xor_two_pow_sub (x ^^^ 2 ^ j1) j2
  rw [nat_xor_two_pow_testBit_ne x j1 j2 hne] at h2
  omega

private theorem rot_pair_ne {n r1 r2 p : Nat}
    (hr12 : r1 < r2) (hr2 : r2 < n) :
    (p + n - r1) % n ≠ (p + n - r2) % n := by
  intro heq
  let j1 := (p + n - r1) % n
  let j2 := (p + n - r2) % n
  have hj2_lt : j2 < n := Nat.mod_lt _ (by omega)
  have h1 : (p + n - r2 + (r2 - r1)) % n = j1 := by
    have : p + n - r2 + (r2 - r1) = p + n - r1 := by omega
    rw [this]
  have h2 : (j2 + (r2 - r1)) % n = j1 := by
    rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hj : j1 = j2 := heq
  rw [hj] at h2
  by_cases hlt : j2 + (r2 - r1) < n
  · rw [Nat.mod_eq_of_lt hlt] at h2; omega
  · have hlt' : j2 + (r2 - r1) - n < n := by omega
    have hmod : (j2 + (r2 - r1)) % n = j2 + (r2 - r1) - n := by
      calc
        (j2 + (r2 - r1)) % n = ((j2 + (r2 - r1) - n) + n) % n := by congr 1; omega
        _ = (j2 + (r2 - r1) - n) % n := Nat.add_mod_right _ _
        _ = j2 + (r2 - r1) - n := Nat.mod_eq_of_lt hlt'
    rw [hmod] at h2; omega

private theorem dvd_two_pow_pair_of_fermat {n r1 r2 p q : Nat}
    (hr12 : r1 < r2) (hr2 : r2 < n)
    (hq1 : q ∣ 2 ^ (r2 - r1) + 1) (hq2 : q ∣ 2 ^ n - 1) :
    q ∣ 2 ^ ((p + n - r1) % n) + 2 ^ ((p + n - r2) % n) := by
  let d := r2 - r1
  let j1 := (p + n - r1) % n
  let j2 := (p + n - r2) % n
  have hsum_mod : (j2 + d) % n = j1 := by
    have h1 : (p + n - r2 + d) % n = (p + n - r1) % n := by
      have : p + n - r2 + d = p + n - r1 := by dsimp only [d]; omega
      rw [this]
    calc
      (j2 + d) % n = ((p + n - r2) % n + d % n) % n := by rw [Nat.add_mod, Nat.mod_mod]
      _ = (p + n - r2 + d) % n := (Nat.add_mod _ _ _).symm
      _ = j1 := h1
  have hj1_lt : j1 < n := Nat.mod_lt _ (by omega)
  have hj2_lt : j2 < n := Nat.mod_lt _ (by omega)
  by_cases hlt : j2 + d < n
  · have hj1_eq : j1 = j2 + d := by
      rw [← hsum_mod, Nat.mod_eq_of_lt hlt]
    have hfac : 2 ^ j1 + 2 ^ j2 = 2 ^ j2 * (2 ^ d + 1) := by
      rw [hj1_eq, Nat.pow_add, Nat.mul_add, Nat.mul_one]
    rw [hfac]
    exact dvd_mul_left_of_dvd hq1 _
  · have hrem : j2 + d - n < n := by dsimp only [d]; omega
    have hmod : (j2 + d) % n = j2 + d - n := by
      calc
        (j2 + d) % n = ((j2 + d - n) + n) % n := by congr 1; omega
        _ = (j2 + d - n) % n := Nat.add_mod_right _ _
        _ = j2 + d - n := Nat.mod_eq_of_lt hrem
    have hj1_eq : j1 + n = j2 + d := by omega
    have hmul : 2 ^ n * (2 ^ j1 + 2 ^ j2) = 2 ^ j2 * ((2 ^ d + 1) + (2 ^ n - 1)) := by
      have h1 : 2 ^ n * 2 ^ j1 = 2 ^ j2 * 2 ^ d := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h2 : 2 ^ n * 2 ^ j2 = 2 ^ j2 * 2 ^ n := Nat.mul_comm _ _
      have hge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have h3 : 2 ^ d + 2 ^ n = (2 ^ d + 1) + (2 ^ n - 1) := by omega
      rw [Nat.mul_add, h1, h2, ← Nat.mul_add, h3]
    have hdiv_mul : q ∣ 2 ^ n * (2 ^ j1 + 2 ^ j2) := by
      rw [hmul]
      exact dvd_mul_left_of_dvd (Nat.dvd_add hq1 hq2) _
    have hq_odd : q % 2 = 1 := by
      have hodd : (2 ^ (r2 - r1) + 1) % 2 = 1 := by
        have hdecomp : r2 - r1 = (r2 - r1 - 1) + 1 := by omega
        rw [hdecomp, Nat.pow_succ']; omega
      obtain ⟨t, ht⟩ := hq1
      by_cases he : q % 2 = 0
      · obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero he
        rw [hs, Nat.mul_assoc] at ht
        rw [ht] at hodd
        omega
      · omega
    have hcop : Nat.gcd q (2 ^ n) = 1 := by
      have hqeq : q = 2 * (q / 2) + 1 := by omega
      rw [hqeq]
      exact gcd_odd_pow_two (q / 2) n
    exact dvd_of_gcd_one_mul hcop hdiv_mul

private theorem int_emod_eq_of_sub_eq {a b c q : Int} (heq : a - b = c) (hdvd : q ∣ c) :
    a % q = b % q := by
  obtain ⟨k, hk⟩ := hdvd
  have ha : a = b + q * k := by omega
  rw [ha, Int.add_mul_emod_self_left]

private theorem ofNat_two_pow_toNat {n k : Nat} (hk : k < n) :
    (BitVec.ofNat n (2 ^ k)).toNat = 2 ^ k := by
  have hlt : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  simp [Nat.mod_eq_of_lt hlt]

/-- **Theorem 28 (Corrected — Fermat Structure, At Most 6 Classes):**
    when `q ∣ gcd(2^(r₂-r₁) + 1, 2^n - 1)`, the carry-free difference `D_ℤ(x, 2^p) mod q`
    takes at most 6 residue classes `{±S, ±S ± 2b} mod q` (`S = 2^p`, `b = 2^((p-r₁) mod n)`). -/
theorem theorem28_six_classes {n r1 r2 p q : Nat}
    (hr12 : r1 < r2) (hr2 : r2 < n) (hp : p < n)
    (hq1 : q ∣ 2 ^ (r2 - r1) + 1) (hq2 : q ∣ 2 ^ n - 1)
    (f : BitVec n → BitVec n)
    (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : f (BitVec.ofNat n (2 ^ p)) =
      BitVec.ofNat n (2 ^ ((p + n - r1) % n)) ^^^ BitVec.ofNat n (2 ^ ((p + n - r2) % n)))
    (x : BitVec n) :
    let S : Int := ((2 ^ p : Nat) : Int)
    let b : Int := ((2 ^ ((p + n - r1) % n) : Nat) : Int)
    let D : Int := D_int f x (BitVec.ofNat n (2 ^ p))
    D % (q : Int) = S % (q : Int) ∨
    D % (q : Int) = (-S) % (q : Int) ∨
    D % (q : Int) = (S + 2 * b) % (q : Int) ∨
    D % (q : Int) = (S - 2 * b) % (q : Int) ∨
    D % (q : Int) = (-S + 2 * b) % (q : Int) ∨
    D % (q : Int) = (-S - 2 * b) % (q : Int) := by
  dsimp only
  let j1 := (p + n - r1) % n
  let j2 := (p + n - r2) % n
  have hj1_lt : j1 < n := Nat.mod_lt _ (by omega)
  have hj2_lt : j2 < n := Nat.mod_lt _ (by omega)
  have hjne : j1 ≠ j2 := rot_pair_ne hr12 hr2
  have hdx : ((x ^^^ BitVec.ofNat n (2 ^ p)).toNat : Int) - (x.toNat : Int) =
      if x.toNat.testBit p then -((2 ^ p : Nat) : Int) else ((2 ^ p : Nat) : Int) := by
    rw [BitVec.toNat_xor, ofNat_two_pow_toNat hp]
    exact int_xor_two_pow_sub x.toNat p
  have hdf : ((f (x ^^^ BitVec.ofNat n (2 ^ p))).toNat : Int) - ((f x).toNat : Int) =
      (if (f x).toNat.testBit j1 then -((2 ^ j1 : Nat) : Int) else ((2 ^ j1 : Nat) : Int)) +
      (if (f x).toNat.testBit j2 then -((2 ^ j2 : Nat) : Int) else ((2 ^ j2 : Nat) : Int)) := by
    rw [hf_xor, hf_bit, ← BitVec.xor_assoc, BitVec.toNat_xor, BitVec.toNat_xor,
      ofNat_two_pow_toNat hj1_lt, ofNat_two_pow_toNat hj2_lt]
    exact int_xor_two_bits_sub (f x).toNat j1 j2 hjne
  have hD : D_int f x (BitVec.ofNat n (2 ^ p)) =
      (if x.toNat.testBit p then -((2 ^ p : Nat) : Int) else ((2 ^ p : Nat) : Int)) +
      ((if (f x).toNat.testBit j1 then -((2 ^ j1 : Nat) : Int) else ((2 ^ j1 : Nat) : Int)) +
       (if (f x).toNat.testBit j2 then -((2 ^ j2 : Nat) : Int) else ((2 ^ j2 : Nat) : Int))) := by
    unfold D_int Q_int; omega
  obtain ⟨t, ht⟩ := dvd_two_pow_pair_of_fermat (p := p) hr12 hr2 hq1 hq2
  have hq_pair : (q : Int) ∣ (((2 ^ j1 : Nat) : Int) + ((2 ^ j2 : Nat) : Int)) :=
    ⟨(t : Int), congrArg Int.ofNat ht⟩
  have hq_neg : (q : Int) ∣ -(((2 ^ j1 : Nat) : Int) + ((2 ^ j2 : Nat) : Int)) :=
    Int.dvd_neg.mpr hq_pair
  dsimp only [j1, j2] at hD hq_pair hq_neg
  rw [hD]
  cases x.toNat.testBit p <;>
    cases (f x).toNat.testBit ((p + n - r1) % n) <;>
    cases (f x).toNat.testBit ((p + n - r2) % n) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · left; exact int_emod_eq_of_sub_eq (by omega) hq_pair
  · right; right; left; exact int_emod_eq_of_sub_eq (by omega) hq_neg
  · right; right; right; left; exact int_emod_eq_of_sub_eq (by omega) hq_pair
  · left; exact int_emod_eq_of_sub_eq (by omega) hq_neg
  · right; left; exact int_emod_eq_of_sub_eq (by omega) hq_pair
  · right; right; right; right; left; exact int_emod_eq_of_sub_eq (by omega) hq_neg
  · right; right; right; right; right; exact int_emod_eq_of_sub_eq (by omega) hq_pair
  · right; left; exact int_emod_eq_of_sub_eq (by omega) hq_neg

/-- **Theorem 28 — Collapse 2 (`n = 2d` Regime):**
    when `n = 2(r₂ - r₁)`, the identity `f(x)_{j₁} = f(x)_{j₂}` holds and
    `D_ℤ(x, 2^p) mod q` takes only values in `{+S, -S} mod q` (at most 2 classes). -/
theorem theorem28_collapse_two_classes {n r1 r2 p q : Nat}
    (hr12 : r1 < r2) (hr2 : r2 < n) (hp : p < n)
    (hq1 : q ∣ 2 ^ (r2 - r1) + 1) (hq2 : q ∣ 2 ^ n - 1)
    (f : BitVec n → BitVec n)
    (hf_xor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (hf_bit : f (BitVec.ofNat n (2 ^ p)) =
      BitVec.ofNat n (2 ^ ((p + n - r1) % n)) ^^^ BitVec.ofNat n (2 ^ ((p + n - r2) % n)))
    (x : BitVec n)
    (hbit_eq : (f x).toNat.testBit ((p + n - r1) % n) = (f x).toNat.testBit ((p + n - r2) % n)) :
    let S : Int := ((2 ^ p : Nat) : Int)
    let D : Int := D_int f x (BitVec.ofNat n (2 ^ p))
    D % (q : Int) = S % (q : Int) ∨ D % (q : Int) = (-S) % (q : Int) := by
  dsimp only
  let j1 := (p + n - r1) % n
  let j2 := (p + n - r2) % n
  have hj1_lt : j1 < n := Nat.mod_lt _ (by omega)
  have hj2_lt : j2 < n := Nat.mod_lt _ (by omega)
  have hjne : j1 ≠ j2 := rot_pair_ne hr12 hr2
  have hdx : ((x ^^^ BitVec.ofNat n (2 ^ p)).toNat : Int) - (x.toNat : Int) =
      if x.toNat.testBit p then -((2 ^ p : Nat) : Int) else ((2 ^ p : Nat) : Int) := by
    rw [BitVec.toNat_xor, ofNat_two_pow_toNat hp]
    exact int_xor_two_pow_sub x.toNat p
  have hdf : ((f (x ^^^ BitVec.ofNat n (2 ^ p))).toNat : Int) - ((f x).toNat : Int) =
      (if (f x).toNat.testBit j1 then -((2 ^ j1 : Nat) : Int) else ((2 ^ j1 : Nat) : Int)) +
      (if (f x).toNat.testBit j2 then -((2 ^ j2 : Nat) : Int) else ((2 ^ j2 : Nat) : Int)) := by
    rw [hf_xor, hf_bit, ← BitVec.xor_assoc, BitVec.toNat_xor, BitVec.toNat_xor,
      ofNat_two_pow_toNat hj1_lt, ofNat_two_pow_toNat hj2_lt]
    exact int_xor_two_bits_sub (f x).toNat j1 j2 hjne
  have hD : D_int f x (BitVec.ofNat n (2 ^ p)) =
      (if x.toNat.testBit p then -((2 ^ p : Nat) : Int) else ((2 ^ p : Nat) : Int)) +
      ((if (f x).toNat.testBit j1 then -((2 ^ j1 : Nat) : Int) else ((2 ^ j1 : Nat) : Int)) +
       (if (f x).toNat.testBit j2 then -((2 ^ j2 : Nat) : Int) else ((2 ^ j2 : Nat) : Int))) := by
    unfold D_int Q_int; omega
  obtain ⟨t, ht⟩ := dvd_two_pow_pair_of_fermat (p := p) hr12 hr2 hq1 hq2
  have hq_pair : (q : Int) ∣ (((2 ^ j1 : Nat) : Int) + ((2 ^ j2 : Nat) : Int)) :=
    ⟨(t : Int), congrArg Int.ofNat ht⟩
  have hq_neg : (q : Int) ∣ -(((2 ^ j1 : Nat) : Int) + ((2 ^ j2 : Nat) : Int)) :=
    Int.dvd_neg.mpr hq_pair
  rw [hD, hbit_eq]
  cases x.toNat.testBit p <;> cases (f x).toNat.testBit j2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · left; exact int_emod_eq_of_sub_eq (by omega) hq_pair
  · left; exact int_emod_eq_of_sub_eq (by omega) hq_neg
  · right; exact int_emod_eq_of_sub_eq (by omega) hq_pair
  · right; exact int_emod_eq_of_sub_eq (by omega) hq_neg

/-! ### 3. Concrete Verifications (`n = 8, [1,5] mod 17` and `n = 16, q = 257` Overflow Counterexample) -/

def rot1_5_8 (x : BitVec 8) : BitVec 8 :=
  x.rotateRight 1 ^^^ x.rotateRight 5

/-- `n = 8, [1,5], q = 17` (`n = 2d = 8`): for all `(p, x)`, carry-free `D_ℤ mod 17 ∈ {±2^p} mod 17`. -/
theorem theorem28_n8_1_5_mod17_exact2 :
    ∀ p : Fin 8, ∀ x : Fin 256,
      let S : BitVec 8 := BitVec.ofNat 8 (2 ^ p.val)
      let D : Int := D_int rot1_5_8 (BitVec.ofNat 8 x.val) S
      D % 17 = ((2 ^ p.val : Nat) : Int) % 17 ∨
      D % 17 = (-((2 ^ p.val : Nat) : Int)) % 17 := by
  decide +kernel

/-- **Coverage Bound Counterexample (`n = 16`, `q = 257`):**
    While the carry-free `D_ℤ mod 257` produces only 2 classes, the carry in the real
    `mod 2^16` addition causes `ΔQ mod 257` to produce 4 distinct residues (`[1, 0, 2, 256]`). -/
def rot1_9_16 (x : BitVec 16) : BitVec 16 :=
  x.rotateRight 1 ^^^ x.rotateRight 9

def mod257List (xs : List (BitVec 16)) : List Nat :=
  xs.map fun x => (Q rot1_9_16 (x ^^^ 1#16) - Q rot1_9_16 x).toNat % 257

theorem theorem28_n16_q257_wrap_exceeds_2 :
    let samples : List (BitVec 16) := [0x0000#16, 0x0001#16, 0x0100#16, 0x0101#16]
    let vals := mod257List samples
    vals = [1, 0, 2, 256] ∧ (vals.eraseDups).length = 4 := by
  decide

end ShadowNAF