-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.A4Inverse
import ShadowNAF.B4Rank

namespace ShadowNAF

/-! ### 1. XorDiffLaw Strengthening — Single-Row Carry-Pinning Affine Identity (Theorem 2.2) -/

/-- `XorDiffLaw` reachability condition (`C := d ⊕ S`). -/
def nafXorValid (S d : BitVec 32) : Bool :=
  let C := d ^^^ S
  ((C &&& 1#32) == 0#32) &&
  ((((C >>> 1) ^^^ C) &&& (~~~S) &&& 0x7FFFFFFF#32) == 0#32)

/-- Single-row carry-pinning affine condition: `S_i = 1 (i < 31) ⇒ W_i = ((d ⊕ S) ≫ 1)_i`. -/
def xorDiffPinning (W S d : BitVec 32) : Bool :=
  ((W ^^^ ((d ^^^ S) >>> 1)) &&& S &&& 0x7FFFFFFF#32) == 0#32

/-- **Theorem 2.2 (Carry-Pinning Affine Characterization):**
    The equation `(W + d) ⊕ W = S` for all `W, S, d : BitVec 32` is exactly equivalent to
    the conjunction of `nafXorValid` and `xorDiffPinning`. -/
theorem xor_diff_pinning_iff (W S d : BitVec 32) :
    ((W + d) ^^^ W = S) ↔ (nafXorValid S d = true ∧ xorDiffPinning W S d = true) := by
  unfold nafXorValid xorDiffPinning
  bv_decide

/-- **XorDiffLaw Existence Characterization:** `W := (d ⊕ S) ≫ 1` is a direct concrete solution
    for every valid `(S, d)`. -/
theorem xor_diff_exists_iff (S d : BitVec 32) :
    (∃ W : BitVec 32, (W + d) ^^^ W = S) ↔ nafXorValid S d = true := by
  constructor
  · rintro ⟨W, hW⟩
    exact ((xor_diff_pinning_iff W S d).mp hW).1
  · intro hv
    refine ⟨(d ^^^ S) >>> 1, (xor_diff_pinning_iff ((d ^^^ S) >>> 1) S d).mpr ⟨hv, ?_⟩⟩
    unfold xorDiffPinning
    bv_decide

/-- **Linear Operator Modular Difference Affine Identity:**
    For any GF(2)-linear `f`, `((W + dW) ⊕ W = S ∧ f(W + dW) - f(W) = dY)`
    is exactly equivalent to two carry-pinning affine equations over `(W, f(W))`. -/
theorem linear_mod_diff_iff
    (f : BitVec 32 → BitVec 32) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (W S dW dY : BitVec 32) :
    ((W + dW) ^^^ W = S ∧ f (W + dW) - f W = dY) ↔
      (nafXorValid S dW = true ∧ nafXorValid (f S) dY = true ∧
       xorDiffPinning W S dW = true ∧ xorDiffPinning (f W) (f S) dY = true) := by
  constructor
  · rintro ⟨hS, hY⟩
    have ⟨hvS, hpS⟩ := (xor_diff_pinning_iff W S dW).mp hS
    have hfw : f (W + dW) = f W + dY := by
      calc
        f (W + dW) = (f (W + dW) - f W) + f W := (BitVec.sub_add_cancel _ _).symm
        _ = dY + f W := by rw [hY]
        _ = f W + dY := BitVec.add_comm _ _
    have hxorY : (f W + dY) ^^^ f W = f S := by
      rw [← hfw, ← hf, hS]
    have ⟨hvY, hpY⟩ := (xor_diff_pinning_iff (f W) (f S) dY).mp hxorY
    exact ⟨hvS, hvY, hpS, hpY⟩
  · rintro ⟨hvS, hvY, hpS, hpY⟩
    have hS : (W + dW) ^^^ W = S := (xor_diff_pinning_iff W S dW).mpr ⟨hvS, hpS⟩
    have hxorY : (f W + dY) ^^^ f W = f S := (xor_diff_pinning_iff (f W) (f S) dY).mpr ⟨hvY, hpY⟩
    have hxorF : f (W + dW) ^^^ f W = f S := by rw [← hf, hS]
    have heq : f (W + dW) = f W + dY := by
      have htmp : f (W + dW) ^^^ f W = (f W + dY) ^^^ f W := hxorF.trans hxorY.symm
      calc
        f (W + dW) = (f (W + dW) ^^^ f W) ^^^ f W := by
          rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        _ = ((f W + dY) ^^^ f W) ^^^ f W := by rw [htmp]
        _ = f W + dY := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    refine ⟨hS, ?_⟩
    rw [heq, BitVec.add_comm (f W) dY, BitVec.add_sub_cancel]

/-! ### 2. Run-NAF Equivalence (Theorem 2.1: Lower and Upper Bounds, Arbitrary 32-Bit) -/

def bitAt32 (x : BitVec 32) (k : Nat) : Bool :=
  ((x.toNat / 2 ^ k) % 2) == 1

def popcountAux32 (x : BitVec 32) : Nat → Nat
  | 0 => 0
  | k + 1 => popcountAux32 x k + (if bitAt32 x k then 1 else 0)

def popcount32 (x : BitVec 32) : Nat := popcountAux32 x 32

/-- Start mask of contiguous `1`-blocks in `S`: `S ∧ ¬(S ≪ 1)`. -/
def runStarts32 (S : BitVec 32) : BitVec 32 :=
  S &&& ~~~(S <<< 1)

/-- Edge mask: `S ⊕ (S ≪ 1)`. -/
def edge32 (S : BitVec 32) : BitVec 32 :=
  S ^^^ (S <<< 1)

/-- Number of distinct contiguous `1`-blocks (runs) in `S`. -/
def runCount32 (S : BitVec 32) : Nat :=
  popcount32 (runStarts32 S)

private theorem bitAt32_xor (a b : BitVec 32) (k : Nat) :
    bitAt32 (a ^^^ b) k = (bitAt32 a k ^^ bitAt32 b k) := by
  unfold bitAt32
  rw [BitVec.toNat_xor, Nat.xor_div_two_pow, ← Nat.pow_one 2, Nat.xor_mod_two_pow, Nat.pow_one]
  have ha : (a.toNat / 2 ^ k) % 2 = 0 ∨ (a.toNat / 2 ^ k) % 2 = 1 := by omega
  have hb : (b.toNat / 2 ^ k) % 2 = 0 ∨ (b.toNat / 2 ^ k) % 2 = 1 := by omega
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [h1, h2]

private theorem bitAt32_and (a b : BitVec 32) (k : Nat) :
    bitAt32 (a &&& b) k = (bitAt32 a k && bitAt32 b k) := by
  unfold bitAt32
  rw [BitVec.toNat_and, Nat.and_div_two_pow, ← Nat.pow_one 2, Nat.and_mod_two_pow, Nat.pow_one]
  have ha : (a.toNat / 2 ^ k) % 2 = 0 ∨ (a.toNat / 2 ^ k) % 2 = 1 := by omega
  have hb : (b.toNat / 2 ^ k) % 2 = 0 ∨ (b.toNat / 2 ^ k) % 2 = 1 := by omega
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [h1, h2]

private theorem bv32_xor_not (x : BitVec 32) : x ^^^ ~~~x = 0xFFFFFFFF#32 := by
  bv_decide

private theorem bitAt32_allOnes : ∀ k : Fin 32, bitAt32 0xFFFFFFFF#32 k.val = true := by
  decide

private theorem bitAt32_not (x : BitVec 32) {k : Nat} (hk : k < 32) :
    bitAt32 (~~~x) k = !(bitAt32 x k) := by
  have h := congrArg (fun u => bitAt32 u k) (bv32_xor_not x)
  rw [bitAt32_xor, bitAt32_allOnes ⟨k, hk⟩] at h
  cases hx : bitAt32 x k <;> cases hnx : bitAt32 (~~~x) k <;> simp_all

private theorem bitAt32_shl1 (x : BitVec 32) {k : Nat} (hk : k < 32) :
    bitAt32 (x <<< 1) k = (if k = 0 then false else bitAt32 x (k - 1)) := by
  unfold bitAt32
  have hshl : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hshl]
  cases k with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one, ↓reduceIte]
    have h0 : ((x.toNat * 2) % 2 ^ 32) % 2 = 0 := by omega
    rw [h0]; rfl
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let q := x.toNat / 2 ^ 31
    let r := x.toNat % 2 ^ 31
    have hxlt : x.toNat < 2 ^ 32 := x.isLt
    have hrlt : r < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have hdecomp : 2 ^ 31 * q + r = x.toNat := Nat.div_add_mod x.toNat (2 ^ 31)
    have hmul : x.toNat * 2 = 2 ^ 32 * q + 2 * r := by
      have : 2 ^ 32 = 2 ^ 31 * 2 := by decide
      omega
    have hmod32 : (x.toNat * 2) % 2 ^ 32 = 2 * r := by
      rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * r < 2 ^ 32)]
    have hdiv_lhs : (2 * r) / 2 ^ (m + 1) = r / 2 ^ m := by
      rw [Nat.pow_succ', Nat.mul_div_mul_left r (2 ^ m) (by decide : 0 < 2)]
    have hm30 : m ≤ 30 := by omega
    have h31 : 2 ^ 31 = 2 ^ m * (2 * 2 ^ (30 - m)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have hx2 : x.toNat = 2 ^ m * (2 * 2 ^ (30 - m) * q) + r := by
      rw [← hdecomp, h31, Nat.mul_assoc]
    have hdiv_rhs : x.toNat / 2 ^ m = 2 * 2 ^ (30 - m) * q + r / 2 ^ m := by
      rw [hx2, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    have hpar : (x.toNat / 2 ^ m) % 2 = (r / 2 ^ m) % 2 := by
      rw [hdiv_rhs, Nat.mul_assoc, Nat.mul_add_mod]
    rw [hmod32, hdiv_lhs, hpar]

private theorem mod_pow2_eq_of_bitAt32 {a b : Nat} :
    ∀ k, (∀ i < k, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a % 2 ^ k = b % 2 ^ k
  | 0, _ => by simp [Nat.mod_one]
  | k + 1, h => by
    have ih := mod_pow2_eq_of_bitAt32 k (fun i hi => h i (by omega))
    have hk := h k (by omega)
    have hstep : ∀ n : Nat, n % 2 ^ (k + 1) = 2 ^ k * ((n / 2 ^ k) % 2) + n % 2 ^ k := by
      intro n
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hdm := Nat.div_add_mod n (2 ^ k)
      have hdm2 := Nat.div_add_mod (n / 2 ^ k) 2
      have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt n hpos
      have hq2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
      have hn : n = (2 ^ k * 2) * (n / 2 ^ k / 2) + (2 ^ k * ((n / 2 ^ k) % 2) + n % 2 ^ k) := by
        calc
          n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := hdm.symm
          _ = 2 ^ k * (2 * (n / 2 ^ k / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by rw [hdm2]
          _ = (2 ^ k * 2) * (n / 2 ^ k / 2) + (2 ^ k * ((n / 2 ^ k) % 2) + n % 2 ^ k) := by
                rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      have hlt : 2 ^ k * ((n / 2 ^ k) % 2) + n % 2 ^ k < 2 ^ k * 2 := by
        have hle : (n / 2 ^ k) % 2 ≤ 1 := by omega
        have hm : 2 ^ k * ((n / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left (2 ^ k) hle
        omega
      have h1 : ((2 ^ k * 2) * (n / 2 ^ k / 2) + (2 ^ k * ((n / 2 ^ k) % 2) + n % 2 ^ k)) % (2 ^ k * 2) =
          2 ^ k * ((n / 2 ^ k) % 2) + n % 2 ^ k := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hpow]
      exact (congrArg (· % (2 ^ k * 2)) hn).trans h1
    rw [hstep a, hstep b, hk, ih]

private theorem eq_of_bitAt32_eq {x y : BitVec 32}
    (h : ∀ i : Fin 32, bitAt32 x i.val = bitAt32 y i.val) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have hmod : x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32 := by
    apply mod_pow2_eq_of_bitAt32 32
    intro i hi
    have hi' := h ⟨i, hi⟩
    unfold bitAt32 at hi'
    have hx : (x.toNat / 2 ^ i) % 2 = 0 ∨ (x.toNat / 2 ^ i) % 2 = 1 := by omega
    have hy : (y.toNat / 2 ^ i) % 2 = 0 ∨ (y.toNat / 2 ^ i) % 2 = 1 := by omega
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> simp_all
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod
  exact hmod

private theorem popcountAux32_xor_le (a b : BitVec 32) :
    ∀ k, popcountAux32 (a ^^^ b) k ≤ popcountAux32 a k + popcountAux32 b k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := popcountAux32_xor_le a b k
    simp only [popcountAux32, bitAt32_xor]
    cases bitAt32 a k <;> cases bitAt32 b k <;> simp <;> omega

private theorem two_mul_runCount_aux (A : BitVec 32) :
    ∀ k, k ≤ 32 →
      2 * popcountAux32 (runStarts32 A) k =
        popcountAux32 (edge32 A) k +
          (if k = 0 then 0 else if bitAt32 A (k - 1) then 1 else 0)
  | 0, _ => by simp [popcountAux32]
  | k + 1, hk => by
    have ih := two_mul_runCount_aux A k (by omega)
    have hk32 : k < 32 := by omega
    have hrs : bitAt32 (runStarts32 A) k =
        (bitAt32 A k && !(if k = 0 then false else bitAt32 A (k - 1))) := by
      rw [runStarts32, bitAt32_and, bitAt32_not _ hk32, bitAt32_shl1 _ hk32]
    have hed : bitAt32 (edge32 A) k =
        (bitAt32 A k ^^ (if k = 0 then false else bitAt32 A (k - 1))) := by
      rw [edge32, bitAt32_xor, bitAt32_shl1 _ hk32]
    simp only [popcountAux32, hrs, hed]
    cases k with
    | zero =>
      simp only [↓reduceIte, Nat.add_sub_cancel, popcountAux32]
      cases bitAt32 A 0 <;> simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih ⊢
      cases hm : bitAt32 A m <;> cases hm1 : bitAt32 A (m + 1) <;> simp [hm] at ih ⊢ <;> omega

/-- **Edge-Run Identity:** For every `A : BitVec 32`, `2 * runs(A) = popcount(A ⊕ (A ≪ 1)) + A₃₁`. -/
theorem two_mul_runCount32 (A : BitVec 32) :
    2 * runCount32 A = popcount32 (edge32 A) + (if bitAt32 A 31 then 1 else 0) := by
  simpa [runCount32, popcount32] using two_mul_runCount_aux A 32 (Nat.le_refl 32)

private theorem edge32_xor (A B : BitVec 32) : edge32 (A ^^^ B) = edge32 A ^^^ edge32 B := by
  unfold edge32; bv_decide

/-- **XOR Sub-Additivity of Run Count:** For every `A, B : BitVec 32`,
    `runs(A ⊕ B) ≤ runs(A) + runs(B)`. -/
theorem runCount32_xor_le (A B : BitVec 32) :
    runCount32 (A ^^^ B) ≤ runCount32 A + runCount32 B := by
  have hAB := two_mul_runCount32 (A ^^^ B)
  have hA  := two_mul_runCount32 A
  have hB  := two_mul_runCount32 B
  have hpop := popcountAux32_xor_le (edge32 A) (edge32 B) 32
  have hbit :
      (if bitAt32 (A ^^^ B) 31 then 1 else 0) ≤
      (if bitAt32 A 31 then 1 else 0) + (if bitAt32 B 31 then 1 else 0) := by
    rw [bitAt32_xor]
    cases bitAt32 A 31 <;> cases bitAt32 B 31 <;> decide
  rw [edge32_xor] at hAB
  change popcount32 (edge32 A ^^^ edge32 B) ≤ popcount32 (edge32 A) + popcount32 (edge32 B) at hpop
  omega

/-- XOR difference of single-bit `+2^p` addition is a complete adjacent run starting at `p`. -/
theorem add_pow2_runStart (W d : BitVec 32)
    (hd0 : d ≠ 0#32) (hpow : d &&& (d - 1#32) = 0#32) :
    runStarts32 ((W + d) ^^^ W) = d := by
  unfold runStarts32; bv_decide

/-- XOR difference of single-bit `-2^p` subtraction is a complete adjacent run starting at `p`. -/
theorem sub_pow2_runStart (W d : BitVec 32)
    (hd0 : d ≠ 0#32) (hpow : d &&& (d - 1#32) = 0#32) :
    runStarts32 ((W - d) ^^^ W) = d := by
  unfold runStarts32; bv_decide

private theorem pow2_bit_props :
    ∀ p : Fin 32,
      (1#32 <<< p.val) ≠ 0#32 ∧
      ((1#32 <<< p.val) &&& ((1#32 <<< p.val) - 1#32) = 0#32) ∧
      popcount32 (1#32 <<< p.val) = 1 := by
  decide +kernel

/-- Evaluator for a signed-bit term list (`true ≡ +2^p`, `false ≡ -2^p`). -/
def evalSigned32 : List (Bool × Fin 32) → BitVec 32
  | [] => 0#32
  | (true, p)  :: rest => evalSigned32 rest + (1#32 <<< p.val)
  | (false, p) :: rest => evalSigned32 rest - (1#32 <<< p.val)

/-- **Theorem 2.1 (Run-NAF Lower Bound — Arbitrary 32-Bit):**
    if `d` is any `k`-term signed-bit sum, then for every `W : BitVec 32`,
    `runs((W + d) ⊕ W) ≤ k` (hence `runs(S) ≤ NAF₃₂(d)`). -/
theorem runCount_le_signed_weight (W : BitVec 32) (ts : List (Bool × Fin 32)) :
    runCount32 ((W + evalSigned32 ts) ^^^ W) ≤ ts.length := by
  induction ts with
  | nil =>
    have h0 : runCount32 0#32 = 0 := by decide
    simpa [evalSigned32, BitVec.add_zero, BitVec.xor_self] using Nat.le_of_eq h0
  | cons hd rest ih =>
    rcases hd with ⟨sgn, p⟩
    have ⟨h0, hpow, hpc⟩ := pow2_bit_props p
    let W1 := W + evalSigned32 rest
    have hstep :
        (W + evalSigned32 ((sgn, p) :: rest)) ^^^ W =
        (((W + evalSigned32 ((sgn, p) :: rest)) ^^^ W1) ^^^ (W1 ^^^ W)) := by
      bv_decide
    rw [hstep]
    have hsub := runCount32_xor_le ((W + evalSigned32 ((sgn, p) :: rest)) ^^^ W1) (W1 ^^^ W)
    have h1 : runCount32 ((W + evalSigned32 ((sgn, p) :: rest)) ^^^ W1) = 1 := by
      cases sgn
      · have hsub_eq : W + evalSigned32 ((false, p) :: rest) = W1 - (1#32 <<< p.val) := by
          dsimp only [evalSigned32, W1]; bv_decide
        rw [hsub_eq, runCount32, sub_pow2_runStart W1 (1#32 <<< p.val) h0 hpow, hpc]
      · have hadd_eq : W + evalSigned32 ((true, p) :: rest) = W1 + (1#32 <<< p.val) := by
          dsimp only [evalSigned32, W1]; bv_decide
        rw [hadd_eq, runCount32, add_pow2_runStart W1 (1#32 <<< p.val) h0 hpow, hpc]
    change runCount32 (W1 ^^^ W) ≤ rest.length at ih
    simp only [List.length_cons]
    omega

/-- **Theorem 2.1 (Run-NAF Upper Bound — Universal Constructive Realization):**
    For every `S : BitVec 32`, `d := runStarts32 S` contains no adjacent `1`s (valid NAF, weight = `runs(S)`)
    and with explicit witness `W := (S ∧ (S ≪ 1)) ≫ 1` satisfies `(W + d) ⊕ W = S`. -/
theorem runStarts_naf_realizable (S : BitVec 32) :
    let d := runStarts32 S
    let W := (S &&& (S <<< 1)) >>> 1
    (d &&& (d <<< 1) = 0#32) ∧
    ((W + d) ^^^ W = S) ∧
    popcount32 d = runCount32 S := by
  refine ⟨?_, ?_, rfl⟩
  · unfold runStarts32; bv_decide
  · unfold runStarts32; bv_decide

/-! ### 3. `Q_{σ₁}` Carry-Run Collapse (`J = 4, prob = 2⁻⁶`, 9 Positions × 2 Signs) -/

def Q_sigma1_diff (W W' : BitVec 32) : BitVec 32 :=
  (W' - W) + (sigma1 W' - sigma1 W)

def Q_neg_sigma0_diff (W W' : BitVec 32) : BitVec 32 :=
  (W' - W) - (sigma0 W' - sigma0 W)

/-- GF(2) mask of the `i`-th output row of the linear map `f : BitVec 32 → BitVec 32`. -/
def linRowMask32 (f : BitVec 32 → BitVec 32) (i : Nat) : BitVec 32 :=
  (List.range 32).foldl
    (fun acc j => if bitAt32 (f (1#32 <<< j)) i then acc ||| (1#32 <<< j) else acc)
    0#32

/-- Collapse of the `S = 3 ≪ p` run under `σ₁` to a single 4-bit run, for `p ∈ {0..8}`. -/
theorem sigma1_carry_run_collapse_mask :
    ∀ p : Fin 9, sigma1 (3#32 <<< p.val) = 0xF#32 <<< (p.val + 13) := by
  decide

/-- Closed-form 32-bit witnesses for the 9-position carry-run collapse (`+` and `-` sign). -/
def carryRunWitnessPos (p : Nat) : BitVec 32 :=
  (1#32 <<< p) ||| (1#32 <<< ((p + 31) % 32))

def carryRunWitnessNeg (p : Nat) : BitVec 32 :=
  (1#32 <<< p) ||| (1#32 <<< ((p + 30) % 32)) ||| (1#32 <<< (p + 2)) ||| (1#32 <<< (p + 3))

def sigma1CarryRunEqRows (p : Nat) : List (BitVec 32) :=
  [ 1#32 <<< p,
    1#32 <<< (p + 1),
    linRowMask32 sigma1 (p + 13),
    linRowMask32 sigma1 (p + 14),
    linRowMask32 sigma1 (p + 15),
    linRowMask32 sigma1 (p + 16) ]

/-- **Theorem 2.3 (`Q_{σ₁}` Carry-Run Collapse — `J = 4, prob = 2⁻⁶`):**
    For all `p ∈ {0..8}`, the run `S = 3 ≪ p` achieves both `+2^{p+13}` and `-2^{p+13}` output differences
    with exact `rank = 6` (`2²⁶` solutions, `prob = 2⁻⁶`) and `NAF = (1, 1, 2)` (`J = 4`). -/
theorem Q_sigma1_carry_run_collapse_exact :
    ∀ p : Fin 9,
      let dW : BitVec 32 := 1#32 <<< p.val
      let dS : BitVec 32 := 1#32 <<< (p.val + 13)
      let wp := carryRunWitnessPos p.val
      let wn := carryRunWitnessNeg p.val
      ((wp + dW) ^^^ wp = 3#32 <<< p.val) ∧
      (sigma1 (wp + dW) - sigma1 wp = dS) ∧
      (Q_sigma1_diff wp (wp + dW) = dW + dS) ∧
      ((wn + dW) ^^^ wn = 3#32 <<< p.val) ∧
      (sigma1 (wn + dW) - sigma1 wn = -dS) ∧
      (Q_sigma1_diff wn (wn + dW) = dW - dS) ∧
      gf2Rank (sigma1CarryRunEqRows p.val) = 6 := by
  decide +kernel

/-! ### 4. Single-Bit `SHR`-Zero Families (`J = 6, prob = 2⁻³`) and Long-Run `NAF(dQ) = 1` Witnesses -/

/-- **Theorem 2.4 (`σ₁` `SHR`-Zero Single-Bit Family, `p ∈ {0..9}`, `prob = 2⁻³`):** -/
theorem sigma1_shr_zero_wt1_family :
    ∀ p : Fin 10,
      sigma1 (1#32 <<< p.val) = (1#32 <<< (p.val + 15)) ^^^ (1#32 <<< (p.val + 13)) ∧
      gf2Rank [1#32 <<< p.val,
               linRowMask32 sigma1 (p.val + 13),
               linRowMask32 sigma1 (p.val + 15)] = 3 := by
  decide +kernel

/-- **Theorem 2.5 (`σ₀` `SHR`-Zero Single-Bit Family, `p ∈ {0, 1, 2}`, `prob = 2⁻³`):** -/
theorem sigma0_shr_zero_wt1_family :
    ∀ p : Fin 3,
      sigma0 (1#32 <<< p.val) = (1#32 <<< (p.val + 25)) ^^^ (1#32 <<< (p.val + 14)) ∧
      gf2Rank [1#32 <<< p.val,
               linRowMask32 sigma0 (p.val + 14),
               linRowMask32 sigma0 (p.val + 25)] = 3 := by
  decide +kernel

/-- **Theorem 2.6 (Long-Run Single-Bit `Q` and `σ₀` Kernel Witnesses, `J = 4`):**
    Single-active-bit `ΔQ` (`NAF = (1, 2, 1)`) kernels usable in the SAT bridge. -/
theorem long_run_J4_witnesses :
    -- Q_{σ₁}: p=2, L=17, dW = +2², dQ = ∓2¹⁵
    (Q_sigma1_diff 0x0333fffc#32 (0x0333fffc#32 + (1#32 <<< 2)) = -(1#32 <<< 15)) ∧
    (Q_sigma1_diff 0x0ccbfffc#32 (0x0ccbfffc#32 + (1#32 <<< 2)) =  (1#32 <<< 15)) ∧
    -- Q_{-σ₀}: p=0, L=21, dW = +2⁰, dQ = ±2¹⁸
    (Q_neg_sigma0_diff 0x9e0fffff#32 (0x9e0fffff#32 + 1#32) =  (1#32 <<< 18)) ∧
    (Q_neg_sigma0_diff 0x800fffff#32 (0x800fffff#32 + 1#32) = -(1#32 <<< 18)) ∧
    -- Q_{-σ₀}: p=0, L=28, dW = +2⁰, dQ = -2¹⁴
    (Q_neg_sigma0_diff 0x07ffffff#32 (0x07ffffff#32 + 1#32) = -(1#32 <<< 14)) ∧
    -- Q_{-σ₀}: p=1, L=17, dW = +2¹, dσ₀ = +2¹¹, dQ = -2¹¹ + 2¹
    (sigma0 (0xfffdfffe#32 + 2#32) - sigma0 0xfffdfffe#32 = (1#32 <<< 11)) ∧
    (Q_neg_sigma0_diff 0xfffdfffe#32 (0xfffdfffe#32 + 2#32) = 2#32 - (1#32 <<< 11)) := by
  decide

/-! ### 5. Weight-1 Total Cancellation (`Q = 0`) Impossibility and 1-Dimensional Fixed-Point Kernels -/

def runMask32 (p q : Nat) : BitVec 32 :=
  (0xFFFFFFFF#32 >>> (31 - (q - p))) <<< p

private theorem bitAt32_runMask32 :
    ∀ p q i : Fin 32, p.val ≤ q.val →
      bitAt32 (runMask32 p.val q.val) i.val = (decide (p.val ≤ i.val) && decide (i.val ≤ q.val)) := by
  decide +kernel

private theorem bitAt32_one_shl :
    ∀ p i : Fin 32, bitAt32 (1#32 <<< p.val) i.val = decide (i.val = p.val) := by
  decide +kernel

private def highestBitAux32 (S : BitVec 32) : Nat → Nat
  | 0 => 0
  | k + 1 => if bitAt32 S (k + 1) then k + 1 else highestBitAux32 S k

private theorem highestBitAux32_le (S : BitVec 32) : ∀ m, highestBitAux32 S m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    unfold highestBitAux32
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (highestBitAux32_le S m) (Nat.le_succ m)

private theorem highestBitAux32_spec (S : BitVec 32) :
    ∀ m p, p ≤ m → bitAt32 S p = true →
      p ≤ highestBitAux32 S m ∧ bitAt32 S (highestBitAux32 S m) = true
  | 0, p, hpm, hp => by
    have hp0 : p = 0 := by omega
    subst hp0; exact ⟨Nat.le_refl 0, hp⟩
  | m + 1, p, hpm, hp => by
    unfold highestBitAux32
    split
    · rename_i hm1; exact ⟨hpm, hm1⟩
    · rename_i hm1
      have hne : p ≠ m + 1 := by intro h; subst h; exact hm1 hp
      exact highestBitAux32_spec S m p (by omega) hp

private theorem highestBitAux32_above (S : BitVec 32) :
    ∀ m i, highestBitAux32 S m < i → i ≤ m → bitAt32 S i = false
  | 0, i, h1, h2 => by omega
  | m + 1, i, h1, h2 => by
    unfold highestBitAux32 at h1
    split at h1
    · omega
    · rename_i hm1
      by_cases hi : i = m + 1
      · subst hi
        cases h : bitAt32 S (m + 1)
        · rfl
        · exact absurd h hm1
      · exact highestBitAux32_above S m i h1 (by omega)

private theorem eq_runMask32_of_runStarts (S : BitVec 32) (p : Fin 32)
    (h : runStarts32 S = 1#32 <<< p.val) :
    ∃ q : Fin 32, p.val ≤ q.val ∧ S = runMask32 p.val q.val := by
  have hbit : ∀ i : Fin 32,
      (bitAt32 S i.val && !(if i.val = 0 then false else bitAt32 S (i.val - 1))) =
        decide (i.val = p.val) := by
    intro i
    have h1 := congrArg (fun u => bitAt32 u i.val) h
    rw [runStarts32, bitAt32_and, bitAt32_not _ i.isLt, bitAt32_shl1 _ i.isLt,
      bitAt32_one_shl p i] at h1
    exact h1
  have hSp : bitAt32 S p.val = true := by
    have hp := hbit p
    simp only [decide_true] at hp
    cases h1 : bitAt32 S p.val
    · simp [h1] at hp
    · rfl
  have hbelow : ∀ i, i < p.val → bitAt32 S i = false := by
    intro i hi
    induction i with
    | zero =>
      have h0 := hbit ⟨0, by omega⟩
      have hne : (0 : Nat) ≠ p.val := by omega
      simpa [hne] using h0
    | succ m ih =>
      have hm := ih (by omega)
      have h1 := hbit ⟨m + 1, by omega⟩
      have hne : m + 1 ≠ p.val := by omega
      simpa [hne, hm] using h1
  have hdown : ∀ j, j + 1 < 32 → j + 1 ≠ p.val → bitAt32 S (j + 1) = true → bitAt32 S j = true := by
    intro j hj hne htrue
    have h1 := hbit ⟨j + 1, hj⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hne, decide_false, htrue,
      Bool.true_and, Bool.not_eq_false'] at h1
    exact h1
  let q := highestBitAux32 S 31
  have hqle : q ≤ 31 := highestBitAux32_le S 31
  have ⟨hpq, hSq⟩ := highestBitAux32_spec S 31 p.val (by have := p.isLt; omega) hSp
  have habove : ∀ i, q < i → i < 32 → bitAt32 S i = false :=
    fun i h1 h2 => highestBitAux32_above S 31 i h1 (by omega)
  have hmid : ∀ d, d ≤ q - p.val → bitAt32 S (q - d) = true := by
    intro d hd
    induction d with
    | zero => simpa using hSq
    | succ d ih =>
      have hprev := ih (by omega)
      have heq : q - (d + 1) + 1 = q - d := by omega
      apply hdown (q - (d + 1)) (by omega) (by omega)
      rw [heq]; exact hprev
  refine ⟨⟨q, by omega⟩, hpq, eq_of_bitAt32_eq fun i => ?_⟩
  rw [bitAt32_runMask32 p ⟨q, by omega⟩ i hpq]
  by_cases h1 : i.val < p.val
  · rw [hbelow i.val h1]
    have hnot : ¬ (p.val ≤ i.val) := by omega
    simp [hnot]
  · by_cases h2 : i.val ≤ q
    · have hm := hmid (q - i.val) (by omega)
      have heq : q - (q - i.val) = i.val := by omega
      rw [heq] at hm
      have hle : p.val ≤ i.val := by omega
      simp [hm, hle, h2]
    · rw [habove i.val (by omega) i.isLt]
      simp [h2]

private theorem add_one_allOnes_cases (W : BitVec 32)
    (h : (W + 1#32) ^^^ W = 0xFFFFFFFF#32) :
    W = 0x7FFFFFFF#32 ∨ W = 0xFFFFFFFF#32 := by
  bv_decide

private theorem sub_one_allOnes_cases (W : BitVec 32)
    (h : (W - 1#32) ^^^ W = 0xFFFFFFFF#32) :
    W = 0#32 ∨ W = 0x80000000#32 := by
  bv_decide

private theorem no_cancel_runs_sigma1 :
    ∀ p q : Fin 32, p.val ≤ q.val → ¬(p.val = 0 ∧ q.val = 31) →
      nafXorValid (sigma1 (runMask32 p.val q.val)) (-(1#32 <<< p.val)) = false ∧
      nafXorValid (sigma1 (runMask32 p.val q.val)) (1#32 <<< p.val) = false := by
  decide +kernel

private theorem no_cancel_runs_sigma0 :
    ∀ p q : Fin 32, p.val ≤ q.val → ¬(p.val = 0 ∧ q.val = 31) →
      nafXorValid (sigma0 (runMask32 p.val q.val)) (1#32 <<< p.val) = false ∧
      nafXorValid (sigma0 (runMask32 p.val q.val)) (-(1#32 <<< p.val)) = false := by
  decide +kernel

private theorem allOnes_cancel_refute :
    Q_sigma1_diff 0x7FFFFFFF#32 (0x7FFFFFFF#32 + 1#32) ≠ 0#32 ∧
    Q_sigma1_diff 0xFFFFFFFF#32 (0xFFFFFFFF#32 + 1#32) ≠ 0#32 ∧
    Q_sigma1_diff 0x00000000#32 (0x00000000#32 - 1#32) ≠ 0#32 ∧
    Q_sigma1_diff 0x80000000#32 (0x80000000#32 - 1#32) ≠ 0#32 ∧
    Q_neg_sigma0_diff 0x7FFFFFFF#32 (0x7FFFFFFF#32 + 1#32) ≠ 0#32 ∧
    Q_neg_sigma0_diff 0xFFFFFFFF#32 (0xFFFFFFFF#32 + 1#32) ≠ 0#32 ∧
    Q_neg_sigma0_diff 0x00000000#32 (0x00000000#32 - 1#32) ≠ 0#32 ∧
    Q_neg_sigma0_diff 0x80000000#32 (0x80000000#32 - 1#32) ≠ 0#32 := by
  decide

/-- **Theorem 2.7 (`Q_{σ₁}` Weight-1 Total Cancellation Impossibility):**
    For no `W : BitVec 32` and no `p : Fin 32` with `ΔW = ±2^p` (hence
    `NAF(ΔW) = 1` or `NAF(Δσ₁) = 1`) can `Q_{σ₁} = 0`. -/
theorem no_weight1_Q_sigma1_cancel (W : BitVec 32) (p : Fin 32) :
    Q_sigma1_diff W (W + (1#32 <<< p.val)) ≠ 0#32 ∧
    Q_sigma1_diff W (W - (1#32 <<< p.val)) ≠ 0#32 := by
  have ⟨h0, hpow, _⟩ := pow2_bit_props p
  constructor
  · intro hQ
    let d := 1#32 <<< p.val
    let S := (W + d) ^^^ W
    have hrun : runStarts32 S = d := add_pow2_runStart W d h0 hpow
    obtain ⟨q, hpq, hSeq⟩ := eq_runMask32_of_runStarts S p hrun
    have hsig : sigma1 (W + d) - sigma1 W = -d := by
      unfold Q_sigma1_diff at hQ
      have hd : (W + d) - W = d := by bv_decide
      rw [hd] at hQ
      have : d + (sigma1 (W + d) - sigma1 W) = 0#32 := hQ
      bv_decide
    have hv := ((linear_mod_diff_iff sigma1 sigma1_xor W S d (-d)).mp ⟨rfl, hsig⟩).2.1
    rw [hSeq] at hv
    by_cases hfull : p.val = 0 ∧ q.val = 31
    · rcases hfull with ⟨hp0, hq31⟩
      have hSall : (W + 1#32) ^^^ W = 0xFFFFFFFF#32 := by
        have hm : runMask32 0 31 = 0xFFFFFFFF#32 := by decide
        have hd1 : d = 1#32 := by dsimp only [d]; rw [hp0]; decide
        dsimp only [S] at hSeq
        rw [hp0, hq31, hm] at hSeq
        rw [← hd1]; exact hSeq
      have hQ1 : Q_sigma1_diff W (W + 1#32) = 0#32 := by
        have hd1 : 1#32 <<< p.val = 1#32 := by rw [hp0]; decide
        rwa [hd1] at hQ
      rcases add_one_allOnes_cases W hSall with rfl | rfl
      · exact allOnes_cancel_refute.1 hQ1
      · exact allOnes_cancel_refute.2.1 hQ1
    · have hfalse := (no_cancel_runs_sigma1 p q hpq hfull).1
      rw [hfalse] at hv; cases hv
  · intro hQ
    let d := 1#32 <<< p.val
    let S := (W - d) ^^^ W
    have hrun : runStarts32 S = d := sub_pow2_runStart W d h0 hpow
    obtain ⟨q, hpq, hSeq⟩ := eq_runMask32_of_runStarts S p hrun
    have hsub_add : W - d = W + (-d) := by bv_decide
    have hsig : sigma1 (W + (-d)) - sigma1 W = d := by
      unfold Q_sigma1_diff at hQ
      rw [← hsub_add]
      have hd : (W - d) - W = -d := by bv_decide
      rw [hd] at hQ
      have : (-d) + (sigma1 (W - d) - sigma1 W) = 0#32 := hQ
      bv_decide
    have hS' : (W + (-d)) ^^^ W = S := by rw [← hsub_add]
    have hv := ((linear_mod_diff_iff sigma1 sigma1_xor W S (-d) d).mp ⟨hS', hsig⟩).2.1
    rw [hSeq] at hv
    by_cases hfull : p.val = 0 ∧ q.val = 31
    · rcases hfull with ⟨hp0, hq31⟩
      have hSall : (W - 1#32) ^^^ W = 0xFFFFFFFF#32 := by
        have hm : runMask32 0 31 = 0xFFFFFFFF#32 := by decide
        have hd1 : d = 1#32 := by dsimp only [d]; rw [hp0]; decide
        dsimp only [S] at hSeq
        rw [hp0, hq31, hm] at hSeq
        rw [← hd1]; exact hSeq
      have hQ1 : Q_sigma1_diff W (W - 1#32) = 0#32 := by
        have hd1 : 1#32 <<< p.val = 1#32 := by rw [hp0]; decide
        rwa [hd1] at hQ
      rcases sub_one_allOnes_cases W hSall with rfl | rfl
      · exact allOnes_cancel_refute.2.2.1 hQ1
      · exact allOnes_cancel_refute.2.2.2.1 hQ1
    · have hfalse := (no_cancel_runs_sigma1 p q hpq hfull).2
      rw [hfalse] at hv; cases hv

/-- **Theorem 2.8 (`Q_{-σ₀}` Weight-1 Total Cancellation Impossibility):**
    For no `W : BitVec 32` and no `p : Fin 32` with `ΔW = ±2^p` can `Q_{-σ₀} = 0`. -/
theorem no_weight1_Q_neg_sigma0_cancel (W : BitVec 32) (p : Fin 32) :
    Q_neg_sigma0_diff W (W + (1#32 <<< p.val)) ≠ 0#32 ∧
    Q_neg_sigma0_diff W (W - (1#32 <<< p.val)) ≠ 0#32 := by
  have ⟨h0, hpow, _⟩ := pow2_bit_props p
  constructor
  · intro hQ
    let d := 1#32 <<< p.val
    let S := (W + d) ^^^ W
    have hrun : runStarts32 S = d := add_pow2_runStart W d h0 hpow
    obtain ⟨q, hpq, hSeq⟩ := eq_runMask32_of_runStarts S p hrun
    have hsig : sigma0 (W + d) - sigma0 W = d := by
      unfold Q_neg_sigma0_diff at hQ
      have hd : (W + d) - W = d := by bv_decide
      rw [hd] at hQ
      have : d - (sigma0 (W + d) - sigma0 W) = 0#32 := hQ
      bv_decide
    have hv := ((linear_mod_diff_iff sigma0 sigma0_xor W S d d).mp ⟨rfl, hsig⟩).2.1
    rw [hSeq] at hv
    by_cases hfull : p.val = 0 ∧ q.val = 31
    · rcases hfull with ⟨hp0, hq31⟩
      have hSall : (W + 1#32) ^^^ W = 0xFFFFFFFF#32 := by
        have hm : runMask32 0 31 = 0xFFFFFFFF#32 := by decide
        have hd1 : d = 1#32 := by dsimp only [d]; rw [hp0]; decide
        dsimp only [S] at hSeq
        rw [hp0, hq31, hm] at hSeq
        rw [← hd1]; exact hSeq
      have hQ1 : Q_neg_sigma0_diff W (W + 1#32) = 0#32 := by
        have hd1 : 1#32 <<< p.val = 1#32 := by rw [hp0]; decide
        rwa [hd1] at hQ
      rcases add_one_allOnes_cases W hSall with rfl | rfl
      · exact allOnes_cancel_refute.2.2.2.2.1 hQ1
      · exact allOnes_cancel_refute.2.2.2.2.2.1 hQ1
    · have hfalse := (no_cancel_runs_sigma0 p q hpq hfull).1
      rw [hfalse] at hv; cases hv
  · intro hQ
    let d := 1#32 <<< p.val
    let S := (W - d) ^^^ W
    have hrun : runStarts32 S = d := sub_pow2_runStart W d h0 hpow
    obtain ⟨q, hpq, hSeq⟩ := eq_runMask32_of_runStarts S p hrun
    have hsub_add : W - d = W + (-d) := by bv_decide
    have hsig : sigma0 (W + (-d)) - sigma0 W = -d := by
      unfold Q_neg_sigma0_diff at hQ
      rw [← hsub_add]
      have hd : (W - d) - W = -d := by bv_decide
      rw [hd] at hQ
      have : (-d) - (sigma0 (W - d) - sigma0 W) = 0#32 := hQ
      bv_decide
    have hS' : (W + (-d)) ^^^ W = S := by rw [← hsub_add]
    have hv := ((linear_mod_diff_iff sigma0 sigma0_xor W S (-d) (-d)).mp ⟨hS', hsig⟩).2.1
    rw [hSeq] at hv
    by_cases hfull : p.val = 0 ∧ q.val = 31
    · rcases hfull with ⟨hp0, hq31⟩
      have hSall : (W - 1#32) ^^^ W = 0xFFFFFFFF#32 := by
        have hm : runMask32 0 31 = 0xFFFFFFFF#32 := by decide
        have hd1 : d = 1#32 := by dsimp only [d]; rw [hp0]; decide
        dsimp only [S] at hSeq
        rw [hp0, hq31, hm] at hSeq
        rw [← hd1]; exact hSeq
      have hQ1 : Q_neg_sigma0_diff W (W - 1#32) = 0#32 := by
        have hd1 : 1#32 <<< p.val = 1#32 := by rw [hp0]; decide
        rwa [hd1] at hQ
      rcases sub_one_allOnes_cases W hSall with rfl | rfl
      · exact allOnes_cancel_refute.2.2.2.2.2.2.1 hQ1
      · exact allOnes_cancel_refute.2.2.2.2.2.2.2 hQ1
    · have hfalse := (no_cancel_runs_sigma0 p q hpq hfull).2
      rw [hfalse] at hv; cases hv

/-! #### 1-Dimensional Fixed-Point Kernels (`ker(I ⊕ σ₀)` and `ker(I ⊕ σ₁)`) -/

private theorem lin32_eq_of_basis (f g : BitVec 32 → BitVec 32)
    (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hbasis : ∀ i : Fin 32, f (1#32 <<< i.val) = g (1#32 <<< i.val))
    (x : BitVec 32) : f x = g x := by
  have hid := lin32_eq_id_of_basis (fun u => u ^^^ f u ^^^ g u)
    (fun a b => by
      rw [hf, hg]
      have : ∀ x1 x2 y1 y2 z1 z2 : BitVec 32,
          (x1 ^^^ x2) ^^^ (y1 ^^^ y2) ^^^ (z1 ^^^ z2) =
          (x1 ^^^ y1 ^^^ z1) ^^^ (x2 ^^^ y2 ^^^ z2) := by bv_decide
      exact this a b (f a) (f b) (g a) (g b))
    (fun i => by rw [hbasis i, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]) x
  have : ∀ u v w : BitVec 32, u ^^^ v ^^^ w = u → v = w := by bv_decide
  exact this x (f x) (g x) hid

private def elimBit32Labeled (bit : Nat) (piv : BitVec 32 × BitVec 32)
    (rows : List (Nat × (BitVec 32 × BitVec 32))) : List (Nat × (BitVec 32 × BitVec 32)) :=
  let mask := 1#32 <<< bit
  rows.map fun (b, (y, x)) =>
    if (y &&& mask) != 0#32 then (b, (y ^^^ piv.1, x ^^^ piv.2)) else (b, (y, x))

private def elimBit32Plain (bit : Nat) (piv : BitVec 32 × BitVec 32)
    (rows : List (BitVec 32 × BitVec 32)) : List (BitVec 32 × BitVec 32) :=
  let mask := 1#32 <<< bit
  rows.map fun (y, x) =>
    if (y &&& mask) != 0#32 then (y ^^^ piv.1, x ^^^ piv.2) else (y, x)

private def popPivot32 (bit : Nat) :
    List (BitVec 32 × BitVec 32) →
    Option ((BitVec 32 × BitVec 32) × List (BitVec 32 × BitVec 32))
  | [] => none
  | r :: rest =>
    if (r.1 &&& (1#32 <<< bit)) != 0#32 then some (r, rest)
    else
      match popPivot32 bit rest with
      | none => none
      | some (p, rest') => some (p, r :: rest')

private def gf2RetractSteps (fuel bit : Nat)
    (done : List (Nat × (BitVec 32 × BitVec 32)))
    (rem : List (BitVec 32 × BitVec 32)) : List (Nat × (BitVec 32 × BitVec 32)) :=
  match fuel with
  | 0 => done
  | fuel' + 1 =>
    match popPivot32 bit rem with
    | none => gf2RetractSteps fuel' (bit + 1) done rem
    | some (piv, rem') =>
      let done' := elimBit32Labeled bit piv done
      let rem'' := elimBit32Plain bit piv rem'
      gf2RetractSteps fuel' (bit + 1) ((bit, piv) :: done') rem''

private def lookupCol (b : Nat) : List (Nat × (BitVec 32 × BitVec 32)) → BitVec 32
  | [] => 0#32
  | (pb, (_, x)) :: rest => if pb == b then x else lookupCol b rest

private def gf2KernelRetractCols (h : BitVec 32 → BitVec 32) : List (BitVec 32) :=
  let init := (List.range 31).map fun j => (h (1#32 <<< (j + 1)), 1#32 <<< (j + 1))
  let done := gf2RetractSteps 32 0 [] init
  (List.range 32).map fun b => lookupCol b done

private def projKer (k x : BitVec 32) : BitVec 32 :=
  x ^^^ (if x.toNat.testBit 0 then k else 0#32)

private theorem projKer_xor (k a b : BitVec 32) :
    projKer k (a ^^^ b) = projKer k a ^^^ projKer k b := by
  unfold projKer
  rw [BitVec.toNat_xor, Nat.testBit_xor]
  cases a.toNat.testBit 0 <;> cases b.toNat.testBit 0 <;> simp <;> bv_decide

private def sigma0FixRetractCols : List (BitVec 32) :=
  gf2KernelRetractCols (fun x => x ^^^ sigma0 x)

private def sigma1FixRetractCols : List (BitVec 32) :=
  gf2KernelRetractCols (fun x => x ^^^ sigma1 x)

private theorem sigma0_fix_retract_basis :
    sigma0 0x27f42515#32 = 0x27f42515#32 ∧
    ∀ i : Fin 32,
      applyCols32 sigma0FixRetractCols ((1#32 <<< i.val) ^^^ sigma0 (1#32 <<< i.val)) =
        projKer 0x27f42515#32 (1#32 <<< i.val) := by
  decide +kernel

private theorem sigma1_fix_retract_basis :
    sigma1 0x2b8d13f3#32 = 0x2b8d13f3#32 ∧
    ∀ i : Fin 32,
      applyCols32 sigma1FixRetractCols ((1#32 <<< i.val) ^^^ sigma1 (1#32 <<< i.val)) =
        projKer 0x2b8d13f3#32 (1#32 <<< i.val) := by
  decide +kernel

/-- **Theorem 2.9 (`ker(I ⊕ σ₀)` 1-Dimensionality):**
    The equation `σ₀(x) = x` has exactly two solutions over all `2³²` inputs: `0` and `0x27f42515` (`hw = 15`). -/
theorem ker_I_xor_sigma0_exact (x : BitVec 32) :
    sigma0 x = x ↔ (x = 0#32 ∨ x = 0x27f42515#32) := by
  constructor
  · intro hfix
    have hret := lin32_eq_of_basis
      (fun u => applyCols32 sigma0FixRetractCols (u ^^^ sigma0 u))
      (projKer 0x27f42515#32)
      (fun a b => by
        rw [sigma0_xor]
        have : (a ^^^ b) ^^^ (sigma0 a ^^^ sigma0 b) = (a ^^^ sigma0 a) ^^^ (b ^^^ sigma0 b) := by
          bv_decide
        rw [this, applyCols32_xor])
      (projKer_xor 0x27f42515#32)
      sigma0_fix_retract_basis.2 x
    have h0 : applyCols32 sigma0FixRetractCols 0#32 = 0#32 := by
      have t := applyCols32_xor sigma0FixRetractCols 0#32 0#32
      rw [BitVec.xor_self, BitVec.xor_self] at t; exact t
    rw [hfix, BitVec.xor_self, h0] at hret
    unfold projKer at hret
    cases hb : x.toNat.testBit 0
    · rw [hb] at hret; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero] at hret
      exact Or.inl hret.symm
    · rw [hb] at hret; simp only [↓reduceIte] at hret
      right
      have : ∀ u v : BitVec 32, 0#32 = u ^^^ v → u = v := by bv_decide
      exact this x 0x27f42515#32 hret
  · rintro (rfl | rfl)
    · decide
    · exact sigma0_fix_retract_basis.1

/-- **Theorem 2.10 (`ker(I ⊕ σ₁)` 1-Dimensionality):**
    The equation `σ₁(x) = x` has exactly two solutions over all `2³²` inputs: `0` and `0x2b8d13f3` (`hw = 17`). -/
theorem ker_I_xor_sigma1_exact (x : BitVec 32) :
    sigma1 x = x ↔ (x = 0#32 ∨ x = 0x2b8d13f3#32) := by
  constructor
  · intro hfix
    have hret := lin32_eq_of_basis
      (fun u => applyCols32 sigma1FixRetractCols (u ^^^ sigma1 u))
      (projKer 0x2b8d13f3#32)
      (fun a b => by
        rw [sigma1_xor]
        have : (a ^^^ b) ^^^ (sigma1 a ^^^ sigma1 b) = (a ^^^ sigma1 a) ^^^ (b ^^^ sigma1 b) := by
          bv_decide
        rw [this, applyCols32_xor])
      (projKer_xor 0x2b8d13f3#32)
      sigma1_fix_retract_basis.2 x
    have h0 : applyCols32 sigma1FixRetractCols 0#32 = 0#32 := by
      have t := applyCols32_xor sigma1FixRetractCols 0#32 0#32
      rw [BitVec.xor_self, BitVec.xor_self] at t; exact t
    rw [hfix, BitVec.xor_self, h0] at hret
    unfold projKer at hret
    cases hb : x.toNat.testBit 0
    · rw [hb] at hret; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero] at hret
      exact Or.inl hret.symm
    · rw [hb] at hret; simp only [↓reduceIte] at hret
      right
      have : ∀ u v : BitVec 32, 0#32 = u ^^^ v → u = v := by bv_decide
      exact this x 0x2b8d13f3#32 hret
  · rintro (rfl | rfl)
    · decide
    · exact sigma1_fix_retract_basis.1

end ShadowNAF