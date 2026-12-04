-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Trichotomy

namespace ShadowNAF

/-! ### 1. GF(2)-Linear Operator Basis Identity Infrastructure -/

private def lowBits32 (x : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 => lowBits32 x k ^^^ (if x.toNat.testBit k then 1#32 <<< k else 0#32)

private theorem toNat_one_shl32 {k : Nat} (hk : k < 32) :
    (1#32 <<< k).toNat = 2 ^ k := by
  have hlt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

private theorem lowBits32_testBit (x : BitVec 32) (k : Nat) (hk : k ≤ 32) (i : Nat) :
    (lowBits32 x k).toNat.testBit i = (decide (i < k) && x.toNat.testBit i) := by
  induction k with
  | zero => simp [lowBits32]
  | succ k ih =>
    simp only [lowBits32, BitVec.toNat_xor, Nat.testBit_xor, ih (by omega)]
    by_cases hki : k = i
    · subst hki
      have hk32 : k < 32 := by omega
      cases hx : x.toNat.testBit k
      · simp
      · simp [toNat_one_shl32 hk32]
    · have hk32 : k < 32 := by omega
      have hterm : (if x.toNat.testBit k = true then 1#32 <<< k else 0#32).toNat.testBit i = false := by
        cases x.toNat.testBit k
        · simp
        · simp [toNat_one_shl32 hk32, hki]
      rw [hterm, Bool.xor_false]
      by_cases hlt : i < k
      · have hlt' : i < k + 1 := by omega
        simp [hlt, hlt']
      · have hge : ¬ (i < k + 1) := by omega
        simp [hlt, hge]

private theorem lowBits32_full (x : BitVec 32) : lowBits32 x 32 = x := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq; intro i
  rw [lowBits32_testBit x 32 (Nat.le_refl _) i]
  by_cases hi : i < 32
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
      (Nat.pow_le_pow_right (by decide) (by omega)))

/-- A GF(2)-linear `h : BitVec 32 → BitVec 32` that fixes all 32 basis vectors is the identity. -/
theorem lin32_eq_id_of_basis (h : BitVec 32 → BitVec 32)
    (hxor : ∀ a b, h (a ^^^ b) = h a ^^^ h b)
    (hbasis : ∀ i : Fin 32, h (1#32 <<< i.val) = 1#32 <<< i.val)
    (x : BitVec 32) : h x = x := by
  have h0 : h 0#32 = 0#32 := by
    have t := hxor 0#32 0#32; rw [BitVec.xor_self, BitVec.xor_self] at t; exact t
  have hlow : ∀ k, k ≤ 32 → h (lowBits32 x k) = lowBits32 x k := by
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      simp only [lowBits32]
      rw [hxor, ih (by omega)]
      cases x.toNat.testBit k
      · simp [h0]
      · simp [hbasis ⟨k, by omega⟩]
  have h32 := hlow 32 (Nat.le_refl _)
  rw [lowBits32_full] at h32
  exact h32

/-! ### 2. SHA-256 `Σ₀` and `Σ₁` Closed-Form Algebraic Inverses (Lemma 12 Application) -/

/-- `Σ₀` has order 32 (`Σ₀⁸ = ROTR 8`, `Σ₀¹⁶ = ROTR 16`), so `Σ₀⁻¹ = Σ₀³¹`. -/
def Sigma0_sq (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 4 ^^^ x.rotateRight 26 ^^^ x.rotateRight 12

def Sigma0_p4 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 8 ^^^ x.rotateRight 20 ^^^ x.rotateRight 24

def Sigma0_inv (x : BitVec 32) : BitVec 32 :=
  Sigma0 (Sigma0_sq (Sigma0_p4 (x.rotateRight 24)))

/-- `Σ₁` has order 16 (`Σ₁¹⁶ = id`), so `Σ₁⁻¹ = Σ₁¹⁵`. -/
def Sigma1_sq (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 12 ^^^ x.rotateRight 22 ^^^ x.rotateRight 18

def Sigma1_p4 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 24 ^^^ x.rotateRight 12 ^^^ x.rotateRight 4

def Sigma1_p8 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 16 ^^^ x.rotateRight 24 ^^^ x.rotateRight 8

def Sigma1_inv (x : BitVec 32) : BitVec 32 :=
  Sigma1 (Sigma1_sq (Sigma1_p4 (Sigma1_p8 x)))

private theorem rot24_xor (a b : BitVec 32) :
    (a ^^^ b).rotateRight 24 = a.rotateRight 24 ^^^ b.rotateRight 24 := by
  bv_decide

private theorem Sigma0_sq_xor (a b : BitVec 32) :
    Sigma0_sq (a ^^^ b) = Sigma0_sq a ^^^ Sigma0_sq b := by
  unfold Sigma0_sq; bv_decide

private theorem Sigma0_p4_xor (a b : BitVec 32) :
    Sigma0_p4 (a ^^^ b) = Sigma0_p4 a ^^^ Sigma0_p4 b := by
  unfold Sigma0_p4; bv_decide

theorem Sigma0_inv_xor (a b : BitVec 32) :
    Sigma0_inv (a ^^^ b) = Sigma0_inv a ^^^ Sigma0_inv b := by
  unfold Sigma0_inv
  rw [rot24_xor, Sigma0_p4_xor, Sigma0_sq_xor, Sigma0_xor]

private theorem Sigma1_sq_xor (a b : BitVec 32) :
    Sigma1_sq (a ^^^ b) = Sigma1_sq a ^^^ Sigma1_sq b := by
  unfold Sigma1_sq; bv_decide

private theorem Sigma1_p4_xor (a b : BitVec 32) :
    Sigma1_p4 (a ^^^ b) = Sigma1_p4 a ^^^ Sigma1_p4 b := by
  unfold Sigma1_p4; bv_decide

private theorem Sigma1_p8_xor (a b : BitVec 32) :
    Sigma1_p8 (a ^^^ b) = Sigma1_p8 a ^^^ Sigma1_p8 b := by
  unfold Sigma1_p8; bv_decide

theorem Sigma1_inv_xor (a b : BitVec 32) :
    Sigma1_inv (a ^^^ b) = Sigma1_inv a ^^^ Sigma1_inv b := by
  unfold Sigma1_inv
  rw [Sigma1_p8_xor, Sigma1_p4_xor, Sigma1_sq_xor, Sigma1_xor]

private theorem Sigma0_inv_basis :
    (∀ i : Fin 32, Sigma0 (Sigma0_inv (1#32 <<< i.val)) = 1#32 <<< i.val) ∧
    (∀ i : Fin 32, Sigma0_inv (Sigma0 (1#32 <<< i.val)) = 1#32 <<< i.val) := by
  decide +kernel

private theorem Sigma1_inv_basis :
    (∀ i : Fin 32, Sigma1 (Sigma1_inv (1#32 <<< i.val)) = 1#32 <<< i.val) ∧
    (∀ i : Fin 32, Sigma1_inv (Sigma1 (1#32 <<< i.val)) = 1#32 <<< i.val) := by
  decide +kernel

theorem Sigma0_inv_right (x : BitVec 32) : Sigma0 (Sigma0_inv x) = x :=
  lin32_eq_id_of_basis (fun u => Sigma0 (Sigma0_inv u))
    (fun a b => by rw [Sigma0_inv_xor, Sigma0_xor])
    Sigma0_inv_basis.1 x

theorem Sigma0_inv_left (x : BitVec 32) : Sigma0_inv (Sigma0 x) = x :=
  lin32_eq_id_of_basis (fun u => Sigma0_inv (Sigma0 u))
    (fun a b => by rw [Sigma0_xor, Sigma0_inv_xor])
    Sigma0_inv_basis.2 x

theorem Sigma1_inv_right (x : BitVec 32) : Sigma1 (Sigma1_inv x) = x :=
  lin32_eq_id_of_basis (fun u => Sigma1 (Sigma1_inv u))
    (fun a b => by rw [Sigma1_inv_xor, Sigma1_xor])
    Sigma1_inv_basis.1 x

theorem Sigma1_inv_left (x : BitVec 32) : Sigma1_inv (Sigma1 x) = x :=
  lin32_eq_id_of_basis (fun u => Sigma1_inv (Sigma1 u))
    (fun a b => by rw [Sigma1_xor, Sigma1_inv_xor])
    Sigma1_inv_basis.2 x

/-! ### 3. GF(2) 32×32 Gauss–Jordan Inverter and `σ₀⁻¹`, `σ₁⁻¹` -/

private def elimBit32 (bit : Nat) (piv : BitVec 32 × BitVec 32)
    (rows : List (BitVec 32 × BitVec 32)) : List (BitVec 32 × BitVec 32) :=
  let mask := 1#32 <<< bit
  rows.map fun (y, x) =>
    if (y &&& mask) != 0#32 then (y ^^^ piv.1, x ^^^ piv.2) else (y, x)

private def findAndRemovePivot (bit : Nat) :
    List (BitVec 32 × BitVec 32) →
    Option ((BitVec 32 × BitVec 32) × List (BitVec 32 × BitVec 32))
  | [] => none
  | r :: rest =>
    if (r.1 &&& (1#32 <<< bit)) != 0#32 then some (r, rest)
    else
      match findAndRemovePivot bit rest with
      | none => none
      | some (p, rest') => some (p, r :: rest')

private def gf2InvSteps (fuel bit : Nat)
    (done rem : List (BitVec 32 × BitVec 32)) : List (BitVec 32 × BitVec 32) :=
  match fuel with
  | 0 => done
  | fuel' + 1 =>
    match findAndRemovePivot bit rem with
    | none => done
    | some (piv, rem') =>
      let done' := elimBit32 bit piv done
      let rem'' := elimBit32 bit piv rem'
      gf2InvSteps fuel' (bit + 1) (piv :: done') rem''

/-- For any invertible GF(2)-linear `f : BitVec 32 → BitVec 32`,
    computes the column list `[f⁻¹(e₀), f⁻¹(e₁), ..., f⁻¹(e₃₁)]`. -/
def gf2InvertCols32 (f : BitVec 32 → BitVec 32) : List (BitVec 32) :=
  let init := (List.range 32).map fun i => (f (1#32 <<< i), 1#32 <<< i)
  ((gf2InvSteps 32 0 [] init).reverse).map Prod.snd

/-- Column matrix application: `x ↦ ⊕_{bit: x_bit = 1} cols[bit]`. -/
def applyColsAux (cols : List (BitVec 32)) (x : BitVec 32) (bit : Nat) : BitVec 32 :=
  match cols with
  | [] => 0#32
  | c :: rest =>
    (if x.toNat.testBit bit then c else 0#32) ^^^ applyColsAux rest x (bit + 1)

def applyCols32 (cols : List (BitVec 32)) (x : BitVec 32) : BitVec 32 :=
  applyColsAux cols x 0

private theorem bv_xor_interleave (a b c d : BitVec 32) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  bv_decide

private theorem applyColsAux_xor (cols : List (BitVec 32)) (a b : BitVec 32) (bit : Nat) :
    applyColsAux cols (a ^^^ b) bit =
    applyColsAux cols a bit ^^^ applyColsAux cols b bit := by
  induction cols generalizing bit with
  | nil => simp [applyColsAux]
  | cons c rest ih =>
    simp only [applyColsAux, BitVec.toNat_xor, Nat.testBit_xor, ih]
    have hbit :
        (if (a.toNat.testBit bit ^^ b.toNat.testBit bit) = true then c else 0#32) =
        (if a.toNat.testBit bit = true then c else 0#32) ^^^
        (if b.toNat.testBit bit = true then c else 0#32) := by
      cases a.toNat.testBit bit <;> cases b.toNat.testBit bit <;> simp
    rw [hbit, bv_xor_interleave]

theorem applyCols32_xor (cols : List (BitVec 32)) (a b : BitVec 32) :
    applyCols32 cols (a ^^^ b) = applyCols32 cols a ^^^ applyCols32 cols b :=
  applyColsAux_xor cols a b 0

/-- Explicit inverses of SHA-256 `σ₀` and `σ₁` (24–26 round MITM engine). -/
def sigma0InvCols : List (BitVec 32) := gf2InvertCols32 sigma0
def sigma1InvCols : List (BitVec 32) := gf2InvertCols32 sigma1

def sigma0_inv (x : BitVec 32) : BitVec 32 := applyCols32 sigma0InvCols x
def sigma1_inv (x : BitVec 32) : BitVec 32 := applyCols32 sigma1InvCols x

private theorem sigma0_inv_basis :
    (∀ i : Fin 32, sigma0 (sigma0_inv (1#32 <<< i.val)) = 1#32 <<< i.val) ∧
    (∀ i : Fin 32, sigma0_inv (sigma0 (1#32 <<< i.val)) = 1#32 <<< i.val) := by
  decide +kernel

private theorem sigma1_inv_basis :
    (∀ i : Fin 32, sigma1 (sigma1_inv (1#32 <<< i.val)) = 1#32 <<< i.val) ∧
    (∀ i : Fin 32, sigma1_inv (sigma1 (1#32 <<< i.val)) = 1#32 <<< i.val) := by
  decide +kernel

theorem sigma0_inv_right (x : BitVec 32) : sigma0 (sigma0_inv x) = x :=
  lin32_eq_id_of_basis (fun u => sigma0 (sigma0_inv u))
    (fun a b => by rw [sigma0_inv, applyCols32_xor, sigma0_xor]; rfl)
    sigma0_inv_basis.1 x

theorem sigma0_inv_left (x : BitVec 32) : sigma0_inv (sigma0 x) = x :=
  lin32_eq_id_of_basis (fun u => sigma0_inv (sigma0 u))
    (fun a b => by rw [sigma0_xor, sigma0_inv, applyCols32_xor]; rfl)
    sigma0_inv_basis.2 x

theorem sigma1_inv_right (x : BitVec 32) : sigma1 (sigma1_inv x) = x :=
  lin32_eq_id_of_basis (fun u => sigma1 (sigma1_inv u))
    (fun a b => by rw [sigma1_inv, applyCols32_xor, sigma1_xor]; rfl)
    sigma1_inv_basis.1 x

theorem sigma1_inv_left (x : BitVec 32) : sigma1_inv (sigma1 x) = x :=
  lin32_eq_id_of_basis (fun u => sigma1_inv (sigma1 u))
    (fun a b => by rw [sigma1_xor, sigma1_inv, applyCols32_xor]; rfl)
    sigma1_inv_basis.2 x

/-! ### 4. Theorem 32 (A4) — Binary Differential Symmetry (`f ↔ f⁻¹` Duality) -/

/-- **Theorem 32 (Pointwise Duality):** For every invertible pair `f, g`,
    `f(w + d) - f(w) = y ↔ g(f(w) + y) - g(f(w)) = d`. -/
theorem theorem32_dual_diff_iff {w : Nat}
    (f g : BitVec w → BitVec w)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (x d y : BitVec w) :
    f (x + d) - f x = y ↔ g (f x + y) - g (f x) = d := by
  constructor
  · intro h
    have hsum : f (x + d) = f x + y := by
      calc
        f (x + d) = (f (x + d) - f x) + f x := (BitVec.sub_add_cancel _ _).symm
        _ = y + f x := by rw [h]
        _ = f x + y := BitVec.add_comm _ _
    rw [← hsum, hgf, hgf, BitVec.add_comm x d, BitVec.add_sub_cancel]
  · intro h
    have hsum : g (f x + y) = x + d := by
      calc
        g (f x + y) = (g (f x + y) - g (f x)) + g (f x) := (BitVec.sub_add_cancel _ _).symm
        _ = d + x := by rw [h, hgf]
        _ = x + d := BitVec.add_comm _ _
    have hfsum := congrArg f hsum
    rw [hfg] at hfsum
    rw [← hfsum, BitVec.add_comm (f x) y, BitVec.add_sub_cancel]

/-- **Theorem 32 (Solution Existence Duality — `σ₀⁻¹` MITM Tablosu Temeli):**
    `(∃ w, f(w + d) - f(w) = y) ↔ (∃ u, g(u + y) - g(u) = d)`. -/
theorem theorem32_exists_dual_iff {w : Nat}
    (f g : BitVec w → BitVec w)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (d y : BitVec w) :
    (∃ x : BitVec w, f (x + d) - f x = y) ↔ (∃ u : BitVec w, g (u + y) - g u = d) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f x, (theorem32_dual_diff_iff f g hfg hgf x d y).mp hx⟩
  · rintro ⟨u, hu⟩
    refine ⟨g u, ?_⟩
    have hu' : g (f (g u) + y) - g (f (g u)) = d := by simpa [hfg] using hu
    exact (theorem32_dual_diff_iff f g hfg hgf (g u) d y).mpr hu'

/-- SHA-256 `σ₀ ↔ σ₀⁻¹` MITM table duality. -/
theorem theorem32_sigma0_mitm_dual (d y : BitVec 32) :
    (∃ w : BitVec 32, sigma0 (w + d) - sigma0 w = y) ↔
    (∃ u : BitVec 32, sigma0_inv (u + y) - sigma0_inv u = d) :=
  theorem32_exists_dual_iff sigma0 sigma0_inv sigma0_inv_right sigma0_inv_left d y

/-! ### 5. §32 A4.5 — MSB Backward Mirror (`S = 2^31` ⇒ Exact 8-Value Collapse, `H = 3.00`) -/

/-- The MSB addition is carry-free in `mod 2^32`: `w + 2^31 = w ⊕ 2^31`. -/
theorem msb_add_eq_xor (w : BitVec 32) :
    w + 0x80000000#32 = w ^^^ 0x80000000#32 := by
  bv_decide

/-- 3-element image set `{c - 2*(e₀·b₀ + e₁·b₁ + e₂·b₂) : eᵢ ∈ {0,1}}`. -/
def msbImage8 (c b0 b1 b2 : BitVec 32) : List (BitVec 32) :=
  [ c,
    c - 2#32 * b0,
    c - 2#32 * b1,
    c - 2#32 * (b0 + b1),
    c - 2#32 * b2,
    c - 2#32 * (b0 + b2),
    c - 2#32 * (b1 + b2),
    c - 2#32 * (b0 + b1 + b2) ]

def sigma1MsbDiffImage : List (BitVec 32) :=
  msbImage8 (sigma1 0x80000000#32) (1#32 <<< 12) (1#32 <<< 14) (1#32 <<< 21)

def sigma0MsbQImage : List (BitVec 32) :=
  msbImage8 (Cval sigma0 0x80000000#32) (1#32 <<< 13) (1#32 <<< 24) (1#32 <<< 28)

def Sigma0MsbQImage : List (BitVec 32) :=
  msbImage8 (Cval Sigma0 0x80000000#32) (1#32 <<< 9) (1#32 <<< 18) (1#32 <<< 29)

def Sigma1MsbQImage : List (BitVec 32) :=
  msbImage8 (Cval Sigma1 0x80000000#32) (1#32 <<< 6) (1#32 <<< 20) (1#32 <<< 25)

/-- **§32 A4.5 (`Δσ₁`, `S = 2^31`):** For all `2^32` inputs, `σ₁(w + 2^31) - σ₁(w)`
    takes only one of 8 fixed values. -/
theorem A4_5_sigma1_msb_mem (w : BitVec 32) :
    sigma1 (w + 0x80000000#32) - sigma1 w ∈ sigma1MsbDiffImage := by
  simp only [sigma1MsbDiffImage, msbImage8, List.mem_cons, List.mem_nil_iff, or_false]
  unfold sigma1
  bv_decide

/-- **§32 A4.5 (`Δσ₁`, `S = 2^31` Full 8 Values):** All 8 values are mutually distinct
    and are each witnessed explicitly (`#distinct = 8`, `H = 3.00`). -/
theorem A4_5_sigma1_msb_exact_8 :
    let wits : List (BitVec 32) :=
      [ 0#32, 1#32 <<< 29, 1#32 <<< 1, (1#32 <<< 29) ^^^ (1#32 <<< 1),
        1#32 <<< 6, (1#32 <<< 29) ^^^ (1#32 <<< 6), (1#32 <<< 1) ^^^ (1#32 <<< 6),
        (1#32 <<< 29) ^^^ (1#32 <<< 1) ^^^ (1#32 <<< 6) ]
    sigma1MsbDiffImage.eraseDups.length = 8 ∧
    (wits.map fun w => sigma1 (w + 0x80000000#32) - sigma1 w) = sigma1MsbDiffImage := by
  decide

/-- **§32 A4.5 (`ΔQ_Σ₀`, `S = 2^31`):** Exact collapse to 8 values over all `2^32` inputs. -/
theorem A4_5_Sigma0_msb_mem (x : BitVec 32) :
    deltaQ Sigma0 x 0x80000000#32 ∈ Sigma0MsbQImage := by
  simp only [Sigma0MsbQImage, msbImage8, List.mem_cons, List.mem_nil_iff, or_false]
  unfold deltaQ Q Cval Sigma0
  bv_decide

theorem A4_5_Sigma0_msb_exact_8 :
    let wits : List (BitVec 32) :=
      [ 0#32, 1#32 <<< 11, 1#32 <<< 20, (1#32 <<< 11) ^^^ (1#32 <<< 20),
        1#32 <<< 10, (1#32 <<< 11) ^^^ (1#32 <<< 10), (1#32 <<< 20) ^^^ (1#32 <<< 10),
        (1#32 <<< 11) ^^^ (1#32 <<< 20) ^^^ (1#32 <<< 10) ]
    Sigma0MsbQImage.eraseDups.length = 8 ∧
    (wits.map fun x => deltaQ Sigma0 x 0x80000000#32) = Sigma0MsbQImage := by
  decide

/-- **§32 A4.5 (`ΔQ_Σ₁`, `S = 2^31`):** Exact collapse to 8 values over all `2^32` inputs. -/
theorem A4_5_Sigma1_msb_mem (x : BitVec 32) :
    deltaQ Sigma1 x 0x80000000#32 ∈ Sigma1MsbQImage := by
  simp only [Sigma1MsbQImage, msbImage8, List.mem_cons, List.mem_nil_iff, or_false]
  unfold deltaQ Q Cval Sigma1
  bv_decide

theorem A4_5_Sigma1_msb_exact_8 :
    let wits : List (BitVec 32) :=
      [ 0#32, 1#32 <<< 12, 1#32 <<< 26, (1#32 <<< 12) ^^^ (1#32 <<< 26),
        1#32 <<< 4, (1#32 <<< 12) ^^^ (1#32 <<< 4), (1#32 <<< 26) ^^^ (1#32 <<< 4),
        (1#32 <<< 12) ^^^ (1#32 <<< 26) ^^^ (1#32 <<< 4) ]
    Sigma1MsbQImage.eraseDups.length = 8 ∧
    (wits.map fun x => deltaQ Sigma1 x 0x80000000#32) = Sigma1MsbQImage := by
  decide

/-- **§32 A4.5 (`ΔQ_σ₀`, `S = 2^31`):** Exact collapse to 8 values over all `2^32` inputs. -/
theorem A4_5_sigma0_msb_mem (x : BitVec 32) :
    deltaQ sigma0 x 0x80000000#32 ∈ sigma0MsbQImage := by
  simp only [sigma0MsbQImage, msbImage8, List.mem_cons, List.mem_nil_iff, or_false]
  unfold deltaQ Q Cval sigma0
  bv_decide

theorem A4_5_sigma0_msb_exact_8 :
    let wits : List (BitVec 32) :=
      [ 0#32, 1#32 <<< 20, 1#32 <<< 10, (1#32 <<< 20) ^^^ (1#32 <<< 10),
        1#32 <<< 3, (1#32 <<< 20) ^^^ (1#32 <<< 3), (1#32 <<< 10) ^^^ (1#32 <<< 3),
        (1#32 <<< 20) ^^^ (1#32 <<< 10) ^^^ (1#32 <<< 3) ]
    sigma0MsbQImage.eraseDups.length = 8 ∧
    (wits.map fun x => deltaQ sigma0 x 0x80000000#32) = sigma0MsbQImage := by
  decide

/-! ### 6. §32 A4 — `S*_p = σ₁⁻¹(2^p)` B2 Condition Holds Only at `p = 0` -/

/-- **§32 A4 (`S*_p` B2 Elimination):** The condition `v₂(S*_p) = p` for `S*_p := σ₁⁻¹(2^p)`
    holds only at `p = 0` (the `25`-round `t₀ = 13` 3-cycle path is blocked). -/
theorem A4_sigma1_inv_B2_only_p0 :
    ∀ p : Fin 32,
      (v2Aux 32 (sigma1_inv (1#32 <<< p.val)).toNat = p.val) ↔ p.val = 0 := by
  decide +kernel

end ShadowNAF