-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Core

namespace ShadowNAF

/-- GF(2) second derivative operator: `g(e ⊕ S) ⊕ g(S) ⊕ g(e) ⊕ g(0)`. -/
def secDeriv {w : Nat} (g : BitVec w → BitVec w) (S e : BitVec w) : BitVec w :=
  g (e ^^^ S) ^^^ g S ^^^ g e ^^^ g 0#w

/-- **B4 Section A (Formula Error Proof):** For every GF(2)-linear `f`, the second derivative is identically zero. -/
theorem B4_linear_secDeriv_zero {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (S e : BitVec w) :
    secDeriv f S e = 0#w := by
  unfold secDeriv
  have hf0 : f 0#w = 0#w := by
    have h := hf 0#w 0#w
    rw [BitVec.xor_self, BitVec.xor_self] at h
    exact h
  rw [hf, hf0, BitVec.xor_zero, BitVec.xor_assoc (f e) (f S) (f S),
    BitVec.xor_self, BitVec.xor_zero, BitVec.xor_self]

/-! ### GF(2) Basis Reduction and Rank Computation -/

/-- Reduces vector `v` over GF(2) with respect to the current pivot basis (oldest to newest). -/
def gf2Reduce (basis : List (BitVec 32 × BitVec 32)) (v : BitVec 32) : BitVec 32 :=
  match basis with
  | [] => v
  | (lsb, b) :: rest =>
    let v' := gf2Reduce rest v
    if (v' &&& lsb) != 0#32 then v' ^^^ b else v'

/-- If the reduced vector is nonzero, selects its lowest active bit as new pivot and adds it to the basis. -/
def gf2Insert (basis : List (BitVec 32 × BitVec 32)) (v : BitVec 32) :
    List (BitVec 32 × BitVec 32) :=
  let v' := gf2Reduce basis v
  if v' == 0#32 then basis
  else (v' &&& (-v'), v') :: basis

/-- Generates the 32 rows of the `L_S` matrix (`j = 0..31`; `g 0` and `g S` computed once). -/
def secDerivRows (g : BitVec 32 → BitVec 32) (S : BitVec 32) : List (BitVec 32) :=
  let g0 := g 0#32
  let gS := g S
  let rec go (j : Nat) (acc : List (BitVec 32)) : List (BitVec 32) :=
    match j with
    | 0 => acc
    | j' + 1 =>
      let e := 1#32 <<< j'
      go j' ((g (e ^^^ S) ^^^ gS ^^^ g e ^^^ g0) :: acc)
  go 32 []

/-- Exact GF(2) rank of a 32-row list. -/
def gf2Rank (rows : List (BitVec 32)) : Nat :=
  (rows.foldl gf2Insert []).length

/-! ### B4 Section E (`S = 0xFFFFFFFF`, `w = 32` ⇒ `rank = 1` Algebraic Collapse) -/

/-- Second derivative rows of `Q_Σ₀` for `S = 0xFFFFFFFF` collapse to `{0, 2}` (`rank = 1`). -/
theorem B4_allOnes_Sigma0_collapse :
    (∀ j : Fin 32,
      secDeriv (Q Sigma0) 0xFFFFFFFF#32 (1#32 <<< j.val) =
        if j.val == 0 || j.val == 2 || j.val == 13 || j.val == 22 then 2#32 else 0#32) ∧
    gf2Rank (secDerivRows (Q Sigma0) 0xFFFFFFFF#32) = 1 := by
  decide +kernel

/-- For `S = 0xFFFFFFFF`, the second derivative rows of `Q_Σ₁` collapse to `{0, 2}` (`rank = 1`). -/
theorem B4_allOnes_Sigma1_collapse :
    (∀ j : Fin 32,
      secDeriv (Q Sigma1) 0xFFFFFFFF#32 (1#32 <<< j.val) =
        if j.val == 0 || j.val == 6 || j.val == 11 || j.val == 25 then 2#32 else 0#32) ∧
    gf2Rank (secDerivRows (Q Sigma1) 0xFFFFFFFF#32) = 1 := by
  decide +kernel

/-! ### B4 Section B (Exact Rank Table for All 32 Single-Bit `S = 2^p`) -/

/-- **B4 Section B (`Q_Σ₀`):** `rank = 3` for `p ∈ {1, 12, 21, 31}`; `rank = 4` for the remaining 28 bits. -/
theorem B4_singleBit_Sigma0_ranks :
    ∀ p : Fin 32,
      gf2Rank (secDerivRows (Q Sigma0) (1#32 <<< p.val)) =
        if p.val == 1 || p.val == 12 || p.val == 21 || p.val == 31 then 3 else 4 := by
  decide +kernel

/-- **B4 Section B (`Q_Σ₁`):** `rank = 3` for `p ∈ {5, 10, 24, 31}`; `rank = 4` for the remaining 28 bits. -/
theorem B4_singleBit_Sigma1_ranks :
    ∀ p : Fin 32,
      gf2Rank (secDerivRows (Q Sigma1) (1#32 <<< p.val)) =
        if p.val == 5 || p.val == 10 || p.val == 24 || p.val == 31 then 3 else 4 := by
  decide +kernel

end ShadowNAF