-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import Std.Tactic.BVDecide

namespace ShadowNAF

/-- SHA-256 internal-state mixing functions. -/
def Sigma0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def Sigma1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- SHA-256 message schedule functions. -/
def sigma0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def sigma1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-- SHA-256 nonlinear bit functions. -/
def Ch (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

def Maj (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- General w-bit ARX Q-operator, finite difference, and C(S) constant (`mod 2^w`). -/
def Q {w : Nat} (f : BitVec w → BitVec w) (x : BitVec w) : BitVec w :=
  x + f x

def deltaQ {w : Nat} (f : BitVec w → BitVec w) (x S : BitVec w) : BitVec w :=
  Q f (x + S) - Q f x

def Cval {w : Nat} (f : BitVec w → BitVec w) (S : BitVec w) : BitVec w :=
  S + f S

/-! ### GF(2)-Linearity and Complement Symmetries -/

theorem Sigma0_xor (a b : BitVec 32) : Sigma0 (a ^^^ b) = Sigma0 a ^^^ Sigma0 b := by
  unfold Sigma0; bv_decide

theorem Sigma1_xor (a b : BitVec 32) : Sigma1 (a ^^^ b) = Sigma1 a ^^^ Sigma1 b := by
  unfold Sigma1; bv_decide

theorem sigma0_xor (a b : BitVec 32) : sigma0 (a ^^^ b) = sigma0 a ^^^ sigma0 b := by
  unfold sigma0; bv_decide

theorem sigma1_xor (a b : BitVec 32) : sigma1 (a ^^^ b) = sigma1 a ^^^ sigma1 b := by
  unfold sigma1; bv_decide

theorem Sigma0_not (x : BitVec 32) : Sigma0 (~~~x) = ~~~(Sigma0 x) := by
  unfold Sigma0; bv_decide

theorem Sigma1_not (x : BitVec 32) : Sigma1 (~~~x) = ~~~(Sigma1 x) := by
  unfold Sigma1; bv_decide

/-! ### B4 Special Case (`S = 0xFFFFFFFF`) -/

theorem B4_Q_Sigma0_complement (x : BitVec 32) :
    Q Sigma0 (~~~x) = -(Q Sigma0 x) - 2#32 := by
  unfold Q Sigma0; bv_decide

theorem B4_Q_Sigma1_complement (x : BitVec 32) :
    Q Sigma1 (~~~x) = -(Q Sigma1 x) - 2#32 := by
  unfold Q Sigma1; bv_decide

/-! ### 25–26 Round GPU-MITM Disjoint-Mask Cancellation Laws -/

/-- The `¬(a7 ⊕ a7')` bits on `a5` and `a6` cancel modularly one-to-one in the `Maj` difference. -/
theorem Maj_disjoint_mask_invariance
    (a7 a7' a6 a6' a5 a5' : BitVec 32)
    (h6 : (a6' ^^^ a6) &&& (a7 ^^^ a7') = 0#32)
    (h5 : (a5' ^^^ a5) &&& (a7 ^^^ a7') = 0#32) :
    Maj a7' a6' a5' - Maj a7 a6' a5' = Maj a7' a6 a5 - Maj a7 a6 a5 := by
  unfold Maj; bv_decide

/-- The `¬(e8 ⊕ e8')` bits on `e6` cancel modularly one-to-one in the `Ch` difference. -/
theorem Ch_e6_modular_cancel
    (e8 e8' e7 e7' e6 e6' : BitVec 32)
    (h6 : (e6' ^^^ e6) &&& (e8 ^^^ e8') = 0#32) :
    Ch e8' e7' e6' - Ch e8 e7 e6' = Ch e8' e7' e6 - Ch e8 e7 e6 := by
  unfold Ch; bv_decide

end ShadowNAF