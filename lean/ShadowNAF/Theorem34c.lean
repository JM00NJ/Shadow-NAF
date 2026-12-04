-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Core

namespace ShadowNAF

/-- Bit-wise carry vector of the `w + d` addition: `c_i` = carry entering bit `i`. -/
def carryVec (w d : BitVec 32) : BitVec 32 :=
  (w + d) ^^^ w ^^^ d

/-- The `SHR 10` term in `σ₁` is identically zero at bits `22..31` (`0xFFC00000`). -/
theorem sigma1_shr_tail_zero (x : BitVec 32) :
    (x >>> 10) &&& 0xFFC00000#32 = 0#32 := by
  bv_decide

/-- General borrow-cancellation law: at every bit `j ∈ {1..31}` where `(v ⊕ u)_{j-1} = 0`,
    the borrow of `y = v - u` propagates unchanged (`b_j = b_{j-1}`), so `y_j ⊕ y_{j-1} = v_j ⊕ u_j`. -/
theorem borrow_cancel_on_zero_diff (u v : BitVec 32) :
    (((v - u) ^^^ ((v - u) <<< 1)) &&& (0xFFFFFFFE#32 &&& ~~~((v ^^^ u) <<< 1))) =
    ((v ^^^ u) &&& (0xFFFFFFFE#32 &&& ~~~((v ^^^ u) <<< 1))) := by
  bv_decide

/-- **Theorem 34c Lock Mask (`j ∈ {23..31}`):**
    Bit `j` is 1 when all three conditions hold:
    1. `j ∈ {23..31}` (`0xFF800000`, `SHR 10 = 0` at bits `j` and `j-1`),
    2. `c_{j-15} = c_{j-13}` and `c_{j-16} = c_{j-14}` (`(σ₁ c)_j = (σ₁ c)_{j-1} = 0`),
    3. `(σ₁ d)_{j-1} = 0` (`d_{j-16} = d_{j-14}`). -/
def lockMask34c (w d : BitVec 32) : BitVec 32 :=
  0xFF800000#32 &&&
    ~~~(sigma1 (carryVec w d)) &&&
    ~~~((sigma1 (carryVec w d)) <<< 1) &&&
    ~~~((sigma1 d) <<< 1)

/-- **Theorem 34c (`SHR`-Tail Zero-Error Lock — Full Form):**
    At every bit `j ∈ {23..31}` under `lockMask34c w d`,
    `y_j ⊕ y_{j-1} = σ₁(d)_j ⊕ σ₁(d)_{j-1}` is locked with zero error. -/
theorem theorem34c_shr_tail_lock (w d : BitVec 32) :
    (((sigma1 (w + d) - sigma1 w) ^^^ ((sigma1 (w + d) - sigma1 w) <<< 1)) &&& lockMask34c w d) =
    ((sigma1 d ^^^ (sigma1 d <<< 1)) &&& lockMask34c w d) := by
  unfold lockMask34c carryVec sigma1
  bv_decide

/-- **Theorem 34c (Carry-Free Corollary):** When `w &&& d = 0`, the lock holds unconditionally
    at every `j ∈ {23..31}` where `σ₁(d)_{j-1} = 0`. -/
theorem theorem34c_carry_free (w d : BitVec 32) (hcf : w &&& d = 0#32) :
    (((sigma1 (w + d) - sigma1 w) ^^^ ((sigma1 (w + d) - sigma1 w) <<< 1)) &&&
      (0xFF800000#32 &&& ~~~((sigma1 d) <<< 1))) =
    ((sigma1 d ^^^ (sigma1 d <<< 1)) &&&
      (0xFF800000#32 &&& ~~~((sigma1 d) <<< 1))) := by
  unfold sigma1
  bv_decide

/-- Consecutive `1`-block `{j-16, j-15, j-14}` in `d` and input carry `c_{j-16} = 1` mask. -/
def onesRunLockMask (w d : BitVec 32) : BitVec 32 :=
  0xFF800000#32 &&& (d <<< 16) &&& (d <<< 15) &&& (d <<< 14) &&& ((carryVec w d) <<< 16)

/-- **Theorem 34c (`1`-Block Carry-Saturation Lock):**
    When `d = -δ` for small `δ` has a long `1`-block, an incoming carry
    (`c_{j-16} = 1`) locks the `SHR`-tail with zero error, independent of the upper bits of `w`. -/
theorem theorem34c_ones_run_saturation (w d : BitVec 32) :
    (((sigma1 (w + d) - sigma1 w) ^^^ ((sigma1 (w + d) - sigma1 w) <<< 1)) &&& onesRunLockMask w d) =
    ((sigma1 d ^^^ (sigma1 d <<< 1)) &&& onesRunLockMask w d) := by
  unfold onesRunLockMask carryVec sigma1
  bv_decide

/-- **Necessity of the Condition (Counterexample):** Even when `w &&& d = 0` (carry-free),
    if `σ₁(d)_{22} = 1` the lock breaks at bit `j = 23` (`d = 2^7`, `w = 2^9`). -/
theorem theorem34c_counterexample_prev_bit_one :
    let d : BitVec 32 := 1#32 <<< 7
    let w : BitVec 32 := 1#32 <<< 9
    let y : BitVec 32 := sigma1 (w + d) - sigma1 w
    (w &&& d = 0#32) ∧
    ((sigma1 d &&& (1#32 <<< 22)) ≠ 0#32) ∧
    (((y ^^^ (y <<< 1)) &&& (1#32 <<< 23)) ≠
      ((sigma1 d ^^^ (sigma1 d <<< 1)) &&& (1#32 <<< 23))) := by
  decide

end ShadowNAF