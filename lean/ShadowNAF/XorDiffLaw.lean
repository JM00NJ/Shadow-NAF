-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import Std.Tactic.BVDecide

namespace ShadowNAF

/-- Basic XOR-ADD identity: `(w ^^^ S) - w = S - 2 * (w &&& S)` (mod 2^32). -/
theorem xor_sub_eq_sub_two_and (S w : BitVec 32) :
    (w ^^^ S) - w = S - 2#32 * (w &&& S) := by
  bv_decide

/-- 1-bit XOR-difference image validity condition (`C := t ^^^ S`). -/
def xorDiffValid (S t : BitVec 32) : Prop :=
  ((t ^^^ S) &&& 1#32) = 0#32 ∧
  ((((t ^^^ S) >>> 1) ^^^ (t ^^^ S)) &&& (~~~S) &&& 0x7FFFFFFF#32) = 0#32

/-- Complete characterization of all preimage solutions (mod 2^32). -/
theorem xor_diff_preimage_iff (S t w : BitVec 32) :
    (w ^^^ S) - w = t ↔
      xorDiffValid S t ∧
      (w &&& S &&& 0x7FFFFFFF#32) = (((t ^^^ S) >>> 1) &&& S &&& 0x7FFFFFFF#32) := by
  unfold xorDiffValid
  bv_decide

/-- 1-Bit XOR-Difference Image and Preimage Law (Necessary and Sufficient Condition). -/
theorem xor_diff_image_iff (S t : BitVec 32) :
    (∃ w : BitVec 32, (w ^^^ S) - w = t) ↔ xorDiffValid S t := by
  constructor
  · rintro ⟨w, hw⟩
    exact ((xor_diff_preimage_iff S t w).mp hw).1
  · intro h
    refine ⟨(t ^^^ S) >>> 1, ?_⟩
    exact (xor_diff_preimage_iff S t ((t ^^^ S) >>> 1)).mpr ⟨h, rfl⟩

/-- Explicit 1-bit preimage construction: for every valid `(S, t)`, `w = (t ^^^ S) >>> 1` is a solution. -/
theorem xor_diff_canonical_preimage (S t : BitVec 32) (h : xorDiffValid S t) :
    ((((t ^^^ S) >>> 1) ^^^ S) - ((t ^^^ S) >>> 1)) = t := by
  exact (xor_diff_preimage_iff S t ((t ^^^ S) >>> 1)).mpr ⟨h, rfl⟩

end ShadowNAF