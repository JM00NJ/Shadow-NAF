-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.LowNAF

namespace ShadowNAF

/-! ### 1. Theorem 3.1 — Universal Sparse `Δσ₀` Parametrization (Carry-Unconditional) -/

private theorem bv32_xor_sub_eq (a y : BitVec 32) :
    (a ^^^ y) - a = y - ((a &&& y) <<< 1) := by
  bv_decide

private theorem bv32_shl1_mask31 (a y : BitVec 32) :
    (a &&& y) <<< 1 = (a &&& (y &&& 0x7FFFFFFF#32)) <<< 1 := by
  bv_decide

/-- **Theorem 3.1 (General GF(2)-Linear Modular Difference Identity):**
    For any GF(2)-linear `f : BitVec 32 → BitVec 32` and every `(W, W')`,
    without any carry assumption: `f(W') - f(W) = Y - 2 * (f(W) ∧ Y)` (`Y := f(W ⊕ W')`). -/
theorem sparse_linear_mod_diff
    (f : BitVec 32 → BitVec 32) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (W W' : BitVec 32) :
    let Y := f (W ^^^ W')
    f W' - f W = Y - ((f W &&& Y) <<< 1) := by
  dsimp only
  have hW' : W' = W ^^^ (W ^^^ W') := by bv_decide
  have hfw' : f W' = f W ^^^ f (W ^^^ W') := by
    calc f W' = f (W ^^^ (W ^^^ W')) := congrArg f hW'
      _ = f W ^^^ f (W ^^^ W') := hf _ _
  rw [hfw']
  exact bv32_xor_sub_eq (f W) (f (W ^^^ W'))

/-- **Theorem 3.1 (`σ₀` Form — Lower-31-Bit Projection):**
    Since bit 31 shifted `≪ 1` falls outside mod `2³²`, `Δσ₀(W)` depends only on
    `popcount` of `Y ∧ 0x7FFFFFFF` parity bits of `σ₀(W)`. -/
theorem sparse_sigma0_mod_diff (W W' : BitVec 32) :
    let Y := sigma0 (W ^^^ W')
    sigma0 W' - sigma0 W = Y - ((sigma0 W &&& (Y &&& 0x7FFFFFFF#32)) <<< 1) := by
  dsimp only
  rw [← bv32_shl1_mask31]
  exact sparse_linear_mod_diff sigma0 sigma0_xor W W'

/-- Exact parameter count for sparse `S` families (pinning + parity bits). -/
theorem sigma0_sparse_param_counts :
    -- MSB: 0 pins, 3 parity bits ({13, 24, 28})
    (popcount32 (0x80000000#32 &&& 0x7FFFFFFF#32) = 0 ∧
     popcount32 (sigma0 0x80000000#32 &&& 0x7FFFFFFF#32) = 3) ∧
    -- SHR0 (p ∈ {0, 1, 2}): 1 pin, 2 parity bits
    (∀ p : Fin 3,
      popcount32 ((1#32 <<< p.val) &&& 0x7FFFFFFF#32) = 1 ∧
      popcount32 (sigma0 (1#32 <<< p.val) &&& 0x7FFFFFFF#32) = 2) ∧
    -- Bit-31 drop (p ∈ {6, 17}): 1 pin, 2 parity bits
    (popcount32 (sigma0 (1#32 <<< 6) &&& 0x7FFFFFFF#32) = 2 ∧
     popcount32 (sigma0 (1#32 <<< 17) &&& 0x7FFFFFFF#32) = 2) := by
  decide

/-! ### 2. SHA-256 Compression Round Bijection (Forward / Backward Full Invertibility) -/

/-- 8×32-bit SHA-256 compression state `(a, b, c, d, e, f, g, h)`. -/
structure Sha256State where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
  deriving DecidableEq, Repr

/-- Single forward SHA-256 compression round (`FIPS 180-4`). -/
def sha256RoundFwd (st : Sha256State) (w k : BitVec 32) : Sha256State :=
  let t1 := st.h + Sigma1 st.e + Ch st.e st.f st.g + k + w
  let t2 := Sigma0 st.a + Maj st.a st.b st.c
  { a := t1 + t2, b := st.a, c := st.b, d := st.c,
    e := st.d + t1, f := st.e, g := st.f, h := st.g }

/-- Single backward SHA-256 compression round (`st_next ↦ st`). -/
def sha256RoundBwd (st : Sha256State) (w k : BitVec 32) : Sha256State :=
  let a := st.b
  let b := st.c
  let c := st.d
  let e := st.f
  let f := st.g
  let g := st.h
  let t2 := Sigma0 a + Maj a b c
  let t1 := st.a - t2
  let d := st.e - t1
  let h := t1 - Sigma1 e - Ch e f g - k - w
  { a := a, b := b, c := c, d := d, e := e, f := f, g := g, h := h }

private theorem bv32_sub_eq_add_neg (a b : BitVec 32) : a - b = a + (-b) := by bv_decide
private theorem bv32_neg_add_cancel (a : BitVec 32) : (-a) + a = 0#32 := by bv_decide
private theorem bv32_neg_add (a b : BitVec 32) : -(a + b) = -a + -b := by bv_decide
private theorem bv32_neg_neg (a : BitVec 32) : -(-a) = a := by bv_decide
private theorem bv32_t1_t2_sub (t1 t2 : BitVec 32) : (t1 + t2) - t2 = t1 := by bv_decide
private theorem bv32_sub_add_id (a b : BitVec 32) : (a - b) + b = a := by bv_decide
private theorem bv32_t1_recover (h s c k w : BitVec 32) :
    (h + s + c + k + w) - s - c - k - w = h := by
  simp only [bv32_sub_eq_add_neg]
  calc h + s + c + k + w + -s + -c + -k + -w
      = h + (-s + s) + (-c + c) + (-k + k) + (-w + w) := by ac_rfl
    _ = h := by simp [bv32_neg_add_cancel]
private theorem bv32_t1_fwd_of_bwd (t1 s c k w : BitVec 32) :
    (t1 - s - c - k - w) + s + c + k + w = t1 := by
  simp only [bv32_sub_eq_add_neg]
  calc t1 + -s + -c + -k + -w + s + c + k + w
      = t1 + (-s + s) + (-c + c) + (-k + k) + (-w + w) := by ac_rfl
    _ = t1 := by simp [bv32_neg_add_cancel]

/-- **SHA-256 Round Bijection (Left Inverse):** `bwd (fwd st w k) w k = st`. -/
theorem sha256RoundBwd_fwd (st : Sha256State) (w k : BitVec 32) :
    sha256RoundBwd (sha256RoundFwd st w k) w k = st := by
  cases st with
  | mk a b c d e f g h =>
    simp only [sha256RoundFwd, sha256RoundBwd,
      bv32_t1_t2_sub, bv32_t1_recover]

/-- **SHA-256 Round Bijection (Right Inverse):** `fwd (bwd st w k) w k = st`. -/
theorem sha256RoundFwd_bwd (st : Sha256State) (w k : BitVec 32) :
    sha256RoundFwd (sha256RoundBwd st w k) w k = st := by
  cases st with
  | mk a b c d e f g h =>
    simp only [sha256RoundFwd, sha256RoundBwd,
      bv32_t1_fwd_of_bwd, bv32_sub_add_id]

/-! ### 3. Theorem 3.2 — Prefix-Boundary Semi-Bijection (`t* = k_L + 15`, +1 Round) -/

private theorem bv32_msg_recover (wt p1 s0 : BitVec 32) :
    p1 + s0 + (wt - p1 - s0) = wt := by bv_decide

private theorem bv32_msg_recover_pair (wt wt' p1 p1' s0 s0' : BitVec 32)
    (h : wt' - wt = (p1' - p1) + (s0' - s0)) :
    p1' + s0' + (wt - p1 - s0) = wt' := by bv_decide

private theorem bv32_unique_w16 (p1 s0 w16 wt : BitVec 32)
    (h : p1 + s0 + w16 = wt) : w16 = wt - p1 - s0 := by bv_decide

/-- **Theorem 3.2 (Prefix-Boundary Semi-Bijection — `t* = k_L + 15`):**
    Even when `W_{k_L}` is active, `W_{k_L - 1} = W'_{k_L - 1}` is a free prefix word.
    The summands `P₂(t*) = σ₀(W_{k_L}) + W_{k_L - 1}` can be fully eliminated from the SAT graph;
    only when the single modular-difference equation (`ΔW_{t*} = ΔP₁ + Δσ₀(W_{k_L})`) holds
    does `W_{k_L - 1} := W_{t*} - P₁ - σ₀(W_{k_L})` satisfy both copies uniquely and completely. -/
theorem prefix_boundary_semibijection
    (wt wt' p1 p1' w15 w15' : BitVec 32) :
    (∃ w16 : BitVec 32,
      p1 + sigma0 w15 + w16 = wt ∧ p1' + sigma0 w15' + w16 = wt') ↔
    wt' - wt = (p1' - p1) + (sigma0 w15' - sigma0 w15) := by
  constructor
  · rintro ⟨w16, h1, h2⟩
    have hw : w16 = wt - p1 - sigma0 w15 := bv32_unique_w16 p1 (sigma0 w15) w16 wt h1
    rw [hw] at h2
    have : ∀ a b c d e f : BitVec 32, d + f + (a - c - e) = b → b - a = (d - c) + (f - e) := by
      bv_decide
    exact this wt wt' p1 p1' (sigma0 w15) (sigma0 w15') h2
  · intro hdiff
    refine ⟨wt - p1 - sigma0 w15,
      bv32_msg_recover wt p1 (sigma0 w15),
      bv32_msg_recover_pair wt wt' p1 p1' (sigma0 w15) (sigma0 w15') hdiff⟩

/-- Combination of `Theorem 3.2 + Theorem 3.1`: `σ₀(W'_{k_L})` expressed solely through sparse `Y` without expanding. -/
theorem prefix_boundary_sparse_iff
    (wt wt' p1 p1' w15 w15' : BitVec 32) :
    let Y := sigma0 (w15 ^^^ w15')
    (∃ w16 : BitVec 32,
      p1 + sigma0 w15 + w16 = wt ∧ p1' + sigma0 w15' + w16 = wt') ↔
    wt' - wt = (p1' - p1) + (Y - ((sigma0 w15 &&& (Y &&& 0x7FFFFFFF#32)) <<< 1)) := by
  dsimp only
  rw [prefix_boundary_semibijection, sparse_sigma0_mod_diff w15 w15']

/-! ### 4. Theorem 3.3 — State-Absorbed `σ₀⁻¹` Semi-Bijection (`t** = k_L + 16`, +2 Rounds) -/

private theorem bv32_msg_v1 (wt p1 w0 : BitVec 32) :
    p1 + (wt - p1 - w0) + w0 = wt := by bv_decide

private theorem bv32_msg_v2 (wt wt' p1 p1' w0 w0' v s0' : BitVec 32)
    (hv : v = wt - p1 - w0)
    (h : wt' - wt = (p1' - p1) + (w0' - w0) + (s0' - v)) :
    p1' + s0' + w0' = wt' := by
  have hwt' : wt' = (p1' - p1) + (w0' - w0) + (s0' - v) + wt := by
    calc wt' = (wt' - wt) + wt := (BitVec.sub_add_cancel wt' wt).symm
      _ = (p1' - p1) + (w0' - w0) + (s0' - v) + wt := by rw [h]
  rw [hwt', hv]
  simp only [bv32_sub_eq_add_neg, bv32_neg_add, bv32_neg_neg]
  calc p1' + s0' + w0'
      = p1' + s0' + w0' + (-p1 + p1) + (-w0 + w0) + (-wt + wt) := by
          simp [bv32_neg_add_cancel]
    _ = p1' + -p1 + (w0' + -w0) + (s0' + (-wt + p1 + w0)) + wt := by ac_rfl

private theorem bv32_t1_r0_p (t1 s0 c0 k0 w0 w0' : BitVec 32) :
    (t1 - s0 - c0 - k0 - w0) + s0 + c0 + k0 + w0' = t1 + (w0' - w0) := by
  simp only [bv32_sub_eq_add_neg]
  calc t1 + -s0 + -c0 + -k0 + -w0 + s0 + c0 + k0 + w0'
      = t1 + (w0' + -w0) + (-s0 + s0) + (-c0 + c0) + (-k0 + k0) := by ac_rfl
    _ = t1 + (w0' + -w0) := by simp [bv32_neg_add_cancel]

private theorem bv32_t1_r1_p (t1 s1 s1' c1 c1' k1 w1 dw1 : BitVec 32) :
    (t1 - s1 - c1 - k1 - w1) + s1' + c1' + k1 + (w1 + dw1) =
    t1 + (s1' - s1) + (c1' - c1) + dw1 := by
  simp only [bv32_sub_eq_add_neg]
  calc t1 + -s1 + -c1 + -k1 + -w1 + s1' + c1' + k1 + (w1 + dw1)
      = t1 + (s1' + -s1) + (c1' + -c1) + dw1 + (-k1 + k1) + (-w1 + w1) := by ac_rfl
    _ = t1 + (s1' + -s1) + (c1' + -c1) + dw1 := by simp [bv32_neg_add_cancel]

/-- **Theorem 3.3 (State-Absorbed `σ₀⁻¹` Semi-Bijection — `t** = k_L + 16`, `k_L ≤ 7`):**
    `W_{k_L + 1}`, `σ₀(W_{k_L + 1})`, `P₂(t**)`, and input registers `(g_{k_L}, h_{k_L})`
    are fully eliminated from the SAT graph. Only two conditions on `V := W_{t**} - P₁(t**) - W_{k_L}`:
      1. `nafXorValid S₁ dW₁` and `xorDiffPinning (σ₀⁻¹(V)) S₁ dW₁`,
      2. `ΔW_{t**} = ΔP₁(t**) + ΔW_{k_L} + (Y₁ - 2*(V ∧ Y₁))` (`Y₁ := σ₀(S₁)`)
    are needed; the recovered triple `W_{k_L+1} := σ₀⁻¹(V)`, `g_{k_L}`, `h_{k_L}` then satisfies
    both the `t**` message expansion and both copies of the `k_L` and `k_L + 1` compression rounds
    **with zero circularity and bijectively**. -/
theorem state_absorbed_sigma0_inv_semibijection
    -- Bridge entry (no g0, h0!) and round constants
    (a0 b0 c0 d0 e0 f0 k0 k1 : BitVec 32)
    -- W_{k_L} pair and free T1_0, T1_1 targets
    (w0 w0' T1_0 T1_1 : BitVec 32)
    -- t** = k_L + 16 message-expansion endpoints and targeted sparse (S1, dW1)
    (wt wt' p1 p1' S1 dW1 : BitVec 32)
    -- Only XorDiffLaw + carry-pinning + sparse modular-difference conditions on V
    (hvalid : nafXorValid S1 dW1 = true)
    (hpin   : xorDiffPinning (sigma0_inv (wt - p1 - w0)) S1 dW1 = true)
    (hdiff  : wt' - wt =
      (p1' - p1) + (w0' - w0) +
      (sigma0 S1 - (((wt - p1 - w0) &&& (sigma0 S1 &&& 0x7FFFFFFF#32)) <<< 1))) :
    let V   := wt - p1 - w0
    let w1  := sigma0_inv V
    let w1' := w1 + dW1
    -- Round k_L and k_L+1 outputs as seen by SAT without g0, h0 or w1
    let T1_0' := T1_0 + (w0' - w0)
    let T2_0  := Sigma0 a0 + Maj a0 b0 c0
    let a1    := T1_0 + T2_0
    let a1'   := T1_0' + T2_0
    let e1    := d0 + T1_0
    let e1'   := d0 + T1_0'
    let T1_1' := T1_1 + (Sigma1 e1' - Sigma1 e1) + (Ch e1' e0 f0 - Ch e1 e0 f0) + dW1
    let T2_1  := Sigma0 a1 + Maj a1 a0 b0
    let T2_1' := Sigma0 a1' + Maj a1' a0 b0
    -- Recovered (g0, h0) and shared input state st0
    let g0    := T1_1 - Sigma1 e1 - Ch e1 e0 f0 - k1 - w1
    let h0    := T1_0 - Sigma1 e0 - Ch e0 f0 g0 - k0 - w0
    let st0   : Sha256State := { a := a0, b := b0, c := c0, d := d0, e := e0, f := f0, g := g0, h := h0 }
    let st2_target  : Sha256State := { a := T1_1  + T2_1,  b := a1,  c := a0, d := b0, e := c0 + T1_1,  f := e1,  g := e0, h := f0 }
    let st2_target' : Sha256State := { a := T1_1' + T2_1', b := a1', c := a0, d := b0, e := c0 + T1_1', f := e1', g := e0, h := f0 }
    -- Results: (1) S1/dW1 compatibility, (2) t** message expansion, (3) 2-round compression injectivity
    ((w1 ^^^ w1') = S1) ∧
    (p1 + sigma0 w1 + w0 = wt) ∧
    (p1' + sigma0 w1' + w0' = wt') ∧
    (sha256RoundFwd (sha256RoundFwd st0 w0  k0) w1  k1 = st2_target) ∧
    (sha256RoundFwd (sha256RoundFwd st0 w0' k0) w1' k1 = st2_target') := by
  dsimp only
  let V := wt - p1 - w0
  let w1 := sigma0_inv V
  have hsig_w1 : sigma0 w1 = V := sigma0_inv_right V
  have hxor_rev : (w1 + dW1) ^^^ w1 = S1 :=
    (xor_diff_pinning_iff w1 S1 dW1).mpr ⟨hvalid, hpin⟩
  have hxor : w1 ^^^ (w1 + dW1) = S1 := by
    rw [BitVec.xor_comm]; exact hxor_rev
  have hsig_diff : sigma0 (w1 + dW1) - V =
      sigma0 S1 - ((V &&& (sigma0 S1 &&& 0x7FFFFFFF#32)) <<< 1) := by
    have hsp := sparse_sigma0_mod_diff w1 (w1 + dW1)
    dsimp only at hsp
    rw [hsig_w1, hxor] at hsp
    exact hsp
  have hmsg1 : p1 + sigma0 w1 + w0 = wt := by
    rw [hsig_w1]; exact bv32_msg_v1 wt p1 w0
  have hmsg2 : p1' + sigma0 (w1 + dW1) + w0' = wt' := by
    change wt' - wt = (p1' - p1) + (w0' - w0) +
      (sigma0 S1 - ((V &&& (sigma0 S1 &&& 0x7FFFFFFF#32)) <<< 1)) at hdiff
    rw [← hsig_diff] at hdiff
    exact bv32_msg_v2 wt wt' p1 p1' w0 w0' V (sigma0 (w1 + dW1)) rfl hdiff
  have hr1 : sha256RoundFwd (sha256RoundFwd
      { a := a0, b := b0, c := c0, d := d0, e := e0, f := f0,
        g := T1_1 - Sigma1 (d0 + T1_0) - Ch (d0 + T1_0) e0 f0 - k1 - w1,
        h := T1_0 - Sigma1 e0 - Ch e0 f0
               (T1_1 - Sigma1 (d0 + T1_0) - Ch (d0 + T1_0) e0 f0 - k1 - w1) - k0 - w0 }
      w0 k0) w1 k1 =
      { a := T1_1 + (Sigma0 (T1_0 + (Sigma0 a0 + Maj a0 b0 c0)) +
                     Maj (T1_0 + (Sigma0 a0 + Maj a0 b0 c0)) a0 b0),
        b := T1_0 + (Sigma0 a0 + Maj a0 b0 c0), c := a0, d := b0,
        e := c0 + T1_1, f := d0 + T1_0, g := e0, h := f0 } := by
    simp only [sha256RoundFwd, bv32_t1_fwd_of_bwd]
  have hr2 : sha256RoundFwd (sha256RoundFwd
      { a := a0, b := b0, c := c0, d := d0, e := e0, f := f0,
        g := T1_1 - Sigma1 (d0 + T1_0) - Ch (d0 + T1_0) e0 f0 - k1 - w1,
        h := T1_0 - Sigma1 e0 - Ch e0 f0
               (T1_1 - Sigma1 (d0 + T1_0) - Ch (d0 + T1_0) e0 f0 - k1 - w1) - k0 - w0 }
      w0' k0) (w1 + dW1) k1 =
      { a := (T1_1 + (Sigma1 (d0 + (T1_0 + (w0' - w0))) - Sigma1 (d0 + T1_0)) +
               (Ch (d0 + (T1_0 + (w0' - w0))) e0 f0 - Ch (d0 + T1_0) e0 f0) + dW1) +
             (Sigma0 (T1_0 + (w0' - w0) + (Sigma0 a0 + Maj a0 b0 c0)) +
              Maj (T1_0 + (w0' - w0) + (Sigma0 a0 + Maj a0 b0 c0)) a0 b0),
        b := T1_0 + (w0' - w0) + (Sigma0 a0 + Maj a0 b0 c0), c := a0, d := b0,
        e := c0 + (T1_1 + (Sigma1 (d0 + (T1_0 + (w0' - w0))) - Sigma1 (d0 + T1_0)) +
               (Ch (d0 + (T1_0 + (w0' - w0))) e0 f0 - Ch (d0 + T1_0) e0 f0) + dW1),
        f := d0 + (T1_0 + (w0' - w0)), g := e0, h := f0 } := by
    simp only [sha256RoundFwd, bv32_t1_r0_p, bv32_t1_r1_p]
  exact ⟨hxor, hmsg1, hmsg2, hr1, hr2⟩

/-! #### Special Cases 3A (`ΔW_{k_L+1} = 0`), 3B (`ΔW_{k_L+1} = 2³¹`) and 3C (`ΔW_{k_L+1} = +2⁰`) -/

/-- **Corollary 3A (`ΔW_{k_L+1} = 0`, 0 Extra Constraints):** For `S₁ = dW₁ = 0`, the `XorDiffLaw` and
    carry-pinning conditions are identically `true`; `V` is completely free. -/
theorem corollary_3A_zero_pinning (u : BitVec 32) :
    nafXorValid 0#32 0#32 = true ∧ xorDiffPinning u 0#32 0#32 = true := by
  unfold nafXorValid xorDiffPinning; bv_decide

/-- **Corollary 3B (`ΔW_{k_L+1} = 2³¹`, 0 Pinning + 3 Parity Bits):** In an MSB difference, `σ₀⁻¹(V)`
    there are no pinning constraints; only `V ∧ 0x11002000` (3 bits) is read. -/
theorem corollary_3B_msb_pinning (u : BitVec 32) :
    nafXorValid 0x80000000#32 0x80000000#32 = true ∧
    xorDiffPinning u 0x80000000#32 0x80000000#32 = true ∧
    sigma0 0x80000000#32 = 0x11002000#32 := by
  refine ⟨by decide, ?_, by decide⟩
  unfold xorDiffPinning; bv_decide

/-- **Corollary 3C (`ΔW_{k_L+1} = +2⁰`, 1 Pinning + 2 Parity Bits):** For `S₁ = dW₁ = 1`,
    carry-pinning reduces to a single-bit parity `(σ₀⁻¹(V) ∧ 1) = 0`. -/
theorem corollary_3C_shr0_p0_pinning (u : BitVec 32) :
    nafXorValid 1#32 1#32 = true ∧
    (xorDiffPinning u 1#32 1#32 = true ↔ (u &&& 1#32 = 0#32)) ∧
    sigma0 1#32 = 0x02004000#32 := by
  refine ⟨by decide, ?_, by decide⟩
  unfold xorDiffPinning; bv_decide

/-! ### 5. Theorem 3.4 — Sharpness Bound (`j = k_L + 2` / `f_{k_L}` Absorption Break) -/

/-- **Theorem 3.4 (Sharpness Bound, `k_L = R - 17`):**
    The `f_{k_L}` register corresponding to step `j = k_L + 2` enters
    `Ch(e_{k_L+1}, e_{k_L}, f_{k_L})` with an active selector at round `k_L + 1` and alters the `ΔT₁` difference;
    therefore the state-absorbed `+2` round bound is sharp. -/
theorem sharpness_f_kL_breaks_absorption :
    let e1  : BitVec 32 := 0#32
    let e1' : BitVec 32 := 1#32
    let e0  : BitVec 32 := 0#32
    (Ch e1' e0 0#32 - Ch e1 e0 0#32) ≠ (Ch e1' e0 1#32 - Ch e1 e0 1#32) := by
  decide

end ShadowNAF