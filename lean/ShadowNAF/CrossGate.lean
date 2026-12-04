-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Core

namespace ShadowNAF

/-! ### 1. 1-Bit Signed-Difference Infrastructure and Basic Gates -/

/-- 1-bit signed difference: `neg ≡ (1,0) (-1)`, `zero ≡ (0,0)/(1,1) (0)`, `pos ≡ (0,1) (+1)`. -/
inductive Sign where
  | neg | zero | pos
  deriving DecidableEq, BEq, Repr

def allSigns : List Sign := [.neg, .zero, .pos]

def Sign.toInt : Sign → Int
  | .neg  => -1
  | .zero => 0
  | .pos  => 1

def Sign.isActive : Sign → Bool
  | .zero => false
  | _     => true

def Sign.pairs : Sign → List (Bool × Bool)
  | .zero => [(false, false), (true, true)]
  | .pos  => [(false, true)]
  | .neg  => [(true, false)]

def sdiff (x x' : Bool) : Sign :=
  match x, x' with
  | false, true  => .pos
  | true,  false => .neg
  | _,     _     => .zero

/-- Pure `Bool` equivalent (compatible with `bv_decide`). -/
def sameSdiff (a a' b b' : Bool) : Bool :=
  ((!(a ^^ a')) && (!(b ^^ b'))) || ((!(a ^^ b)) && (!(a' ^^ b')))

theorem sameSdiff_eq_true_iff (a a' b b' : Bool) :
    sameSdiff a a' b b' = true ↔ sdiff a a' = sdiff b b' := by
  revert a a' b b'; decide

def maj1 (x y z : Bool) : Bool := (x && y) ^^ (x && z) ^^ (y && z)
def ch1  (e f g : Bool) : Bool := (e && f) ^^ ((!e) && g)
def xor3 (a b c : Bool) : Bool := a ^^ b ^^ c
def faSum   (x y c : Bool) : Bool := x ^^ y ^^ c
def faCarry (x y c : Bool) : Bool := maj1 x y c

/-! ### 2. Signed Full Adder (33/243) and 6 Forbidden Zero-Carry Patterns -/

/-- Full adder over all 64 real bit-pairs preserves signed arithmetic. -/
theorem fa_signed_arith (x x' y y' c c' : Bool) :
    (sdiff x x').toInt + (sdiff y y').toInt + (sdiff c c').toInt =
      (sdiff (faSum x y c) (faSum x' y' c')).toInt +
      2 * (sdiff (faCarry x y c) (faCarry x' y' c')).toInt := by
  revert x x' y y' c c'; decide

/-- When all three inputs are active (`dx, dy, dc ≠ 0`) the carry difference can never be zero;
    this single law eliminates 6 zero-carry ghost patterns (`{+,+,-} → (+,0)` and symmetrics). -/
theorem fa_all_active_carry_nonzero (x x' y y' c c' : Bool)
    (hx : x ≠ x') (hy : y ≠ y') (hc : c ≠ c') :
    faCarry x y c ≠ faCarry x' y' c' := by
  revert x x' y y' c c'; decide

def faRealB (dx dy dc ds dco : Sign) : Bool :=
  (dx.pairs).any fun (x, x') =>
    (dy.pairs).any fun (y, y') =>
      (dc.pairs).any fun (c, c') =>
        sdiff (faSum x y c) (faSum x' y' c') == ds &&
        sdiff (faCarry x y c) (faCarry x' y' c') == dco

def faClosedFormB (dx dy dc ds dco : Sign) : Bool :=
  (dx.toInt + dy.toInt + dc.toInt == ds.toInt + 2 * dco.toInt) &&
  !(dx.isActive && dy.isActive && dc.isActive && dco == .zero)

/-- Over all `3⁵ = 243` states, signed-FA realizability is exactly equivalent to the arithmetic
    equation plus the 6 forbidden zero-carry exclusions (`39 - 6 = 33` valid states). -/
theorem fa_realizable_exact_33 :
    allSigns.all (fun dx => allSigns.all (fun dy => allSigns.all (fun dc =>
      allSigns.all (fun ds => allSigns.all (fun dco =>
        faRealB dx dy dc ds dco == faClosedFormB dx dy dc ds dco
      ))))) = true := by
  decide +kernel

/-! ### 3. Theorem M-Cross (2-Round and 3-Round Cross `Maj` Law) -/

/-- A `Maj` gate with one active input locks its output activity to the XOR parity of the two passive bits (`y ⊕ z`). -/
theorem maj_single_active_parity_lock (x x' y z : Bool) (hx : x ≠ x') :
    (maj1 x y z ≠ maj1 x' y z) ↔ (y ^^ z = true) := by
  revert x x' y z; decide

/-- **Theorem M-Cross (1-Bit):** When `A_{t-2}` and `A_{t+1}` are active and the intermediate
    `A_{t-1}, A_t` are passive, `Maj_t` and `Maj_{t+1}` read the same `A_{t-1} ⊕ A_t` parity
    and are therefore simultaneously active or passive. -/
theorem maj_cross_2round_bit (a0 a0' a1 a2 a3 a3' : Bool)
    (h0 : a0 ≠ a0') (h3 : a3 ≠ a3') :
    (maj1 a2 a1 a0 ≠ maj1 a2 a1 a0') ↔ (maj1 a3 a2 a1 ≠ maj1 a3' a2 a1) := by
  revert a0 a0' a1 a2 a3 a3'; decide

/-- **Theorem M-Cross (32-Bit Word Form — `ShadowNAF.Core.Maj`):**
    Under mask `M = ΔA₀ ∧ ¬ΔA₁ ∧ ¬ΔA₂ ∧ ΔA₃`, `ΔMaj_t` and `ΔMaj_{t+1}` are bitwise identical. -/
theorem maj_cross_2round_bv32 (a0 a0' a1 a1' a2 a2' a3 a3' : BitVec 32) :
    let mask := (a0 ^^^ a0') &&& (~~~(a1 ^^^ a1')) &&& (~~~(a2 ^^^ a2')) &&& (a3 ^^^ a3')
    ((Maj a2 a1 a0 ^^^ Maj a2' a1' a0') &&& mask) =
    ((Maj a3 a2 a1 ^^^ Maj a3' a2' a1') &&& mask) := by
  dsimp only; unfold Maj; bv_decide

def maj1RealB (dx dy dz dm : Sign) : Bool :=
  (dx.pairs).any fun (x, x') =>
    (dy.pairs).any fun (y, y') =>
      (dz.pairs).any fun (z, z') =>
        sdiff (maj1 x y z) (maj1 x' y' z') == dm

def maj2RealB (d0 d1 d2 d3 m0 m1 : Sign) : Bool :=
  (d0.pairs).any fun (a0, a0') =>
    (d1.pairs).any fun (a1, a1') =>
      (d2.pairs).any fun (a2, a2') =>
        (d3.pairs).any fun (a3, a3') =>
          sdiff (maj1 a2 a1 a0) (maj1 a2' a1' a0') == m0 &&
          sdiff (maj1 a3 a2 a1) (maj1 a3' a2' a1') == m1

def maj3RealB (d0 d1 d2 d3 d4 m0 m1 m2 : Sign) : Bool :=
  (d0.pairs).any fun (a0, a0') =>
    (d1.pairs).any fun (a1, a1') =>
      (d2.pairs).any fun (a2, a2') =>
        (d3.pairs).any fun (a3, a3') =>
          (d4.pairs).any fun (a4, a4') =>
            sdiff (maj1 a2 a1 a0) (maj1 a2' a1' a0') == m0 &&
            sdiff (maj1 a3 a2 a1) (maj1 a3' a2' a1') == m1 &&
            sdiff (maj1 a4 a3 a2) (maj1 a4' a3' a2') == m2

def maj2ClosedFormB (d0 d1 d2 d3 m0 m1 : Sign) : Bool :=
  maj1RealB d2 d1 d0 m0 &&
  maj1RealB d3 d2 d1 m1 &&
  !(d0 != .zero && d1 == .zero && d2 == .zero && d3 != .zero && m0.isActive != m1.isActive)

/-- **Theorem M-Cross Completeness (2-Round):** Of the 125 single-gate-permitted pairs, 117 are realizable;
    all 8 ghosts are completely eliminated by the `M-Cross` closed form. -/
theorem maj_2round_closed_form_exact :
    allSigns.all (fun d0 => allSigns.all (fun d1 => allSigns.all (fun d2 =>
      allSigns.all (fun d3 => allSigns.all (fun m0 => allSigns.all (fun m1 =>
        maj2RealB d0 d1 d2 d3 m0 m1 == maj2ClosedFormB d0 d1 d2 d3 m0 m1
      )))))) = true := by
  decide +kernel

/-- **Pure 3-Round `Maj` Completeness:** There is no pure 3-round `Maj` ghost that escapes
    the 2-round `M-Cross` filter over 3 consecutive rounds (`417 = 417`). -/
theorem maj_3round_2round_complete :
    allSigns.all (fun d0 => allSigns.all (fun d1 => allSigns.all (fun d2 =>
      allSigns.all (fun d3 => allSigns.all (fun d4 =>
        allSigns.all (fun m0 => allSigns.all (fun m1 => allSigns.all (fun m2 =>
          maj3RealB d0 d1 d2 d3 d4 m0 m1 m2 ==
            (maj2ClosedFormB d0 d1 d2 d3 m0 m1 && maj2ClosedFormB d1 d2 d3 d4 m1 m2)
        )))))))) = true := by
  decide +kernel

/-! ### 4. Theorem Ch-Cross & Theorem Ch-EqChain (3-Round Cross `Ch`, 484/484 Completeness) -/

/-- Round `t` (`Ch(v, f, g)`): forced bit value on the passive selector `v`. -/
def chForcedSel (df dg dch : Sign) : Option Bool :=
  if df != dg then
    if dch == df then some true
    else if dch == dg then some false
    else none
  else none

/-- Round `t+1` (`Ch(e₁, v, g)`): forced bit value on the passive 1-branch `v`. -/
def chForcedF (de1 dg dch : Sign) : Option Bool :=
  match de1 with
  | .zero => none
  | .pos  => match dch with
    | .pos  => some true
    | .neg  => some false
    | .zero => match dg with
      | .pos  => some false
      | .neg  => some true
      | .zero => none
  | .neg  => match dch with
    | .pos  => some false
    | .neg  => some true
    | .zero => match dg with
      | .pos  => some true
      | .neg  => some false
      | .zero => none

/-- Round `t+2` (`Ch(e₂, f, v)`): forced bit value on the passive 0-branch `v`. -/
def chForcedG (de2 df dch : Sign) : Option Bool :=
  match de2 with
  | .zero => none
  | .pos  => match dch with
    | .pos  => some false
    | .neg  => some true
    | .zero => match df with
      | .pos  => some true
      | .neg  => some false
      | .zero => none
  | .neg  => match dch with
    | .pos  => some true
    | .neg  => some false
    | .zero => match df with
      | .pos  => some false
      | .neg  => some true
      | .zero => none

def optCompat (a b : Option Bool) : Bool :=
  match a, b with
  | some x, some y => x == y
  | _, _           => true

theorem ch_forced_sel_sound (v f f' g g' b : Bool)
    (h : chForcedSel (sdiff f f') (sdiff g g') (sdiff (ch1 v f g) (ch1 v f' g')) = some b) :
    v = b := by
  revert v f f' g g' b; decide

theorem ch_forced_f_sound (e1 e1' v g g' b : Bool)
    (h : chForcedF (sdiff e1 e1') (sdiff g g') (sdiff (ch1 e1 v g) (ch1 e1' v g')) = some b) :
    v = b := by
  revert e1 e1' v g g' b; decide

theorem ch_forced_g_sound (e2 e2' f f' v b : Bool)
    (h : chForcedG (sdiff e2 e2') (sdiff f f') (sdiff (ch1 e2 f v) (ch1 e2' f' v)) = some b) :
    v = b := by
  revert e2 e2' f f' v b; decide

private theorem optCompat_of_eq {a b : Option Bool} {v : Bool}
    (ha : ∀ x, a = some x → v = x) (hb : ∀ y, b = some y → v = y) :
    optCompat a b = true := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      have hx := ha x rfl
      have hy := hb y rfl
      simp only [optCompat, ← hx, ← hy]
      cases v <;> rfl

/-- **Theorem Ch-Cross (3-Round Single-Value-Lock Consistency):**
    The unary locks on passive `E_t = v` at rounds `t, t+1, t+2` are pairwise compatible. -/
theorem ch_cross_3round_unary_sound (e0 e0' e1 e1' v e3 e3' e4 e4' : Bool) :
    let f0 := chForcedSel (sdiff e1 e1') (sdiff e0 e0') (sdiff (ch1 v e1 e0) (ch1 v e1' e0'))
    let f1 := chForcedF   (sdiff e3 e3') (sdiff e1 e1') (sdiff (ch1 e3 v e1) (ch1 e3' v e1'))
    let f2 := chForcedG   (sdiff e4 e4') (sdiff e3 e3') (sdiff (ch1 e4 e3 v) (ch1 e4' e3' v))
    optCompat f0 f1 = true ∧ optCompat f0 f2 = true ∧ optCompat f1 f2 = true := by
  dsimp only
  have h0 := fun b => ch_forced_sel_sound v e1 e1' e0 e0' b
  have h1 := fun b => ch_forced_f_sound e3 e3' v e1 e1' b
  have h2 := fun b => ch_forced_g_sound e4 e4' e3 e3' v b
  exact ⟨optCompat_of_eq h0 h1, optCompat_of_eq h0 h2, optCompat_of_eq h1 h2⟩

/-- **Theorem Ch-EqChain (16 Pure 3-Round Equality-Chain Ghosts):**
    When `d₀ ≠ d₁, d₁ ≠ 0, d₂ = d₃ = 0, d₄ ≠ 0` and `δCh_{t+2} = 0`, `v_t = v_{t+1}` is forced;
    hence `(δCh_t, δCh_{t+1}) ∈ {(d₁, d₁), (d₀, 0)}` is forbidden. -/
theorem ch_eq_chain_3round (e0 e0' e1 e1' v w e4 e4' : Bool)
    (hne01 : sdiff e0 e0' ≠ sdiff e1 e1')
    (hact1 : sdiff e1 e1' ≠ .zero)
    (hact4 : sdiff e4 e4' ≠ .zero)
    (hc2 : sdiff (ch1 e4 w v) (ch1 e4' w v) = .zero) :
    let d0 := sdiff e0 e0'
    let d1 := sdiff e1 e1'
    let c0 := sdiff (ch1 v e1 e0) (ch1 v e1' e0')
    let c1 := sdiff (ch1 w v e1) (ch1 w v e1')
    v = w ∧ ¬((c0 = d1 ∧ c1 = d1) ∨ (c0 = d0 ∧ c1 = .zero)) := by
  revert e0 e0' e1 e1' v w e4 e4'; decide

/-- **32-Bit Equality Bridge (`ShadowNAF.Core.Ch`):**
    Active selector + passive branches with zero output difference forces the two branches equal (`f = g`). -/
theorem ch_passive_branches_eq_bv32 (e e' f f' g g' : BitVec 32) :
    let mask := (e ^^^ e') &&& (~~~(f ^^^ f')) &&& (~~~(g ^^^ g')) &&&
                (~~~(Ch e f g ^^^ Ch e' f' g'))
    ((f ^^^ g) &&& mask) = 0#32 := by
  dsimp only; unfold Ch; bv_decide

/-- **Theorem Ch-EqChain (32-Bit `PAPPA` Word Form — `ShadowNAF.Core.Ch`):**
    Under mask `¬ΔE₀ ∧ ΔE₁ ∧ ¬ΔE₂ ∧ ¬ΔE₃ ∧ ΔE₄ ∧ ¬ΔCh_{t+2}`, `ΔCh_t ⊕ ΔCh_{t+1} = 1` is forced. -/
theorem ch_eq_chain_pappa_bv32 (e0 e0' e1 e1' e2 e2' e3 e3' e4 e4' : BitVec 32) :
    let mask := (~~~(e0 ^^^ e0')) &&& (e1 ^^^ e1') &&& (~~~(e2 ^^^ e2')) &&&
                (~~~(e3 ^^^ e3')) &&& (e4 ^^^ e4') &&&
                (~~~(Ch e4 e3 e2 ^^^ Ch e4' e3' e2'))
    (((Ch e2 e1 e0 ^^^ Ch e2' e1' e0') ^^^ (Ch e3 e2 e1 ^^^ Ch e3' e2' e1')) &&& mask) = mask := by
  dsimp only; unfold Ch; bv_decide

def ch2RealB (d0 d1 d2 d3 c0 c1 : Sign) : Bool :=
  (d0.pairs).any fun (e0, e0') =>
    (d1.pairs).any fun (e1, e1') =>
      (d2.pairs).any fun (e2, e2') =>
        (d3.pairs).any fun (e3, e3') =>
          sdiff (ch1 e2 e1 e0) (ch1 e2' e1' e0') == c0 &&
          sdiff (ch1 e3 e2 e1) (ch1 e3' e2' e1') == c1

def ch3RealB (d0 d1 d2 d3 d4 c0 c1 c2 : Sign) : Bool :=
  (d0.pairs).any fun (e0, e0') =>
    (d1.pairs).any fun (e1, e1') =>
      (d2.pairs).any fun (e2, e2') =>
        (d3.pairs).any fun (e3, e3') =>
          (d4.pairs).any fun (e4, e4') =>
            sdiff (ch1 e2 e1 e0) (ch1 e2' e1' e0') == c0 &&
            sdiff (ch1 e3 e2 e1) (ch1 e3' e2' e1') == c1 &&
            sdiff (ch1 e4 e3 e2) (ch1 e4' e3' e2') == c2

def ch3ClosedFormB (d0 d1 d2 d3 d4 c0 c1 c2 : Sign) : Bool :=
  ch2RealB d0 d1 d2 d3 c0 c1 &&
  ch2RealB d1 d2 d3 d4 c1 c2 &&
  (if d2 == .zero then
    let f0 := chForcedSel d1 d0 c0
    let f1 := chForcedF d3 d1 c1
    let f2 := chForcedG d4 d3 c2
    optCompat f0 f1 && optCompat f0 f2 && optCompat f1 f2
   else true) &&
  (if d0 != d1 && d1 != .zero && d2 == .zero && d3 == .zero && d4 != .zero && c2 == .zero then
    !((c0 == d1 && c1 == d1) || (c0 == d0 && c1 == .zero))
   else true)

/-- **3-Round `Ch` Completeness Theorem (`484 / 484`, 0 Escapes, 0 False Positives):**
    The 2-round cross `Ch` + 3-round single `v_t`-lock + `Ch-EqChain` completely characterizes
    realizability across all `3⁸ = 6561` three-round `Ch` configurations. -/
theorem ch_3round_closed_form_exact :
    allSigns.all (fun d0 => allSigns.all (fun d1 => allSigns.all (fun d2 =>
      allSigns.all (fun d3 => allSigns.all (fun d4 =>
        allSigns.all (fun c0 => allSigns.all (fun c1 => allSigns.all (fun c2 =>
          ch3RealB d0 d1 d2 d3 d4 c0 c1 c2 == ch3ClosedFormB d0 d1 d2 d3 d4 c0 c1 c2
        )))))))) = true := by
  decide +kernel

/-! ### 5. Law C1 (`Σ₀/Σ₁` Sign-Flip), Law C2 (Carry-Absorption) and Star Conflict -/

/-- **Law C1 (General `XOR3` Sign-Flip):** The sign of an active `Σ₀/Σ₁` output
    equals the bit parity of the first copy directly (`δz = -1 ↔ a ⊕ b ⊕ c = 1`). -/
theorem xor3_sign_flip_iff (a a' b b' c c' : Bool)
    (hact : xor3 a b c ≠ xor3 a' b' c') :
    (sdiff (xor3 a b c) (xor3 a' b' c') = .neg) ↔ (xor3 a b c = true) := by
  revert a a' b b' c c'; decide

/-- **Law C1 (1-Active, 2-Passive Parity Lock):** When `a` is active and `b, c` are passive,
    fixes the output sign to the `b ⊕ c` parity. -/
theorem xor3_one_active_passive_parity (a a' b c : Bool) (ha : a ≠ a') :
    (sdiff (xor3 a b c) (xor3 a' b c) = .neg) ↔ ((b ^^ c) = !a) := by
  revert a a' b c; decide

/-- **Law C2.1 (Opposite-Sign Cancellation):** When `δx = -δy ≠ 0` with passive `c`,
    both the sum difference and carry difference vanish; moreover the carry value `c` propagates unchanged to the next bit. -/
theorem fa_opposite_cancel_carry_preserve (x x' y y' c : Bool)
    (hx : x ≠ x') (hy : y ≠ y') (hopp : x ≠ y) :
    sdiff (faSum x y c) (faSum x' y' c) = .zero ∧
    sdiff (faCarry x y c) (faCarry x' y' c) = .zero ∧
    faCarry x y c = c := by
  revert x x' y y' c; decide

/-- **Law C2.2 (Passive-Passive Carry-Absorption Lock):** An incoming active carry is absorbed
    by passive inputs `vx, vy` with zero leakage if and only if `vx = vy`. -/
theorem carry_absorb_passive_iff (vx vy c c' : Bool) (hc : c ≠ c') :
    (sdiff (faCarry vx vy c) (faCarry vx vy c') = .zero) ↔ (vx = vy) := by
  revert vx vy c c'; decide

/-- When absorption occurs, the outgoing passive carry is also locked to the common value (`c_out = vx`). -/
theorem carry_absorb_passive_out (vx vy c c' : Bool) (hc : c ≠ c')
    (habsorb : sdiff (faCarry vx vy c) (faCarry vx vy c') = .zero) :
    vx = vy ∧ faCarry vx vy c = vx := by
  revert vx vy c c'; decide

/-- **Law C2.3 (Single-Active Zero-Carry Lock):** When `δx ≠ 0, δy = δc = 0`,
    zero carry leakage forces the passive input equal to the incoming carry (`vy = vc`). -/
theorem carry_no_leak_single_active_iff (x x' vy vc : Bool) (hx : x ≠ x') :
    (sdiff (faCarry x vy vc) (faCarry x' vy vc) = .zero) ↔ (vy = vc) := by
  revert x x' vy vc; decide

/-- **Law C2.3 (LSB Special Case, `c₀ = 0`):** At the lowest bit, if carry does not leak for a single active input,
    the passive counterpart's value must be strictly `false` (`0`). -/
theorem lsb_zero_carry_leak_iff (x x' vy : Bool) (hx : x ≠ x') :
    (sdiff (faCarry x vy false) (faCarry x' vy false) = .zero) ↔ (vy = false) := by
  revert x x' vy; decide

/-- **Combined `Σ₁ + Ch` Star Conflict:** When two passive `Ch` taps are locked to `true`,
    the `XOR3` output combined with the active 1st tap `(0,1)` can only be `+1`;
    opposite-sign (`-1`) carry-free cancellation is impossible over real bits. -/
theorem sigma_ch_star_conflict (v2 v3 f2 f2' g2 f3 f3' g3 : Bool)
    (hf2 : sdiff f2 f2' = .pos) (hf3 : sdiff f3 f3' = .pos)
    (hc2 : sdiff (ch1 v2 f2 g2) (ch1 v2 f2' g2) = .pos)
    (hc3 : sdiff (ch1 v3 f3 g3) (ch1 v3 f3' g3) = .pos) :
    sdiff (xor3 false v2 v3) (xor3 true v2 v3) = .pos := by
  have hg2 : sdiff g2 g2 = .zero := by cases g2 <;> rfl
  have hg3 : sdiff g3 g3 = .zero := by cases g3 <;> rfl
  have hv2 : v2 = true := ch_forced_sel_sound v2 f2 f2' g2 g2 true (by rw [hf2, hg2, hc2]; decide)
  have hv3 : v3 = true := ch_forced_sel_sound v3 f3 f3' g3 g3 true (by rw [hf3, hg3, hc3]; decide)
  subst hv2; subst hv3; rfl

/-! ### 6. Active-Affine Collapse Theorem (`GF(2)` Affine Subspace Closure: `u ⊕ v ⊕ w ∈ S`) -/

private theorem active3_to_bool {a a' b b' c c' : Bool}
    (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c') :
    ((a ^^ a') || (b ^^ b') || (c ^^ c')) = true := by
  rcases h with ha | hb | hc
  · cases a <;> cases a' <;> simp_all
  · cases b <;> cases b' <;> simp_all
  · cases c <;> cases c' <;> simp_all

/-- **Active-Affine Collapse (`Maj`, 32/33):** For all `Maj` sign transitions other than the fully passive `(0,0,0,0)`,
    the solution set is closed under `u ⊕ v ⊕ w` (a full `GF(2)`-affine subspace). -/
theorem active_affine_collapse_maj
    (x1 x1' y1 y1' z1 z1' x2 x2' y2 y2' z2 z2' x3 x3' y3 y3' z3 z3' : Bool)
    (hact : x1 ≠ x1' ∨ y1 ≠ y1' ∨ z1 ≠ z1')
    (hx12 : sdiff x1 x1' = sdiff x2 x2') (hx13 : sdiff x1 x1' = sdiff x3 x3')
    (hy12 : sdiff y1 y1' = sdiff y2 y2') (hy13 : sdiff y1 y1' = sdiff y3 y3')
    (hz12 : sdiff z1 z1' = sdiff z2 z2') (hz13 : sdiff z1 z1' = sdiff z3 z3')
    (hm12 : sdiff (maj1 x1 y1 z1) (maj1 x1' y1' z1') = sdiff (maj1 x2 y2 z2) (maj1 x2' y2' z2'))
    (hm13 : sdiff (maj1 x1 y1 z1) (maj1 x1' y1' z1') = sdiff (maj1 x3 y3 z3) (maj1 x3' y3' z3')) :
    let x4 := x1 ^^ x2 ^^ x3; let x4' := x1' ^^ x2' ^^ x3'
    let y4 := y1 ^^ y2 ^^ y3; let y4' := y1' ^^ y2' ^^ y3'
    let z4 := z1 ^^ z2 ^^ z3; let z4' := z1' ^^ z2' ^^ z3'
    maj1 x4 y4 z4 = (maj1 x1 y1 z1 ^^ maj1 x2 y2 z2 ^^ maj1 x3 y3 z3) ∧
    sdiff (maj1 x1 y1 z1) (maj1 x1' y1' z1') = sdiff (maj1 x4 y4 z4) (maj1 x4' y4' z4') := by
  dsimp only
  have hactb := active3_to_bool hact
  clear hact
  simp only [← sameSdiff_eq_true_iff] at hx12 hx13 hy12 hy13 hz12 hz13 hm12 hm13 ⊢
  simp only [sameSdiff, maj1] at hx12 hx13 hy12 hy13 hz12 hz13 hm12 hm13 ⊢
  bv_decide

/-- **Active-Affine Collapse (`Ch`, 44/45):** All `Ch` sign transitions other than the fully passive `(0,0,0,0)`
    form a full `GF(2)`-affine subspace. -/
theorem active_affine_collapse_ch
    (e1 e1' f1 f1' g1 g1' e2 e2' f2 f2' g2 g2' e3 e3' f3 f3' g3 g3' : Bool)
    (hact : e1 ≠ e1' ∨ f1 ≠ f1' ∨ g1 ≠ g1')
    (he12 : sdiff e1 e1' = sdiff e2 e2') (he13 : sdiff e1 e1' = sdiff e3 e3')
    (hf12 : sdiff f1 f1' = sdiff f2 f2') (hf13 : sdiff f1 f1' = sdiff f3 f3')
    (hg12 : sdiff g1 g1' = sdiff g2 g2') (hg13 : sdiff g1 g1' = sdiff g3 g3')
    (hc12 : sdiff (ch1 e1 f1 g1) (ch1 e1' f1' g1') = sdiff (ch1 e2 f2 g2) (ch1 e2' f2' g2'))
    (hc13 : sdiff (ch1 e1 f1 g1) (ch1 e1' f1' g1') = sdiff (ch1 e3 f3 g3) (ch1 e3' f3' g3')) :
    let e4 := e1 ^^ e2 ^^ e3; let e4' := e1' ^^ e2' ^^ e3'
    let f4 := f1 ^^ f2 ^^ f3; let f4' := f1' ^^ f2' ^^ f3'
    let g4 := g1 ^^ g2 ^^ g3; let g4' := g1' ^^ g2' ^^ g3'
    ch1 e4 f4 g4 = (ch1 e1 f1 g1 ^^ ch1 e2 f2 g2 ^^ ch1 e3 f3 g3) ∧
    sdiff (ch1 e1 f1 g1) (ch1 e1' f1' g1') = sdiff (ch1 e4 f4 g4) (ch1 e4' f4' g4') := by
  dsimp only
  have hactb := active3_to_bool hact
  clear hact
  simp only [← sameSdiff_eq_true_iff] at he12 he13 hf12 hf13 hg12 hg13 hc12 hc13 ⊢
  simp only [sameSdiff, ch1] at he12 he13 hf12 hf13 hg12 hg13 hc12 hc13 ⊢
  bv_decide

/-- **Affine Closure (`XOR3`, 33/33):** All (active and passive) sign transitions of the `Σ₀/Σ₁` gate
    unconditionally form a full `GF(2)`-affine subspace. -/
theorem affine_closure_xor3
    (a1 a1' b1 b1' c1 c1' a2 a2' b2 b2' c2 c2' a3 a3' b3 b3' c3 c3' : Bool)
    (ha12 : sdiff a1 a1' = sdiff a2 a2') (ha13 : sdiff a1 a1' = sdiff a3 a3')
    (hb12 : sdiff b1 b1' = sdiff b2 b2') (hb13 : sdiff b1 b1' = sdiff b3 b3')
    (hc12 : sdiff c1 c1' = sdiff c2 c2') (hc13 : sdiff c1 c1' = sdiff c3 c3')
    (hz12 : sdiff (xor3 a1 b1 c1) (xor3 a1' b1' c1') = sdiff (xor3 a2 b2 c2) (xor3 a2' b2' c2'))
    (hz13 : sdiff (xor3 a1 b1 c1) (xor3 a1' b1' c1') = sdiff (xor3 a3 b3 c3) (xor3 a3' b3' c3')) :
    let a4 := a1 ^^ a2 ^^ a3; let a4' := a1' ^^ a2' ^^ a3'
    let b4 := b1 ^^ b2 ^^ b3; let b4' := b1' ^^ b2' ^^ b3'
    let c4 := c1 ^^ c2 ^^ c3; let c4' := c1' ^^ c2' ^^ c3'
    xor3 a4 b4 c4 = (xor3 a1 b1 c1 ^^ xor3 a2 b2 c2 ^^ xor3 a3 b3 c3) ∧
    sdiff (xor3 a1 b1 c1) (xor3 a1' b1' c1') = sdiff (xor3 a4 b4 c4) (xor3 a4' b4' c4') := by
  dsimp only
  simp only [← sameSdiff_eq_true_iff] at ha12 ha13 hb12 hb13 hc12 hc13 hz12 hz13 ⊢
  simp only [sameSdiff, xor3] at ha12 ha13 hb12 hb13 hc12 hc13 hz12 hz13 ⊢
  bv_decide

/-- **Active-Affine Collapse (`FA`, 32/33):** All full-adder sign transitions (both `s` and `c_out`)
    other than the fully passive `(0,0,0,0,0)` form a full `GF(2)`-affine subspace. -/
theorem active_affine_collapse_fa
    (x1 x1' y1 y1' c1 c1' x2 x2' y2 y2' c2 c2' x3 x3' y3 y3' c3 c3' : Bool)
    (hact : x1 ≠ x1' ∨ y1 ≠ y1' ∨ c1 ≠ c1')
    (hx12 : sdiff x1 x1' = sdiff x2 x2') (hx13 : sdiff x1 x1' = sdiff x3 x3')
    (hy12 : sdiff y1 y1' = sdiff y2 y2') (hy13 : sdiff y1 y1' = sdiff y3 y3')
    (hc12 : sdiff c1 c1' = sdiff c2 c2') (hc13 : sdiff c1 c1' = sdiff c3 c3')
    (hs12 : sdiff (faSum x1 y1 c1) (faSum x1' y1' c1') = sdiff (faSum x2 y2 c2) (faSum x2' y2' c2'))
    (hs13 : sdiff (faSum x1 y1 c1) (faSum x1' y1' c1') = sdiff (faSum x3 y3 c3) (faSum x3' y3' c3'))
    (ho12 : sdiff (faCarry x1 y1 c1) (faCarry x1' y1' c1') = sdiff (faCarry x2 y2 c2) (faCarry x2' y2' c2'))
    (ho13 : sdiff (faCarry x1 y1 c1) (faCarry x1' y1' c1') = sdiff (faCarry x3 y3 c3) (faCarry x3' y3' c3')) :
    let x4 := x1 ^^ x2 ^^ x3; let x4' := x1' ^^ x2' ^^ x3'
    let y4 := y1 ^^ y2 ^^ y3; let y4' := y1' ^^ y2' ^^ y3'
    let c4 := c1 ^^ c2 ^^ c3; let c4' := c1' ^^ c2' ^^ c3'
    faSum x4 y4 c4 = (faSum x1 y1 c1 ^^ faSum x2 y2 c2 ^^ faSum x3 y3 c3) ∧
    faCarry x4 y4 c4 = (faCarry x1 y1 c1 ^^ faCarry x2 y2 c2 ^^ faCarry x3 y3 c3) ∧
    sdiff (faSum x1 y1 c1) (faSum x1' y1' c1') = sdiff (faSum x4 y4 c4) (faSum x4' y4' c4') ∧
    sdiff (faCarry x1 y1 c1) (faCarry x1' y1' c1') = sdiff (faCarry x4 y4 c4) (faCarry x4' y4' c4') := by
  dsimp only
  have hactb := active3_to_bool hact
  clear hact
  simp only [← sameSdiff_eq_true_iff] at hx12 hx13 hy12 hy13 hc12 hc13 hs12 hs13 ho12 ho13 ⊢
  simp only [sameSdiff, faSum, faCarry, maj1] at hx12 hx13 hy12 hy13 hc12 hc13 hs12 hs13 ho12 ho13 ⊢
  bv_decide

/-- **Boundary Counterexample (Passive `(0,0,0,0)` Non-Linearity):**
    Under the three passive solutions `u=(0,0,0), v=(1,0,0), w=(0,1,0)`, `u ⊕ v ⊕ w = (1,1,0)`
    breaks the `GF(2)`-affine closure for `Maj`, `Ch`, and `FA` carry. -/
theorem passive_non_affine_counterexample :
    maj1 true true false ≠ (maj1 false false false ^^ maj1 true false false ^^ maj1 false true false) ∧
    ch1  true true false ≠ (ch1  false false false ^^ ch1  true false false ^^ ch1  false true false) ∧
    faCarry true true false ≠ (faCarry false false false ^^ faCarry true false false ^^ faCarry false true false) := by
  decide

end ShadowNAF