-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.LowNAF

namespace ShadowNAF

/-! ### 1. Arbitrary `w`-Bit GF(2) Dot Product and Linear Equation Infrastructure -/

def parityAux {w : Nat} (v : BitVec w) : Nat → Bool
  | 0 => false
  | k + 1 => parityAux v k ^^ v.toNat.testBit k

def parityBV {w : Nat} (v : BitVec w) : Bool :=
  parityAux v w

/-- `w`-bit GF(2) dot product: `⟨a, x⟩ = ⊕_{i < w} (a_i ∧ x_i)`. -/
def gf2Dot {w : Nat} (a x : BitVec w) : Bool :=
  parityBV (a &&& x)

private theorem parityAux_zero {w : Nat} : ∀ k, parityAux (0#w) k = false
  | 0 => rfl
  | k + 1 => by
    simp [parityAux, parityAux_zero k]

private theorem parityAux_xor {w : Nat} (u v : BitVec w) :
    ∀ k, parityAux (u ^^^ v) k = (parityAux u k ^^ parityAux v k)
  | 0 => rfl
  | k + 1 => by
    simp only [parityAux, parityAux_xor u v k, BitVec.toNat_xor, Nat.testBit_xor]
    cases parityAux u k <;> cases parityAux v k <;>
    cases u.toNat.testBit k <;> cases v.toNat.testBit k <;> rfl

private theorem bv_and_xor_dist_left {w : Nat} (a b x : BitVec w) :
    (a ^^^ b) &&& x = (a &&& x) ^^^ (b &&& x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> cases x.toNat.testBit i <;> rfl

private theorem bv_and_xor_dist_right {w : Nat} (a x y : BitVec w) :
    a &&& (x ^^^ y) = (a &&& x) ^^^ (a &&& y) := by
  rw [BitVec.and_comm, bv_and_xor_dist_left, BitVec.and_comm, BitVec.and_comm y a]

theorem gf2Dot_zero_left {w : Nat} (x : BitVec w) : gf2Dot 0#w x = false := by
  have hz : (0#w &&& x) = 0#w := by
    apply BitVec.eq_of_toNat_eq; simp
  unfold gf2Dot parityBV
  rw [hz]
  exact parityAux_zero w

theorem gf2Dot_xor_left {w : Nat} (a b x : BitVec w) :
    gf2Dot (a ^^^ b) x = (gf2Dot a x ^^ gf2Dot b x) := by
  unfold gf2Dot parityBV
  rw [bv_and_xor_dist_left]
  exact parityAux_xor (a &&& x) (b &&& x) w

theorem gf2Dot_xor_right {w : Nat} (a x y : BitVec w) :
    gf2Dot a (x ^^^ y) = (gf2Dot a x ^^ gf2Dot a y) := by
  unfold gf2Dot parityBV
  rw [bv_and_xor_dist_right]
  exact parityAux_xor (a &&& x) (a &&& y) w

private theorem toNat_one_shl_gen {w j : Nat} (hj : j < w) :
    (1#w <<< j).toNat = 2 ^ j := by
  have h1 : 1 < 2 ^ w := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 0 < w)
  have hlt : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hlt]

private theorem parityAux_unit_bit {w j : Nat} (hj : j < w) (x : BitVec w) :
    ∀ k, parityAux ((1#w <<< j) &&& x) k = (decide (j < k) && x.toNat.testBit j)
  | 0 => by simp [parityAux]
  | k + 1 => by
    simp only [parityAux, parityAux_unit_bit hj x k, BitVec.toNat_and, Nat.testBit_and,
      toNat_one_shl_gen hj, Nat.testBit_two_pow]
    by_cases hjk : j = k
    · subst hjk
      have hnot : ¬ (j < j) := Nat.lt_irrefl j
      have hlt : j < j + 1 := Nat.lt_succ_self j
      simp [hnot, hlt]
    · have hne : j ≠ k := hjk
      have htb : decide (j = k) = false := decide_eq_false hne
      by_cases hlt : j < k
      · have hlt' : j < k + 1 := by omega
        simp [hlt, hlt', htb]
      · have hge : ¬ (j < k + 1) := by omega
        simp [hlt, hge, htb]

theorem gf2Dot_unit_left {w j : Nat} (hj : j < w) (x : BitVec w) :
    gf2Dot (1#w <<< j) x = x.toNat.testBit j := by
  unfold gf2Dot parityBV
  rw [parityAux_unit_bit hj x w]
  simp [hj]

theorem gf2Dot_unit_right {w j : Nat} (hj : j < w) (a : BitVec w) :
    gf2Dot a (1#w <<< j) = a.toNat.testBit j := by
  unfold gf2Dot
  rw [BitVec.and_comm]
  exact gf2Dot_unit_left hj a

/-! ### 2. Theorem 5.1 & 5.2 — GF(2)-Farkas Certificate (Conflict, Unit Propagation & XOR Cancellation) -/

/-- A single `w`-bit GF(2)-affine equation: `⟨mask, x⟩ = rhs`. -/
structure GF2Eq (w : Nat) where
  mask : BitVec w
  rhs  : Bool
  deriving DecidableEq, Repr

def GF2Eq.sat {w : Nat} (e : GF2Eq w) (x : BitVec w) : Prop :=
  gf2Dot e.mask x = e.rhs

def gf2EqXor {w : Nat} (e1 e2 : GF2Eq w) : GF2Eq w :=
  ⟨e1.mask ^^^ e2.mask, e1.rhs ^^ e2.rhs⟩

/-- With the most recently added entry at the head (`e :: rest`, identity `eid = rest.length`),
    the GF(2) XOR combination of equations under certificate bitmask `cert`. -/
def combineRev {w : Nat} : List (GF2Eq w) → Nat → GF2Eq w
  | [], _ => ⟨0#w, false⟩
  | e :: rest, cert =>
    let acc := combineRev rest cert
    if cert.testBit rest.length then gf2EqXor e acc else acc

/-- Satisfaction of all equations active (`testBit = true`) in certificate `cert` by `x`. -/
def certActiveSat {w : Nat} (x : BitVec w) : List (GF2Eq w) → Nat → Prop
  | [], _ => True
  | e :: rest, cert =>
    (cert.testBit rest.length = true → e.sat x) ∧ certActiveSat x rest cert

/-- **Farkas Composition Soundness:** If `x` satisfies every active equation in the certificate,
    it also satisfies their XOR combination. -/
theorem combineRev_sound {w : Nat} (x : BitVec w) (eqs : List (GF2Eq w)) (cert : Nat)
    (h : certActiveSat x eqs cert) :
    (combineRev eqs cert).sat x := by
  induction eqs with
  | nil => exact gf2Dot_zero_left x
  | cons e rest ih =>
    rcases h with ⟨he, hrest⟩
    have hacc := ih hrest
    simp only [combineRev]
    cases hb : cert.testBit rest.length
    · simpa using hacc
    · simp only [↓reduceIte, GF2Eq.sat, gf2EqXor, gf2Dot_xor_left]
      rw [he hb, hacc]

/-- **Theorem 5.1 (GF(2)-Farkas Conflict Clause Soundness):**
    If `combineRev eqs cert = ⟨0, true⟩`, then no `x : BitVec w` satisfies
    all active equations in the certificate simultaneously (0 false positives). -/
theorem farkas_conflict_sound {w : Nat} (eqs : List (GF2Eq w)) (cert : Nat)
    (hconf : combineRev eqs cert = ⟨0#w, true⟩) :
    ∀ x : BitVec w, ¬ certActiveSat x eqs cert := by
  intro x hsat
  have h := combineRev_sound x eqs cert hsat
  rw [hconf] at h
  unfold GF2Eq.sat at h
  rw [gf2Dot_zero_left] at h
  cases h

/-- **Theorem 5.2 (GF(2)-Farkas Unit Propagation & IPASIR-UP Justification Soundness):**
    If `combineRev eqs cert = ⟨2^j, c⟩`, the active equations in the certificate
    unconditionally force the assignment `x_j = c`. -/
theorem farkas_unit_prop_sound {w j : Nat} (hj : j < w)
    (eqs : List (GF2Eq w)) (cert : Nat) (c : Bool)
    (hunit : combineRev eqs cert = ⟨1#w <<< j, c⟩) :
    ∀ x : BitVec w, certActiveSat x eqs cert → x.toNat.testBit j = c := by
  intro x hsat
  have h := combineRev_sound x eqs cert hsat
  rw [hunit] at h
  unfold GF2Eq.sat at h
  rw [gf2Dot_unit_left hj] at h
  exact h

/-- **Theorem 5.1b (XOR Certificate Linearity — Shared Pivot Cancellation):**
    When two derived rows are XOR-ed, the exact Farkas certificate of the new row is `u ⊕ v`;
    the identities of pivots common to both rows cancel automatically. -/
private theorem bv_xor_swap12 {w : Nat} (e a b : BitVec w) :
    e ^^^ (a ^^^ b) = a ^^^ (e ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases e.toNat.testBit i <;> cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> rfl

private theorem bv_xor_pair_cancel {w : Nat} (e a b : BitVec w) :
    a ^^^ b = (e ^^^ a) ^^^ (e ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases e.toNat.testBit i <;> cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> rfl

theorem combineRev_xor {w : Nat} (eqs : List (GF2Eq w)) (u v : Nat) :
    combineRev eqs (u ^^^ v) = gf2EqXor (combineRev eqs u) (combineRev eqs v) := by
  induction eqs with
  | nil =>
    simp only [combineRev, gf2EqXor, BitVec.xor_self, Bool.xor_self]
  | cons e rest ih =>
    simp only [combineRev, Nat.testBit_xor, ih]
    cases hu : u.testBit rest.length <;> cases hv : v.testBit rest.length
    · simp [gf2EqXor]
    · simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true, gf2EqXor]
      congr 1
      · exact bv_xor_swap12 _ _ _
      · cases e.rhs <;> cases (combineRev rest u).rhs <;> cases (combineRev rest v).rhs <;> rfl
    · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.false_eq_true, gf2EqXor]
      congr 1
      · rw [BitVec.xor_assoc]
      · cases e.rhs <;> cases (combineRev rest u).rhs <;> cases (combineRev rest v).rhs <;> rfl
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, gf2EqXor]
      congr 1
      · exact bv_xor_pair_cancel _ _ _
      · cases e.rhs <;> cases (combineRev rest u).rhs <;> cases (combineRev rest v).rhs <;> rfl

/-- **4-Bit XOR vs. OR Cancellation Witness:** In the system `e₀: x₃⊕x₂=0`, `e₁: x₃⊕x₁=0`, `e₂: x₃⊕x₁=1`,
    with `u = 0b011`, `v = 0b101`, the combination `u ⊕ v = 0b110` eliminates the shared `e₀` pivot
    and proves the `(0, true)` contradiction with 2 equations. -/
theorem farkas_xor_cancels_shared_pivot_witness :
    let e0 : GF2Eq 4 := ⟨0b1100#4, false⟩
    let e1 : GF2Eq 4 := ⟨0b1010#4, false⟩
    let e2 : GF2Eq 4 := ⟨0b1010#4, true⟩
    let eqs := [e2, e1, e0] -- eid: e0=0, e1=1, e2=2
    let u := 0b011          -- e0 ^ e1
    let v := 0b101          -- e0 ^ e2
    combineRev eqs (u ^^^ v) = ⟨0#4, true⟩ ∧
    (u ^^^ v) = 0b110 ∧ (u ||| v) = 0b111 ∧ (u ^^^ v).testBit 0 = false := by
  decide

/-! ### 3. Theorem 5.3 — Level-Sorted MSB Basis (Soundness, Arbitrary-`w` Completeness & O(Δ) Backtracking) -/

def msbAux {w : Nat} (v : BitVec w) : Nat → Nat
  | 0 => 0
  | k + 1 => if v.toNat.testBit k then k else msbAux v k

def msbBV {w : Nat} (v : BitVec w) : Nat := msbAux v w

private theorem msbAux_spec {w : Nat} (v : BitVec w) :
    ∀ m, (∀ i < m, v.toNat.testBit i = false) ∨
         (msbAux v m < m ∧ v.toNat.testBit (msbAux v m) = true)
  | 0 => Or.inl (fun _ hi => by omega)
  | k + 1 => by
    cases hk : v.toNat.testBit k
    · rcases msbAux_spec v k with hzero | ⟨hlt, ht⟩
      · left; intro i hi
        by_cases hik : i = k
        · subst hik; exact hk
        · exact hzero i (by omega)
      · right
        simp only [msbAux, hk, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, ht⟩
    · right
      simp only [msbAux, hk, ↓reduceIte]
      exact ⟨by omega, trivial⟩

private theorem msbAux_above_false {w : Nat} (v : BitVec w) :
    ∀ m i, msbAux v m < i → i < m → v.toNat.testBit i = false
  | 0, _, _, h2 => by omega
  | k + 1, i, h1, h2 => by
    cases hk : v.toNat.testBit k
    · simp only [msbAux, hk, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hik : i = k
      · subst hik; exact hk
      · exact msbAux_above_false v k i h1 (by omega)
    · simp only [msbAux, hk, ↓reduceIte] at h1
      omega

private theorem bv_eq_zero_of_all_testBit_false {w : Nat} {v : BitVec w}
    (h : ∀ i < w, v.toNat.testBit i = false) : v = 0#w := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq; intro i
  have hz : (0#w).toNat.testBit i = false := by simp
  rw [hz]
  by_cases hi : i < w
  · exact h i hi
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)))

theorem msbBV_spec {w : Nat} {v : BitVec w} (hv : v ≠ 0#w) :
    msbBV v < w ∧ v.toNat.testBit (msbBV v) = true ∧
    ∀ i, msbBV v < i → i < w → v.toNat.testBit i = false := by
  rcases msbAux_spec v w with hzero | ⟨hlt, ht⟩
  · exact absurd (bv_eq_zero_of_all_testBit_false hzero) hv
  · exact ⟨hlt, ht, fun i h1 h2 => msbAux_above_false v w i h1 h2⟩

private theorem msbBV_xor_lt {w : Nat} {a b : BitVec w}
    (ha : a ≠ 0#w) (hb : b ≠ 0#w) (hsame : msbBV a = msbBV b)
    (hne : a ^^^ b ≠ 0#w) :
    msbBV (a ^^^ b) < msbBV a := by
  have ⟨_, hat, haa⟩ := msbBV_spec ha
  have ⟨_, hbt, hba⟩ := msbBV_spec hb
  have ⟨hxl, hxt, _⟩ := msbBV_spec hne
  by_cases hlt : msbBV (a ^^^ b) < msbBV a
  · exact hlt
  · exfalso
    by_cases heq : msbBV (a ^^^ b) = msbBV a
    · rw [heq, BitVec.toNat_xor, Nat.testBit_xor, hat, hsame, hbt] at hxt
      cases hxt
    · have hgt : msbBV a < msbBV (a ^^^ b) := by omega
      have hfa := haa (msbBV (a ^^^ b)) hgt hxl
      have hfb := hba (msbBV (a ^^^ b)) (by omega) hxl
      rw [BitVec.toNat_xor, Nat.testBit_xor, hfa, hfb] at hxt
      cases hxt

structure PivotRow (w : Nat) where
  piv  : Nat
  eq   : GF2Eq w
  cert : Nat
  lvl  : Nat
  deriving DecidableEq, Repr

structure IncBasis (w : Nat) where
  eqs    : List (GF2Eq w × Nat)
  pivots : List (PivotRow w)
  deriving DecidableEq, Repr

def IncBasis.empty (w : Nat) : IncBasis w := ⟨[], []⟩

def findPivot {w : Nat} (piv : Nat) : List (PivotRow w) → Option (PivotRow w)
  | [] => none
  | p :: rest => if p.piv == piv then some p else findPivot piv rest

private theorem findPivot_mem_and_piv {w : Nat} {piv : Nat} {pivs : List (PivotRow w)} {p : PivotRow w}
    (h : findPivot piv pivs = some p) : p ∈ pivs ∧ p.piv = piv := by
  induction pivs with
  | nil => simp [findPivot] at h
  | cons q rest ih =>
    simp only [findPivot] at h
    by_cases hq : q.piv = piv
    · simp only [hq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨List.mem_cons_self, hq⟩
    · have hbeq : (q.piv == piv) = false := beq_false_of_ne hq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

private theorem findPivot_none_forall {w : Nat} {piv : Nat} {pivs : List (PivotRow w)}
    (h : findPivot piv pivs = none) : ∀ p ∈ pivs, p.piv ≠ piv := by
  induction pivs with
  | nil => intro _ hm; cases hm
  | cons q rest ih =>
    simp only [findPivot] at h
    by_cases hq : q.piv = piv
    · simp [hq] at h
    · have hbeq : (q.piv == piv) = false := beq_false_of_ne hq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact hq
      · exact ih h p hrest

def PivotsDistinct {w : Nat} : List (PivotRow w) → Prop
  | [] => True
  | p :: rest => (∀ q ∈ rest, q.piv ≠ p.piv) ∧ PivotsDistinct rest

private theorem findPivot_eq_some_of_mem {w : Nat} {pivs : List (PivotRow w)}
    (hd : PivotsDistinct pivs) {p : PivotRow w} (hm : p ∈ pivs) :
    findPivot p.piv pivs = some p := by
  induction pivs with
  | nil => cases hm
  | cons q rest ih =>
    rcases hd with ⟨hq, hrest⟩
    rcases List.mem_cons.mp hm with rfl | hr
    · simp [findPivot]
    · have hne : q.piv ≠ p.piv := fun heq => hq p hr heq.symm
      have hbeq : (q.piv == p.piv) = false := beq_false_of_ne hne
      simp only [findPivot, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest hr

def reduceAux {w : Nat} (pivs : List (PivotRow w)) :
    Nat → GF2Eq w → Nat → GF2Eq w × Nat
  | 0, eq, cert => (eq, cert)
  | fuel + 1, eq, cert =>
    if eq.mask == 0#w then (eq, cert)
    else
      match findPivot (msbBV eq.mask) pivs with
      | none => (eq, cert)
      | some p =>
        reduceAux pivs fuel (gf2EqXor eq p.eq) (cert ^^^ p.cert)

def reduceRow {w : Nat} (pivs : List (PivotRow w)) (eq : GF2Eq w) (cert : Nat) : GF2Eq w × Nat :=
  reduceAux pivs w eq cert

inductive StepRes (w : Nat) where
  | ok (st : IncBasis w)
  | conflict (st : IncBasis w) (cert : Nat)
  deriving DecidableEq, Repr

/-- Single forward-elimination step (no back-reduction): never touches existing pivots. -/
def incInsert {w : Nat} (st : IncBasis w) (e : GF2Eq w) (lvl : Nat) : StepRes w :=
  let eid := st.eqs.length
  let eqs' := (e, lvl) :: st.eqs
  let (resEq, resCert) := reduceRow st.pivots e (2 ^ eid)
  if resEq.mask == 0#w then
    if resEq.rhs then StepRes.conflict ⟨eqs', st.pivots⟩ resCert
    else StepRes.ok ⟨eqs', st.pivots⟩
  else
    let pNew : PivotRow w := ⟨msbBV resEq.mask, resEq, resCert, lvl⟩
    StepRes.ok ⟨eqs', pNew :: st.pivots⟩

/-- Level-sorted `O(Δ)` backtracking: drops all prefix entries with `lvl > d`. -/
def dropWhileLvl {α : Type} (getLvl : α → Nat) (d : Nat) : List α → List α
  | [] => []
  | a :: rest => if getLvl a > d then dropWhileLvl getLvl d rest else a :: rest

def incBacktrack {w : Nat} (st : IncBasis w) (d : Nat) : IncBasis w :=
  ⟨dropWhileLvl Prod.snd d st.eqs, dropWhileLvl PivotRow.lvl d st.pivots⟩

/-! #### Backtracking Restoration Proof (Theorem 5.3c) -/

def AllLeLvl {w : Nat} (d : Nat) (st : IncBasis w) : Prop :=
  (∀ x ∈ st.eqs, x.2 ≤ d) ∧ (∀ p ∈ st.pivots, p.lvl ≤ d)

private theorem dropWhileLvl_eq_self {α : Type} (getLvl : α → Nat) (d : Nat) (l : List α)
    (h : ∀ a ∈ l, getLvl a ≤ d) : dropWhileLvl getLvl d l = l := by
  cases l with
  | nil => rfl
  | cons a rest =>
    have ha : getLvl a ≤ d := h a List.mem_cons_self
    have hnot : ¬ (getLvl a > d) := by omega
    simp [dropWhileLvl, hnot]

def runInsertList {w : Nat} (st : IncBasis w) : List (GF2Eq w × Nat) → IncBasis w
  | [] => st
  | (e, lvl) :: rest =>
    match incInsert st e lvl with
    | StepRes.ok st' => runInsertList st' rest
    | StepRes.conflict st' _ => runInsertList st' rest

private theorem incInsert_backtrack_step {w : Nat} (st : IncBasis w) (e : GF2Eq w)
    (d lvl : Nat) (hgt : d < lvl) :
    match incInsert st e lvl with
    | StepRes.ok st' => incBacktrack st' d = incBacktrack st d
    | StepRes.conflict st' _ => incBacktrack st' d = incBacktrack st d := by
  unfold incInsert
  dsimp only
  let res := reduceRow st.pivots e (2 ^ st.eqs.length)
  change match (if res.1.mask == 0#w then
    if res.1.rhs then StepRes.conflict ⟨(e, lvl) :: st.eqs, st.pivots⟩ res.2
    else StepRes.ok ⟨(e, lvl) :: st.eqs, st.pivots⟩
  else StepRes.ok ⟨(e, lvl) :: st.eqs, ⟨msbBV res.1.mask, res.1, res.2, lvl⟩ :: st.pivots⟩) with
    | StepRes.ok st' => incBacktrack st' d = incBacktrack st d
    | StepRes.conflict st' _ => incBacktrack st' d = incBacktrack st d
  cases h1 : (res.1.mask == 0#w)
  · simp only [Bool.false_eq_true, ↓reduceIte, incBacktrack, dropWhileLvl, hgt]
  · cases h2 : res.1.rhs
    · simp only [Bool.false_eq_true, ↓reduceIte, incBacktrack, dropWhileLvl, hgt]
    · simp only [↓reduceIte, incBacktrack, dropWhileLvl, hgt]

/-- **Theorem 5.3c (Exact Backtracking with Zero Re-Elimination):**
    After adding arbitrarily many equations at level `lvl > d` to a basis whose level is `≤ d`,
    calling `incBacktrack st' d` restores the basis to the original `st` **bit-for-bit identically**. -/
theorem incBasis_backtrack_exact {w : Nat} (st : IncBasis w) (d : Nat)
    (hle : AllLeLvl d st) (adds : List (GF2Eq w × Nat))
    (hgt : ∀ x ∈ adds, d < x.2) :
    incBacktrack (runInsertList st adds) d = st := by
  have hbase : incBacktrack st d = st := by
    cases st with
    | mk eqs pivs =>
      simp only [incBacktrack,
        dropWhileLvl_eq_self Prod.snd d eqs hle.1,
        dropWhileLvl_eq_self PivotRow.lvl d pivs hle.2]
  suffices hinv : ∀ s l, (∀ x ∈ l, d < x.2) → incBacktrack (runInsertList s l) d = incBacktrack s d by
    exact (hinv st adds hgt).trans hbase
  intro s l
  induction l generalizing s with
  | nil => intro _; rfl
  | cons hd rest ih =>
    intro hdom
    rcases hd with ⟨e, lvl⟩
    have hlvl : d < lvl := hdom (e, lvl) List.mem_cons_self
    have hrest : ∀ x ∈ rest, d < x.2 := fun x hx => hdom x (List.mem_cons_of_mem _ hx)
    have hstep := incInsert_backtrack_step s e d lvl hlvl
    unfold runInsertList
    cases hres : incInsert s e lvl with
    | ok s' =>
      rw [hres] at hstep
      exact (ih s' hrest).trans hstep
    | conflict s' c =>
      rw [hres] at hstep
      exact (ih s' hrest).trans hstep

/-! #### Invariants, Conflict Soundness (5.3b) and Arbitrary-`w` Conflict Completeness (5.3d) -/

def CertBounded (n cert : Nat) : Prop :=
  ∀ i, n ≤ i → cert.testBit i = false

private theorem certBounded_pow2 {n k : Nat} (hk : k < n) : CertBounded n (2 ^ k) := by
  intro i hi
  have hne : k ≠ i := by omega
  rw [Nat.testBit_two_pow]; simp [hne]

private theorem certBounded_xor {n u v : Nat}
    (hu : CertBounded n u) (hv : CertBounded n v) : CertBounded n (u ^^^ v) := by
  intro i hi
  rw [Nat.testBit_xor, hu i hi, hv i hi]; rfl

private theorem certBounded_mono {n m cert : Nat} (hnm : n ≤ m)
    (hb : CertBounded n cert) : CertBounded m cert :=
  fun i hi => hb i (by omega)

private theorem combineRev_zero_of_bounded {w : Nat} (eqs : List (GF2Eq w)) (k : Nat)
    (hk : eqs.length ≤ k) : combineRev eqs (2 ^ k) = ⟨0#w, false⟩ := by
  induction eqs with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.length_cons] at hk
    have hne : k ≠ rest.length := by omega
    have htb : (2 ^ k).testBit rest.length = false := by rw [Nat.testBit_two_pow]; simp [hne]
    simp only [combineRev, htb, Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

private theorem combineRev_cons_of_bounded {w : Nat} (e : GF2Eq w) (rest : List (GF2Eq w))
    (cert : Nat) (hb : CertBounded rest.length cert) :
    combineRev (e :: rest) cert = combineRev rest cert := by
  have htb : cert.testBit rest.length = false := hb rest.length (Nat.le_refl _)
  simp [combineRev, htb]

private theorem combineRev_head_pow2 {w : Nat} (e : GF2Eq w) (rest : List (GF2Eq w)) :
    combineRev (e :: rest) (2 ^ rest.length) = e := by
  have htb : (2 ^ rest.length).testBit rest.length = true := by rw [Nat.testBit_two_pow]; simp
  simp only [combineRev, htb, ↓reduceIte, combineRev_zero_of_bounded rest rest.length (Nat.le_refl _),
    gf2EqXor, BitVec.xor_zero, Bool.xor_false]

def BasisInv {w : Nat} (st : IncBasis w) : Prop :=
  let eqList := st.eqs.map Prod.fst
  PivotsDistinct st.pivots ∧
  (∀ p ∈ st.pivots,
    p.eq.mask ≠ 0#w ∧
    p.piv = msbBV p.eq.mask ∧
    CertBounded eqList.length p.cert ∧
    p.eq = combineRev eqList p.cert) ∧
  (∀ x : BitVec w, (∀ p ∈ st.pivots, p.eq.sat x) → (∀ e ∈ eqList, e.sat x))

theorem basisInv_empty (w : Nat) : BasisInv (IncBasis.empty w) := by
  unfold BasisInv IncBasis.empty
  refine ⟨trivial, ?_, ?_⟩
  · intro _ hm; cases hm
  · intro _ _ _ hm; cases hm

private theorem reduceAux_cert_and_sat {w : Nat}
    (eqList : List (GF2Eq w)) (pivs : List (PivotRow w))
    (hpivs : ∀ p ∈ pivs, CertBounded eqList.length p.cert ∧ p.eq = combineRev eqList p.cert) :
    ∀ fuel (eq : GF2Eq w) (cert : Nat),
      CertBounded eqList.length cert →
      eq = combineRev eqList cert →
      let res := reduceAux pivs fuel eq cert
      CertBounded eqList.length res.2 ∧
      res.1 = combineRev eqList res.2 ∧
      (∀ x : BitVec w, (∀ p ∈ pivs, p.eq.sat x) → (res.1.sat x ↔ eq.sat x))
  | 0, eq, cert, hb, heq => ⟨hb, heq, fun _ _ => Iff.rfl⟩
  | fuel + 1, eq, cert, hb, heq => by
    by_cases hz : eq.mask = 0#w
    · have hred : reduceAux pivs (fuel + 1) eq cert = (eq, cert) := by
        simp [reduceAux, hz]
      dsimp only; rw [hred]
      exact ⟨hb, heq, fun _ _ => Iff.rfl⟩
    · have hbeq : (eq.mask == 0#w) = false := beq_false_of_ne hz
      cases hfp : findPivot (msbBV eq.mask) pivs with
      | none =>
        have hred : reduceAux pivs (fuel + 1) eq cert = (eq, cert) := by
          simp [reduceAux, hbeq, hfp]
        dsimp only; rw [hred]
        exact ⟨hb, heq, fun _ _ => Iff.rfl⟩
      | some p =>
        have hred : reduceAux pivs (fuel + 1) eq cert =
            reduceAux pivs fuel (gf2EqXor eq p.eq) (cert ^^^ p.cert) := by
          simp [reduceAux, hbeq, hfp]
        dsimp only; rw [hred]
        have ⟨hpmem, _⟩ := findPivot_mem_and_piv hfp
        have ⟨hpb, hpeq⟩ := hpivs p hpmem
        have hb' := certBounded_xor hb hpb
        have heq' : gf2EqXor eq p.eq = combineRev eqList (cert ^^^ p.cert) := by
          rw [combineRev_xor, ← heq, ← hpeq]
        have ⟨h1, h2, h3⟩ := reduceAux_cert_and_sat eqList pivs hpivs fuel _ _ hb' heq'
        refine ⟨h1, h2, fun x hx => (h3 x hx).trans ?_⟩
        have hpx : gf2Dot p.eq.mask x = p.eq.rhs := hx p hpmem
        unfold GF2Eq.sat gf2EqXor
        dsimp only
        rw [gf2Dot_xor_left, hpx]
        cases gf2Dot eq.mask x <;> cases eq.rhs <;> cases p.eq.rhs <;> decide

private theorem reduceAux_done {w : Nat} (pivs : List (PivotRow w))
    (hpivs : ∀ p ∈ pivs, p.eq.mask ≠ 0#w ∧ p.piv = msbBV p.eq.mask) :
    ∀ fuel (eq : GF2Eq w) (cert : Nat),
      (eq.mask ≠ 0#w → msbBV eq.mask < fuel) →
      let res := reduceAux pivs fuel eq cert
      res.1.mask = 0#w ∨ findPivot (msbBV res.1.mask) pivs = none
  | 0, eq, _, hlt => by
    by_cases hz : eq.mask = 0#w
    · exact Or.inl hz
    · exfalso; have := hlt hz; omega
  | fuel + 1, eq, cert, hlt => by
    by_cases hz : eq.mask = 0#w
    · have hred : reduceAux pivs (fuel + 1) eq cert = (eq, cert) := by
        simp [reduceAux, hz]
      dsimp only; rw [hred]; exact Or.inl hz
    · have hbeq : (eq.mask == 0#w) = false := beq_false_of_ne hz
      cases hfp : findPivot (msbBV eq.mask) pivs with
      | none =>
        have hred : reduceAux pivs (fuel + 1) eq cert = (eq, cert) := by
          simp [reduceAux, hbeq, hfp]
        dsimp only; rw [hred]; exact Or.inr hfp
      | some p =>
        have hred : reduceAux pivs (fuel + 1) eq cert =
            reduceAux pivs fuel (gf2EqXor eq p.eq) (cert ^^^ p.cert) := by
          simp [reduceAux, hbeq, hfp]
        dsimp only; rw [hred]
        have ⟨hpmem, hppiv⟩ := findPivot_mem_and_piv hfp
        have ⟨hpne, hpmsb⟩ := hpivs p hpmem
        apply reduceAux_done pivs hpivs fuel (gf2EqXor eq p.eq) (cert ^^^ p.cert)
        intro hne'
        simp only [gf2EqXor] at hne' ⊢
        have hlt_step := msbBV_xor_lt hz hpne (hppiv.symm.trans hpmsb) hne'
        have hlt_cur := hlt hz
        omega

/-- **Theorem 5.3a & 5.3b (Incremental Step Invariant and Conflict Soundness):**
    Every `incInsert` step preserves `BasisInv`; when it returns `conflict cert`,
    `combineRev eqList' cert = ⟨0, true⟩` is guaranteed (0 false positives). -/
theorem incInsert_preserves_inv {w : Nat} (st : IncBasis w) (e : GF2Eq w) (lvl : Nat)
    (hinv : BasisInv st) :
    match incInsert st e lvl with
    | StepRes.ok st' => BasisInv st'
    | StepRes.conflict st' cert => combineRev (st'.eqs.map Prod.fst) cert = ⟨0#w, true⟩ := by
  rcases hinv with ⟨hdist, hpivs, hsat⟩
  let eqList := st.eqs.map Prod.fst
  let eqList' := e :: eqList
  have hlen : eqList.length = st.eqs.length := List.length_map _
  have hpivs' : ∀ p ∈ st.pivots,
      CertBounded eqList'.length p.cert ∧ p.eq = combineRev eqList' p.cert := by
    intro p hp
    have ⟨_, _, hpb, hpeq⟩ := hpivs p hp
    refine ⟨certBounded_mono (by simp [eqList', hlen]) hpb, ?_⟩
    rw [combineRev_cons_of_bounded e eqList p.cert hpb]
    exact hpeq
  have heb : CertBounded eqList'.length (2 ^ st.eqs.length) :=
    certBounded_pow2 (by simp [eqList', hlen])
  have heeq : e = combineRev eqList' (2 ^ st.eqs.length) := by
    rw [← hlen]; exact (combineRev_head_pow2 e eqList).symm
  have ⟨hres_b, hres_eq, hres_sat⟩ :=
    reduceAux_cert_and_sat eqList' st.pivots hpivs' w e (2 ^ st.eqs.length) heb heeq
  have hres_done :=
    reduceAux_done st.pivots (fun p hp => ⟨(hpivs p hp).1, (hpivs p hp).2.1⟩)
      w e (2 ^ st.eqs.length) (fun hne => (msbBV_spec hne).1)
  unfold incInsert reduceRow
  dsimp only
  let res := reduceAux st.pivots w e (2 ^ st.eqs.length)
  change match (if res.1.mask == 0#w then
    if res.1.rhs then StepRes.conflict ⟨(e, lvl) :: st.eqs, st.pivots⟩ res.2
    else StepRes.ok ⟨(e, lvl) :: st.eqs, st.pivots⟩
  else StepRes.ok ⟨(e, lvl) :: st.eqs, ⟨msbBV res.1.mask, res.1, res.2, lvl⟩ :: st.pivots⟩) with
    | StepRes.ok st' => BasisInv st'
    | StepRes.conflict st' cert => combineRev (st'.eqs.map Prod.fst) cert = ⟨0#w, true⟩
  by_cases hz : res.1.mask = 0#w
  · have hbeq : (res.1.mask == 0#w) = true := beq_iff_eq.mpr hz
    simp only [hbeq, ↓reduceIte]
    cases hrhs : res.1.rhs
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hdist, ?_, ?_⟩
      · intro p hp
        have ⟨h1, h2, _, _⟩ := hpivs p hp
        have ⟨h3, h4⟩ := hpivs' p hp
        exact ⟨h1, h2, h3, h4⟩
      · intro x hx e' he'
        rcases List.mem_cons.mp he' with rfl | hrest
        · have hiff := hres_sat x hx
          apply hiff.mp
          unfold GF2Eq.sat
          rw [hz, hrhs, gf2Dot_zero_left]
        · exact hsat x hx e' hrest
    · simp only [↓reduceIte]
      change combineRev eqList' res.2 = ⟨0#w, true⟩
      rw [← hres_eq]
      cases hres1 : res.1 with
      | mk m r =>
        rw [hres1] at hz hrhs
        subst hz; subst hrhs; rfl
  · have hbeq : (res.1.mask == 0#w) = false := beq_false_of_ne hz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hnone : findPivot (msbBV res.1.mask) st.pivots = none := by
      rcases hres_done with h0 | hn
      · exact absurd h0 hz
      · exact hn
    have hdist' : PivotsDistinct (⟨msbBV res.1.mask, res.1, res.2, lvl⟩ :: st.pivots) :=
      ⟨findPivot_none_forall hnone, hdist⟩
    refine ⟨hdist', ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact ⟨hz, rfl, hres_b, hres_eq⟩
      · have ⟨h1, h2, _, _⟩ := hpivs p hrest
        have ⟨h3, h4⟩ := hpivs' p hrest
        exact ⟨h1, h2, h3, h4⟩
    · intro x hx e' he'
      have hx_new : res.1.sat x := hx _ List.mem_cons_self
      have hx_old : ∀ p ∈ st.pivots, p.eq.sat x :=
        fun p hp => hx p (List.mem_cons_of_mem _ hp)
      rcases List.mem_cons.mp he' with rfl | hrest
      · exact (hres_sat x hx_old).mp hx_new
      · exact hsat x hx_old e' hrest

/-! #### Back-Substitution Solution and Arbitrary-`w` Conflict Completeness (Theorem 5.3d) -/

def buildSolAux {w : Nat} (pivs : List (PivotRow w)) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 =>
    let prev := buildSolAux pivs k
    match findPivot k pivs with
    | none => prev
    | some p =>
      if gf2Dot p.eq.mask prev != p.eq.rhs then prev ^^^ (1#w <<< k) else prev

def buildSol {w : Nat} (pivs : List (PivotRow w)) : BitVec w :=
  buildSolAux pivs w

private theorem buildSolAux_sat {w : Nat} (pivs : List (PivotRow w))
    (hd : PivotsDistinct pivs)
    (hpivs : ∀ p ∈ pivs, p.eq.mask ≠ 0#w ∧ p.piv = msbBV p.eq.mask) :
    ∀ m, m ≤ w → ∀ p ∈ pivs, p.piv < m → p.eq.sat (buildSolAux pivs m)
  | 0, _, _, _, hlt => by omega
  | k + 1, hm, p, hpmem, hplt => by
    have hklt : k < w := by omega
    have ih := buildSolAux_sat pivs hd hpivs k (by omega)
    simp only [buildSolAux]
    by_cases hlt : p.piv < k
    · have hprev := ih p hpmem hlt
      have ⟨hpne, hpmsb⟩ := hpivs p hpmem
      have htb_false : p.eq.mask.toNat.testBit k = false :=
        (msbBV_spec hpne).2.2 k (by omega) hklt
      cases hfp : findPivot k pivs with
      | none => exact hprev
      | some q =>
        dsimp only
        split
        · unfold GF2Eq.sat at hprev ⊢
          rw [gf2Dot_xor_right, gf2Dot_unit_right hklt, htb_false, Bool.xor_false]
          exact hprev
        · exact hprev
    · have heq : p.piv = k := by omega
      have hfp : findPivot k pivs = some p := by
        rw [← heq]; exact findPivot_eq_some_of_mem hd hpmem
      rw [hfp]
      dsimp only
      have ⟨hpne, hpmsb⟩ := hpivs p hpmem
      have htb_true : p.eq.mask.toNat.testBit k = true := by
        rw [← heq, hpmsb]; exact (msbBV_spec hpne).2.1
      unfold GF2Eq.sat
      cases hcur : gf2Dot p.eq.mask (buildSolAux pivs k) <;> cases hr : p.eq.rhs
      · simp [hcur]
      · simp only [Bool.bne_true, Bool.not_false, ↓reduceIte]
        rw [gf2Dot_xor_right, gf2Dot_unit_right hklt, hcur, htb_true]; rfl
      · simp only [Bool.bne_false, ↓reduceIte]
        rw [gf2Dot_xor_right, gf2Dot_unit_right hklt, hcur, htb_true]; rfl
      · simp [hcur]

/-- **Theorem 5.3d (Arbitrary-`w` 100% Conflict Completeness of Forward-Elimination MSB Basis):**
    for every `st : IncBasis w` satisfying `BasisInv st` (built without producing any conflict),
    `buildSol st.pivots` satisfies all original equations. Therefore, forward elimination
    catches every conflict in an inconsistent GF(2) system (**zero leaks**). -/
theorem incBasis_conflict_complete {w : Nat} (st : IncBasis w) (hinv : BasisInv st) :
    let x := buildSol st.pivots
    ∀ e ∈ st.eqs.map Prod.fst, e.sat x := by
  rcases hinv with ⟨hdist, hpivs, hsat⟩
  apply hsat (buildSol st.pivots)
  intro p hpmem
  have ⟨hpne, hpmsb, _, _⟩ := hpivs p hpmem
  have hlt : p.piv < w := by rw [hpmsb]; exact (msbBV_spec hpne).1
  exact buildSolAux_sat st.pivots hdist
    (fun q hq => ⟨(hpivs q hq).1, (hpivs q hq).2.1⟩) w (Nat.le_refl w) p hpmem hlt

/-! ### 4. Theorem 5.4 — `A4Inverse` 32×32 RREF Row Mask & Fixed Conflict Weight (`18`) -/

/-- Bit mask of output row `i` for GF(2)-linear `f : BitVec 32 → BitVec 32`. -/
def rowMask32Aux (f : BitVec 32 → BitVec 32) (i : Nat) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 => rowMask32Aux f i k ^^^ (if (f (1#32 <<< k)).toNat.testBit i then 1#32 <<< k else 0#32)

def rowMask32 (f : BitVec 32 → BitVec 32) (i : Nat) : BitVec 32 :=
  rowMask32Aux f i 32

private theorem rowMask32Aux_testBit (f : BitVec 32 → BitVec 32) (i : Nat) :
    ∀ k, k ≤ 32 → ∀ j,
      (rowMask32Aux f i k).toNat.testBit j =
        (decide (j < k) && (f (1#32 <<< j)).toNat.testBit i)
  | 0, _, j => by simp [rowMask32Aux]
  | k + 1, hk, j => by
    have ih := rowMask32Aux_testBit f i k (by omega) j
    have hk32 : k < 32 := by omega
    simp only [rowMask32Aux, BitVec.toNat_xor, Nat.testBit_xor, ih]
    by_cases hjk : j = k
    · subst hjk
      have hnot : ¬ (j < j) := Nat.lt_irrefl j
      have hlt : j < j + 1 := Nat.lt_succ_self j
      cases hf : (f (1#32 <<< j)).toNat.testBit i
      · simp [hnot, hlt]
      · simp [hnot, hlt, toNat_one_shl_gen hk32]
    · have hterm : (if (f (1#32 <<< k)).toNat.testBit i = true then 1#32 <<< k else 0#32).toNat.testBit j = false := by
        cases (f (1#32 <<< k)).toNat.testBit i
        · simp
        · have hne : k ≠ j := fun h => hjk h.symm
          simp only [↓reduceIte]
          rw [toNat_one_shl_gen hk32, Nat.testBit_two_pow]; simp [hne]
      rw [hterm, Bool.xor_false]
      by_cases hlt : j < k
      · have hlt' : j < k + 1 := by omega
        simp [hlt, hlt']
      · have hge : ¬ (j < k + 1) := by omega
        simp [hlt, hge]

private theorem gf2_bool_false_of_basis (g : BitVec 32 → Bool)
    (hxor : ∀ a b, g (a ^^^ b) = (g a ^^ g b))
    (hbasis : ∀ j : Fin 32, g (1#32 <<< j.val) = false)
    (x : BitVec 32) : g x = false := by
  have hid := lin32_eq_id_of_basis (fun u => u ^^^ (if g u then 1#32 else 0#32))
    (fun a b => by
      rw [hxor]
      cases g a <;> cases g b <;> simp <;> bv_decide)
    (fun j => by rw [hbasis j]; simp) x
  cases hgx : g x
  · rfl
  · rw [hgx] at hid; simp only [↓reduceIte] at hid
    exfalso
    have hcontra : ∀ u : BitVec 32, u ^^^ 1#32 ≠ u := by bv_decide
    exact hcontra x hid

/-- For any GF(2)-linear `f : BitVec 32 → BitVec 32`,
    the identity `⟨rowMask32 f i, x⟩ = f(x)_i` holds. -/
theorem gf2Dot_rowMask32 (f : BitVec 32 → BitVec 32)
    (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (i : Nat) (x : BitVec 32) :
    gf2Dot (rowMask32 f i) x = (f x).toNat.testBit i := by
  have hzero := gf2_bool_false_of_basis
    (fun u => gf2Dot (rowMask32 f i) u ^^ (f u).toNat.testBit i)
    (fun a b => by
      rw [gf2Dot_xor_right, hf, BitVec.toNat_xor, Nat.testBit_xor]
      cases gf2Dot (rowMask32 f i) a <;> cases gf2Dot (rowMask32 f i) b <;>
      cases (f a).toNat.testBit i <;> cases (f b).toNat.testBit i <;> rfl)
    (fun j => by
      rw [gf2Dot_unit_right j.isLt, rowMask32, rowMask32Aux_testBit f i 32 (Nat.le_refl 32) j.val]
      simp [j.isLt]) x
  cases h1 : gf2Dot (rowMask32 f i) x <;> cases h2 : (f x).toNat.testBit i <;> simp_all

/-- **Theorem 5.4 (General `A4Inverse` Farkas Propagation Identity):**
    For an invertible GF(2)-linear pair `(f, g)` with `g (f x) = x`, given `y = f(x)`,
    input bit `x_j` equals the parity of exactly the subset `rowMask32 g j` of output bits. -/
theorem a4_inv_row_farkas_exact
    (f g : BitVec 32 → BitVec 32)
    (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hgf : ∀ x, g (f x) = x) (j : Nat) (x : BitVec 32) :
    gf2Dot (rowMask32 g j) (f x) = x.toNat.testBit j := by
  rw [gf2Dot_rowMask32 g hg j (f x), hgf x]

/-- Exact Farkas propagation theorems for SHA-256's four linear operators (`Σ₀, Σ₁, σ₀, σ₁`). -/
theorem sha256_a4_farkas_exact (j : Nat) (x : BitVec 32) :
    gf2Dot (rowMask32 Sigma0_inv j) (Sigma0 x) = x.toNat.testBit j ∧
    gf2Dot (rowMask32 Sigma1_inv j) (Sigma1 x) = x.toNat.testBit j ∧
    gf2Dot (rowMask32 sigma0_inv j) (sigma0 x) = x.toNat.testBit j ∧
    gf2Dot (rowMask32 sigma1_inv j) (sigma1 x) = x.toNat.testBit j :=
  ⟨a4_inv_row_farkas_exact Sigma0 Sigma0_inv Sigma0_inv_xor Sigma0_inv_left j x,
   a4_inv_row_farkas_exact Sigma1 Sigma1_inv Sigma1_inv_xor Sigma1_inv_left j x,
   a4_inv_row_farkas_exact sigma0 sigma0_inv (applyCols32_xor sigma0InvCols) sigma0_inv_left j x,
   a4_inv_row_farkas_exact sigma1 sigma1_inv (applyCols32_xor sigma1InvCols) sigma1_inv_left j x⟩

/-- **Theorem 5.4b (`Σ₀⁻¹` and `Σ₁⁻¹` Fixed Conflict Weight = `17 + 1 = 18`):**
    All 32 rows of both circulant inverse matrices have weight exactly `17`; hence
    the minimal Farkas clause for a `32y + 1 wrong x_j` conflict is exactly `18` literals per bit. -/
theorem sha256_Sigma_inv_row_weight_17 :
    (∀ j : Fin 32, popcount32 (rowMask32 Sigma0_inv j.val) = 17) ∧
    (∀ j : Fin 32, popcount32 (rowMask32 Sigma1_inv j.val) = 17) := by
  decide +kernel

end ShadowNAF