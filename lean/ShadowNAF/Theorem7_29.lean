-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF.Ladder

namespace ShadowNAF

/-! ### 1. Theorem 7 — Secondary Extinction Rigidity (General `w`-bit & SHA-256) -/

/-- **Theorem 7 (General Form):** For every GF(2)-linear `f` and carry-free `(x, S)`,
    `ΔQ(x, S) ≡ C(S) (mod 2^(v₂(f(S)) + 1))`. -/
theorem theorem7_general {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (x S : BitVec w) (hcf : x &&& S = 0#w) (hfS : f S ≠ 0#w) :
    (deltaQ f x S).toNat % 2 ^ (v2 (f S).toNat + 1) =
    (Cval f S).toNat % 2 ^ (v2 (f S).toNat + 1) := by
  let lam := v2 (f S).toNat
  have hlw : lam + 1 ≤ w := v2_toNat_lt hfS
  have h2T_mod : (2#w * (f x &&& f S)).toNat % 2 ^ (lam + 1) = 0 := by
    rw [toNat_two_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hlw)]
    apply Nat.mod_eq_zero_of_dvd
    rw [Nat.pow_succ']
    exact Nat.mul_dvd_mul_left 2 (lemma10a_data_cut f x S hfS)
  have hsub := bv_sub_add_mod_eq (Cval f S) (2#w * (f x &&& f S)) hlw
  rw [← theorem10_carry_free f hf x S hcf, Nat.add_mod, h2T_mod, Nat.add_zero, Nat.mod_mod] at hsub
  exact hsub

private theorem rot7_18_rigidity_cond :
    ∀ p : Fin 7,
      rot7_18 (1#32 <<< p.val) ≠ 0#32 ∧
      v2Aux 32 (rot7_18 (1#32 <<< p.val)).toNat = p.val + 14 := by
  decide

private theorem sigma0_rigidity_cond :
    ∀ p : Fin 3,
      sigma0 (1#32 <<< p.val) ≠ 0#32 ∧
      v2Aux 32 (sigma0 (1#32 <<< p.val)).toNat = p.val + 14 := by
  decide

/-- **Theorem 7 (`ROTR 7 ⊕ ROTR 18`):** 15-bit secondary rigidity for `p ∈ {0..6}` (`mod 2^(p+15)`). -/
theorem theorem7_rot7_18 (p : Fin 7) (x : BitVec 32)
    (hcf : x &&& (1#32 <<< p.val) = 0#32) :
    (deltaQ rot7_18 x (1#32 <<< p.val)).toNat % 2 ^ (p.val + 15) =
    (Cval rot7_18 (1#32 <<< p.val)).toNat % 2 ^ (p.val + 15) := by
  have ⟨hfS, hv⟩ := rot7_18_rigidity_cond p
  rw [v2Aux32_eq_v2 hfS] at hv
  have h := theorem7_general rot7_18 rot7_18_xor x (1#32 <<< p.val) hcf hfS
  rw [hv] at h
  exact h

/-- **Theorem 7 (Full SHA-256 `σ₀`):** 15-bit secondary rigidity for `p ∈ {0, 1, 2}` (`SHR 3 = 0`). -/
theorem theorem7_sigma0_low_p (p : Fin 3) (x : BitVec 32)
    (hcf : x &&& (1#32 <<< p.val) = 0#32) :
    (deltaQ sigma0 x (1#32 <<< p.val)).toNat % 2 ^ (p.val + 15) =
    (Cval sigma0 (1#32 <<< p.val)).toNat % 2 ^ (p.val + 15) := by
  have ⟨hfS, hv⟩ := sigma0_rigidity_cond p
  rw [v2Aux32_eq_v2 hfS] at hv
  have h := theorem7_general sigma0 sigma0_xor x (1#32 <<< p.val) hcf hfS
  rw [hv] at h
  exact h

/-- Concrete results for SHA-256 `σ₀`: for all even `x`, `ΔQ(x, 1) ≡ 16385 (mod 32768)`;
    for all `x` with `bit_1(x) = 0`, `ΔQ(x, 2) ≡ 32770 (mod 65536)`. -/
theorem theorem7_sigma0_p0 (x : BitVec 32) (hcf : x &&& 1#32 = 0#32) :
    (deltaQ sigma0 x 1#32).toNat % 32768 = 16385 := by
  have h : (deltaQ sigma0 x 1#32).toNat % 32768 = (Cval sigma0 1#32).toNat % 32768 := by
    simpa using theorem7_sigma0_low_p ⟨0, by decide⟩ x (by simpa using hcf)
  have hc : (Cval sigma0 1#32).toNat % 32768 = 16385 := by decide
  exact h.trans hc

theorem theorem7_sigma0_p1 (x : BitVec 32) (hcf : x &&& 2#32 = 0#32) :
    (deltaQ sigma0 x 2#32).toNat % 65536 = 32770 := by
  have h : (deltaQ sigma0 x 2#32).toNat % 65536 = (Cval sigma0 2#32).toNat % 65536 := by
    simpa using theorem7_sigma0_low_p ⟨1, by decide⟩ x (by simpa using hcf)
  have hc : (Cval sigma0 2#32).toNat % 65536 = 32770 := by decide
  exact h.trans hc

/-! ### 2. MSB Projection (`dropMSB`) and Distinct-Count Infrastructure -/

/-- Lower `(w - 1)` bit projection `π(x) = x mod 2^(w - 1)` (drops the MSB). -/
def dropMSB {w : Nat} (x : BitVec w) : BitVec (w - 1) :=
  BitVec.ofNat (w - 1) x.toNat

theorem dropMSB_toNat {w : Nat} (x : BitVec w) :
    (dropMSB x).toNat = x.toNat % 2 ^ (w - 1) := by
  simp [dropMSB]

theorem dropMSB_xor {w : Nat} (a b : BitVec w) :
    dropMSB (a ^^^ b) = dropMSB a ^^^ dropMSB b := by
  apply BitVec.eq_of_toNat_eq
  rw [dropMSB_toNat, BitVec.toNat_xor, BitVec.toNat_xor, dropMSB_toNat, dropMSB_toNat,
    Nat.xor_mod_two_pow]

theorem dropMSB_and {w : Nat} (a b : BitVec w) :
    dropMSB (a &&& b) = dropMSB a &&& dropMSB b := by
  apply BitVec.eq_of_toNat_eq
  rw [dropMSB_toNat, BitVec.toNat_and, BitVec.toNat_and, dropMSB_toNat, dropMSB_toNat,
    Nat.and_mod_two_pow]

theorem dropMSB_add {w : Nat} (hw : 1 ≤ w) (a b : BitVec w) :
    dropMSB (a + b) = dropMSB a + dropMSB b := by
  apply BitVec.eq_of_toNat_eq
  rw [dropMSB_toNat, BitVec.toNat_add, BitVec.toNat_add, dropMSB_toNat, dropMSB_toNat]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.add_mod]

theorem bv_two_mul_eq_iff {w : Nat} (hw : 1 ≤ w) (a b : BitVec w) :
    2#w * a = 2#w * b ↔ dropMSB a = dropMSB b := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ m => simp [Nat.pow_succ']
  constructor
  · intro h
    have hnat : (2#w * a).toNat = (2#w * b).toNat := congrArg BitVec.toNat h
    rw [toNat_two_mul, toNat_two_mul, hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hnat
    apply BitVec.eq_of_toNat_eq
    rw [dropMSB_toNat, dropMSB_toNat]
    omega
  · intro h
    have hnat : (dropMSB a).toNat = (dropMSB b).toNat := congrArg BitVec.toNat h
    rw [dropMSB_toNat, dropMSB_toNat] at hnat
    apply BitVec.eq_of_toNat_eq
    rw [toNat_two_mul, toNat_two_mul, hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hnat]

theorem bv_sub_left_inj {w : Nat} (c u v : BitVec w) :
    c - u = c - v ↔ u = v := by
  constructor
  · intro h
    have h1 : (c - u) + u + v = (c - v) + u + v := by rw [h]
    rw [BitVec.sub_add_cancel] at h1
    have h2 : (c - v) + u + v = c + u := by
      rw [BitVec.add_assoc, BitVec.add_comm u v, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [h2] at h1
    calc
      u = (c + u) - c := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
      _ = (c + v) - c := by rw [← h1]
      _ = v := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · intro h; rw [h]

theorem bv_two_mul_add {w : Nat} (a b : BitVec w) :
    2#w * (a + b) = 2#w * a + 2#w * b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_two_mul, BitVec.toNat_add, BitVec.toNat_add, toNat_two_mul, toNat_two_mul]
  calc
    (2 * ((a.toNat + b.toNat) % 2 ^ w)) % 2 ^ w
        = (2 % 2 ^ w * ((a.toNat + b.toNat) % 2 ^ w % 2 ^ w)) % 2 ^ w := by
            rw [Nat.mul_mod]
    _ = (2 % 2 ^ w * ((a.toNat + b.toNat) % 2 ^ w)) % 2 ^ w := by rw [Nat.mod_mod]
    _ = (2 * (a.toNat + b.toNat)) % 2 ^ w := (Nat.mul_mod _ _ _).symm
    _ = (2 * a.toNat + 2 * b.toNat) % 2 ^ w := by rw [Nat.mul_add]
    _ = ((2 * a.toNat) % 2 ^ w + (2 * b.toNat) % 2 ^ w) % 2 ^ w := Nat.add_mod _ _ _

/-- List helper that removes duplicate elements (for cardinality comparisons). -/
def distinctList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ distinctList l then distinctList l else a :: distinctList l

theorem mem_distinctList {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ distinctList l ↔ x ∈ l := by
  induction l with
  | nil => simp [distinctList]
  | cons a l ih =>
    simp only [distinctList]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact ih.mp h
        · exact hx
    · simp [ih]

theorem distinctList_map_le {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (xs : List α) (g : α → β) (h : α → γ)
    (himp : ∀ x y, g x = g y → h x = h y) :
    (distinctList (xs.map h)).length ≤ (distinctList (xs.map g)).length := by
  induction xs with
  | nil => simp [distinctList]
  | cons a l ih =>
    simp only [List.map_cons, distinctList]
    split
    · split
      · exact ih
      · simp; omega
    · rename_i hnot
      have hnotg : g a ∉ distinctList (l.map g) := by
        intro hmem
        have hmem' : g a ∈ l.map g := (mem_distinctList _ _).mp hmem
        rw [List.mem_map] at hmem'
        obtain ⟨b, hb, hgb⟩ := hmem'
        have hhb : h b = h a := himp b a hgb
        have hmemh : h a ∈ l.map h := List.mem_map.mpr ⟨b, hb, hhb⟩
        exact hnot ((mem_distinctList _ _).mpr hmemh)
      split
      · rename_i hmem; exact absurd hmem hnotg
      · simp; omega

theorem distinctList_map_eq {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (xs : List α) (g : α → β) (h : α → γ)
    (hiff : ∀ x y, g x = g y ↔ h x = h y) :
    (distinctList (xs.map h)).length = (distinctList (xs.map g)).length :=
  Nat.le_antisymm
    (distinctList_map_le xs g h (fun x y hxy => (hiff x y).mp hxy))
    (distinctList_map_le xs h g (fun x y hxy => (hiff x y).mpr hxy))

/-! ### 3. Lemma 14a (Revised) — `ΔQ` Value Count = MSB-Projected `|π(T(S))|` -/

/-- **Lemma 14a (Revised — Equivalence):** For carry-free `x, y`,
    `ΔQ(x, S) = ΔQ(y, S) (mod 2^w) ↔ π(f(x) ∧ f(S)) = π(f(y) ∧ f(S))`. -/
theorem lemma14a_eq_iff {w : Nat} (hw : 1 ≤ w)
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (x y S : BitVec w) (hx : x &&& S = 0#w) (hy : y &&& S = 0#w) :
    deltaQ f x S = deltaQ f y S ↔
    dropMSB (f x &&& f S) = dropMSB (f y &&& f S) := by
  rw [theorem10_carry_free f hf x S hx, theorem10_carry_free f hf y S hy,
    bv_sub_left_inj, bv_two_mul_eq_iff hw]

/-- **Lemma 14a (Revised — Cardinality):** Over any carry-free set `xs`,
    `#{ΔQ(x, S) mod 2^w} = #{π(f(x) ∧ f(S))}`. -/
theorem lemma14a_distinct_eq {w : Nat} (hw : 1 ≤ w)
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (S : BitVec w) (xs : List (BitVec w)) (hxs : ∀ x ∈ xs, x &&& S = 0#w) :
    (distinctList (xs.map (fun x => deltaQ f x S))).length =
    (distinctList (xs.map (fun x => dropMSB (f x &&& f S)))).length := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    have ha : a &&& S = 0#w := hxs a (by simp)
    have hl : ∀ x ∈ l, x &&& S = 0#w := fun x hx => hxs x (by simp [hx])
    have hprev := ih hl
    simp only [List.map_cons, distinctList]
    have hmem_iff :
        deltaQ f a S ∈ distinctList (l.map (fun x => deltaQ f x S)) ↔
        dropMSB (f a &&& f S) ∈ distinctList (l.map (fun x => dropMSB (f x &&& f S))) := by
      rw [mem_distinctList, mem_distinctList, List.mem_map, List.mem_map]
      constructor
      · rintro ⟨b, hb, hbeq⟩
        exact ⟨b, hb, (lemma14a_eq_iff hw f hf b a S (hl b hb) ha).mp hbeq⟩
      · rintro ⟨b, hb, hbeq⟩
        exact ⟨b, hb, (lemma14a_eq_iff hw f hf b a S (hl b hb) ha).mpr hbeq⟩
    split
    · rename_i h1
      split
      · exact hprev
      · rename_i h2; exact absurd (hmem_iff.mp h1) h2
    · rename_i h1
      split
      · rename_i h2; exact absurd (hmem_iff.mpr h2) h1
      · simp [hprev]

/-! ### 4. Theorem 29 (Revised) — Hybrid `Δ_{⊕→+} Q` and Disjoint-Support Characterization -/

/-- Hybrid XOR-input → ADD-output differential: `Q(x ⊕ S) - Q(x) (mod 2^w)`. -/
def deltaQ_xor {w : Nat} (f : BitVec w → BitVec w) (x S : BitVec w) : BitVec w :=
  Q f (x ^^^ S) - Q f x

/-- `L_S` row projection map: `x ↦ (π(x ∧ S), π(f(x) ∧ f(S)))`. -/
def linMapL {w : Nat} (f : BitVec w → BitVec w) (S x : BitVec w) :
    BitVec (w - 1) × BitVec (w - 1) :=
  (dropMSB (x &&& S), dropMSB (f x &&& f S))

/-- The `L_S` projection is GF(2)-linear for every GF(2)-linear `f`. -/
theorem linMapL_xor {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (S a b : BitVec w) :
    linMapL f S (a ^^^ b) =
      ((linMapL f S a).1 ^^^ (linMapL f S b).1,
       (linMapL f S a).2 ^^^ (linMapL f S b).2) := by
  have h1 : (a ^^^ b) &&& S = (a &&& S) ^^^ (b &&& S) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_xor]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> cases S.toNat.testBit i <;> rfl
  have h2 : (f a ^^^ f b) &&& f S = (f a &&& f S) ^^^ (f b &&& f S) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_xor]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases (f a).toNat.testBit i <;> cases (f b).toNat.testBit i <;>
    cases (f S).toNat.testBit i <;> rfl
  unfold linMapL
  rw [hf, h1, h2, dropMSB_xor, dropMSB_xor]

/-- **Theorem 29 (Decomposition Formula):** `Δ_{⊕→+} Q(x, S) = C(S) - 2*((x ∧ S) + (f(x) ∧ f(S)))`. -/
theorem theorem29_formula {w : Nat}
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (x S : BitVec w) :
    deltaQ_xor f x S = Cval f S - 2#w * ((x &&& S) + (f x &&& f S)) := by
  unfold deltaQ_xor Q Cval
  have hx : x + S = (x ^^^ S) + 2#w * (x &&& S) := bv_add_eq_xor_add_two_and x S
  have hff : f x + f S = (f x ^^^ f S) + 2#w * (f x &&& f S) :=
    bv_add_eq_xor_add_two_and (f x) (f S)
  have hdist : 2#w * ((x &&& S) + (f x &&& f S)) = 2#w * (x &&& S) + 2#w * (f x &&& f S) :=
    bv_two_mul_add _ _
  let z := (x + f x) + 2#w * ((x &&& S) + (f x &&& f S))
  have heq :
      ((x ^^^ S) + f (x ^^^ S) - (x + f x)) + z =
      (S + f S - 2#w * ((x &&& S) + (f x &&& f S))) + z := by
    have hlhs : ((x ^^^ S) + f (x ^^^ S) - (x + f x)) + z = (x + S) + (f x + f S) := by
      dsimp only [z]
      rw [← BitVec.add_assoc, BitVec.sub_add_cancel, hf, hdist]
      calc
        ((x ^^^ S) + (f x ^^^ f S)) + (2#w * (x &&& S) + 2#w * (f x &&& f S))
            = ((x ^^^ S) + 2#w * (x &&& S)) + ((f x ^^^ f S) + 2#w * (f x &&& f S)) := by ac_rfl
        _ = (x + S) + (f x + f S) := by rw [← hx, ← hff]
    have hrhs : (S + f S - 2#w * ((x &&& S) + (f x &&& f S))) + z = (x + S) + (f x + f S) := by
      dsimp only [z]
      rw [BitVec.add_comm (x + f x), ← BitVec.add_assoc, BitVec.sub_add_cancel]
      ac_rfl
    rw [hlhs, hrhs]
  calc
    (x ^^^ S) + f (x ^^^ S) - (x + f x)
        = ((x ^^^ S) + f (x ^^^ S) - (x + f x)) + z - z := (BitVec.add_sub_cancel _ z).symm
    _ = (S + f S - 2#w * ((x &&& S) + (f x &&& f S))) + z - z := by rw [heq]
    _ = S + f S - 2#w * ((x &&& S) + (f x &&& f S)) := BitVec.add_sub_cancel _ z

/-- **Theorem 29 (General Upper Bound):** For every `S`, the `Δ_{⊕→+} Q` map factors through `L_S`;
    therefore `#distinct(Δ_{⊕→+} Q(·, S)) ≤ |im(L_S)| = 2^rank(L_S)`. -/
theorem theorem29_general_upper_bound {w : Nat} (hw : 1 ≤ w)
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (S : BitVec w) (xs : List (BitVec w)) :
    (distinctList (xs.map (fun x => deltaQ_xor f x S))).length ≤
    (distinctList (xs.map (linMapL f S))).length := by
  apply distinctList_map_le
  intro x y hxy
  rw [theorem29_formula f hf x S, theorem29_formula f hf y S,
    bv_sub_left_inj, bv_two_mul_eq_iff hw, dropMSB_add hw, dropMSB_add hw]
  unfold linMapL at hxy
  have h1 := congrArg Prod.fst hxy
  have h2 := congrArg Prod.snd hxy
  dsimp at h1 h2
  rw [h1, h2]

private theorem bool_recover_disjoint_xor {a1 b1 a2 b2 s1 s2 : Bool}
    (h0 : (s1 && s2) = false)
    (h1 : (a1 && s1) = a1) (h2 : (a2 && s1) = a2)
    (h3 : (b1 && s2) = b1) (h4 : (b2 && s2) = b2)
    (h5 : (a1 ^^ b1) = (a2 ^^ b2)) :
    a1 = a2 ∧ b1 = b2 := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases s1 <;> cases s2 <;> simp_all

private theorem bool_and_sub_zero {a b s1 s2 : Bool}
    (h0 : (s1 && s2) = false) (h1 : (a && s1) = a) (h2 : (b && s2) = b) :
    (a && b) = false := by
  cases a <;> cases b <;> cases s1 <;> cases s2 <;> simp_all

private theorem recover_disjoint_xor {m : Nat} {a1 b1 a2 b2 s1 s2 : BitVec m}
    (hdisj : s1 &&& s2 = 0#m)
    (ha1 : a1 &&& s1 = a1) (ha2 : a2 &&& s1 = a2)
    (hb1 : b1 &&& s2 = b1) (hb2 : b2 &&& s2 = b2)
    (hxor : a1 ^^^ b1 = a2 ^^^ b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hd0 : s1.toNat &&& s2.toNat = 0 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hdisj
  have ha1n := congrArg BitVec.toNat ha1
  have ha2n := congrArg BitVec.toNat ha2
  have hb1n := congrArg BitVec.toNat hb1
  have hb2n := congrArg BitVec.toNat hb2
  have hxn := congrArg BitVec.toNat hxor
  simp only [BitVec.toNat_and, BitVec.toNat_xor] at ha1n ha2n hb1n hb2n hxn
  have hbit : ∀ i, a1.toNat.testBit i = a2.toNat.testBit i ∧
                   b1.toNat.testBit i = b2.toNat.testBit i := by
    intro i
    have hz : (0 : Nat).testBit i = false := by simp
    have h0 : (s1.toNat.testBit i && s2.toNat.testBit i) = false := by
      have t := congrArg (fun n => n.testBit i) hd0
      rw [Nat.testBit_and, hz] at t; exact t
    have h1 : (a1.toNat.testBit i && s1.toNat.testBit i) = a1.toNat.testBit i := by
      have t := congrArg (fun n => n.testBit i) ha1n
      rw [Nat.testBit_and] at t; exact t
    have h2 : (a2.toNat.testBit i && s1.toNat.testBit i) = a2.toNat.testBit i := by
      have t := congrArg (fun n => n.testBit i) ha2n
      rw [Nat.testBit_and] at t; exact t
    have h3 : (b1.toNat.testBit i && s2.toNat.testBit i) = b1.toNat.testBit i := by
      have t := congrArg (fun n => n.testBit i) hb1n
      rw [Nat.testBit_and] at t; exact t
    have h4 : (b2.toNat.testBit i && s2.toNat.testBit i) = b2.toNat.testBit i := by
      have t := congrArg (fun n => n.testBit i) hb2n
      rw [Nat.testBit_and] at t; exact t
    have h5 : (a1.toNat.testBit i ^^ b1.toNat.testBit i) =
              (a2.toNat.testBit i ^^ b2.toNat.testBit i) := by
      have t := congrArg (fun n => n.testBit i) hxn
      rw [Nat.testBit_xor, Nat.testBit_xor] at t; exact t
    exact bool_recover_disjoint_xor h0 h1 h2 h3 h4 h5
  exact ⟨BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq fun i => (hbit i).1),
         BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq fun i => (hbit i).2)⟩

private theorem bv_and_sub_zero {m : Nat} {a b s1 s2 : BitVec m}
    (hdisj : s1 &&& s2 = 0#m) (ha : a &&& s1 = a) (hb : b &&& s2 = b) :
    a &&& b = 0#m := by
  have hd0 : s1.toNat &&& s2.toNat = 0 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hdisj
  have han := congrArg BitVec.toNat ha
  have hbn := congrArg BitVec.toNat hb
  simp only [BitVec.toNat_and] at han hbn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod]
  apply Nat.eq_of_testBit_eq; intro i
  have hz : (0 : Nat).testBit i = false := by simp
  have h0 : (s1.toNat.testBit i && s2.toNat.testBit i) = false := by
    have t := congrArg (fun n => n.testBit i) hd0
    rw [Nat.testBit_and, hz] at t; exact t
  have h1 : (a.toNat.testBit i && s1.toNat.testBit i) = a.toNat.testBit i := by
    have t := congrArg (fun n => n.testBit i) han
    rw [Nat.testBit_and] at t; exact t
  have h2 : (b.toNat.testBit i && s2.toNat.testBit i) = b.toNat.testBit i := by
    have t := congrArg (fun n => n.testBit i) hbn
    rw [Nat.testBit_and] at t; exact t
  rw [Nat.testBit_and, hz]
  exact bool_and_sub_zero h0 h1 h2

private theorem bv_and_mask_self {m : Nat} (x s : BitVec m) :
    (x &&& s) &&& s = x &&& s := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and]
  cases x.toNat.testBit i <;> cases s.toNat.testBit i <;> rfl

/-- **Theorem 29 (Revised — Disjoint-Support Exact Equality):**
    when `π(S ∧ f(S)) = 0` (`A ∩ B = ∅`), `#distinct(Δ_{⊕→+} Q(·, S)) = |im(L_S)| = 2^rank(L_S)`. -/
theorem theorem29_disjoint_exact {w : Nat} (hw : 1 ≤ w)
    (f : BitVec w → BitVec w) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (S : BitVec w) (hdisj : dropMSB (S &&& f S) = 0#(w - 1))
    (xs : List (BitVec w)) :
    (distinctList (xs.map (fun x => deltaQ_xor f x S))).length =
    (distinctList (xs.map (linMapL f S))).length := by
  rw [dropMSB_and] at hdisj
  apply distinctList_map_eq
  intro x y
  rw [theorem29_formula f hf x S, theorem29_formula f hf y S,
    bv_sub_left_inj, bv_two_mul_eq_iff hw, dropMSB_add hw, dropMSB_add hw]
  unfold linMapL
  constructor
  · intro hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    dsimp at h1 h2
    rw [h1, h2]
  · intro hadd
    rw [dropMSB_and, dropMSB_and, dropMSB_and, dropMSB_and] at hadd ⊢
    have hx_disj : (dropMSB x &&& dropMSB S) &&& (dropMSB (f x) &&& dropMSB (f S)) = 0#(w - 1) :=
      bv_and_sub_zero hdisj (bv_and_mask_self _ _) (bv_and_mask_self _ _)
    have hy_disj : (dropMSB y &&& dropMSB S) &&& (dropMSB (f y) &&& dropMSB (f S)) = 0#(w - 1) :=
      bv_and_sub_zero hdisj (bv_and_mask_self _ _) (bv_and_mask_self _ _)
    rw [bv_add_eq_xor_of_and_eq_zero hx_disj, bv_add_eq_xor_of_and_eq_zero hy_disj] at hadd
    have ⟨heq1, heq2⟩ := recover_disjoint_xor hdisj
      (bv_and_mask_self _ _) (bv_and_mask_self _ _)
      (bv_and_mask_self _ _) (bv_and_mask_self _ _) hadd
    exact Prod.ext heq1 heq2

/-- **Counterexample (Support Intersection):** `w = 4`, `f = ROTR_1 ⊕ ROTR_2`, `S = 3` —
    `A ∩ B = {0} ≠ ∅`, `|im(L_S)| = 16` ama `#distinct(Δ_{⊕→+} Q) = 8 < 16`. -/
def rot1_2_4 (x : BitVec 4) : BitVec 4 :=
  x.rotateRight 1 ^^^ x.rotateRight 2

def allBitVec4 : List (BitVec 4) :=
  (List.range 16).map (BitVec.ofNat 4)

theorem theorem29_overlap_counterexample :
    let S : BitVec 4 := 3#4
    dropMSB (S &&& rot1_2_4 S) ≠ 0#3 ∧
    (distinctList (allBitVec4.map (linMapL rot1_2_4 S))).length = 16 ∧
    (distinctList (allBitVec4.map (fun x => deltaQ_xor rot1_2_4 x S))).length = 8 := by
  decide

end ShadowNAF