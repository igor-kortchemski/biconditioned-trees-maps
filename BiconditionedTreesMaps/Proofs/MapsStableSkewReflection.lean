module

public import BiconditionedTreesMaps.Proofs.MapsStableSkewBinomial
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.OfFn

open scoped BigOperators

/-! Reflection of nearest-neighbor paths at their first visit to a level. -/

public section

set_option autoImplicit false

namespace BiconditionedTreesMaps.MapsStable

/-- A nearest-neighbor walk of length `n` from zero to `b` that visits `a`. -/
abbrev WalkVisiting (n : ℕ) (a b : ℤ) :=
  {w : List ℤ // w.length = n ∧ (∀ z ∈ w, z = 1 ∨ z = -1) ∧
    w.sum = b ∧ ∃ i ≤ w.length, (w.take i).sum = a}

private theorem sum_map_int_neg (w : List ℤ) :
    (w.map Neg.neg).sum = -w.sum := by
  induction w with
  | nil => simp
  | cons z w ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private noncomputable def firstVisit {n : ℕ} {a b : ℤ} (w : WalkVisiting n a b) : ℕ :=
  Nat.find w.property.2.2.2

private theorem firstVisit_spec {n : ℕ} {a b : ℤ} (w : WalkVisiting n a b) :
    firstVisit w ≤ w.val.length ∧ (w.val.take (firstVisit w)).sum = a :=
  Nat.find_spec w.property.2.2.2

private noncomputable def reflectVisit {n : ℕ} {a b c : ℤ} (hbc : b + c = 2 * a)
    (w : WalkVisiting n a b) : WalkVisiting n a c := by
  let i := firstVisit w
  let x := w.val.take i
  let y := w.val.drop i
  have hi : i ≤ w.val.length := (firstVisit_spec w).1
  have hxa : x.sum = a := (firstVisit_spec w).2
  have hw : w.val = x ++ y := (List.take_append_drop _ _).symm
  have hx : x.length = i := by simp [x, Nat.min_eq_left hi]
  refine ⟨x ++ y.map Neg.neg, ?_, ?_, ?_, ?_⟩
  · have hl := congrArg List.length hw
    simp only [List.length_append, List.length_map] at hl ⊢
    exact hl.symm.trans w.property.1
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact w.property.2.1 z (hw.symm ▸ List.mem_append_left _ hz)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      rcases w.property.2.1 v (hw.symm ▸ List.mem_append_right _ hv) with he | he
      · exact Or.inr (by simp [he])
      · exact Or.inl (by simp [he])
  · have hs := congrArg List.sum hw
    rw [w.property.2.2.1, List.sum_append, hxa] at hs
    rw [List.sum_append, sum_map_int_neg, hxa]
    omega
  · refine ⟨x.length, by simp, ?_⟩
    rwa [List.take_append_length]

private theorem firstVisit_reflectVisit {n : ℕ} {a b c : ℤ} (hbc : b + c = 2 * a)
    (w : WalkVisiting n a b) : firstVisit (reflectVisit hbc w) = firstVisit w := by
  let i := firstVisit w
  let x := w.val.take i
  have hi := (firstVisit_spec w).1
  have hx : x.length = i := by simp [x, Nat.min_eq_left (show i ≤ w.val.length from hi)]
  have hsame (j : ℕ) (hj : j ≤ i) : ((reflectVisit hbc w).val.take j) = w.val.take j := by
    change (x ++ _).take j = _
    rw [List.take_append_of_le_length (hx.symm ▸ hj)]
    simp [x, List.take_take, Nat.min_eq_left hj]
  apply le_antisymm
  · apply Nat.find_min'
    have hlen : i ≤ (reflectVisit hbc w).val.length := by
      rwa [(reflectVisit hbc w).property.1, ← w.property.1]
    exact ⟨hlen, (congrArg List.sum (hsame i le_rfl)).trans (firstVisit_spec w).2⟩
  · let j := firstVisit (reflectVisit hbc w)
    by_contra! hji
    have hh := firstVisit_spec (reflectVisit hbc w)
    have hle : j ≤ w.val.length := by omega
    exact Nat.find_min w.property.2.2.2 hji
      ⟨hle, (congrArg List.sum (hsame j hji.le)).symm.trans hh.2⟩

private theorem reflectVisit_reflectVisit_val {n : ℕ} {a b c : ℤ}
    (hbc : b + c = 2 * a) (hcb : c + b = 2 * a) (w : WalkVisiting n a b) :
    (reflectVisit hcb (reflectVisit hbc w)).val = w.val := by
  change (reflectVisit hbc w).val.take (firstVisit (reflectVisit hbc w)) ++
    ((reflectVisit hbc w).val.drop (firstVisit (reflectVisit hbc w))).map Neg.neg = _
  rw [firstVisit_reflectVisit]
  let i := firstVisit w
  let x := w.val.take i
  have hi : i ≤ w.val.length := (firstVisit_spec w).1
  have hx : x.length = i := by simp [x, Nat.min_eq_left hi]
  change (x ++ _).take i ++ ((x ++ _).drop i).map Neg.neg = _
  rw [← hx, List.take_append_length, List.drop_append_length, List.map_map]
  simp only [Function.comp_def, neg_neg]
  change x ++ (w.val.drop i).map id = w.val
  rw [List.map_id]
  exact List.take_append_drop i w.val

/-- Reflection after the first visit to `a` exchanges endpoints `b` and `2a-b`. -/
noncomputable def reflectWalkAtFirstVisit (n : ℕ) (a b : ℤ) :
    WalkVisiting n a b ≃ WalkVisiting n a (2 * a - b) where
  toFun := reflectVisit (by omega)
  invFun := reflectVisit (by omega)
  left_inv w := Subtype.ext (reflectVisit_reflectVisit_val _ _ w)
  right_inv w := Subtype.ext (reflectVisit_reflectVisit_val _ _ w)

/-- A nearest-neighbor walk that ends weakly below a nonpositive level
must visit that level. -/
theorem exists_prefix_sum_eq_of_sum_le (w : List ℤ)
    (hw : ∀ z ∈ w, z = 1 ∨ z = -1) {a : ℤ} (ha : a ≤ 0) (hb : w.sum ≤ a) :
    ∃ i ≤ w.length, (w.take i).sum = a := by
  induction w generalizing a with
  | nil =>
    simp only [List.sum_nil] at hb
    exact ⟨0, by simp, by simp [le_antisymm ha hb]⟩
  | cons z w ih =>
    by_cases hz : a = 0
    · exact ⟨0, by simp, by simp [hz]⟩
    · have hza : a - z ≤ 0 := by
        rcases hw z (List.mem_cons_self) with h | h <;> omega
      have hsum : w.sum ≤ a - z := by
        simp only [List.sum_cons] at hb
        omega
      obtain ⟨i, hi, he⟩ :=
        ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) hza hsum
      refine ⟨i + 1, by simpa, ?_⟩
      simp only [List.take_succ_cons, List.sum_cons, he]
      omega

/-- The number of walks that visit a nonpositive level on the way to an
endpoint above it is the unrestricted count at the reflected endpoint. -/
theorem card_walkVisiting_eq_card_reflected {n : ℕ} {a b : ℤ} (ha : a ≤ 0) (hab : a ≤ b) :
    Nat.card (WalkVisiting n a b) =
      Nat.card {w : List ℤ // w.length = n ∧ (∀ z ∈ w, z = 1 ∨ z = -1) ∧
        w.sum = 2 * a - b} := by
  classical
  refine (Nat.card_congr (reflectWalkAtFirstVisit n a b)).trans (Nat.card_congr ?_)
  exact Equiv.subtypeEquivRight fun w => by
    refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ?_⟩
    exact ⟨h.1, h.2.1, h.2.2,
      exists_prefix_sum_eq_of_sum_le w h.2.1 ha (by rw [h.2.2]; omega)⟩

private def stepsOfFinset {n : ℕ} (s : Finset (Fin n)) : List ℤ :=
  List.ofFn fun i : Fin n => if i ∈ s then 1 else -1

private theorem sum_stepsOfFinset {n : ℕ} (s : Finset (Fin n)) :
    (stepsOfFinset s).sum = 2 * (s.card : ℤ) - n := by
  rw [stepsOfFinset, List.sum_ofFn]
  have he (i : Fin n) : (if i ∈ s then (1 : ℤ) else -1) =
      (if i ∈ s then 2 else 0) - 1 := by split <;> norm_num
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem]
  simp [mul_comm]

/-- A fixed-length nearest-neighbor walk is determined by the positions
of its up-steps. -/
theorem card_walks_with_endpoint (n k : ℕ) :
    Nat.card {w : List ℤ // w.length = n ∧ (∀ z ∈ w, z = 1 ∨ z = -1) ∧
      w.sum = 2 * (k : ℤ) - n} = n.choose k := by
  classical
  let f (s : {s : Finset (Fin n) // s.card = k}) :
      {w : List ℤ // w.length = n ∧ (∀ z ∈ w, z = 1 ∨ z = -1) ∧
        w.sum = 2 * (k : ℤ) - n} :=
    ⟨stepsOfFinset s.val, List.length_ofFn, fun z hz => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      split <;> simp, by rw [sum_stepsOfFinset, s.property]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t h
      have hh := congrArg Subtype.val h
      apply Subtype.ext
      ext i
      change stepsOfFinset s.val = stepsOfFinset t.val at hh
      have he := congrArg (fun w : List ℤ => w[i.val]?) hh
      rw [List.getElem?_eq_getElem (by simp [stepsOfFinset]),
        List.getElem?_eq_getElem (by simp [stepsOfFinset]), Option.some.injEq] at he
      simp only [stepsOfFinset, List.getElem_ofFn] at he
      by_cases hs : i ∈ s.val <;> by_cases ht : i ∈ t.val <;> simp_all
    · intro w
      let g (i : Fin n) := w.val[i.val]'(by rw [w.property.1]; exact i.isLt)
      let s := Finset.univ.filter (fun i => g i = 1)
      have hs : stepsOfFinset s = w.val := by
        apply List.ext_getElem (by simp [stepsOfFinset, w.property.1])
        intro i hi hj
        have hin : i < n := by rwa [w.property.1] at hj
        have hw := w.property.2.1 w.val[i] (List.getElem_mem hj)
        change (stepsOfFinset s)[i]'hi = g ⟨i, hin⟩
        simp only [stepsOfFinset, List.getElem_ofFn]
        change (if (⟨i, hin⟩ : Fin n) ∈ s then (1 : ℤ) else -1) = _
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hw with he | he <;> simp [g, he]
      have hcard : s.card = k := by
        have he := (sum_stepsOfFinset s).symm.trans ((congrArg List.sum hs).trans w.property.2.2)
        omega
      exact ⟨⟨s, hcard⟩, Subtype.ext hs⟩
  calc
    _ = Nat.card {s : Finset (Fin n) // s.card = k} :=
      Nat.card_congr (Equiv.ofBijective f hf).symm
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

/-- The number of walks of odd length ending at one that visit `-h`. -/
theorem card_walkVisiting_neg (k h : ℕ) (hh : h ≤ k) :
    Nat.card (WalkVisiting (2 * k + 1) (-(h : ℤ)) 1) =
      (2 * k + 1).choose (k - h) := by
  rw [card_walkVisiting_eq_card_reflected (by omega) (by omega)]
  have he : 2 * (-(h : ℤ)) - 1 = 2 * ((k - h : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hh]
    ring
  rw [he, card_walks_with_endpoint]

end BiconditionedTreesMaps.MapsStable
