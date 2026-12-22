module

public import BiconditionedTreesMaps.Proofs.MapsStableSkewReflection
public import BGW.RandomMaps.LabelledMobileAuxBase

/-! Local label bridges and weak compositions. -/

public section

set_option autoImplicit false

open BGW.RandomMaps
open scoped BigOperators

namespace BiconditionedTreesMaps.MapsStable

/-- Weak compositions of `k` into `k` indexed parts. -/
abbrev BridgeComposition (k : ℕ) := {y : Fin k → ℕ // ∑ i, y i = k}

private def bridgePart {k : ℕ} (b : LabelBridge k) (i : Fin k) : ℕ :=
  (b.value i.succ - b.value i.castSucc + 1).toNat

private theorem bridgePart_cast {k : ℕ} (b : LabelBridge k) (i : Fin k) :
    (bridgePart b i : ℤ) = b.value i.succ - b.value i.castSucc + 1 := by
  apply Int.toNat_of_nonneg
  have := b.step i
  omega

private def prefixParts {k : ℕ} (y : Fin k → ℕ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, if hi : i < k then (y ⟨i, hi⟩ : ℤ) else 0

private theorem prefixParts_succ {k : ℕ} (y : Fin k → ℕ) (i : Fin k) :
    prefixParts y (i.val + 1) = prefixParts y i.val + (y i : ℤ) := by
  simp [prefixParts, Finset.sum_range_succ, i.isLt]

private theorem prefixParts_last {k : ℕ} (y : Fin k → ℕ) :
    prefixParts y k = (∑ i, y i : ℕ) := by
  unfold prefixParts
  rw [← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

private theorem value_prefixParts {k : ℕ} (b : LabelBridge k) (i : Fin (k + 1)) :
    b.value i = prefixParts (bridgePart b) i.val - (i.val : ℤ) := by
  induction i using Fin.induction with
  | zero => simp [prefixParts, b.start]
  | succ i ih =>
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, prefixParts_succ, bridgePart_cast,
      Fin.val_castSucc] at *
    omega

private theorem labelBridge_ext {k : ℕ} {a b : LabelBridge k} (h : a.value = b.value) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

/-- A local bridge is equivalent to its increments shifted by one. -/
def labelBridgeEquivComposition (k : ℕ) : LabelBridge k ≃ BridgeComposition k where
  toFun b := ⟨bridgePart b, by
    have h := value_prefixParts b (Fin.last k)
    rw [b.finish, Fin.val_last, prefixParts_last] at h
    omega⟩
  invFun y :=
    { value := fun i => prefixParts y.val i.val - (i.val : ℤ)
      start := by simp [prefixParts]
      finish := by simp [prefixParts_last, y.property]
      step := fun i => by
        simp only [Fin.val_succ, prefixParts_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        omega }
  left_inv b := labelBridge_ext (funext fun i => (value_prefixParts b i).symm)
  right_inv y := by
    apply Subtype.ext
    funext i
    change (prefixParts y.val (i.val + 1) - ((i.val + 1 : ℕ) : ℤ) -
      (prefixParts y.val i.val - (i.val : ℤ)) + 1).toNat = y.val i
    rw [prefixParts_succ]
    omega

/-- Recover a label as the prefix sum of the composition parts minus the
number of parts used. -/
theorem labelBridge_value_eq_prefixComposition {k : ℕ} (b : LabelBridge k)
    (i : Fin (k + 1)) :
    b.value i = (∑ j ∈ Finset.range i.val,
      if hj : j < k then ((labelBridgeEquivComposition k b).val ⟨j, hj⟩ : ℤ) else 0) -
        (i.val : ℤ) :=
  value_prefixParts b i

private def runWord (y : List ℕ) : List ℤ :=
  [-1].intercalate (y.map fun k => List.replicate k 1)

private theorem runWord_cons_cons (k l : ℕ) (y : List ℕ) :
    runWord (k :: l :: y) = (List.replicate k 1 ++ [-1]) ++ runWord (l :: y) := by
  simp [runWord, List.intercalate_cons_cons, List.append_assoc]

private theorem runWord_length_sum (y : List ℕ) :
    (runWord y).length = y.sum + (y.length - 1) ∧
      (runWord y).sum = (y.sum : ℤ) - ((y.length - 1 : ℕ) : ℤ) := by
  induction y with
  | nil => simp [runWord]
  | cons k ys ih =>
    cases ys with
    | nil => simp [runWord]
    | cons l y =>
      rw [runWord_cons_cons, List.length_append, List.sum_append]
      obtain ⟨hl, hs⟩ := ih
      constructor
      · simp only [List.length_append, List.length_replicate, List.length_cons,
          List.length_nil, List.sum_cons] at hl ⊢
        omega
      · simp only [List.sum_append, List.sum_replicate_int, mul_one, List.sum_cons,
          List.sum_nil, add_zero, List.length_cons] at hs ⊢
        omega

private theorem runWord_steps (y : List ℕ) :
    ∀ z ∈ runWord y, z = 1 ∨ z = -1 := by
  induction y with
  | nil => simp [runWord]
  | cons k ys ih =>
    cases ys with
    | nil => simp [runWord, List.mem_replicate]
    | cons l y =>
      rw [runWord_cons_cons]
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact Or.inl (List.mem_replicate.mp hz).2
        · exact Or.inr (List.mem_singleton.mp hz)
      · exact ih z hz

private theorem runWord_injective_nonempty {x y : List ℕ} (hx : x ≠ []) (hy : y ≠ [])
    (he : runWord x = runWord y) : x = y := by
  have hsplit (l : List ℕ) (hl : l ≠ []) : (runWord l).splitOn (-1) =
      l.map (fun k => List.replicate k (1 : ℤ)) := by
    apply List.splitOn_intercalate
    · intro w hw hn
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
      simp only [List.mem_replicate] at hn
      omega
    · simpa using hl
  have hh := congrArg (List.splitOn (-1 : ℤ)) he
  rw [hsplit x hx, hsplit y hy] at hh
  have hh' := congrArg (List.map List.length) hh
  simp only [List.map_map, Function.comp_def, List.length_replicate] at hh'
  change x.map id = y.map id at hh'
  simpa only [List.map_id] using hh' 

private theorem runWord_prefix_bound (y : List ℕ) (j : ℕ) :
    ∃ i ≤ y.length, ((y.take i).sum : ℤ) - (i : ℤ) ≤ ((runWord y).take j).sum := by
  induction y generalizing j with
  | nil => exact ⟨0, by simp, by simp [runWord]⟩
  | cons k ys ih =>
    cases ys with
    | nil =>
      exact ⟨0, by simp, by simp [runWord]⟩
    | cons l y =>
      rw [runWord_cons_cons]
      by_cases hj : j ≤ k
      · refine ⟨0, by simp, ?_⟩
        rw [List.take_append_of_le_length (by simp; omega),
          List.take_append_of_le_length (by simpa)]
        simp
      · obtain ⟨i, hi, hsum⟩ := ih (j - (k + 1))
        refine ⟨i + 1, by simpa, ?_⟩
        rw [List.take_append (l₁ := List.replicate k (1 : ℤ) ++ [-1])]
        have hj' : (List.replicate k (1 : ℤ) ++ [-1]).length ≤ j := by simp; omega
        rw [List.take_of_length_le hj']
        simp only [List.length_append, List.length_replicate, List.length_singleton,
          List.sum_append, List.sum_nil, add_zero, List.sum_replicate_int, mul_one,
          List.take_succ_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        omega

private theorem prefixParts_eq_sum_take {k j : ℕ} (y : Fin k → ℕ) (hj : j ≤ k) :
    prefixParts y j = (((List.ofFn y).take j).sum : ℤ) := by
  induction j with
  | zero => simp [prefixParts]
  | succ j ih =>
    let i : Fin k := ⟨j, by omega⟩
    rw [show j + 1 = i.val + 1 from rfl, prefixParts_succ,
      show i.val = j from rfl, ih (by omega)]
    have hlen : j < (List.ofFn y).length := by simpa using (show j < k by omega)
    rw [List.take_succ_eq_append_getElem hlen]
    simp [i]

open scoped LabelBridge

/-- The up-runs of the composition encode a local bridge as a walk with
one more up-step than down-step. -/
noncomputable def labelBridgeEquivWalk (k : ℕ) :
    LabelBridge (k + 1) ≃ {w : List ℤ // w.length = 2 * k + 1 ∧
      (∀ z ∈ w, z = 1 ∨ z = -1) ∧ w.sum = 1} := by
  classical
  let W := {w : List ℤ // w.length = 2 * k + 1 ∧ (∀ z ∈ w, z = 1 ∨ z = -1) ∧ w.sum = 1}
  let y (b : LabelBridge (k + 1)) := List.ofFn (labelBridgeEquivComposition (k + 1) b).val
  have hlen (b : LabelBridge (k + 1)) : (y b).length = k + 1 := List.length_ofFn
  have hsum (b : LabelBridge (k + 1)) : (y b).sum = k + 1 :=
    List.sum_ofFn.trans (labelBridgeEquivComposition (k + 1) b).property
  let f (b : LabelBridge (k + 1)) : W := ⟨runWord (y b), by
    obtain ⟨hl, hs⟩ := runWord_length_sum (y b)
    rw [hlen b, hsum b] at hl hs
    exact ⟨by omega, runWord_steps _, by omega⟩⟩
  have hf : Function.Injective f := by
    intro b c h
    apply (labelBridgeEquivComposition (k + 1)).injective
    apply Subtype.ext
    apply List.ofFn_injective
    change y b = y c
    apply runWord_injective_nonempty
    · intro he
      simpa [he] using hlen b
    · intro he
      simpa [he] using hlen c
    · exact congrArg Subtype.val h
  have hc : Nat.card W = (2 * k + 1).choose (k + 1) := by
    have he : 2 * ((k + 1 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) = 1 := by push_cast; ring
    simpa only [he, W] using card_walks_with_endpoint (2 * k + 1) (k + 1)
  let mapsStableWalkFinite : Finite W :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact (Nat.choose_pos (by omega)).ne')
  have hcard : Nat.card (LabelBridge (k + 1)) = Nat.card W := by
    rw [hc, card_labelBridge (by omega : 1 ≤ k + 1)]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel]
    have hh := Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - (k + 1) = k by omega] at hh
    exact hh
  let e := (Finite.equivFin (LabelBridge (k + 1))).trans (Finite.equivFinOfCardEq hcard.symm).symm
  exact Equiv.ofBijective f ⟨hf, hf.surjective_of_finite e⟩

/-- Visiting a negative level in the encoded walk forces a label at or
below that level in the local bridge. -/
theorem exists_label_le_of_walkVisiting {k : ℕ} (b : LabelBridge (k + 1)) {h : ℤ}
    (j : ℕ) (hj : (((labelBridgeEquivWalk k b).val.take j).sum) ≤ h) :
    ∃ i : Fin (k + 2), b.value i ≤ h := by
  let y := (labelBridgeEquivComposition (k + 1) b).val
  change ((runWord (List.ofFn y)).take j).sum ≤ h at hj
  obtain ⟨i, hi, hb⟩ := runWord_prefix_bound (List.ofFn y) j
  have hik : i ≤ k + 1 := by simpa using hi
  refine ⟨⟨i, by omega⟩, ?_⟩
  change b.value ⟨i, by omega⟩ ≤ h
  rw [value_prefixParts, prefixParts_eq_sum_take _ hik]
  exact hb.trans hj

/-- The cardinality of bridges attaining a low label is bounded below
by the reflected walk count. -/
theorem choose_le_card_labelBridge_min (k h : ℕ) (hh : h ≤ k) :
    (2 * k + 1).choose (k - h) ≤
      Nat.card {b : LabelBridge (k + 1) // ∃ i, b.value i ≤ -(h : ℤ)} := by
  rw [← card_walkVisiting_neg k h hh]
  let g (w : WalkVisiting (2 * k + 1) (-(h : ℤ)) 1) :
      {w : List ℤ // w.length = 2 * k + 1 ∧ (∀ z ∈ w, z = 1 ∨ z = -1) ∧ w.sum = 1} :=
    ⟨w.val, w.property.1, w.property.2.1, w.property.2.2.1⟩
  let f (w : WalkVisiting (2 * k + 1) (-(h : ℤ)) 1) :
      {b : LabelBridge (k + 1) // ∃ i, b.value i ≤ -(h : ℤ)} := by
    let b := (labelBridgeEquivWalk k).symm (g w)
    refine ⟨b, ?_⟩
    obtain ⟨j, _, hj⟩ := w.property.2.2.2
    apply exists_label_le_of_walkVisiting b j
    rw [Equiv.apply_symm_apply]
    exact hj.le
  apply Nat.card_le_card_of_injective f
  intro w v he
  have he' : (labelBridgeEquivWalk k).symm (g w) = (labelBridgeEquivWalk k).symm (g v) :=
    congrArg Subtype.val he
  apply Subtype.ext
  have hh := (labelBridgeEquivWalk k).symm.injective he'
  exact congrArg (fun x => x.val) hh

/-- A fixed bound on the squared threshold divided by the bridge length gives
a uniform lower bound on the fraction of bridges visiting below the threshold. -/
theorem exp_mul_card_le_card_labelBridge_min (k h : ℕ) {A : ℝ} (hk : 0 < k)
    (hh : 2 * h ≤ k) (hA : (h : ℝ) * ((h : ℝ) + 1) ≤ A * k) :
    Real.exp (-(4 * A)) * (Nat.card (LabelBridge (k + 1)) : ℝ) ≤
      (Nat.card {b : LabelBridge (k + 1) // ∃ i, b.value i ≤ -(h : ℤ)} : ℝ) := by
  have hcard := card_labelBridge (show 1 ≤ k + 1 by omega)
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel] at hcard
  rw [hcard]
  have hcoef : Real.exp (-(4 * A)) ≤
      Real.exp (-(4 * (h : ℝ) * ((h : ℝ) + 1) / k)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ (Nat.cast_pos.mpr hk)]
    linarith
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ ≤ _ := exp_mul_choose_le_choose_sub k h hk hh
    _ ≤ _ := by exact_mod_cast choose_le_card_labelBridge_min k h (by omega)

/-- The fraction of a finite product satisfying a condition at one
coordinate is the fraction of that coordinate satisfying it. -/
theorem card_pi_coordinate {I : Type*} [DecidableEq I] {B : I → Type*}
    (i : I) (P : B i → Prop) :
    Nat.card {b : (j : I) → B j // P (b i)} * Nat.card (B i) =
      Nat.card ((j : I) → B j) * Nat.card {x : B i // P x} := by
  let e : {b : (j : I) → B j // P (b i)} × B i ≃
      ((j : I) → B j) × {x : B i // P x} :=
    { toFun := fun x => (Function.update x.1.val i x.2, ⟨x.1.val i, x.1.property⟩)
      invFun := fun x => (⟨Function.update x.1 i x.2.val, by simpa using x.2.property⟩, x.1 i)
      left_inv := fun x => by
        apply Prod.ext
        · exact Subtype.ext (by simp)
        · simp
      right_inv := fun x => by
        apply Prod.ext
        · simp
        · exact Subtype.ext (by simp) }
  simpa only [Nat.card_prod] using Nat.card_congr e

end BiconditionedTreesMaps.MapsStable
