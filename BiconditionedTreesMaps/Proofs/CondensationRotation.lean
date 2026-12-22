module

public import BiconditionedTreesMaps.Proofs.CondensationTransport
public import BGW.Probability.WordStatistics.MaximumSwap
public import BGW.Probability.OneLargeJump.ArmendarizLoulakis

/-!
# Ordered maximum deletion and swap-and-drop

Transport between ordered deletion of the first maximum and the Armendáriz–Loulakis
swap-and-drop map for an arbitrary exact bridge endpoint.
-/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.OneLargeJump BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGW.Probability.WordStatistics BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal BigOperators

namespace BiconditionedTreesMaps.Condensation

/-- The ordered residual counts after swap-and-drop (the last entry is dropped). -/
def swapResidualCounts (n : ℕ) (ω : Fin n → ℕ) : Fin (n - 1) → ℕ :=
  fun i => ((swapFirstMaxToLast (List.ofFn ω)).take (n - 1)).getD i 0

/-- The ordered residual increments after swap-and-drop. -/
def swappedIncrements (n : ℕ) (ω : Fin n → ℕ) : Fin (n - 1) → ℤ :=
  fun i => (swapResidualCounts n ω i : ℤ) - 1

/-- Coordinatewise integer-to-real centering. -/
def integerCentering (γ : ℝ) {k : ℕ} (z : Fin k → ℤ) : Fin k → ℝ :=
  fun i => (z i : ℝ) + γ

/-- Coordinatewise centering of a count vector `k ↦ k - 1 + γ`. -/
def centeredCountVector (γ : ℝ) {n : ℕ} (ω : Fin n → ℕ) : Fin n → ℝ :=
  fun i => (ω i : ℝ) - 1 + γ

/-- Ordered deletion increments agree with `getD` of the deleted count word minus one. -/
lemma deletedIncrements_eq_getD_sub_one (n : ℕ) (ω : Fin n → ℕ) :
    deletedIncrements n ω = fun i : Fin (n - 1) =>
      ((deleteMaxCounts (List.ofFn ω)).getD i 0 : ℤ) - 1 := by
  funext i
  dsimp [deletedIncrements, deletedMaximumWord]
  by_cases hn : n = 0
  · subst n
    exact i.elim0
  · have hne : List.ofFn ω ≠ [] := by simp [hn]
    have hlen : (deleteMaxCounts (List.ofFn ω)).length = n - 1 := by
      simpa only [List.length_ofFn] using length_deleteMaxCounts hne
    have hi : (i : ℕ) < (deleteMaxCounts (List.ofFn ω)).length := by
      rw [hlen]; exact i.isLt
    have hget : ((deleteMaxCounts (List.ofFn ω)).map (fun d : ℕ => (d : ℤ) - 1)).getD i 0 =
        ((deleteMaxCounts (List.ofFn ω)).getD i 0 : ℤ) - 1 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
      simp
    exact hget

/-- The lattice window preimage for the centered count vector. -/
lemma centeredCountVector_sum {γ : ℝ} {n : ℕ} (ω : Fin n → ℕ) :
    ∑ i, centeredCountVector γ ω i = (∑ i, ω i : ℕ) - n + γ * n := by
  simp only [centeredCountVector, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
  ring

lemma centeredCountVector_preimage_window {γ : ℝ} {n x : ℕ} :
    centeredCountVector γ ⁻¹' {y : Fin n → ℝ |
        ∑ i, y i ∈ Set.Ioc ((x : ℝ) - n + γ * n - 1) ((x : ℝ) - n + γ * n)} =
      {ω : Fin n → ℕ | ∑ i, ω i = x} := by
  ext ω
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, centeredCountVector_sum]
  constructor
  · rintro ⟨h1, h2⟩
    have hlo : (x : ℝ) - 1 < ((∑ i, ω i : ℕ) : ℝ) := by linarith
    have hhi : ((∑ i, ω i : ℕ) : ℝ) ≤ (x : ℝ) := by linarith
    have hlo' : x < (∑ i, ω i) + 1 := by
      exact_mod_cast (show (x : ℝ) < ((∑ i, ω i : ℕ) : ℝ) + 1 by linarith)
    have hhi' : (∑ i, ω i) ≤ x := by exact_mod_cast hhi
    omega
  · intro h
    have heq : ((∑ i, ω i : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast h
    rw [heq]
    constructor <;> linarith

/-- The centered count vector of `k ↦ k - 1 + γ` identifies the first maximum with the
list first-maximum index. -/
lemma firstMaxIndex_centeredCountVector {m : ℕ} (γ : ℝ) (ω : Fin (m + 1) → ℕ) :
    BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex (centeredCountVector γ ω) =
      ⟨BGW.LocallyFinite.firstMaxIndex (List.ofFn ω), by
        have hmem := listMaxDegree_mem (ds := List.ofFn ω) (by simp)
        simpa [BGW.LocallyFinite.firstMaxIndex] using List.idxOf_lt_length_of_mem hmem⟩ := by
  let ds := List.ofFn ω
  let M := listMaxDegree ds
  have hne : ds ≠ [] := by simp [ds]
  have hMmem : M ∈ ds := listMaxDegree_mem hne
  have hk : ds.idxOf M < m + 1 := by simpa [ds] using List.idxOf_lt_length_of_mem hMmem
  let k : Fin (m + 1) := ⟨ds.idxOf M, hk⟩
  have hkM : ω k = M := by
    have hlen : ds.length = m + 1 := by
      dsimp [ds]
      exact List.length_ofFn
    have h := List.getElem_idxOf (xs := ds) (x := M) (hlen ▸ hk)
    simpa only [k, ds, List.getElem_ofFn] using h
  have hmax (j : Fin (m + 1)) : ω j ≤ M := by
    dsimp [M]
    apply Finset.le_sup (f := id)
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hbefore (j : Fin (m + 1)) (hjk : j < k) : ω j < M := by
    refine lt_of_le_of_ne (hmax j) ?_
    intro heq
    have htake : M ∈ ds.take k := by
      rw [List.mem_take_iff_getElem]
      refine ⟨j.val, ?_, ?_⟩
      · simp only [ds, List.length_ofFn]; omega
      · simpa only [List.getElem_take, List.getElem_ofFn, ds] using heq
    have hlt := (List.mem_take_iff_idxOf_lt hMmem).mp htake
    exact (Nat.lt_irrefl k.val hlt)
  have hcmax (j : Fin (m + 1)) :
      centeredCountVector γ ω j ≤ centeredCountVector γ ω k := by
    have h : ω j ≤ ω k := hkM ▸ hmax j
    have hreal : (ω j : ℝ) ≤ (ω k : ℝ) := by exact_mod_cast h
    simp only [centeredCountVector]
    linarith
  have hcbefore (j : Fin (m + 1)) (hjk : j < k) :
      centeredCountVector γ ω j < centeredCountVector γ ω k := by
    have h : ω j < ω k := hkM ▸ hbefore j hjk
    have hreal : (ω j : ℝ) < (ω k : ℝ) := by exact_mod_cast h
    simp only [centeredCountVector]
    linarith
  change BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
    (centeredCountVector γ ω) = k
  unfold BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
  rw [Finset.min'_eq_iff]
  constructor
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hcmax
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hkj
    exact (not_lt_of_ge (hj k)) (hcbefore j (lt_of_not_ge hkj))

lemma getD_ofFn_apply {n : ℕ} (ω : Fin n → ℕ) (j : Fin n) :
    (List.ofFn ω).getD j 0 = ω j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

lemma getD_swapFirstMaxToLast {m : ℕ} (ω : Fin (m + 1) → ℕ) (i : Fin m) :
    ((swapFirstMaxToLast (List.ofFn ω)).take m).getD i 0 =
      ω (Equiv.swap
        ⟨BGW.LocallyFinite.firstMaxIndex (List.ofFn ω), by
          have hmem := listMaxDegree_mem (ds := List.ofFn ω) (by simp)
          simpa [BGW.LocallyFinite.firstMaxIndex] using List.idxOf_lt_length_of_mem hmem⟩
        (Fin.last m) i.castSucc) := by
  let ds := List.ofFn ω
  let M := listMaxDegree ds
  have hne : ds ≠ [] := by simp [ds]
  have hMmem : M ∈ ds := listMaxDegree_mem hne
  have hk : ds.idxOf M < m + 1 := by simpa [ds] using List.idxOf_lt_length_of_mem hMmem
  let k : Fin (m + 1) := ⟨ds.idxOf M, hk⟩
  change ((swapFirstMaxToLast ds).take m).getD i 0 =
    ω (Equiv.swap k (Fin.last m) i.castSucc)
  obtain ⟨pre, post, hpre, hds, -⟩ := deleteMaxCounts_first hne
  have hkpre : ds.idxOf M = pre.length := by
    rw [hds, List.idxOf_append_of_notMem hpre]; simp
  have hlen : pre.length + 1 + post.length = m + 1 := by
    have h := congrArg List.length hds
    simp only [ds, List.length_ofFn, List.length_append, List.length_cons] at h
    omega
  cases hp : post.reverse with
  | nil =>
      have hp0 : post = [] := List.reverse_eq_nil_iff.mp hp
      subst post
      have hprelen : pre.length = m := by simpa using hlen
      have hklast : k = Fin.last m := by
        apply Fin.ext
        simp [k, hkpre, hprelen]
      have hfix : Equiv.swap k (Fin.last m) i.castSucc = i.castSucc := by
        rw [hklast]
        exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i) (Fin.castSucc_ne_last i)
      have hres : (pre ++ swapHeadLast M []).take m = pre := by
        simp [swapHeadLast, hprelen]
      rw [swapFirstMaxToLast]
      change ((swapFirstLast M ds).take m).getD i 0 = _
      rw [hds, swapFirstLast_append _ hpre]
      change ((pre ++ swapHeadLast M []).take m).getD i 0 = _
      rw [hres, hfix]
      calc
        pre.getD i 0 = ds.getD i 0 := by
          rw [hds, List.getD_append _ _ _ _ (by omega)]
        _ = ω i.castSucc := by simpa only [ds, Fin.val_castSucc] using getD_ofFn_apply ω i.castSucc
  | cons z zs =>
      have hpost : post = zs.reverse ++ [z] := by
        simpa using congrArg List.reverse hp
      rw [hpost] at hds hlen
      let q := zs.reverse
      have hlenL : (pre ++ z :: q).length = m := by
        simp only [List.length_append, List.length_cons, List.length_nil, q,
          List.length_reverse] at hlen ⊢
        omega
      have hres : (pre ++ swapHeadLast M (q ++ [z])).take m = pre ++ z :: q := by
        simp only [swapHeadLast, List.reverse_append, List.reverse_singleton,
          List.reverse_reverse, List.singleton_append]
        rw [show pre ++ z :: (q ++ [M]) = (pre ++ z :: q) ++ [M] by
          simp only [List.append_assoc, List.cons_append]]
        rw [← hlenL, List.take_left]
      have hpreq : pre.length + 1 + q.length = m := by
        have h := hlenL
        simp only [List.length_append, List.length_cons] at h
        omega
      rw [swapFirstMaxToLast]
      change ((swapFirstLast M ds).take m).getD i 0 = _
      rw [hds, swapFirstLast_append _ hpre]
      change ((pre ++ swapHeadLast M (q ++ [z])).take m).getD i 0 = _
      rw [hres]
      rcases Nat.lt_trichotomy i pre.length with hi | hi | hi
      · have hfix : Equiv.swap k (Fin.last m) i.castSucc = i.castSucc := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, k, hkpre] at hv
            omega
          · exact Fin.castSucc_ne_last i
        rw [List.getD_append _ _ _ _ hi, hfix]
        calc
          pre.getD i 0 = ds.getD i 0 := by
            rw [hds, List.getD_append _ _ _ _ hi]
          _ = ω i.castSucc := by
            simpa only [ds, Fin.val_castSucc] using getD_ofFn_apply ω i.castSucc
      · have hik : i.castSucc = k := by
          apply Fin.ext
          simp only [Fin.val_castSucc, k, hkpre, hi]
        have hzlast : ω (Fin.last m) = z := by
          have hzget : ds.getD m 0 = z := by
            rw [hds, List.getD_append_right _ _ _ _ (by omega)]
            have ht : m - pre.length = q.length + 1 := by omega
            rw [ht, List.getD_cons_succ, List.getD_append_right _ _ _ _ (le_refl _)]
            simp
          have hraw : ds.getD m 0 = ω (Fin.last m) := by
            simpa only [ds, Fin.val_last] using getD_ofFn_apply ω (Fin.last m)
          exact hraw.symm.trans hzget
        rw [List.getD_append_right _ _ _ _ (by omega), hik, Equiv.swap_apply_left]
        simp only [hi, Nat.sub_self, List.getD_cons_zero, hzlast]
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show i - pre.length ≠ 0 by omega)
        have hfix : Equiv.swap k (Fin.last m) i.castSucc = i.castSucc := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, k, hkpre] at hv
            omega
          · exact Fin.castSucc_ne_last i
        rw [List.getD_append_right _ _ _ _ (by omega), ht, List.getD_cons_succ, hfix]
        calc
          q.getD t 0 = ds.getD i 0 := by
            rw [hds, List.getD_append_right _ _ _ _ (by omega)]
            have ht' : i - pre.length = t + 1 := by omega
            rw [ht', List.getD_cons_succ]
            rw [List.getD_append _ _ _ _ (show t < q.length by omega)]
          _ = ω i.castSucc := by
            simpa only [ds, Fin.val_castSucc] using getD_ofFn_apply ω i.castSucc


/-- The conditional bridge law at an exact sum endpoint. -/
noncomputable def sumLaw (μ : Measure ℕ) (n x : ℕ) : Measure (Fin n → ℕ) :=
  (Measure.pi fun _ : Fin n => μ)[| {ω | ∑ i, ω i = x}]

lemma cond_pi_sum_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] {n x : ℕ}
    (ω : Fin n → ℕ) :
    sumLaw μ n x {ω} =
      Set.indicator {ω : Fin n → ℕ | ∑ i, ω i = x}
        (fun ω => (∏ i, μ {ω i}) / (Measure.pi fun _ : Fin n => μ)
          {ω | ∑ i, ω i = x}) ω := by
  unfold sumLaw
  rw [cond_apply (Set.to_countable _).measurableSet]
  by_cases h : ∑ i, ω i = x
  · have hmem : ω ∈ {ω : Fin n → ℕ | ∑ i, ω i = x} := h
    rw [Set.indicator_of_mem hmem, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem),
      Measure.pi_singleton, ENNReal.div_eq_inv_mul]
  · have hmem : ω ∉ {ω : Fin n → ℕ | ∑ i, ω i = x} := h
    rw [Set.indicator_of_notMem hmem, Set.inter_singleton_eq_empty.mpr hmem, measure_empty, mul_zero]

lemma sumLaw_atom_rotation (μ : Measure ℕ) [IsProbabilityMeasure μ] {n x : ℕ}
    (ω : Fin n → ℕ) :
    sumLaw μ n x {countRotationEquiv n ω} = sumLaw μ n x {ω} := by
  rw [cond_pi_sum_singleton (μ := μ) (n := n) (x := x),
    cond_pi_sum_singleton (μ := μ) (n := n) (x := x)]
  by_cases hω : ∑ i, ω i = x
  · have hrot : ∑ i, countRotationEquiv n ω i = x := by
      rw [countRotationEquiv_sum]; exact hω
    have hmrot : countRotationEquiv n ω ∈ {ω : Fin n → ℕ | ∑ i, ω i = x} := hrot
    have hm : ω ∈ {ω : Fin n → ℕ | ∑ i, ω i = x} := hω
    rw [Set.indicator_of_mem hmrot, Set.indicator_of_mem hm, countRotationEquiv_prod]
  · have hrot : ¬ ∑ i, countRotationEquiv n ω i = x := by
      rw [countRotationEquiv_sum]; exact hω
    have hmrot : countRotationEquiv n ω ∉ {ω : Fin n → ℕ | ∑ i, ω i = x} := hrot
    have hm : ω ∉ {ω : Fin n → ℕ | ∑ i, ω i = x} := hω
    rw [Set.indicator_of_notMem hmrot, Set.indicator_of_notMem hm]

lemma sumLaw_map_rotation (μ : Measure ℕ) [IsProbabilityMeasure μ] (n x : ℕ) :
    (sumLaw μ n x).map (countRotationEquiv n) = sumLaw μ n x :=
  map_equiv_eq_of_atoms (countRotationEquiv n) _ (sumLaw_atom_rotation μ)

lemma sumLaw_rotation_event (μ : Measure ℕ) [IsProbabilityMeasure μ] (n x : ℕ)
    (A : Set (Fin n → ℕ)) :
    sumLaw μ n x {ω | countRotationEquiv n ω ∈ A} = sumLaw μ n x A := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  calc
    _ = ((sumLaw μ n x).map (countRotationEquiv n)) A :=
      (Measure.map_apply (measurable_of_countable _) hA).symm
    _ = _ := congrArg (fun ν : Measure (Fin n → ℕ) => ν A) (sumLaw_map_rotation μ n x)

lemma swap_take_delete_event_sum (μ : Measure ℕ) [IsProbabilityMeasure μ] {n x : ℕ}
    (Q : List ℕ → Prop) :
    sumLaw μ n x {ω | Q ((swapFirstMaxToLast (List.ofFn ω)).take (n - 1))} =
      sumLaw μ n x {ω | Q (deleteMaxCounts (List.ofFn ω))} := by
  let A : Set (Fin n → ℕ) := {ω | Q ((swapFirstMaxToLast (List.ofFn ω)).take (n - 1))}
  have hinv := sumLaw_rotation_event μ n x A
  have hpre : {ω : Fin n → ℕ | countRotationEquiv n ω ∈ A} =
      {ω | Q (deleteMaxCounts (List.ofFn ω))} := by
    ext ω
    change Q ((swapFirstMaxToLast (List.ofFn (countRotationEquiv n ω))).take (n - 1)) ↔ _
    rw [ofFn_countRotationEquiv]
    by_cases hn : n = 0
    · subst n
      simp [deleteMaxCounts, listMaxDegree, swapFirstMaxToLast]
    · have hne : List.ofFn ω ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_ofFn, List.length_nil] at hlen
        exact hn hlen
      have hd : (swapFirstMaxToLast (rotateAfterFirstMax (List.ofFn ω))).take (n - 1) =
          deleteMaxCounts (List.ofFn ω) := by
        simpa only [List.length_ofFn] using take_swap_rotate_eq_delete hne
      rw [hd]
      rfl
  rw [hpre] at hinv
  exact hinv.symm

lemma map_swap_take_eq_map_delete_sum (μ : Measure ℕ) [IsProbabilityMeasure μ] {n x : ℕ}
    [MeasurableSpace (List ℕ)] :
    (sumLaw μ n x).map (fun ω => (swapFirstMaxToLast (List.ofFn ω)).take (n - 1)) =
      (sumLaw μ n x).map (fun ω => deleteMaxCounts (List.ofFn ω)) := by
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA,
    Measure.map_apply (measurable_of_countable _) hA]
  exact swap_take_delete_event_sum μ (fun ds => ds ∈ A)

lemma map_swappedIncrements_eq_deleted_sum (μ : Measure ℕ) [IsProbabilityMeasure μ] {n x : ℕ} :
    (sumLaw μ n x).map (swappedIncrements n) = (sumLaw μ n x).map (deletedIncrements n) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  let f : List ℕ → (Fin (n - 1) → ℤ) := fun ds i => (ds.getD i 0 : ℤ) - 1
  have hf : Measurable f := measurable_of_countable _
  have hdel : deletedIncrements n = f ∘ (fun ω => deleteMaxCounts (List.ofFn ω)) := by
    funext ω i
    rw [deletedIncrements_eq_getD_sub_one]
    rfl
  have hswap : swappedIncrements n =
      f ∘ (fun ω => (swapFirstMaxToLast (List.ofFn ω)).take (n - 1)) := by
    funext ω i
    rfl
  rw [hdel, hswap, ← Measure.map_map hf (measurable_of_countable _),
    ← Measure.map_map hf (measurable_of_countable _), map_swap_take_eq_map_delete_sum]

lemma alSwapDrop_centeredCountVector {n : ℕ} (γ : ℝ) (ω : Fin n → ℕ) :
    alSwapDrop n (centeredCountVector γ ω) = integerCentering γ (swappedIncrements n ω) := by
  cases n with
  | zero =>
    funext i
    exact i.elim0
  | succ m =>
    funext i
    change ((ω (Equiv.swap
      (BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex (centeredCountVector γ ω))
      (Fin.last m) i.castSucc) : ℝ) - 1 + γ) = _
    rw [firstMaxIndex_centeredCountVector]
    simp only [integerCentering, swappedIncrements, swapResidualCounts, Nat.add_sub_cancel]
    rw [getD_swapFirstMaxToLast]
    push_cast
    ring

lemma measurable_integerCentering (γ : ℝ) (k : ℕ) :
    Measurable (integerCentering γ (k := k)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_of_countable (fun z : ℤ => (z : ℝ) + γ)).comp (measurable_pi_apply i)

lemma measurable_centeredCountVector (γ : ℝ) (n : ℕ) :
    Measurable (centeredCountVector γ (n := n)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_of_countable (fun k : ℕ => (k : ℝ) - 1 + γ)).comp (measurable_pi_apply i)

lemma deletedIncrements_measurable (n : ℕ) : Measurable (deletedIncrements n) :=
  measurable_of_countable _

lemma swappedIncrements_measurable (n : ℕ) : Measurable (swappedIncrements n) :=
  measurable_of_countable _

lemma cond_map_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (f : α → β) (hf : Measurable f) (B : Set β) (hB : MeasurableSet B) :
    (P.map f)[|B] = (P[|f ⁻¹' B]).map f := by
  ext A hA
  rw [cond_apply hB, Measure.map_apply hf hA, cond_apply (hB.preimage hf),
    Measure.map_apply hf hB, Measure.map_apply hf (hB.inter hA), Set.preimage_inter]

/-- The weighted bridge law applied to ordered maximum deletion is the conditional product
law applied to swap-and-drop. -/
lemma deletedBridgeLaw_eq_alSwapDrop_cond {w : ℕ → ℝ≥0} {x : ℕ → ℕ} (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (n : ℕ) :
    deletedBridgeLaw w x h (mean (stepIntegerMeasure (bd.law : PMF ℕ))) n =
      ((Measure.pi fun _ : Fin n =>
          centeredIncrementLaw (bd.law : PMF ℕ).toMeasure
            (1 - mean (stepIntegerMeasure (bd.law : PMF ℕ))))[|
        {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc
          (endpointDeviation (bd.law : PMF ℕ) x n - 1) (endpointDeviation (bd.law : PMF ℕ) x n)}]).map
        (alSwapDrop n) := by
  classical
  let μ : PMF ℕ := bd.law
  let m : ℝ := mean (stepIntegerMeasure μ)
  let γ : ℝ := 1 - m
  let e : ℝ := endpointDeviation μ x n
  have hpos : ∀ n : ℕ, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) := by
    intro n
    exact (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one bd.radius_pos
      bd.mass_ne_zero bd.mass_ne_top n (x n)).2 (h n)
  -- Step 1: replace original weights by normalized boundary step weights
  have hlaw : WeightedBridge.law w n (x n) (h n) =
      WeightedBridge.law (stepWeights μ) n (x n) (hpos n) := by
    symm
    simpa [μ, BoundaryStep.law, normalizedTiltAt] using
      (weightedLaw_normalizedTilt w zero_lt_one bd.radius_pos bd.mass_ne_zero bd.mass_ne_top
        n (x n) (h n))
  -- Step 2: identify the deleted sequence with integerCentering γ ∘ deletedIncrements
  have hdel_fun : (fun (a : WeightedBridge.Bridge n (x n)) =>
      let residual := BGW.Probability.WordStatistics.deleteMaxCounts (List.ofFn a.val)
      fun (i : Fin (n - 1)) =>
        have hi : (i : ℕ) < residual.length := by
          have hn : n ≠ 0 := by have := i.isLt; omega
          rw [BGW.Probability.WordStatistics.length_deleteMaxCounts (by simp [hn]), List.length_ofFn]
          exact i.isLt
        (residual[i.val] : ℝ) - m) =
      fun a => integerCentering γ (deletedIncrements n a.val) := by
    funext a i
    dsimp [integerCentering, γ, deletedIncrements, deletedMaximumWord]
    have hne : List.ofFn a.val ≠ [] := by
      have hn : n ≠ 0 := by
        have := i.isLt
        omega
      simp [hn]
    have hlen : (deleteMaxCounts (List.ofFn a.val)).length = n - 1 := by
      simpa only [List.length_ofFn] using length_deleteMaxCounts hne
    have hi : (i : ℕ) < (deleteMaxCounts (List.ofFn a.val)).length := by
      rw [hlen]; exact i.isLt
    have hmap : ((deleteMaxCounts (List.ofFn a.val)).map (fun d : ℕ => (d : ℤ) - 1)).getD i 0 =
        ((deleteMaxCounts (List.ofFn a.val))[i.val] : ℤ) - 1 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    rw [hmap]
    push_cast
    ring
  -- Step 3: rewrite deletedBridgeLaw as a pushforward of sumLaw
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  let _ : MeasurableSingletonClass (WeightedBridge.Bridge n (x n)) := inferInstance
  have hstep1 : deletedBridgeLaw w x h m n =
      ((WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).map
        (fun a : WeightedBridge.Bridge n (x n) =>
          integerCentering γ (deletedIncrements n a.val))).toMeasure := by
    rw [deletedBridgeLaw, ← hlaw, hdel_fun]
  have hstep1' : ((WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure.map
        (fun a : WeightedBridge.Bridge n (x n) =>
          integerCentering γ (deletedIncrements n a.val))) =
      ((WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).map
        (fun a : WeightedBridge.Bridge n (x n) =>
          integerCentering γ (deletedIncrements n a.val))).toMeasure := by
    exact PMF.toMeasure_map (fun a : WeightedBridge.Bridge n (x n) =>
      integerCentering γ (deletedIncrements n a.val))
      (WeightedBridge.law (stepWeights μ) n (x n) (hpos n))
      (measurable_of_countable _)
  have hmeas_del : Measurable (fun ω : Fin n → ℕ => integerCentering γ (deletedIncrements n ω)) :=
    (measurable_integerCentering γ (n - 1)).comp (deletedIncrements_measurable n)
  have hstep2 : ((WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure.map
        (fun a : WeightedBridge.Bridge n (x n) =>
          integerCentering γ (deletedIncrements n a.val))) =
      (sumLaw μ.toMeasure n (x n)).map
        (fun ω : Fin n → ℕ => integerCentering γ (deletedIncrements n ω)) := by
    have hmap : (fun a : WeightedBridge.Bridge n (x n) =>
          integerCentering γ (deletedIncrements n a.val)) =
        (fun ω : Fin n → ℕ => integerCentering γ (deletedIncrements n ω)) ∘
          (fun a : WeightedBridge.Bridge n (x n) => a.val) := rfl
    rw [hmap, ← Measure.map_map hmeas_del (measurable_of_countable _)]
    rw [weightedLaw_map_val_eq_cond_pi μ n (x n) (hpos n)]
    rfl
  have hstep3 : (sumLaw μ.toMeasure n (x n)).map
        (fun ω : Fin n → ℕ => integerCentering γ (deletedIncrements n ω)) =
      (sumLaw μ.toMeasure n (x n)).map
        (fun ω : Fin n → ℕ => integerCentering γ (swappedIncrements n ω)) := by
    have hmap : (fun ω : Fin n → ℕ => integerCentering γ (deletedIncrements n ω)) =
        integerCentering γ ∘ deletedIncrements n := rfl
    have hmap' : (fun ω : Fin n → ℕ => integerCentering γ (swappedIncrements n ω)) =
        integerCentering γ ∘ swappedIncrements n := rfl
    rw [hmap, hmap', ← Measure.map_map (measurable_integerCentering γ (n - 1))
      (deletedIncrements_measurable n), ← Measure.map_map (measurable_integerCentering γ (n - 1))
      (swappedIncrements_measurable n), map_swappedIncrements_eq_deleted_sum]
  have hstep4 : (sumLaw μ.toMeasure n (x n)).map
        (fun ω : Fin n → ℕ => integerCentering γ (swappedIncrements n ω)) =
      ((sumLaw μ.toMeasure n (x n)).map
        (fun ω : Fin n → ℕ => centeredCountVector γ ω)).map (alSwapDrop n) := by
    have hfun : (fun ω : Fin n → ℕ => integerCentering γ (swappedIncrements n ω)) =
        alSwapDrop n ∘ centeredCountVector γ := by
      funext ω
      exact (alSwapDrop_centeredCountVector γ ω).symm
    rw [hfun, ← Measure.map_map (al_alSwapDrop_measurable n) (measurable_centeredCountVector γ n)]
  have hstep5 : ((sumLaw μ.toMeasure n (x n)).map (centeredCountVector γ)) =
      (Measure.pi fun _ : Fin n => centeredIncrementLaw μ.toMeasure γ)[|
        {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc (e - 1) e}] := by
    unfold sumLaw
    have hB : MeasurableSet {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc (e - 1) e} :=
      measurableSet_Ioc.preimage (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
    have hpre : centeredCountVector γ ⁻¹' {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc (e - 1) e} =
        {ω : Fin n → ℕ | ∑ i, ω i = x n} := by
      rw [show e = (x n : ℝ) - n + γ * n by
        dsimp [e, endpointDeviation, γ, m]
        ring]
      exact centeredCountVector_preimage_window (γ := γ) (n := n) (x := x n)
    rw [← hpre, ← cond_map_preimage (Measure.pi fun _ : Fin n => μ.toMeasure)
      (centeredCountVector γ) (measurable_centeredCountVector γ n) _ hB]
    have hpi : (Measure.pi fun _ : Fin n => μ.toMeasure).map (centeredCountVector γ) =
        Measure.pi fun _ : Fin n => centeredIncrementLaw μ.toMeasure γ := by
      change (Measure.pi fun _ : Fin n => μ.toMeasure).map
          (fun x i => (x i : ℝ) - 1 + γ) =
        Measure.pi fun _ : Fin n => μ.toMeasure.map (fun k : ℕ => (k : ℝ) - 1 + γ)
      exact Measure.pi_map_pi (μ := fun _ : Fin n => μ.toMeasure)
        (f := fun _ : Fin n => fun k : ℕ => (k : ℝ) - 1 + γ)
        (fun _ => (measurable_of_countable _).aemeasurable)
    rw [hpi]
  calc
    deletedBridgeLaw w x h m n =
        ((WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure.map
          (fun a : WeightedBridge.Bridge n (x n) =>
            integerCentering γ (deletedIncrements n a.val))) := by
      rw [hstep1]; exact hstep1'.symm
    _ = (sumLaw μ.toMeasure n (x n)).map
          (fun ω : Fin n → ℕ => integerCentering γ (deletedIncrements n ω)) := hstep2
    _ = (sumLaw μ.toMeasure n (x n)).map
          (fun ω : Fin n → ℕ => integerCentering γ (swappedIncrements n ω)) := hstep3
    _ = ((sumLaw μ.toMeasure n (x n)).map
          (fun ω : Fin n → ℕ => centeredCountVector γ ω)).map (alSwapDrop n) := hstep4
    _ = ((Measure.pi fun _ : Fin n => centeredIncrementLaw μ.toMeasure γ)[|
          {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc (e - 1) e}]).map (alSwapDrop n) := by
        rw [hstep5]


lemma centeredIncrementLaw_eq_map_stepIntegerMeasure (p : PMF ℕ) (m : ℝ) :
    centeredIncrementLaw p.toMeasure (1 - m) =
      (stepIntegerMeasure p).map (fun z : ℤ => (z : ℝ) + (-m)) := by
  rw [centeredIncrementLaw, stepIntegerMeasure, Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _)]
  congr 1
  funext k
  simp only [Function.comp_apply]
  push_cast
  ring

end BiconditionedTreesMaps.Condensation
