module

public import BiconditionedTreesMaps.Proofs.CondensationPathResidual
public import BGW.Probability.RealWalkMaximal
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Maximal partial-sum inputs for condensation paths -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace BiconditionedTreesMaps.CondensationPath

open BGW.Probability.RealWalk

lemma sum_fin_prefixVec (ω : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), prefixVec m ω i) =
      partialSum ω k := by
  classical
  change (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), ω (i : ℕ)) = _
  rw [Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i => if i < k then ω i else 0) m]
  rw [partialSum]
  symm
  calc
    (∑ i ∈ Finset.range k, ω i) =
        ∑ i ∈ Finset.range k, if i < k then ω i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    _ = ∑ i ∈ Finset.range m, if i < k then ω i else 0 := by
      apply Finset.sum_subset (Finset.range_mono hk)
      intro i _ hik
      simp only [Finset.mem_range, not_lt] at hik
      simp [hik]

private lemma ae_eventually_bounded_prefixes (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ => x) ρ) (hmean : ∫ x, x ∂ρ = 0)
    (η : ℝ) (hη : 0 < η) :
    ∀ᵐ ω : ℕ → ℝ ∂(iidLaw ⟨ρ, inferInstance⟩ : Measure (ℕ → ℝ)),
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |partialSum ω k| < η * n := by
  let ν : ProbabilityMeasure ℝ := ⟨ρ, inferInstance⟩
  let P : Measure (ℕ → ℝ) := iidLaw ν
  have hcoord (i : ℕ) :
      IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω : ℕ → ℝ => ω 0) P P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (map_coord ν i).trans (map_coord ν 0).symm⟩
  have hmap : P.map (fun ω : ℕ → ℝ => ω 0) = ρ := map_coord ν 0
  have hint0 : Integrable (fun ω : ℕ → ℝ => ω 0) P := by
    have h : Integrable (fun x : ℝ => x) (P.map (fun ω : ℕ → ℝ => ω 0)) := by
      rw [hmap]
      exact hint
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).1 h
  have hmean0 : ∫ ω : ℕ → ℝ, ω 0 ∂P = 0 := by
    calc
      (∫ ω : ℕ → ℝ, ω 0 ∂P) = ∫ x : ℝ, x ∂(P.map (fun ω : ℕ → ℝ => ω 0)) :=
        (integral_map_of_stronglyMeasurable (μ := P) (φ := fun ω : ℕ → ℝ => ω 0)
          (f := fun x : ℝ => x) (measurable_pi_apply 0)
          measurable_id.stronglyMeasurable).symm
      _ = ∫ x : ℝ, x ∂ρ := by rw [hmap]
      _ = 0 := hmean
  have hlim := strong_law_ae_real (fun i (ω : ℕ → ℝ) => ω i) hint0
    (fun _ _ hne => (iIndepFun_coord ν).indepFun hne) hcoord
  filter_upwards [hlim] with ω hω
  have havg : Tendsto (fun n : ℕ => partialSum ω n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [partialSum, hmean0] using hω
  have habs : Tendsto (fun n : ℕ => |partialSum ω n / (n : ℝ)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using havg.abs
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 habs).2 (η / 2) (half_pos hη))
  let K' := max K 1
  have htail : ∀ᶠ n : ℕ in atTop, ∀ k, K' ≤ k → |partialSum ω k| < η / 2 * k := by
    filter_upwards [] with n k hk
    have hkK : K ≤ k := (le_max_left K 1).trans hk
    have hK'0 : 0 < K' := Nat.zero_lt_of_lt (Nat.zero_lt_one.trans_le (le_max_right K 1))
    have hk0 : 0 < k := hK'0.trans_le hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have h := hK k hkK
    rw [abs_div, abs_of_pos hkR, div_lt_iff₀ hkR] at h
    exact h
  have hhead : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range K', |partialSum ω k| < η * n := by
    rw [Finset.eventually_all]
    intro k _
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_gt_atTop
      |partialSum ω k|
  filter_upwards [htail, hhead, eventually_gt_atTop 0] with n hnt hnh hn
  intro k hkn
  by_cases hk : K' ≤ k
  · have hklt := hnt k hk
    have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hnposR : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      |partialSum ω k| < η / 2 * k := hklt
      _ ≤ η / 2 * n := mul_le_mul_of_nonneg_left hknR (half_pos hη).le
      _ < η * n := by nlinarith
  · exact hnh k (Finset.mem_range.mpr (lt_of_not_ge hk))

private lemma tendsto_maxExceed_natural (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ => x) ρ) (hmean : ∫ x, x ∂ρ = 0)
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => (iidLaw ⟨ρ, inferInstance⟩ : Measure (ℕ → ℝ)).real
      (maxExceed n (η * n))) atTop (𝓝 0) := by
  let P : Measure (ℕ → ℝ) := iidLaw ⟨ρ, inferInstance⟩
  have hae : ∀ᵐ ω : ℕ → ℝ ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ maxExceed n (η * n) := by
    filter_upwards [ae_eventually_bounded_prefixes ρ hint hmean η hη] with ω hω
    filter_upwards [hω] with n hn
    rintro ⟨k, hk, hb⟩
    exact (not_lt_of_ge (hn k hk).le) hb
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (A := ∅) MeasurableSet.empty (fun n => measurableSet_maxExceed n (η * n))
    (by simpa using hae)
  simpa only [measureReal_def, measure_empty, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top P ∅)).comp ht

/-- Functional law of large numbers at scale `n`, in the finite-product formulation. -/
theorem tendsto_pi_maxPrefix_natural (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ => x) ρ) (hmean : ∫ x, x ∂ρ = 0)
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
      {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * n <
        |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
      atTop (𝓝 0) := by
  let ν : ProbabilityMeasure ℝ := ⟨ρ, inferInstance⟩
  let P : Measure (ℕ → ℝ) := iidLaw ν
  apply squeeze_zero (fun _ => measureReal_nonneg) ?_
    (tendsto_maxExceed_natural ρ hint hmean η hη)
  intro n
  let F : Set (Fin (n - 1) → ℝ) := {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * n <
    |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|}
  have hpre : prefixVec (n - 1) ⁻¹' F ⊆ maxExceed n (η * n) := by
    intro ω
    rintro ⟨k, hk, hb⟩
    refine ⟨k, hk.trans (Nat.sub_le n 1), ?_⟩
    rwa [sum_fin_prefixVec (m := n - 1) ω hk] at hb
  have hF : MeasurableSet F := by
    rw [show F = ⋃ k : ℕ, {y : Fin (n - 1) → ℝ | k ≤ n - 1 ∧ η * n <
      |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|} by
      ext y; simp [F]]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ n - 1
    · simpa only [hk, true_and] using measurableSet_lt measurable_const (by fun_prop)
    · simp [hk]
  change (Measure.pi fun _ : Fin (n - 1) => (ν : Measure ℝ)).real F ≤ P.real (maxExceed n (η * n))
  calc
    (Measure.pi fun _ : Fin (n - 1) => (ν : Measure ℝ)).real F =
        P.real (prefixVec (n - 1) ⁻¹' F) := by
      rw [← iidLaw_map_prefix ν (n - 1),
        map_measureReal_apply (measurable_prefixVec (n - 1)) hF]
    _ ≤ P.real (maxExceed n (η * n)) := measureReal_mono hpre

private lemma sumLaw_eq_map_sum (ν : ProbabilityMeasure ℝ) (j : ℕ) :
    (sumLaw ν j : Measure ℝ) =
      (Measure.pi fun _ : Fin j => (ν : Measure ℝ)).map (fun y => ∑ i, y i) := by
  rw [coe_sumLaw, ← iidLaw_map_prefix ν j,
    Measure.map_map (by fun_prop : Measurable (fun y : Fin j → ℝ => ∑ i, y i))
      (measurable_prefixVec j)]
  congr 1
  funext y
  change partialSum y j = ∑ i, prefixVec j y i
  rw [← sum_fin_prefixVec (m := j) y le_rfl]
  simp

private lemma sumLaw_moments (ν : ProbabilityMeasure ℝ)
    (hmean : ∫ x, x ∂(ν : Measure ℝ) = 0) (hmem : MemLp id 2 (ν : Measure ℝ)) (j : ℕ) :
    MemLp id 2 (sumLaw ν j : Measure ℝ) ∧ (∫ x, x ∂(sumLaw ν j : Measure ℝ)) = 0 ∧
      variance id (sumLaw ν j : Measure ℝ) = (j : ℝ) * variance id (ν : Measure ℝ) := by
  let P : Measure (Fin j → ℝ) := Measure.pi fun _ : Fin j => (ν : Measure ℝ)
  let S : (Fin j → ℝ) → ℝ := fun y => ∑ i, y i
  have hcoord (i : Fin j) : MemLp (fun y : Fin j → ℝ => y i) 2 P := by
    change MemLp (fun y : Fin j → ℝ => y i) 2 (Measure.pi fun _ : Fin j => (ν : Measure ℝ))
    simpa only [Function.comp_def, id_eq] using hmem.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin j => (ν : Measure ℝ)) i)
  have hSLp : MemLp S 2 P := memLp_finsetSum _ (fun i _ => hcoord i)
  have hSmeas : Measurable S := by dsimp [S]; fun_prop
  have hlaw : (sumLaw ν j : Measure ℝ) = P.map S := sumLaw_eq_map_sum ν j
  have hid : MemLp id 2 (sumLaw ν j : Measure ℝ) := by
    rw [hlaw, memLp_map_measure_iff measurable_id.aestronglyMeasurable hSmeas.aemeasurable]
    simpa only [Function.comp_def, id_eq] using hSLp
  have hmeanS : (∫ x, x ∂(sumLaw ν j : Measure ℝ)) = 0 := by
    rw [hlaw, integral_map (f := fun x : ℝ => x) hSmeas.aemeasurable
      measurable_id.aestronglyMeasurable]
    change (∫ y : Fin j → ℝ, ∑ i, y i
      ∂(Measure.pi fun _ : Fin j => (ν : Measure ℝ))) = 0
    rw [integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_comp_eval (μ := fun _ : Fin j => (ν : Measure ℝ)) (i := i)
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
    exact hmean
  have hvar : variance id (sumLaw ν j : Measure ℝ) =
      (j : ℝ) * variance id (ν : Measure ℝ) := by
    rw [hlaw, variance_map measurable_id.aemeasurable hSmeas.aemeasurable]
    change variance S P = _
    dsimp [S]
    rw [show (fun y : Fin j → ℝ => ∑ i, y i) =
      ∑ i, fun y : Fin j → ℝ => id (y i) by funext y; simp]
    rw [variance_sum_pi (μ := fun _ : Fin j => (ν : Measure ℝ))
      (X := fun _ : Fin j => id) (fun _ => hmem)]
    simp
  exact ⟨hid, hmeanS, hvar⟩

private lemma sumLaw_tail_le (ν : ProbabilityMeasure ℝ)
    (hmean : ∫ x, x ∂(ν : Measure ℝ) = 0) (hmem : MemLp id 2 (ν : Measure ℝ))
    {R : ℝ} (hR : 0 < R) (j : ℕ) :
    (sumLaw ν j : Measure ℝ).real {x | R < |x|} ≤
      (j : ℝ) * variance id (ν : Measure ℝ) / R ^ 2 := by
  obtain ⟨hLp, hzero, hvar⟩ := sumLaw_moments ν hmean hmem j
  have hsub : {x : ℝ | R < |x|} ⊆ {x | R ≤ |x - ∫ y, y ∂(sumLaw ν j : Measure ℝ)|} := by
    intro x hx
    change R ≤ |x - ∫ y, y ∂(sumLaw ν j : Measure ℝ)|
    rw [hzero, sub_zero]
    exact hx.le
  apply (measureReal_mono hsub).trans
  have hc := meas_ge_le_variance_div_sq hLp hR
  simp only [id_eq] at hc
  rw [hzero, hvar] at hc
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_ofReal (div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (variance_nonneg _ _)) (sq_nonneg _))] at hreal
  simpa only [hzero, sub_zero, measureReal_def, id_eq] using hreal

/-- Finite-variance functional weak law at a scale dominating `√n`. -/
theorem tendsto_pi_maxPrefix_of_finiteVariance (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hmean : ∫ x, x ∂ρ = 0) (hmem : MemLp id 2 ρ)
    {e : ℕ → ℝ} (he : Tendsto (fun n : ℕ => (n : ℝ) / e n ^ 2) atTop (𝓝 0))
    (hepos : ∀ᶠ n : ℕ in atTop, 0 < e n) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
      {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * e n <
        |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
      atTop (𝓝 0) := by
  let ν : ProbabilityMeasure ℝ := ⟨ρ, inferInstance⟩
  let P : Measure (ℕ → ℝ) := iidLaw ν
  let V := variance id ρ
  let C := 4 * V / η ^ 2
  have hsmall : Tendsto (fun n : ℕ => C * ((n : ℝ) / e n ^ 2)) atTop (𝓝 0) := by
    simpa using he.const_mul C
  have htail (n j : ℕ) (hj : j ≤ n - 1) (hen : 0 < e n) :
      (sumLaw ν j : Measure ℝ).real {x | η * e n / 2 < |x|} ≤ C * ((n : ℝ) / e n ^ 2) := by
    have hR : 0 < η * e n / 2 := by positivity
    have hbound := sumLaw_tail_le ν hmean hmem hR j
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.trans (Nat.sub_le n 1)
    calc
      (sumLaw ν j : Measure ℝ).real {x | η * e n / 2 < |x|} ≤
          (j : ℝ) * V / (η * e n / 2) ^ 2 := hbound
      _ ≤ (n : ℝ) * V / (η * e n / 2) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjn (variance_nonneg _ _))
          (sq_nonneg _)
      _ = C * ((n : ℝ) / e n ^ 2) := by
        dsimp [C, V]
        field_simp [hη.ne', hen.ne']
        ring
  have hsafe : ∀ᶠ n : ℕ in atTop, ∀ j ≤ n - 1,
      (1 / 2 : ℝ) ≤ (sumLaw ν j : Measure ℝ).real {x | |x| ≤ η * e n / 2} := by
    filter_upwards [hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), hepos]
      with n hn hen
    intro j hj
    have hcompl : {x : ℝ | |x| ≤ η * e n / 2} = {x | η * e n / 2 < |x|}ᶜ := by
      ext x
      simp
    rw [hcompl, measureReal_compl (measurableSet_lt measurable_const (by fun_prop)),
      probReal_univ]
    have htail' := htail n j hj hen
    linarith
  have hmax : ∀ᶠ n : ℕ in atTop, maxTail ν (n - 1) (η * e n) ≤
      2 * (C * ((n : ℝ) / e n ^ 2)) := by
    filter_upwards [hsafe, hepos] with n hn hen
    have hR : 0 < η * e n / 2 := by positivity
    have hm := maximal_le_two_mul_tail ν (n - 1) (η * e n / 2) hn
    have heq : 2 * (η * e n / 2) = η * e n := by ring
    rw [heq] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (htail n (n - 1) le_rfl hen) (by norm_num))
  have hzero : Tendsto (fun n : ℕ => 2 * (C * ((n : ℝ) / e n ^ 2))) atTop (𝓝 0) := by
    simpa using hsmall.const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hzero
  filter_upwards [hmax] with n hn
  let F : Set (Fin (n - 1) → ℝ) := {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * e n <
    |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|}
  have hpre : prefixVec (n - 1) ⁻¹' F ⊆ maxExceed (n - 1) (η * e n) := by
    intro ω
    rintro ⟨k, hk, hb⟩
    refine ⟨k, hk, ?_⟩
    rwa [sum_fin_prefixVec (m := n - 1) ω hk] at hb
  have hF : MeasurableSet F := by
    rw [show F = ⋃ k : ℕ, {y : Fin (n - 1) → ℝ | k ≤ n - 1 ∧ η * e n <
      |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|} by
      ext y; simp [F]]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ n - 1
    · simpa only [hk, true_and] using measurableSet_lt measurable_const (by fun_prop)
    · simp [hk]
  change (Measure.pi fun _ : Fin (n - 1) => (ν : Measure ℝ)).real F ≤ _
  calc
    (Measure.pi fun _ : Fin (n - 1) => (ν : Measure ℝ)).real F =
        P.real (prefixVec (n - 1) ⁻¹' F) := by
      rw [← iidLaw_map_prefix ν (n - 1),
        map_measureReal_apply (measurable_prefixVec (n - 1)) hF]
    _ ≤ P.real (maxExceed (n - 1) (η * e n)) := measureReal_mono hpre
    _ = maxTail ν (n - 1) (η * e n) := rfl
    _ ≤ 2 * (C * ((n : ℝ) / e n ^ 2)) := hn

end BiconditionedTreesMaps.CondensationPath
