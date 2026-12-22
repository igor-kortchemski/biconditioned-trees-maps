module

public import BiconditionedTreesMaps.Proofs.CondensationPathMaximal
import BGW.Probability.OneLargeJump.RandomJumpBridge
import BGW.StableTrees.RealWalkTightness
import BGW.StableTrees.RealAttractionInteger
import BGW.Skorokhod.ProductPaths
import BGW.Skorokhod.Postcomp

/-! # The one-large-jump path limit for condensation -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.OneLargeJump BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.Attraction.Norming
open BGW.StableTrees.Scalar
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.CondensationPath

open BGW.Probability.RealWalk

/-- The centered real step law has mean zero. -/
theorem integral_centeredLaw_mean_zero (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) :
    (∫ x, x ∂(ν.map (fun z : ℤ => (z : ℝ) + (-mean ν)))) = 0 := by
  rw [integral_map (f := fun x : ℝ => x) (measurable_of_countable _).aemeasurable
    measurable_id.aestronglyMeasurable]
  have heq : (fun z : ℤ => (z : ℝ) + -mean ν) = fun z : ℤ => (z : ℝ) - mean ν := by
    funext z
    ring
  rw [heq, integral_sub hint (integrable_const _), integral_const, probReal_univ]
  simp [mean]

/-- Finite second moments pass to the centered real step law. -/
theorem memLp_centeredLaw_two (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hfin : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    MemLp id 2 (ν.map (fun z : ℤ => (z : ℝ) + (-mean ν))) := by
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  convert (hfin.sub (hint.const_mul (2 * mean ν))).add (integrable_const (mean ν ^ 2)) using 1
  funext z
  simp only [Function.comp_def, id_eq, Pi.sub_apply, Pi.add_apply]
  ring

private lemma scaledSumLaw_centered (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (n : ℕ) :
    (scaledSumLaw ⟨ν.map (fun z : ℤ => (z : ℝ) + (-mean ν)), inferInstance⟩ a n :
      Measure ℝ) = TransformConvergence.centeredScaledWalk ν (mean ν) (a n) n := by
  let ρ : ProbabilityMeasure ℝ := ⟨ν.map (fun z : ℤ => (z : ℝ) + (-mean ν)), inferInstance⟩
  change (Measure.map (fun x : ℝ => x / a n)
    (sumLaw ρ n : Measure ℝ)) = _
  rw [RealWalk.coe_sumLaw,
    Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x / a n))
      (measurable_partialSum n),
    show (fun x : ℝ => x / a n) ∘ (fun ω : ℕ → ℝ => partialSum ω n) =
      (fun y : Fin n → ℝ => (∑ i, y i) / a n) ∘ RealWalk.prefixVec n by
      funext ω
      change (partialSum ω n) / a n = (∑ i, RealWalk.prefixVec n ω i) / a n
      congr 1
      rw [← sum_fin_prefixVec (m := n) ω le_rfl]
      simp,
    ← Measure.map_map (by fun_prop : Measurable (fun y : Fin n → ℝ => (∑ i, y i) / a n))
      (measurable_prefixVec n),
    RealWalk.iidLaw_map_prefix]
  change (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + (-mean ν))).map
    (fun y => (∑ i, y i) / a n) = _
  exact Condensation.pi_map_centered_sum ν n (mean ν) (a n)

/-- Integer stable attraction becomes real stable attraction after centering at the mean. -/
theorem isRealStableAttracted_centered (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ : ℝ} {a : ℕ → ℝ} (h : IsStableAttracted ν θ (mean ν) a) :
    IsRealStableAttracted ⟨ν.map (fun z : ℤ => (z : ℝ) + (-mean ν)), inferInstance⟩ θ a := by
  obtain ⟨Q, hL, hconv⟩ := h.tendsto_centeredScaledWalkProb
  have hQ : Q = stableLaw θ := by
    apply ProbabilityMeasure.toMeasure_injective
    exact eq_stableLaw_of_laplace h.alpha_mem hL
  refine ⟨h.alpha_mem, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := h.pos
    exact eventually_ge_atTop N |>.mono hN
  · rw [← hQ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    apply ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) f).congr'
    filter_upwards [] with n
    exact congrArg (fun μ : Measure ℝ => ∫ ω, f ω ∂μ) (scaledSumLaw_centered ν a n).symm

/-- Attracted stable norming gives the maximal-prefix input at every larger scale. -/
theorem tendsto_pi_maxPrefix_of_stableAttracted
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {θ : ℝ} {a e : ℕ → ℝ}
    (hattr : IsStableAttracted ν θ (mean ν) a)
    (he : Tendsto (fun n => e n / a n) atTop atTop) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      (Measure.pi fun _ : Fin (n - 1) => ν.map (fun z : ℤ => (z : ℝ) + (-mean ν))).real
        {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * e n <
          |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
      atTop (𝓝 0) := by
  let ρ : ProbabilityMeasure ℝ := ⟨ν.map (fun z : ℤ => (z : ℝ) + (-mean ν)), inferInstance⟩
  have hreal : IsRealStableAttracted ρ θ a := isRealStableAttracted_centered ν hattr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hKpos, N, hK⟩ := hreal.horizon_max_tight zero_lt_one (ε / 2) (half_pos hε)
  have hlarge : ∀ᶠ n : ℕ in atTop, K * a n < η * e n := by
    have hq := he.eventually_ge_atTop (K / η + 1)
    filter_upwards [hq, (TransformConvergence.tendsto_atTop ν hattr).eventually_gt_atTop 0]
      with n hn han
    have hn' := (le_div_iff₀ han).mp hn
    have heq : (K / η + 1) * a n * η = K * a n + η * a n := by
      field_simp [hη.ne']
    have hle := mul_le_mul_of_nonneg_right hn' hη.le
    rw [heq] at hle
    nlinarith [mul_pos hη han]
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hlarge
  refine ⟨max N N', fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnN' : N' ≤ n := (le_max_right _ _).trans hn
  have htail := hK n hnN
  have htail' : maxTail ρ n (K * a n) ≤ ε / 2 := by
    simpa only [mul_one, Nat.floor_natCast] using htail
  have hmono : maxTail ρ n (η * e n) ≤ maxTail ρ n (K * a n) :=
    maxTail_anti_threshold ρ n (hN' n hnN').le
  have hrealTail : maxTail ρ n (η * e n) ≤ ε / 2 := hmono.trans htail'
  let F : Set (Fin (n - 1) → ℝ) := {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * e n <
    |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|}
  have hpre : prefixVec (n - 1) ⁻¹' F ⊆ maxExceed n (η * e n) := by
    intro ω
    rintro ⟨k, hk, hb⟩
    refine ⟨k, hk.trans (Nat.sub_le n 1), ?_⟩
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
  have hle : (Measure.pi fun _ : Fin (n - 1) => (ρ : Measure ℝ)).real F ≤
      maxTail ρ n (η * e n) := by
    calc
      (Measure.pi fun _ : Fin (n - 1) => (ρ : Measure ℝ)).real F =
          (iidLaw ρ : Measure (ℕ → ℝ)).real (prefixVec (n - 1) ⁻¹' F) := by
        rw [← iidLaw_map_prefix ρ (n - 1),
          map_measureReal_apply (measurable_prefixVec (n - 1)) hF]
      _ ≤ (iidLaw ρ : Measure (ℕ → ℝ)).real (maxExceed n (η * e n)) :=
        measureReal_mono hpre
      _ = maxTail ρ n (η * e n) := rfl
  change dist ((Measure.pi fun _ : Fin (n - 1) => (ρ : Measure ℝ)).real F) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (hle.trans hrealTail).trans_lt (half_lt_self hε)

/-- The endpoint deviation tends to infinity in the condensation regime. -/
theorem tendsto_endpointDeviation_atTop (p : PMF ℕ) (x : ℕ → ℕ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (hdev : Tendsto (fun n => endpointDeviation p x n / r n) atTop atTop) :
    Tendsto (endpointDeviation p x) atTop atTop := by
  apply (hdev.atTop_mul_atTop₀ hr).congr'
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  field_simp

/-- Transfer a scale comparison from `r` to an equivalent norming `a`. -/
theorem tendsto_div_atTop_of_norming_ratio {e a r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hratio : Tendsto (fun n => a n / r n) atTop (𝓝 1))
    (he : Tendsto (fun n => e n / r n) atTop atTop) :
    Tendsto (fun n => e n / a n) atTop atTop := by
  have hinv : Tendsto (fun n => r n / a n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hratio.inv₀ one_ne_zero
  have hprod := Tendsto.pos_mul_atTop zero_lt_one hinv he
  apply hprod.congr'
  filter_upwards [hratio.eventually_ne one_ne_zero, hr.eventually_gt_atTop 0] with n han hrn
  have ha : a n ≠ 0 := by
    intro hzero
    apply han
    simp [hzero]
  field_simp

end BiconditionedTreesMaps.CondensationPath
