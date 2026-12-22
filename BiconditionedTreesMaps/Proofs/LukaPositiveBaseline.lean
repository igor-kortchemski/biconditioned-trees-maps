module

public import BiconditionedTreesMaps.Proofs.LukaNegativeRows
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Compatible baselines at skipped lengths in the condensation regime. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.StableTrees.Attraction
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace BiconditionedTreesMaps.LukaPositive

private theorem scale_above_threshold {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hsub : Tendsto (fun n => r n / (n : ℝ)) atTop (𝓝 0)) (c : ℝ) :
    ∃ g : ℕ → ℝ, Tendsto g atTop atTop ∧
      Tendsto (fun n => g n / n) atTop (𝓝 0) ∧ Tendsto (fun n => g n / r n) atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, Real.sqrt (c * (n : ℝ) * Real.log (n : ℝ)) ≤ g n / 2) := by
  let d (n : ℕ) := Real.sqrt (c * (n : ℝ) * Real.log (n : ℝ))
  have hd : Tendsto (fun n => d n / n) atTop (𝓝 0) := by
    have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht := (hlog.const_mul c).sqrt
    simp only [mul_zero, Real.sqrt_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    change Real.sqrt (c * (Real.log (n : ℝ) ^ 1 / (1 * (n : ℝ) + 0))) = d n / n
    rw [pow_one, one_mul, add_zero]
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn))
    by_cases hc : 0 ≤ c
    · have hnum := mul_nonneg (mul_nonneg hc hn'.le) hlog0
      have he : c * (Real.log (n : ℝ) / n) = (c * (n : ℝ) * Real.log (n : ℝ)) / n ^ 2 := by
        field_simp [hn'.ne']
      rw [he, Real.sqrt_div hnum, Real.sqrt_sq hn'.le]
    · have hnum := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hn'.le) hlog0
      rw [Real.sqrt_eq_zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (div_nonneg hlog0 hn'.le))]
      simp [d, Real.sqrt_eq_zero_of_nonpos hnum]
  let R (n : ℕ) := max (r n) (d n)
  have hR : Tendsto R atTop atTop := tendsto_atTop_mono' _ (Eventually.of_forall fun _ => le_max_left _ _) hr
  have hRsub : Tendsto (fun n => R n / (n : ℝ)) atTop (𝓝 0) := by
    have hh := hsub.max hd
    rw [max_self] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact max_div_div_right (Nat.cast_nonneg n) _ _
  obtain ⟨g, hg, hgn, hgr⟩ := LukaNegative.exists_intermediate_scale hR hRsub
  refine ⟨g, hg, hgn, ?_, ?_⟩
  · refine tendsto_atTop_mono' _ ?_ hgr
    filter_upwards [hr.eventually_gt_atTop 0, hg.eventually_gt_atTop 0] with n hn hgn
    exact div_le_div_of_nonneg_left hgn.le hn (le_max_left _ _)
  · filter_upwards [hgr.eventually_ge_atTop 2, hR.eventually_gt_atTop 0] with n hn hnR
    have hh := (le_div_iff₀ hnR).mp hn
    have hh' : d n ≤ R n := le_max_right _ _
    change d n ≤ g n / 2
    linarith

private theorem boundary_mean_above_minimum {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (a : ℕ) (hmin : ∀ k, 0 < w k → a ≤ k)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law)) :
    (a : ℝ) < mean (stepIntegerMeasure bd.law) := by
  let p := bd.law
  have hatom (k : ℕ) : p k ≠ 0 ↔ 0 < w k := by
    change normalizedStepLaw (tilt w 1 ρ) bd.mass_ne_zero bd.mass_ne_top k ≠ 0 ↔ _
    rw [normalizedStepLaw_apply, ENNReal.div_ne_zero]
    simp [tilt, bd.mass_ne_top, bd.radius_pos.ne', pos_iff_ne_zero]
  let f (k : ℕ) := (k : ℝ) - a
  change Integrable (fun z : ℤ => (z : ℝ)) (Measure.map (fun k : ℕ => (k : ℤ)) p.toMeasure)
    at hint
  rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable] at hint
  have hint' : Integrable (fun k : ℕ => (k : ℝ)) p.toMeasure := by
    convert hint using 1
    funext k
    exact (Int.cast_natCast k).symm
  have hi : Integrable f p.toMeasure := by
    exact hint'.sub (integrable_const (a : ℝ))
  have hnn : 0 ≤ᵐ[p.toMeasure] f := by
    change ∀ᵐ k ∂p.toMeasure, 0 ≤ f k
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
    intro k hk hkn
    change p k ≠ 0 at hk
    have hh := hmin k ((hatom k).mp hk)
    exact hkn (sub_nonneg.mpr (by exact_mod_cast hh))
  obtain ⟨k, hk, hw⟩ := LukaBoundaryCompress.exists_pos_weight_above_of_boundaryStep bd a
  have hpm : 0 < p.toMeasure (Function.support f) := by
    have hmem : {k} ⊆ Function.support f := by
      intro j hj
      have hj' : j = k := hj
      rw [hj']
      exact (sub_pos.mpr (by exact_mod_cast hk : (a : ℝ) < k)).ne'
    apply lt_of_lt_of_le _ (measure_mono hmem)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact pos_iff_ne_zero.mpr ((hatom k).mpr hw)
  have hh := (integral_pos_iff_support_of_nonneg_ae hnn hi).mpr hpm
  rw [show (∫ k, f k ∂p.toMeasure) = mean (stepIntegerMeasure p) - a from ?_] at hh
  · exact sub_pos.mp hh
  · unfold f mean stepIntegerMeasure
    rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
    rw [integral_sub hint' (integrable_const _)]
    simp


/-- The skipped lengths can be filled with compatible endpoints whose excess
dominates both the stable norming and any fixed logarithmic threshold. -/
theorem exists_positive_baseline {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (hspan : WeightSpanOne w)
    {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r) (c : ℝ) :
    ∃ x : ℕ → ℕ, CompatibleBridges w x ∧
      Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop,
        Real.sqrt (c * (n : ℝ) * Real.log (n : ℝ)) ≤ endpointDeviation bd.law x n := by
  obtain ⟨g, hg, hgn, hgr, hgth⟩ := scale_above_threshold hr.1
    (LukaBoundary.stableNorming_div_length bd hst hr) c
  have hex : ∃ k, 0 < w k := by
    obtain ⟨k, _, hk⟩ := LukaBoundaryCompress.exists_pos_weight_above_of_boundaryStep bd 0
    exact ⟨k, hk⟩
  let a := Nat.find hex
  have hmin (k : ℕ) (hk : 0 < w k) : a ≤ k := Nat.find_min' hex hk
  let μ := mean (stepIntegerMeasure bd.law)
  have ha : (a : ℝ) < μ := boundary_mean_above_minimum bd a hmin hst.1.2.2.1
  obtain ⟨k, hk, hw⟩ := LukaBoundaryCompress.exists_pos_weight_above_of_boundaryStep bd (a + ⌊μ⌋₊ + 1)
  have hak : a ≤ k := hmin k hw
  have hμk : μ < (k : ℝ) := (Nat.lt_floor_add_one μ).trans_le
    (by exact_mod_cast (show ⌊μ⌋₊ + 1 ≤ k by omega))
  obtain ⟨x, hx, hlim⟩ := LukaBoundary.exists_compatible_baseline
    (b := k - a) (Nat.find_spec hex) (by rwa [Nat.add_sub_of_le hak]) hmin hspan ha
    (by rwa [Nat.cast_sub hak, add_sub_cancel]) hg hgn 1
  change Tendsto (fun n => endpointDeviation bd.law x n / g n) atTop (𝓝 1) at hlim
  refine ⟨x, hx, ?_, ?_⟩
  · refine (hlim.pos_mul_atTop zero_lt_one hgr).congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  · filter_upwards [hgth, hg.eventually_gt_atTop 0,
      hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n h hn hn'
    have hbound := (lt_div_iff₀ hn).mp hn'
    linarith

end BiconditionedTreesMaps.LukaPositive
