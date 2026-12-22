module

public import BiconditionedTreesMaps.Proofs.MapsStableProfile
import BiconditionedTreesMaps.Proofs.LukaBoundaryDrift
import BiconditionedTreesMaps.Proofs.LukaBoundaryJumps
import BGW.StableTrees.StablePositiveJumps
import BGW.StableTrees.StableBridgeMinimum
import BGW.Skorokhod.ContinuousEmbedding
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxScaling
import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquares

/-! Strict positivity of the squared-jump limit in the stable regime. -/

public section

set_option autoImplicit false

open BGW.Skorokhod BGW.StableTrees BGW.Probability.BridgeConvergence
open MeasureTheory Filter Set
open scoped NNReal Topology

namespace BiconditionedTreesMaps.MapsStable

open LukaBoundary

private theorem not_continuous_restrict_of_local_jump {T s : ℝ≥0}
    (f : DLoc) (hs : 0 < s) (hsT : s ≤ T)
    (hj : Function.leftLim f.val s < f.val s) :
    ¬ Continuous (DLoc.restrict T f) := by
  intro hc
  let t : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.property, hsT⟩
  let inc : Icc (0 : ℝ) (T : ℝ) → ℝ≥0 := fun u => ⟨u, u.property.1⟩
  have hi : Continuous inc := continuous_subtype_val.subtype_mk _
  have hleft : Tendsto inc (𝓝[<] t) (𝓝[<] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact hi.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hu
  let hne : (𝓝[<] t).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨⟨0, le_rfl, T.property⟩, hs⟩
  have hf : Tendsto (DLoc.restrict T f) (𝓝[<] t) (𝓝 (Function.leftLim f.val s)) :=
    (f.property.tendsto_nhdsLT_leftLim s).comp hleft
  have he := tendsto_nhds_unique hf (hc.continuousAt.continuousWithinAt (x := t))
  exact hj.ne he

private theorem measurableSet_discontinuous_path {T : ℝ} :
    MeasurableSet {f : D T ℝ | ¬ Continuous f} := by
  have he : {f : D T ℝ | Continuous f} = range ofContinuous := by
    ext f
    constructor
    · intro hf
      exact ⟨⟨f, hf⟩, by ext t; rfl⟩
    · rintro ⟨g, rfl⟩
      exact g.continuous
  exact (he ▸ isClosedEmbedding_ofContinuous.isClosed_range.measurableSet :
    MeasurableSet {f : D T ℝ | Continuous f}).compl

private theorem ae_not_continuous_centeredStableBridge {α : ℝ} (hα : 1 < α ∧ α < 2)
    (pin : ℝ) : ∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw α pin : Measure (D 1 ℝ)), ¬ Continuous f := by
  let T : ℝ≥0 := 1 / 2
  have hT : 0 < T := by norm_num [T]
  have hT1 : (T : ℝ) < 1 := by norm_num [T]
  have hα' : 1 < α ∧ α ≤ 2 := ⟨hα.1, hα.2.le⟩
  have hP : ∀ᵐ f : D (T : ℝ) ℝ ∂(stableProcessLaw α T : Measure (D (T : ℝ) ℝ)), ¬ Continuous f := by
    rw [← map_restrict_stableLocalLaw hα' hT,
      ae_map_iff (DLoc.measurable_restrict T).aemeasurable measurableSet_discontinuous_path]
    filter_upwards [ae_forall_exists_pos_jump hα' hα.2] with f hf
    obtain ⟨s, hs, hj⟩ := hf 0 T hT
    exact not_continuous_restrict_of_local_jump f hs.1 hs.2.le hj
  have hD : ∀ᵐ f : D (T : ℝ) ℝ ∂((stableProcessLaw α T : Measure (D (T : ℝ) ℝ)).map
      (subtractDrift pin)), ¬ Continuous f := by
    apply (ae_map_iff (μ := (stableProcessLaw α T : Measure (D (T : ℝ) ℝ)))
      (measurable_subtractDrift T.property pin).aemeasurable
      measurableSet_discontinuous_path).mpr
    filter_upwards [hP] with f hf hc
    apply hf
    have hsum : Continuous (fun t : Icc (0 : ℝ) (T : ℝ) => subtractDrift pin f t + pin * (t : ℝ)) :=
      hc.add (continuous_const.mul continuous_subtype_val)
    convert hsum using 1
    ext t
    change f t = f t - pin * (t : ℝ) + pin * (t : ℝ)
    ring
  have ha := (centeredStableBridgeLaw_prefix_absolutelyContinuous hα' pin
    (show (0 : ℝ) < T from hT) hT1).ae_le hD
  have hb := ae_of_ae_map (BGW.Skorokhod.measurable_restrict hT1.le).aemeasurable ha
  filter_upwards [hb] with f hf hc
  apply hf
  exact hc.comp (continuous_subtype_val.subtype_mk
    (fun t => ⟨t.property.1, t.property.2.trans hT1.le⟩))

private theorem exists_ne_zero_pathJump_of_not_continuous (f : D 1 ℝ)
    (hf : ¬ Continuous f) : ∃ t : unitInterval, pathJump f t ≠ 0 := by
  by_contra! h
  apply hf
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_iff_continuous_left'_right']
  have ht : f t = Function.leftLim f t := sub_eq_zero.mp (h t)
  refine ⟨?_, (isCadlag f).isRightContinuous t⟩
  change Tendsto f (𝓝[<] t) (𝓝 (f t))
  rw [ht]
  exact (isCadlag f).tendsto_nhdsLT_leftLim t

/-- In the non-Gaussian stable regime the limiting squared-jump sum is
strictly positive almost surely, for every real bridge endpoint. -/
theorem stableExcursion_jumpSquareSum_Iic_zero {α m lam d : ℝ}
    (hα : 1 < α ∧ α < 2) (hm : 0 < m) :
    ((lukaDurationExcursion α m lam d).map jumpSquareSum : Measure ℝ) (Iic 0) = 0 := by
  let pin := m ^ (1 / α) * lam / d
  let c := m ^ (-1 / α)
  let Q := centeredStableBridgeLaw α pin
  let F : D 1 ℝ → D 1 ℝ := fun f => mulPath c (vervaatD f)
  have hF : Measurable F := (measurable_mulPath c).comp measurable_vervaatD
  have hd := measurable_driftPath pin
  have hnon := ae_not_continuous_centeredStableBridge hα pin
  have hnon' : ∀ᵐ f : D 1 ℝ ∂((stableBridgeAtLaw α pin : ProbabilityMeasure (D 1 ℝ)) :
      Measure (D 1 ℝ)), ¬ Continuous (driftPath pin f) := by
    exact ae_of_ae_map hd.aemeasurable (by
      rw [← ProbabilityMeasure.toMeasure_map]
      exact hnon)
  have hQ : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), 0 < jumpSquareSum (F f) := by
    have hmeas : MeasurableSet {f : D 1 ℝ | 0 < jumpSquareSum (F f)} :=
      measurableSet_lt measurable_const (measurable_jumpSquareSum.comp hF)
    change ∀ᵐ f : D 1 ℝ ∂((stableBridgeAtLaw α pin).map (driftPath pin) : Measure (D 1 ℝ)), _
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hd.aemeasurable hmeas]
    filter_upwards [summable_pathJump_sq_ae_stableBridgeAtLaw hα pin, hnon'] with f hfs hf
    let g := driftPath pin f
    obtain ⟨t, ht⟩ := exists_ne_zero_pathJump_of_not_continuous g hf
    have hg : Summable (fun t : unitInterval => pathJump g t ^ 2) := by
      simpa only [g, pathJump_driftPath] using hfs
    have hj : 0 < jumpSquareSum g :=
      (sq_pos_of_ne_zero ht).trans_le (hg.le_tsum t (fun t _ => sq_nonneg (pathJump g t)))
    change 0 < jumpSquareSum (mulPath c (vervaatD g))
    rw [(jumpSquareSum_scaled_vervaat c g hg).2]
    exact mul_pos (pow_pos (Real.rpow_pos_of_pos hm _) _) hj
  change (((Q.map F).map jumpSquareSum : ProbabilityMeasure ℝ) : Measure ℝ) (Iic 0) = 0
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_jumpSquareSum hF,
    Measure.map_apply (measurable_jumpSquareSum.comp hF) measurableSet_Iic]
  have hh : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), f ∉ (jumpSquareSum ∘ F) ⁻¹' Iic 0 :=
    hQ.mono fun _ hf => not_le_of_gt hf
  have he : {f | ¬ f ∉ (jumpSquareSum ∘ F) ⁻¹' Iic 0} =
      (jumpSquareSum ∘ F) ⁻¹' Iic 0 := by ext f; exact not_not
  exact he ▸ ae_iff.mp hh

end BiconditionedTreesMaps.MapsStable
