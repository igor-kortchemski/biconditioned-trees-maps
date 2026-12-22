module

public import BiconditionedTreesMaps.Proofs.BoundaryBridges
import BGW.StableTrees.StableBridgeMinimum

/-! Strict-prefix absolute continuity for the centered stable bridge. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Skorokhod BGW.StableTrees
open MeasureTheory
open scoped Topology

namespace BiconditionedTreesMaps.LukaBoundary

/-- Subtract linear drift on a prefix of arbitrary duration. -/
noncomputable def subtractDrift {T : ℝ} (c : ℝ) (f : D T ℝ) : D T ℝ :=
  ⟨fun t => f t - c * (t : ℝ), (isCadlag f).sub
    (isCadlag (ofContinuous ⟨fun t : Set.Icc (0 : ℝ) T => c * (t : ℝ), by fun_prop⟩))⟩

theorem measurable_subtractDrift {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    Measurable (subtractDrift (T := T) c) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (subtractDrift c) (inferInstance : MeasurableSpace (D T ℝ)) ≤ _
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := T) (E := ℝ) (S := Set.univ)
      dense_univ hT (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact (((measurable_eval t).sub measurable_const)).comap_le

/-- The centered bridge prefix is absolutely continuous with respect to the stable
process with the same linear drift on that prefix. -/
theorem centeredStableBridgeLaw_prefix_absolutelyContinuous {α a : ℝ}
    (hα : 1 < α ∧ α ≤ 2) (lam : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (centeredStableBridgeLaw α lam : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) ≪
      (stableProcessLaw α a : Measure (D a ℝ)).map (subtractDrift lam) := by
  have heq : restrict (E := ℝ) ha1.le ∘ driftPath lam =
      subtractDrift lam ∘ restrict (E := ℝ) ha1.le := by
    funext f
    ext t
    rfl
  rw [centeredStableBridgeLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (BGW.Skorokhod.measurable_restrict ha1.le) (measurable_driftPath lam), heq,
    ← Measure.map_map (measurable_subtractDrift ha.le lam) (BGW.Skorokhod.measurable_restrict ha1.le),
    map_restrict_stableBridgeAtLaw hα lam ha ha1]
  exact (withDensity_absolutelyContinuous _ _).map
    (measurable_subtractDrift ha.le lam)

/-- At zero pin and in the Gaussian case the established stable bridge minimum
theorem applies to the centered limit. -/
theorem ae_continuousAt_vervaatD_centered_of_zero_or_two {α lam : ℝ}
    (hα : 1 < α ∧ α ≤ 2) (h : lam = 0 ∨ α = 2) :
    ∀ᵐ f ∂(centeredStableBridgeLaw α lam : Measure (D 1 ℝ)), ContinuousAt vervaatD f := by
  have heq : centeredStableBridgeLaw α lam = stableBridgeLaw α := by
    rcases h with rfl | rfl
    · exact centeredStableBridgeLaw_zero _
    · rw [← centeredStableBridgeLaw_zero 2, centeredStableBridgeLaw_two,
        centeredStableBridgeLaw_two]
  rw [heq]
  exact stableBridgeLaw_ae_continuousAt_vervaatD hα

end BiconditionedTreesMaps.LukaBoundary
