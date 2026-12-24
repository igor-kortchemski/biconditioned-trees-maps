module

public import BiconditionedTreesMaps.Proofs.MapsStableTight
import BiconditionedTreesMaps.Proofs.MapsPointedLiftLaw

/-! The tightness in Theorem 5.5, without hypotheses on limits of maps. -/

public section

set_option autoImplicit false

open BGW.MetricMeasure BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory
open scoped NNReal Topology

namespace BiconditionedTreesMaps.MapsTransfer

/-- The tightness and eventual positivity conclusions of Theorem 5.5. -/
theorem stable_boltzmann_tight_unconditional
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (hα : α < 2) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (hst : BoundaryStableStep b.law α L) (hr : StableNorming b.law α L r)
    (hdev : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    (∀ᶠ j in atTop, 0 < r (n j)) ∧ IsTightMeasureSet (Set.range fun j =>
      (boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹ :
        Measure MeasuredGHSpace.{0})) :=
  stable_boltzmann_tight_of_pointedLift isProbabilityMeasure_pointedLift
    dependsOnFaceDegrees_pointedLift pointedLift_codingSteps
    (fun p _ _ hr => rescaledMapLaw_pointedLift p hr) q n K setup ρ b α hα L r lam hst hr hdev

end BiconditionedTreesMaps.MapsTransfer
