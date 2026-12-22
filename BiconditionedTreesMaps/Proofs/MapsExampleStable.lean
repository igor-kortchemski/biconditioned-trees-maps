module

public import BiconditionedTreesMaps.Proofs.MapsExampleStableBoundary

public section

set_option autoImplicit false

open BGW.Analysis.RegularVariation BGW.Probability.BridgeConvergence
open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open Filter MeasureTheory Asymptotics
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- Example 5.3. -/
theorem example_5_3_proof :
    (∀ α : ℝ, 1 < α → α < 2 →
      let q := stableExampleMapWeights α
      q 1 = 0 ∧
      (∀ k : ℕ, 2 ≤ k → (q k : ℝ) =
        (-Real.sqrt Real.pi / (2 * Real.Gamma (1 - α))) *
          (1 / (4 * α)) ^ (k - 1) * (Real.Gamma ((k : ℝ) - α) /
            Real.Gamma (1 / 2 + (k : ℝ)))) ∧
      MapSpanOne q ∧
      mapGeneratingReal q α = α ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        mapGenerating q ((α : ℂ) * z) / (α : ℂ) =
          z + (α : ℂ)⁻¹ * (1 - z) ^ (α : ℂ)) ∧
      mapAUpper q = 1 / α ∧
      ∃ b : BoundaryStep (mapMobileTheta q) (Real.toNNReal α),
        mapBoundaryMean b = 1 ∧
        tiltMean (mapMobileTheta q) α * mapGeneratingReal q α / α = 1 ∧
        1 - mapBoundaryComplement b = 1 / α ∧
        BoundaryStableStep b.law α (fun _ => 1 / α) ∧
        StableNorming b.law α (fun _ => 1 / α) (fun n => ((n : ℝ) / α) ^ (1 / α : ℝ))) ∧
    (let q := stableExampleMapWeights 2
     (∀ z : ℂ, mapGenerating q z = 1 + z ^ (2 : ℕ) / 4) ∧
       deriv (deriv (mapGeneratingReal q)) 2 = 1 / 2 ∧
       mapRadius q = ∞ ∧ ¬ MapSpanOne q) := by
  constructor
  · intro α hα₁ hα₂
    dsimp only
    refine ⟨?_, MapsExampleStable.stable_weight_coe hα₁ hα₂,
      MapsExampleStable.stable_spanOne hα₁ hα₂,
      MapsExampleStable.stable_mapGeneratingReal_at_radius hα₁ hα₂,
      (fun _z hz => MapsExampleStable.stable_mapGenerating_closed hα₁ hα₂ hz),
      MapsExampleStable.stable_mapAUpper hα₁ hα₂, ?_⟩
    · simp [stableExampleMapWeights, hα₂.ne]
    · refine ⟨MapsExampleStable.stableBoundary hα₁ hα₂,
        MapsExampleStable.stable_boundary_mean hα₁ hα₂, ?_,
        MapsExampleStable.stable_boundary_complement hα₁ hα₂,
        MapsExampleStable.stable_boundary_stable hα₁ hα₂,
        MapsExampleStable.stable_boundary_norming hα₁ hα₂⟩
      rw [MapsExampleStable.stable_tiltMean hα₁ hα₂,
        MapsExampleStable.stable_mapGeneratingReal_at_radius hα₁ hα₂]
      field_simp [show α ≠ 0 by linarith]
  · dsimp only
    exact ⟨MapsExampleStable.endpoint_mapGenerating, MapsExampleStable.endpoint_second_deriv,
      MapsExampleStable.endpoint_radius, MapsExampleStable.endpoint_not_spanOne⟩

end BiconditionedTreesMaps
