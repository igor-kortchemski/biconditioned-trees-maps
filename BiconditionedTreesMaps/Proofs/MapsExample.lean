module

public import BiconditionedTreesMaps.Proofs.MapsExampleAux

public section

set_option autoImplicit false

open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps

/-- Example 5.1. -/
theorem example_5_1_proof :
    mapMinDegree uniformMapWeights = 1 ∧ mapRadius uniformMapWeights = 1 / 4 ∧
    (∀ z : ℂ, ‖z‖ < 1 / 4 →
      mapGenerating uniformMapWeights z = 1 / 2 + 1 / (2 * (1 - 4 * z) ^ (1 / 2 : ℂ))) ∧
    (∀ z : ℝ, 0 < z → z < 1 / 4 →
      mapA uniformMapWeights z = (6 * z - 1 + (1 - 4 * z) ^ (3 / 2 : ℝ)) / (2 * z)) ∧
    (∀ x : ℝ, 0 < x → x < 1 →
      (∃ b : ℝ, 0 < b ∧ b < 1 / 4 ∧ mapA uniformMapWeights b = x) ∧
      (∀ b : ℝ, 0 < b → b < 1 / 4 → mapA uniformMapWeights b = x →
        uniformMapScaleFunction x = deriv (mapGeneratingReal uniformMapWeights) b /
          (b * deriv (deriv (mapGeneratingReal uniformMapWeights)) b))) ∧
    MapBoundedAwayFromPole uniformMapWeights (1 / 4) ∧
    MapPole uniformMapWeights (1 / 4) (1 / 4) (1 / 2) := by
  refine ⟨MapsExample.uniform_mapMinDegree, MapsExample.radius,
    (fun _z hz => MapsExample.uniform_mapGenerating hz),
    (fun _z hz₀ hzρ => MapsExample.uniform_mapA hz₀ hzρ), ?_,
    MapsExample.uniform_mapBoundedAwayFromPole, MapsExample.uniform_mapPole⟩
  intro x hx₀ hx₁
  exact ⟨MapsExample.uniform_exists_b hx₀ hx₁,
    fun _b hb₀ hbρ hb => MapsExample.uniform_scaling hx₀ hx₁ hb₀ hbρ hb⟩

end BiconditionedTreesMaps
