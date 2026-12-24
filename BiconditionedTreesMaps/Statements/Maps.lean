module

public import BiconditionedTreesMaps.Defs.MapsCore

public section

open scoped NNReal ENNReal Topology
open Filter

namespace BiconditionedTreesMaps

/-- Example 5.1 (`ex:cartes`). For unit face weights the smallest positive half-degree is
one and the generating series has radius one quarter. The generating function and its
associated function `A` have explicit formulas, yielding the scaling function for the
uniform model. The series satisfies the large-endpoint conditions with exponent one half. -/
theorem example_5_1 :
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
    MapPole uniformMapWeights (1 / 4) (1 / 4) (1 / 2) :=
  example_5_1_proof 

/-- Theorem 5.2 (i) (`thm:CV_cartes`, `thm:gencrit`). For a bulk vertex proportion
`τ ∈ (1 - 1/k₀, A(ρ))`, there is a point `b ∈ (0, ρ)` with `A(b) = τ`, and for every such `b`
the biconditioned Boltzmann map converges in law in GHP to the Brownian sphere at the
scale determined by `b`. The premise `0 < mapRadius q` is the paper’s standing convention
`ρ > 0` from Section 3.1. -/
theorem theorem_5_2_i_of_invariancePrinciple (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (τ : ℝ)
    (_hρ : 0 < mapRadius q)
    (_hτ₀ : 1 - 1 / (mapMinDegree q : ℝ) < τ) (_hτρ : τ < mapAUpper q)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    (∃ b : ℝ, MapInterior q b ∧ mapA q b = τ) ∧
    ∀ b : ℝ, MapInterior q b → mapA q b = τ →
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        ((4 * b * deriv (deriv (mapGeneratingReal q)) b * (n j : ℝ) /
          (9 * deriv (mapGeneratingReal q) b)) ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_2_i_proof B _hIP q n K _setup τ _hρ _hτ₀ _hτρ _hK

/-- Theorem 5.2 (ii) (`thm:CV_cartes`, `thm:gencrit0`). When the vertex proportion
tends to zero, with positive radius and positive first two face weights, scaling graph distances by
`(8K/9)⁻¹/⁴` gives the Brownian sphere limit in law in GHP. The premise `0 < mapRadius q`
is the paper’s standing convention `ρ > 0` from Section 3.1. -/
theorem theorem_5_2_ii_of_invariancePrinciple (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (_hρ : 0 < mapRadius q) (_hq₁ : 0 < q 1) (_hq₂ : 0 < q 2)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 0)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((8 * (K j : ℝ) / 9) ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_2_ii_proof B _hIP q n K _setup _hρ _hq₁ _hq₂ _hK

/-- Theorem 5.2 (iii) (`thm:CV_cartes`, `thm:nongenneg`). When the vertex proportion
tends to one and the generating function satisfies the pole conditions, the
biconditioned Boltzmann map converges in law in GHP to the Brownian sphere at the
large-endpoint scale. The boundedness hypothesis tests interior points of each compact
subset of the punctured closed disk, a weaker condition than the published boundedness
on compact subsets of the punctured closed disk. -/
theorem theorem_5_2_iii_of_invariancePrinciple (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (ρ c α : ℝ)
    (_hρ : 0 < ρ) (_hradius : mapRadius q = ENNReal.ofReal ρ)
    (_hc : 0 < c) (_hα : 0 < α) (_hbounded : MapBoundedAwayFromPole q ρ)
    (_hpole : MapPole q ρ c α)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((4 * (1 + α) * (n j : ℝ) ^ 2 / (9 * α * ((n j : ℝ) - K j))) ^
        (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_2_iii_proof B _hIP q n K _setup ρ c α _hρ _hradius _hc _hα _hbounded _hpole _hK

/-- Theorem 1.2 (`thm:cartes_unif`). When the numbers of vertices and faces both diverge,
uniform bipartite maps with prescribed edge and vertex counts, with distances rescaled
by the explicit function of their vertex proportion, converge in law in GHP to the
Brownian sphere. -/
theorem theorem_1_2_of_invariancePrinciple (B : MapLaw) (_hIP : MapInvariancePrinciple B) (n K : ℕ → ℕ)
    (_hK : Tendsto K atTop atTop) (_hF : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => uniformMapLaw (n j) (K j)
      ((9 * uniformMapScaleFunction ((K j : ℝ) / n j) / (4 * n j)) ^
        (1 / 4 : ℝ))) atTop (𝓝 B) :=
  theorem_1_2_proof B _hIP n K _hK _hF

end BiconditionedTreesMaps
