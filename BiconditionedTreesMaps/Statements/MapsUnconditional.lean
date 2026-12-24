module

public import BiconditionedTreesMaps.Defs.MapsUnconditionalCore

/-!
# The map theorems without the imported invariance principle

Theorems 1.2, 5.2, 5.4 and 5.5. In Theorems 1.2, 5.2 and 5.4 (i), (ii) the limit is the law of the
Brownian sphere of the library `BrownianMap`, and no invariance principle is assumed. Theorem 5.5
has no hypothesis on map limits. Theorem 5.4 (iii) keeps only the limit it uses, `MapTreeLimit`.
`E` is the law of the standard Brownian excursion with its Brownian labels, which exists and is
unique (`BrownianMap.existsUnique_isLabelledExcursionLaw`).
-/

@[expose] public section

set_option autoImplicit false

open BGW.Analysis.RegularVariation BGW.MetricMeasure
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory
open scoped Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- Theorem 5.2 (i) (`thm:CV_cartes`, `thm:gencrit`). For a bulk vertex proportion
`τ ∈ (1 - 1/k₀, A(ρ))`, there is a point `b ∈ (0, ρ)` with `A(b) = τ`, and for every such `b`
the biconditioned Boltzmann map converges in law in GHP to the Brownian sphere at the
scale determined by `b`. The premise `0 < mapRadius q` is the paper’s standing convention
`ρ > 0` from Section 3.1. -/
theorem theorem_5_2_i (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (τ : ℝ)
    (_hρ : 0 < mapRadius q)
    (_hτ₀ : 1 - 1 / (mapMinDegree q : ℝ) < τ) (_hτρ : τ < mapAUpper q)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    (∃ b : ℝ, MapInterior q b ∧ mapA q b = τ) ∧
    ∀ b : ℝ, MapInterior q b → mapA q b = τ →
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        ((4 * b * deriv (deriv (mapGeneratingReal q)) b * (n j : ℝ) /
          (9 * deriv (mapGeneratingReal q) b)) ^ (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := by
  exact theorem_5_2_i_of_transfer _ (MapsTransfer.sphereTransfer_sphereLaw E _hE) q n K _setup τ _hρ _hτ₀ _hτρ _hK

/-- Theorem 5.2 (ii) (`thm:CV_cartes`, `thm:gencrit0`). When the vertex proportion
tends to zero, with positive radius and positive first two face weights, scaling graph distances by
`(8K/9)⁻¹/⁴` gives the Brownian sphere limit in law in GHP. The premise `0 < mapRadius q`
is the paper’s standing convention `ρ > 0` from Section 3.1. -/
theorem theorem_5_2_ii (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (_hρ : 0 < mapRadius q) (_hq₁ : 0 < q 1) (_hq₂ : 0 < q 2)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 0)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((8 * (K j : ℝ) / 9) ^ (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := by
  exact theorem_5_2_ii_of_transfer _ (MapsTransfer.sphereTransfer_sphereLaw E _hE) q n K _setup _hρ _hq₁ _hq₂ _hK

/-- Theorem 5.2 (iii) (`thm:CV_cartes`, `thm:nongenneg`). When the vertex proportion
tends to one and the generating function satisfies the pole conditions, the
biconditioned Boltzmann map converges in law in GHP to the Brownian sphere at the
large-endpoint scale. The boundedness hypothesis tests interior points of each compact
subset of the punctured closed disk, a weaker condition than the published boundedness
on compact subsets of the punctured closed disk. -/
theorem theorem_5_2_iii (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (ρ c α : ℝ)
    (_hρ : 0 < ρ) (_hradius : mapRadius q = ENNReal.ofReal ρ)
    (_hc : 0 < c) (_hα : 0 < α) (_hbounded : MapBoundedAwayFromPole q ρ)
    (_hpole : MapPole q ρ c α)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((4 * (1 + α) * (n j : ℝ) ^ 2 / (9 * α * ((n j : ℝ) - K j))) ^
        (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := by
  exact theorem_5_2_iii_of_transfer _ (MapsTransfer.sphereTransfer_sphereLaw E _hE) q n K _setup ρ c α _hρ _hradius _hc _hα _hbounded _hpole _hK

/-- Theorem 1.2 (`thm:cartes_unif`). When the numbers of vertices and faces both diverge,
uniform bipartite maps with prescribed edge and vertex counts, with distances rescaled
by the explicit function of their vertex proportion, converge in law in GHP to the
Brownian sphere. -/
theorem theorem_1_2 (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E) (n K : ℕ → ℕ)
    (_hK : Tendsto K atTop atTop) (_hF : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => uniformMapLaw (n j) (K j)
      ((9 * uniformMapScaleFunction ((K j : ℝ) / n j) / (4 * n j)) ^
        (1 / 4 : ℝ))) atTop (𝓝 (BrownianMap.sphereLaw E)) := by
  exact theorem_1_2_of_transfer _ (MapsTransfer.sphereTransfer_sphereLaw E _hE) n K _hK _hF

/-- Theorem 5.4 (i) (`thm:nongenstable`, `thm:nongenstable_drift`). With finite
normed vertex excess and stable index two, the scaled map law converges in GHP to the
Brownian sphere, using the appropriate fourth-power scale for the boundary variance. -/
theorem theorem_5_4_i (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law 2 L) (_norming : StableNorming b.law 2 L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
      else 8 * r (n j) ^ 2 / (9 * mapBoundaryMean b)
    (∀ᶠ j in atTop, 0 < v j) ∧
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := by
  exact theorem_5_4_i_of_transfer _ (MapsTransfer.sphereTransfer_sphereLaw E _hE) q n K _setup ρ b L r lam _stable _norming _drift

/-- Theorem 5.4 (ii) (`thm:nongenstable`, `thm:nongenstable_gaussien`). For negative
diverging normed excess with sublinear unscaled excess, a relative interior tilt
matches the vertex fraction. Scaling by the inverse fourth root of the corresponding
variance-regime scale gives the Brownian sphere in GHP. -/
theorem theorem_5_4_ii (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop atBot)
    (_sublinear : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / (n j : ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, MapInterior q ((ρ : ℝ) * (1 - ε j)) ∧
        0 < ε j ∧ mapA q ((ρ : ℝ) * (1 - ε j)) = (K j : ℝ) / n j) ∧
      let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
        else 4 * (α - 1) * |mapBoundaryExcess b (n j) (K j)| /
          (9 * mapBoundaryComplement b * ε j)
      (∀ᶠ j in atTop, 0 < v j) ∧
        Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
          (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := by
  exact theorem_5_4_ii_of_transfer _ (MapsTransfer.sphereTransfer_sphereLaw E _hE) q n K _setup ρ b α L r _stable _norming _drift _sublinear

/-- Theorem 5.4 (iii) (`thm:nongenstable`, `thm:nongenstable_condensation`). With
positive diverging normed excess, a regularly varying positive tilt and the corrected
finite-variance threshold, scaling by `(2λₙ/d)⁻¹ᐟ²` gives the standard-excursion CRT in
GHP, under the tree limit `MapTreeLimit`. -/
theorem theorem_5_4_iii (_hTree : MapTreeLimit)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop atTop)
    (_hβ : 2 < β) (_hβ₃ : β ≠ 3)
    (_tail : RegularlyVaryingSeq (-β) (fun k => (mapMobileTheta q k : ℝ) * (ρ : ℝ) ^ k))
    (_threshold : FiniteSecondMoment b.law →
      ∃ c : ℝ, (β - 3) * ((variance (stepIntegerMeasure b.law) + mapBoundaryMean b ^ 2) /
          (mapBoundaryMean b * mapBoundaryComplement b) - (1 / mapBoundaryComplement b) ^ 2) < c ∧
        ∀ᶠ j in atTop, Real.sqrt (c * ((n j : ℝ) - K j) * Real.log ((n j : ℝ) - K j)) ≤
          mapBoundaryExcess b (n j) (K j) / mapBoundaryComplement b - 1) :
    let v := fun j => 2 * mapBoundaryExcess b (n j) (K j) / mapBoundaryComplement b
    (∀ᶠ j in atTop, 0 < v j) ∧
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        (v j ^ (-(1 : ℝ) / 2))) atTop (𝓝 crtLaw) := by
  exact theorem_5_4_iii_of_tree _hTree q n K _setup ρ b α β L r _stable _norming _drift _hβ _hβ₃ _tail _threshold

/-- Theorem 5.5 (`thm:skewed_stable`). With stable index strictly between one and two
and finite normed excess, the maps at inverse square-root norming have tight GHP laws
and the sequence does not converge in law to any deterministic compact measured space. -/
theorem theorem_5_5 (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (_hα : α < 2) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let laws := fun j => boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹
    (∀ᶠ j in atTop, 0 < r (n j)) ∧
      IsTightMeasureSet (Set.range fun j => (laws j : Measure MeasuredGHSpace.{0})) ∧
        ∀ X : MeasuredGHSpace.{0}, ¬ Tendsto laws atTop (𝓝 (diracProba X)) := by
  exact theorem_5_5_of_tight q n K _setup ρ b α _hα L r lam _stable _norming _drift
    (MapsTransfer.stable_boltzmann_tight_unconditional q n K _setup ρ b α _hα L r lam _stable _norming _drift)

end BiconditionedTreesMaps
