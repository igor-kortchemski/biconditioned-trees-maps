module

public import BiconditionedTreesMaps.Defs.MapsIICore

@[expose] public section

set_option autoImplicit false

open BGW.Analysis.RegularVariation BGW.MetricMeasure
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory
open scoped Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- Example 5.3 (no LaTeX label). The gamma weights for `1 < α < 2`
give the explicit stable generating series with boundary mass and radius both `α`,
boundary mean and first derivative both one, and boundary proportion `1/α`.
The slowly varying factor is `1/α` and the norming is `(n/α)^(1/α)`.
The endpoint weights give the quadrangulation polynomial, with infinite radius. -/
theorem example_5_3 :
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
       mapRadius q = ∞ ∧ ¬ MapSpanOne q) :=
  example_5_3_proof 

/-- Theorem 5.4 (i) (`thm:nongenstable`, `thm:nongenstable_drift`). With finite
normed vertex excess and stable index two, the scaled map law converges in GHP to the
Brownian sphere, using the appropriate fourth-power scale for the boundary variance.
The imported map limit is supplied by `MapInvariancePrinciple`. -/
theorem theorem_5_4_i_of_invariancePrinciple (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law 2 L) (_norming : StableNorming b.law 2 L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
      else 8 * r (n j) ^ 2 / (9 * mapBoundaryMean b)
    (∀ᶠ j in atTop, 0 < v j) ∧
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_4_i_proof B _hIP q n K _setup ρ b L r lam _stable _norming _drift

/-- Theorem 5.4 (ii) (`thm:nongenstable`, `thm:nongenstable_gaussien`). For negative
diverging normed excess with sublinear unscaled excess, a relative interior tilt
matches the vertex fraction. Scaling by the inverse fourth root of the corresponding
variance-regime scale gives the Brownian sphere in GHP, using `MapInvariancePrinciple`. -/
theorem theorem_5_4_ii_of_invariancePrinciple (B : MapLaw) (_hIP : MapInvariancePrinciple B)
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
          (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_4_ii_proof B _hIP q n K _setup ρ b α L r _stable _norming _drift _sublinear

/-- Theorem 5.4 (iii) (`thm:nongenstable`, `thm:nongenstable_condensation`). With
positive diverging normed excess, a regularly varying positive tilt and the corrected
finite-variance threshold, scaling by `(2λₙ/d)⁻¹ᐟ²` gives the standard-excursion CRT in
GHP, using `MapInvariancePrinciple`. -/
theorem theorem_5_4_iii_of_invariancePrinciple (B : MapLaw) (_hIP : MapInvariancePrinciple B)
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
        (v j ^ (-(1 : ℝ) / 2))) atTop (𝓝 crtLaw) :=
  theorem_5_4_iii_proof B _hIP q n K _setup ρ b α β L r _stable _norming _drift _hβ _hβ₃ _tail _threshold

/-- Theorem 5.5 (`thm:skewed_stable`). With stable index strictly between one and two
and finite normed excess, the maps at inverse square-root norming have tight GHP laws
and the sequence does not converge in law to any deterministic compact measured space.
The imported tightness input is supplied by `MapInvariancePrinciple`. -/
theorem theorem_5_5_of_invariancePrinciple (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (_hα : α < 2) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let laws := fun j => boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹
    (∀ᶠ j in atTop, 0 < r (n j)) ∧
      IsTightMeasureSet (Set.range fun j => (laws j : Measure MeasuredGHSpace.{0})) ∧
        ∀ X : MeasuredGHSpace.{0}, ¬ Tendsto laws atTop (𝓝 (diracProba X)) :=
  theorem_5_5_proof B _hIP q n K _setup ρ b α _hα L r lam _stable _norming _drift

example : ∃ α : ℝ, 1 < α ∧ α < 2 ∧ stableExampleMapWeights α 1 = 0 ∧
    0 < stableExampleMapWeights α 2 ∧ 0 < stableExampleMapWeights α 3 := by
  let α : ℝ := 3 / 2
  have ha₁ : 1 < α := by norm_num [α]
  have ha₂ : α < 2 := by norm_num [α]
  have hg := Real.Gamma_add_one (s := 1 - α) (by linarith)
  have hgpos : 0 < Real.Gamma (1 - α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hgneg : Real.Gamma (1 - α) < 0 := by
    rw [hg] at hgpos
    exact neg_of_mul_pos_right hgpos (by linarith)
  have hpos (k : ℕ) (hk : 2 ≤ k) : 0 < stableExampleMapWeights α k := by
    rw [stableExampleMapWeights, ite_eq_right ha₂.ne, ite_eq_left hk, Real.toNNReal_pos]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hg₁ := Real.Gamma_pos_of_pos (show 0 < (k : ℝ) - α by linarith)
    have hg₂ := Real.Gamma_pos_of_pos (show 0 < 1 / 2 + (k : ℝ) by linarith)
    have hnum : -Real.sqrt Real.pi < 0 := neg_neg_of_pos (Real.sqrt_pos.2 Real.pi_pos)
    exact mul_pos (mul_pos (div_pos_of_neg_of_neg hnum (by linarith))
      (pow_pos (by positivity) _)) (div_pos hg₁ hg₂)
  exact ⟨α, ha₁, ha₂, by simp [stableExampleMapWeights, ha₂.ne], hpos 2 le_rfl,
    hpos 3 (by decide)⟩

end BiconditionedTreesMaps
