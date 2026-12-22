module

public import BiconditionedTreesMaps.Defs.MapsFinite
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Data.Nat.Choose.Bounds
public import BGW.Probability.BridgeConvergence.ArbitraryWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

open scoped NNReal ENNReal Topology
open Filter Asymptotics BGW.RandomMaps

namespace BiconditionedTreesMaps

noncomputable section

/-- Offspring weights obtained by counting the local label bridges. This mirrors
`mobileTheta` in `BGW.RandomMaps.LabelledMobile`. -/
def mapMobileTheta (q : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | k + 1 => Nat.choose (2 * (k + 1) - 1) k * q (k + 1)

/-- The generating series of the mobile offspring weights. -/
def mapGenerating (q : ℕ → ℝ≥0) (z : ℂ) : ℂ :=
  BGW.Probability.BridgeConvergence.weightPGF (mapMobileTheta q) z

/-- The complex topological ring used to form the scalar power series. -/
theorem mapsComplexTopologicalRing : IsTopologicalRing ℂ := inferInstance

/-- The radius of convergence of the generating series, possibly infinite. -/
def mapRadius (q : ℕ → ℝ≥0) : ℝ≥0∞ :=
  letI _mapsComplexRing := mapsComplexTopologicalRing
  (FormalMultilinearSeries.ofScalars ℂ (fun k => ((mapMobileTheta q k : ℝ) : ℂ))).radius

/-- The real generating function on the interior of its interval of convergence. -/
def mapGeneratingReal (q : ℕ → ℝ≥0) (z : ℝ) : ℝ :=
  (mapGenerating q z).re

/-- The smallest positive index with positive face weight. -/
def mapMinDegree (q : ℕ → ℝ≥0) : ℕ := sInf {k : ℕ | 0 < k ∧ 0 < q k}

/-- The interior function (A) of the generating series. -/
def mapA (q : ℕ → ℝ≥0) (z : ℝ) : ℝ :=
  1 - (mapGeneratingReal q z - 1) / (z * deriv (mapGeneratingReal q) z)

/-- The positive real interior of the disk of convergence. -/
def MapInterior (q : ℕ → ℝ≥0) (z : ℝ) : Prop :=
  0 < z ∧ ENNReal.ofReal z < mapRadius q

/-- The upper endpoint of the image of the increasing interior function (A). -/
def mapAUpper (q : ℕ → ℝ≥0) : ℝ := sSup (mapA q '' {z | MapInterior q z})

/-- The strictly positive face weights have lattice span one. -/
def MapSpanOne (q : ℕ → ℝ≥0) : Prop :=
  ∀ d : ℕ, 1 < d → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 0 < q a ∧ 0 < q b ∧ a % d ≠ b % d

/-- Standing assumptions on weights and sizes for biconditioned Boltzmann maps. -/
structure MapSetup (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) : Prop where
  nondigon : ∃ k : ℕ, 2 ≤ k ∧ 0 < q k
  spanOne : MapSpanOne q
  vertices : Tendsto K atTop atTop
  faces : Tendsto (fun j => n j - K j) atTop atTop
  compatible : ∀ᶠ j in atTop, 0 < mapPartition q (n j) (K j)

/-- The published boundedness condition away from the pole, tested on interior values
in every compact subset of the punctured closed disk. -/
def MapBoundedAwayFromPole (q : ℕ → ℝ≥0) (ρ : ℝ) : Prop :=
  ∀ C : Set ℂ, IsCompact C → C ⊆ {z : ℂ | ‖z‖ ≤ ρ ∧ z ≠ (ρ : ℂ)} →
    ∃ B : ℝ, ∀ z ∈ C, ‖z‖ < ρ → ‖mapGenerating q z‖ ≤ B

/-- The pole asymptotics along the interior of the convergence disk. -/
def MapPole (q : ℕ → ℝ≥0) (ρ c α : ℝ) : Prop :=
  (fun z : ℂ => mapGenerating q ((ρ : ℂ) - z))
    ~[𝓝[{z : ℂ | ‖z - (ρ : ℂ)‖ < ρ}] (0 : ℂ)]
    (fun z : ℂ => (c : ℂ) * z ^ (-(α : ℂ)))

/-- The explicit scaling function of Theorem 1.2 (`thm:cartes_unif`). -/
def uniformMapScaleFunction (x : ℝ) : ℝ :=
  (1 - x) * ((↑(3 : ℕ) : ℝ) + x + Real.sqrt ((1 - x) * ((↑(9 : ℕ) : ℝ) - x))) /
    ((↑(12 : ℕ) : ℝ) * x)

/-- The uniform distance factor is positive at every feasible vertex proportion. -/
theorem uniformMapScaleFunction_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) :
    0 < uniformMapScaleFunction x := by
  norm_num only [uniformMapScaleFunction, Nat.cast_ofNat]
  have hp := Real.sqrt_nonneg ((1 - x) * (9 - x))
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

/-- Unit face weights have positive radius by a geometric bound on the mobile coefficients. -/
theorem uniformMapRadius_pos : 0 < mapRadius uniformMapWeights := by
  have hc (k : ℕ) : (mapMobileTheta uniformMapWeights k : ℝ) ≤ 4 ^ k := by
    cases k with
    | zero => simp [mapMobileTheta]
    | succ k =>
      simp only [mapMobileTheta, uniformMapWeights, mul_one]
      exact_mod_cast (calc
        (2 * (k + 1) - 1).choose k ≤ (2 : ℕ) ^ (2 * (k + 1) - 1) :=
          Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
        _ = 4 ^ (k + 1) := by rw [pow_mul]; rfl)
  unfold mapRadius
  refine lt_of_lt_of_le (b := ((1 / 4 : ℝ≥0) : ℝ≥0∞)) (by norm_num) ?_
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro k
  rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
    Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  have hk := mul_le_mul_of_nonneg_right (hc k) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k)
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ← mul_pow,
    show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_pow] using hk

end
end BiconditionedTreesMaps
