module

public import BiconditionedTreesMaps.Defs.MapsGenerating
public import BiconditionedTreesMaps.Defs.WalksBase
public import BGW.Analysis.RegularVariation.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Tight

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open MeasureTheory
open scoped ENNReal NNReal

namespace BiconditionedTreesMaps

noncomputable section

/-- The gamma weights of Example 5.3, which has no LaTeX label. At stable index two,
use the limiting quadrangulation weights. -/
def stableExampleMapWeights (α : ℝ) (k : ℕ) : ℝ≥0 :=
  if α = 2 then
    if k = 2 then 1 / 12 else 0
  else if 2 ≤ k then
    Real.toNNReal
      ((-Real.sqrt Real.pi / (2 * Real.Gamma (1 - α))) *
        (1 / (4 * α)) ^ (k - 1) * (Real.Gamma ((k : ℝ) - α) /
          Real.Gamma (1 / 2 + (k : ℝ))))
  else 0

/-- The boundary mean of the positively tilted mobile offspring law. -/
def mapBoundaryMean {q : ℕ → ℝ≥0} {ρ : ℝ≥0} (b : BoundaryStep (mapMobileTheta q) ρ) : ℝ :=
  mean (stepIntegerMeasure b.law)

/-- The complementary boundary proportion `1 - A(ρ)`, given by the positive offspring
mass divided by the boundary mean. -/
def mapBoundaryComplement {q : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep (mapMobileTheta q) ρ) : ℝ :=
  (1 - (b.law 0).toReal) / mapBoundaryMean b

/-- The vertex excess over the boundary proportion at a given size. -/
def mapBoundaryExcess {q : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep (mapMobileTheta q) ρ) (n K : ℕ) : ℝ :=
  (K : ℝ) - (1 - mapBoundaryComplement b) * n

/-- The finite-variance fourth-power scale, using the boundary factorial moment
in the ratio `ρ F''(ρ) / F'(ρ)`. -/
def mapBoundaryFiniteScale {q : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep (mapMobileTheta q) ρ) (n : ℕ) : ℝ :=
  4 * (n : ℝ) * (∫ z : ℤ, (z : ℝ) * ((z : ℝ) - 1) ∂(stepIntegerMeasure b.law)) /
    (9 * mapBoundaryMean b)

end
end BiconditionedTreesMaps
