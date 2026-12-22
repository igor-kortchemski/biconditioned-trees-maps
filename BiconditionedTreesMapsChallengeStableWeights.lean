/- Portions from random-trees-lean, copyright (c) 2026 Igor Kortchemski.
Released under the Apache 2.0 license. -/
module

public import Mathlib

/-!
The half-degree weights of Example 5.3 give mobile offspring weights through
the local label-bridge counts. The positively tilted boundary law supplies
the stable generating-function expansion and the walk norming.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.style.longLine false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Classical
-- Use the normed-field instance for the power series, as in the dependency.
attribute [-instance] CommCStarAlgebra.toNormedCommRing
namespace BGW.Probability.BridgeConvergence
/-- The complex generating series of arbitrary nonnegative weights. As with `complexStepPGF`, `tsum` totalizes a nonsummable series to
zero. -/
noncomputable def weightPGF (w : ℕ → ℝ≥0) (z : ℂ) : ℂ := ∑' k : ℕ, (w k : ℂ) * z ^ k
end BGW.Probability.BridgeConvergence
attribute [instance] CommCStarAlgebra.toNormedCommRing
-- Use the complex norm and scalar-action instances from the development's imports.
attribute [-instance] CommCStarAlgebra.toNormedCommRing NonUnitalCStarAlgebra.toNormedSpace
namespace BiconditionedTreesMaps
/-- Offspring weights obtained by counting the local label bridges. This mirrors `mobileTheta` in `BGW.RandomMaps.LabelledMobile`. -/
def mapMobileTheta (q : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | k + 1 => Nat.choose (2 * (k + 1) - 1) k * q (k + 1)
def mapGenerating (q : ℕ → ℝ≥0) (z : ℂ) : ℂ := BGW.Probability.BridgeConvergence.weightPGF (mapMobileTheta q) z
theorem mapsComplexTopologicalRing : IsTopologicalRing ℂ := inferInstance
def mapRadius (q : ℕ → ℝ≥0) : ℝ≥0∞ :=
  letI _mapsComplexRing := mapsComplexTopologicalRing
  (FormalMultilinearSeries.ofScalars ℂ (fun k => ((mapMobileTheta q k : ℝ) : ℂ))).radius
def mapGeneratingReal (q : ℕ → ℝ≥0) (z : ℝ) : ℝ := (mapGenerating q z).re
/-- The interior function (A) of the generating series. -/
def mapA (q : ℕ → ℝ≥0) (z : ℝ) : ℝ := 1 - (mapGeneratingReal q z - 1) / (z * deriv (mapGeneratingReal q) z)
/-- The positive real interior of the disk of convergence. -/
def MapInterior (q : ℕ → ℝ≥0) (z : ℝ) : Prop := 0 < z ∧ ENNReal.ofReal z < mapRadius q
def mapAUpper (q : ℕ → ℝ≥0) : ℝ := sSup (mapA q '' {z | MapInterior q z})
/-- The strictly positive face weights have lattice span one. -/
def MapSpanOne (q : ℕ → ℝ≥0) : Prop := ∀ d : ℕ, 1 < d → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 0 < q a ∧ 0 < q b ∧ a % d ≠ b % d

end BiconditionedTreesMaps
set_option warn.sorry false
set_option linter.auxLemma false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical ENNReal NNReal BigOperators ProbabilityTheory Asymptotics Topology
-- Preserve the library's explicit order and numeral instance arguments.
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))

namespace BGW.Probability.RandomWalk
end BGW.Probability.RandomWalk
open BGW BGW.Probability

theorem BiconditionedTreesMaps.weightRadius._proof_1 :
  @IsTopologicalRing Complex
  (@UniformSpace.toTopologicalSpace Complex
    (@PseudoMetricSpace.toUniformSpace Complex
      (@SeminormedRing.toPseudoMetricSpace Complex
        (@SeminormedCommRing.toSeminormedRing Complex
          (@NormedCommRing.toSeminormedCommRing Complex
            (@CommCStarAlgebra.toNormedCommRing Complex instCommCStarAlgebraComplex))))))
  (@NonAssocRing.toNonUnitalNonAssocRing Complex
    (@Ring.toNonAssocRing Complex
      (@DivisionRing.toRing Complex (@Field.toDivisionRing Complex Complex.instField)))) := by sorry

namespace BiconditionedTreesMaps
open BGW BGW.Probability
-- The walk radius uses the C⋆ norm and scalar action from the walk imports.
attribute [local instance] CommCStarAlgebra.toNormedCommRing in
attribute [local instance] NonUnitalCStarAlgebra.toNormedSpace in
attribute [local instance high] weightRadius._proof_1 in
noncomputable def weightRadius (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)).radius

end BiconditionedTreesMaps

variable {T : ℝ} {E : Type*}

variable {T : ℝ} {E : Type*}

namespace BGW.Probability.WeightedBridge
noncomputable def stepTotalMass (v : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ∑' k, (v k : ℝ≥0∞)

def tilt (w : ℕ → ℝ≥0) (a b : ℝ≥0) : ℕ → ℝ≥0 :=
  fun k => a * b ^ k * w k
end BGW.Probability.WeightedBridge

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Probability.BridgeConvergence
structure BoundaryStep (w : ℕ → ℝ≥0) (ρ : ℝ≥0) where

  radius_pos : 0 < ρ

  radius_eq : weightRadius w = (ρ : ℝ≥0∞)

  mass_ne_zero : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ 0

  mass_ne_top : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ ∞
end BiconditionedTreesMaps

theorem BiconditionedTreesMaps.WalkGaussianLLT._proof_1 : (1 + 1).AtLeastTwo := by sorry

namespace BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge
noncomputable def stepIntegerMeasure (ν : PMF ℕ) : Measure ℤ :=
  Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure
end BGW.Probability.BridgeConvergence

namespace BGW.Probability.RandomWalk
noncomputable def mean (ν : Measure ℤ) : ℝ := ∫ z, (z : ℝ) ∂ν
end BGW.Probability.RandomWalk

namespace BGW.Analysis.RegularVariation
def SlowlyVarying (ℓ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ => ℓ (a * x) / ℓ x) atTop (𝓝 1)
end BGW.Analysis.RegularVariation

namespace BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
noncomputable def generatingFunction (ν : Measure ℤ) (s : ℝ) : ℝ :=
  ∫ z, s ^ z ∂ν

structure IsGeneratingFunctionStable (ν : Measure ℤ) (α : ℝ) (L : ℝ → ℝ) : Prop where

  slowlyVarying : SlowlyVarying L

  expansion : ∀ s ∈ Ioo (0 : ℝ) 1, generatingFunction ν s =
    1 - mean ν + mean ν * s + (1 - s) ^ α * L (1 / (1 - s))
end BGW.StableTrees.Attraction

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def StableStep (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  1 < α ∧ α ≤ twoReal[WalkGaussianLLT._proof_1] ∧
  Integrable (fun k : ℤ => (k : ℝ)) (stepIntegerMeasure p) ∧
  0 < mean (stepIntegerMeasure p) ∧
  IsGeneratingFunctionStable (stepIntegerMeasure p) α L

def BoundaryStableStep (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  StableStep p α L ∧ generatingFunction (stepIntegerMeasure p) 0 =
    1 - mean (stepIntegerMeasure p) + L 1
end BiconditionedTreesMaps

namespace BGW.Probability.WeightedBridge
noncomputable def normalizedStepLaw (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) : PMF ℕ :=
  PMF.normalize (fun k => (v k : ℝ≥0∞)) hv0 hvtop
end BGW.Probability.WeightedBridge

namespace BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge
noncomputable def normalizedTiltStepLaw (w : ℕ → ℝ≥0) (a q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞) : PMF ℕ :=
  WeightedBridge.normalizedStepLaw (WeightedBridge.tilt w a q) hq0 hqtop

noncomputable def normalizedTiltAt (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) : PMF ℕ :=
  normalizedTiltStepLaw w 1 q hq0 hqtop
end BGW.Probability.BridgeConvergence

namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence
noncomputable def BoundaryStep.law {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep w ρ) : PMF ℕ :=
  normalizedTiltAt w ρ b.mass_ne_zero b.mass_ne_top
end BiconditionedTreesMaps

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def FiniteSecondMoment (p : PMF ℕ) : Prop :=
  Integrable (fun k : ℤ => (k : ℝ) ^ 2) (stepIntegerMeasure p)
end BiconditionedTreesMaps

namespace BGW.Probability.RandomWalk
noncomputable def variance (ν : Measure ℤ) : ℝ := ∫ z, ((z : ℝ) - mean ν) ^ 2 ∂ν
end BGW.Probability.RandomWalk

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def StableNorming (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  Tendsto r atTop atTop ∧
  if FiniteSecondMoment p then
    ∀ n : ℕ, 0 < n → r n = Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure p) / twoReal[WalkGaussianLLT._proof_1])
  else
    (fun n => r n ^ α) ~[atTop] (fun n => (n : ℝ) * L (r n))

end BiconditionedTreesMaps
namespace BGW.Probability.BridgeConvergence
noncomputable def tiltMean (w : ℕ → ℝ≥0) (q : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k) / ∑' k : ℕ, (w k : ℝ) * q ^ k
end BGW.Probability.BridgeConvergence

namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
/-- The gamma weights of Example 5.3. At stable index two,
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

/-- Example 5.3. The gamma weights for `1 < α < 2`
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
       mapRadius q = ∞ ∧ ¬ MapSpanOne q) := sorry

end BiconditionedTreesMaps
end
