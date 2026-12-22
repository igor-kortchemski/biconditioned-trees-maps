/-
Portions from random-trees-lean, copyright (c) 2026 Igor Kortchemski.
Released under the Apache 2.0 license.
-/
module

public import Mathlib

/-!
The walk increments are nonnegative integers. A finite bridge fixes the sum of
its increments, and its mass is proportional to the product of the step weights.
The local limits use exponential tilts and the real moments of those laws.
The selected paper statements have deliberate proof holes. Auxiliary lemmas are proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warn.sorry false
set_option linter.auxLemma false


/-! ## Probability.WeightedBridge.Basic -/
namespace BGW.Probability.WeightedBridge
open scoped BigOperators NNReal ENNReal

/-- Nonnegative increments of a length-`n` path from zero to `m`. -/
def Bridge (n m : ℕ) := {x : Fin n → ℕ // ∑ i, x i = m}

/-- Each increment is bounded by the prescribed endpoint. -/
theorem step_le {n m : ℕ} (p : Bridge n m) (i : Fin n) : p.val i ≤ m := by
  calc
    p.val i ≤ ∑ j, p.val j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = m := p.property

-- These names also occur in the implementation's elaborated instance.
theorem instFintypeBridge._proof_2 (n m : ℕ) (p : Bridge n m) (i : Fin n) :
    p.val i < m.succ :=
  Nat.lt_succ_of_le (step_le p i)

theorem instFintypeBridge._proof_1 (n m : ℕ) :
    Function.Injective fun (p : Bridge n m) (i : Fin n) =>
      (⟨p.val i, Nat.lt_succ_of_le (step_le p i)⟩ : Fin (m + 1)) := by
  intro p q h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

/-- Finiteness is proved by embedding into bounded increment vectors. -/
noncomputable instance instFintypeBridge (n m : ℕ) : Fintype (Bridge n m) :=
  Fintype.ofInjective
    (fun p i => (⟨p.val i, instFintypeBridge._proof_2 n m p i⟩ : Fin (m + 1)))
    (instFintypeBridge._proof_1 n m)

/-- Product of step weights along the bridge. -/
def weight {n m : ℕ} (w : ℕ → ℝ≥0) (p : Bridge n m) : ℝ≥0 :=
  ∏ i, w (p.val i)

/-- Total weight of all bridges with the specified length and endpoint. -/
noncomputable def normalizer (w : ℕ → ℝ≥0) (n m : ℕ) : ℝ≥0 :=
  ∑ p : Bridge n m, weight w p

/-- Exponential tilting of step weights; no generating series is needed. -/
def tilt (w : ℕ → ℝ≥0) (a b : ℝ≥0) : ℕ → ℝ≥0 :=
  fun k => a * b ^ k * w k

/-- The common change in weight on a fixed-endpoint bridge. -/
theorem weight_tilt {n m : ℕ} (w : ℕ → ℝ≥0) (a b : ℝ≥0) (p : Bridge n m) :
    weight (tilt w a b) p = a ^ n * b ^ m * weight w p := by
  simp only [weight, tilt, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, p.property]

/-- The normalizer changes by the same common factor. -/
theorem normalizer_tilt (w : ℕ → ℝ≥0) (a b : ℝ≥0) (n m : ℕ) :
    normalizer (tilt w a b) n m = a ^ n * b ^ m * normalizer w n m := by
  simp only [normalizer, weight_tilt, Finset.mul_sum]

/-- Positive tilting preserves compatibility of the endpoint and the weights. -/
theorem normalizer_tilt_pos_iff (w : ℕ → ℝ≥0) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (n m : ℕ) :
    0 < normalizer (tilt w a b) n m ↔ 0 < normalizer w n m := by
  rw [normalizer_tilt]
  exact mul_pos_iff_of_pos_left (mul_pos (pow_pos ha n) (pow_pos hb m))

/-- Normalized masses sum to one when the total weight is positive. -/
theorem sum_normalized_weight (w : ℕ → ℝ≥0) (n m : ℕ)
    (h : 0 < normalizer w n m) :
    ∑ p : Bridge n m, weight w p / normalizer w n m = 1 := by
  rw [← Finset.sum_div, ← normalizer, div_self (ne_of_gt h)]

theorem law._proof_1 (w : ℕ → ℝ≥0) (n m : ℕ) (h : 0 < normalizer w n m) :
    ∑ p : Bridge n m, ((weight w p / normalizer w n m : ℝ≥0) : ℝ≥0∞) = 1 := by
  exact_mod_cast sum_normalized_weight w n m h

/-- The finite weighted-bridge probability law, defined only for positive total weight. -/
noncomputable def law (w : ℕ → ℝ≥0) (n m : ℕ) (h : 0 < normalizer w n m) :
    PMF (Bridge n m) :=
  PMF.ofFintype (fun p => ((weight w p / normalizer w n m : ℝ≥0) : ℝ≥0∞))
    (law._proof_1 w n m h)

end BGW.Probability.WeightedBridge

/-! ## Probability.WeightedBridge.Conditioning -/
namespace BGW.Probability.WeightedBridge
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ProbabilityTheory

/-- The total extended-nonnegative mass of a one-step weight sequence. -/
noncomputable def stepTotalMass (v : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ∑' k, (v k : ℝ≥0∞)

/-- The probability law on natural-valued steps proportional to `v`, defined under explicit
nonzero finite-total-mass hypotheses. -/
noncomputable def normalizedStepLaw (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) : PMF ℕ :=
  PMF.normalize (fun k => (v k : ℝ≥0∞)) hv0 hvtop

end BGW.Probability.WeightedBridge

/-! ## Probability.RandomWalk.Defs -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace BGW.Probability.RandomWalk

/-- `n`-fold convolution power of a step law on `ℤ`; the empty sum is `δ₀`.
For `ν = stepLaw μ` this is `walkLaw μ` (`intWalk_stepLaw`). -/
noncomputable def intWalk (ν : Measure ℤ) : ℕ → Measure ℤ
  | 0 => Measure.dirac 0
  | m + 1 => (intWalk ν m).conv ν

/-- Mean and variance of a law on `ℤ`. -/
noncomputable def mean (ν : Measure ℤ) : ℝ := ∫ z, (z : ℝ) ∂ν

/-- The second central moment of a law on `ℤ`. -/
noncomputable def variance (ν : Measure ℤ) : ℝ := ∫ z, ((z : ℝ) - mean ν) ^ 2 ∂ν

/-- `d` is the span: the largest `d` with support in some `b + dℤ`, in the divisibility sense
(every admissible `d'` divides `d`); `0 < d` excludes point masses. -/
def HasSpan (ν : Measure ℤ) (d : ℕ) : Prop :=
  0 < d ∧ (∃ b : ℤ, ∀ᵐ z ∂ν, (d : ℤ) ∣ z - b) ∧
    ∀ d' : ℕ, (∃ b : ℤ, ∀ᵐ z ∂ν, (d' : ℤ) ∣ z - b) → d' ∣ d

end BGW.Probability.RandomWalk

/-! ## Probability.BridgeConvergence.TiltedA2 -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
namespace BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge

/-- The law of `n` integer-pushed iid natural steps, defined by the existing random-walk convolution
power. `RandomWalk.map_sum_pi_eq_intWalk` gives the finite-product characterization. -/
noncomputable def sumMeasureZ (ν : PMF ℕ) (n : ℕ) : Measure ℤ :=
  BGW.Probability.RandomWalk.intWalk
    (Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure) n

/-- Natural-valued step weights taken from a PMF. -/
noncomputable def stepWeights (μ : PMF ℕ) : ℕ → ℝ≥0 :=
  fun k => (μ k).toNNReal

/-- First moment of a natural-valued step law as a real series. Its value is meaningful when
`Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal)`; otherwise the real `tsum` is totalized
to zero.
-/
noncomputable def stepMean (μ : PMF ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (μ k).toReal

end BGW.Probability.BridgeConvergence

/-! ## Probability.BridgeConvergence.TriangularGaussianLLTAuxInversion -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
open BGW.Probability.RandomWalk
namespace BGW.Probability.BridgeConvergence

/-- The integer-pushed law of a natural-valued step distribution. -/
noncomputable def stepIntegerMeasure (ν : PMF ℕ) : Measure ℤ :=
  Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure

end BGW.Probability.BridgeConvergence

/-! ## Probability.BridgeConvergence.ArbitraryWeights -/
namespace BGW.Probability.BridgeConvergence
open BGW.Probability.RandomWalk
open Filter Set MeasureTheory ProbabilityTheory
open scoped Asymptotics BigOperators ENNReal NNReal Topology

-- Use the normed-ring instance present in the original module's imports.
attribute [-instance] CommCStarAlgebra.toNormedCommRing in
/-- The complex generating series of arbitrary nonnegative weights. As with `complexStepPGF`,
`tsum` totalizes a nonsummable series to zero. -/
noncomputable def weightPGF (w : ℕ → ℝ≥0) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (w k : ℂ) * z ^ k

/-- The first positive weight index, written `i_w` in the discussion of Lemma 3.1. Mathlib's natural `sInf` returns zero for the empty set. -/
noncomputable def leastPositiveDegree (w : ℕ → ℝ≥0) : ℕ :=
  sInf {k : ℕ | w k ≠ 0}

/-- The mean ratio for a real tilt. The totalized definition needs no side condition; its
probabilistic and derivative interpretations use nonzero finite mass and summable real series.
The intended domain is `0 < q < ρ`. -/
noncomputable def tiltMean (w : ℕ → ℝ≥0) (q : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k) / ∑' k : ℕ, (w k : ℝ) * q ^ k

/-- The named normalization of existing exponentially tilted weights. This is only the
existing `normalizedStepLaw` constructor, not a new PMF construction. The scale and tilt are
nonnegative, and the two explicit mass hypotheses make the result a PMF. For an admissible zero
tilt `q = 0`, the result is `PMF.pure 0`. -/
noncomputable def normalizedTiltStepLaw (w : ℕ → ℝ≥0) (a q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞) : PMF ℕ :=
  WeightedBridge.normalizedStepLaw (WeightedBridge.tilt w a q) hq0 hqtop

/-- Normalize the raw tilt `WeightedBridge.tilt w 1 q`. Positive rescaling cancels in
normalization, so no arbitrary generating function is needed to specify this PMF. -/
noncomputable def normalizedTiltAt (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) : PMF ℕ :=
  normalizedTiltStepLaw w 1 q hq0 hqtop

end BGW.Probability.BridgeConvergence

/-! ## Analysis.RegularVariation.Defs -/
open Filter
open scoped Topology
namespace BGW.Analysis.RegularVariation

/-- Ratio slow variation at infinity. Positivity and measurability are not part
of this predicate; applications retain the needed hypotheses explicitly. -/
def SlowlyVarying (ℓ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ => ℓ (a * x) / ℓ x) atTop (𝓝 1)

end BGW.Analysis.RegularVariation

/-! ## StableTrees.Attraction.GeneratingFunctionSource -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk (mean variance)
open BGW.Analysis.RegularVariation (SlowlyVarying)

/-- The generating function `G(s) = E[s^ξ] = ∫ s ^ z dν(z)` of an integer law, with integer
powers. On natural support and `s ∈ [0, 1]` it is the probability generating function; outside
that range it is a totalized value with no asserted meaning. The Bochner-zero convention gives
`G(s) = 0` when the integrand is nonintegrable. -/
noncomputable def generatingFunction (ν : Measure ℤ) (s : ℝ) : ℝ :=
  ∫ z, s ^ z ∂ν

/-- The domain-of-attraction hypothesis used in Theorem 2.4:
`L` is slowly varying and `G(s) = 1 - m + m s + (1 - s)^α L(1/(1 - s))` for every `s ∈ (0, 1)`,
where `m = mean ν`. The mean is the Bochner value, hence `0` when the first moment is
nonintegrable; for probability laws with natural support, `.integrable` excludes this case when
`1 < α` (so nonintegrability implies `α ≤ 1`). For the optional printed endpoint `s = 0`,
setting `L 1 := generatingFunction ν 0 - 1 + mean ν` recovers the equation and changes no tail
condition.
Natural support, integrability and the index range are not part of this predicate. -/
structure IsGeneratingFunctionStable (ν : Measure ℤ) (α : ℝ) (L : ℝ → ℝ) : Prop where
  /-- The factor is ratio slowly varying. -/
  slowlyVarying : SlowlyVarying L
  /-- The generating-function expansion holds at every `s ∈ (0, 1)`. -/
  expansion : ∀ s ∈ Ioo (0 : ℝ) 1, generatingFunction ν s =
    1 - mean ν + mean ν * s + (1 - s) ^ α * L (1 / (1 - s))

end BGW.StableTrees.Attraction

/-! ## Defs.WalksCore -/
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Classical ENNReal NNReal Topology
namespace BiconditionedTreesMaps
open BGW.Probability

theorem weightRadius._proof_1 :
    @IsTopologicalRing ℂ
      (@UniformSpace.toTopologicalSpace ℂ
        (@PseudoMetricSpace.toUniformSpace ℂ
          (@SeminormedRing.toPseudoMetricSpace ℂ
            (@SeminormedCommRing.toSeminormedRing ℂ
              (@NormedCommRing.toSeminormedCommRing ℂ
                (@CommCStarAlgebra.toNormedCommRing ℂ instCommCStarAlgebraComplex))))))
      (@NonAssocRing.toNonUnitalNonAssocRing ℂ
        (@Ring.toNonAssocRing ℂ (@DivisionRing.toRing ℂ (@Field.toDivisionRing ℂ Complex.instField)))) :=
  NormedDivisionRing.to_isTopologicalDivisionRing.toIsTopologicalRing

attribute [local instance high] weightRadius._proof_1 in
/-- The complex power-series radius of a nonnegative weight sequence. -/
noncomputable def weightRadius (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)).radius

/-- All positive atoms lie in no proper translated integer lattice. -/
def WeightSpanOne (w : ℕ → ℝ≥0) : Prop :=
  ∀ (d : ℕ) (a : ℤ), (∀ k : ℕ, 0 < w k → (d : ℤ) ∣ (k : ℤ) - a) → d ∣ 1

/-- A positive tilt in the open disk of convergence. -/
def InteriorTilt (w : ℕ → ℝ≥0) (b : ℝ) : Prop :=
  0 < b ∧ ENNReal.ofReal b < weightRadius w

/-- The upper edge of the mean range, as the supremum of all interior tilted means. -/
noncomputable def upperTiltMean (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ⨆ b : {b : ℝ // InteriorTilt w b}, ENNReal.ofReal (tiltMean w b.val)

/-- Raw second moment of the normalized tilt, evaluated on the interior domain. -/
noncomputable def tiltedRawSecond (w : ℕ → ℝ≥0) (b : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) ^ 2 * (w k : ℝ) * b ^ k) / (weightPGF w b).re

/-- Variance of the normalized tilt, evaluated on the interior domain. -/
noncomputable def tiltedVariance (w : ℕ → ℝ≥0) (b : ℝ) : ℝ :=
  tiltedRawSecond w b - tiltMean w b ^ 2

/-- Endpoint per step at positive lengths, with denominator one at the empty row. -/
noncomputable def endpointRate (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  (x n : ℝ) / (max n 1 : ℕ)

/-- At every sufficiently large row, the tilt is interior and has the prescribed mean. -/
def MatchesEndpoint (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, InteriorTilt w (b n) ∧ tiltMean w (b n) = endpointRate x n

/-- The large-endpoint hypothesis. The interior series is bounded uniformly on the interior
portion of each compact set in the punctured closed disk, which is equivalent to using its
extension by zero on the boundary. The equivalent uses the principal complex power. -/
def LargeEndpointPGF (w : ℕ → ℝ≥0) (ρ c α : ℝ) : Prop :=
  0 < ρ ∧ 0 < c ∧ 0 < α ∧ weightRadius w = ENNReal.ofReal ρ ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | ‖z‖ ≤ ρ ∧ z ≠ (ρ : ℂ)} →
    ∃ B : ℝ, ∀ z ∈ K, ‖z‖ < ρ → ‖weightPGF w z‖ ≤ B) ∧
  Tendsto (fun z : ℂ => weightPGF w ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ))))
    (𝓝[{z : ℂ | ‖(ρ : ℂ) - z‖ < ρ}] (0 : ℂ)) (𝓝 1)

theorem WalkGaussianLLT._proof_1 : ((1 : ℕ) + 1).AtLeastTwo :=
  Nat.instAtLeastTwoHAddOfNat 1

-- The explicit numeral instance preserves the implementation's auxiliary reference.
local notation "twoReal" =>
  @OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast WalkGaussianLLT._proof_1)

/-- The uniform Gaussian approximation to the exponentially reweighted original atoms. -/
def WalkGaussianLLT (p : PMF ℕ) (x : ℕ → ℕ) (b v : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < v n) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ k : ℤ, -(x n : ℤ) ≤ k →
    |v n * (b n ^ ((x n : ℤ) + k) / (weightPGF (stepWeights p) (b n : ℂ)).re ^ n) *
        (sumMeasureZ p n).real {((x n : ℤ) + k)} -
      (Real.exp (-(((k : ℝ) / v n) ^ 2) / twoReal) / Real.sqrt (twoReal * Real.pi))| < δ

/-- The row of a normalized weighted bridge for each length. At length zero the
compatibility requirement forces the empty bridge. -/
def CompatibleBridges (w : ℕ → ℝ≥0) (x : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < WeightedBridge.normalizer w n (x n)

/-- The sum of the squares of the increments in a weighted bridge. -/
noncomputable def bridgeSquares {n x : ℕ} (a : WeightedBridge.Bridge n x) : ℝ :=
  ∑ i, (a.val i : ℝ) ^ 2

/-- Positive scales are used exactly. The value 1 completes an asymptotic family at
exceptional indices, with eventual positivity required by each limit using this definition. -/
noncomputable def positiveRowScale (s : ℝ) : ℝ :=
  if 0 < s then s else 1

/-- Concentration at a constant under varying row laws, tested by all positive error
thresholds. A PMF's outer measure gives the probability of every subset of its discrete carrier. -/
def RowConvergesInProbability {A : ℕ → Type} (p : (n : ℕ) → PMF (A n))
    (f : (n : ℕ) → A n → ℝ) (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => (p n).toOuterMeasure {a : A n | δ < |f n a - c|})
      atTop (𝓝 0)

/-- Concentration of the weighted-bridge square sum divided by the specified row scale. -/
def BridgeSquareLimit (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (s : ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < s n) ∧
  RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
    (fun n a => bridgeSquares a / positiveRowScale (s n)) c

/-- The stable generating-function hypothesis for a natural-valued step law. -/
def StableStep (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  1 < α ∧ α ≤ twoReal ∧
  Integrable (fun k : ℤ => (k : ℝ)) (stepIntegerMeasure p) ∧
  0 < mean (stepIntegerMeasure p) ∧
  IsGeneratingFunctionStable (stepIntegerMeasure p) α L

/-- Finiteness of the step law's raw second moment. -/
def FiniteSecondMoment (p : PMF ℕ) : Prop :=
  Integrable (fun k : ℤ => (k : ℝ) ^ 2) (stepIntegerMeasure p)

/-- The stable norming of the paper, with the finite-variance scale specified at each positive
length and the diverging asymptotic scale used in the infinite-variance case. -/
def StableNorming (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  Tendsto r atTop atTop ∧
  if FiniteSecondMoment p then
    ∀ n : ℕ, 0 < n → r n = Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure p) / twoReal)
  else
    (fun n => r n ^ α) ~[atTop] (fun n => (n : ℝ) * L (r n))

/-- The boundary law at a finite positive radius, specified by the normalized positive tilt. -/
structure BoundaryStep (w : ℕ → ℝ≥0) (ρ : ℝ≥0) where
  /-- The radius is positive. -/
  radius_pos : 0 < ρ
  /-- This is the actual radius of the complex series. -/
  radius_eq : weightRadius w = (ρ : ℝ≥0∞)
  /-- At least one weight is positive at the boundary. -/
  mass_ne_zero : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ 0
  /-- The boundary series has finite mass. -/
  mass_ne_top : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ ∞

/-- The step distribution with generating function `G(ρs)/G(ρ)`. -/
noncomputable def BoundaryStep.law {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep w ρ) : PMF ℕ :=
  normalizedTiltAt w ρ b.mass_ne_zero b.mass_ne_top

/-- The boundary generating-function condition also specifies the expansion at zero. -/
def BoundaryStableStep (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  StableStep p α L ∧ generatingFunction (stepIntegerMeasure p) 0 =
    1 - mean (stepIntegerMeasure p) + L 1

/-- The displacement from the unconditioned mean at row length `n`. -/
noncomputable def endpointDeviation (p : PMF ℕ) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  (x n : ℝ) - (n : ℝ) * mean (stepIntegerMeasure p)

/-- Positive relative tilts, eventually satisfying the endpoint equation in a boundary regime. -/
def MatchesBoundary (w : ℕ → ℝ≥0) (ρ : ℝ) (x : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  (∀ n, ε n ∈ Ioo (0 : ℝ) 1) ∧
  ∀ᶠ n in atTop, InteriorTilt w (ρ * (1 - ε n)) ∧
    tiltMean w (ρ * (1 - ε n)) = endpointRate x n

/-- The finite-variance correction in the boundary square limits, interpreted by cases. -/
noncomputable def boundarySquareCorrection (p : PMF ℕ) : ℝ :=
  if FiniteSecondMoment p then
    mean (stepIntegerMeasure p) ^ 2 / variance (stepIntegerMeasure p)
  else 0

end BiconditionedTreesMaps

/-! ## Statements.Walks -/
open BGW.Probability
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology
namespace BiconditionedTreesMaps

/-- Theorem 1.1 (i), `thm:LTT_bulk`. In the bulk mean range, the matched exponential
tilt gives a uniform Gaussian approximation at the row standard-deviation scale. -/
theorem theorem_1_1_i (p : PMF ℕ) (x : ℕ → ℕ) (γ : ℝ)
    (_hspan : HasSpan (stepIntegerMeasure p) 1)
    (_hlower : (leastPositiveDegree (stepWeights p) : ℝ) < γ)
    (_hupper : ENNReal.ofReal γ < upperTiltMean (stepWeights p))
    (_hx : Tendsto (endpointRate x) atTop (𝓝 γ)) :
    ∃ b : ℕ → ℝ, MatchesEndpoint (stepWeights p) x b ∧
      WalkGaussianLLT p x b
        (fun n => Real.sqrt ((n : ℝ) * tiltedVariance (stepWeights p) (b n))) := sorry

/-- Theorem 1.1 (ii), `thm:LTT_small_endpoint`. For diverging sublinear endpoints and
positive atoms at zero and one, the matched-tilt local limit has variance scale `xₙ`. -/
theorem theorem_1_1_ii (p : PMF ℕ) (x : ℕ → ℕ)
    (_h0 : 0 < p 0) (_h1 : 0 < p 1)
    (_hx : Tendsto x atTop atTop) (_hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    ∃ b : ℕ → ℝ, MatchesEndpoint (stepWeights p) x b ∧
      WalkGaussianLLT p x b (fun n => Real.sqrt (x n)) := sorry

/-- Theorem 1.1 (iii), `thm:LTT_large_endpoint`. For superlinear endpoints and the
algebraic disk asymptotic, the matched-tilt Gaussian variance scale is `xₙ²/(αn)`. -/
theorem theorem_1_1_iii (p : PMF ℕ) (x : ℕ → ℕ) (ρ c α : ℝ)
    (_hspan : HasSpan (stepIntegerMeasure p) 1)
    (_hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop) :
    ∃ b : ℕ → ℝ, MatchesEndpoint (stepWeights p) x b ∧
      WalkGaussianLLT p x b (fun n => Real.sqrt ((x n : ℝ) ^ 2 / (α * n))) := sorry

/-- Theorem 2.4, `thm:lls1`. Sublinear negative deviations larger than the stable norming
satisfy the uniform Gaussian local limit with variance scale `(α−1)|λₙ|/εₙ`. -/
theorem theorem_2_4 (p : PMF ℕ) (x : ℕ → ℕ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hspan : HasSpan (stepIntegerMeasure p) 1) (_hstable : StableStep p α L)
    (_hr : StableNorming p α L r)
    (_hlarge : Tendsto (fun n => endpointDeviation p x n / r n) atTop atBot)
    (_hsub : Tendsto (fun n => (endpointDeviation p x n) / (max n 1 : ℕ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, MatchesBoundary (stepWeights p) 1 x ε ∧
      WalkGaussianLLT p x (fun n => 1 - ε n)
        (fun n => Real.sqrt ((α - 1) * |endpointDeviation p x n| / ε n)) := sorry

/-- Lemma 3.1 (i), `lem:tilting`. A positive exponential tilt preserves the weighted
bridge law on increments at fixed length and endpoint. -/
theorem lemma_3_1_i (w : ℕ → ℝ≥0) (n x : ℕ) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (h : 0 < WeightedBridge.normalizer w n x) :
    WeightedBridge.law (WeightedBridge.tilt w a b) n x
        ((WeightedBridge.normalizer_tilt_pos_iff w ha hb n x).2 h) =
      WeightedBridge.law w n x h := sorry

/-- Lemma 3.1 (ii), `lem:tilting`. At a positive tilt up to the radius, a finite first
derivative lets us normalize the weights by `G(b)` and the resulting mean is `Ψ(b)`. -/
theorem lemma_3_1_ii (w : ℕ → ℝ≥0) (b : ℝ≥0)
    (_hb : 0 < b) (_hρ : (b : ℝ≥0∞) ≤ weightRadius w)
    (_hsupp : ∃ k : ℕ, 0 < w k)
    (_hfirst : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * (b : ℝ) ^ k)) :
    ∃ p : PMF ℕ,
      (∀ k : ℕ, (p k).toReal = (w k : ℝ) * (b : ℝ) ^ k / (weightPGF w (b : ℂ)).re) ∧
      stepMean p = tiltMean w b := sorry

/-- Proposition A.1, `prop:ctegeneric`. In the bulk mean range, the square sum per
step converges in probability to the raw second moment at the limiting tilt. -/
theorem proposition_A_1 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (γ : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hlower : (leastPositiveDegree w : ℝ) < γ)
    (_hupper : ENNReal.ofReal γ < upperTiltMean w)
    (_hx : Tendsto (endpointRate x) atTop (𝓝 γ)) :
    ∃ b : ℝ, InteriorTilt w b ∧ tiltMean w b = γ ∧
      BridgeSquareLimit w x h (fun n => n) (tiltedRawSecond w b) := sorry

/-- Proposition A.2, `prop:ctegencritfewvertices`. With a diverging sublinear endpoint
and positive weights at zero and one, the square sum divided by the endpoint
converges in probability to one. -/
theorem proposition_A_2 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (_hρ : 0 < weightRadius w) (_h0 : 0 < w 0) (_h1 : 0 < w 1)
    (_hx : Tendsto x atTop atTop) (_hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    BridgeSquareLimit w x h (fun n => x n) 1 := sorry

/-- Proposition A.3, `prop:ctenongenericnegativeindex`. For superlinear endpoints
under the disk hypothesis of Theorem 3.2 (iii), the square sum times `n/xₙ²`
converges in probability to `(α+1)/α`. -/
theorem proposition_A_3 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ c α : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hG : LargeEndpointPGF w ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop) :
    BridgeSquareLimit w x h (fun n => (x n : ℝ) ^ 2 / n) ((α + 1) / α) := sorry

/-- Proposition A.4, `prop:cte_nongenstable_lambda_moins_infini`. In the sublinear
large-negative-deviation regime, the square sum times `εₙ/|λₙ|` concentrates at
`α−1` plus the finite-variance correction. -/
theorem proposition_A_4 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hlarge : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atBot)
    (_hsub : Tendsto (fun n => (endpointDeviation bd.law x n) / (max n 1 : ℕ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, MatchesBoundary w ρ x ε ∧
      BridgeSquareLimit w x h (fun n => |endpointDeviation bd.law x n| / ε n)
        (α - 1 + boundarySquareCorrection bd.law) := sorry

/-- Proposition A.5, `prop:ctealpha2`. At Gaussian stable index and finite normalized
displacement, the square sum divided by `rₙ²` converges in probability to two plus
twice the finite-variance correction. -/
theorem proposition_A_5 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law 2 L)
    (_hr : StableNorming bd.law 2 L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop (𝓝 lam)) :
    BridgeSquareLimit w x h (fun n => r n ^ 2) (2 + 2 * boundarySquareCorrection bd.law) := sorry

end BiconditionedTreesMaps
