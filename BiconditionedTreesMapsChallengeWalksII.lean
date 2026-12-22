/-
Portions from random-trees-lean, copyright (c) 2026 Igor Kortchemski.
Released under the Apache 2.0 license.
-/
module

public import Mathlib

/-!
Weighted bridges are finite words of nonnegative increments conditioned on their sum.
The paths are centered step paths in the J₁ topology. The local-limit input concerns
the unconditioned tilted walk. The condensation law deletes the first maximum
and compares the remaining centered increments in total variation.
The Skorokhod metric is fixed by `dist_eq_j1Dist` and metric extensionality.
The Gaussian means and covariances in `law_eq_iff` fix the finite-dimensional
laws. Evaluation cylinders generate the Borel σ-algebra on continuous paths.
-/

@[expose] public section
set_option autoImplicit false
set_option warn.sorry false
set_option linter.auxLemma false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal Topology Classical ProbabilityTheory BigOperators Asymptotics
-- Preserve the library's explicit order and numeral instance arguments.
local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))

namespace BGW.Probability.RandomWalk
end BGW.Probability.RandomWalk
namespace BGW.Skorokhod
end BGW.Skorokhod
open BGW BGW.Probability BGW.Skorokhod

namespace BGW.Probability.WeightedBridge
def Bridge (n m : ℕ) := {x : Fin n → ℕ // ∑ i, x i = m}
end BGW.Probability.WeightedBridge

theorem BGW.Probability.WeightedBridge.instFintypeBridge._proof_2 : ∀ (n m : ℕ) (p : WeightedBridge.Bridge n m) (i : Fin n), p.val i < m.succ := by sorry

namespace BGW.Probability.WeightedBridge
theorem step_le {n m : ℕ} (p : Bridge n m) (i : Fin n) : p.val i ≤ m := by
  calc
    p.val i ≤ ∑ j, p.val j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = m := p.property
end BGW.Probability.WeightedBridge

theorem BGW.Probability.WeightedBridge.instFintypeBridge._proof_1 : ∀ (n m : ℕ), Function.Injective fun (p : WeightedBridge.Bridge n m) (i : Fin n) =>
      (⟨p.val i, Nat.lt_succ_of_le (WeightedBridge.step_le p i)⟩ : Fin (m + 1)) := by sorry

namespace BGW.Probability.WeightedBridge
noncomputable instance instFintypeBridge (n m : ℕ) : Fintype (Bridge n m) :=
  Fintype.ofInjective
    (fun p i => (⟨p.val i, instFintypeBridge._proof_2 n m p i⟩ : Fin (m + 1)))
    (instFintypeBridge._proof_1 n m)

def weight {n m : ℕ} (w : ℕ → ℝ≥0) (p : Bridge n m) : ℝ≥0 :=
  ∏ i, w (p.val i)

noncomputable def normalizer (w : ℕ → ℝ≥0) (n m : ℕ) : ℝ≥0 :=
  ∑ p : Bridge n m, weight w p
end BGW.Probability.WeightedBridge

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod
def CompatibleBridges (w : ℕ → ℝ≥0) (x : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < WeightedBridge.normalizer w n (x n)
end BiconditionedTreesMaps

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
open BGW BGW.Probability BGW.Skorokhod
attribute [local instance high] weightRadius._proof_1 in
noncomputable def weightRadius (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)).radius

noncomputable def endpointRate (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  (x n : ℝ) / (max n 1 : ℕ)
end BiconditionedTreesMaps

namespace BGW.Skorokhod
structure D (T : ℝ) (E : Type*) [TopologicalSpace E] where

  toFun : Set.Icc (0 : ℝ) T → E

  isCadlag' : IsCadlag toFun
end BGW.Skorokhod

theorem BGW.Skorokhod.instFunLikeDElemRealIccOfNat._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] (f g : BGW.Skorokhod.D T E), f.toFun = g.toFun → f = g := by sorry

instance BGW.Skorokhod.instFunLikeDElemRealIccOfNat.{u_1} : {T : ℝ} → {E : Type u_1} → [inst : TopologicalSpace E] → FunLike (BGW.Skorokhod.D T E) (↑(Set.Icc 0 T)) E :=
  fun {T} {E} [TopologicalSpace E] =>
    DFunLike.mk BGW.Skorokhod.D.toFun fun f g h => BGW.Skorokhod.instFunLikeDElemRealIccOfNat._proof_1 f g h

namespace BGW.Skorokhod
abbrev TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T
variable {T : ℝ} {E : Type*}
noncomputable def j1Dist [PseudoMetricSpace E] (f g : D T E) : ℝ :=
  ⨅ σ : TimeChange T, max (⨆ t, |((σ t : ℝ)) - t|) (⨆ t, dist (f t) (g (σ t)))
end BGW.Skorokhod

/-- The Skorokhod metric, pinned by `dist_eq_j1Dist`. -/
noncomputable instance BGW.Skorokhod.instMetricSpace.{u_1} : {T : ℝ} → {E : Type u_1} → [inst : MetricSpace E] → MetricSpace (BGW.Skorokhod.D T E) :=
  fun {T} {E} [MetricSpace E] =>
    { dist := BGW.Skorokhod.j1Dist, dist_self := by sorry, dist_comm := by sorry,
      dist_triangle := by sorry, eq_of_dist_eq_zero := by sorry }

namespace BGW.Skorokhod
variable {T : ℝ} {E : Type*}
noncomputable instance instMeasurableSpace [MetricSpace E] : MeasurableSpace (D T E) :=
  borel (D T E)
end BGW.Skorokhod

theorem BGW.Skorokhod.ofContinuous._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] (f : C(↑(Set.Icc 0 T), E)), IsCadlag ⇑f := by sorry

def BGW.Skorokhod.ofContinuous.{u_1} : {T : ℝ} → {E : Type u_1} → [inst : TopologicalSpace E] → C(↑(Set.Icc 0 T), E) → BGW.Skorokhod.D T E :=
  fun {T} {E} [TopologicalSpace E] f => BGW.Skorokhod.D.mk (⇑f) (BGW.Skorokhod.ofContinuous._proof_1 f)

theorem BGW.Probability.BridgeConvergence.linearPath._proof_1 : ∀ (c : ℝ), Continuous fun t : Set.Icc (0 : ℝ) 1 => c * (t : ℝ) := by sorry

noncomputable def BGW.Probability.BridgeConvergence.linearPath : ℝ → BGW.Skorokhod.D 1 ℝ :=
  fun c =>
    BGW.Skorokhod.ofContinuous
      (ContinuousMap.mk (fun t => c * ↑t) (BGW.Probability.BridgeConvergence.linearPath._proof_1 c))

theorem BGW.Probability.BridgeConvergence.driftPath._proof_1 : ∀ (c : ℝ) (x : BGW.Skorokhod.D 1 ℝ), IsCadlag (⇑x - ⇑(BGW.Probability.BridgeConvergence.linearPath c)) := by sorry

noncomputable def BGW.Probability.BridgeConvergence.driftPath : ℝ → BGW.Skorokhod.D 1 ℝ → BGW.Skorokhod.D 1 ℝ :=
  fun c x =>
    BGW.Skorokhod.D.mk (fun t => x t - (BGW.Probability.BridgeConvergence.linearPath c) t)
      (BGW.Probability.BridgeConvergence.driftPath._proof_1 c x)

namespace BGW.Probability.RealWalk
def partialSum (ω : ℕ → ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, ω i
end BGW.Probability.RealWalk

theorem BGW.Skorokhod.isCadlag_stepPath : ∀ {T : ℝ} (n : ℕ) (b : ℝ) (ω : ℕ → ℝ), IsCadlag fun t : Icc (0 : ℝ) T => BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / b := by sorry

namespace BGW.Skorokhod
noncomputable def realStepPath (T : ℝ) (n : ℕ) (b : ℝ) (ω : ℕ → ℝ) : D T ℝ where
  toFun t := BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / b
  isCadlag' := isCadlag_stepPath n b ω
end BGW.Skorokhod

namespace BGW.Probability.BridgeConvergence
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
noncomputable def movingWalkPath (m : ℕ) (B : ℝ) (n : ℕ) (ω : ℕ → ℕ) : D 1 ℝ :=
  driftPath ((m : ℝ) / B)
    (BGW.Skorokhod.realStepPath 1 n B (fun i => (ω i : ℝ)))

def extendIncrements {n : ℕ} (x : Fin n → ℕ) : ℕ → ℕ :=
  fun i => if hi : i < n then x ⟨i, hi⟩ else 0
end BGW.Probability.BridgeConvergence

theorem BGW.Probability.WeightedBridge.law._proof_1 : ∀ (w : ℕ → ℝ≥0) (n m : ℕ), 0 < WeightedBridge.normalizer w n m →
    ∑ p : WeightedBridge.Bridge n m,
      ((WeightedBridge.weight w p / WeightedBridge.normalizer w n m : ℝ≥0) : ℝ≥0∞) = 1 := by sorry

namespace BGW.Probability.WeightedBridge
noncomputable def law (w : ℕ → ℝ≥0) (n m : ℕ) (h : 0 < normalizer w n m) :
    PMF (Bridge n m) :=
  PMF.ofFintype (fun p => ((weight w p / normalizer w n m : ℝ≥0) : ℝ≥0∞))
    (law._proof_1 w n m h)
end BGW.Probability.WeightedBridge

theorem BGW.Probability.BridgeConvergence.weightedMovingBridgeLaw._proof_1 : ∀ (w : ℕ → NNReal) (x : ℕ → ℕ) (B : ℕ → ℝ) (n : ℕ) (hpos : 0 < BGW.Probability.WeightedBridge.normalizer w n (x n)),
  MeasureTheory.IsProbabilityMeasure
    (@MeasureTheory.Measure.map (WeightedBridge.Bridge n (x n)) (D 1 ℝ) ⊤ _
      (fun p : WeightedBridge.Bridge n (x n) =>
        BGW.Probability.BridgeConvergence.movingWalkPath (x n) (B n) n
          (BGW.Probability.BridgeConvergence.extendIncrements p.val))
      (@PMF.toMeasure _ ⊤ (WeightedBridge.law w n (x n) hpos))) := by sorry

noncomputable def BGW.Probability.BridgeConvergence.weightedMovingBridgeLaw : (w : ℕ → NNReal) →
  (x : ℕ → ℕ) →
    (ℕ → ℝ) →
      (n : ℕ) →
        0 < BGW.Probability.WeightedBridge.normalizer w n (x n) → MeasureTheory.ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ) :=
  fun w x B n hpos =>
    let x_1 : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
    Subtype.mk
      (MeasureTheory.Measure.map
        (fun p : WeightedBridge.Bridge n (x n) =>
          BGW.Probability.BridgeConvergence.movingWalkPath (x n) (B n) n
            (BGW.Probability.BridgeConvergence.extendIncrements p.val))
        (BGW.Probability.WeightedBridge.law w n (x n) hpos).toMeasure)
      (BGW.Probability.BridgeConvergence.weightedMovingBridgeLaw._proof_1 w x B n hpos)

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence
noncomputable def positiveRowScale (s : ℝ) : ℝ :=
  if 0 < s then s else 1
end BiconditionedTreesMaps

theorem BiconditionedTreesMaps.BridgePathLimit._proof_1 : OpensMeasurableSpace (BGW.Skorokhod.D 1 ℝ) := by sorry

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence
attribute [local instance high] BridgePathLimit._proof_1 in
def BridgePathLimit (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (s : ℕ → ℝ) (lim : ProbabilityMeasure (D 1 ℝ)) : Prop :=
  (∀ᶠ n in atTop, 0 < s n) ∧
  Tendsto (fun n => weightedMovingBridgeLaw w x (fun j => positiveRowScale (s j)) n (h n))
    atTop (𝓝 lim)
end BiconditionedTreesMaps

theorem BGW.ContinuumTrees.BrownianD.wienerPathLaw._proof_1 : ContinuousConstSMul ℝ ℝ := by sorry

/-- The continuous Brownian bridge law, pinned by `law_eq_iff`. -/
noncomputable def BGW.ContinuumTrees.BrownianBridge.law : ProbabilityMeasure C(unitInterval, ℝ) :=
  sorry

-- Use the development's height for the bridge-law hole when Lean computes
-- the heights of the dependent bridge and excursion definitions.
run_cmd Lean.modifyEnv fun env =>
  Lean.setDefHeightOverride env `BGW.ContinuumTrees.BrownianBridge.law 53

attribute [local instance high] BGW.ContinuumTrees.BrownianD.wienerPathLaw._proof_1 in
theorem BGW.ContinuumTrees.BrownianD.bridgeD._proof_1 : ∀ (c : NNReal),
  MeasureTheory.IsProbabilityMeasure
    (MeasureTheory.Measure.map (fun g : C(unitInterval, ℝ) => BGW.Skorokhod.ofContinuous (T := 1) ((c : ℝ) • g)) (BGW.ContinuumTrees.BrownianBridge.law : Measure C(unitInterval, ℝ))) := by sorry

attribute [local instance high] BGW.ContinuumTrees.BrownianD.wienerPathLaw._proof_1 in
noncomputable def BGW.ContinuumTrees.BrownianD.bridgeD : NNReal → MeasureTheory.ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ) :=
  fun c =>
    Subtype.mk
      (MeasureTheory.Measure.map (fun g : C(unitInterval, ℝ) => BGW.Skorokhod.ofContinuous (T := 1) ((c : ℝ) • g)) (BGW.ContinuumTrees.BrownianBridge.law : Measure C(unitInterval, ℝ)))
      (BGW.ContinuumTrees.BrownianD.bridgeD._proof_1 c)

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence
def RowConvergesInProbability {A : ℕ → Type} (p : (n : ℕ) → PMF (A n))
    (f : (n : ℕ) → A n → ℝ) (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => (p n).toOuterMeasure {a : A n | δ < |f n a - c|})
      atTop (𝓝 0)

noncomputable def bridgeSquares {n x : ℕ} (a : WeightedBridge.Bridge n x) : ℝ :=
  ∑ i, (a.val i : ℝ) ^ 2

def BridgeSquareLimit (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (s : ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < s n) ∧
  RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
    (fun n a => bridgeSquares a / positiveRowScale (s n)) c

def WeightSpanOne (w : ℕ → ℝ≥0) : Prop :=
  ∀ (d : ℕ) (a : ℤ), (∀ k : ℕ, 0 < w k → (d : ℤ) ∣ (k : ℤ) - a) → d ∣ 1
end BiconditionedTreesMaps

namespace BGW.Probability.BridgeConvergence
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
attribute [-instance] CommCStarAlgebra.toNormedCommRing in
noncomputable def weightPGF (w : ℕ → ℝ≥0) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (w k : ℂ) * z ^ k
end BGW.Probability.BridgeConvergence

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence
def LargeEndpointPGF (w : ℕ → ℝ≥0) (ρ c α : ℝ) : Prop :=
  0 < ρ ∧ 0 < c ∧ 0 < α ∧ weightRadius w = ENNReal.ofReal ρ ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | ‖z‖ ≤ ρ ∧ z ≠ (ρ : ℂ)} →
    ∃ B : ℝ, ∀ z ∈ K, ‖z‖ < ρ → ‖weightPGF w z‖ ≤ B) ∧
  Tendsto (fun z : ℂ => weightPGF w ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ))))
    (𝓝[{z : ℂ | ‖(ρ : ℂ) - z‖ < ρ}] (0 : ℂ)) (𝓝 1)

end BiconditionedTreesMaps

namespace BGW.Probability.WeightedBridge
noncomputable def stepTotalMass (v : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ∑' k, (v k : ℝ≥0∞)

def tilt (w : ℕ → ℝ≥0) (a b : ℝ≥0) : ℕ → ℝ≥0 :=
  fun k => a * b ^ k * w k
end BGW.Probability.WeightedBridge

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence
structure BoundaryStep (w : ℕ → ℝ≥0) (ρ : ℝ≥0) where

  radius_pos : 0 < ρ

  radius_eq : weightRadius w = (ρ : ℝ≥0∞)

  mass_ne_zero : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ 0

  mass_ne_top : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ ∞
end BiconditionedTreesMaps

theorem BiconditionedTreesMaps.WalkGaussianLLT._proof_1 : (1 + 1).AtLeastTwo := by sorry

namespace BGW.Probability.BridgeConvergence
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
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
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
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
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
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
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def FiniteSecondMoment (p : PMF ℕ) : Prop :=
  Integrable (fun k : ℤ => (k : ℝ) ^ 2) (stepIntegerMeasure p)
end BiconditionedTreesMaps

namespace BGW.Probability.RandomWalk
noncomputable def variance (ν : Measure ℤ) : ℝ := ∫ z, ((z : ℝ) - mean ν) ^ 2 ∂ν
end BGW.Probability.RandomWalk

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def StableNorming (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  Tendsto r atTop atTop ∧
  if FiniteSecondMoment p then
    ∀ n : ℕ, 0 < n → r n = Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure p) / twoReal[WalkGaussianLLT._proof_1])
  else
    (fun n => r n ^ α) ~[atTop] (fun n => (n : ℝ) * L (r n))

noncomputable def endpointDeviation (p : PMF ℕ) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  (x n : ℝ) - (n : ℝ) * mean (stepIntegerMeasure p)
end BiconditionedTreesMaps

theorem BGW.StableTrees.stableBridgeAtLaw._proof_1 : (1 + 1).AtLeastTwo := by sorry

theorem BGW.Skorokhod.restrict._proof_2 : ∀ {T a : ℝ}, a ≤ T → ∀ (t : Set.Icc (0 : ℝ) a), 0 ≤ᵣ (t : ℝ) ∧ (t : ℝ) ≤ᵣ T := by sorry

theorem BGW.Skorokhod.restrict._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : BGW.Skorokhod.D T E),
  IsCadlag fun t : Icc (0 : ℝ) a => f ⟨t.val, ⟨t.property.left, LE.le.trans t.property.right haT⟩⟩ := by sorry

def BGW.Skorokhod.restrict.{u_1} : {T : ℝ} → {E : Type u_1} → [inst : TopologicalSpace E] → {a : ℝ} → a ≤ T → BGW.Skorokhod.D T E → BGW.Skorokhod.D a E :=
  fun {T} {E} [TopologicalSpace E] {a} haT f =>
    BGW.Skorokhod.D.mk (fun t => f (Subtype.mk (↑t) (BGW.Skorokhod.restrict._proof_2 haT t)))
      (BGW.Skorokhod.restrict._proof_1 haT f)

theorem BGW.StableTrees.stableBridgeAtLaw._proof_2 : ∀ (a : ℝ), a < 1 → a ≤ᵣ 1 := by sorry

theorem BGW.StableTrees.Scalar.stableDensity._proof_1 : (1 + 1).AtLeastTwo := by sorry

namespace BGW.StableTrees.Scalar
open Complex
noncomputable def stableCF (α θ : ℝ) : ℂ := cexp ((-(θ * I)) ^ (α : ℂ))

noncomputable def stableDensity (α x : ℝ) : ℝ :=
  (1 / (twoReal[stableDensity._proof_1] * Real.pi)) * (∫ θ : ℝ, stableCF α θ * cexp (-(θ * x * I))).re
end BGW.StableTrees.Scalar

namespace BGW.StableTrees
open BGW.Skorokhod
noncomputable def stableDensityAt (θ t x : ℝ) : ℝ :=
  t ^ (-1 / θ) * Scalar.stableDensity θ (t ^ (-1 / θ) * x)
end BGW.StableTrees

theorem BGW.StableTrees.bridgePrefixWeightAt._proof_1 : ∀ (a : ℝ), 0 ≤ a → 0 ≤ᵣ a ∧ a ≤ᵣ a := by sorry

noncomputable def BGW.StableTrees.bridgePrefixWeightAt : ℝ → ℝ → (a : ℝ) → 0 ≤ a → BGW.Skorokhod.D a ℝ → ℝ :=
  fun θ lam a ha f =>
    BGW.StableTrees.stableDensityAt θ (1 - a)
        (lam - f (Subtype.mk a (BGW.StableTrees.bridgePrefixWeightAt._proof_1 a ha))) /
      BGW.StableTrees.Scalar.stableDensity θ lam

namespace BGW.StableTrees
open BGW.Skorokhod
noncomputable def bridgePrefixLawAt (θ lam a : ℝ) (ha : 0 ≤ a) (P : Measure (D a ℝ)) :
    Measure (D a ℝ) :=
  P.withDensity fun f => ENNReal.ofReal (bridgePrefixWeightAt θ lam a ha f)
end BGW.StableTrees

theorem BGW.StableTrees.stableBridgeAtLaw._proof_3 : ∀ (a : ℝ), 0 < a → 0 ≤ᵣ a := by sorry

theorem BGW.StableTrees.stableProcessLaw._proof_1 : (1 + 1).AtLeastTwo := by sorry

theorem BGW.StableTrees.stableLaw._proof_2 : (1 + 1).AtLeastTwo := by sorry

theorem BGW.StableTrees.stableLaw._proof_1 :
  ∀ (θ : Real),
  And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) θ)
      (@LE.le Real Real.instLE θ
        (@OfNat.ofNat Real (nat_lit 2)
          (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) →
    @MeasureTheory.IsProbabilityMeasure Real Real.measurableSpace
      (@MeasureTheory.Measure.withDensity Real
        (@MeasureTheory.MeasureSpace.toMeasurableSpace Real Real.measureSpace)
        (@MeasureTheory.MeasureSpace.volume Real Real.measureSpace) fun x =>
        ENNReal.ofReal (BGW.StableTrees.Scalar.stableDensity θ x)) := by sorry

theorem BGW.StableTrees.stableLaw._proof_3 : IsProbabilityMeasure (Measure.dirac (0 : ℝ)) := by sorry

noncomputable def BGW.StableTrees.stableLaw : ℝ → MeasureTheory.ProbabilityMeasure ℝ :=
  fun θ =>
    if hθ : 1 < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLaw._proof_2] then
      Subtype.mk
        (MeasureTheory.MeasureSpace.volume.withDensity fun x => ENNReal.ofReal (BGW.StableTrees.Scalar.stableDensity θ x))
        (BGW.StableTrees.stableLaw._proof_1 θ hθ)
    else Subtype.mk (MeasureTheory.Measure.dirac 0) BGW.StableTrees.stableLaw._proof_3

namespace BGW.StableTrees
open BGW.Skorokhod
noncomputable def stableLawAt (θ t : ℝ) : ProbabilityMeasure ℝ :=
  (stableLaw θ).map (fun x => t ^ (1 / θ) * x)

structure IsStableLevyLaw (θ T : ℝ) (P : ProbabilityMeasure (D T ℝ)) : Prop where

  start : ∀ h : 0 ≤ T, ∀ᵐ f : D T ℝ ∂(P : Measure (D T ℝ)), f ⟨0, le_rfl, h⟩ = 0

  increments : ∀ (k : ℕ) (t : Fin (k + 1) → Set.Icc (0 : ℝ) T),
    StrictMono t → (t 0 : ℝ) = 0 →
    Measure.map (fun f : D T ℝ => fun i : Fin k => f (t i.succ) - f (t i.castSucc))
      (P : Measure (D T ℝ)) =
      Measure.pi (fun i : Fin k =>
        (stableLawAt θ ((t i.succ : ℝ) - t i.castSucc) : Measure ℝ))
end BGW.StableTrees

theorem BGW.StableTrees.stableProcessLaw._proof_2 : ∀ (θ T : ℝ), (1 < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ 0 < T → ∃ P, BGW.StableTrees.IsStableLevyLaw θ T P := by sorry

theorem BGW.StableTrees.stableProcessLaw._proof_3 : ∀ (T : ℝ),
  MeasureTheory.IsProbabilityMeasure
    (MeasureTheory.Measure.dirac (BGW.Skorokhod.ofContinuous (ContinuousMap.const (Set.Icc (0 : ℝ) T) (0 : ℝ)))) := by sorry

noncomputable def BGW.StableTrees.stableProcessLaw : ℝ → (T : ℝ) → MeasureTheory.ProbabilityMeasure (BGW.Skorokhod.D T ℝ) :=
  fun θ T =>
    if h : (1 < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ 0 < T then Classical.choose (BGW.StableTrees.stableProcessLaw._proof_2 θ T h)
    else
      Subtype.mk (MeasureTheory.Measure.dirac (BGW.Skorokhod.ofContinuous (ContinuousMap.const (Set.Icc (0 : ℝ) T) (0 : ℝ))))
        (BGW.StableTrees.stableProcessLaw._proof_3 T)

theorem BGW.StableTrees.stableBridgeAtLaw._proof_4 : (0 : ℝ) ≤ᵣ 1 ∧ (1 : ℝ) ≤ᵣ 1 := by sorry

theorem BGW.StableTrees.stableBridgeAtLaw._proof_5 : MeasureTheory.OuterMeasureClass (MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ)) (BGW.Skorokhod.D 1 ℝ) := by sorry

theorem BGW.StableTrees.stableBridgeAtLaw._proof_6 : ∀ (θ lam : ℝ),
  1 < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableBridgeAtLaw._proof_1] →
    ∃ x : ProbabilityMeasure (D 1 ℝ),
      (∀ (a : ℝ) (ha : 0 < a) (ha1 : a < 1),
          MeasureTheory.Measure.map (BGW.Skorokhod.restrict (BGW.StableTrees.stableBridgeAtLaw._proof_2 a ha1)) ↑x =
            BGW.StableTrees.bridgePrefixLawAt θ lam a (BGW.StableTrees.stableBridgeAtLaw._proof_3 a ha)
              ↑(BGW.StableTrees.stableProcessLaw θ a)) ∧
        @Filter.Eventually (D 1 ℝ) (fun f =>
          f ⟨1, BGW.StableTrees.stableBridgeAtLaw._proof_4⟩ = lam ∧
            Function.leftLim ⇑f ⟨1, BGW.StableTrees.stableBridgeAtLaw._proof_4⟩ = lam)
          (@MeasureTheory.ae (D 1 ℝ) (Measure (D 1 ℝ)) _ BGW.StableTrees.stableBridgeAtLaw._proof_5
            (x : Measure (D 1 ℝ))) := by sorry

theorem BGW.StableTrees.stableBridgeAtLaw._proof_7 : IsCadlag (fun _ : Set.Icc (0 : ℝ) 1 => (0 : ℝ)) := by sorry

theorem BGW.StableTrees.stableBridgeAtLaw._proof_8 : IsProbabilityMeasure (Measure.dirac (⟨fun _ => 0, BGW.StableTrees.stableBridgeAtLaw._proof_7⟩ : D 1 ℝ)) := by sorry

noncomputable def BGW.StableTrees.stableBridgeAtLaw : ℝ → ℝ → MeasureTheory.ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ) :=
  fun θ lam =>
    if hθ : 1 < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableBridgeAtLaw._proof_1] then @Classical.choose _ _ (BGW.StableTrees.stableBridgeAtLaw._proof_6 θ lam hθ)
    else
      Subtype.mk
        (MeasureTheory.Measure.dirac (BGW.Skorokhod.D.mk (fun x => 0) BGW.StableTrees.stableBridgeAtLaw._proof_7))
        BGW.StableTrees.stableBridgeAtLaw._proof_8

namespace BGW.Probability.BridgeConvergence
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
noncomputable def centeredStableBridgeLaw (θ lam : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (BGW.StableTrees.stableBridgeAtLaw θ lam).map (driftPath lam)
end BGW.Probability.BridgeConvergence

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction

def InteriorTilt (w : ℕ → ℝ≥0) (b : ℝ) : Prop :=
  0 < b ∧ ENNReal.ofReal b < weightRadius w
end BiconditionedTreesMaps

namespace BGW.Probability.BridgeConvergence
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
noncomputable def tiltMean (w : ℕ → ℝ≥0) (q : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k) / ∑' k : ℕ, (w k : ℝ) * q ^ k
end BGW.Probability.BridgeConvergence

theorem BGW.Skorokhod.dist_eq_j1Dist.{u_1} {T : ℝ} {E : Type u_1} [MetricSpace E]
    (f g : D T E) : dist f g = j1Dist f g := rfl

/-- The mean and covariance fix every Gaussian finite-dimensional marginal.
Evaluation cylinders generate the Borel σ-algebra of the continuous path space. -/
theorem BGW.ContinuumTrees.BrownianBridge.law_eq_iff
    (μ : ProbabilityMeasure C(unitInterval, ℝ)) :
    μ = BGW.ContinuumTrees.BrownianBridge.law ↔
      IsGaussianProcess (fun t (f : C(unitInterval, ℝ)) => f t) (μ : Measure C(unitInterval, ℝ)) ∧
      (∀ t : unitInterval, ∫ f : C(unitInterval, ℝ), f t ∂(μ : Measure C(unitInterval, ℝ)) = 0) ∧
      (∀ s t : unitInterval,
        cov[fun f : C(unitInterval, ℝ) => f s, fun f : C(unitInterval, ℝ) => f t;
          (μ : Measure C(unitInterval, ℝ))] = min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)) := by
  sorry
namespace BGW.Probability.BridgeConvergence
/-- Natural-valued step weights taken from a PMF. -/
noncomputable def stepWeights (μ : PMF ℕ) : ℕ → ℝ≥0 :=
  fun k => (μ k).toNNReal
end BGW.Probability.BridgeConvergence

namespace BGW.Probability.BridgeConvergence
/-- The first positive weight index, written `i_w` in the discussion of Lemma 3.1. Mathlib's natural `sInf` returns zero for the empty set. -/
noncomputable def leastPositiveDegree (w : ℕ → ℝ≥0) : ℕ :=
  sInf {k : ℕ | w k ≠ 0}
end BGW.Probability.BridgeConvergence

namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence
/-- The upper edge of the mean range, as the supremum of all interior tilted means. -/
noncomputable def upperTiltMean (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ⨆ b : {b : ℝ // InteriorTilt w b}, ENNReal.ofReal (tiltMean w b.val)
end BiconditionedTreesMaps

namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence
/-- Raw second moment of the normalized tilt, evaluated on the interior domain. -/
noncomputable def tiltedRawSecond (w : ℕ → ℝ≥0) (b : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) ^ 2 * (w k : ℝ) * b ^ k) / (weightPGF w b).re
end BiconditionedTreesMaps

namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence
/-- Variance of the normalized tilt, evaluated on the interior domain. -/
noncomputable def tiltedVariance (w : ℕ → ℝ≥0) (b : ℝ) : ℝ :=
  tiltedRawSecond w b - tiltMean w b ^ 2
end BiconditionedTreesMaps

namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence
/-- At every sufficiently large row, the tilt is interior and has the prescribed mean. -/
def MatchesEndpoint (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, InteriorTilt w (b n) ∧ tiltMean w (b n) = endpointRate x n
end BiconditionedTreesMaps
namespace BGW.Analysis.RegularVariation
open Filter
open scoped Topology

/-- A real sequence `a` is regularly varying of index `ρ` (sequential form):
`a ⌊c n⌋₊ / a n → c ^ ρ` as `n → ∞`, for every `c > 0`. -/
def RegularlyVaryingSeq (ρ : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => a ⌊c * n⌋₊ / a n) atTop (𝓝 (c ^ ρ))
end BGW.Analysis.RegularVariation

namespace BGW.Skorokhod
variable {T : ℝ} {E : Type*}

/-- The underlying function of a path is càdlàg. -/
theorem isCadlag [TopologicalSpace E] (f : D T E) : IsCadlag f := f.isCadlag'
end BGW.Skorokhod
namespace BGW.Skorokhod
variable {T : ℝ} {E : Type*} [NormedRing E]

/-- Left multiplication of a càdlàg path by a constant. -/
def mulPath (k : E) (f : D T E) : D T E :=
  ⟨fun t => k * f t, (isCadlag f).continuous_comp (continuous_const.mul continuous_id)⟩
end BGW.Skorokhod
-- The bridge law reaches private declarations of the jump construction.
-- Register their checked bodies under the names used in the dependency.
open Lean Elab Command in
private meta def reachedName (name : String) : Name :=
  (name.splitOn ".").foldl (fun n part =>
    match part.toNat? with | some i => .num n i | none => .str n part) .anonymous
open Lean Elab Command in
elab "reachedProof " name:str " : " ty:term " := " proof:term : command => withFreshMacroScope do
  let helper ← MonadQuotation.addMacroScope `walksReachedProof
  elabCommand (← `(theorem $(mkIdent helper) : $ty := $proof))
  let some (.thmInfo info) := (← getEnv).find? ((← getCurrNamespace) ++ helper)
    | throwError "could not find the elaborated proof"
  let original := reachedName name.getString
  let value := info.value.replace fun
    | .const n levels => some (.const n (levels.map Level.normalize))
    | _ => none
  liftCoreM <| addDecl (.thmDecl { info with name := original, all := [original], value })
macro "reached% " name:str : term => pure (Lean.mkIdent (reachedName name.getString))
-- Register the private function name reached by oneJumpPath. The definition
-- is elaborated and checked as an ordinary Lean declaration.
open Lean Elab Command in
elab "reachedJumpFunction" name:str " : " ty:term " := " value:term : command => do
  withFreshMacroScope do
    let helper ← MonadQuotation.addMacroScope `walksReachedFunction
    elabCommand (← `(noncomputable def $(mkIdent helper) : $ty := $value))
    let some (.defnInfo info) := (← getEnv).find? ((← getCurrNamespace) ++ helper)
      | throwError "could not find the elaborated definition"
    let original := reachedName name.getString
    liftCoreM <| addDecl (.defnDecl { info with name := original, all := [original] })

reachedJumpFunction "_private.BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump.0.BGW.Probability.OneLargeJump.oneJumpPathFun" :
    ℝ → ℝ → Set.Icc (0 : ℝ) 1 → ℝ :=
  fun j v t => if v ≤ (t : ℝ) then j else 0

namespace BGW.Probability.OneLargeJump
open BGW.Skorokhod
reachedProof "_private.BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump.0.BGW.Probability.OneLargeJump.isCadlag_oneJumpPathFunOn" : ∀ (T j v : ℝ),
    IsCadlag (fun t : Set.Icc (0 : ℝ) T => if v ≤ (t : ℝ) then j else 0) := fun T j v => by
  have hreal : IsCadlag (fun t : ℝ => if v ≤ t then j else 0) := by
    constructor
    · intro x
      by_cases hx : v ≤ x
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyv : v ≤ y := hx.trans hy.le
        simp [hyv, hx]
      · apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hx))] with y hy
        have hyv : ¬v ≤ y := not_le_of_gt hy
        simp [hyv, hx]
    · intro x
      by_cases hx : v < x
      · refine ⟨j, ?_⟩
        apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y hy
        have hyv : v ≤ y := hy.le
        simp [hyv]
      · refine ⟨0, ?_⟩
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyv : ¬v ≤ y := not_le_of_gt (hy.trans_le (le_of_not_gt hx))
        simp [hyv]
  constructor
  · intro x
    have h := hreal.isRightContinuous (x : ℝ)
    have hc : Tendsto (fun y : Set.Icc (0 : ℝ) T => (y : ℝ))
        (𝓝[>] x) (𝓝[>] (x : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact continuous_subtype_val.continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hy
    exact Filter.Tendsto.comp h hc
  · intro x
    obtain ⟨l, hl⟩ := hreal.tendsto_nhdsLT (x : ℝ)
    refine ⟨l, hl.comp ?_⟩
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact continuous_subtype_val.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hy

-- The one-jump function is càdlàg.
reachedProof "_private.BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump.0.BGW.Probability.OneLargeJump.isCadlag_oneJumpPathFun" : ∀ (j v : ℝ), IsCadlag ((reached% "_private.BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump.0.BGW.Probability.OneLargeJump.oneJumpPathFun") j v) :=
  fun j v => (reached% "_private.BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump.0.BGW.Probability.OneLargeJump.isCadlag_oneJumpPathFunOn") 1 j v

/-- The càdlàg one-jump path `t ↦ j 𝟙{v ≤ t}` in `D[0,1]`: a jump of size `j` at time `v`.
For `v ≤ 0` it is the constant path `j`; at `v = 1` the jump is terminal; for `v > 1` or
`j = 0` it is zero. All probabilistic uses have `v ∈ [0,1]`. -/
noncomputable def oneJumpPath (j v : ℝ) : D 1 ℝ where
  toFun := (reached% "_private.BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump.0.BGW.Probability.OneLargeJump.oneJumpPathFun") j v
  isCadlag' := (reached% "_private.BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump.0.BGW.Probability.OneLargeJump.isCadlag_oneJumpPathFun") j v

/-- The random-jump bridge law: the law of `t ↦ κ 𝟙{R ≤ t}` with `R` uniform on `[0,1]`
(Mathlib's `volume` on `unitInterval`). -/
noncomputable def oneJumpBridgeLaw (κ : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  ProbabilityMeasure.map (⟨volume, inferInstance⟩ : ProbabilityMeasure unitInterval)
    (fun v : unitInterval => oneJumpPath κ v)
end BGW.Probability.OneLargeJump
namespace BGW.Probability.WordStatistics

/-- Largest natural count in a word, with value zero for an empty word. -/
-- Spell the lattice instance used by the word-statistics definitions.
def listMaxDegree (ds : List ℕ) : ℕ :=
  @Finset.sup ℕ ℕ ((@DistribLattice.toLattice ℕ instDistribLatticeNat).toSemilatticeSup)
    _ ds.toFinset id

/-- The largest count of a nonempty word is one of its entries. -/
theorem listMaxDegree_mem {ds : List ℕ} (hne : ds ≠ []) : listMaxDegree ds ∈ ds := by
  have hmax : listMaxDegree ds ∈ id '' ds.toFinset :=
    Finset.sup_mem_of_nonempty ((List.toFinset_nonempty_iff ds).mpr hne)
  obtain ⟨d, hd, hdm⟩ := hmax
  have heq : d = listMaxDegree ds := hdm
  rw [← heq]
  exact List.mem_toFinset.mp hd

/-- Delete exactly the first occurrence of the maximum count. -/
def deleteMaxCounts (ds : List ℕ) : List ℕ := ds.erase (listMaxDegree ds)

/-- Deleting the first maximum from a nonempty word decreases its length by one. -/
theorem length_deleteMaxCounts {ds : List ℕ} (hne : ds ≠ []) :
    (deleteMaxCounts ds).length = ds.length - 1 := by
  have hlen := List.length_erase_add_one (listMaxDegree_mem hne)
  unfold deleteMaxCounts
  omega
end BGW.Probability.WordStatistics
namespace BiconditionedTreesMaps
open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- Characteristic function of the normalized interior tilt, via its generating series. -/
noncomputable def tiltedCharacteristic (w : ℕ → ℝ≥0) (b t : ℝ) : ℂ :=
  weightPGF w ((b : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
    weightPGF w (b : ℂ)

/-- The density of the process `a X^α_t + drift * t` under the paper's stable normalization. -/
noncomputable def driftedStableDensity (α a drift t y : ℝ) : ℝ :=
  BGW.StableTrees.stableDensityAt α t ((y - drift * t) / a) / a

/-- The bridge of `a X^α_t + drift * t` to endpoint `c`, centered by `c * t`. -/
noncomputable def driftedStableBridge (α a drift c : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (centeredStableBridgeLaw α ((c - drift) / a)).map (mulPath a)

/-- Uniform local approximation for unconditioned walks at proportional times.
The normalizer is the coefficient of `z^k` in the corresponding power of the series. -/
def ProportionalWalkLLT (w : ℕ → ℝ≥0) (b center v : ℕ → ℝ) (density : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    let j := ⌊(n : ℝ) * t⌋₊
    |v n * (b n ^ k * (WeightedBridge.normalizer w j k : ℝ) /
        (weightPGF w (b n : ℂ)).re ^ j) -
      density t (((k : ℝ) - center n * t) / v n)| < δ

/-- Regular variation of the positively tilted weights, with the index range for condensation. -/
def CondensationTail (w : ℕ → ℝ≥0) (ρ : ℝ≥0) (β : ℝ) : Prop :=
  2 < β ∧ β ≠ 3 ∧ (∀ᶠ k in atTop, 0 < w k) ∧
    BGW.Analysis.RegularVariation.RegularlyVaryingSeq (-β)
      (fun k => (w k : ℝ) * (ρ : ℝ) ^ k)

/-- Finite-variance big-jump threshold for a row of length `N` and excess `excess`. -/
def CondensationThreshold (β σSq : ℝ) (N : ℕ → ℕ) (excess : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, (β - 3) * σSq < c ∧
    ∀ᶠ n in atTop, Real.sqrt (c * (N n : ℝ) * Real.log (N n : ℝ)) ≤ excess n

/-- Largest increment of the bridge, with zero for the empty row. -/
def bridgeMaximum {n x : ℕ} (a : WeightedBridge.Bridge n x) : ℕ :=
  Finset.univ.sup a.val

-- The development extracts this length bound from the bridge-law definition.
theorem deletedBridgeLaw._proof_2 (x : ℕ → ℕ) (n : ℕ)
    (a : WeightedBridge.Bridge n (x n)) (i : Fin (n - 1)) :
    i.val < (BGW.Probability.WordStatistics.deleteMaxCounts (List.ofFn a.val)).length := by
  have hn : n ≠ 0 := by have := i.isLt; omega
  rw [BGW.Probability.WordStatistics.length_deleteMaxCounts (by simp [hn]), List.length_ofFn]
  exact i.isLt

/-- The ordered centered bridge increments after removal of the first largest increment. -/
noncomputable def deletedBridgeLaw (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (m : ℝ) (n : ℕ) : Measure (Fin (n - 1) → ℝ) :=
  ((WeightedBridge.law w n (x n) (h n)).map
    (fun a =>
      let residual := BGW.Probability.WordStatistics.deleteMaxCounts (List.ofFn a.val)
      fun (i : Fin (n - 1)) =>
        have hi : (i : ℕ) < residual.length := deletedBridgeLaw._proof_2 x n a i
        (residual[i.val] : ℝ) - m)).toMeasure

/-- The product distribution of independent steps centered at their mean. -/
noncomputable def centeredStepProduct (p : PMF ℕ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => (p.map (fun k => (k : ℝ) - mean (stepIntegerMeasure p))).toMeasure)

/-- The law of `1_{U ≤ t} - t` for uniform `U`. -/
noncomputable def uniformJumpCenteredBridge : ProbabilityMeasure (D 1 ℝ) :=
  (BGW.Probability.OneLargeJump.oneJumpBridgeLaw 1).map (driftPath 1)
end BiconditionedTreesMaps

namespace BiconditionedTreesMaps
open BGW BGW.Skorokhod BGW.Analysis.RegularVariation
open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- Lemma 2.2 (i), `lem:techn`. At frequencies bounded away from zero and within the
Fourier integration range, the tilted characteristic function is uniformly of order
at most `σₙ⁻ᵅ`. -/
theorem lemma_2_2_i (p : PMF ℕ) (x : ℕ → ℕ) (b : ℕ → ℝ) (ρ c α : ℝ)
    (_hspan : WeightSpanOne (stepWeights p))
    (_hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop)
    (_hb : MatchesEndpoint (stepWeights p) x b) :
    let σ := fun n => Real.sqrt (tiltedVariance (stepWeights p) (b n))
    (∀ᶠ n in atTop, 0 < σ n) ∧
    ∀ η' : ℝ, 0 < η' → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in atTop, ∀ s : ℝ, η' * σ n ≤ |s| → |s| ≤ Real.pi * σ n →
        ‖tiltedCharacteristic (stepWeights p) (b n) (s / σ n)‖ ≤ C * σ n ^ (-α) := sorry

/-- Lemma 2.2 (ii), `lem:techn`. On the intermediate frequency range, the tilted
characteristic function is uniformly bounded both by a strict contraction depending
on the inner cutoff and by a power bound independent of that cutoff. -/
theorem lemma_2_2_ii (p : PMF ℕ) (x : ℕ → ℕ) (b : ℕ → ℝ) (ρ c α : ℝ)
    (_hspan : WeightSpanOne (stepWeights p))
    (_hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop)
    (_hb : MatchesEndpoint (stepWeights p) x b) :
    let σ := fun n => Real.sqrt (tiltedVariance (stepWeights p) (b n))
    (∀ᶠ n in atTop, 0 < σ n) ∧
    ∃ η' C : ℝ, 0 < η' ∧ 0 < C ∧
      ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 < q ∧ q < 1 ∧
        ∀ᶠ n in atTop, ∀ s : ℝ, η ≤ |s| → |s| ≤ η' * σ n →
          ‖tiltedCharacteristic (stepWeights p) (b n) (s / σ n)‖ ≤ min q (C * |s| ^ (-α)) := sorry

/-- Theorem 3.2 (i), `thm:CVmarches`, `thm:gencrit_marches`. At the bulk limiting
tilt the centered bridge converges to the standard Brownian bridge at squared scale
`n σ_b²`, and the square sum at that scale concentrates at `1 + m_b²/σ_b²`. -/
theorem theorem_3_2_i (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (γ : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hlower : (leastPositiveDegree w : ℝ) < γ)
    (_hupper : ENNReal.ofReal γ < upperTiltMean w)
    (_hx : Tendsto (endpointRate x) atTop (𝓝 γ)) :
    ∃ b : ℝ, InteriorTilt w b ∧ tiltMean w b = γ ∧
      BridgePathLimit w x h (fun n => Real.sqrt ((n : ℝ) * tiltedVariance w b))
        (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => (n : ℝ) * tiltedVariance w b)
        (1 + tiltMean w b ^ 2 / tiltedVariance w b) := sorry

/-- Proposition 3.4, `prop:LLT_implique_convergence_loi_varie`. A uniform
proportional-time local limit of the unconditioned matched tilts gives weak
convergence of the centered bridges to the stable process bridge pinned at zero. -/
theorem proposition_3_4 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (b v : ℕ → ℝ) (α a drift : ℝ)
    (_hspan : WeightSpanOne w) (_hα : 1 < α ∧ α ≤ 2) (_ha : 0 < a)
    (_hbulk : ∀ᶠ n in atTop, (leastPositiveDegree w : ℝ) < endpointRate x n ∧
      ENNReal.ofReal (endpointRate x n) < upperTiltMean w)
    (_hb : MatchesEndpoint w x b) (_hv : Tendsto v atTop atTop)
    (_hLLT : ProportionalWalkLLT w b (fun n => x n) v (driftedStableDensity α a drift)) :
    BridgePathLimit w x h v (driftedStableBridge α a drift 0) := sorry

/-- Proposition 3.5, `prop:LLT_implique_convergence_loi_fixe`. A uniform
proportional-time local limit of the unconditioned boundary walk yields the centered
bridge to the limiting normalized displacement. -/
theorem proposition_3_5 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (v : ℕ → ℝ) (α a drift c : ℝ)
    (_hspan : WeightSpanOne w) (_hα : 1 < α ∧ α ≤ 2) (_ha : 0 < a)
    (_hm : Integrable (fun k : ℤ => (k : ℝ)) (stepIntegerMeasure bd.law))
    (_hv : Tendsto v atTop atTop)
    (_hLLT : ProportionalWalkLLT w (fun _ => ρ)
      (fun n => (n : ℝ) * mean (stepIntegerMeasure bd.law)) v (driftedStableDensity α a drift))
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / v n) atTop (𝓝 c)) :
    BridgePathLimit w x h v (driftedStableBridge α a drift c) := sorry

/-- Proposition 3.6, `prop:dTV`. After deleting the first largest increment in
the condensation regime, the remaining ordered centered increments approach the
independent centered boundary steps in total variation. -/
theorem proposition_3_6 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop)
    (_htail : CondensationTail w ρ β)
    (_hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (variance (stepIntegerMeasure bd.law)) id
        (endpointDeviation bd.law x)) :
    Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0) := sorry

/-- Theorem 3.3 (iii), `thm:stable_marches`, `thm:stable_marches_condensation`.
In the condensation regime the centered path has a uniform jump time, the
largest increment accounts for asymptotically all the square sum, and its size
is asymptotic in probability to the excess. -/
theorem theorem_3_3_iii (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop)
    (_htail : CondensationTail w ρ β)
    (_hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (variance (stepIntegerMeasure bd.law)) id
        (endpointDeviation bd.law x)) :
    BridgePathLimit w x h (endpointDeviation bd.law x) uniformJumpCenteredBridge ∧
    RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 ∧
    RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun n a => (bridgeMaximum a : ℝ) / positiveRowScale (endpointDeviation bd.law x n)) 1 := sorry
end BiconditionedTreesMaps
