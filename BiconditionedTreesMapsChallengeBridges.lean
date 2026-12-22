/-
Portions from random-trees-lean, copyright (c) 2026 Igor Kortchemski.
Released under the Apache 2.0 license.
-/
module

public import Mathlib

/-!
Theorems 3.2 (ii)–(iii), 3.3 (i)–(ii), Lemma 4.2, and Theorem 4.3 (ii)–(iii).
The weighted walks and tree encodings are given by their definitions. The
J₁ metric is pinned by its distance and `MetricSpace.ext`. The continuous
Brownian bridge law is pinned by its Gaussian finite-dimensional marginals, means and covariances.
Every other hole has a proposition as its type.
-/

@[expose] public section
set_option autoImplicit false
set_option warn.sorry false
set_option linter.auxLemma false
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

theorem theorem_3_2_ii (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (_hρ : 0 < weightRadius w) (_h0 : 0 < w 0) (_h1 : 0 < w 1)
    (_hx : Tendsto x atTop atTop) (_hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    BridgePathLimit w x h (fun n => Real.sqrt (x n)) (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => x n) 1 := sorry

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

theorem theorem_3_2_iii (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ c α : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hG : LargeEndpointPGF w ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop) :
    BridgePathLimit w x h (fun n => Real.sqrt ((x n : ℝ) ^ 2 / (α * n)))
      (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => (x n : ℝ) ^ 2 / (α * n)) (α + 1) := sorry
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

theorem BiconditionedTreesMaps.pmfProbability._proof_1 : ∀ {A : Type} [inst : MeasurableSpace A] (p : PMF A), MeasureTheory.IsProbabilityMeasure p.toMeasure := by sorry

noncomputable def BiconditionedTreesMaps.pmfProbability : {A : Type} → [inst : MeasurableSpace A] → PMF A → MeasureTheory.ProbabilityMeasure A :=
  fun {A} [MeasurableSpace A] p => Subtype.mk p.toMeasure (BiconditionedTreesMaps.pmfProbability._proof_1 p)

theorem BiconditionedTreesMaps.BridgeSquareLawLimit._proof_1 : OpensMeasurableSpace ℝ := by sorry

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
attribute [local instance high] BridgeSquareLawLimit._proof_1 in
def BridgeSquareLawLimit (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (s : ℕ → ℝ) (lim : ProbabilityMeasure ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < s n) ∧
  Tendsto (fun n => pmfProbability
    ((WeightedBridge.law w n (x n) (h n)).map
      (fun a => bridgeSquares a / positiveRowScale (s n)))) atTop (𝓝 lim)

noncomputable def boundarySquareCorrection (p : PMF ℕ) : ℝ :=
  if FiniteSecondMoment p then
    mean (stepIntegerMeasure p) ^ 2 / variance (stepIntegerMeasure p)
  else 0
end BiconditionedTreesMaps

namespace BGW.Skorokhod
noncomputable def pathJump (f : D 1 ℝ) (t : unitInterval) : ℝ := f t - Function.leftLim f t
end BGW.Skorokhod

namespace BGW.Probability.BridgeConvergence
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
noncomputable def jumpSquareSum (f : D 1 ℝ) : ℝ :=
  ∑' t : unitInterval, pathJump f t ^ 2
end BGW.Probability.BridgeConvergence

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
theorem theorem_3_3_i (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop (𝓝 lam)) :
    BridgePathLimit w x h r (centeredStableBridgeLaw α lam) ∧
      if α = 2 then
        BridgeSquareLawLimit w x h (fun n => r n ^ 2)
          (pmfProbability (PMF.pure (2 + 2 * boundarySquareCorrection bd.law)))
      else
        (∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw α lam : Measure (D 1 ℝ)),
          Summable (fun t : unitInterval => pathJump f t ^ 2)) ∧
        BridgeSquareLawLimit w x h (fun n => r n ^ 2)
          ((centeredStableBridgeLaw α lam).map jumpSquareSum) := sorry

def InteriorTilt (w : ℕ → ℝ≥0) (b : ℝ) : Prop :=
  0 < b ∧ ENNReal.ofReal b < weightRadius w
end BiconditionedTreesMaps

namespace BGW.Probability.BridgeConvergence
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
noncomputable def tiltMean (w : ℕ → ℝ≥0) (q : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k) / ∑' k : ℕ, (w k : ℝ) * q ^ k
end BGW.Probability.BridgeConvergence

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def MatchesBoundary (w : ℕ → ℝ≥0) (ρ : ℝ) (x : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  (∀ n, ε n ∈ Ioo (0 : ℝ) 1) ∧
  ∀ᶠ n in atTop, InteriorTilt w (ρ * (1 - ε n)) ∧
    tiltMean w (ρ * (1 - ε n)) = endpointRate x n

theorem theorem_3_3_ii (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hlarge : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atBot)
    (_hsub : Tendsto (fun n => (endpointDeviation bd.law x n) / (max n 1 : ℕ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, MatchesBoundary w ρ x ε ∧
      BridgePathLimit w x h
        (fun n => Real.sqrt ((α - 1) * |endpointDeviation bd.law x n| / ε n))
        (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => |endpointDeviation bd.law x n| / ε n)
        (α - 1 + boundarySquareCorrection bd.law) := sorry
end BiconditionedTreesMaps

namespace BGW
def bridgeWords (n : ℕ) : Set (List ℤ) :=
  {x | x.length = n ∧ (∀ a ∈ x, -1 ≤ a) ∧ x.sum = -1}

noncomputable def wordACount (A : Set ℕ) (x : List ℤ) : ℕ := by
  exact x.countP (fun z => decide ((z + 1).toNat ∈ A))
end BGW

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def LukaBridge (n K : ℕ) :=
  {w : bridgeWords n // wordACount {0} w.val = K}
end BiconditionedTreesMaps

namespace BGW
def PlaneTree : Type := WType (fun n : ℕ => Fin n)
end BGW

namespace BGW.PlaneTree
def fold {β : Type*} (g : List β → β) : PlaneTree → β :=
  WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)

def size : PlaneTree → ℕ := fold fun ns =>
  1 + @List.sum ℕ instAddNat (AddZero.toZero (self := AddZeroClass.toAddZero
    (self := AddMonoid.toAddZeroClass (self := Nat.instAddMonoid)))) ns
end BGW.PlaneTree

theorem BGW.PlaneTree.finite_size_eq : ∀ (n : ℕ), {t : BGW.PlaneTree | t.size = n}.Finite := by sorry

namespace BGW.PlaneTree
noncomputable instance fintypeSizeEq (m : ℕ) : Fintype {t : PlaneTree // t.size = m} :=
  (finite_size_eq m).fintype

def degrees : PlaneTree → List ℕ := fold fun ds => ds.length :: ds.flatten

def increments (t : PlaneTree) : List ℤ :=
  t.degrees.map (fun (d : ℕ) => (d : ℤ) - 1)
end BGW.PlaneTree

theorem BGW.PlaneTree.shiftMap._proof_1 : ∀ (n : ℕ) (q : { t : BGW.PlaneTree // t.size = n } × Fin n), q.1.val.increments.rotate q.2.val ∈ BGW.bridgeWords n := by sorry

def BGW.PlaneTree.shiftMap : (n : ℕ) → { t : BGW.PlaneTree // t.size = n } × Fin n → ↑(BGW.bridgeWords n) :=
  fun n q => Subtype.mk (q.1.val.increments.rotate q.2.val) (BGW.PlaneTree.shiftMap._proof_1 n q)

theorem BGW.PlaneTree.shiftEquiv._proof_1 : ∀ (n : ℕ), Function.Injective (BGW.PlaneTree.shiftMap n) ∧ Function.Surjective (BGW.PlaneTree.shiftMap n) := by sorry

noncomputable def BGW.PlaneTree.shiftEquiv : (n : ℕ) → { t : BGW.PlaneTree // t.size = n } × Fin n ≃ ↑(BGW.bridgeWords n) :=
  fun n => Equiv.ofBijective (BGW.PlaneTree.shiftMap n) (BGW.PlaneTree.shiftEquiv._proof_1 n)

theorem BiconditionedTreesMaps.walksTreesLukaBridgeFintype._proof_1
    (n K : ℕ) (x y : BiconditionedTreesMaps.LukaBridge n K) :
    (BGW.PlaneTree.shiftEquiv n).symm x.val = (BGW.PlaneTree.shiftEquiv n).symm y.val →
      @Eq {w : bridgeWords n // wordACount {0} w.val = K} x y := by sorry

noncomputable instance BiconditionedTreesMaps.walksTreesLukaBridgeFintype : (n K : ℕ) → Fintype (BiconditionedTreesMaps.LukaBridge n K) :=
  fun n K =>
    Fintype.ofInjective (fun w : BiconditionedTreesMaps.LukaBridge n K => (BGW.PlaneTree.shiftEquiv n).symm w.val)
      (BiconditionedTreesMaps.walksTreesLukaBridgeFintype._proof_1 n K)

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def lukaWordWeight (θ : ℕ → ℝ≥0) (w : List ℤ) : ℝ≥0 :=
  (w.map fun z => θ (z + 1).toNat).prod

noncomputable def lukaBridgeTotal (θ : ℕ → ℝ≥0) (n K : ℕ) : ℝ≥0 :=
  ∑ w : LukaBridge n K, lukaWordWeight θ w.val.val

def nonnegativeLukaWeights (θ : ℕ → ℝ≥0) : ℕ → ℝ≥0 :=
  fun k => θ (k + 1)

def binaryMaskWeights (k : ℕ) : ℝ≥0 :=
  if k ≤ 1 then 1 else 0
end BiconditionedTreesMaps

namespace BGW.Probability.WeightedBridge
def position {n m : ℕ} (p : Bridge n m) (k : Fin (n + 1)) : ℕ :=
  ∑ i : Fin n with i.val < k.val, p.val i
end BGW.Probability.WeightedBridge

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def separatedLukaPositions {n K : ℕ} (s : WeightedBridge.Bridge (n - K) (K - 1))
    (l : WeightedBridge.Bridge n K) : Fin (n + 1) → ℤ :=
  fun k =>
    let leaves := WeightedBridge.position l k
    let positivePrefix := ∑ i : Fin (n - K) with i.val < k.val - leaves, s.val i
    (positivePrefix : ℤ) - (leaves : ℤ)
end BiconditionedTreesMaps

theorem BGW.Probability.weightedFinitePMF._proof_1.{u_1} : ∀ {X : Type u_1} [inst : Fintype X] (W : X → ENNReal), ∑ x, W x ≠ 0 → tsum W ≠ 0 := by sorry

theorem BGW.Probability.weightedFinitePMF._proof_2.{u_1} : ∀ {X : Type u_1} [inst : Fintype X] (W : X → ENNReal), ∑ x, W x ≠ ⊤ → tsum W ≠ ⊤ := by sorry

noncomputable def BGW.Probability.weightedFinitePMF.{u_1} : {X : Type u_1} → [inst : Fintype X] → (W : X → ENNReal) → ∑ x, W x ≠ 0 → ∑ x, W x ≠ ⊤ → PMF X :=
  fun {X} [Fintype X] W h0 htop =>
    PMF.normalize W (BGW.Probability.weightedFinitePMF._proof_1 W h0) (BGW.Probability.weightedFinitePMF._proof_2 W htop)

theorem BGW.Probability.weightedFinitePMFNNReal._proof_1.{u_1} : ∀ {X : Type u_1} [inst : Fintype X] (W : X → NNReal), 0 < ∑ x, W x → ∑ x, (W x : ℝ≥0∞) ≠ 0 := by sorry

theorem BGW.Probability.weightedFinitePMFNNReal._proof_2.{u_1} : ∀ {X : Type u_1} [inst : Fintype X] (W : X → NNReal), ∑ x, (W x : ℝ≥0∞) ≠ ⊤ := by sorry

noncomputable def BGW.Probability.weightedFinitePMFNNReal.{u_1} : {X : Type u_1} → [inst : Fintype X] → (W : X → NNReal) → 0 < ∑ x, W x → PMF X :=
  fun {X} [Fintype X] W h =>
    BGW.Probability.weightedFinitePMF (fun x => ↑(W x)) (BGW.Probability.weightedFinitePMFNNReal._proof_1 W h)
      (BGW.Probability.weightedFinitePMFNNReal._proof_2 W)

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
noncomputable def lukaBridgeLaw (θ : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < lukaBridgeTotal θ n K) : PMF (LukaBridge n K) :=
  weightedFinitePMFNNReal (fun w => lukaWordWeight θ w.val.val) h

theorem lemma_4_2 (θ : ℕ → ℝ≥0) (n K : ℕ) (_hK : 1 ≤ K) (_hKn : K ≤ n)
    (h : 0 < lukaBridgeTotal θ n K) :
    ∃ (hs : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1))
      (hl : 0 < WeightedBridge.normalizer binaryMaskWeights n K),
      (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
          (fun s => (WeightedBridge.law binaryMaskWeights n K hl).map (separatedLukaPositions s)) =
        (lukaBridgeLaw θ n K h).map (fun w (k : Fin (n + 1)) => (w.val.val.take k.val).sum) := sorry
end BiconditionedTreesMaps

namespace BGW
local notation "sumInt" => @List.sum ℤ Int.instAdd
  (@NegZeroClass.toZero ℤ (@SubNegZeroMonoid.toNegZeroClass ℤ
    (@SubtractionMonoid.toSubNegZeroMonoid ℤ (@SubtractionCommMonoid.toSubtractionMonoid ℤ
      (@AddCommGroup.toDivisionAddCommMonoid ℤ Int.instAddCommGroup)))))

def IsTreeExcursion (xs : List ℤ) : Prop :=
  (∀ x ∈ xs, -1 ≤ x) ∧ sumInt xs = -1 ∧ ∀ i < xs.length, 0 ≤ sumInt (xs.take i)
end BGW

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def LukaExcursion (n K : ℕ) :=
  {w : LukaBridge n K // IsTreeExcursion w.val.val}
end BiconditionedTreesMaps

theorem BiconditionedTreesMaps.walksTreesLukaExcursionFintype._proof_1 (n K : ℕ) :
    @Function.Injective
      {w : BiconditionedTreesMaps.LukaBridge n K // IsTreeExcursion w.val.val}
      (BiconditionedTreesMaps.LukaBridge n K)
      (@Subtype.val (BiconditionedTreesMaps.LukaBridge n K) fun w => IsTreeExcursion w.val.val) :=
  by sorry

noncomputable instance BiconditionedTreesMaps.walksTreesLukaExcursionFintype : (n K : ℕ) → Fintype (BiconditionedTreesMaps.LukaExcursion n K) :=
  fun n K => Fintype.ofInjective (fun w : BiconditionedTreesMaps.LukaExcursion n K => w.val) (BiconditionedTreesMaps.walksTreesLukaExcursionFintype._proof_1 n K)

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
noncomputable def lukaExcursionTotal (θ : ℕ → ℝ≥0) (n K : ℕ) : ℝ≥0 :=
  ∑ w : LukaExcursion n K, lukaWordWeight θ w.val.val.val

def CompatibleLukaRows (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ K n ∧ K n ≤ n + 1 ∧ 0 < lukaExcursionTotal θ (n + 1) (K n)
end BiconditionedTreesMaps

theorem BGW.Skorokhod.stepPath._proof_1 : ∀ (x : List ℤ) (B : ℝ), IsCadlag fun t : Set.Icc (0 : ℝ) 1 => ((x.take ⌊(x.length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) / B := by sorry

noncomputable def BGW.Skorokhod.stepPath : List ℤ → ℝ → BGW.Skorokhod.D 1 ℝ :=
  fun x B => BGW.Skorokhod.D.mk (fun t => ((x.take ⌊(x.length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) / B) (BGW.Skorokhod.stepPath._proof_1 x B)

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
noncomputable def lukaExcursionLaw (θ : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < lukaExcursionTotal θ n K) : PMF (LukaExcursion n K) :=
  weightedFinitePMFNNReal (fun w => lukaWordWeight θ w.val.val.val) h
end BiconditionedTreesMaps

theorem BiconditionedTreesMaps.BrownianLukaLimits._proof_1 : ∀ (θ : ℕ → NNReal) (K : ℕ → ℕ),
  BiconditionedTreesMaps.CompatibleLukaRows θ K →
    ∀ (n : ℕ), 0 < BiconditionedTreesMaps.lukaExcursionTotal θ (n + 1) (K n) := by sorry

theorem BiconditionedTreesMaps.BrownianLukaLimits._proof_2 : OpensMeasurableSpace (BGW.Skorokhod.D 1 ℝ) := by sorry

theorem BGW.ContinuumTrees.StandardBrownianExcursion.law._proof_1 : MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.pi fun _ : Fin 3 => (BGW.ContinuumTrees.BrownianBridge.law : Measure C(unitInterval, ℝ))) := by sorry

theorem BGW.ContinuumTrees.StandardBrownianExcursion.radialPath._proof_2 :
  @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd Nat instAddNat)
    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by sorry

macro "finThree[" n:num "]" : term =>
  `(@OfNat.ofNat (Fin 3) (nat_lit $n) (@Fin.instOfNat 3
    BGW.ContinuumTrees.StandardBrownianExcursion.radialPath._proof_2 (nat_lit $n)))

theorem BGW.ContinuumTrees.StandardBrownianExcursion.radialPath._proof_1 : ∀ (b : Fin 3 → C(↑unitInterval, ℝ)), Continuous fun t => √((b 0) t ^ 2 + (b 1) t ^ 2 + (b 2) t ^ 2) := by sorry

noncomputable def BGW.ContinuumTrees.StandardBrownianExcursion.radialPath : (Fin 3 → C(↑unitInterval, ℝ)) → C(↑unitInterval, ℝ) :=
  fun b =>
    ContinuousMap.mk (fun t => √((b finThree[0]) t ^ 2 + (b finThree[1]) t ^ 2 + (b finThree[2]) t ^ 2))
      (BGW.ContinuumTrees.StandardBrownianExcursion.radialPath._proof_1 b)

noncomputable def BGW.ContinuumTrees.StandardBrownianExcursion.law : MeasureTheory.ProbabilityMeasure C(↑unitInterval, ℝ) :=
  let bridges : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
    Subtype.mk (MeasureTheory.Measure.pi fun _ : Fin 3 => (BGW.ContinuumTrees.BrownianBridge.law : Measure C(unitInterval, ℝ)))
      BGW.ContinuumTrees.StandardBrownianExcursion.law._proof_1

  ProbabilityMeasure.map bridges BGW.ContinuumTrees.StandardBrownianExcursion.radialPath

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
noncomputable def standardExcursionD : ProbabilityMeasure (D 1 ℝ) :=
  BGW.ContinuumTrees.StandardBrownianExcursion.law.map ofContinuous

noncomputable def lukaSquares (w : List ℤ) : ℝ :=
  (w.map fun z => (z : ℝ) ^ 2).sum
end BiconditionedTreesMaps

attribute [local instance high] BiconditionedTreesMaps.BrownianLukaLimits._proof_2 in
def BiconditionedTreesMaps.BrownianLukaLimits : (θ : ℕ → NNReal) → (K : ℕ → ℕ) → BiconditionedTreesMaps.CompatibleLukaRows θ K → (ℕ → ℝ) → Prop :=
  fun θ K h v =>
    (∀ᶠ (n : ℕ) in Filter.atTop, 0 < v n) ∧
      Filter.Tendsto
          (fun n =>
            BiconditionedTreesMaps.pmfProbability
              (PMF.map (fun a : BiconditionedTreesMaps.LukaExcursion (n + 1) (K n) => BGW.Skorokhod.stepPath a.val.val.val √(BiconditionedTreesMaps.positiveRowScale (v n)))
                (BiconditionedTreesMaps.lukaExcursionLaw θ (n + 1) (K n)
                  (BiconditionedTreesMaps.BrownianLukaLimits._proof_1 θ K h n))))
          Filter.atTop (nhds BiconditionedTreesMaps.standardExcursionD) ∧
        BiconditionedTreesMaps.RowConvergesInProbability
          (fun n =>
            BiconditionedTreesMaps.lukaExcursionLaw θ (n + 1) (K n)
              (BiconditionedTreesMaps.BrownianLukaLimits._proof_1 θ K h n))
          (fun n a => BiconditionedTreesMaps.lukaSquares a.val.val.val / BiconditionedTreesMaps.positiveRowScale (v n)) 1

namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
theorem theorem_4_3_ii (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (h : CompatibleLukaRows θ K)
    (_hρ : 0 < weightRadius θ) (_h0 : 0 < θ 0)
    (_h1 : 0 < θ 1) (_h2 : 0 < θ 2)
    (_hK : Tendsto K atTop atTop)
    (_hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    BrownianLukaLimits θ K h (fun n => 2 * (K n : ℝ)) := sorry

end BiconditionedTreesMaps

theorem BGW.Skorokhod.instBorelSpace {T : ℝ} {E : Type*} [MetricSpace E] :
    BorelSpace (D T E) := ⟨rfl⟩

namespace BiconditionedTreesMaps
open BGW.Skorokhod
/-- Compatibility along a size sequence, including sequences confined to a lattice class.
Requiring a size-two row would force a positive unary weight. A sequence of compatible
sizes tending to infinity also represents the tail of an eventually compatible family. -/
def CompatibleLukaSizes (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) : Prop :=
  ∀ j, 1 ≤ K j ∧ K j ≤ n j ∧ 0 < lukaExcursionTotal θ (n j) (K j)

-- Spell the development's auxiliary proofs explicitly so the one-file Challenge
-- uses the same names in both limit definitions.
theorem LukaPathLimit._proof_1 (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (j : ℕ) :
    0 < lukaExcursionTotal θ (n j) (K j) := (h j).2.2

theorem LukaPathLimit._proof_2 : OpensMeasurableSpace (D 1 ℝ) :=
  @BorelSpace.opensMeasurable _ _ _ BGW.Skorokhod.instBorelSpace

attribute [local instance high] LukaPathLimit._proof_2 in
/-- The excursion law on Skorokhod space at a positive spatial scale. -/
def LukaPathLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (s : ℕ → ℝ) (lim : ProbabilityMeasure (D 1 ℝ)) : Prop :=
  (∀ᶠ j in atTop, 0 < s j) ∧
  Tendsto (fun j => pmfProbability
    ((lukaExcursionLaw θ (n j) (K j) (LukaPathLimit._proof_1 θ n K h j)).map
      (fun a => stepPath a.val.val.val (positiveRowScale (s j))))) atTop (𝓝 lim)

/-- Concentration of the excursion square sum divided by the row scale. -/
def LukaSquareLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (v : ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ᶠ j in atTop, 0 < v j) ∧
  RowConvergesInProbability (fun j => lukaExcursionLaw θ (n j) (K j) (LukaPathLimit._proof_1 θ n K h j))
    (fun j a => lukaSquares a.val.val.val / positiveRowScale (v j)) c

/-- Theorem 4.3 (iii), `thm:CVluka`, `thm:CVluka_large`. Along compatible sizes (any
lattice class; no unary weight required), with asymptotically all vertices leaves, a
diverging number of nonleaves and the algebraic disk asymptotic, the path converges to
the standard Brownian excursion at square scale `(1+α)n²/(α(n−Kₙ))` and the rescaled
square sum tends to one in probability. -/
theorem theorem_4_3_iii (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ c α : ℝ) (_h0 : 0 < θ 0) (_hbranch : ∃ j : ℕ, 2 ≤ j ∧ 0 < θ j)
    (_hF : LargeEndpointPGF θ ρ c α)
    (_hN : Tendsto (fun j => n j - K j) atTop atTop)
    (_hrate : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    let v := fun j => (1 + α) * (n j : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ))
    LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) standardExcursionD ∧
      LukaSquareLimit θ n K h v 1 := sorry
end BiconditionedTreesMaps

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
