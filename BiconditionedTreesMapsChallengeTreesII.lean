/-
Portions from random-trees-lean, copyright (c) 2026 Igor Kortchemski.
Released under the Apache 2.0 license.
-/
module

public import Mathlib

/-!
Łukasiewicz words encode plane trees by their increments and count leaves at
increments equal to minus one. The discrete Vervaat rotation acts on both
coordinates. Compatible sizes may follow any lattice class. Path convergence
uses J₁, with time translated from [-1,1] to [0,2] in the condensation regime.
The Skorokhod metric is fixed by `dist_eq_j1Dist` and metric extensionality.
The Gaussian means and covariances in `law_eq_iff` fix the finite-dimensional
laws. Evaluation cylinders generate the Borel σ-algebra on continuous paths.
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
namespace BGW.Probability.WeightedBridge
end BGW.Probability.WeightedBridge
open BGW BGW.Probability BGW.Skorokhod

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
namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence
noncomputable def positiveRowScale (s : ℝ) : ℝ :=
  if 0 < s then s else 1
end BiconditionedTreesMaps

/-- The continuous Brownian bridge law, pinned by `law_eq_iff`. -/
noncomputable def BGW.ContinuumTrees.BrownianBridge.law : ProbabilityMeasure C(unitInterval, ℝ) :=
  sorry

-- Use the development's height for the bridge-law hole when Lean computes
-- the heights of the dependent bridge and excursion definitions.
run_cmd Lean.modifyEnv fun env =>
  Lean.setDefHeightOverride env `BGW.ContinuumTrees.BrownianBridge.law 53
namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Skorokhod BGW.Probability.BridgeConvergence
def RowConvergesInProbability {A : ℕ → Type} (p : (n : ℕ) → PMF (A n))
    (f : (n : ℕ) → A n → ℝ) (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => (p n).toOuterMeasure {a : A n | δ < |f n a - c|})
      atTop (𝓝 0)
end BiconditionedTreesMaps
namespace BGW.Probability.BridgeConvergence
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
attribute [-instance] CommCStarAlgebra.toNormedCommRing in
noncomputable def weightPGF (w : ℕ → ℝ≥0) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (w k : ℂ) * z ^ k
end BGW.Probability.BridgeConvergence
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

def InteriorTilt (w : ℕ → ℝ≥0) (b : ℝ) : Prop :=
  0 < b ∧ ENNReal.ofReal b < weightRadius w
end BiconditionedTreesMaps
namespace BGW.Probability.BridgeConvergence
open BGW.Skorokhod BGW.Probability.WeightedBridge BGW.Probability.RandomWalk
noncomputable def tiltMean (w : ℕ → ℝ≥0) (q : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k) / ∑' k : ℕ, (w k : ℝ) * q ^ k
end BGW.Probability.BridgeConvergence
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

theorem BGW.Skorokhod.instBorelSpace {T : ℝ} {E : Type*} [MetricSpace E] :
    BorelSpace (D T E) := ⟨rfl⟩
namespace BiconditionedTreesMaps
open BGW.Skorokhod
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
def LukaPathLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (s : ℕ → ℝ) (lim : ProbabilityMeasure (D 1 ℝ)) : Prop :=
  (∀ᶠ j in atTop, 0 < s j) ∧
  Tendsto (fun j => pmfProbability
    ((lukaExcursionLaw θ (n j) (K j) (LukaPathLimit._proof_1 θ n K h j)).map
      (fun a => stepPath a.val.val.val (positiveRowScale (s j))))) atTop (𝓝 lim)

def LukaSquareLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (v : ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ᶠ j in atTop, 0 < v j) ∧
  RowConvergesInProbability (fun j => lukaExcursionLaw θ (n j) (K j) (LukaPathLimit._proof_1 θ n K h j))
    (fun j a => lukaSquares a.val.val.val / positiveRowScale (v j)) c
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
namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence
noncomputable def tiltedRawSecond (w : ℕ → ℝ≥0) (b : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) ^ 2 * (w k : ℝ) * b ^ k) / (weightPGF w b).re
end BiconditionedTreesMaps
namespace BGW.Analysis.RegularVariation
open Filter
open scoped Topology

def RegularlyVaryingSeq (ρ : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => a ⌊c * n⌋₊ / a n) atTop (𝓝 (c ^ ρ))
end BGW.Analysis.RegularVariation
namespace BGW.Skorokhod
variable {T : ℝ} {E : Type*}

theorem isCadlag [TopologicalSpace E] (f : D T E) : IsCadlag f := f.isCadlag'
end BGW.Skorokhod
namespace BGW.Skorokhod
variable {T : ℝ} {E : Type*} [NormedRing E]

def mulPath (k : E) (f : D T E) : D T E :=
  ⟨fun t => k * f t, (isCadlag f).continuous_comp (continuous_const.mul continuous_id)⟩
end BGW.Skorokhod
namespace BGW.Skorokhod

noncomputable def vervaatIndex (x : List ℤ) : ℕ :=
  sInf {i | 1 ≤ i ∧ i ≤ x.length ∧ ∀ j, 1 ≤ j → j ≤ x.length → (x.take i).sum ≤ (x.take j).sum}
end BGW.Skorokhod
namespace BGW.Skorokhod

noncomputable def vervaatTime (f : D 1 ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one (sInf {t : ℝ | ∃ h : t ∈ Set.Icc (0 : ℝ) 1,
    min (Function.leftLim f ⟨t, h⟩) (f ⟨t, h⟩) = ⨅ s, f s})
end BGW.Skorokhod
namespace BGW.Skorokhod
open Set Filter Function Topology

theorem isCadlag_rotate (f : D 1 ℝ) (g : Icc (0 : ℝ) 1) (m : ℝ) :
    IsCadlag (fun t : Icc (0 : ℝ) 1 =>
      if (g : ℝ) + t ≤ 1 then f (projIcc 0 1 zero_le_one ((g : ℝ) + t)) - m
      else f (projIcc 0 1 zero_le_one ((g : ℝ) + t - 1)) +
        f ⟨1, zero_le_one, le_rfl⟩ - m - f ⟨0, le_rfl, zero_le_one⟩) := by
  let A : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
    fun t => projIcc 0 1 zero_le_one ((g : ℝ) + t)
  let B : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
    fun t => projIcc 0 1 zero_le_one ((g : ℝ) + t - 1)
  have hA : Continuous A := continuous_projIcc.comp
    (continuous_const.add continuous_subtype_val)
  have hB : Continuous B := continuous_projIcc.comp
    ((continuous_const.add continuous_subtype_val).sub continuous_const)
  have hAr (t : Icc (0 : ℝ) 1) (ht : (g : ℝ) + t < 1) :
      Tendsto (fun s => f (A s)) (𝓝[>] t) (𝓝 (f (A t))) := by
    apply (isCadlag f).isRightContinuous (A t) |>.comp
      hA.continuousAt.continuousWithinAt
    intro s hs
    have hs' : (t : ℝ) < s := hs
    change max 0 (min 1 ((g : ℝ) + t)) < max 0 (min 1 ((g : ℝ) + s))
    have hgt : 0 ≤ (g : ℝ) + t := add_nonneg g.2.1 t.2.1
    rw [min_eq_right ht.le, max_eq_right hgt]
    exact lt_of_lt_of_le (lt_min ht (by linarith)) (le_max_right _ _)
  have hBr (t : Icc (0 : ℝ) 1) (ht : 1 ≤ (g : ℝ) + t) :
      Tendsto (fun s => f (B s)) (𝓝[>] t) (𝓝 (f (B t))) := by
    apply (isCadlag f).isRightContinuous (B t) |>.comp
      hB.continuousAt.continuousWithinAt
    intro s hs
    have hs' : (t : ℝ) < s := hs
    have hsumt : (g : ℝ) + t - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [g.2.2, t.2.2]
    have hsums : (g : ℝ) + s - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [g.2.2, s.2.2]
    change projIcc 0 1 zero_le_one ((g : ℝ) + t - 1) <
      projIcc 0 1 zero_le_one ((g : ℝ) + s - 1)
    rw [projIcc_of_mem zero_le_one hsumt, projIcc_of_mem zero_le_one hsums]
    change (g : ℝ) + t - 1 < (g : ℝ) + s - 1
    linarith
  have hAl (t : Icc (0 : ℝ) 1) (ht : (g : ℝ) + t ≤ 1) :
      Tendsto (fun s => f (A s)) (𝓝[<] t) (𝓝 (Function.leftLim f (A t))) := by
    apply ((isCadlag f).tendsto_nhdsLT_leftLim (A t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (s : ℝ) < t := hs
    have hsumt : (g : ℝ) + t ∈ Icc (0 : ℝ) 1 :=
      ⟨add_nonneg g.2.1 t.2.1, ht⟩
    have hsums : (g : ℝ) + s ∈ Icc (0 : ℝ) 1 :=
      ⟨add_nonneg g.2.1 s.2.1, by linarith⟩
    change projIcc 0 1 zero_le_one ((g : ℝ) + s) <
      projIcc 0 1 zero_le_one ((g : ℝ) + t)
    rw [projIcc_of_mem zero_le_one hsumt, projIcc_of_mem zero_le_one hsums]
    change (g : ℝ) + s < (g : ℝ) + t
    linarith
  have hBl (t : Icc (0 : ℝ) 1) (ht : 1 < (g : ℝ) + t) :
      Tendsto (fun s => f (B s)) (𝓝[<] t) (𝓝 (Function.leftLim f (B t))) := by
    apply ((isCadlag f).tendsto_nhdsLT_leftLim (B t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (s : ℝ) < t := hs
    have hsumt : (g : ℝ) + t - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [g.2.2, t.2.2]
    change max 0 (min 1 ((g : ℝ) + s - 1)) <
      (projIcc 0 1 zero_le_one ((g : ℝ) + t - 1) : ℝ)
    rw [projIcc_of_mem zero_le_one hsumt]
    change max 0 (min 1 ((g : ℝ) + s - 1)) < (g : ℝ) + t - 1
    apply max_lt (by linarith)
    exact (min_le_right _ _).trans_lt (by linarith)
  constructor
  · intro t
    by_cases ht : (g : ℝ) + t < 1
    · have he : ∀ᶠ s : Icc (0 : ℝ) 1 in 𝓝[>] t, (g : ℝ) + s ≤ 1 :=
        ((continuous_const.add continuous_subtype_val).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).eventually (eventually_le_nhds ht)
      have heq : (fun s : Icc (0 : ℝ) 1 =>
          if (g : ℝ) + s ≤ 1 then f (A s) - m
          else f (B s) + f ⟨1, zero_le_one, le_rfl⟩ - m -
            f ⟨0, le_rfl, zero_le_one⟩) =ᶠ[𝓝[>] t] (fun s => f (A s) - m) :=
        he.mono fun s hs => ite_eq_left hs
      change Tendsto _ _ _
      simp only [ite_eq_left ht.le]
      exact (tendsto_congr' heq).2 ((hAr t ht).sub_const m)
    · have ht' : 1 ≤ (g : ℝ) + t := le_of_not_gt ht
      have heq : (fun s : Icc (0 : ℝ) 1 =>
          if (g : ℝ) + s ≤ 1 then f (A s) - m
          else f (B s) + f ⟨1, zero_le_one, le_rfl⟩ - m -
            f ⟨0, le_rfl, zero_le_one⟩) =ᶠ[𝓝[>] t]
          (fun s => f (B s) + f ⟨1, zero_le_one, le_rfl⟩ - m -
            f ⟨0, le_rfl, zero_le_one⟩) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : (t : ℝ) < s := hs
        exact ite_eq_right (by linarith)
      have hlim := (((hBr t ht').add_const (f ⟨1, zero_le_one, le_rfl⟩)).sub_const m).sub_const
        (f ⟨0, le_rfl, zero_le_one⟩)
      change Tendsto _ _ _
      apply (tendsto_congr' heq).2
      by_cases he : (g : ℝ) + t = 1
      · have hBt : B t = ⟨0, le_rfl, zero_le_one⟩ := by
          simp [B, he]
          exact Subtype.ext rfl
        simpa only [he, le_refl, ↓reduceIte, projIcc_right, hBt, add_sub_cancel_right,
          show f ⟨0, le_rfl, zero_le_one⟩ + f ⟨1, zero_le_one, le_rfl⟩ - m -
            f ⟨0, le_rfl, zero_le_one⟩ = f ⟨1, zero_le_one, le_rfl⟩ - m by ring]
          using hlim
      · have hnot : ¬ (g : ℝ) + t ≤ 1 := fun h => he (le_antisymm h ht')
        simpa only [B, ite_eq_right hnot] using hlim
  · intro t
    by_cases ht : (g : ℝ) + t ≤ 1
    · have heq : (fun s : Icc (0 : ℝ) 1 =>
          if (g : ℝ) + s ≤ 1 then f (A s) - m
          else f (B s) + f ⟨1, zero_le_one, le_rfl⟩ - m -
            f ⟨0, le_rfl, zero_le_one⟩) =ᶠ[𝓝[<] t] (fun s => f (A s) - m) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : (s : ℝ) < t := hs
        exact ite_eq_left (by linarith)
      exact ⟨_, (tendsto_congr' heq).2 ((hAl t ht).sub_const m)⟩
    · have ht' : 1 < (g : ℝ) + t := lt_of_not_ge ht
      have he : ∀ᶠ s : Icc (0 : ℝ) 1 in 𝓝[<] t, 1 < (g : ℝ) + s :=
        ((continuous_const.add continuous_subtype_val).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).eventually (eventually_gt_nhds ht')
      have heq : (fun s : Icc (0 : ℝ) 1 =>
          if (g : ℝ) + s ≤ 1 then f (A s) - m
          else f (B s) + f ⟨1, zero_le_one, le_rfl⟩ - m -
            f ⟨0, le_rfl, zero_le_one⟩) =ᶠ[𝓝[<] t]
          (fun s => f (B s) + f ⟨1, zero_le_one, le_rfl⟩ - m -
            f ⟨0, le_rfl, zero_le_one⟩) := he.mono fun s hs => ite_eq_right hs.not_ge
      exact ⟨_, (tendsto_congr' heq).2
        ((((hBl t ht').add_const _).sub_const m).sub_const _)⟩

-- Keep the rotation's endpoint proofs distinct from those of vervaatTime.
local notation "rotationLE" => @Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ
  (@SemilatticeInf.toPartialOrder ℝ (@Lattice.toSemilatticeInf ℝ
    (@DistribLattice.toLattice ℝ (@instDistribLatticeOfLinearOrder ℝ Real.linearOrder)))))
theorem vervaatD._proof_2 : @LE.le ℝ rotationLE 0 1 :=
  @zero_le_one ℝ Real.instZero Real.instOne rotationLE Real.instZeroLEOneClass
theorem vervaatD._proof_3 : 0 ≤ᵣ 1 ∧ 1 ≤ᵣ 1 := ⟨zero_le_one, le_rfl⟩
theorem vervaatD._proof_4 : 0 ≤ᵣ 0 ∧ 0 ≤ᵣ 1 := ⟨le_rfl, zero_le_one⟩
theorem vervaatD._proof_1 (f : D 1 ℝ) :
    IsCadlag (fun t : Icc (0 : ℝ) 1 =>
      if (vervaatTime f : ℝ) + t ≤ 1 then
        f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t)) - ⨅ s, f s
      else f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t - 1)) +
        f ⟨1, zero_le_one, le_rfl⟩ - (⨅ s, f s) - f ⟨0, le_rfl, zero_le_one⟩) :=
  isCadlag_rotate f (vervaatTime f) (⨅ s, f s)
noncomputable def vervaatD (f : D 1 ℝ) : D 1 ℝ where
  toFun t :=
    if (vervaatTime f : ℝ) + t ≤ 1 then
      f (Set.projIcc 0 1 vervaatD._proof_2 ((vervaatTime f : ℝ) + t)) - ⨅ s, f s
    else
      f (Set.projIcc 0 1 vervaatD._proof_2 ((vervaatTime f : ℝ) + t - 1)) +
        f ⟨1, vervaatD._proof_3⟩ - (⨅ s, f s) - f ⟨0, vervaatD._proof_4⟩
  isCadlag' := vervaatD._proof_1 f
end BGW.Skorokhod
namespace BiconditionedTreesMaps
open BGW.Skorokhod

noncomputable def lukaCoordinates {n : ℕ} (w : List ℤ) : Fin (n + 1) → ℤ × ℕ :=
  fun k => ((w.take k.val).sum, wordACount {0} (w.take k.val))

noncomputable def lukaVervaatCoordinates {n : ℕ} (w : List ℤ) : Fin (n + 1) → ℤ × ℕ :=
  lukaCoordinates (w.rotate (vervaatIndex w))
end BiconditionedTreesMaps
namespace BiconditionedTreesMaps
open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

def CondensationTail (w : ℕ → ℝ≥0) (ρ : ℝ≥0) (β : ℝ) : Prop :=
  2 < β ∧ β ≠ 3 ∧ (∀ᶠ k in atTop, 0 < w k) ∧
    BGW.Analysis.RegularVariation.RegularlyVaryingSeq (-β)
      (fun k => (w k : ℝ) * (ρ : ℝ) ^ k)

def CondensationThreshold (β σSq : ℝ) (N : ℕ → ℕ) (excess : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, (β - 3) * σSq < c ∧
    ∀ᶠ n in atTop, Real.sqrt (c * (N n : ℝ) * Real.log (N n : ℝ)) ≤ excess n
end BiconditionedTreesMaps
namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.Skorokhod
open scoped Classical

noncomputable def lukaMinPositiveDegree (θ : ℕ → ℝ≥0) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ 0 < θ k}

noncomputable def lukaLeafRate (θ : ℕ → ℝ≥0) (b : ℝ) : ℝ :=
  1 - (1 - (θ 0 : ℝ) / (weightPGF θ (b : ℂ)).re) / tiltMean θ b

noncomputable def lukaLeafRateUpper (θ : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ⨆ b : {b : ℝ // InteriorTilt θ b}, ENNReal.ofReal (lukaLeafRate θ b.val)

noncomputable def lukaNonleafMass (p : PMF ℕ) : ℝ :=
  1 - (p 0).toReal

noncomputable def lukaComplement (p : PMF ℕ) : ℝ :=
  lukaNonleafMass p / mean (stepIntegerMeasure p)

noncomputable def lukaLeafDeviation (p : PMF ℕ) (n K : ℕ) : ℝ :=
  (K : ℝ) - (1 - lukaNonleafMass p / mean (stepIntegerMeasure p)) * (n : ℝ)

def LukaSquareLawLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (v : ℕ → ℝ) (lim : ProbabilityMeasure ℝ) : Prop :=
  (∀ᶠ j in atTop, 0 < v j) ∧
  Tendsto (fun j => pmfProbability
    ((lukaExcursionLaw θ (n j) (K j) (LukaPathLimit._proof_1 θ n K h j)).map
      (fun a => lukaSquares a.val.val.val / positiveRowScale (v j)))) atTop (𝓝 lim)

noncomputable def lukaBoundaryVarianceFactor (p : PMF ℕ) : ℝ :=
  let m := mean (stepIntegerMeasure p)
  if FiniteSecondMoment p then 1 + (m ^ 2 - m) / variance (stepIntegerMeasure p)
  else 1

noncomputable def lukaDurationExcursion (α m lam d : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (centeredStableBridgeLaw α (m ^ (1 / α) * lam / d)).map
    (fun f => mulPath (m ^ (-1 / α)) (vervaatD f))

noncomputable def lukaNonleafVariance (p : PMF ℕ) : ℝ :=
  let m := mean (stepIntegerMeasure p)
  let d := lukaNonleafMass p
  (variance (stepIntegerMeasure p) + m ^ 2) / d - (m / d) ^ 2

noncomputable def lukaNegativeConstant (p : PMF ℕ) (α : ℝ) : ℝ :=
  let m := mean (stepIntegerMeasure p)
  let d := lukaComplement p
  let a := 1 - lukaNonleafMass p / m
  let twoEll := variance (stepIntegerMeasure p) + m ^ 2 - m
  if FiniteSecondMoment p then twoEll / (twoEll * d - m * a)
  else (α - 1) / d

def lukaMaximum (w : List ℤ) : ℤ := w.max?.getD 0

-- The padded path and the condensation limit share this horizon numeral.
theorem lukaExtendedPath._proof_1 : (1 + 1).AtLeastTwo :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
noncomputable def lukaExtendedPath (w : List ℤ) (s : ℝ) : D 2 ℝ :=
  realStepPath twoReal[lukaExtendedPath._proof_1] w.length s (fun i => if i < w.length then 0 else (w[i - w.length]?.getD 0 : ℝ))

theorem lukaCondensationPath._proof_1 :
    Continuous (fun u : Icc (0 : ℝ) 2 => max 0 ((u : ℝ) - 1)) := by fun_prop
local macro "condensationJump" : term =>
  `(realStepPath (twoReal[lukaExtendedPath._proof_1]) 1 1 (fun i => if i = 0 then 1 else 0))
local macro "condensationRamp" : term =>
  `(ofContinuous (T := twoReal[lukaExtendedPath._proof_1])
    ⟨fun u => max 0 ((u : ℝ) - 1), lukaCondensationPath._proof_1⟩)
theorem lukaCondensationPath._proof_2 : IsCadlag (⇑condensationJump - ⇑condensationRamp) :=
  (isCadlag condensationJump).sub (isCadlag condensationRamp)
noncomputable def lukaCondensationPath : D 2 ℝ :=
  let jump := condensationJump
  let ramp := condensationRamp
  @D.mk twoReal[lukaExtendedPath._proof_1] ℝ _
    (fun u => jump u - ramp u) lukaCondensationPath._proof_2
end BiconditionedTreesMaps
namespace BiconditionedTreesMaps
open BGW BGW.Skorokhod BGW.Analysis.RegularVariation
open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology

/-- Lemma 4.1, `lem:vervaat`. The discrete Vervaat rotation of the joint walk and
leaf-count coordinates under the bridge law has their biconditioned excursion law. -/
theorem lemma_4_1 (θ : ℕ → ℝ≥0) (n K : ℕ) (_hK : 1 ≤ K) (_hKn : K ≤ n)
    (h : 0 < lukaExcursionTotal θ n K) :
    ∃ hb : 0 < lukaBridgeTotal θ n K,
      (lukaBridgeLaw θ n K hb).map (fun w => lukaVervaatCoordinates (n := n) w.val.val) =
        (lukaExcursionLaw θ n K h).map (fun w => lukaCoordinates (n := n) w.val.val.val) := sorry

/-- Theorem 4.3 (i), `thm:CVluka`, `thm:CVluka_bulk`. Along compatible sizes in
any lattice class, bulk leaf proportions yield a standard Brownian excursion
at squared scale `nbF''(b)/F'(b)` and square-sum concentration at one at that scale. -/
theorem theorem_4_3_i (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (τ : ℝ) (_hn : Tendsto n atTop atTop) (_hρ : 0 < weightRadius θ)
    (_h0 : 0 < θ 0) (_hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k)
    (_hτ₀ : 1 - 1 / (lukaMinPositiveDegree θ : ℝ) < τ)
    (_hτρ : ENNReal.ofReal τ < lukaLeafRateUpper θ)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    ∃ b : ℝ, InteriorTilt θ b ∧ lukaLeafRate θ b = τ ∧
      let v := fun j => (n j : ℝ) * (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b
      LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) standardExcursionD ∧
      LukaSquareLimit θ n K h v 1 := sorry
/-- Theorem 4.4 (i), `thm:CVluka_distorted`, `thm:CVluka_distorted_drift`.
A finite normalized leaf excess yields the Vervaat excursion of the duration-`1/m`
bridge at the stated spatial scale. The square sum converges to the Gaussian
constant or the square-jump sum of that excursion. -/
theorem theorem_4_4_i (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ : ℝ≥0) (bd : BoundaryStep θ ρ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_hn : Tendsto n atTop atTop) (_h0 : 0 < θ 0)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let m := mean (stepIntegerMeasure bd.law)
    let R := lukaBoundaryVarianceFactor bd.law
    let E := lukaDurationExcursion α m lam (lukaComplement bd.law)
    LukaPathLimit θ n K h (fun j => r (n j)) (E.map (mulPath (Real.sqrt R))) ∧
    if α = 2 then
      LukaSquareLawLimit θ n K h (fun j => r (n j) ^ 2)
        (pmfProbability (PMF.pure (2 * R / m)))
    else
      (∀ᵐ f : D 1 ℝ ∂(E : Measure (D 1 ℝ)), Summable (fun t : unitInterval => pathJump f t ^ 2)) ∧
      LukaSquareLawLimit θ n K h (fun j => r (n j) ^ 2) (E.map jumpSquareSum) := sorry
/-- Theorem 4.4 (ii), `thm:CVluka_distorted`, `thm:CVluka_distorted_gaussien`.
For a sublinear negative excess beyond the stable norming, the leaf-matched
tilts give the Brownian excursion multiplied by `√C` and square-sum
concentration at `C` under the corresponding rescalings. -/
theorem theorem_4_4_ii (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ : ℝ≥0) (bd : BoundaryStep θ ρ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hn : Tendsto n atTop atTop) (_h0 : 0 < θ 0)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop atBot)
    (_hsub : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / n j) atTop (𝓝 0)) :
    let C := lukaNegativeConstant bd.law α
    ∃ ε : ℕ → ℝ,
      (∀ᶠ j in atTop, ε j ∈ Set.Ioo 0 1 ∧
        lukaLeafRate θ ((ρ : ℝ) * (1 - ε j)) = (K j : ℝ) / n j) ∧
      let v := fun j => |lukaLeafDeviation bd.law (n j) (K j)| / ε j
      LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) (standardExcursionD.map (mulPath (Real.sqrt C))) ∧
      LukaSquareLimit θ n K h v C := sorry
attribute [local instance] BGW.Skorokhod.instBorelSpace in
/-- Theorem 4.4 (iii), `thm:CVluka_distorted`, `thm:CVluka_distorted_condensation`.
With sufficiently large positive excess, the extended path has a single jump
at zero and decreases linearly thereafter. The maximum accounts for the square
sum and is asymptotic in probability to the leaf excess divided by `1 - A(ρ)`. -/
theorem theorem_4_4_iii (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ : ℝ≥0) (bd : BoundaryStep θ ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hn : Tendsto n atTop atTop) (_h0 : 0 < θ 0)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop atTop)
    (_htail : CondensationTail θ ρ β)
    (_hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (lukaNonleafVariance bd.law) (fun j => n j - K j)
        (fun j => lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law - 1)) :
    let s := fun j => lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law
    let law := fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2
    (∀ᶠ j in atTop, 0 < s j) ∧
    Tendsto (fun j => pmfProbability ((law j).map
      (fun a => lukaExtendedPath a.val.val.val (positiveRowScale (s j))))) atTop
      (𝓝 (pmfProbability (PMF.pure lukaCondensationPath))) ∧
    RowConvergesInProbability law
      (fun _ a => (lukaMaximum a.val.val.val : ℝ) ^ 2 / lukaSquares a.val.val.val) 1 ∧
    RowConvergesInProbability law
      (fun j a => (lukaMaximum a.val.val.val : ℝ) / positiveRowScale (s j)) 1 := sorry
end BiconditionedTreesMaps
