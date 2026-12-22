module

public import BiconditionedTreesMaps.Statements.Walks
public import BiconditionedTreesMaps.Statements.Trees
public import BiconditionedTreesMaps.Statements.TreesII
public import BiconditionedTreesMapsSolutionShared

public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

/-- The mean and covariance fix every Gaussian finite-dimensional marginal.
Evaluation cylinders generate the Borel σ-algebra of the continuous path space. -/
theorem BGW.ContinuumTrees.BrownianBridge.law_eq_iff
    (μ : ProbabilityMeasure C(unitInterval, ℝ)) :
    μ = BGW.ContinuumTrees.BrownianBridge.law ↔
      IsGaussianProcess (fun t (f : C(unitInterval, ℝ)) => f t) (μ : Measure C(unitInterval, ℝ)) ∧
      (∀ t : unitInterval, ∫ f : C(unitInterval, ℝ), f t ∂(μ : Measure C(unitInterval, ℝ)) = 0) ∧
      (∀ s t : unitInterval,
        cov[fun f : C(unitInterval, ℝ) => f s, fun f : C(unitInterval, ℝ) => f t;
          (μ : Measure C(unitInterval, ℝ))] = min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)) :=
  BiconditionedTreesMaps.SolutionShared.brownianBridgeLawEqIff μ
