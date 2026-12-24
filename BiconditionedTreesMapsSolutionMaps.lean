module

public import BiconditionedTreesMaps.Statements.Maps
public import BiconditionedTreesMaps.Statements.MapsUnconditional
public import BiconditionedTreesMapsSolutionShared

public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace SimpleGraph

/-- The connected-graph metric is determined by the ordinary shortest-path distance. -/
theorem Connected.metricSpace_dist {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (x y : V) :
    @Dist.dist V (hG.metricSpace.toDist) x y = (G.dist x y : ℝ) := rfl

end SimpleGraph

namespace BGW.ContinuumTrees.Coding

/-- The point pseudometric is determined by the coding function and its interval minimum. -/
theorem dist_point (g : C(unitInterval, ℝ)) (x y : Point g) :
    dist x y = codingDist g x.time y.time := rfl

end BGW.ContinuumTrees.Coding

/-- The Brownian bridge is determined by its Gaussian evaluations, mean and covariance. -/
theorem BGW.ContinuumTrees.BrownianBridge.maps_law_eq_iff
    (μ : ProbabilityMeasure C(unitInterval, ℝ)) :
    μ = BGW.ContinuumTrees.BrownianBridge.law ↔
      IsGaussianProcess (fun t (f : C(unitInterval, ℝ)) => f t) (μ : Measure C(unitInterval, ℝ)) ∧
      (∀ t : unitInterval, ∫ f : C(unitInterval, ℝ), f t ∂(μ : Measure C(unitInterval, ℝ)) = 0) ∧
      (∀ s t : unitInterval,
        cov[fun f : C(unitInterval, ℝ) => f s, fun f : C(unitInterval, ℝ) => f t;
          (μ : Measure C(unitInterval, ℝ))] = min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)) :=
  BiconditionedTreesMaps.SolutionShared.brownianBridgeLawEqIff μ
