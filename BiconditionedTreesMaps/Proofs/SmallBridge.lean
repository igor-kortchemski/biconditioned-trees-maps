module

public import BiconditionedTreesMaps.Proofs.SmallLLT
import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointBridge
import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares

/-! Proof of Theorem 3.2 (ii): transport of the small-endpoint weighted-bridge
convergence and the square-sum limit of Proposition A.2. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

private theorem smallBridge_rate_div (x : ℕ → ℕ)
    (hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  apply hrate.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [endpointRate, max_eq_left (by omega : 1 ≤ n)]

private theorem smallBridge_exists_tiltRadius (w : ℕ → ℝ≥0)
    (hr : 0 < weightRadius w) :
    ∃ q : ℝ≥0, 0 < q ∧
      WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ⊤ := by
  obtain ⟨q, hq, hqr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hqpos : 0 < q := by exact_mod_cast hq
  refine ⟨q, hqpos, ?_⟩
  rw [WeightedBridge.stepTotalMass]
  apply ENNReal.tsum_coe_ne_top_iff_summable.mpr
  apply NNReal.summable_coe.mp
  have hs := (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)).summable_norm_mul_pow hqr
  simpa only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
    Real.norm_of_nonneg (w _).coe_nonneg, WeightedBridge.tilt, one_mul,
    NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, mul_comm ((q : ℝ) ^ _)] using hs

/-- Theorem 3.2 (ii): the centered bridge path converges to the standard Brownian
bridge at scale `√(x n)` and the square sum divided by `x n` converges in probability to one. -/
theorem theorem_3_2_ii_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (hρ : 0 < weightRadius w) (h0 : 0 < w 0) (h1 : 0 < w 1)
    (hx : Tendsto x atTop atTop) (hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    BridgePathLimit w x h (fun n => Real.sqrt (x n)) (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => x n) 1 := by
  refine ⟨?_, proposition_A_2_proof w x h hρ h0 h1 hx hrate⟩
  have hxn := smallBridge_rate_div x hrate
  obtain ⟨q, hq, hqtop⟩ := smallBridge_exists_tiltRadius w hρ
  have hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0 := by
    intro hz
    have h := ENNReal.tsum_eq_zero.mp hz 0
    simp [WeightedBridge.tilt, h0.ne'] at h
  let μ := normalizedTiltAt w q hq0 hqtop
  have hμ (j : ℕ) (hj : 0 < w j) : μ j ≠ 0 := by
    rw [show μ j = WeightedBridge.normalizedStepLaw (WeightedBridge.tilt w 1 q) hq0 hqtop j
      from rfl, WeightedBridge.normalizedStepLaw_apply]
    apply ENNReal.div_ne_zero.mpr
    exact ⟨ENNReal.coe_ne_zero.mpr (by simpa [WeightedBridge.tilt] using
      (mul_pos (pow_pos hq j) hj).ne'), hqtop⟩
  have hμ0 : μ 0 ≠ 0 := hμ 0 h0
  have hμ1 : μ 1 ≠ 0 := hμ 1 h1
  have hpos' (n : ℕ) : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one hq hq0 hqtop n (x n)).2
      (h n)
  obtain ⟨θ, hθ, -, hmatch⟩ := exists_smallEndpoint_matchingTilt μ hμ0 hμ1 x hx hxn
  have hlim := smallEndpointMovingBridge_tendsto μ hμ0 hμ1 θ hθ x hx hxn hmatch hpos'
  have hwlim : Tendsto
      (fun n => weightedMovingBridgeLaw w x (fun n => Real.sqrt (x n : ℝ)) n (h n))
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) :=
    hlim.congr' (Eventually.of_forall fun n =>
      movingBridgeLaw_normalizedTiltAt w q hq hq0 hqtop x
        (fun n => Real.sqrt (x n : ℝ)) n (h n))
  refine ⟨?_, ?_⟩
  · filter_upwards [hx.eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.mpr (by exact_mod_cast hn)
  · refine hwlim.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    have hpos : 0 < Real.sqrt (x n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hB : positiveRowScale (Real.sqrt (x n : ℝ)) = Real.sqrt (x n : ℝ) := by
      simp [positiveRowScale, hpos]
    unfold weightedMovingBridgeLaw
    simp only [hB]
    rfl

end BiconditionedTreesMaps
