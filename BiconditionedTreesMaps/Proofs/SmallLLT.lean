module

public import BiconditionedTreesMaps.Defs.WalksBase
import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares

/-! Proofs of Theorem 1.1 (ii) and Proposition A.2 by transport from the
small-endpoint local-limit and weighted-bridge square-sum theorems. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

private theorem smallEndpointRate_div (x : ℕ → ℕ)
    (hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  apply hrate.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [endpointRate, max_eq_left (by omega : 1 ≤ n)]

private theorem exists_pos_stepTotalMass_tilt_ne_top_of_radius_pos (w : ℕ → ℝ≥0)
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

private theorem ofReal_lt_weightRadius_stepWeights (p : PMF ℕ) {q : ℝ≥0} (hq : q < 1) :
    ENNReal.ofReal (q : ℝ) < weightRadius (stepWeights p) := by
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  have hs : Summable (fun k : ℕ => (stepWeights p k : ℝ) * (r : ℝ) ^ k) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (summable_geometric_of_lt_one r.coe_nonneg (by exact_mod_cast hr))
    intro k
    have hp : (stepWeights p k : ℝ) ≤ 1 := by
      simpa only [stepWeights, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one k)
    simpa using mul_le_mul_of_nonneg_right hp (pow_nonneg r.coe_nonneg k)
  have hsC : Summable (fun k : ℕ =>
      ‖(FormalMultilinearSeries.ofScalars ℂ fun k => ((stepWeights p k : ℝ) : ℂ)) k‖ *
        (r : ℝ) ^ k) := by
    simpa only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_of_nonneg (stepWeights p _).coe_nonneg] using hs
  have hradius : (r : ℝ≥0∞) ≤ weightRadius (stepWeights p) :=
    (FormalMultilinearSeries.ofScalars ℂ fun k => ((stepWeights p k : ℝ) : ℂ)).le_radius_of_summable_norm hsC
  rw [ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.coe_lt_coe.mpr hqr).trans_le hradius

private theorem stepMean_tiltedStepLaw_eq_tiltMean_exp (p : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (p k).toReal)) :
    stepMean (tiltedStepLaw p θ hθ) = tiltMean (stepWeights p) (Real.exp θ) := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw, tiltMass, tiltMean]
  have hexp (k : ℕ) : Real.exp (θ * (k : ℝ)) = (Real.exp θ) ^ k := by
    rw [mul_comm, Real.exp_nat_mul]
  simp only [stepWeights, ENNReal.coe_toNNReal_eq_toReal, pow_one, hexp]
  congr 1 <;> apply tsum_congr <;> intro k <;> ring

private theorem weightPGF_exp_re (p : PMF ℕ) (θ : ℝ) :
    (weightPGF (stepWeights p) (Real.exp θ : ℂ)).re = tiltMass p θ := by
  have hcomplex : weightPGF (stepWeights p) (Real.exp θ : ℂ) =
      ((∑' k : ℕ, (stepWeights p k : ℝ) * (Real.exp θ) ^ k : ℝ) : ℂ) := by
    rw [weightPGF, Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    push_cast
    rfl
  rw [hcomplex]
  simp only [Complex.ofReal_re, tiltMass, stepWeights, ENNReal.coe_toNNReal_eq_toReal]
  apply tsum_congr
  intro k
  rw [mul_comm θ, Real.exp_nat_mul]
  ring

private theorem exp_zpow_eq (θ : ℝ) (z : ℤ) :
    (Real.exp θ) ^ z = Real.exp (θ * (z : ℝ)) := by
  simpa [zsmul_eq_mul, mul_comm] using
    (Real.expMonoidHom.map_zpow (Multiplicative.ofAdd θ) z).symm

/-- Theorem 1.1 (ii): the small-endpoint matched-tilt Gaussian local limit. -/
theorem theorem_1_1_ii_proof (p : PMF ℕ) (x : ℕ → ℕ)
    (_h0 : 0 < p 0) (_h1 : 0 < p 1)
    (_hx : Tendsto x atTop atTop) (_hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    ∃ b : ℕ → ℝ, MatchesEndpoint (stepWeights p) x b ∧
      WalkGaussianLLT p x b (fun n => Real.sqrt (x n)) := by
  have hxn := smallEndpointRate_div x _hrate
  obtain ⟨θ, hθ, hneg, hmatch⟩ :=
    exists_smallEndpoint_matchingTilt p _h0.ne' _h1.ne' x _hx hxn
  let b : ℕ → ℝ := fun n => Real.exp (θ n)
  have hb (n : ℕ) : InteriorTilt (stepWeights p) (b n) := by
    refine ⟨Real.exp_pos _, ?_⟩
    have hexp : Real.exp (θ n) < 1 := Real.exp_lt_one_iff.mpr (hneg n)
    let q : ℝ≥0 := ⟨Real.exp (θ n), (Real.exp_pos _).le⟩
    have hq : q < 1 := by exact_mod_cast hexp
    change ENNReal.ofReal (q : ℝ) < weightRadius (stepWeights p)
    exact ofReal_lt_weightRadius_stepWeights p hq
  have hmean : ∀ᶠ n in atTop, tiltMean (stepWeights p) (b n) = endpointRate x n := by
    filter_upwards [hmatch, eventually_gt_atTop (0 : ℕ)] with n hn hpos
    change stepMean (tiltedStepLaw p (θ n) (hθ n)) = (x n : ℝ) / (n : ℝ) at hn
    rw [stepMean_tiltedStepLaw_eq_tiltMean_exp p (θ n) (hθ n)] at hn
    change tiltMean (stepWeights p) (Real.exp (θ n)) = endpointRate x n
    rw [hn]
    simp [endpointRate, max_eq_left (by omega : 1 ≤ n)]
  refine ⟨b, (Filter.Eventually.of_forall hb).and hmean, ?_, ?_⟩
  · filter_upwards [_hx.eventually_gt_atTop (0 : ℕ)] with n hn
    exact Real.sqrt_pos.mpr (by exact_mod_cast hn)
  · intro δ hδ
    have hllt := smallEndpointLLT p θ hθ x
      (smallEndpointGaussianLLT p _h0.ne' _h1.ne' θ hθ x _hx hxn hmatch)
    filter_upwards [hllt δ hδ] with n hn k hk
    have hfactor : b n ^ ((x n : ℤ) + k) /
        (weightPGF (stepWeights p) (b n : ℂ)).re ^ n =
        Real.exp (θ n * ((x n : ℝ) + (k : ℝ))) / tiltMass p (θ n) ^ n := by
      change (Real.exp (θ n)) ^ ((x n : ℤ) + k) /
        (weightPGF (stepWeights p) (Real.exp (θ n) : ℂ)).re ^ n = _
      rw [weightPGF_exp_re, exp_zpow_eq]
      push_cast
      rfl
    rw [hfactor]
    simpa only [normalDensity, mul_one, Measure.real] using hn k hk

/-- Proposition A.2: concentration of the small-endpoint weighted-bridge square sum. -/
theorem proposition_A_2_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (_hρ : 0 < weightRadius w) (_h0 : 0 < w 0) (_h1 : 0 < w 1)
    (_hx : Tendsto x atTop atTop) (_hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    BridgeSquareLimit w x h (fun n => x n) 1 := by
  have hxn := smallEndpointRate_div x _hrate
  have hfinite := exists_pos_stepTotalMass_tilt_ne_top_of_radius_pos w _hρ
  refine ⟨?_, ?_⟩
  · filter_upwards [_hx.eventually_gt_atTop (0 : ℕ)] with n hn
    exact_mod_cast hn
  · intro δ hδ
    have hlim := smallEndpointWeightedSquaredIncrementSum_tendsto w _h0 _h1 hfinite x _hx hxn δ hδ
    rw [← ENNReal.tendsto_toReal_zero_iff (fun n => by
      let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
      exact ne_top_of_le_ne_top (measure_ne_top _ _)
        ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure_apply_le_toMeasure_apply _))]
    apply hlim.congr'
    filter_upwards [_hx.eventually_gt_atTop (0 : ℕ)] with n hn
    have hxpos : 0 < (x n : ℝ) := by exact_mod_cast hn
    simp [h n, positiveRowScale, hxpos, bridgeSquares, squaredIncrementSum,
      Real.dist_eq, Measure.real,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]

end BiconditionedTreesMaps
