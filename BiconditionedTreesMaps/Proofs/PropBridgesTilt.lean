module

public import BiconditionedTreesMaps.Proofs.PropBridgesAtoms
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecificLimits.Normed

/-! A common reference probability law for the interior tilts. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.PropBridges

private theorem toReal_normalizedTilt (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (h₀ : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (htop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) (k : ℕ) :
    (normalizedTiltAt w q h₀ htop k).toReal =
      (w k : ℝ) * (q : ℝ) ^ k /
        (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toReal := by
  simp only [normalizedTiltAt, normalizedTiltStepLaw, WeightedBridge.normalizedStepLaw_apply,
    ENNReal.toReal_div, ENNReal.coe_toReal, WeightedBridge.tilt, one_mul, NNReal.coe_mul,
    NNReal.coe_pow]
  rw [mul_comm ((q : ℝ) ^ k)]

/-- Normalized interior tilts have finite first moment. -/
theorem integrable_interior_tilt (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hR : (q : ℝ≥0∞) < weightRadius w)
    (h₀ : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (htop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) :
    Integrable (fun k : ℕ => (k : ℝ)) (normalizedTiltAt w q h₀ htop).toMeasure := by
  let p := normalizedTiltAt w q h₀ htop
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hR
  obtain ⟨r, hr, hr₂⟩ := ENNReal.lt_iff_exists_coe.mp hb₂
  rw [hr] at hb₁
  have hqr : (q : ℝ) < r := by exact_mod_cast hb₁
  have hr₀ : 0 < (r : ℝ) := (NNReal.coe_nonneg q).trans_lt hqr
  have hsC := (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).summable_norm_mul_pow hr₂
  have hs : Summable (fun k : ℕ => (w k : ℝ) * (r : ℝ) ^ k) := by
    simpa only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_of_nonneg (NNReal.coe_nonneg _)] using hsC
  let A := ∑' k : ℕ, (w k : ℝ) * (r : ℝ) ^ k
  let M := (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toReal
  have hM : 0 < M := ENNReal.toReal_pos h₀ htop
  have hrat : ‖(q : ℝ) / r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_lt_one hr₀).mpr hqr
  have hgeom : Summable (fun k : ℕ => (k : ℝ) * ((q : ℝ) / r) ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hrat
  have hmoment : Summable (fun k : ℕ => (p k).toReal * ‖(k : ℝ)‖) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      _ (hgeom.mul_left (A / M))
    intro k
    simp only [p, toReal_normalizedTilt, Real.norm_natCast]
    change (w k : ℝ) * (q : ℝ) ^ k / M * k ≤ A / M * ((k : ℝ) * ((q : ℝ) / r) ^ k)
    rw [show (w k : ℝ) * (q : ℝ) ^ k / M * k =
      (((w k : ℝ) * (r : ℝ) ^ k) / M) * ((k : ℝ) * ((q : ℝ) / r) ^ k) by
        rw [div_pow]
        field_simp]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hs.le_tsum k (fun j _ => by positivity)) hM.le) (by positivity)
  have hi := integrable_sum_dirac (x := fun k : ℕ => k) (c := fun k => p k)
    (fun k => PMF.apply_ne_top p k) hmoment
  rw [← Measure.sum_smul_dirac p.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

/-- The probability-normalized tilt mean is the expectation of the steps. -/
theorem integral_eq_tiltMean (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (h₀ : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (htop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (hi : Integrable (fun k : ℕ => (k : ℝ)) (normalizedTiltAt w q h₀ htop).toMeasure) :
    (∫ k : ℕ, (k : ℝ) ∂(normalizedTiltAt w q h₀ htop).toMeasure) = tiltMean w q := by
  rw [PMF.integral_eq_tsum _ _ hi, ← stepMean_normalizedTiltStepLaw w zero_lt_one h₀ htop]
  simp [stepMean, normalizedTiltAt, smul_eq_mul, mul_comm]

/-- Every positive tilt is an exponential tilt of a single normalized positive
reference law. This identity lets the bridge transfer use one fixed base PMF. -/
theorem exists_relative_tilts (w : ℕ → ℝ≥0) (q₀ : ℝ≥0)
    (hq₀ : 0 < q₀)
    (h₀ : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q₀) ≠ 0)
    (htop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q₀) ≠ ∞)
    (q : ℕ → ℝ≥0) (hq : ∀ n, 0 < q n)
    (hqz : ∀ n, WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 (q n)) ≠ 0)
    (hqt : ∀ n, WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 (q n)) ≠ ∞) :
    ∃ (θ : ℕ → ℝ) (hθ : ∀ n, Summable (fun k : ℕ =>
        Real.exp (θ n * (k : ℝ)) * ((normalizedTiltAt w q₀ h₀ htop) k).toReal)),
      movingStepLaw (normalizedTiltAt w q₀ h₀ htop) θ hθ =
        (fun n => normalizedTiltAt w (q n) (hqz n) (hqt n)) := by
  let μ := normalizedTiltAt w q₀ h₀ htop
  let θ := fun n => Real.log ((q n : ℝ) / q₀)
  let A := (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q₀)).toNNReal⁻¹
  have hA : 0 < A := inv_pos.mpr (ENNReal.toNNReal_pos h₀ htop)
  have hexp (n : ℕ) : Real.exp (θ n) = (q n : ℝ) / q₀ :=
    Real.exp_log (div_pos (hq n) hq₀)
  have hwReal (n k : ℕ) :
      (exponentialWeights μ (θ n) k : ℝ) = Real.exp (θ n) ^ k * (μ k).toReal := by
    simp only [exponentialWeights, WeightedBridge.tilt, one_mul, NNReal.coe_mul,
      stepWeights]
    rfl
  have hw (n : ℕ) (k : ℕ) : exponentialWeights μ (θ n) k =
      A * WeightedBridge.tilt w 1 (q n) k := by
    apply NNReal.eq
    rw [hwReal, hexp]
    simp only [NNReal.coe_mul, WeightedBridge.tilt, one_mul, NNReal.coe_pow, A, NNReal.coe_inv]
    change ((q n : ℝ) / q₀) ^ k * (μ k).toReal =
      ((WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q₀)).toReal)⁻¹ *
        ((q n : ℝ) ^ k * (w k : ℝ))
    dsimp only [μ]
    rw [toReal_normalizedTilt]
    have hq₀R : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
    have hmass : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q₀)).toReal ≠ 0 :=
      (ENNReal.toReal_pos h₀ htop).ne'
    rw [div_pow]
    field_simp
  have hθ (n : ℕ) : Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal) := by
    have hs := ENNReal.tsum_coe_ne_top_iff_summable.mp (hqt n)
    have hsm := (NNReal.summable_coe.mpr hs).mul_left (A : ℝ)
    apply hsm.congr
    intro k
    have he := congrArg (fun z : ℝ≥0 => (z : ℝ)) (hw n k)
    rw [← NNReal.coe_mul, ← he, mul_comm (θ n), Real.exp_nat_mul]
    exact hwReal n k
  refine ⟨θ, hθ, ?_⟩
  funext n
  apply PMF.ext
  intro k
  change WeightedBridge.normalizedStepLaw (exponentialWeights μ (θ n))
      (exponentialWeights_totalMass_ne_zero μ (θ n) (hθ n))
      (exponentialWeights_totalMass_ne_top μ (θ n) (hθ n)) k =
    WeightedBridge.normalizedStepLaw (WeightedBridge.tilt w 1 (q n)) (hqz n) (hqt n) k
  rw [WeightedBridge.normalizedStepLaw_apply, WeightedBridge.normalizedStepLaw_apply]
  have hwfun : exponentialWeights μ (θ n) = fun k => A * WeightedBridge.tilt w 1 (q n) k :=
    funext (hw n)
  have hmass : WeightedBridge.stepTotalMass (exponentialWeights μ (θ n)) =
      (A : ℝ≥0∞) * WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 (q n)) := by
    unfold WeightedBridge.stepTotalMass
    conv_lhs => rw [hwfun]
    simp only [ENNReal.coe_mul, ENNReal.tsum_mul_left]
  rw [hmass, hw n k, ENNReal.coe_mul]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.mpr hA.ne') ENNReal.coe_ne_top

end BiconditionedTreesMaps.PropBridges
