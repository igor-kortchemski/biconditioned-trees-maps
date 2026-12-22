module

public import BiconditionedTreesMaps.Defs.WalksBase
import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquares
import BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundary
import BGW.Probability.BridgeConvergence.LargeEndpointLLT
import BGW.StableTrees.Attraction.BoundaryGaussianLLT
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Proofs of Theorem 2.4 and Propositions A.4 and A.5 (stable regime). -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod BGW.StableTrees.Attraction
open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-! ### Elementary facts about natural-valued step laws -/

private instance stableLLTStepIntegerMeasureIsProbability (p : PMF ℕ) :
    IsProbabilityMeasure (stepIntegerMeasure p) := by
  unfold stepIntegerMeasure
  infer_instance

private theorem stepIntegerMeasure_lt_zero (p : PMF ℕ) :
    stepIntegerMeasure p {z : ℤ | z < 0} = 0 := by
  unfold stepIntegerMeasure
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have h : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
    ext k
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    omega
  rw [h, measure_empty]

private theorem summable_first_of_integrable (p : PMF ℕ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    Summable (fun k : ℕ => (k : ℝ) * (p k).toReal) := by
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop)
    (measurable_of_countable _).aemeasurable] at hint
  rw [← Measure.sum_smul_dirac p.toMeasure] at hint
  have hs := hint.summable_of_dirac
  simpa only [Function.comp_apply, id_eq, Int.cast_natCast, Real.norm_natCast, mul_comm,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hs

private theorem summable_toReal_of_pmf (p : PMF ℕ) :
    Summable (fun k : ℕ => (p k).toReal) :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; simp)

private theorem tsum_toReal_pmf (p : PMF ℕ) :
    ∑' k : ℕ, (p k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun k => p.apply_ne_top k), p.tsum_coe, ENNReal.toReal_one]

private theorem stepWeights_coe (p : PMF ℕ) (k : ℕ) :
    (stepWeights p k : ℝ) = (p k).toReal := by
  simp [stepWeights, ENNReal.coe_toNNReal_eq_toReal]

private theorem stepWeights_le_one (p : PMF ℕ) (k : ℕ) :
    (stepWeights p k : ℝ) ≤ 1 := by
  rw [stepWeights_coe]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one k)

private theorem support_nonempty_stepWeights (p : PMF ℕ) :
    ∃ k : ℕ, stepWeights p k ≠ 0 := by
  obtain ⟨k, hk⟩ := p.support_nonempty
  have hk' : p k ≠ 0 := hk
  refine ⟨k, ?_⟩
  simp only [stepWeights, ne_eq, ENNReal.toNNReal_eq_zero_iff]
  exact fun h => hk' (h.resolve_right (p.apply_ne_top k))

private theorem weightRadius_stepWeights_ge_one (p : PMF ℕ) :
    (1 : ℝ≥0∞) ≤ weightRadius (stepWeights p) := by
  rw [weightRadius]
  apply FormalMultilinearSeries.le_radius_of_bound (C := (1 : ℝ)) (r := (1 : ℝ≥0))
  intro n
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hnn : (0 : ℝ) ≤ (stepWeights p n : ℝ) := NNReal.coe_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  simpa using stepWeights_le_one p n

private theorem weightPGF_re_eq_tsum (w : ℕ → ℝ≥0) (q : ℝ) (hq : 0 ≤ q)
    (hsum : Summable (fun k : ℕ => (w k : ℝ) * q ^ k)) :
    (weightPGF w (q : ℂ)).re = ∑' k : ℕ, (w k : ℝ) * q ^ k := by
  have hsC : Summable (fun k : ℕ => (w k : ℂ) * (q : ℂ) ^ k) := by
    apply hsum.of_norm_bounded
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      Complex.norm_pow, Complex.norm_real]
    rw [Real.norm_of_nonneg hq, mul_comm]
  rw [weightPGF, Complex.re_tsum hsC]
  apply tsum_congr
  intro k
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem summable_tilt_of_lt_one (p : PMF ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (p k).toReal) := by
  have hgeom : Summable (fun k : ℕ => b ^ k) :=
    summable_geometric_of_lt_one hb0.le hb1
  have h1 : Summable (fun k : ℕ => b ^ k * (p k).toReal) := by
    apply hgeom.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    have hp1 : (p k).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one k)
    exact mul_le_of_le_one_right (pow_nonneg hb0.le k) hp1
  refine h1.congr (fun k => ?_)
  rw [mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb0]

private theorem tiltMass_eq_weightPGF_re (p : PMF ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    tiltMass p (Real.log b) = (weightPGF (stepWeights p) (b : ℂ)).re := by
  have hsum_b : Summable (fun k : ℕ => (stepWeights p k : ℝ) * b ^ k) := by
    refine (summable_tilt_of_lt_one p hb0 hb1).congr (fun k => ?_)
    rw [stepWeights_coe, mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb0, mul_comm]
  unfold tiltMass
  rw [weightPGF_re_eq_tsum (stepWeights p) b hb0.le hsum_b]
  apply tsum_congr
  intro k
  rw [stepWeights_coe, mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb0, mul_comm]

private theorem stepMean_tiltedStepLaw_eq_tiltMean (p : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (p k).toReal)) :
    stepMean (tiltedStepLaw p θ hθ) = tiltMean (stepWeights p) (Real.exp θ) := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw]
  unfold tiltMean tiltMass
  simp only [stepWeights, ENNReal.coe_toNNReal_eq_toReal, pow_one]
  congr 1
  · apply tsum_congr
    intro k
    rw [show θ * (k : ℝ) = (k : ℝ) * θ by ring, ← Real.exp_nat_mul]
    ring
  · apply tsum_congr
    intro k
    rw [show θ * (k : ℝ) = (k : ℝ) * θ by ring, ← Real.exp_nat_mul]
    ring

private theorem stepMean_movingStepLaw_eq_tiltMean (p : PMF ℕ) (b : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (p k).toReal))
    {n : ℕ} (hb : 0 < b n) :
    stepMean (movingStepLaw p (fun n => Real.log (b n)) hθ n) =
      tiltMean (stepWeights p) (b n) := by
  unfold movingStepLaw
  rw [stepMean_tiltedStepLaw_eq_tiltMean p (Real.log (b n)) (hθ n), Real.exp_log hb]

/-! ### Behaviour of the tilted mean at the boundary -/

private theorem tendsto_tiltMean_at_one (p : PMF ℕ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    Tendsto (tiltMean (stepWeights p)) (𝓝[<] (1 : ℝ)) (𝓝 (mean (stepIntegerMeasure p))) := by
  have hm1 := summable_first_of_integrable p hint
  have hm0 := summable_toReal_of_pmf p
  have hmean : mean (stepIntegerMeasure p) = ∑' k : ℕ, (k : ℝ) * (p k).toReal := by
    have h := (stepMean_eq_randomWalkMean_of_summable p hm1).symm
    simpa [stepIntegerMeasure, stepMean, mul_comm] using h
  have hA : Tendsto (fun x : ℝ => ∑' k : ℕ, (k : ℝ) * (p k).toReal * x ^ k)
      (𝓝[<] (1 : ℝ)) (𝓝 (mean (stepIntegerMeasure p))) := by
    have h := Real.tendsto_tsum_powerSeries_nhdsWithin_lt
      (f := fun k : ℕ => (k : ℝ) * (p k).toReal) (l := ∑' k : ℕ, (k : ℝ) * (p k).toReal)
      hm1.hasSum.tendsto_sum_nat
    simpa only [mul_assoc, hmean] using h
  have hB : Tendsto (fun x : ℝ => ∑' k : ℕ, (p k).toReal * x ^ k)
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := Real.tendsto_tsum_powerSeries_nhdsWithin_lt
      (f := fun k : ℕ => (p k).toReal) (l := ∑' k : ℕ, (p k).toReal)
      hm0.hasSum.tendsto_sum_nat
    simpa only [tsum_toReal_pmf] using h
  have heq : (fun x : ℝ => tiltMean (stepWeights p) x) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun x : ℝ => (∑' k : ℕ, (k : ℝ) * (p k).toReal * x ^ k) /
        (∑' k : ℕ, (p k).toReal * x ^ k)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with x hx1 hx0
    unfold tiltMean
    simp_rw [stepWeights_coe]
  have hdiv : Tendsto (fun x : ℝ => (∑' k : ℕ, (k : ℝ) * (p k).toReal * x ^ k) /
      (∑' k : ℕ, (p k).toReal * x ^ k)) (𝓝[<] (1 : ℝ))
      (𝓝 (mean (stepIntegerMeasure p))) := by
    simpa only [Pi.div_def, div_one] using hA.div hB one_ne_zero
  exact Tendsto.congr' heq hdiv

private theorem leastPositiveDegree_lt_mean (p : PMF ℕ)
    (hspan : HasSpan (stepIntegerMeasure p) 1)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (_hm : 0 < mean (stepIntegerMeasure p)) :
    (leastPositiveDegree (stepWeights p) : ℝ) < mean (stepIntegerMeasure p) := by
  let i := leastPositiveDegree (stepWeights p)
  have hne : ∃ k : ℕ, stepWeights p k ≠ 0 := support_nonempty_stepWeights p
  have hi_mem : stepWeights p i ≠ 0 := Nat.sInf_mem hne
  have hpi : p i ≠ 0 := by
    intro h
    apply hi_mem
    simp [stepWeights, h]
  have hzero_below : ∀ k : ℕ, k < i → p k = 0 := by
    intro k hk
    by_contra hpk
    have hwk : stepWeights p k ≠ 0 := by
      simp only [stepWeights, ne_eq, ENNReal.toNNReal_eq_zero_iff]
      exact fun h => hpk (h.resolve_right (p.apply_ne_top k))
    exact (not_le_of_gt hk) (Nat.sInf_le hwk)
  have htwo : ∃ j : ℕ, j ≠ i ∧ p j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have honly : ∀ j : ℕ, j ≠ i → p j = 0 := fun j hj =>
      hcon j hj
    have hae : ∀ᵐ k : ℕ ∂p.toMeasure, k = i := by
      rw [ae_iff_of_countable]
      intro k hk
      by_contra hki
      exact hk (by
        rw [PMF.toMeasure_apply_singleton p k (measurableSet_singleton k)]
        exact honly k hki)
    have haeZ : ∀ᵐ z : ℤ ∂stepIntegerMeasure p, z = (i : ℤ) := by
      unfold stepIntegerMeasure
      rw [ae_map_iff (measurable_of_countable _).aemeasurable (MeasurableSet.of_discrete)]
      filter_upwards [hae] with k hk
      simp [hk]
    have hdiv2 : (2 : ℕ) ∣ 1 := by
      apply hspan.2.2 2
      refine ⟨(i : ℤ), ?_⟩
      filter_upwards [haeZ] with z hz
      rw [hz]
      simp
    exact absurd (Nat.dvd_one.mp hdiv2) (by norm_num)
  obtain ⟨j, hji, hpj⟩ := htwo
  have hji' : i < j := by
    have hle : i ≤ j := by
      apply Nat.sInf_le
      simp only [stepWeights, ne_eq, ENNReal.toNNReal_eq_zero_iff]
      exact fun h => hpj (h.resolve_right (p.apply_ne_top j))
    exact lt_of_le_of_ne hle (Ne.symm hji)
  have hm1 := summable_first_of_integrable p hint
  have hm0 := summable_toReal_of_pmf p
  have hmean : mean (stepIntegerMeasure p) = ∑' k : ℕ, (k : ℝ) * (p k).toReal := by
    have h := (stepMean_eq_randomWalkMean_of_summable p hm1).symm
    simpa [stepIntegerMeasure, stepMean, mul_comm] using h
  rw [hmean]
  have hle : ∀ k : ℕ, (i : ℝ) * (p k).toReal ≤ (k : ℝ) * (p k).toReal := by
    intro k
    by_cases hk : k < i
    · rw [hzero_below k hk]
      simp
    · have hik : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_not_gt hk
      exact mul_le_mul_of_nonneg_right hik ENNReal.toReal_nonneg
  have hstrict : (i : ℝ) * (p j).toReal < (j : ℝ) * (p j).toReal := by
    apply mul_lt_mul_of_pos_right
    · exact_mod_cast hji'
    · exact ENNReal.toReal_pos hpj (p.apply_ne_top j)
  have hlt := Summable.tsum_lt_tsum_of_nonneg (f := fun k : ℕ => (i : ℝ) * (p k).toReal)
    (g := fun k : ℕ => (k : ℝ) * (p k).toReal) (i := j)
    (fun k => mul_nonneg (Nat.cast_nonneg i) ENNReal.toReal_nonneg) hle hstrict hm1
  have hconst : (∑' k : ℕ, (i : ℝ) * (p k).toReal) = (i : ℝ) := by
    rw [tsum_mul_left, tsum_toReal_pmf, mul_one]
  rwa [hconst] at hlt

private theorem exists_boundary_tilt_of_lt_mean (p : PMF ℕ)
    (_hspan : HasSpan (stepIntegerMeasure p) 1)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    {m : ℝ} (hi : (leastPositiveDegree (stepWeights p) : ℝ) < m)
    (hm : m < mean (stepIntegerMeasure p)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ tiltMean (stepWeights p) q = m := by
  have hsum : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      Summable (fun k : ℕ => (stepWeights p k : ℝ) * q ^ k) ∧
        Summable (fun k : ℕ => (k : ℝ) * (stepWeights p k : ℝ) * q ^ k) := by
    intro q hq
    have hgeom : Summable (fun k : ℕ => q ^ k) :=
      summable_geometric_of_lt_one hq.1.le hq.2
    have hmul : Summable (fun k : ℕ => (k : ℝ) * q ^ k) := by
      have hnorm : ‖q‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_pos hq.1]
        exact hq.2
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    constructor
    · apply Summable.of_nonneg_of_le
        (fun k => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hq.1.le k)) (fun k => ?_) hgeom
      exact mul_le_of_le_one_left (pow_nonneg hq.1.le k) (stepWeights_le_one p k)
    · apply Summable.of_nonneg_of_le
        (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (NNReal.coe_nonneg _))
          (pow_nonneg hq.1.le k)) (fun k => ?_) hmul
      have h1 : (stepWeights p k : ℝ) ≤ 1 := stepWeights_le_one p k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hqk : 0 ≤ q ^ k := pow_nonneg hq.1.le k
      have h2 : (k : ℝ) * (stepWeights p k : ℝ) ≤ (k : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1 hk
      calc
        (k : ℝ) * (stepWeights p k : ℝ) * q ^ k ≤ ((k : ℝ) * 1) * q ^ k :=
          mul_le_mul_of_nonneg_right h2 hqk
        _ = (k : ℝ) * q ^ k := by ring
  have hlim := tendsto_tiltMean_at_one p hint
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℝ, q₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ m < tiltMean (stepWeights p) q₁ := by
    have hev : ∀ᶠ q in 𝓝[<] (1 : ℝ),
        q ∈ Set.Ioo (0 : ℝ) 1 ∧ m < tiltMean (stepWeights p) q := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
        hlim.eventually (Ioi_mem_nhds hm)] with q hq1 hq0 hqm
      exact ⟨⟨hq0, hq1⟩, hqm⟩
    exact hev.exists
  obtain ⟨q, hq0, hq1, hqm⟩ := exists_tilt_mean (stepWeights p) 1
    (support_nonempty_stepWeights p) hsum (q₁ := q₁) hq₁.1 hi hq₁.2
  exact ⟨q, hq0, hq1, hqm⟩


/-! ### Interface between normalized tilts at a boundary and the original weights -/

private theorem stepWeights_normalizedTiltStepLaw' (w : ℕ → ℝ≥0) {a q : ℝ≥0}
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞) :
    stepWeights (normalizedTiltStepLaw w a q hq0 hqtop) =
      WeightedBridge.tilt w
        (a / (WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q)).toNNReal) q := by
  funext k
  change (((WeightedBridge.tilt w a q k : ℝ≥0∞)) /
    WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q)).toNNReal = _
  rw [ENNReal.toNNReal_div, ENNReal.toNNReal_coe]
  simp only [WeightedBridge.tilt]
  apply NNReal.eq
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow]
  ring

private theorem tiltMean_tilt (w : ℕ → ℝ≥0) {a q : ℝ≥0} (ha : 0 < a) (b : ℝ) :
    tiltMean (WeightedBridge.tilt w a q) b = tiltMean w ((q : ℝ) * b) := by
  unfold tiltMean
  simp only [WeightedBridge.tilt, NNReal.coe_mul, NNReal.coe_pow]
  have hnum : (∑' k : ℕ, (k : ℝ) * ((a : ℝ) * (q : ℝ) ^ k * (w k : ℝ)) * b ^ k) =
      (a : ℝ) * (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * ((q : ℝ) * b) ^ k) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [mul_pow]
    ring
  have hden : (∑' k : ℕ, ((a : ℝ) * (q : ℝ) ^ k * (w k : ℝ)) * b ^ k) =
      (a : ℝ) * (∑' k : ℕ, (w k : ℝ) * ((q : ℝ) * b) ^ k) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [mul_pow]
    ring
  rw [hnum, hden]
  have ha0 : (a : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.mpr ha)
  field_simp

private theorem tiltMean_normalizedTiltAt (w : ℕ → ℝ≥0) (q : ℝ≥0) (_hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) (b : ℝ) :
    tiltMean (stepWeights (normalizedTiltAt w q hq0 hqtop)) b = tiltMean w ((q : ℝ) * b) := by
  have hsw : stepWeights (normalizedTiltAt w q hq0 hqtop) =
      WeightedBridge.tilt w
        (1 / (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toNNReal) q :=
    stepWeights_normalizedTiltStepLaw' w hq0 hqtop
  have hpos : (0 : ℝ≥0) < 1 / (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toNNReal := by
    have hne : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toNNReal ≠ 0 :=
      (ENNReal.toNNReal_pos hq0 hqtop).ne'
    exact div_pos zero_lt_one (pos_iff_ne_zero.mpr hne)
  rw [hsw]
  exact tiltMean_tilt w hpos b

private theorem normalizedTiltAt_apply_ne_zero_iff (w : ℕ → ℝ≥0) (q : ℝ≥0) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) (k : ℕ) :
    normalizedTiltAt w q hq0 hqtop k ≠ 0 ↔ w k ≠ 0 := by
  unfold normalizedTiltAt normalizedTiltStepLaw
  rw [WeightedBridge.normalizedStepLaw_apply]
  constructor
  · intro h hwk
    apply h
    simp [WeightedBridge.tilt, hwk]
  · intro hwk hzero
    have hpos : (0 : ℝ≥0∞) < WeightedBridge.tilt w 1 q k := by
      simp only [WeightedBridge.tilt, one_mul]
      exact_mod_cast mul_pos (pow_pos hq k) (pos_iff_ne_zero.mpr hwk)
    have hzero' : (WeightedBridge.tilt w 1 q k : ℝ≥0∞) = 0 := by
      exact (ENNReal.div_eq_zero_iff.mp hzero).resolve_right hqtop
    rw [hzero'] at hpos
    exact lt_irrefl 0 hpos

private theorem stepIntegerMeasure_singleton (p : PMF ℕ) (k : ℕ) :
    stepIntegerMeasure p {(k : ℤ)} = p k := by
  unfold stepIntegerMeasure
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have h : (fun k : ℕ => (k : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by
    ext j
    simp
  rw [h, PMF.toMeasure_apply_singleton p k (measurableSet_singleton k)]

private theorem hasSpan_of_weightSpanOne_normalizedTiltAt (w : ℕ → ℝ≥0) (q : ℝ≥0) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (hspan : WeightSpanOne w) :
    HasSpan (stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop)) 1 := by
  refine ⟨by norm_num, ⟨0, ?_⟩, ?_⟩
  · filter_upwards with z
    simp
  · intro d' ⟨b, hb⟩
    apply hspan d' b
    intro k hk
    have hμk : normalizedTiltAt w q hq0 hqtop k ≠ 0 :=
      (normalizedTiltAt_apply_ne_zero_iff w q hq hq0 hqtop k).2 (pos_iff_ne_zero.mp hk)
    have hsing : stepIntegerMeasure (normalizedTiltAt w q hq0 hqtop) {(k : ℤ)} ≠ 0 := by
      rw [stepIntegerMeasure_singleton]
      exact hμk
    exact (ae_iff_of_countable.mp hb) (k : ℤ) hsing

private theorem tendsto_zero_ennreal_of_toReal_tendsto_zero {a : ℕ → ℝ≥0∞}
    (ha : ∀ n, a n ≠ ∞) (h : Tendsto (fun n => (a n).toReal) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have h' : Tendsto (fun n => ENNReal.ofReal ((a n).toReal)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h
  exact h'.congr' (Eventually.of_forall fun n => ENNReal.ofReal_toReal (ha n))

private theorem rowConvergesInProbability_of_toMeasure_real {A : ℕ → Type}
    (p : (n : ℕ) → PMF (A n)) (f : (n : ℕ) → A n → ℝ) (c : ℝ)
    (h : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n =>
        let _ : MeasurableSpace (A n) := ⊤
        (p n).toMeasure.real {a | δ < |f n a - c|}) atTop (𝓝 0)) :
    RowConvergesInProbability p f c := by
  intro δ hδ
  have hreal := h δ hδ
  have houter : ∀ n, (p n).toOuterMeasure {a | δ < |f n a - c|} ≠ ∞ := by
    intro n
    have hle : (p n).toOuterMeasure {a | δ < |f n a - c|} ≤ 1 := by
      have hp : (p n).toOuterMeasure {a | δ < |f n a - c|} ≤ (p n).toOuterMeasure Set.univ :=
        (p n).toOuterMeasure_mono (subset_univ _)
      have huniv : (p n).toOuterMeasure Set.univ = 1 :=
        (PMF.toOuterMeasure_apply_eq_one_iff (p n) Set.univ).2 (subset_univ _)
      exact hp.trans_eq huniv
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hto : Tendsto (fun n => ((p n).toOuterMeasure {a | δ < |f n a - c|}).toReal)
      atTop (𝓝 0) := by
    refine hreal.congr' ?_
    filter_upwards with n
    let : MeasurableSpace (A n) := ⊤
    change (p n).toMeasure.real {a | δ < |f n a - c|} =
      ((p n).toOuterMeasure {a | δ < |f n a - c|}).toReal
    rw [measureReal_def, (p n).toMeasure_apply_eq_toOuterMeasure_apply (MeasurableSet.of_discrete)]
  exact tendsto_zero_ennreal_of_toReal_tendsto_zero houter hto

private theorem criticalGaussianRawSquareLimit_eq_boundary (p : PMF ℕ) (α : ℝ) :
    criticalGaussianRawSquareLimit p α = α - 1 + boundarySquareCorrection p := by
  unfold criticalGaussianRawSquareLimit boundarySquareCorrection FiniteSecondMoment
  split_ifs <;> ring

private theorem eventually_endpointDeviation_neg (p : PMF ℕ) (x : ℕ → ℕ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (hlarge : Tendsto (fun n => endpointDeviation p x n / r n) atTop atBot) :
    ∀ᶠ n in atTop, endpointDeviation p x n < 0 := by
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hlt : ∀ᶠ n in atTop, endpointDeviation p x n / r n ≤ -1 :=
    (tendsto_atBot.mp hlarge) (-1)
  filter_upwards [hrpos, hlt] with n hnpos hnlt
  have hmul : endpointDeviation p x n / r n * r n ≤ -1 * r n :=
    mul_le_mul_of_nonneg_right hnlt hnpos.le
  rw [div_mul_cancel₀ _ hnpos.ne'] at hmul
  linarith


private theorem boundarySquareCorrection_eq_of_finite (p : PMF ℕ)
    (h : FiniteSecondMoment p) :
    boundarySquareCorrection p =
      mean (stepIntegerMeasure p) ^ 2 / variance (stepIntegerMeasure p) := by
  unfold boundarySquareCorrection
  exact ite_eq_left h

private theorem boundarySquareCorrection_eq_zero_of_not_finite (p : PMF ℕ)
    (h : ¬ FiniteSecondMoment p) : boundarySquareCorrection p = 0 := by
  unfold boundarySquareCorrection
  exact ite_eq_right h

private theorem stepMean_eq_mean_of_integrable (p : PMF ℕ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    stepMean p = mean (stepIntegerMeasure p) := by
  have hm1 := summable_first_of_integrable p hint
  simpa [stepIntegerMeasure] using stepMean_eq_randomWalkMean_of_summable p hm1

private theorem rowConvergesInProbability_mul_tendsto_one {A : ℕ → Type}
    (p : (n : ℕ) → PMF (A n)) {f : (n : ℕ) → A n → ℝ} {c : ℝ} {g : ℕ → ℝ}
    (hf : RowConvergesInProbability p f c)
    (hg : Tendsto g atTop (𝓝 1)) :
    RowConvergesInProbability p (fun n a => f n a * g n) c := by
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hf2 := hf (δ / 2) (half_pos hδ)
  rw [ENNReal.tendsto_nhds_zero] at hf2
  have hε' := hf2 ε hε
  let η := min (3 / 4 : ℝ) (δ / (16 * (|c| + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hg_ev : ∀ᶠ n in atTop, |g n - 1| < η := by
    have := hg.eventually (Metric.ball_mem_nhds (1 : ℝ) hη)
    filter_upwards [this] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  filter_upwards [hε', hg_ev] with n hn hgn
  refine ((p n).toOuterMeasure_mono ?_).trans hn
  intro a ha
  have ha' : δ < |f n a * g n - c| := by simpa using ha.1
  simp only [Set.mem_ofPred_eq]
  by_contra hnot
  push Not at hnot
  have hg_abs : |g n| < 7 / 4 := by
    have hlo := (abs_lt.mp hgn).1
    have hhi := (abs_lt.mp hgn).2
    have hηle : η ≤ 3 / 4 := min_le_left _ _
    rw [abs_lt]
    constructor <;> linarith
  have hηc : |c| * η ≤ δ / 16 := by
    have hηle : η ≤ δ / (16 * (|c| + 1)) := min_le_right _ _
    have hc0 : 0 ≤ |c| := abs_nonneg c
    have hden : 0 < 16 * (|c| + 1) := by positivity
    have hmul : |c| * η ≤ |c| * (δ / (16 * (|c| + 1))) :=
      mul_le_mul_of_nonneg_left hηle hc0
    have hle : |c| / (16 * (|c| + 1)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      nlinarith [abs_nonneg c]
    calc
      |c| * η ≤ |c| * (δ / (16 * (|c| + 1))) := hmul
      _ = δ * (|c| / (16 * (|c| + 1))) := by ring
      _ ≤ δ * (1 / 16) := mul_le_mul_of_nonneg_left hle hδ.le
      _ = δ / 16 := by ring
  have htri : |f n a * g n - c| ≤ |f n a - c| * |g n| + |c| * |g n - 1| := by
    have h1 : f n a * g n - c = (f n a - c) * g n + c * (g n - 1) := by ring
    rw [h1]
    calc
      |_ + _| ≤ |(f n a - c) * g n| + |c * (g n - 1)| := abs_add_le _ _
      _ = |f n a - c| * |g n| + |c| * |g n - 1| := by rw [abs_mul, abs_mul]
  have hbound : |f n a - c| * |g n| + |c| * |g n - 1| < δ := by
    have h1 : |f n a - c| * |g n| ≤ (δ / 2) * (7 / 4) :=
      mul_le_mul hnot hg_abs.le (abs_nonneg _) (by positivity)
    have h2 : |c| * |g n - 1| ≤ |c| * η :=
      mul_le_mul_of_nonneg_left hgn.le (abs_nonneg c)
    nlinarith
  linarith [ha']


/-! ### Theorem 2.4 -/

private theorem tendsto_atBot_div_of_div_tendsto_one {f g h : ℕ → ℝ}
    (hf : Tendsto (fun n => f n / g n) atTop atBot)
    (hratio : Tendsto (fun n => h n / g n) atTop (𝓝 1)) :
    Tendsto (fun n => f n / h n) atTop atBot := by
  rw [tendsto_atBot] at hf ⊢
  intro M
  have hlow : ∀ᶠ n in atTop, (1 / 2 : ℝ) < h n / g n :=
    hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hup : ∀ᶠ n in atTop, h n / g n ≤ 2 :=
    hratio.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hfM : ∀ᶠ n in atTop, f n / g n ≤ 2 * min M 0 := hf (2 * min M 0)
  filter_upwards [hlow, hup, hfM] with n h1 h2 h3
  have hg0 : g n ≠ 0 := by
    intro hg
    rw [hg, div_zero] at h1
    linarith
  have hh0 : h n ≠ 0 := by
    intro hh
    rw [hh, zero_div] at h1
    linarith
  have hpos : (0 : ℝ) < h n / g n := by linarith
  have hgh : (1 / 2 : ℝ) ≤ g n / h n := by
    have hinv : (h n / g n)⁻¹ = g n / h n := by
      field_simp [hg0, hh0]
    rw [← hinv]
    have := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hpos).mpr h2
    simpa [one_div] using this
  have hM' : 2 * min M 0 ≤ 0 := by
    have := min_le_right M 0
    nlinarith
  have heq : f n / h n = (f n / g n) * (g n / h n) := by
    field_simp [hg0, hh0]
  rw [heq]
  calc
    (f n / g n) * (g n / h n) ≤ (2 * min M 0) * (g n / h n) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    _ ≤ (2 * min M 0) * (1 / 2) :=
      mul_le_mul_of_nonpos_left hgh hM'
    _ = min M 0 := by ring
    _ ≤ M := min_le_left M 0

private theorem tendsto_deviation_div_norming_atBot (p : PMF ℕ) (x : ℕ → ℕ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hspan : HasSpan (stepIntegerMeasure p) 1) (hstable : StableStep p α L)
    (hr : StableNorming p α L r)
    (hlarge : Tendsto (fun n => endpointDeviation p x n / r n) atTop atBot) :
    Tendsto (fun n => endpointDeviation p x n / norming (stepIntegerMeasure p) α n) atTop atBot := by
  obtain ⟨hα1, hα2, hint, hmpos, hgf⟩ := hstable
  by_cases hfin : FiniteSecondMoment p
  · have hrfin : ∀ n, 0 < n → r n =
        Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure p) / 2) := by
      have h := hr.2
      simpa [hfin] using h
    have heq : (fun n => endpointDeviation p x n / norming (stepIntegerMeasure p) α n)
        =ᶠ[atTop] (fun n => endpointDeviation p x n / r n) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [norming_eq_sqrt_variance hfin α n, ← hrfin n hn]
    exact hlarge.congr' heq.symm
  · have hsq : α = 2 → ¬ FiniteSecondMoment p := fun _ => hfin
    have hrL : Asymptotics.IsEquivalent atTop (fun n => r n ^ α)
        (fun n => (n : ℝ) * L (r n)) := by
      have h := hr.2
      simpa [hfin] using h
    have hnat : stepIntegerMeasure p {z : ℤ | z < 0} = 0 := stepIntegerMeasure_lt_zero p
    have hratio : Tendsto (fun n => norming (stepIntegerMeasure p) α n / r n) atTop (𝓝 1) :=
      hgf.tendsto_norming_div hnat hα1 hsq hr.1 hrL
    exact tendsto_atBot_div_of_div_tendsto_one hlarge hratio

private theorem tendsto_deviation_div_nat_zero (p : PMF ℕ) (x : ℕ → ℕ)
    (hsub : Tendsto (fun n => (endpointDeviation p x n) / (max n 1 : ℕ)) atTop (𝓝 0)) :
    Tendsto (fun n => (endpointDeviation p x n) / (n : ℝ)) atTop (𝓝 0) := by
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [max_eq_left hn]

/-- Theorem 2.4, `thm:lls1`. Sublinear negative deviations larger than the stable norming
satisfy the uniform Gaussian local limit with variance scale `(α−1)|λₙ|/εₙ`. -/
theorem theorem_2_4_proof (p : PMF ℕ) (x : ℕ → ℕ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (hspan : HasSpan (stepIntegerMeasure p) 1) (hstable : StableStep p α L)
    (hr : StableNorming p α L r)
    (hlarge : Tendsto (fun n => endpointDeviation p x n / r n) atTop atBot)
    (hsub : Tendsto (fun n => (endpointDeviation p x n) / (max n 1 : ℕ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, MatchesBoundary (stepWeights p) 1 x ε ∧
      WalkGaussianLLT p x (fun n => 1 - ε n)
        (fun n => Real.sqrt ((α - 1) * |endpointDeviation p x n| / ε n)) := by
  classical
  have hstable' := hstable
  obtain ⟨hα1, hα2, hint, hmpos, hgf⟩ := hstable
  have hlP : ∀ᶠ n in atTop, endpointDeviation p x n < 0 := by
    have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.1.eventually_gt_atTop 0
    have hlt : ∀ᶠ n in atTop, endpointDeviation p x n / r n ≤ -1 :=
      (tendsto_atBot.mp hlarge) (-1)
    filter_upwards [hrpos, hlt] with n hnpos hnlt
    have hmul : endpointDeviation p x n / r n * r n ≤ -1 * r n :=
      mul_le_mul_of_nonneg_right hnlt hnpos.le
    rw [div_mul_cancel₀ _ hnpos.ne'] at hmul
    linarith
  have hrate_lt : ∀ᶠ n in atTop, endpointRate x n < mean (stepIntegerMeasure p) := by
    filter_upwards [hlP, eventually_ge_atTop (1 : ℕ)] with n hneg hn1
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast (Nat.zero_lt_of_lt (by omega : 0 < n))
    unfold endpointRate
    rw [max_eq_left hn1, div_lt_iff₀ hnpos]
    unfold endpointDeviation at hneg
    linarith
  have hratio_n : Tendsto (fun n : ℕ => (n : ℝ) / ((max n 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((max n 1 : ℕ) : ℝ) = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [max_eq_left hn]
      exact div_self (by exact_mod_cast (Nat.ne_of_gt hn))
    exact Tendsto.congr' (hev.mono fun n hn => hn.symm) tendsto_const_nhds
  have hrate : Tendsto (fun n => endpointRate x n) atTop (𝓝 (mean (stepIntegerMeasure p))) := by
    have hsum := hsub.add (hratio_n.mul_const (mean (stepIntegerMeasure p)))
    have hsum' : Tendsto (fun n => endpointDeviation p x n / (max n 1 : ℕ) +
        (n : ℝ) / (max n 1 : ℕ) * mean (stepIntegerMeasure p)) atTop
        (𝓝 (mean (stepIntegerMeasure p))) := by
      simpa using hsum
    refine Tendsto.congr' ?_ hsum'
    filter_upwards with n
    have hden : ((max n 1 : ℕ) : ℝ) ≠ 0 := by positivity
    unfold endpointRate endpointDeviation
    field_simp [hden]
    ring
  have hi_lt_M : (leastPositiveDegree (stepWeights p) : ℝ) < mean (stepIntegerMeasure p) :=
    leastPositiveDegree_lt_mean p hspan hint hmpos
  have hgood : ∀ᶠ n in atTop,
      (leastPositiveDegree (stepWeights p) : ℝ) < endpointRate x n ∧
        endpointRate x n < mean (stepIntegerMeasure p) :=
    (hrate.eventually (Ioi_mem_nhds hi_lt_M)).and hrate_lt
  let b : ℕ → ℝ := fun n =>
    if hn : (leastPositiveDegree (stepWeights p) : ℝ) < endpointRate x n ∧
        endpointRate x n < mean (stepIntegerMeasure p) then
      (exists_boundary_tilt_of_lt_mean p hspan hint hn.1 hn.2).choose
    else 1 / 2
  have hb_bounds : ∀ n : ℕ, 0 < b n ∧ b n < 1 := by
    intro n
    dsimp only [b]
    split_ifs with hn
    · obtain ⟨hq0, hq1, -⟩ :=
        (exists_boundary_tilt_of_lt_mean p hspan hint hn.1 hn.2).choose_spec
      exact ⟨hq0, hq1⟩
    · norm_num
  have hb_tilt : ∀ᶠ n in atTop, tiltMean (stepWeights p) (b n) = endpointRate x n := by
    filter_upwards [hgood] with n hn
    dsimp only [b]
    rw [dite_eq_left hn]
    exact (exists_boundary_tilt_of_lt_mean p hspan hint hn.1 hn.2).choose_spec.2.2
  have hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (p k).toReal) :=
    fun n => summable_tilt_of_lt_one p (hb_bounds n).1 (hb_bounds n).2
  let ε : ℕ → ℝ := fun n => 1 - b n
  have hε_ioo : ∀ n, ε n ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n
    have h := hb_bounds n
    constructor <;> dsimp only [ε] <;> linarith
  have hmatches : MatchesBoundary (stepWeights p) 1 x ε := by
    refine ⟨hε_ioo, ?_⟩
    filter_upwards [hb_tilt] with n hn
    have hb := hb_bounds n
    have hbeq : (1 : ℝ) * (1 - ε n) = b n := by
      dsimp only [ε]
      ring
    rw [hbeq]
    refine ⟨⟨hb.1, ?_⟩, hn⟩
    have hlt : ENNReal.ofReal (b n) < ENNReal.ofReal (1 : ℝ) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      exact hb.2
    rw [ENNReal.ofReal_one] at hlt
    exact lt_of_lt_of_le hlt (weightRadius_stepWeights_ge_one p)
  have hlr : Tendsto (fun n => endpointDeviation p x n / norming (stepIntegerMeasure p) α n)
      atTop atBot :=
    tendsto_deviation_div_norming_atBot p x α L r hspan hstable' hr hlarge
  have hln : Tendsto (fun n => (endpointDeviation p x n) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_deviation_div_nat_zero p x hsub
  have hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw p (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ) := by
    filter_upwards [hb_tilt, eventually_ge_atTop (1 : ℕ)] with n hbt hn1
    rw [stepMean_movingStepLaw_eq_tiltMean p b hθ (hb_bounds n).1, hbt]
    unfold endpointRate
    rw [max_eq_left hn1]
  have hx : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure p) + endpointDeviation p x n :=
    Eventually.of_forall fun n => by unfold endpointDeviation; ring
  have hb_event : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1 := Eventually.of_forall hb_bounds
  have hboundary := boundaryGaussianLLT p α L b (endpointDeviation p x) x hθ hgf hα1 hspan
    hlr hln hb_event hmatch hx
  have huntilt := uniformGaussianLLT_untilt p (fun n => Real.log (b n)) hθ
    (boundaryScale α (endpointDeviation p x) (fun n => 1 - b n)) x hboundary
  refine ⟨ε, hmatches, ?_⟩
  have hb_eq : (fun n => 1 - ε n) = b := by
    funext n
    dsimp only [ε]
    ring
  rw [hb_eq]
  constructor
  · filter_upwards [hlP] with n hneg
    have hε0 : 0 < ε n := (hε_ioo n).1
    have hα0 : 0 < α - 1 := sub_pos.mpr hα1
    have hrad : 0 < (α - 1) * |endpointDeviation p x n| / ε n :=
      div_pos (mul_pos hα0 (abs_pos.mpr hneg.ne)) hε0
    exact Real.sqrt_pos.mpr hrad
  · intro δ hδ
    filter_upwards [huntilt δ hδ] with n hn k hk
    have hb := hb_bounds n
    have hpow : b n ^ ((x n : ℤ) + k) =
        Real.exp (Real.log (b n) * ((x n : ℝ) + (k : ℝ))) := by
      rw [← Real.rpow_intCast (b n) ((x n : ℤ) + k), Real.rpow_def_of_pos hb.1]
      congr 1
      push_cast
      ring
    have htilt := tiltMass_eq_weightPGF_re p hb.1 hb.2
    have h := hn k hk
    rw [← hpow, htilt] at h
    simp only [boundaryScale] at h
    simpa [normalDensity, measureReal_def, Real.sqrt_mul] using h

/-! ### Proposition A.4 -/

/-- Proposition A.4, `prop:cte_nongenstable_lambda_moins_infini`. In the sublinear
large-negative-deviation regime, the square sum times `εₙ/|λₙ|` concentrates at
`α−1` plus the finite-variance correction. -/
theorem proposition_A_4_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (h : CompatibleBridges w x)
    (hspan : WeightSpanOne w) (hst : BoundaryStableStep bd.law α L)
    (hr : StableNorming bd.law α L r)
    (hlarge : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atBot)
    (hsub : Tendsto (fun n => (endpointDeviation bd.law x n) / (max n 1 : ℕ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, MatchesBoundary w ρ x ε ∧
      BridgeSquareLimit w x h (fun n => |endpointDeviation bd.law x n| / ε n)
        (α - 1 + boundarySquareCorrection bd.law) := by
  classical
  let μ := bd.law
  have hspanμ : HasSpan (stepIntegerMeasure μ) 1 :=
    hasSpan_of_weightSpanOne_normalizedTiltAt w ρ bd.radius_pos bd.mass_ne_zero bd.mass_ne_top hspan
  have hstμ : StableStep μ α L := hst.1
  have hstμ' := hstμ
  obtain ⟨hα1, hα2, hintμ, hmpos, hgfμ⟩ := hstμ
  obtain ⟨ε, hMBμ, _hLLTμ⟩ := theorem_2_4_proof μ x α L r hspanμ hstμ' hr hlarge hsub
  have hε_ioo : ∀ n, ε n ∈ Set.Ioo (0 : ℝ) 1 := hMBμ.1
  have hMBμ' := hMBμ.2
  have hMBw : MatchesBoundary w ρ x ε := by
    refine ⟨hε_ioo, ?_⟩
    filter_upwards [hMBμ'] with n hn
    have hb_mem : 1 - ε n ∈ Set.Ioo (0 : ℝ) 1 := by
      obtain ⟨hε0, hε1⟩ := hε_ioo n
      exact ⟨by linarith, by linarith⟩
    have hρpos : 0 < (ρ : ℝ) := bd.radius_pos
    refine ⟨?_, ?_⟩
    · refine ⟨mul_pos hρpos hb_mem.1, ?_⟩
      rw [bd.radius_eq]
      have hlt : (ρ : ℝ) * (1 - ε n) < (ρ : ℝ) * 1 :=
        mul_lt_mul_of_pos_left hb_mem.2 hρpos
      rw [mul_one] at hlt
      have hlt' : ENNReal.ofReal ((ρ : ℝ) * (1 - ε n)) < ENNReal.ofReal (ρ : ℝ) := by
        rw [ENNReal.ofReal_lt_ofReal_iff hρpos]
        exact hlt
      simpa using hlt'
    · have hμeq := hn.2
      have h1 : (1 : ℝ) * (1 - ε n) = 1 - ε n := by ring
      rw [h1] at hμeq
      rw [← tiltMean_normalizedTiltAt w ρ bd.radius_pos bd.mass_ne_zero bd.mass_ne_top (1 - ε n)]
      exact hμeq
  have hlamneg : ∀ᶠ n in atTop, endpointDeviation μ x n < 0 :=
    eventually_endpointDeviation_neg μ x hr.1 hlarge
  have hpos_s : ∀ᶠ n in atTop, 0 < |endpointDeviation μ x n| / ε n := by
    filter_upwards [hlamneg] with n hn
    exact div_pos (abs_pos.mpr hn.ne) (hε_ioo n).1
  have hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) := by
    intro n
    exact (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one bd.radius_pos
      bd.mass_ne_zero bd.mass_ne_top n (x n)).2 (h n)
  have hb_event : ∀ᶠ n in atTop, 0 < 1 - ε n ∧ 1 - ε n < 1 := by
    filter_upwards with n
    obtain ⟨hε0, hε1⟩ := hε_ioo n
    exact ⟨by linarith, by linarith⟩
  have hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (1 - ε n) * (k : ℝ)) * (μ k).toReal) := by
    intro n
    obtain ⟨hε0, hε1⟩ := hε_ioo n
    exact summable_tilt_of_lt_one μ (by linarith) (by linarith)
  have hlrμ : Tendsto (fun n => endpointDeviation μ x n / norming (stepIntegerMeasure μ) α n)
      atTop atBot :=
    tendsto_deviation_div_norming_atBot μ x α L r hspanμ hstμ' hr hlarge
  have hlnμ : Tendsto (fun n => (endpointDeviation μ x n) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_deviation_div_nat_zero μ x hsub
  have hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (1 - ε n)) hθ n) = (x n : ℝ) / (n : ℝ) := by
    filter_upwards [hMBμ', eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hbn : 0 < 1 - ε n := by
      obtain ⟨hε0, _⟩ := hε_ioo n
      linarith
    rw [stepMean_movingStepLaw_eq_tiltMean μ (fun n => 1 - ε n) hθ hbn]
    have hμeq := hn.2
    have h1 : (1 : ℝ) * (1 - ε n) = 1 - ε n := by ring
    rw [h1] at hμeq
    rw [hμeq]
    unfold endpointRate
    rw [max_eq_left hn1]
  have hx : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + endpointDeviation μ x n :=
    Eventually.of_forall fun n => by unfold endpointDeviation; ring
  have hconc := criticalGaussianSquaredIncrementSum_tendsto μ α L (fun n => 1 - ε n)
    (endpointDeviation μ x) x hθ hgfμ hα1 hspanμ hlrμ hlnμ hb_event hmatch hx hpos
  have hlaw : ∀ n, WeightedBridge.law w n (x n) (h n) =
      WeightedBridge.law (stepWeights μ) n (x n) (hpos n) := by
    intro n
    exact (weightedLaw_normalizedTilt w zero_lt_one bd.radius_pos bd.mass_ne_zero
      bd.mass_ne_top n (x n) (h n)).symm
  refine ⟨ε, hMBw, ?_⟩
  constructor
  · exact hpos_s
  · apply rowConvergesInProbability_of_toMeasure_real
    intro δ hδ
    have hconcδ := hconc δ hδ
    refine hconcδ.congr' ?_
    filter_upwards [hpos_s] with n hn
    rw [hlaw n]
    have hset : {a : WeightedBridge.Bridge n (x n) |
        δ < |bridgeSquares a /
          positiveRowScale (|endpointDeviation μ x n| / ε n) -
          (α - 1 + boundarySquareCorrection μ)|} =
        {a : WeightedBridge.Bridge n (x n) |
          δ < dist (((1 - (1 - ε n)) / |endpointDeviation μ x n|) *
            squaredIncrementSum a.val) (criticalGaussianRawSquareLimit μ α)} := by
      ext a
      simp only [Set.mem_ofPred_eq]
      rw [criticalGaussianRawSquareLimit_eq_boundary]
      have hεn : ε n ≠ 0 := (hε_ioo n).1.ne'
      have hlamn : |endpointDeviation μ x n| ≠ 0 := by
        intro hzero
        rw [hzero, zero_div] at hn
        exact lt_irrefl 0 hn
      have hsq : bridgeSquares a / positiveRowScale (|endpointDeviation μ x n| / ε n) =
          ((1 - (1 - ε n)) / |endpointDeviation μ x n|) * squaredIncrementSum a.val := by
        have hp : positiveRowScale (|endpointDeviation μ x n| / ε n) =
            |endpointDeviation μ x n| / ε n := by
          unfold positiveRowScale
          exact ite_eq_left hn
        rw [hp, show bridgeSquares a = squaredIncrementSum a.val from rfl,
          show (1 : ℝ) - (1 - ε n) = ε n by ring]
        field_simp [hεn, hlamn]
      rw [hsq]
      simp [Real.dist_eq]
    rw [hset]

/-! ### Proposition A.5 -/

/-- Proposition A.5, `prop:ctealpha2`. At Gaussian stable index and finite normalized
displacement, the square sum divided by `rₙ²` converges in probability to two plus
twice the finite-variance correction. -/
theorem proposition_A_5_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ) (h : CompatibleBridges w x)
    (hspan : WeightSpanOne w) (hst : BoundaryStableStep bd.law 2 L)
    (hr : StableNorming bd.law 2 L r)
    (hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop (𝓝 lam)) :
    BridgeSquareLimit w x h (fun n => r n ^ 2) (2 + 2 * boundarySquareCorrection bd.law) := by
  classical
  let μ := bd.law
  have hspanμ : HasSpan (stepIntegerMeasure μ) 1 :=
    hasSpan_of_weightSpanOne_normalizedTiltAt w ρ bd.radius_pos bd.mass_ne_zero bd.mass_ne_top hspan
  have hstμ : StableStep μ 2 L := hst.1
  have hstμ' := hstμ
  obtain ⟨hα1, hα2, hintμ, hmpos, hgfμ⟩ := hstμ
  have hmean : stepMean μ = mean (stepIntegerMeasure μ) :=
    stepMean_eq_mean_of_integrable μ hintμ
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.1.eventually_gt_atTop 0
  have hnat : stepIntegerMeasure μ {z : ℤ | z < 0} = 0 := stepIntegerMeasure_lt_zero μ
  have hpos_s : ∀ᶠ n in atTop, 0 < r n ^ 2 := by
    filter_upwards [hrpos] with n hn
    exact pow_pos hn 2
  refine ⟨hpos_s, ?_⟩
  by_cases hfin : FiniteSecondMoment μ
  · have hrfin : ∀ n, 0 < n → r n =
        Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure μ) / 2) := by
      have h' := hr.2
      have hfin' : FiniteSecondMoment bd.law := hfin
      rw [ite_eq_left hfin'] at h'
      simpa only [μ] using h'
    have hx : Tendsto (fun n => ((x n : ℝ) - (n : ℝ) * stepMean μ) /
        norming (stepIntegerMeasure μ) 2 n) atTop (𝓝 lam) := by
      refine hdev.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hmean, norming_eq_sqrt_variance hfin 2 n, ← hrfin n hn]
      unfold endpointDeviation
      rfl
    have hconc := criticalDriftWeightedSquaredIncrementSum_tendsto_of_integrable_sq w ρ
      bd.radius_pos bd.mass_ne_zero bd.mass_ne_top hfin hspanμ x hx h
    apply rowConvergesInProbability_of_toMeasure_real
    intro δ hδ
    have hconcδ := hconc δ hδ
    refine hconcδ.congr' ?_
    filter_upwards [hrpos, eventually_gt_atTop (0 : ℕ)] with n hnpos hn1
    have hset : {a : WeightedBridge.Bridge n (x n) |
        δ < dist ((∑ i, (a.val i : ℝ) ^ 2) /
          (norming (stepIntegerMeasure μ) 2 n) ^ 2)
          (2 + 2 * stepMean μ ^ 2 / variance (stepIntegerMeasure μ))} =
        {a : WeightedBridge.Bridge n (x n) |
          δ < |bridgeSquares a / positiveRowScale (r n ^ 2) -
            (2 + 2 * boundarySquareCorrection μ)|} := by
      ext a
      simp only [Set.mem_ofPred_eq, Real.dist_eq]
      have hpr : positiveRowScale (r n ^ 2) = r n ^ 2 := by
        unfold positiveRowScale
        exact ite_eq_left (pow_pos hnpos 2)
      rw [hpr, norming_eq_sqrt_variance hfin 2 n, ← hrfin n hn1]
      rw [show bridgeSquares a = ∑ i, (a.val i : ℝ) ^ 2 from rfl]
      rw [show 2 + 2 * stepMean μ ^ 2 / variance (stepIntegerMeasure μ) =
          2 + 2 * boundarySquareCorrection μ by
        rw [boundarySquareCorrection_eq_of_finite μ hfin, hmean]
        ring]
    dsimp only [μ, BoundaryStep.law] at hset ⊢
    rw [hset]
  · have hrL : Asymptotics.IsEquivalent atTop (fun n => r n ^ (2 : ℝ))
        (fun n => (n : ℝ) * L (r n)) := by
      have h' := hr.2
      have hfin' : ¬ FiniteSecondMoment bd.law := hfin
      rw [ite_eq_right hfin'] at h'
      simpa only [μ] using h'
    have hratio : Tendsto (fun n => norming (stepIntegerMeasure μ) 2 n / r n) atTop (𝓝 1) :=
      hgfμ.tendsto_norming_div hnat hα1 (fun _ => hfin) hr.1 hrL
    have hx : Tendsto (fun n => ((x n : ℝ) - (n : ℝ) * stepMean μ) /
        norming (stepIntegerMeasure μ) 2 n) atTop (𝓝 lam) := by
      have hx0 : Tendsto (fun n => ((x n : ℝ) - (n : ℝ) * stepMean μ) / r n)
          atTop (𝓝 lam) := by
        refine hdev.congr' ?_
        filter_upwards with n
        unfold endpointDeviation
        rw [hmean]
      have hxB0 := hx0.div hratio one_ne_zero
      have hxB : Tendsto (fun n => (((x n : ℝ) - (n : ℝ) * stepMean μ) / r n) /
          (norming (stepIntegerMeasure μ) 2 n / r n)) atTop (𝓝 lam) := by
        simpa only [Pi.div_def, div_one] using hxB0
      refine Tendsto.congr' ?_ hxB
      filter_upwards [hrpos, hratio.eventually (Ioi_mem_nhds zero_lt_one)] with n hrp hrt
      have hnormpos : 0 < norming (stepIntegerMeasure μ) 2 n := by
        have hmul := mul_pos hrt hrp
        rwa [div_mul_cancel₀ _ hrp.ne'] at hmul
      field_simp [hrp.ne', hnormpos.ne']
    have hatt : IsStableAttracted (stepIntegerMeasure μ) 2 (mean (stepIntegerMeasure μ)) r :=
      hgfμ.isStableAttracted hnat hα1 (fun _ => hfin) hr.1 hrL
    obtain ⟨hK, hKinf⟩ := BGW.StableTrees.Attraction.DomainCriterion.truncSecondMoment_slowlyVarying_unbounded hatt hintμ hfin
    have hconc := criticalDriftWeightedSquaredIncrementSum_tendsto_of_slowlyVarying w ρ
      bd.radius_pos bd.mass_ne_zero bd.mass_ne_top hintμ hK hKinf hspanμ x hx h
    have hrow_norm : RowConvergesInProbability
        (fun n => WeightedBridge.law w n (x n) (h n))
        (fun n a => bridgeSquares a / (norming (stepIntegerMeasure μ) 2 n) ^ 2) 2 := by
      apply rowConvergesInProbability_of_toMeasure_real
      intro δ hδ
      have hconcδ := hconc δ hδ
      refine hconcδ.congr' ?_
      filter_upwards with n
      have hset : {a : WeightedBridge.Bridge n (x n) |
          δ < dist ((∑ i, (a.val i : ℝ) ^ 2) /
            (norming (stepIntegerMeasure μ) 2 n) ^ 2) 2} =
          {a : WeightedBridge.Bridge n (x n) |
            δ < |bridgeSquares a / (norming (stepIntegerMeasure μ) 2 n) ^ 2 - 2|} := by
        ext a
        simp only [Set.mem_ofPred_eq, Real.dist_eq]
        rw [show bridgeSquares a = ∑ i, (a.val i : ℝ) ^ 2 from rfl]
      dsimp only [μ, BoundaryStep.law] at hset ⊢
      rw [hset]
    have hg : Tendsto (fun n => (norming (stepIntegerMeasure μ) 2 n / r n) ^ 2)
        atTop (𝓝 1) := by
      simpa using hratio.pow 2
    have hrow_mul := rowConvergesInProbability_mul_tendsto_one
      (fun n => WeightedBridge.law w n (x n) (h n)) hrow_norm hg
    have hbc : 2 + 2 * boundarySquareCorrection μ = 2 := by
      rw [boundarySquareCorrection_eq_zero_of_not_finite μ hfin]
      ring
    rw [hbc]
    intro δ hδ
    have hrowδ := hrow_mul δ hδ
    refine hrowδ.congr' ?_
    filter_upwards [hrpos, hratio.eventually (Ioi_mem_nhds zero_lt_one)] with n hrp hrt
    have hnormpos : 0 < norming (stepIntegerMeasure μ) 2 n := by
      have hmul := mul_pos hrt hrp
      rwa [div_mul_cancel₀ _ hrp.ne'] at hmul
    have hpr : positiveRowScale (r n ^ 2) = r n ^ 2 := by
      unfold positiveRowScale
      exact ite_eq_left (pow_pos hrp 2)
    have hset : {a : WeightedBridge.Bridge n (x n) |
        δ < |(bridgeSquares a / (norming (stepIntegerMeasure μ) 2 n) ^ 2) *
          (norming (stepIntegerMeasure μ) 2 n / r n) ^ 2 - 2|} =
        {a : WeightedBridge.Bridge n (x n) |
          δ < |bridgeSquares a / positiveRowScale (r n ^ 2) - 2|} := by
      ext a
      simp only [Set.mem_ofPred_eq]
      rw [hpr]
      have hkey : bridgeSquares a / r n ^ 2 =
          (bridgeSquares a / (norming (stepIntegerMeasure μ) 2 n) ^ 2) *
            (norming (stepIntegerMeasure μ) 2 n / r n) ^ 2 := by
        field_simp [hrp.ne', hnormpos.ne']
      rw [hkey]
    dsimp only [μ, BoundaryStep.law] at hset ⊢
    rw [hset]

end BiconditionedTreesMaps
