module

public import BiconditionedTreesMaps.Defs.WalksBase
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSourceNorming
public import BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundary
public import Mathlib.Analysis.Normed.Group.Tannery
public import BGW.MetricMeasure.WeakPerturbation

/-! Boundary bridge transports for Theorem 3.3 (i) and Theorem 3.3 (ii). -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod BGW.StableTrees.Attraction
open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

namespace BoundaryBridges

private theorem ae_stepIntegerMeasure {p : PMF ℕ} {P : ℤ → Prop}
    (h : ∀ k : ℕ, p k ≠ 0 → P k) : ∀ᵐ z ∂(stepIntegerMeasure p), P z := by
  rw [stepIntegerMeasure, ae_map_iff (measurable_of_countable _).aemeasurable
    (MeasurableSet.of_discrete)]
  rw [ae_iff_of_countable]
  intro k hk
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)] at hk
  exact h k hk

private theorem boundaryLaw_ne_zero {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {k : ℕ} (hk : 0 < w k) : bd.law k ≠ 0 := by
  rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
    WeightedBridge.normalizedStepLaw_apply]
  apply ENNReal.div_ne_zero.mpr
  refine ⟨?_, bd.mass_ne_top⟩
  rw [ENNReal.coe_ne_zero]
  unfold WeightedBridge.tilt
  exact mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero k bd.radius_pos.ne')) hk.ne'

private theorem boundary_mass_toReal {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (_bd : BoundaryStep w ρ) :
    (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ)).toReal =
      ∑' k : ℕ, (w k : ℝ) * (ρ : ℝ) ^ k := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    simp only [WeightedBridge.tilt, ENNReal.coe_toReal, NNReal.coe_mul,
      NNReal.coe_pow, NNReal.coe_one]
    ring
  · exact fun k => ENNReal.coe_ne_top

private theorem boundary_atom_toReal {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (k : ℕ) :
    (bd.law k).toReal = (w k : ℝ) * (ρ : ℝ) ^ k /
      (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ)).toReal := by
  rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
    WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div, ENNReal.coe_toReal]
  simp only [WeightedBridge.tilt, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one]
  ring

private theorem boundary_mass_pos {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) :
    0 < (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ)).toReal :=
  ENNReal.toReal_pos bd.mass_ne_zero bd.mass_ne_top

private theorem boundary_summable_zero {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) : Summable (fun k : ℕ => (w k : ℝ) * (ρ : ℝ) ^ k) := by
  have hs : Summable (WeightedBridge.tilt w 1 ρ) := by
    apply ENNReal.tsum_coe_ne_top_iff_summable.mp
    exact bd.mass_ne_top
  have hsR := NNReal.summable_coe.mpr hs
  simpa only [WeightedBridge.tilt, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one,
    one_mul, mul_comm ((ρ : ℝ) ^ _)] using hsR

private theorem boundary_hasSpan {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (hspan : WeightSpanOne w) :
    HasSpan (stepIntegerMeasure bd.law) 1 := by
  refine ⟨one_pos, ⟨0, by simp⟩, ?_⟩
  intro d hd
  obtain ⟨a, ha⟩ := hd
  apply hspan d a
  intro k hk
  rw [stepIntegerMeasure, ae_map_iff (measurable_of_countable _).aemeasurable
    (MeasurableSet.of_discrete), ae_iff_of_countable] at ha
  apply ha k
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  exact boundaryLaw_ne_zero bd hk

private theorem stepIntegerMeasure_natural (p : PMF ℕ) :
    stepIntegerMeasure p {z : ℤ | z < 0} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.of_discrete)]
  have he : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
    ext k
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    omega
  rw [he, measure_empty]

private theorem summable_firstMoment {p : PMF ℕ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    Summable (fun k : ℕ => (k : ℝ) * (p k).toReal) := by
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop)
    (measurable_of_countable _).aemeasurable] at hint
  rw [← Measure.sum_smul_dirac p.toMeasure] at hint
  have hs := hint.summable_of_dirac
  simpa only [Function.comp_apply, id_eq, Int.cast_natCast, Real.norm_natCast, mul_comm,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hs

private theorem boundary_summable_one {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law)) :
    Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * (ρ : ℝ) ^ k) := by
  have hs := (summable_firstMoment hint).mul_left
    (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ)).toReal
  apply hs.congr
  intro k
  rw [boundary_atom_toReal]
  have hm := (boundary_mass_pos bd).ne'
  field_simp

private theorem stepMean_eq_mean {p : PMF ℕ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    stepMean p = mean (stepIntegerMeasure p) :=
  stepMean_eq_randomWalkMean_of_summable p (summable_firstMoment hint)


private theorem interior_summable {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    {q : ℝ} (hq : q ∈ Ioo 0 (ρ : ℝ)) :
    Summable (fun k : ℕ => (w k : ℝ) * q ^ k) ∧
      Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * q ^ k) := by
  constructor
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hq.1.le k)) _
      (boundary_summable_zero bd)
    intro k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1.le hq.2.le k)
      (NNReal.coe_nonneg _)
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _))
        (pow_nonneg hq.1.le k)) _
      (boundary_summable_one bd hint)
    intro k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1.le hq.2.le k)
      (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _))

private theorem boundary_support {w : ℕ → ℝ≥0}
    (hspan : WeightSpanOne w) : ∃ k : ℕ, w k ≠ 0 := by
  by_contra hn
  push Not at hn
  have hd := hspan 2 0 (fun k hk => by simp [hn k] at hk)
  omega

private theorem boundary_exists_above_least {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (_bd : BoundaryStep w ρ) (hspan : WeightSpanOne w) :
    ∃ j : ℕ, w j ≠ 0 ∧ leastPositiveDegree w < j := by
  have hw := boundary_support hspan
  have hi : w (leastPositiveDegree w) ≠ 0 := Nat.sInf_mem hw
  by_contra hn
  push Not at hn
  have heq (k : ℕ) (hk : w k ≠ 0) : k = leastPositiveDegree w :=
    le_antisymm (hn k hk) (Nat.sInf_le hk)
  have hd := hspan 2 (leastPositiveDegree w : ℤ) (fun k hk => by
    rw [heq k hk.ne']
    simp)
  omega

private theorem leastPositiveDegree_lt_boundary_tiltMean {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (hspan : WeightSpanOne w)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law)) :
    (leastPositiveDegree w : ℝ) < tiltMean w ρ := by
  obtain ⟨j, hj, hij⟩ := boundary_exists_above_least bd hspan
  have hzero := boundary_summable_zero bd
  have hone := boundary_summable_one bd hint
  let f : ℕ → ℝ := fun k => (leastPositiveDegree w : ℝ) * (w k : ℝ) * (ρ : ℝ) ^ k
  let g : ℕ → ℝ := fun k => (k : ℝ) * (w k : ℝ) * (ρ : ℝ) ^ k
  have hf : Summable f := by
    apply (hzero.mul_left (leastPositiveDegree w : ℝ)).congr
    intro k
    simp only [f]
    ring
  have hfg : f ≤ g := by
    intro k
    by_cases hk : w k = 0
    · simp [f, g, hk]
    · have hik : leastPositiveDegree w ≤ k := Nat.sInf_le hk
      dsimp [f, g]
      gcongr
  have hjlt : f j < g j := by
    dsimp [f, g]
    have hwj : (0 : ℝ) < w j := by exact_mod_cast (pos_iff_ne_zero.mpr hj)
    have hρ : (0 : ℝ) < ρ := by exact_mod_cast bd.radius_pos
    gcongr
  have hlt : (∑' k, f k) < ∑' k, g k :=
    Summable.tsum_lt_tsum hfg hjlt hf hone
  have hden : 0 < ∑' k : ℕ, (w k : ℝ) * (ρ : ℝ) ^ k := by
    rw [← boundary_mass_toReal bd]
    exact boundary_mass_pos bd
  rw [tiltMean]
  apply (lt_div_iff₀ hden).2
  calc
    (leastPositiveDegree w : ℝ) * (∑' k : ℕ, (w k : ℝ) * (ρ : ℝ) ^ k) =
        ∑' k : ℕ, f k := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp [f]
      ring
    _ < ∑' k : ℕ, g k := hlt

private theorem tendsto_tiltMean_boundary {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law)) :
    Tendsto (tiltMean w) (𝓝[<] (ρ : ℝ)) (𝓝 (tiltMean w ρ)) := by
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast bd.radius_pos
  have hpos : ∀ᶠ q : ℝ in 𝓝[<] (ρ : ℝ), 0 < q :=
    (eventually_gt_nhds hρ).filter_mono nhdsWithin_le_nhds
  have hnum : Tendsto (fun q : ℝ => ∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k)
      (𝓝[<] (ρ : ℝ)) (𝓝 (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * (ρ : ℝ) ^ k)) := by
    apply tendsto_tsum_of_dominated_convergence (boundary_summable_one bd hint)
    · intro k
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous (fun q : ℝ =>
        (k : ℝ) * (w k : ℝ) * q ^ k)).continuousAt.tendsto
    · filter_upwards [self_mem_nhdsWithin, hpos] with q hq hq0
      intro k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact hq.le
  have hden : Tendsto (fun q : ℝ => ∑' k : ℕ, (w k : ℝ) * q ^ k)
      (𝓝[<] (ρ : ℝ)) (𝓝 (∑' k : ℕ, (w k : ℝ) * (ρ : ℝ) ^ k)) := by
    apply tendsto_tsum_of_dominated_convergence (boundary_summable_zero bd)
    · intro k
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous (fun q : ℝ =>
        (w k : ℝ) * q ^ k)).continuousAt.tendsto
    · filter_upwards [self_mem_nhdsWithin, hpos] with q hq hq0
      intro k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact hq.le
  apply hnum.div hden
  rw [← boundary_mass_toReal bd]
  exact (boundary_mass_pos bd).ne'

private theorem endpointDeviation_div_nat {p : PMF ℕ} {x : ℕ → ℕ}
    (hsub : Tendsto (fun n => endpointDeviation p x n / (max n 1 : ℕ)) atTop (𝓝 0)) :
    Tendsto (fun n => endpointDeviation p x n / (n : ℝ)) atTop (𝓝 0) := by
  apply hsub.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [max_eq_left (show 1 ≤ n from hn)]

private theorem endpointRate_tendsto_mean {p : PMF ℕ} {x : ℕ → ℕ}
    (hsub : Tendsto (fun n => endpointDeviation p x n / (max n 1 : ℕ)) atTop (𝓝 0)) :
    Tendsto (endpointRate x) atTop (𝓝 (mean (stepIntegerMeasure p))) := by
  have hln := endpointDeviation_div_nat hsub
  have hlim := (tendsto_const_nhds (x := mean (stepIntegerMeasure p))).add hln
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [endpointRate, endpointDeviation, max_eq_left (show 1 ≤ n from hn)]
  field_simp
  ring

private theorem exists_boundary_matchingTilt {w : ℕ → ℝ≥0} {x : ℕ → ℕ} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (hspan : WeightSpanOne w)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hlarge : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atBot)
    (hsub : Tendsto (fun n => endpointDeviation bd.law x n / (max n 1 : ℕ)) atTop (𝓝 0)) :
    ∃ q : ℕ → ℝ, (∀ n, q n ∈ Ioo 0 (ρ : ℝ)) ∧
      ∀ᶠ n in atTop, tiltMean w (q n) = endpointRate x n := by
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast bd.radius_pos
  have hrate := endpointRate_tendsto_mean hsub
  have hmean : stepMean bd.law = mean (stepIntegerMeasure bd.law) :=
    stepMean_eq_mean hint
  have hmb : tiltMean w ρ = mean (stepIntegerMeasure bd.law) := by
    rw [← hmean]
    exact (stepMean_normalizedTiltStepLaw w zero_lt_one bd.mass_ne_zero bd.mass_ne_top).symm
  have hi : (leastPositiveDegree w : ℝ) < mean (stepIntegerMeasure bd.law) := by
    rw [← hmb]
    exact leastPositiveDegree_lt_boundary_tiltMean bd hspan hint
  let good (n : ℕ) := (leastPositiveDegree w : ℝ) < endpointRate x n ∧
    endpointRate x n < mean (stepIntegerMeasure bd.law)
  have hgood : ∀ᶠ n in atTop, good n := by
    have hlower : ∀ᶠ n in atTop, (leastPositiveDegree w : ℝ) < endpointRate x n :=
      hrate.eventually (lt_mem_nhds hi)
    have hneg : ∀ᶠ n in atTop, endpointDeviation bd.law x n < 0 := by
      filter_upwards [hlarge.eventually (eventually_lt_atBot 0),
        hr.eventually_gt_atTop 0] with n hn hrn
      rcases div_neg_iff.mp hn with hc | hc
      · exact (not_lt_of_ge hrn.le hc.2).elim
      · exact hc.1
    filter_upwards [hlower, hneg, eventually_gt_atTop 0] with n hn hneg hn0
    refine ⟨hn, ?_⟩
    have hnat : (0 : ℝ) < n := by exact_mod_cast hn0
    have heq : endpointRate x n = mean (stepIntegerMeasure bd.law) +
        endpointDeviation bd.law x n / (n : ℝ) := by
      simp only [endpointRate, endpointDeviation, max_eq_left (show 1 ≤ n from hn0)]
      field_simp
      ring
    rw [heq]
    have := div_neg_of_neg_of_pos hneg hnat
    linarith
  have hpos : ∀ᶠ q : ℝ in 𝓝[<] (ρ : ℝ), 0 < q :=
    (eventually_gt_nhds hρ).filter_mono nhdsWithin_le_nhds
  have hup (n : ℕ) (hn : good n) :
      ∃ q₁ : ℝ, q₁ ∈ Ioo 0 (ρ : ℝ) ∧ endpointRate x n < tiltMean w q₁ := by
    have hm : endpointRate x n < tiltMean w ρ := by
      rw [hmb]
      exact hn.2
    have hev := (tendsto_tiltMean_boundary bd hint).eventually (lt_mem_nhds hm)
    have hev' : ∀ᶠ q : ℝ in 𝓝[<] (ρ : ℝ),
        q ∈ Ioo 0 (ρ : ℝ) ∧ endpointRate x n < tiltMean w q := by
      filter_upwards [self_mem_nhdsWithin, hpos, hev] with q hq hq0 hmean
      exact ⟨⟨hq0, hq⟩, hmean⟩
    exact hev'.exists
  have pick (n : ℕ) (hn : good n) :
      ∃ q : ℝ, 0 < q ∧ q < (ρ : ℝ) ∧ tiltMean w q = endpointRate x n := by
    obtain ⟨q₁, hq₁, hmean⟩ := hup n hn
    exact exists_tilt_mean w (ρ : ℝ) (boundary_support hspan)
      (fun q hq => interior_summable bd hint hq) hq₁ hn.1 hmean
  let q : ℕ → ℝ := fun n => if hn : good n then (pick n hn).choose else (ρ : ℝ) / 2
  have hq (n : ℕ) : q n ∈ Ioo 0 (ρ : ℝ) := by
    unfold q
    split
    · rename_i hn
      exact ⟨(pick n hn).choose_spec.1, (pick n hn).choose_spec.2.1⟩
    · exact ⟨half_pos hρ, by linarith⟩
  refine ⟨q, hq, ?_⟩
  filter_upwards [hgood] with n hn
  simp only [q, hn, ↓reduceDIte]
  exact (pick n hn).choose_spec.2.2

private theorem stepMean_logTilt (p : PMF ℕ) {q : ℝ} (hq : 0 < q)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log q * (k : ℝ)) * (p k).toReal)) :
    stepMean (tiltedStepLaw p (Real.log q) hθ) = tiltMean (stepWeights p) q := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw, tiltMass, tiltMean]
  simp only [stepWeights, ENNReal.coe_toNNReal_eq_toReal, pow_one]
  have hexp (k : ℕ) : Real.exp (Real.log q * (k : ℝ)) = q ^ k := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hq]
  simp only [hexp]
  congr 1 <;> (apply tsum_congr; intro k; ring)

private theorem tiltMean_boundary_stepWeights {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (b : ℝ) :
    tiltMean (stepWeights bd.law) b = tiltMean w ((ρ : ℝ) * b) := by
  let M := (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ)).toReal
  have hM : M ≠ 0 := (boundary_mass_pos bd).ne'
  have hnum : (∑' k : ℕ, (k : ℝ) * (stepWeights bd.law k : ℝ) * b ^ k) =
      (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * ((ρ : ℝ) * b) ^ k) / M := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro k
    simp only [stepWeights, ENNReal.coe_toNNReal_eq_toReal, boundary_atom_toReal, M]
    rw [mul_pow]
    field_simp
  have hden : (∑' k : ℕ, (stepWeights bd.law k : ℝ) * b ^ k) =
      (∑' k : ℕ, (w k : ℝ) * ((ρ : ℝ) * b) ^ k) / M := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro k
    simp only [stepWeights, ENNReal.coe_toNNReal_eq_toReal, boundary_atom_toReal, M]
    rw [mul_pow]
    field_simp
  rw [tiltMean, tiltMean, hnum, hden]
  field_simp

private theorem stableNorming_norming_div {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : StableStep bd.law α L) (hr : StableNorming bd.law α L r)
    (_hspan : HasSpan (stepIntegerMeasure bd.law) 1) :
    Tendsto (fun n => norming (stepIntegerMeasure bd.law) α n / r n) atTop (𝓝 1) := by
  obtain ⟨hα, hα2, hint, hm, hgf⟩ := hst
  let _ : IsProbabilityMeasure (stepIntegerMeasure bd.law) := by
    unfold stepIntegerMeasure
    infer_instance
  by_cases hsq : FiniteSecondMoment bd.law
  · have hαeq : α = 2 :=
      hgf.eq_two_of_integrable_sq (stepIntegerMeasure_natural bd.law) hsq
    subst α
    have hrSpec := hr.2
    simp only [hsq, ↓reduceIte] at hrSpec
    have hvarnn : 0 ≤ variance (stepIntegerMeasure bd.law) :=
      integral_nonneg fun z => sq_nonneg ((z : ℝ) - mean (stepIntegerMeasure bd.law))
    have hvar : 0 < variance (stepIntegerMeasure bd.law) := by
      by_contra hn
      have hv0 : variance (stepIntegerMeasure bd.law) = 0 :=
        le_antisymm (le_of_not_gt hn) hvarnn
      have hev : ∀ᶠ n : ℕ in atTop, False := by
        filter_upwards [hr.1.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hrn hn
        rw [hrSpec n hn, hv0] at hrn
        simp at hrn
      obtain ⟨-, hf⟩ := hev.exists
      exact hf
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norming_eq_sqrt_variance hsq, hrSpec n hn]
    have hnat : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_self (Real.sqrt_pos.2 (by positivity)).ne').symm
  · have hrSpec := hr.2
    simp only [hsq, ↓reduceIte] at hrSpec
    have hsq' : α = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2)
        (stepIntegerMeasure bd.law) := by
      intro _ hs
      exact hsq hs
    exact hgf.tendsto_norming_div (stepIntegerMeasure_natural bd.law) hα hsq' hr.1 hrSpec

private theorem tendsto_atBot_div_of_ratio {lam r N : ℕ → ℝ}
    (hlarge : Tendsto (fun n => lam n / r n) atTop atBot)
    (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun n => N n / r n) atTop (𝓝 1)) :
    Tendsto (fun n => lam n / N n) atTop atBot := by
  have hinv : Tendsto (fun n => r n / N n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hratio.inv₀ one_ne_zero
  have hprod : Tendsto (fun n => (lam n / r n) * (r n / N n)) atTop atBot := by
    apply tendsto_atBot_mono' atTop _
      (hlarge.atBot_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hlarge.eventually (eventually_lt_atBot 0),
      hinv.eventually_const_lt (by norm_num : (2⁻¹ : ℝ) < 1)] with n hn hc
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_left hc.le hn.le
  apply hprod.congr'
  filter_upwards [hratio.eventually_ne one_ne_zero, hr.eventually_gt_atTop 0] with n hn hrn
  have hN : N n ≠ 0 := by
    intro hN
    apply hn
    simp [hN]
  field_simp

private theorem summable_logTilt_of_mem_Ioo {p : PMF ℕ} {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (p k).toReal) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Real.exp_nonneg _) (ENNReal.toReal_nonneg)) _
    (summable_geometric_of_lt_one hb.1.le hb.2)
  intro k
  have hexp : Real.exp (Real.log b * (k : ℝ)) = b ^ k := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hb.1]
  rw [hexp]
  have hp : (p k).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one k)
  calc
    b ^ k * (p k).toReal ≤ b ^ k * 1 := mul_le_mul_of_nonneg_left hp (pow_nonneg hb.1.le k)
    _ = b ^ k := mul_one _

private theorem weightedMovingBridgeLaw_scale_congr {w : ℕ → ℝ≥0} {x : ℕ → ℕ}
    {r s : ℕ → ℝ} {n : ℕ} (hrs : r n = s n)
    (hn : 0 < WeightedBridge.normalizer w n (x n)) :
    weightedMovingBridgeLaw w x r n hn = weightedMovingBridgeLaw w x s n hn := by
  simp only [weightedMovingBridgeLaw, hrs]
  rfl

private theorem bridgePathLimit_of_weighted {w : ℕ → ℝ≥0} {x : ℕ → ℕ}
    {h : CompatibleBridges w x} {r : ℕ → ℝ} {lim : ProbabilityMeasure (D 1 ℝ)}
    (hr : Tendsto r atTop atTop)
    (hlim : Tendsto (fun n => weightedMovingBridgeLaw w x r n (h n)) atTop (𝓝 lim)) :
    BridgePathLimit w x h r lim := by
  refine ⟨hr.eventually_gt_atTop 0, ?_⟩
  apply hlim.congr'
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  exact weightedMovingBridgeLaw_scale_congr (by simp [positiveRowScale, hn]) (h n)

private theorem bridgeSquareLimit_of_ratio {w : ℕ → ℝ≥0} {x : ℕ → ℕ}
    {h : CompatibleBridges w x} {B r : ℕ → ℝ} {c : ℝ}
    (hr : Tendsto r atTop atTop) (hratio : Tendsto (fun n => B n / r n) atTop (𝓝 1))
    (hB : ∀ᶠ n in atTop, B n ≠ 0)
    (hlim : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure
        {p | δ < dist (squaredIncrementSum p.val / B n ^ 2) c}).toReal) atTop (𝓝 0)) :
    BridgeSquareLimit w x h (fun n => r n ^ 2) c := by
  refine ⟨(hr.eventually_gt_atTop 0).mono fun n hn => pow_pos hn 2, ?_⟩
  intro δ hδ
  rw [← ENNReal.tendsto_toReal_zero_iff (fun n => by
    let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
    exact ne_top_of_le_ne_top (measure_ne_top _ _)
      ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure_apply_le_toMeasure_apply _))]
  let η : ℝ := δ / (2 * (|c| + δ))
  have hη : 0 < η := div_pos hδ (by positivity)
  have hratio2 : Tendsto (fun n => (B n / r n) ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using hratio.pow 2
  have hclose : ∀ᶠ n in atTop, dist ((B n / r n) ^ 2) 1 < η :=
    hratio2.eventually (Metric.ball_mem_nhds 1 hη)
  apply squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg) _
    (hlim (δ / 2) (half_pos hδ))
  filter_upwards [hclose, hB, hr.eventually_gt_atTop 0] with n htn hBn hrn
  apply ENNReal.toReal_mono (by
    let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
    exact ne_top_of_le_ne_top (measure_ne_top _ _)
      ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure_apply_le_toMeasure_apply _))
  apply measure_mono
  intro a ha
  simp only [mem_ofPred_eq, bridgeSquares, positiveRowScale, pow_pos hrn, ↓reduceIte] at ha ⊢
  by_contra hgood
  have hAc : dist (squaredIncrementSum a.val / B n ^ 2) c ≤ δ / 2 := le_of_not_gt hgood
  let A : ℝ := squaredIncrementSum a.val / B n ^ 2
  let T : ℝ := (B n / r n) ^ 2
  have hYT : squaredIncrementSum a.val / r n ^ 2 = A * T := by
    dsimp [A, T]
    field_simp
  have hfactor : dist (A * T) A = |A| * dist T 1 := by
    simp only [Real.dist_eq]
    rw [show A * T - A = A * (T - 1) by ring, abs_mul]
  have hAbs : |A| ≤ |c| + δ / 2 := by
    calc
      |A| = dist A 0 := by simp
      _ ≤ dist A c + dist c 0 := dist_triangle _ _ _
      _ ≤ δ / 2 + |c| := by
        apply add_le_add hAc
        simp
      _ = |c| + δ / 2 := by ring
  have hprod : |A| * dist T 1 < (|c| + δ / 2) * η := by
    calc
      |A| * dist T 1 ≤ (|c| + δ / 2) * dist T 1 :=
        mul_le_mul_of_nonneg_right hAbs dist_nonneg
      _ < (|c| + δ / 2) * η :=
        mul_lt_mul_of_pos_left (by simpa only [A, T] using htn) (by positivity)
  have hηbound : (|c| + δ / 2) * η < δ / 2 := by
    have hC : 0 < |c| + δ := by positivity
    calc
      (|c| + δ / 2) * η = ((|c| + δ / 2) * (δ / 2)) / (|c| + δ) := by
        dsimp [η]
        field_simp
      _ < δ / 2 := by
        apply (div_lt_iff₀ hC).2
        nlinarith [abs_nonneg c]
  have : dist (squaredIncrementSum a.val / r n ^ 2) c < δ := by
    calc
      dist (squaredIncrementSum a.val / r n ^ 2) c ≤
          dist (squaredIncrementSum a.val / r n ^ 2) A + dist A c := dist_triangle _ _ _
      _ = |A| * dist T 1 + dist A c := by rw [hYT, hfactor]
      _ < (|c| + δ / 2) * η + δ / 2 := add_lt_add_of_lt_of_le hprod hAc
      _ < δ := by linarith
  exact (not_lt_of_ge this.le ha).elim

private theorem bridgeSquareLawLimit_pure_of_squareLimit {w : ℕ → ℝ≥0} {x : ℕ → ℕ}
    {h : CompatibleBridges w x} {s : ℕ → ℝ} {c : ℝ}
    (hs : BridgeSquareLimit w x h s c) :
    BridgeSquareLawLimit w x h s (pmfProbability (PMF.pure c)) := by
  rcases hs with ⟨hspos, hprob⟩
  refine ⟨hspos, ?_⟩
  let boundaryBridgesMeasurableSpace : (n : ℕ) →
      MeasurableSpace (WeightedBridge.Bridge n (x n)) := fun _ => ⊤
  let _ : (n : ℕ) → MeasurableSpace (WeightedBridge.Bridge n (x n)) :=
    boundaryBridgesMeasurableSpace
  let μ : (n : ℕ) → ProbabilityMeasure (WeightedBridge.Bridge n (x n)) :=
    fun n => pmfProbability (WeightedBridge.law w n (x n) (h n))
  let F : (n : ℕ) → WeightedBridge.Bridge n (x n) → ℝ :=
    fun n a => bridgeSquares a / positiveRowScale (s n)
  let G : (n : ℕ) → WeightedBridge.Bridge n (x n) → ℝ := fun _ _ => c
  have herr : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      (μ n : Measure (WeightedBridge.Bridge n (x n))).real
        {a | δ < dist (F n a) (G n a)}) atTop (𝓝 0) := by
    intro δ hδ
    have hp := (ENNReal.tendsto_toReal_zero_iff (fun n => by
      let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
      exact ne_top_of_le_ne_top (measure_ne_top _ _)
        ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure_apply_le_toMeasure_apply _))).mpr
      (hprob δ hδ)
    change Tendsto (fun n => ((WeightedBridge.law w n (x n) (h n)).toMeasure
      {a | δ < |bridgeSquares a / positiveRowScale (s n) - c|}).toReal) atTop (𝓝 0)
    simpa only [PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.to_countable _).measurableSet] using hp
  have hlim : Tendsto (fun n => (μ n).map (G n)) atTop
      (𝓝 (pmfProbability (PMF.pure c))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    apply ProbabilityMeasure.toMeasure_injective
    change (PMF.pure c).toMeasure = Measure.map (G n) (μ n : Measure _)
    rw [PMF.toMeasure_pure]
    dsimp [G, μ, pmfProbability]
    rw [Measure.map_const]
    simp
  have hout := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability μ
    (F := F) (G := G) (fun _ => measurable_from_top) (fun _ => measurable_from_top) herr hlim
  apply hout.congr'
  filter_upwards with n
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact PMF.toMeasure_map _ _ measurable_from_top

private noncomputable def driftPathEquiv (c : ℝ) : D 1 ℝ ≃ᵐ D 1 ℝ where
  toFun := driftPath c
  invFun := driftPath (-c)
  left_inv f := by
    ext t
    simp only [driftPath_apply]
    ring
  right_inv f := by
    ext t
    simp only [driftPath_apply]
    ring
  measurable_toFun := measurable_driftPath c
  measurable_invFun := measurable_driftPath (-c)

private theorem summable_pathJump_sq_ae_centered {α lam : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw α lam : Measure (D 1 ℝ)),
      Summable (fun t : unitInterval => pathJump f t ^ 2) := by
  let e := driftPathEquiv lam
  have h := summable_pathJump_sq_ae_stableBridgeAtLaw hα lam
  have he : ∀ᵐ f : D 1 ℝ ∂(BGW.StableTrees.stableBridgeAtLaw α lam : Measure (D 1 ℝ)),
      Summable (fun t : unitInterval => pathJump (e f) t ^ 2) := by
    filter_upwards [h] with f hf
    change Summable (fun t : unitInterval => pathJump (driftPath lam f) t ^ 2)
    simpa only [pathJump_driftPath] using hf
  have hm : ∀ᶠ f : D 1 ℝ in Filter.map e (ae (BGW.StableTrees.stableBridgeAtLaw α lam : Measure (D 1 ℝ))),
      Summable (fun t : unitInterval => pathJump f t ^ 2) :=
    Filter.eventually_map.2 he
  rw [e.map_ae] at hm
  exact hm

private theorem bridgeSquareLawLimit_of_weighted {w : ℕ → ℝ≥0} {x : ℕ → ℕ}
    {h : CompatibleBridges w x} {r : ℕ → ℝ} {lim : ProbabilityMeasure ℝ}
    (hr : Tendsto r atTop atTop)
    (hlim : Tendsto (fun n => weightedSquaredIncrementSumLaw w x r n (h n)) atTop (𝓝 lim)) :
    BridgeSquareLawLimit w x h (fun n => r n ^ 2) lim := by
  refine ⟨(hr.eventually_gt_atTop 0).mono fun n hn => pow_pos hn 2, ?_⟩
  apply hlim.congr'
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  simp only [weightedSquaredIncrementSumLaw, pmfProbability,
    ← PMF.toMeasure_map _ _ measurable_from_top]
  apply Measure.map_congr
  exact ae_of_all _ fun a => by
    simp only [bridgeSquares, squaredIncrementSum, positiveRowScale, pow_pos hn, ↓reduceIte]

end BoundaryBridges

open BoundaryBridges

/-- Theorem 3.3 (i), path statement. -/
private theorem theorem_3_3_i_path_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0)
    (bd : BoundaryStep w ρ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (h : CompatibleBridges w x) (_hspan : WeightSpanOne w)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop (𝓝 lam)) :
    BridgePathLimit w x h r (centeredStableBridgeLaw α lam) := by
  obtain ⟨hα, hα2, hint, hm, hgf⟩ := _hst.1
  let _ : IsProbabilityMeasure (stepIntegerMeasure bd.law) := by
    unfold stepIntegerMeasure
    infer_instance
  have hspan := boundary_hasSpan bd _hspan
  have hmean : stepMean bd.law = mean (stepIntegerMeasure bd.law) :=
    stepMean_eq_mean hint
  have hdev : Tendsto (fun n => ((x n : ℝ) - n * stepMean bd.law) / r n)
      atTop (𝓝 lam) := by
    simpa only [endpointDeviation, ← hmean] using _hdev
  have hqRadius : (ρ : ℝ≥0∞) =
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).radius :=
    bd.radius_eq.symm
  by_cases hsq : FiniteSecondMoment bd.law
  · have hαeq : α = 2 :=
      hgf.eq_two_of_integrable_sq (stepIntegerMeasure_natural bd.law) hsq
    subst α
    let R : ℕ → ℝ := fun n => Real.sqrt
      ((n : ℝ) * variance (stepIntegerMeasure bd.law) / 2)
    have hrSpec := _hr.2
    simp only [hsq, ↓reduceIte] at hrSpec
    have hrR : ∀ᶠ n in atTop, r n = R n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact hrSpec n hn
    have hdevR : Tendsto (fun n => ((x n : ℝ) - n * stepMean bd.law) / R n)
        atTop (𝓝 lam) := by
      apply hdev.congr'
      filter_upwards [hrR] with n hn
      rw [hn]
    have hout := criticalDriftWeightedBridge_tendsto_sqrt_variance w ρ bd.radius_pos
      bd.mass_ne_zero bd.mass_ne_top hqRadius hsq hspan x hdevR h
    apply bridgePathLimit_of_weighted _hr.1
    change Tendsto (fun n => weightedMovingBridgeLaw w x R n (h n)) atTop
      (𝓝 (centeredStableBridgeLaw 2 lam)) at hout
    apply hout.congr'
    filter_upwards [hrR] with n hn
    exact weightedMovingBridgeLaw_scale_congr hn.symm (h n)
  · have hrSpec := _hr.2
    simp only [hsq, ↓reduceIte] at hrSpec
    have hrL : (fun n => r n ^ α) ~[atTop] (fun n => (n : ℝ) * L (r n)) := hrSpec
    have hsq' : α = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2)
        (stepIntegerMeasure bd.law) := by
      intro _ hs
      exact hsq hs
    exact bridgePathLimit_of_weighted _hr.1
      (criticalDriftWeightedBridge_tendsto_of_isGeneratingFunctionStable w ρ bd.radius_pos
        bd.mass_ne_zero bd.mass_ne_top hqRadius hα hgf hsq' hspan _hr.1 hrL x hdev h)

/-- Theorem 3.3 (i). -/
theorem theorem_3_3_i_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0)
    (bd : BoundaryStep w ρ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (h : CompatibleBridges w x) (_hspan : WeightSpanOne w)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop (𝓝 lam)) :
    BridgePathLimit w x h r (centeredStableBridgeLaw α lam) ∧
      if α = 2 then
        BridgeSquareLawLimit w x h (fun n => r n ^ 2)
          (pmfProbability (PMF.pure (2 + 2 * boundarySquareCorrection bd.law)))
      else
        (∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw α lam : Measure (D 1 ℝ)),
          Summable (fun t : unitInterval => pathJump f t ^ 2)) ∧
        BridgeSquareLawLimit w x h (fun n => r n ^ 2)
          ((centeredStableBridgeLaw α lam).map jumpSquareSum) := by
  refine ⟨theorem_3_3_i_path_proof w x ρ bd α L r lam h _hspan _hst _hr _hdev, ?_⟩
  obtain ⟨hα, hα2, hint, hm, hgf⟩ := _hst.1
  let _ : IsProbabilityMeasure (stepIntegerMeasure bd.law) := by
    unfold stepIntegerMeasure
    infer_instance
  have hspan := boundary_hasSpan bd _hspan
  have hmean : stepMean bd.law = mean (stepIntegerMeasure bd.law) := stepMean_eq_mean hint
  have hdev : Tendsto (fun n => ((x n : ℝ) - n * stepMean bd.law) / r n)
      atTop (𝓝 lam) := by
    simpa only [endpointDeviation, ← hmean] using _hdev
  have hratio := stableNorming_norming_div bd _hst.1 _hr hspan
  have hN : ∀ᶠ n in atTop, norming (stepIntegerMeasure bd.law) α n ≠ 0 := by
    filter_upwards [hratio.eventually_ne one_ne_zero, _hr.1.eventually_gt_atTop 0] with n hn hrn
    intro hzero
    apply hn
    simp [hzero]
  have hdevN : Tendsto (fun n => ((x n : ℝ) - n * stepMean bd.law) /
      norming (stepIntegerMeasure bd.law) α n) atTop (𝓝 lam) := by
    have hlim := hdev.div hratio one_ne_zero
    simp only [div_one] at hlim
    apply hlim.congr'
    filter_upwards [hN, _hr.1.eventually_gt_atTop 0] with n hn hrn
    simp only [Pi.div_apply]
    field_simp [hn, hrn.ne']
  by_cases hαeq : α = 2
  · subst α
    simp only [↓reduceIte]
    by_cases hsq : FiniteSecondMoment bd.law
    · change Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure bd.law) at hsq
      have hcorr : boundarySquareCorrection bd.law =
          mean (stepIntegerMeasure bd.law) ^ 2 / variance (stepIntegerMeasure bd.law) := by
        simp [boundarySquareCorrection, FiniteSecondMoment, hsq]
      have hlib := criticalDriftWeightedSquaredIncrementSum_tendsto_of_integrable_sq
        w ρ bd.radius_pos bd.mass_ne_zero bd.mass_ne_top hsq hspan x hdevN h
      have hlim : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
          ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure
            {p | δ < dist (squaredIncrementSum p.val /
              norming (stepIntegerMeasure bd.law) 2 n ^ 2)
              (2 + 2 * boundarySquareCorrection bd.law)}).toReal) atTop (𝓝 0) := by
        intro δ hδ
        have hl := hlib δ hδ
        have hl' : Tendsto (fun n =>
            let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
            (WeightedBridge.law w n (x n) (h n)).toMeasure.real
              {p | δ < dist (squaredIncrementSum p.val /
                norming (stepIntegerMeasure bd.law) 2 n ^ 2)
                (2 + 2 * boundarySquareCorrection bd.law)}) atTop (𝓝 0) := by
          rw [hcorr]
          have hc : 2 + 2 * (mean (stepIntegerMeasure bd.law) ^ 2 /
              variance (stepIntegerMeasure bd.law)) =
              2 + 2 * stepMean bd.law ^ 2 / variance (stepIntegerMeasure bd.law) := by
            rw [hmean]
            ring
          rw [hc]
          simpa only [BoundaryStep.law, squaredIncrementSum] using hl
        apply hl'.congr'
        filter_upwards with n
        simp only [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
          (Set.to_countable _).measurableSet]
      exact bridgeSquareLawLimit_pure_of_squareLimit
        (bridgeSquareLimit_of_ratio _hr.1 hratio hN hlim)
    · change ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure bd.law) at hsq
      have hcorr : boundarySquareCorrection bd.law = 0 := by
        simp [boundarySquareCorrection, FiniteSecondMoment, hsq]
      have hsqI : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure bd.law) := hsq
      change ¬ FiniteSecondMoment bd.law at hsq
      have hrSpec := _hr.2
      simp only [hsq, ↓reduceIte] at hrSpec
      have hsq' : (2 : ℝ) = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2)
          (stepIntegerMeasure bd.law) := fun _ => hsqI
      have hatt := hgf.isStableAttracted (stepIntegerMeasure_natural bd.law) hα hsq' _hr.1 hrSpec
      obtain ⟨hK, hKinf⟩ :=
        DomainCriterion.truncSecondMoment_slowlyVarying_unbounded hatt hint hsqI
      have hlib := criticalDriftWeightedSquaredIncrementSum_tendsto_of_slowlyVarying
        w ρ bd.radius_pos bd.mass_ne_zero bd.mass_ne_top hint hK hKinf hspan x hdevN h
      have hlim : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
          ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure
            {p | δ < dist (squaredIncrementSum p.val /
              norming (stepIntegerMeasure bd.law) 2 n ^ 2)
              (2 + 2 * boundarySquareCorrection bd.law)}).toReal) atTop (𝓝 0) := by
        intro δ hδ
        have hl := hlib δ hδ
        have hl' : Tendsto (fun n =>
            let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
            (WeightedBridge.law w n (x n) (h n)).toMeasure.real
              {p | δ < dist (squaredIncrementSum p.val /
                norming (stepIntegerMeasure bd.law) 2 n ^ 2)
                (2 + 2 * boundarySquareCorrection bd.law)}) atTop (𝓝 0) := by
          rw [hcorr]
          simpa only [BoundaryStep.law, squaredIncrementSum, mul_zero, add_zero] using hl
        apply hl'.congr'
        filter_upwards with n
        simp only [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
          (Set.to_countable _).measurableSet]
      exact bridgeSquareLawLimit_pure_of_squareLimit
        (bridgeSquareLimit_of_ratio _hr.1 hratio hN hlim)
  · have hsq : ¬ FiniteSecondMoment bd.law := by
      intro hs
      exact hαeq (hgf.eq_two_of_integrable_sq (stepIntegerMeasure_natural bd.law) hs)
    have hαlt : 1 < α ∧ α < 2 := ⟨hα, lt_of_le_of_ne hα2 hαeq⟩
    have hrSpec := _hr.2
    simp only [hsq, ↓reduceIte] at hrSpec
    simp only [hαeq, ↓reduceIte]
    refine ⟨summable_pathJump_sq_ae_centered hαlt, ?_⟩
    have hout := criticalDriftWeightedSquaredIncrementSum_tendsto_of_isGeneratingFunctionStable
      w ρ bd.radius_pos bd.mass_ne_zero bd.mass_ne_top
      (by simpa only [weightRadius] using bd.radius_eq.symm)
      hαlt hgf hspan _hr.1 hrSpec x hdev h
    exact bridgeSquareLawLimit_of_weighted _hr.1 hout

/-- Theorem 3.3 (ii). -/
theorem theorem_3_3_ii_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0)
    (bd : BoundaryStep w ρ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (h : CompatibleBridges w x) (_hspan : WeightSpanOne w)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hlarge : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atBot)
    (_hsub : Tendsto (fun n => (endpointDeviation bd.law x n) / (max n 1 : ℕ))
      atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, MatchesBoundary w ρ x ε ∧
      BridgePathLimit w x h
        (fun n => Real.sqrt ((α - 1) * |endpointDeviation bd.law x n| / ε n))
        (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => |endpointDeviation bd.law x n| / ε n)
        (α - 1 + boundarySquareCorrection bd.law) := by
  obtain ⟨hα, hα2, hint, hm, hgf⟩ := _hst.1
  have hspan := boundary_hasSpan bd _hspan
  obtain ⟨q, hq, hqmean⟩ := exists_boundary_matchingTilt bd _hspan hint _hr.1 _hlarge _hsub
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast bd.radius_pos
  let b : ℕ → ℝ := fun n => q n / (ρ : ℝ)
  let ε : ℕ → ℝ := fun n => 1 - b n
  have hb (n : ℕ) : b n ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨div_pos (hq n).1 hρ, (div_lt_one hρ).2 (hq n).2⟩
  have hε (n : ℕ) : ε n ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨sub_pos.2 (hb n).2, sub_lt_self _ (hb n).1⟩
  have hqb (n : ℕ) : (ρ : ℝ) * b n = q n := by
    dsimp [b]
    field_simp
  have hmatchBoundary : MatchesBoundary w ρ x ε := by
    refine ⟨hε, ?_⟩
    filter_upwards [hqmean] with n hn
    refine ⟨?_, ?_⟩
    · have hqr : (ρ : ℝ) * (1 - ε n) = q n := by
        simp only [ε, sub_sub_cancel, hqb]
      rw [hqr]
      refine ⟨(hq n).1, ?_⟩
      rw [bd.radius_eq, ENNReal.ofReal_lt_coe_iff (hq n).1.le]
      exact (hq n).2
    · rw [show (ρ : ℝ) * (1 - ε n) = q n by simp only [ε, sub_sub_cancel, hqb]]
      exact hn
  have hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (bd.law k).toReal) :=
    fun n => summable_logTilt_of_mem_Ioo (hb n)
  have hpos' : ∀ n, 0 < WeightedBridge.normalizer (stepWeights bd.law) n (x n) :=
    fun n => (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
      w zero_lt_one bd.radius_pos bd.mass_ne_zero bd.mass_ne_top n (x n)).2 (h n)
  have hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw bd.law (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ) := by
    filter_upwards [hqmean, eventually_gt_atTop 0] with n hn hpos
    change stepMean (tiltedStepLaw bd.law (Real.log (b n)) (hθ n)) = _
    rw [stepMean_logTilt bd.law (hb n).1, tiltMean_boundary_stepWeights, hqb, hn]
    simp only [endpointRate, max_eq_left (show 1 ≤ n from hpos)]
  have hdev : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure bd.law) + endpointDeviation bd.law x n := by
    filter_upwards with n
    simp only [endpointDeviation]
    ring
  have hratio := stableNorming_norming_div bd _hst.1 _hr hspan
  have hlr := tendsto_atBot_div_of_ratio _hlarge _hr.1 hratio
  have hln := endpointDeviation_div_nat _hsub
  have hgauss := criticalGaussianBridge_tendsto bd.law α L b
    (fun n => endpointDeviation bd.law x n) x hθ hgf hα hspan hlr hln
    (Eventually.of_forall hb) hmatch hdev hpos'
  let S : ℕ → ℝ := fun n => Real.sqrt
    ((α - 1) * |endpointDeviation bd.law x n| / ε n)
  have hweighted : Tendsto (fun n => weightedMovingBridgeLaw w x S n (h n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
    apply hgauss.congr'
    filter_upwards with n
    exact movingBridgeLaw_normalizedTiltAt w ρ bd.radius_pos bd.mass_ne_zero bd.mass_ne_top
      x S n (h n)
  have hdevneg : ∀ᶠ n in atTop, endpointDeviation bd.law x n < 0 := by
    filter_upwards [_hlarge.eventually (eventually_lt_atBot 0),
      _hr.1.eventually_gt_atTop 0] with n hn hrn
    rcases div_neg_iff.mp hn with hc | hc
    · exact (not_lt_of_ge hrn.le hc.2).elim
    · exact hc.1
  have hS : ∀ᶠ n in atTop, 0 < S n := by
    filter_upwards [hdevneg] with n hn
    apply Real.sqrt_pos.2
    exact div_pos (mul_pos (sub_pos.2 hα) (abs_pos.2 hn.ne)) (hε n).1
  have hpath : BridgePathLimit w x h S (BGW.ContinuumTrees.BrownianD.bridgeD 1) := by
    refine ⟨hS, ?_⟩
    apply hweighted.congr'
    filter_upwards [hS] with n hn
    exact weightedMovingBridgeLaw_scale_congr (by
      change S n = if 0 < S n then S n else 1
      simp only [hn, ↓reduceIte]) (h n)
  have hscale : ∀ᶠ n in atTop, 0 < |endpointDeviation bd.law x n| / ε n := by
    filter_upwards [hdevneg] with n hn
    exact div_pos (abs_pos.2 hn.ne) (hε n).1
  refine ⟨ε, hmatchBoundary, hpath, hscale, ?_⟩
  intro δ hδ
  have hlim := criticalGaussianSquaredIncrementSum_tendsto bd.law α L b
    (fun n => endpointDeviation bd.law x n) x hθ hgf hα hspan hlr hln
    (Eventually.of_forall hb) hmatch hdev hpos' δ hδ
  rw [← ENNReal.tendsto_toReal_zero_iff (fun n => by
    let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
    exact ne_top_of_le_ne_top (measure_ne_top _ _)
      ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure_apply_le_toMeasure_apply _))]
  apply hlim.congr'
  filter_upwards [hdevneg, hscale] with n hn hsn
  have hlaw : WeightedBridge.law (stepWeights bd.law) n (x n) (hpos' n) =
      WeightedBridge.law w n (x n) (h n) :=
    weightedLaw_normalizedTilt w zero_lt_one bd.radius_pos bd.mass_ne_zero bd.mass_ne_top
      n (x n) (h n)
  simp only [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (Set.to_countable _).measurableSet]
  rw [hlaw]
  have hε0 : ε n = 1 - b n := rfl
  have hstat (a : WeightedBridge.Bridge n (x n)) :
      bridgeSquares a / positiveRowScale (|endpointDeviation bd.law x n| / ε n) =
        (1 - b n) / |endpointDeviation bd.law x n| * squaredIncrementSum a.val := by
    simp only [bridgeSquares, squaredIncrementSum, positiveRowScale, hsn, ↓reduceIte]
    rw [hε0]
    field_simp [abs_ne_zero.2 hn.ne, (hε n).1.ne']
  simp only [hstat, Real.dist_eq, criticalGaussianRawSquareLimit, boundarySquareCorrection,
    FiniteSecondMoment]
  rfl

end BiconditionedTreesMaps
