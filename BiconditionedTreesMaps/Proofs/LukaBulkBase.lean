module

public import BiconditionedTreesMaps.Proofs.BulkBridge

/-! A compatible full-length endpoint sequence at an interior bulk mean. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaBulk

open BulkLLT

private noncomputable def baseInteriorWeights (w : ℕ → ℝ≥0) (b : ℝ) (hb : 0 < b) : ℕ → ℝ≥0 :=
  WeightedBridge.tilt w 1 ⟨b, hb.le⟩

private lemma baseInteriorWeights_real (w : ℕ → ℝ≥0) (b : ℝ) (hb : 0 < b) (k : ℕ) :
    (baseInteriorWeights w b hb k : ℝ) = (w k : ℝ) * b ^ k := by
  let q : ℝ≥0 := ⟨b, hb.le⟩
  change (((1 : ℝ≥0) * q ^ k * w k : ℝ≥0) : ℝ) = _
  simp only [NNReal.coe_mul, one_mul, q]
  exact mul_comm _ _

private lemma baseInteriorWeights_mass_ne_top {w : ℕ → ℝ≥0} {b : ℝ}
    (hb : InteriorTilt w b) :
    WeightedBridge.stepTotalMass (baseInteriorWeights w b hb.1) ≠ ⊤ := by
  apply ENNReal.tsum_coe_ne_top_iff_summable.mpr
  apply NNReal.summable_coe.mp
  simpa only [baseInteriorWeights_real] using summable_weight_pow w hb.1 hb.2

private lemma baseInteriorWeights_mass_ne_zero {w : ℕ → ℝ≥0} {b : ℝ}
    (hb : InteriorTilt w b) (hw : ∃ k, 0 < w k) :
    WeightedBridge.stepTotalMass (baseInteriorWeights w b hb.1) ≠ 0 := by
  obtain ⟨k, hk⟩ := hw
  intro h
  have he : baseInteriorWeights w b hb.1 k = 0 :=
    ENNReal.coe_eq_zero.mp (ENNReal.tsum_eq_zero.mp h k)
  have heR : (baseInteriorWeights w b hb.1 k : ℝ) = 0 := by rw [he, NNReal.coe_zero]
  rw [baseInteriorWeights_real] at heR
  exact (mul_pos (NNReal.coe_pos.mpr hk) (pow_pos hb.1 _)).ne' heR

private noncomputable def baseLaw (w : ℕ → ℝ≥0) {b : ℝ} (hb : InteriorTilt w b)
    (hw : ∃ k, 0 < w k) : PMF ℕ :=
  WeightedBridge.normalizedStepLaw (baseInteriorWeights w b hb.1)
    (baseInteriorWeights_mass_ne_zero hb hw) (baseInteriorWeights_mass_ne_top hb)

private lemma baseLaw_real {w : ℕ → ℝ≥0} {b : ℝ} (hb : InteriorTilt w b)
    (hw : ∃ k, 0 < w k) (k : ℕ) :
    (baseLaw w hb hw k).toReal = (w k : ℝ) * b ^ k / (weightPGF w b).re := by
  rw [baseLaw, WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div, weightPGF_re_eq_tsum]
  unfold WeightedBridge.stepTotalMass
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top)]
  simp only [ENNReal.coe_toReal, baseInteriorWeights_real]

private lemma baseLaw_span {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) (hw : ∃ k, 0 < w k) :
    HasSpan (stepIntegerMeasure (baseLaw w hb hw)) 1 := by
  apply (weightSpanOne_iff_hasSpan _).2
  intro d a hd
  apply hs d a
  intro k hk
  apply hd k
  have hp : 0 < (weightPGF w b).re := weightPGF_re_pos w hb.1 hb.2 hw
  intro h
  have hz := baseLaw_real hb hw k
  rw [h, ENNReal.toReal_zero] at hz
  exact (div_pos (mul_pos (NNReal.coe_pos.mpr hk) (pow_pos hb.1 _)) hp).ne' hz.symm

private lemma baseLaw_zero {w : ℕ → ℝ≥0} {b : ℝ} (hb : InteriorTilt w b)
    (hw : ∃ k, 0 < w k) (h0 : 0 < w 0) : baseLaw w hb hw 0 ≠ 0 := by
  have hp : 0 < (weightPGF w b).re := weightPGF_re_pos w hb.1 hb.2 hw
  intro h
  have hz := baseLaw_real hb hw 0
  rw [h, ENNReal.toReal_zero] at hz
  exact (div_pos (by simpa using NNReal.coe_pos.mpr h0) hp).ne' hz.symm

private lemma baseLaw_exp {w : ℕ → ℝ≥0} {b : ℝ} (hb : InteriorTilt w b)
    (hw : ∃ k, 0 < w k) : ∃ η, HasExponentialMomentNeighborhood (baseLaw w hb hw) η := by
  obtain ⟨b', hbb', hb'ρ⟩ := exists_between_lt_weightRadius w hb.1 hb.2
  have hb' : 0 < b' := hb.1.trans hbb'
  let η := Real.log (b' / b)
  have hη : 0 < η := Real.log_pos (by rw [lt_div_iff₀ hb.1, one_mul]; exact hbb')
  refine ⟨η, hη, ?_⟩
  intro θ hθ
  have hp : 0 < (weightPGF w b).re := weightPGF_re_pos w hb.1 hb.2 hw
  have hs := (summable_weight_pow w hb' hb'ρ).mul_right ((weightPGF w b).re)⁻¹
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_nonneg _)
    ENNReal.toReal_nonneg) (fun k => ?_) hs
  rw [baseLaw_real hb hw]
  have he : Real.exp (θ * (k : ℝ)) ≤ Real.exp (η * (k : ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hθ.2 (Nat.cast_nonneg k)
  calc
    Real.exp (θ * (k : ℝ)) * ((w k : ℝ) * b ^ k / (weightPGF w b).re) ≤
        Real.exp (η * (k : ℝ)) * ((w k : ℝ) * b ^ k / (weightPGF w b).re) := by
      exact mul_le_mul_of_nonneg_right he (div_nonneg
        (mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hb.1.le _)) hp.le)
    _ = (w k : ℝ) * b' ^ k * (weightPGF w b).re⁻¹ := by
      dsimp only [η]
      rw [mul_comm η (k : ℝ), Real.exp_nat_mul, Real.exp_log (div_pos hb' hb.1)]
      have hid : (b' / b) ^ k * b ^ k = b' ^ k := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hb.1.ne')]
      calc
        (b' / b) ^ k * ((w k : ℝ) * b ^ k / (weightPGF w b).re) =
            (w k : ℝ) * ((b' / b) ^ k * b ^ k) / (weightPGF w b).re := by ring
        _ = _ := by rw [hid]; ring

private lemma pi_sumEvent_eq_sumMeasureZ (ν : PMF ℕ) (n m : ℕ) :
    (Measure.pi (fun _ : Fin n => ν.toMeasure)) (WeightedBridge.sumEvent n m) =
      sumMeasureZ ν n {(m : ℤ)} := by
  have hp : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  change _ = intWalk (stepIntegerMeasure ν) n {(m : ℤ)}
  rw [← map_sum_pi_eq_intWalk]
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ))
      (Measure.pi (fun _ : Fin n => ν.toMeasure)) =
      Measure.pi (fun _ : Fin n => stepIntegerMeasure ν) :=
    Measure.pi_map_pi (fun _ => (measurable_of_countable _).aemeasurable)
  rw [← hpi, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext u
  simp only [WeightedBridge.sumEvent, mem_ofPred_eq, mem_preimage, Function.comp_apply,
    mem_singleton_iff, ← Nat.cast_sum, Nat.cast_inj]

private lemma pi_sumEvent_eq_normalizer (ν : PMF ℕ) (n m : ℕ) :
    (Measure.pi (fun _ : Fin n => ν.toMeasure)) (WeightedBridge.sumEvent n m) =
      (WeightedBridge.normalizer (stepWeights ν) n m : ℝ≥0∞) := by
  have hcoe (i : ℕ) : (stepWeights ν i : ℝ≥0∞) = ν i := ENNReal.coe_toNNReal (ν.apply_ne_top i)
  have hmass : WeightedBridge.stepTotalMass (stepWeights ν) = 1 := by
    simp only [WeightedBridge.stepTotalMass, hcoe, ν.tsum_coe]
  have h0 : WeightedBridge.stepTotalMass (stepWeights ν) ≠ 0 := by simp [hmass]
  have ht : WeightedBridge.stepTotalMass (stepWeights ν) ≠ ⊤ := by simp [hmass]
  have hν : WeightedBridge.normalizedStepLaw (stepWeights ν) h0 ht = ν := by
    ext i
    simp [hcoe, hmass]
  simpa [WeightedBridge.iidStepMeasure, hν, hmass] using
    WeightedBridge.iidStepMeasure_sumEvent (stepWeights ν) h0 ht n m

private lemma base_zeroTiltSummable (ν : PMF ℕ) :
    Summable (fun k : ℕ => Real.exp ((0 : ℝ) * (k : ℝ)) * (ν k).toReal) := by
  have h := ENNReal.summable_toReal (f := fun k => ν k) (by simp)
  apply h.congr
  intro k
  simp only [zero_mul, Real.exp_zero, one_mul]

private lemma base_integrable_integer_sq (p : PMF ℕ) {η : ℝ}
    (he : HasExponentialMomentNeighborhood p η) :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure p) := by
  obtain ⟨hη, h⟩ := he
  have h := h η ⟨by linarith, le_rfl⟩
  have hs : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (p k).toReal) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
      (fun k => ?_) (by simpa [mul_assoc] using h.mul_left (2 * η⁻¹ ^ 2))
    have hk := Real.quadratic_le_exp_of_nonneg
      (mul_nonneg hη.le (Nat.cast_nonneg k : 0 ≤ (k : ℝ)))
    have hk2 : (η * (k : ℝ)) ^ 2 ≤ 2 * Real.exp (η * (k : ℝ)) := by nlinarith
    calc
      (k : ℝ) ^ 2 * (p k).toReal = η⁻¹ ^ 2 * (η * (k : ℝ)) ^ 2 * (p k).toReal := by
        field_simp
      _ ≤ η⁻¹ ^ 2 * (2 * Real.exp (η * (k : ℝ))) * (p k).toReal := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (sq_nonneg _))
          ENNReal.toReal_nonneg
      _ = (2 * η⁻¹ ^ 2) * (Real.exp (η * (k : ℝ)) * (p k).toReal) := by ring
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  rw [← Measure.sum_smul_dirac p.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  apply integrable_sum_dirac (fun k => PMF.apply_ne_top p k)
  simpa only [Function.comp_def, Int.cast_natCast, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)), mul_comm] using hs

/-- The span-one LLT gives positive normalizers at the rounded interior mean. -/
theorem eventually_normalizer_floor_pos {w : ℕ → ℝ≥0} (hs : WeightSpanOne w)
    {b γ : ℝ} (hb : InteriorTilt w b) (hbm : tiltMean w b = γ) (hγ : 0 < γ)
    (h0 : 0 < w 0) :
    ∀ᶠ n in atTop, 0 < WeightedBridge.normalizer w n ⌊γ * (n : ℝ)⌋₊ := by
  have hw : ∃ k, 0 < w k := ⟨0, h0⟩
  let μ := baseLaw w hb hw
  have hμspan : HasSpan (stepIntegerMeasure μ) 1 := baseLaw_span hs hb hw
  obtain ⟨η, hη, hμ⟩ := baseLaw_exp hb hw
  have hvar : 0 < stepVariance μ := by
    rw [stepVariance_eq_randomWalkVariance μ ⟨η, hη, hμ⟩]
    exact variance_pos_of_span_one (base_integrable_integer_sq μ ⟨hη, hμ⟩) hμspan
  let σ := Real.sqrt (stepVariance μ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvar
  let θ : ℕ → ℝ := fun _ => 0
  let hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal) :=
    fun _ => base_zeroTiltSummable μ
  have hllt : UniformTriangularGaussianLLT (movingStepLaw μ θ hθsum) σ :=
    triangularGaussianLLT_spanOne μ θ (baseLaw_zero hb hw h0) hμspan
      ⟨η, hη, hμ⟩ tendsto_const_nhds hθsum hσ (Real.sq_sqrt hvar.le).symm
  have hzero : movingStepLaw μ θ hθsum = fun _ => μ := funext fun n => tiltedStepLaw_zero μ (hθsum n)
  rw [hzero] at hllt
  let c := normalDensity (σ ^ 2) 1
  have hc : 0 < c := by
    dsimp only [c]
    unfold normalDensity
    positivity
  have hmean : stepMean μ = γ := by
    have hm := stepMean_normalizedTiltStepLaw w (a := 1) (q := ⟨b, hb.1.le⟩) zero_lt_one
      (baseInteriorWeights_mass_ne_zero hb hw) (baseInteriorWeights_mass_ne_top hb)
    exact (by simpa only [μ, baseLaw, baseInteriorWeights, normalizedTiltStepLaw] using hm.trans hbm)
  filter_upwards [hllt (δ := 1) (T := 1) zero_lt_one le_rfl c hc,
    eventually_ge_atTop 1, (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hn1 hsqrt1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  let x := ⌊γ * (n : ℝ)⌋₊
  have he := hn n (by simp) (by simp) (x : ℤ)
  unfold triangularLLTError at he
  have hv : σ ^ 2 * (n : ℝ) / (n : ℝ) = σ ^ 2 := by field_simp [hnR.ne']
  rw [hv, hmean] at he
  have hfloor : |((x : ℝ) - γ * (n : ℝ))| ≤ 1 := by
    exact Nat.abs_floor_sub_le (mul_nonneg hγ.le (Nat.cast_nonneg n))
  have hY : |(((x : ℤ) : ℝ) - (n : ℝ) * γ) / Real.sqrt (n : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsqrt, div_le_one hsqrt]
    have hfloor' : |(((x : ℤ) : ℝ) - (n : ℝ) * γ)| ≤ 1 := by
      simpa [x, mul_comm] using hfloor
    exact hfloor'.trans hsqrt1
  have hYsq : ((((x : ℤ) : ℝ) - (n : ℝ) * γ) / Real.sqrt (n : ℝ)) ^ 2 ≤ 1 := by
    have hy := abs_le.mp hY
    nlinarith [sq_nonneg ((((x : ℤ) : ℝ) - (n : ℝ) * γ) / Real.sqrt (n : ℝ))]
  have hnormal : c ≤ normalDensity (σ ^ 2)
      ((((x : ℤ) : ℝ) - (n : ℝ) * γ) / Real.sqrt (n : ℝ)) := by
    dsimp only [c]
    unfold normalDensity
    apply div_le_div_of_nonneg_right
    · apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right
      · nlinarith [hYsq]
      · positivity
    · positivity
  have hmass : 0 < (sumMeasureZ μ n {(x : ℤ)}).toReal := by
    have hh := (abs_lt.mp he).1
    have hprod : 0 < Real.sqrt (n : ℝ) * (sumMeasureZ μ n {(x : ℤ)}).toReal := by
      linarith
    exact (mul_pos_iff_of_pos_left hsqrt).mp hprod
  have hpi : 0 < (Measure.pi (fun _ : Fin n => μ.toMeasure)) (WeightedBridge.sumEvent n x) := by
    rw [pi_sumEvent_eq_sumMeasureZ]
    exact (ENNReal.toReal_pos_iff.mp hmass).1
  rw [pi_sumEvent_eq_normalizer] at hpi
  have hnorm : 0 < WeightedBridge.normalizer (stepWeights μ) n x := by exact_mod_cast hpi
  exact (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one hb.1
    (baseInteriorWeights_mass_ne_zero hb hw) (baseInteriorWeights_mass_ne_top hb) n x).mp hnorm

/-- Rounded endpoints give a full compatible sequence with the prescribed bulk rate. -/
theorem exists_compatible_bulk {w : ℕ → ℝ≥0} (hs : WeightSpanOne w)
    {b γ : ℝ} (hb : InteriorTilt w b) (hbm : tiltMean w b = γ) (hγ : 0 < γ)
    (h0 : 0 < w 0) :
    ∃ x : ℕ → ℕ, CompatibleBridges w x ∧ Tendsto (endpointRate x) atTop (𝓝 γ) := by
  classical
  let y (n : ℕ) := ⌊γ * (n : ℝ)⌋₊
  have hypos := eventually_normalizer_floor_pos hs hb hbm hγ h0
  let x (n : ℕ) := if 0 < WeightedBridge.normalizer w n (y n) then y n else 0
  have hzero (n : ℕ) : 0 < WeightedBridge.normalizer w n 0 := by
    let p : WeightedBridge.Bridge n 0 := ⟨fun _ => 0, by simp⟩
    apply Finset.sum_pos' (fun _ _ => by positivity) ⟨p, Finset.mem_univ _, ?_⟩
    simp [WeightedBridge.weight, p, h0]
  have hx : CompatibleBridges w x := by
    intro n
    by_cases hn : 0 < WeightedBridge.normalizer w n (y n)
    · simpa only [x, ite_eq_left hn] using hn
    · simpa only [x, ite_eq_right hn] using hzero n
  have hrate : Tendsto (endpointRate y) atTop (𝓝 γ) := by
    have hf := (tendsto_nat_floor_mul_div_atTop hγ.le).comp tendsto_natCast_atTop_atTop
    have he : Tendsto (fun n => (y n : ℝ) / (n : ℝ)) atTop (𝓝 γ) := by
      simpa only [y, Function.comp_def] using hf
    refine he.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [endpointRate, max_eq_left hn]
  refine ⟨x, hx, hrate.congr' ?_⟩
  filter_upwards [hypos] with n hn
  have hx : x n = y n := by
    dsimp only [x]
    split_ifs with h
    · rfl
    · exact (h hn).elim
  unfold endpointRate
  rw [hx]

end BiconditionedTreesMaps.LukaBulk
