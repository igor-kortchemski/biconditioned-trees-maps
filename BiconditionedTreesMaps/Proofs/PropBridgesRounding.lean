module

public import BiconditionedTreesMaps.Proofs.PropBridgesShortBlocks
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Eliminating the rounding discrepancy between linear and grid centering. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

namespace BiconditionedTreesMaps.PropBridges

private noncomputable def phase (c u t : ℝ) : ℂ := Complex.exp ((u * (c * t) : ℝ) * Complex.I)

private theorem measurable_phase (c u : ℝ) : Measurable (phase c u) := by
  unfold phase
  fun_prop

private theorem norm_phase (c u t : ℝ) : ‖phase c u t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem fract_integral (c u : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ t in (0 : ℝ)..1, phase c u (Int.fract ((n : ℝ) * t))) =
      ∫ t in (0 : ℝ)..1, phase c u t := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let g : ℝ → ℂ := phase c u ∘ Int.fract
  have hperiod : Function.Periodic g 1 := (Int.fract_periodic ℝ).comp _
  have hint (a b : ℝ) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff]
    let _ : IsFiniteMeasure (volume.restrict (Ι a b)) :=
      isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono uIoc_subset_uIcc).trans_lt
        isCompact_uIcc.measure_lt_top))
    exact (integrable_const (1 : ℝ)).mono'
      (((measurable_phase c u).comp measurable_fract).aestronglyMeasurable)
      (Eventually.of_forall fun x => (norm_phase c u (Int.fract x)).le)
  have heq : (∫ t in (0 : ℝ)..n, g t) = (n : ℝ) • ∫ t in (0 : ℝ)..1, g t := by
    simpa using hperiod.intervalIntegral_add_zsmul_eq (n : ℤ) 0 hint
  change (∫ t in (0 : ℝ)..1, g ((n : ℝ) * t)) = _
  rw [intervalIntegral.integral_comp_mul_left g hnR, mul_zero, mul_one, heq,
    smul_smul, inv_mul_cancel₀ hnR, one_smul]
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  change phase c u (Int.fract t) = phase c u t
  rw [Int.fract_eq_self.mpr ht]

/-- Pointwise disappearance of the fractional-time phase forces the per-step
centering discrepancy to vanish. Averaging over time makes the fractional
part exactly uniform on the unit interval. -/
theorem tendsto_rounding_coefficient {c : ℕ → ℝ}
    (hphase : ∀ u : ℝ, ∀ t > 0, Tendsto (fun n =>
      Complex.exp ((u * (c n * Int.fract ((n : ℝ) * t)) : ℝ) * Complex.I)) atTop (𝓝 1)) :
    Tendsto c atTop (𝓝 0) := by
  let U : ProbabilityMeasure ℝ := ⟨volume.restrict (Ioc 0 1 : Set ℝ), by
    constructor
    simp [Real.volume_Ioc]⟩
  let P := fun n => U.map (fun x : ℝ => c n * x)
  have hP : Tendsto P atTop (𝓝 (diracProba (0 : ℝ))) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    have hlim : Tendsto (fun n => ∫ t in (0 : ℝ)..1,
      phase (c n) u (Int.fract ((n : ℝ) * t))) atTop (𝓝 (∫ _ in (0 : ℝ)..1, (1 : ℂ))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      · exact Eventually.of_forall fun n => ((measurable_phase (c n) u).comp
          (measurable_fract.comp (by fun_prop))).aestronglyMeasurable
      · exact Eventually.of_forall fun n => Eventually.of_forall fun t _ => (norm_phase _ _ _).le
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun t ht => hphase u t (by simpa using ht.1)
    have hlim' := hlim.congr' ((eventually_gt_atTop 0).mono fun n hn => fract_integral (c n) u hn)
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hlim'
    have hchar (n : ℕ) : charFun (P n : Measure ℝ) u = ∫ t in (0 : ℝ)..1, phase (c n) u t := by
      rw [ProbabilityMeasure.toMeasure_map, charFun_apply_real,
        integral_map (by fun_prop) (by fun_prop), intervalIntegral.integral_of_le zero_le_one]
      simp only [U, ProbabilityMeasure.coe_mk, phase, Complex.ofReal_mul]
    change Tendsto (fun n => charFun (P n : Measure ℝ) u) atTop
      (𝓝 (charFun (Measure.dirac 0 : Measure ℝ) u))
    rw [charFun_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    simpa only [hchar] using hlim'
  apply Metric.tendsto_nhds.2
  intro ε hε
  let K := {y : ℝ | ε / 2 ≤ |y|}
  have hK : IsClosed K := isClosed_le continuous_const continuous_abs
  have hzero : (diracProba (0 : ℝ) : Measure ℝ) K = 0 := by
    simp [K, diracProba, Measure.dirac_apply' _ hK.measurableSet, not_le_of_gt (half_pos hε)]
  have hupper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP hK
  rw [hzero] at hupper
  have hsmall := eventually_lt_of_limsup_lt (hupper.trans_lt (by norm_num : (0 : ℝ≥0∞) < 1 / 2))
    (by isBoundedDefault)
  filter_upwards [hsmall] with n hn
  rw [Real.dist_eq, sub_zero]
  by_contra! hcn
  have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ (fun x : ℝ => c n * x) ⁻¹' K := by
    intro t ht
    change ε / 2 ≤ |c n * t|
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t from by linarith [ht.1])]
    calc
      ε / 2 = ε * (1 / 2) := by ring
      _ ≤ |c n| * t := mul_le_mul hcn ht.1.le (by norm_num) (abs_nonneg _)
  have hlarge : (1 / 2 : ℝ≥0∞) ≤ (P n : Measure ℝ) K := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (by fun_prop) hK.measurableSet]
    refine le_trans ?_ (measure_mono hsub)
    change (1 / 2 : ℝ≥0∞) ≤ volume.restrict (Ioc 0 1 : Set ℝ) (Ioc (1 / 2) 1)
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr
      (Ioc_subset_Ioc_left (by norm_num)), Real.volume_Ioc]
    norm_num [ENNReal.ofReal_div_of_pos]
  exact (not_lt_of_ge hlarge) hn

/-- The gap between linear and grid centering goes to zero when fixed-time transforms
converge to a nonvanishing convolution semigroup. -/
theorem tendsto_center_per_step {z : ℝ → ℕ → ℂ} {b : ℕ → ℝ} {F : ℝ → ℝ → ℂ}
    (hz : ∀ u n, ‖z u n‖ ≤ 1) (hF : ∀ u, ContinuousAt (F u) 1)
    (hFne : ∀ u t, 0 < t → F u t ≠ 0)
    (hlim : ∀ u t, 0 < t → Tendsto (fun n => rowTransform (z u n) (-u * b n) n t)
      atTop (𝓝 (F u t)))
    (hsemigroup : ∀ u t s, 0 < t → 0 < s → F u (t + s) = F u t * F u s) :
    Tendsto (fun n => b n / (n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_rounding_coefficient
  intro u t ht
  let k := fun n : ℕ => ⌊(n : ℝ) * t⌋₊
  let grid := fun n => z u n ^ k n * Complex.exp (-((-u * b n) * ((k n : ℝ) / n) : ℝ) *
    Complex.I)
  have hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 t) := by
    simpa only [k, mul_comm _ t, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht.le).comp tendsto_natCast_atTop_atTop
  have hg : Tendsto grid atTop (𝓝 (F u t)) :=
    tendsto_movingBlock_transform (hz u) (hF u) (hFne u 1 one_pos)
      (hlim u) ht.le hk (fun s hs => hsemigroup u s t hs ht)
  have hf := hlim u t ht
  have hdiv := hf.div hg (hFne u t ht)
  rw [div_self (hFne u t ht)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hg.eventually_ne (hFne u t ht)] with n hn hgn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hexp : -( (-u * b n) * t) = -((-u * b n) * ((k n : ℝ) / n)) +
      u * (b n / n * Int.fract ((n : ℝ) * t)) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) ht.le),
      Int.cast_natCast]
    change -( (-u * b n) * t) = -((-u * b n) * ((k n : ℝ) / n)) +
      u * (b n / n * ((n : ℝ) * t - (k n : ℝ)))
    field_simp
    ring
  change rowTransform (z u n) (-u * b n) n t / grid n = _
  unfold rowTransform
  rw [← Complex.ofReal_neg]
  change z u n ^ k n * Complex.exp (Complex.ofReal (-((-u * b n) * t)) * Complex.I) /
    grid n = _
  rw [hexp, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc]
  rw [Complex.ofReal_neg]
  change grid n * _ / grid n = _
  rw [mul_comm, mul_div_cancel_right₀ _ hgn]

end BiconditionedTreesMaps.PropBridges
