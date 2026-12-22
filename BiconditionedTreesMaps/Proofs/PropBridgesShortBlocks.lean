module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

/-! Characteristic functions of row sums whose lengths are sublinear. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Interval

namespace BiconditionedTreesMaps.PropBridges

private theorem intervalIntegrable_of_norm_le_one {f : ℝ → ℂ} (hf : Measurable f)
    (hbound : ∀ t, ‖f t‖ ≤ 1) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  let _ : IsFiniteMeasure (volume.restrict (Ι a b)) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top))
  exact (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall hbound)

private theorem norm_integral_shift_sub {f : ℝ → ℂ} (hf : Measurable f)
    (hbound : ∀ t, ‖f t‖ ≤ 1) (a b h : ℝ) :
    ‖(∫ t in a..b, f (t + h)) - ∫ t in a..b, f t‖ ≤ 2 * |h| := by
  have hint := intervalIntegrable_of_norm_le_one hf hbound
  rw [intervalIntegral.integral_comp_add_right]
  have hadd₁ := intervalIntegral.integral_add_adjacent_intervals (hint a (a + h))
    (hint (a + h) (b + h))
  have hadd₂ := intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b (b + h))
  rw [show (∫ t in a + h..b + h, f t) - ∫ t in a..b, f t =
      (∫ t in b..b + h, f t) - ∫ t in a..a + h, f t by linear_combination hadd₁ - hadd₂]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := b) (b := b + h) (C := 1) (fun x _ => hbound x)
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := a) (b := a + h) (C := 1) (fun x _ => hbound x)
  simp only [add_sub_cancel_left, one_mul] at h₁ h₂
  linarith

/-- The characteristic function of the linearly centered sum at a fixed time. -/
noncomputable def rowTransform (z : ℂ) (b : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  z ^ ⌊(n : ℝ) * t⌋₊ * Complex.exp (-(b * t : ℝ) * Complex.I)

/-- Fixed-time characteristic function convergence to a convolution semigroup yields
convergence for moving block lengths with grid centering. Factoring the additional block
out of a time integral removes the need for a uniform-in-time local limit. -/
theorem tendsto_movingBlock_transform_subseq {z : ℕ → ℂ} {b : ℕ → ℝ} {F : ℝ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ 1) (hF : ContinuousAt F 1) (hF₁ : F 1 ≠ 0)
    (hlim : ∀ t > 0, Tendsto (fun n => rowTransform (z n) (b n) n t) atTop (𝓝 (F t)))
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    {k : ℕ → ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 u))
    (hsemigroup : ∀ t > 0, F (t + u) = F t * F u) :
    Tendsto (fun n => z (q n) ^ k n * Complex.exp (-(b (q n) * ((k n : ℝ) / q n) : ℝ) * Complex.I))
      atTop (𝓝 (F u)) := by
  let f := fun n => rowTransform (z (q n)) (b (q n)) (q n)
  have hfm (n : ℕ) : Measurable (f n) := by
    unfold f rowTransform
    exact ((measurable_of_countable (fun k : ℕ => z (q n) ^ k)).comp
      (Measurable.nat_floor (by fun_prop))).mul (by fun_prop)
  have hfb (n : ℕ) (t : ℝ) : ‖f n t‖ ≤ 1 := by
    simp only [f, rowTransform, norm_mul, norm_pow, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact pow_le_one₀ (norm_nonneg _) (hz (q n))
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hF (‖F 1‖ / 2)
    (half_pos (norm_pos_iff.mpr hF₁))
  let a := (1 : ℝ)
  let d := 1 + r / 2
  have had : a < d := by dsimp [a, d]; linarith
  let J := ∫ t in a..d, F t
  have hJ : J ≠ 0 := by
    have hFmeas : AEStronglyMeasurable F (volume.restrict (Ι a d)) := by
      apply aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => (hfm n).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le had.le] at ht
      exact (hlim t (by linarith [ht.1])).comp hq
    have hdiff : ∀ t ∈ Ι a d, ‖F t - F 1‖ ≤ ‖F 1‖ / 2 := by
      intro t ht
      rw [uIoc_of_le had.le] at ht
      rw [← dist_eq_norm]
      apply (hclose ?_).le
      rw [Real.dist_eq, abs_lt]
      dsimp [a, d] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hint : IntervalIntegrable (fun t => F t - F 1) volume a d := by
      rw [intervalIntegrable_iff]
      let _ : IsFiniteMeasure (volume.restrict (Ι a d)) :=
        isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top))
      refine (integrable_const (‖F 1‖ / 2)).mono' (hFmeas.sub aestronglyMeasurable_const) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      exact hdiff t ht
    have hFi : IntervalIntegrable F volume a d := by
      simpa only [sub_add_cancel] using hint.add (intervalIntegrable_const (c := F 1))
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const hdiff
    rw [intervalIntegral.integral_sub hFi intervalIntegrable_const,
      intervalIntegral.integral_const, ← show J = ∫ t in a..d, F t from rfl] at hbnd
    intro hzero
    rw [hzero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr had)] at hbnd
    have hp := mul_pos (sub_pos.mpr had) (norm_pos_iff.mpr hF₁)
    nlinarith
  have hbase : Tendsto (fun n => ∫ t in a..d, f n t) atTop (𝓝 J) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun n => (hfm n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t _ => hfb n t
    · exact intervalIntegrable_const
    · apply Eventually.of_forall
      intro t ht
      rw [uIoc_of_le had.le] at ht
      exact (hlim t (by linarith [ht.1])).comp hq
  have hbaseShift : Tendsto (fun n => ∫ t in a..d, f n (t + u)) atTop
      (𝓝 (∫ t in a..d, F t * F u)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun n => ((hfm n).comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t _ => hfb n (t + u)
    · exact intervalIntegrable_const
    · apply Eventually.of_forall
      intro t ht
      rw [uIoc_of_le had.le] at ht
      have htp : 0 < t := by linarith [ht.1]
      rw [← hsemigroup t htp]
      exact (hlim (t + u) (by linarith)).comp hq
  have hnear : Tendsto (fun n => (∫ t in a..d, f n (t + (k n : ℝ) / q n)) -
      ∫ t in a..d, f n (t + u)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hsmall : Tendsto (fun n => 2 * |(k n : ℝ) / q n - u|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using (hk.sub_const u).abs.const_mul 2
    filter_upwards [hsmall.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_zero_right]
    have hbnd := norm_integral_shift_sub (f := fun t => f n (t + u))
      ((hfm n).comp (by fun_prop)) (fun t => hfb n (t + u)) a d ((k n : ℝ) / q n - u)
    simp only [← add_sub_assoc, sub_add_cancel] at hbnd
    exact hbnd.trans_lt hn
  have hshift : Tendsto (fun n => ∫ t in a..d, f n (t + (k n : ℝ) / q n)) atTop (𝓝 (J * F u)) := by
    rw [← intervalIntegral.integral_mul_const]
    simpa only [sub_add_cancel, zero_add] using hnear.add hbaseShift
  have hdiv := hshift.div hbase hJ
  rw [mul_comm J (F u), mul_div_cancel_right₀ _ hJ] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hq.eventually_gt_atTop 0, hbase.eventually_ne hJ] with n hn hJn
  have hfac (t : ℝ) (ht : 0 ≤ t) :
      f n (t + (k n : ℝ) / q n) =
        f n t * (z (q n) ^ k n * Complex.exp (-(b (q n) * ((k n : ℝ) / q n) : ℝ) * Complex.I)) := by
    have hcount : (q n : ℝ) * (t + (k n : ℝ) / q n) = q n * t + k n := by
      have hnR : (q n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    dsimp only [f]
    rw [rowTransform, hcount, Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg _) ht),
      pow_add, show -(b (q n) * (t + (k n : ℝ) / q n) : ℝ) * Complex.I =
        -(b (q n) * t : ℝ) * Complex.I + -(b (q n) * ((k n : ℝ) / q n) : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    unfold rowTransform
    ring
  have heq : (∫ t in a..d, f n (t + (k n : ℝ) / q n)) =
      (∫ t in a..d, f n t) *
        (z (q n) ^ k n * Complex.exp (-(b (q n) * ((k n : ℝ) / q n) : ℝ) * Complex.I)) := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le had.le] at ht
    exact hfac t (by linarith [ht.1])
  change (∫ t in a..d, f n (t + (k n : ℝ) / q n)) / (∫ t in a..d, f n t) = _
  rw [heq, mul_comm, mul_div_cancel_right₀ _ hJn]

/-- Moving grid-centered blocks in the original sequence. -/
theorem tendsto_movingBlock_transform {z : ℕ → ℂ} {b : ℕ → ℝ} {F : ℝ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ 1) (hF : ContinuousAt F 1) (hF₁ : F 1 ≠ 0)
    (hlim : ∀ t > 0, Tendsto (fun n => rowTransform (z n) (b n) n t) atTop (𝓝 (F t)))
    {k : ℕ → ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 u))
    (hsemigroup : ∀ t > 0, F (t + u) = F t * F u) :
    Tendsto (fun n => z n ^ k n * Complex.exp (-(b n * ((k n : ℝ) / n) : ℝ) * Complex.I))
      atTop (𝓝 (F u)) :=
  tendsto_movingBlock_transform_subseq hz hF hF₁ hlim (q := id) tendsto_id hu hk hsemigroup

/-- A vanishing block proportion gives the unit characteristic-function limit.
This special case only needs a nonzero continuous limit near time one. -/
theorem tendsto_shortBlock_transform {z : ℕ → ℂ} {b : ℕ → ℝ} {F : ℝ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ 1) (hF : ContinuousAt F 1) (hF₁ : F 1 ≠ 0)
    (hlim : ∀ t > 0, Tendsto (fun n => rowTransform (z n) (b n) n t) atTop (𝓝 (F t)))
    {k : ℕ → ℕ} (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => z n ^ k n * Complex.exp (-(b n * ((k n : ℝ) / n) : ℝ) * Complex.I))
      atTop (𝓝 1) := by
  let G := fun t : ℝ => if t = 0 then (1 : ℂ) else F t
  have hG : ContinuousAt G 1 := by
    apply hF.congr
    filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 from one_ne_zero)] with t ht
    simp [G, ht]
  have h := tendsto_movingBlock_transform (F := G) hz hG
    (by simpa [G] using hF₁) (fun t ht => by simpa [G, ht.ne'] using hlim t ht)
    le_rfl hk (by simp [G])
  simpa [G] using h

end BiconditionedTreesMaps.PropBridges
