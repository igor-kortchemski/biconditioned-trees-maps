module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryDensity
import BiconditionedTreesMaps.Proofs.LukaBoundaryNorming
import BiconditionedTreesMaps.Proofs.LukaBoundaryCompressedExpansion
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit

/-! Mean deficits derived from the generating-function remainder. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.StableTrees.Attraction
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace BiconditionedTreesMaps.LukaNegative

/-- The probability generating series of a law on the natural numbers. -/
noncomputable def pgf (p : PMF ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, (p k).toReal * s ^ k

private theorem pgf_summable (p : PMF ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    Summable (fun k : ℕ => (p k).toReal * s ^ k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs.1 k))
    (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1 hs.2))
    (ENNReal.summable_toReal (by simp))

private theorem integrable_stepIntegerMeasure_iff {p : PMF ℕ} (f : ℤ → ℝ) :
    Integrable f (stepIntegerMeasure p) ↔ Summable (fun k : ℕ => (p k).toReal * ‖f k‖) := by
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable, ← Measure.sum_smul_dirac p.toMeasure]
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Function.comp_apply, id_eq]
    using (integrable_sum_dirac_iff (f := f ∘ (fun k : ℕ => (k : ℤ)))
      (x := id) (c := fun k : ℕ => p k) p.apply_ne_top)

private theorem integral_of_stepIntegerMeasure_eq_tsum {p : PMF ℕ} (f : ℤ → ℝ)
    (hf : Integrable f (stepIntegerMeasure p)) :
    (∫ z, f z ∂stepIntegerMeasure p) = ∑' k : ℕ, (p k).toReal * f k := by
  rw [stepIntegerMeasure] at hf ⊢
  rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable] at hf
  rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simpa only [Function.comp_apply, smul_eq_mul] using PMF.integral_eq_tsum p _ hf

private theorem first_summable (p : PMF ℕ)
    (h : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    Summable (fun k : ℕ => (p k).toReal * (k : ℝ)) := by
  simpa only [Int.cast_natCast, Real.norm_of_nonneg (Nat.cast_nonneg _)] using
    (integrable_stepIntegerMeasure_iff _).mp h

theorem pgf_eq_generatingFunction (p : PMF ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    pgf p s = generatingFunction (stepIntegerMeasure p) s := by
  have hi : Integrable (fun z : ℤ => s ^ z) (stepIntegerMeasure p) := by
    apply (integrable_stepIntegerMeasure_iff _).mpr
    simpa only [zpow_natCast, Real.norm_of_nonneg (pow_nonneg hs.1 _)] using pgf_summable p hs
  rw [generatingFunction, integral_of_stepIntegerMeasure_eq_tsum _ hi]
  simp only [pgf, zpow_natCast]

private theorem pgf_deriv (p : PMF ℕ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (pgf p) (∑' k : ℕ, (p k).toReal * (k * s ^ (k - 1))) s := by
  exact hasDerivAt_tsum_of_isPreconnected (first_summable p hint) isOpen_Ioo
    (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun k t _ => (hasDerivAt_pow k t).const_mul _) (fun k t ht => by
      rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)))]
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1.le ht.2.le))
    hs (pgf_summable p ⟨hs.1.le, hs.2.le⟩) hs

private theorem pgf_convex (p : PMF ℕ) : ConvexOn ℝ (Ioo 0 1) (pgf p) := by
  refine ⟨convex_Ioo .., ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Ioo (0 : ℝ) 1) hx hy ha hb hab
  have hsx := pgf_summable p ⟨hx.1.le, hx.2.le⟩
  have hsy := pgf_summable p ⟨hy.1.le, hy.2.le⟩
  unfold pgf
  change (∑' k : ℕ, (p k).toReal * (a * x + b * y) ^ k) ≤
    a * (∑' k : ℕ, (p k).toReal * x ^ k) + b * (∑' k : ℕ, (p k).toReal * y ^ k)
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (hsx.mul_left a).tsum_add (hsy.mul_left b)]
  apply (pgf_summable p ⟨hz.1.le, hz.2.le⟩).tsum_le_tsum _
    ((hsx.mul_left a).add (hsy.mul_left b))
  intro k
  have hk := (convexOn_pow k).2 (show x ∈ Ici (0 : ℝ) from hx.1.le)
    (show y ∈ Ici (0 : ℝ) from hy.1.le) ha hb hab
  change (a * x + b * y) ^ k ≤ a * x ^ k + b * y ^ k at hk
  calc
    _ ≤ (p k).toReal * (a * x ^ k + b * y ^ k) :=
      mul_le_mul_of_nonneg_left hk ENNReal.toReal_nonneg
    _ = _ := by ring

/-- The generating-function remainder with the constant and linear terms removed. -/
noncomputable def remainder (p : PMF ℕ) (u : ℝ) : ℝ :=
  pgf p (1 - u) - 1 + mean (stepIntegerMeasure p) * u

/-- The derivative of the generating-function remainder inside the disk. -/
noncomputable def remainderDerivative (p : PMF ℕ) (u : ℝ) : ℝ :=
  mean (stepIntegerMeasure p) - ∑' k : ℕ, (p k).toReal * (k * (1 - u) ^ (k - 1))

theorem remainder_hasDerivAt (p : PMF ℕ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (remainder p) (remainderDerivative p u) u := by
  have h := (pgf_deriv p hint (s := 1 - u) ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩).comp u
    ((hasDerivAt_id u).const_sub 1)
  convert (h.sub_const 1).add ((hasDerivAt_id u).const_mul (mean (stepIntegerMeasure p))) using 1
  · rfl
  · unfold remainderDerivative
    ring

private theorem remainder_convex (p : PMF ℕ) : ConvexOn ℝ (Ioo 0 1) (remainder p) := by
  refine ⟨convex_Ioo .., ?_⟩
  intro x hx y hy a b ha hb hab
  have h := (pgf_convex p).2
    (show 1 - x ∈ Ioo (0 : ℝ) 1 from ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩)
    (show 1 - y ∈ Ioo (0 : ℝ) 1 from ⟨sub_pos.mpr hy.2, sub_lt_self _ hy.1⟩) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [show a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) by linarith] at h
  unfold remainder
  nlinarith only [h, hab]

private theorem pgf_one (p : PMF ℕ) : pgf p 1 = 1 := by
  let lukaNegativeProbability := LukaBoundaryCompress.stepIntegerMeasure_isProbability p
  rw [pgf_eq_generatingFunction p (by simp), generatingFunction_one]

private theorem remainder_nonneg (p : PMF ℕ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 ≤ remainder p u := by
  have hs := pgf_summable p (s := 1 - u) ⟨(sub_pos.mpr hu.2).le, (sub_lt_self _ hu.1).le⟩
  have hm := integral_of_stepIntegerMeasure_eq_tsum _ hint
  simp only [Int.cast_natCast] at hm
  have hsum : ∑' k : ℕ, (p k).toReal = 1 := by simpa [pgf] using pgf_one p
  have hp : Summable (fun k : ℕ => (p k).toReal) := ENNReal.summable_toReal (by simp)
  have hmu := (first_summable p hint).mul_left u
  have hh := (hp.sub hmu).tsum_le_tsum (fun k => ?_) hs
  · rw [hp.tsum_sub hmu, tsum_mul_left, hsum, ← hm] at hh
    change 1 - u * mean (stepIntegerMeasure p) ≤ pgf p (1 - u) at hh
    unfold remainder
    linarith
  · have hk := one_add_mul_sub_le_pow (a := 1 - u) (by linarith [hu.2]) k
    change (p k).toReal - u * ((p k).toReal * k) ≤ _
    calc
      _ = (p k).toReal * (1 + (k : ℝ) * ((1 - u) - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk ENNReal.toReal_nonneg

theorem one_sub_tendsto_left :
    Tendsto (fun u : ℝ => 1 - u) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hu
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact sub_lt_self _ hu

private theorem scale_tendsto_right {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ => c * u) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hu.const_mul c
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact mul_pos hc hu

private theorem reciprocal_tendsto_top :
    Tendsto (fun u : ℝ => 1 / u) (𝓝[>] 0) atTop := by
  simpa only [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)

theorem remainder_eq_of_stable {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : remainder p u = u ^ α * L (1 / u) := by
  have hs : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩
  unfold remainder
  rw [pgf_eq_generatingFunction p ⟨hs.1.le, hs.2.le⟩, hgf.expansion _ hs, sub_sub_cancel]
  ring

private theorem remainder_pos {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < remainder p u := by
  have hl : ∀ᶠ x in atTop, L x ≠ 0 := by
    filter_upwards [(hgf.slowlyVarying 2 two_pos).eventually_ne one_ne_zero] with x hx hzero
    exact hx (by simp [hzero])
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, reciprocal_tendsto_top.eventually hl]
    with u hu hlu
  refine lt_of_le_of_ne (remainder_nonneg p hint hu) ?_
  rw [remainder_eq_of_stable hgf hu]
  exact (mul_ne_zero (Real.rpow_pos_of_pos hu.1 α).ne' hlu).symm

private theorem remainder_regular {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun u => remainder p (c * u) / remainder p u) (𝓝[>] 0) (𝓝 (c ^ α)) := by
  have h := ((hgf.slowlyVarying c⁻¹ (inv_pos.mpr hc)).comp reciprocal_tendsto_top).const_mul
    (c ^ α)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (scale_tendsto_right hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with u hu hcu
  simp only [Function.comp_apply, remainder_eq_of_stable hgf hu, remainder_eq_of_stable hgf hcu,
    Real.mul_rpow hc.le hu.1.le, one_div, mul_inv]
  rw [mul_assoc (c ^ α), mul_div_assoc (c ^ α),
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hu.1 α).ne']

/-- The logarithmic derivative of the stable remainder tends to its index. -/
theorem tendsto_remainder_log_deriv {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L) :
    Tendsto (fun u => u * remainderDerivative p u / remainder p u) (𝓝[>] 0) (𝓝 α) :=
  LukaBoundary.tendsto_mul_derivative_div_remainder zero_lt_one (remainder_convex p)
    (fun _ hu => remainder_hasDerivAt p hint hu) (remainder_pos hint hgf) (remainder_regular hgf)

/-- The gap between the boundary mean and the tilted mean at (1-u). -/
noncomputable def meanDeficit (p : PMF ℕ) (u : ℝ) : ℝ :=
  mean (stepIntegerMeasure p) - tiltMean (stepWeights p) (1 - u)

private theorem pgf_tendsto_one (p : PMF ℕ) : Tendsto (pgf p) (𝓝[<] 1) (𝓝 1) := by
  suffices Tendsto (pgf p) (𝓝[<] 1) (𝓝 (pgf p 1)) by rwa [pgf_one] at this
  apply tendsto_tsum_of_dominated_convergence (bound := fun k => (p k).toReal)
    (ENNReal.summable_toReal (by simp))
  · intro k
    exact (by fun_prop : Continuous (fun s : ℝ => (p k).toReal * s ^ k)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs k
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs.1.le _))]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1.le hs.2.le)

private theorem meanDeficit_eq {p : PMF ℕ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    {u : ℝ} (hu : u ∈ Ioo 0 1) (hG : pgf p (1 - u) ≠ 0) :
    meanDeficit p u =
      ((1 - u) * remainderDerivative p u +
        mean (stepIntegerMeasure p) *
          ((1 - mean (stepIntegerMeasure p)) * u + remainder p u)) / pgf p (1 - u) := by
  have hsum : Summable (fun k : ℕ => (p k).toReal * (k * (1 - u) ^ (k - 1))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (first_summable p hint)
    · exact mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_pos.mpr hu.2).le _))
    · rw [← mul_assoc]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (sub_pos.mpr hu.2).le (sub_le_self _ hu.1.le))
  have hnum : (∑' k : ℕ, (k : ℝ) * (p k).toReal * (1 - u) ^ k) =
      (1 - u) * ∑' k : ℕ, (p k).toReal * (k * (1 - u) ^ (k - 1)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one, pow_succ]
      ring
  unfold meanDeficit tiltMean
  simp only [stepWeights, ENNReal.coe_toNNReal_eq_toReal]
  rw [hnum]
  change _ - _ / pgf p (1 - u) = _
  apply (eq_div_iff hG).mpr
  rw [sub_mul, div_mul_cancel₀ _ hG]
  unfold remainder remainderDerivative
  ring

private theorem meanDeficit_div_eq {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L) :
    let m := mean (stepIntegerMeasure p)
    ∀ᶠ u in 𝓝[>] (0 : ℝ), meanDeficit p u / u =
      (((1 - u) * (u * remainderDerivative p u / remainder p u) + m * u) *
        (remainder p u / u ^ 2) + m * (1 - m)) / pgf p (1 - u) := by
  intro m
  have hG := (pgf_tendsto_one p).comp one_sub_tendsto_left
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, remainder_pos hint hgf,
    hG.eventually_ne one_ne_zero] with u hu hR hG
  rw [meanDeficit_eq hint hu hG]
  field_simp [hu.1.ne', hR.ne', hG]
  ring

/-- Finite variance gives a linear mean deficit with slope equal to the variance. -/
theorem tendsto_meanDeficit_div_finite {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L)
    (hf : FiniteSecondMoment p) :
    Tendsto (fun u => meanDeficit p u / u) (𝓝[>] 0)
      (𝓝 (variance (stepIntegerMeasure p))) := by
  let lukaNegativeProbability := LukaBoundaryCompress.stepIntegerMeasure_isProbability p
  let m := mean (stepIntegerMeasure p)
  let V := variance (stepIntegerMeasure p)
  have hn := LukaBoundary.stepIntegerMeasure_natural p
  have hα := hgf.eq_two_of_integrable_sq hn hf
  subst α
  have hR : Tendsto (fun u => remainder p u / u ^ 2) (𝓝[>] 0) (𝓝 ((V + m ^ 2 - m) / 2)) := by
    refine ((hgf.tendsto_of_integrable_sq hn hf).comp reciprocal_tendsto_top).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    simp only [Function.comp_apply, remainder_eq_of_stable hgf hu, Real.rpow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hu.1.ne')]
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hu
  have hA := tendsto_remainder_log_deriv hint hgf
  have hG := (pgf_tendsto_one p).comp one_sub_tendsto_left
  have ht := ((((h1.mul hA).add (hu.const_mul m)).mul hR).add_const (m * (1 - m))).div hG
    one_ne_zero
  have he : (((1 - 0) * (2 : ℝ) + m * 0) * ((V + m ^ 2 - m) / 2) +
      m * (1 - m)) / 1 = V := by ring
  rw [he] at ht
  exact ht.congr' ((meanDeficit_div_eq hint hgf).mono fun _ he => he.symm)

private theorem tendsto_meanDeficit_div_remainder {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L)
    (hsmall : Tendsto (fun u => u ^ 2 / remainder p u) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun u => u * meanDeficit p u / remainder p u) (𝓝[>] 0) (𝓝 α) := by
  let m := mean (stepIntegerMeasure p)
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hu
  have hA := tendsto_remainder_log_deriv hint hgf
  have hG := (pgf_tendsto_one p).comp one_sub_tendsto_left
  have ht := (((h1.mul hA).add (hu.const_mul m)).add
    (hsmall.const_mul (m * (1 - m)))).div hG one_ne_zero
  simp only [sub_zero, one_mul, mul_zero, add_zero, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [meanDeficit_div_eq hint hgf, Ioo_mem_nhdsGT zero_lt_one,
    remainder_pos hint hgf, hG.eventually_ne one_ne_zero] with u he hu hR hG
  have h := congrArg (fun x : ℝ => x * (u ^ 2 / remainder p u)) he
  change pgf p (1 - u) ≠ 0 at hG
  convert h.symm using 1 <;> (try dsimp only [Pi.div_apply, Function.comp_apply]) <;>
    field_simp [hu.1.ne', hR.ne', hG]
  all_goals rfl

/-- In infinite variance the boundary tilt is negligible compared with the mean deficit. -/
theorem tendsto_meanDeficit_div_infinite {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hα : 0 < α) (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L)
    (hsmall : Tendsto (fun u => u ^ 2 / remainder p u) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun u => u / meanDeficit p u) (𝓝[>] 0) (𝓝 0) := by
  have h := hsmall.div (tendsto_meanDeficit_div_remainder hint hgf hsmall) hα.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, remainder_pos hint hgf] with u hu hR
  change u ^ 2 / remainder p u / (u * meanDeficit p u / remainder p u) = _
  rw [div_div_div_cancel_right₀ hR.ne', pow_two, mul_div_mul_left _ _ hu.1.ne']

/-- The gap between tilted and boundary means has regular-variation index
α − 1 when the stable remainder dominates the quadratic term. -/
theorem meanDeficit_regular_infinite {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hα : 0 < α) (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L)
    (hsmall : Tendsto (fun u => u ^ 2 / remainder p u) (𝓝[>] 0) (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u => meanDeficit p (c * u) / meanDeficit p u) (𝓝[>] 0)
      (𝓝 (c ^ (α - 1))) := by
  have hA := tendsto_meanDeficit_div_remainder hint hgf hsmall
  have hAc := hA.comp (scale_tendsto_right hc)
  have ht := (((hAc.div hA hα.ne').mul (remainder_regular hgf c hc))).div_const c
  rw [div_self hα.ne', one_mul, ← Real.rpow_sub_one hc.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, remainder_pos hint hgf,
    (scale_tendsto_right hc).eventually (remainder_pos hint hgf),
    hA.eventually_ne hα.ne'] with u hu hR hRc hA'
  have hf : meanDeficit p u ≠ 0 := fun hz => hA' (by simp [hz])
  change (((c * u * meanDeficit p (c * u) / remainder p (c * u)) /
    (u * meanDeficit p u / remainder p u)) * (remainder p (c * u) / remainder p u)) / c = _
  field_simp [hc.ne', hu.1.ne', hR.ne', hRc.ne', hf]

/-- A positive finite boundary variance gives regular variation with index one. -/
theorem meanDeficit_regular_finite {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure p) α L)
    (hf : FiniteSecondMoment p) (hV : 0 < variance (stepIntegerMeasure p))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u => meanDeficit p (c * u) / meanDeficit p u) (𝓝[>] 0)
      (𝓝 (c ^ (α - 1))) := by
  let lukaNegativeProbability := LukaBoundaryCompress.stepIntegerMeasure_isProbability p
  have hα := hgf.eq_two_of_integrable_sq (LukaBoundary.stepIntegerMeasure_natural p) hf
  subst α
  have hA := tendsto_meanDeficit_div_finite hint hgf hf
  have ht := ((hA.comp (scale_tendsto_right hc)).div hA hV.ne').const_mul c
  rw [div_self hV.ne', mul_one] at ht
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hA.eventually_ne hV.ne'] with u hu hA'
  have hf : meanDeficit p u ≠ 0 := fun hz => hA' (by simp [hz])
  change c * ((meanDeficit p (c * u) / (c * u)) / (meanDeficit p u / u)) = _
  field_simp [hc.ne', hu.1.ne', hf]

/-- For an infinite-variance boundary law, the stable remainder dominates the quadratic term. -/
theorem tendsto_quadratic_div_remainder {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    (hf : ¬ FiniteSecondMoment bd.law) :
    Tendsto (fun u => u ^ 2 / remainder bd.law u) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => (1 - s) ^ (2 : ℕ) /
      ((1 - s) ^ α * L (1 / (1 - s)))) (𝓝[<] 1) (𝓝 0) := by
    rcases hst.1.2.1.lt_or_eq with hα | rfl
    · exact LukaBoundary.tendsto_quadratic_div_remainder_stable bd hst hα
    · exact LukaBoundary.tendsto_quadratic_div_remainder_gaussian bd hst hf
  refine (ht.comp one_sub_tendsto_left).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  simp only [Function.comp_apply, sub_sub_cancel, remainder_eq_of_stable hst.1.2.2.2.2 hu]

/-- For finite first moment the normalized interior tilt means converge to the boundary mean. -/
theorem tendsto_tiltMean_normalized (p : PMF ℕ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    Tendsto (tiltMean (stepWeights p)) (𝓝[<] (1 : ℝ)) (𝓝 (mean (stepIntegerMeasure p))) := by
  have hm := integral_of_stepIntegerMeasure_eq_tsum _ hint
  simp only [Int.cast_natCast] at hm
  have hnum := Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    (first_summable p hint).hasSum.tendsto_sum_nat
  rw [← hm] at hnum
  have ht := hnum.div (pgf_tendsto_one p) one_ne_zero
  rw [div_one] at ht
  refine ht.congr (fun s => ?_)
  unfold tiltMean pgf
  simp only [Pi.div_apply, stepWeights, ENNReal.coe_toNNReal_eq_toReal]
  congr 1
  apply tsum_congr
  intro k
  ring

/-- Normalizing at the radius changes the argument of the tilt mean by that radius. -/
theorem tiltMean_normalized {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (s : ℝ) :
    tiltMean (stepWeights bd.law) s = tiltMean w ((ρ : ℝ) * s) := by
  let M := (stepTotalMass (tilt w 1 ρ)).toReal
  have hM : M ≠ 0 := (ENNReal.toReal_pos bd.mass_ne_zero bd.mass_ne_top).ne'
  have hatom (k : ℕ) : (bd.law k).toReal = (w k : ℝ) * (ρ : ℝ) ^ k / M := by
    rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
      normalizedStepLaw_apply, ENNReal.toReal_div, ENNReal.coe_toReal]
    simp only [tilt, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one]
    rw [one_mul, mul_comm]
  have hnum : (∑' k : ℕ, (k : ℝ) * (bd.law k).toReal * s ^ k) =
      (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * ((ρ : ℝ) * s) ^ k) / M := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro k
    rw [hatom, mul_pow]
    ring
  have hden : (∑' k : ℕ, (bd.law k).toReal * s ^ k) =
      (∑' k : ℕ, (w k : ℝ) * ((ρ : ℝ) * s) ^ k) / M := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro k
    rw [hatom, mul_pow]
    ring
  unfold tiltMean
  simp only [stepWeights, ENNReal.coe_toNNReal_eq_toReal]
  rw [hnum, hden, div_div_div_cancel_right₀ hM]

end BiconditionedTreesMaps.LukaNegative
