module

public import BiconditionedTreesMaps.Proofs.LukaNegativeRows
import BiconditionedTreesMaps.Proofs.LukaBoundarySquareScale
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Matching the original leaf fraction and the compressed bridge endpoint. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.StableTrees.Attraction
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaNegative

open LukaBoundary LukaBoundaryCompress

/-- Compressing the weights sends an interior tilt argument to its span power. -/
theorem tiltMean_compress {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    {i d : ℕ} (hd : 0 < d) (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j)
    (hspan : WeightSpanOne (compressWeights w i d)) {q : ℝ} (hq : InteriorTilt w q) :
    tiltMean w q = i + (d : ℝ) * tiltMean (compressWeights w i d) (q ^ d) := by
  classical
  let f (j : ℕ) := i + d * j
  let wc := compressWeights w i d
  let a (j : ℕ) := (wc j : ℝ) * (q ^ d) ^ j
  have hf : Function.Injective f := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  have he (g : ℕ → ℝ) : ∑' k : ℕ, (w k : ℝ) * q ^ k * g k =
      ∑' j, (w (f j) : ℝ) * q ^ f j * g (f j) := by
    let B (k : ℕ) := (w k : ℝ) * q ^ k * g k
    have hB : Function.support B ⊆ range f := by
      intro k hk
      have hw : w k ≠ 0 := fun h => hk (by simp [B, h])
      obtain ⟨j, hj⟩ := hs k (pos_iff_ne_zero.mpr hw)
      exact ⟨j, hj.symm⟩
    change (∑' k, B k) = ∑' j, B (f j)
    rw [← tsum_subtype_eq_of_support_subset hB]
    exact ((Equiv.ofInjective f hf).tsum_eq (fun k : range f => B k)).symm
  have hr : ENNReal.ofReal (q ^ d) < weightRadius wc := by
    have hqρ := hq.2
    rw [bd.radius_eq, ENNReal.ofReal_lt_coe_iff hq.1.le] at hqρ
    rw [(boundaryStep_compressWeights bd hd hs).radius_eq,
      ENNReal.ofReal_lt_coe_iff (pow_nonneg hq.1.le _), NNReal.coe_pow]
    exact pow_lt_pow_left₀ hqρ hq.1.le hd.ne'
  have ha := BulkLLT.summable_weight_pow wc (pow_pos hq.1 d) hr
  have hja : Summable (fun j : ℕ => (j : ℝ) * a j) := by
    simpa only [a, pow_one, mul_assoc] using
      BulkLLT.summable_weight_pow_mul_pow wc 1 (pow_pos hq.1 d) hr
  have hden : 0 < ∑' j, a j := by
    simpa only [a, BulkLLT.weightPGF_re_eq_tsum] using BulkLLT.weightPGF_re_pos wc
      (pow_pos hq.1 d) hr (BulkLLT.exists_pos_weight_of_weightSpanOne hspan)
  have hdens : (∑' k : ℕ, (w k : ℝ) * q ^ k) = q ^ i * ∑' j, a j := by
    rw [← tsum_mul_left]
    calc
      _ = ∑' j, (w (f j) : ℝ) * q ^ f j := by simpa only [mul_one] using he (fun _ => 1)
      _ = _ := by
        apply tsum_congr
        intro j
        simp only [f, a, wc, compressWeights, pow_add, pow_mul]
        ring
  have hnum : (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k) =
        q ^ i * ((i : ℝ) * ∑' j, a j) + q ^ i * ((d : ℝ) * ∑' j : ℕ, (j : ℝ) * a j) := by
    calc
      _ = ∑' j, (w (f j) : ℝ) * q ^ f j * (f j : ℝ) := by
        rw [← he (fun j => (j : ℝ))]
        apply tsum_congr
        intro j
        ring
      _ = q ^ i * ∑' j, ((i : ℝ) * a j + (d : ℝ) * ((j : ℝ) * a j)) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro j
        simp only [f, a, wc, compressWeights, Nat.cast_add, Nat.cast_mul, pow_add, pow_mul]
        ring
      _ = _ := by
        rw [(ha.mul_left _).tsum_add (hja.mul_left _), tsum_mul_left, tsum_mul_left, mul_add]
  have hcomp : tiltMean wc (q ^ d) = (∑' j : ℕ, (j : ℝ) * a j) / ∑' j, a j := by
    unfold tiltMean
    simp only [a, mul_assoc]
  rw [show compressWeights w i d = wc from rfl, hcomp]
  unfold tiltMean
  rw [hdens, hnum, ← mul_add, mul_div_mul_left _ _ (pow_pos hq.1 i).ne', add_div,
    mul_div_cancel_right₀ _ hden.ne', mul_div_assoc]

/-- Pull a compressed relative tilt back to the original boundary. -/
noncomputable def uncompressTilt (d : ℕ) (u : ℝ) : ℝ := 1 - (1 - u) ^ (1 / (d : ℝ))

theorem uncompressTilt_mem {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    uncompressTilt d u ∈ Ioo 0 1 := by
  have h0 := sub_pos.mpr hu.2
  have hp : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  exact ⟨sub_pos.mpr (Real.rpow_lt_one h0.le (sub_lt_self _ hu.1) hp),
    sub_lt_self _ (Real.rpow_pos_of_pos h0 _)⟩

theorem uncompressTilt_pow {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (1 - uncompressTilt d u) ^ d = 1 - u := by
  rw [uncompressTilt, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hu.2).le,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]

/-- The pullback divides the tilt distance by the span to first order. -/
theorem tendsto_uncompressTilt_div (d : ℕ) :
    Tendsto (fun u => uncompressTilt d u / u) (𝓝[>] 0) (𝓝 (1 / (d : ℝ))) := by
  have hp := Real.hasDerivAt_rpow_const (x := 1) (p := 1 / (d : ℝ))
    (Or.inl one_ne_zero)
  have hs := hasDerivAt_iff_tendsto_slope.mp hp
  simp only [Real.one_rpow, mul_one] at hs
  have ht := (hs.mono_left (nhdsWithin_mono _ (fun _ hx => ne_of_lt hx))).comp one_sub_tendsto_left
  refine ht.congr (fun u => ?_)
  simp only [Function.comp_apply, slope_def_field, sub_sub_cancel_left, Real.one_rpow,
    uncompressTilt, div_neg]
  ring

/-- Mean matching is stable under adding a fixed constant to a large negative
endpoint deviation. The reciprocal deficit at the matched row gives its
length divided by its square-sum scale. -/
theorem matched_tilt_comparison {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    (hspan : WeightSpanOne w) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {Δ : ℕ → ℝ}
    (hdev : Tendsto Δ atTop atBot)
    (hsub : Tendsto (fun j => Δ j / N j) atTop (𝓝 0)) (b : ℝ) :
    let m := mean (stepIntegerMeasure bd.law)
    let e (j : ℕ) := relativeTilt w ρ (m + Δ j / N j)
    let e' (j : ℕ) := relativeTilt w ρ (m + (Δ j + b) / N j)
    (∀ᶠ j in atTop, tiltMean w ((ρ : ℝ) * (1 - e j)) = m + Δ j / N j ∧
      tiltMean w ((ρ : ℝ) * (1 - e' j)) = m + (Δ j + b) / N j) ∧
    Tendsto e atTop (𝓝[>] 0) ∧ Tendsto e' atTop (𝓝[>] 0) ∧
    Tendsto (fun j => e' j / e j) atTop (𝓝 1) ∧
    Tendsto (fun j => (N j : ℝ) / (|Δ j| / e j)) atTop
      (𝓝 (if FiniteSecondMoment bd.law then (variance (stepIntegerMeasure bd.law))⁻¹ else 0)) := by
  classical
  intro m e e'
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
  have hsmall := hsub.add ((tendsto_const_nhds (x := b)).div_atTop hn)
  rw [add_zero] at hsmall
  have hsmall' : Tendsto (fun j => (Δ j + b) / N j) atTop (𝓝 0) :=
    hsmall.congr fun j => (add_div ..).symm
  have hlim := hsub.const_add m
  have hlim' := hsmall'.const_add m
  simp only [add_zero] at hlim hlim'
  have hp := hst.1.2.2.1
  have gmatch := eventually_relativeTilt_matches bd hspan hp hlim (by
    filter_upwards [hdev.eventually_lt_atBot 0, hn.eventually_gt_atTop 0] with j hj hjN
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos hj hjN))
  have gmatch' := eventually_relativeTilt_matches bd hspan hp hlim' (by
    filter_upwards [hdev.eventually_lt_atBot (-b), hn.eventually_gt_atTop 0] with j hj hjN
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (by linarith) hjN))
  have hf : ∀ᶠ j in atTop, meanDeficit bd.law (e j) = -(Δ j / N j) := by
    filter_upwards [gmatch] with j hj
    rw [meanDeficit, tiltMean_normalized bd]
    change m - tiltMean w ((ρ : ℝ) * (1 - e j)) = _
    rw [hj]
    ring
  have hf' : ∀ᶠ j in atTop, meanDeficit bd.law (e' j) = -((Δ j + b) / N j) := by
    filter_upwards [gmatch'] with j hj
    rw [meanDeficit, tiltMean_normalized bd]
    change m - tiltMean w ((ρ : ℝ) * (1 - e' j)) = _
    rw [hj]
    ring
  have he := relative_tilt_tendsto bd hspan hp
    (Eventually.of_forall fun j => relativeTilt_mem w ρ (m + Δ j / N j))
    (by simpa only [neg_zero] using hsub.neg.congr' (hf.mono fun _ h => h.symm))
  have he' := relative_tilt_tendsto bd hspan hp
    (Eventually.of_forall fun j => relativeTilt_mem w ρ (m + (Δ j + b) / N j))
    (by simpa only [neg_zero] using hsmall'.neg.congr' (hf'.mono fun _ h => h.symm))
  have hratio : Tendsto (fun j => meanDeficit bd.law (e' j) / meanDeficit bd.law (e j))
      atTop (𝓝 1) := by
    have hh := ((tendsto_const_nhds (x := b)).div_atBot hdev).const_add (1 : ℝ)
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hf, hf', hdev.eventually_lt_atBot 0, hn.eventually_gt_atTop 0]
      with j hfj hfj' hj hjN
    change (0 : ℝ) < N j at hjN
    rw [hfj, hfj', neg_div_neg_eq, div_div_div_cancel_right₀ hjN.ne', add_div, div_self hj.ne]
  have hreg (c : ℝ) (hc : 0 < c) : Tendsto (fun u =>
      meanDeficit bd.law (c * u) / meanDeficit bd.law u) (𝓝[>] 0) (𝓝 (c ^ (α - 1))) := by
    by_cases hfin : FiniteSecondMoment bd.law
    · exact meanDeficit_regular_finite hp hst.1.2.2.2.2 hfin (variance_pos_of_norming hr hfin) hc
    · exact meanDeficit_regular_infinite (zero_lt_one.trans hst.1.1) hp hst.1.2.2.2.2
        (tendsto_quadratic_div_remainder bd hst hfin) hc
  have hpos : ∀ᶠ j in atTop, 0 < e j ∧ e' j ∈ Ioo 0 1 ∧ 0 < meanDeficit bd.law (e j) := by
    filter_upwards [hf, hdev.eventually_lt_atBot 0, hn.eventually_gt_atTop 0] with j hfj hj hjN
    exact ⟨(relativeTilt_mem ..).1, relativeTilt_mem .., by
      rw [hfj]; exact neg_pos.mpr (div_neg_of_neg_of_pos hj hjN)⟩
  have hclose := tendsto_tilt_ratio_of_deficit_ratio (sub_pos.mpr hst.1.1)
    (strictMono_meanDeficit bd hspan).monotoneOn (he.mono_right nhdsWithin_le_nhds) hpos
    (fun c hc => (hreg c hc).comp he) hratio
  refine ⟨gmatch.and gmatch', he, he', hclose, ?_⟩
  have hscale : Tendsto (fun u => u / meanDeficit bd.law u) (𝓝[>] 0)
      (𝓝 (if FiniteSecondMoment bd.law then (variance (stepIntegerMeasure bd.law))⁻¹ else 0)) := by
    by_cases hfin : FiniteSecondMoment bd.law
    · simp only [hfin, ↓reduceIte]
      simpa only [inv_div] using
        (tendsto_meanDeficit_div_finite hp hst.1.2.2.2.2 hfin).inv₀
          (variance_pos_of_norming hr hfin).ne'
    · simpa only [hfin, ↓reduceIte] using tendsto_meanDeficit_div_infinite
        (zero_lt_one.trans hst.1.1) hp hst.1.2.2.2.2 (tendsto_quadratic_div_remainder bd hst hfin)
  refine (hscale.comp he).congr' ?_
  filter_upwards [hf, hdev.eventually_lt_atBot 0, hn.eventually_gt_atTop 0] with j hfj hj hjN
  change e j / meanDeficit bd.law (e j) = (N j : ℝ) / (|Δ j| / e j)
  rw [hfj, abs_of_neg hj, ← neg_div, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm (e j)]

end BiconditionedTreesMaps.LukaNegative
