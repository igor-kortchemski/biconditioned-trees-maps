module

public import BiconditionedTreesMaps.Proofs.MapsStableGaussian
import BGW.Probability.BridgeConvergence.LargeEndpointLLTAux
import Mathlib.Analysis.Complex.RealDeriv

/-! Boundary tilt matching and finite-variance scale comparison. -/

public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Classical

namespace BiconditionedTreesMaps.MapsStable

open MapsTransfer LukaBoundary LukaBoundaryCompress LukaNegative

/-- The two formulations of the interior tilt domain agree. -/
theorem mapInterior_iff {q : ℕ → ℝ≥0} {z : ℝ} :
    MapInterior q z ↔ InteriorTilt (mapMobileTheta q) z := by
  unfold MapInterior InteriorTilt
  rw [radius_eq]

/-- At a positive interior argument the tree leaf rate is the map function A. -/
theorem mapA_eq_leafRate {q : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep (mapMobileTheta q) ρ) {z : ℝ}
    (hz : InteriorTilt (mapMobileTheta q) z) :
    mapA q z = lukaLeafRate (mapMobileTheta q) z := by
  let θ := mapMobileTheta q
  let P := FormalMultilinearSeries.ofScalars ℂ (fun k => (θ k : ℂ))
  have hr : P.radius = (ρ : ℝ≥0∞) := b.radius_eq
  have hρ : (0 : ℝ) < ρ := b.radius_pos
  have hzρ : z < (ρ : ℝ) := by
    have hh := hz.2
    rwa [b.radius_eq, ENNReal.ofReal_lt_coe_iff hz.1.le] at hh
  have hF (a : ℂ) (ha : ‖a‖ < (ρ : ℝ)) :
      HasSum (fun k : ℕ => (θ k : ℂ) * a ^ k) (mapGenerating q a) := by
    apply Summable.hasSum
    have hpa : ‖a‖ₑ < P.radius := by
      rw [hr]
      exact_mod_cast ha
    apply (P.summable_norm_mul_pow hpa).of_norm_bounded
    intro k
    simp [P, norm_pow]
  have hc : HasFPowerSeriesOnBall (mapGenerating q) P 0 (ρ : ℝ≥0∞) := by
    refine ⟨hr.ge, by exact_mod_cast b.radius_pos, ?_⟩
    intro x hx
    rw [Metric.eball, mem_ofPred_eq, edist_zero_right] at hx
    simpa [P, FormalMultilinearSeries.ofScalars_apply_eq, zero_add, mul_comm] using hF x (by exact_mod_cast hx)
  have hzMem : (z : ℂ) ∈ Metric.eball (0 : ℂ) (ρ : ℝ≥0∞) := by
    rw [Metric.eball, mem_ofPred_eq, edist_zero_right]
    exact_mod_cast (show ‖(z : ℂ)‖ < (ρ : ℝ) by simpa [abs_of_pos hz.1] using hzρ)
  have hdiff : DifferentiableAt ℂ (mapGenerating q) (z : ℂ) :=
    (hc.differentiableOn _ hzMem).differentiableAt (Metric.isOpen_eball.mem_nhds hzMem)
  have hD : deriv (mapGeneratingReal q) z = (deriv (mapGenerating q) (z : ℂ)).re :=
    hdiff.hasDerivAt.real_of_complex.deriv
  have hsum := (hasSum_descFactorial_real_of_hasSum_ball (fun k => (θ k : ℝ))
    (mapGenerating q) hρ hF hz.1 hzρ 1).tsum_eq
  simp only [Nat.descFactorial_one, pow_one, iteratedDeriv_one, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsum
  have hpos : 0 < mapGeneratingReal q z :=
    BulkLLT.weightPGF_re_pos θ hz.1 hz.2 ⟨0, by simp [θ, mapMobileTheta]⟩
  have hPG : (weightPGF θ (z : ℂ)).re = mapGeneratingReal q z := rfl
  have hFsum := (BulkLLT.weightPGF_re_eq_tsum θ z).symm.trans hPG
  unfold mapA lukaLeafRate tiltMean
  change _ = 1 - (1 - (θ 0 : ℝ) / (weightPGF θ (z : ℂ)).re) /
    ((∑' k : ℕ, (k : ℝ) * (θ k : ℝ) * z ^ k) / ∑' k : ℕ, (θ k : ℝ) * z ^ k)
  rw [hPG, hFsum]
  rw [hD, hsum, show (θ 0 : ℝ) = 1 by simp [θ, mapMobileTheta]]
  by_cases h : z * (deriv (mapGenerating q) (z : ℂ)).re = 0
  · simp [h]
  · field_simp [h, hpos.ne']

/-- Asymptotics for a tilt selected by matching the leaf proportion. -/
theorem matched_leaf_tilt_limits {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (b : BoundaryStep θ ρ)
    {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ} (hst : BoundaryStableStep b.law α L)
    (hr : StableNorming b.law α L r)
    {n K : ℕ → ℕ} (h : CompatibleLukaSizes θ n K) (hn : Tendsto n atTop atTop)
    (hdev : Tendsto (fun j => lukaLeafDeviation b.law (n j) (K j) / r (n j)) atTop atBot)
    (hsub : Tendsto (fun j => lukaLeafDeviation b.law (n j) (K j) / n j) atTop (𝓝 0))
    {ε : ℕ → ℝ} (hmatch : ∀ᶠ j in atTop, ε j ∈ Ioo 0 1 ∧
      lukaLeafRate θ ((ρ : ℝ) * (1 - ε j)) = (K j : ℝ) / n j) :
    let v := fun j => |lukaLeafDeviation b.law (n j) (K j)| / ε j
    let C := lukaNegativeConstant b.law α
    0 < C ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto v atTop atTop ∧
      (FiniteSecondMoment b.law →
        Tendsto (fun j => C * v j / (n j : ℝ))
          atTop (𝓝 ((variance (stepIntegerMeasure b.law) +
            mean (stepIntegerMeasure b.law) ^ 2 - mean (stepIntegerMeasure b.law)) /
            mean (stepIntegerMeasure b.law)))) := by
  intro v C
  let δ := lukaComplement b.law
  let N := fun j => n j - K j
  let dev := fun j => lukaLeafDeviation b.law (n j) (K j)
  have hint := hst.1.2.2.1
  have hδ := (nonnegative_boundary_proportions b hint).1
  obtain ⟨hfrac, _, hN⟩ := sublinear_proportions h b hn hint hsub
  have hNR := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hN
  have hdtop : Tendsto dev atTop atBot := by
    refine (hdev.atBot_mul_atTop₀ (hr.1.comp hn)).congr' ?_
    filter_upwards [(hr.1.comp hn).eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ hj.ne'
  obtain ⟨i, d, hd, hs, hspan, _⟩ := exists_spanOne_nonnegativeLukaWeights b
  let b' := boundaryStep_nonnegativeLukaWeights b
  let c := boundaryStep_compressWeights b' hd hs
  have ⟨hc, hrc⟩ := boundaryStableStep_and_norming_compressed b hst hr hd hs
  let η (j : ℕ) := 1 - (1 - ε j) ^ d
  have hη : ∀ᶠ j in atTop, η j ∈ Ioo 0 1 := by
    filter_upwards [hmatch] with j hj
    have hp : 0 < 1 - ε j := sub_pos.mpr hj.1.2
    have hlt : 1 - ε j < 1 := sub_lt_self _ hj.1.1
    exact ⟨sub_pos.mpr (pow_lt_one₀ hp.le hlt hd.ne'), sub_lt_self _ (pow_pos hp _)⟩
  let Δ := fun j => dev j / (δ * (d : ℝ))
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hΔ := hdtop.atBot_div_const (mul_pos hδ.1 hdR)
  have hΔsub : Tendsto (fun j => Δ j / N j) atTop (𝓝 0) := by
    have ht := (hsub.div hfrac hδ.1.ne').div_const (δ * (d : ℝ))
    simp only [zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with j hj
    have hjn : (0 : ℝ) < n j := Nat.cast_pos.mpr (by omega)
    change (dev j / n j / ((N j : ℝ) / n j)) / (δ * (d : ℝ)) = _
    rw [div_div_div_cancel_right₀ hjn.ne', div_right_comm]
  obtain ⟨hsel, hlim, _, _, hscale⟩ :=
    matched_tilt_comparison c hspan hc hrc hN hΔ hΔsub 0
  have heq : ∀ᶠ j in atTop, relativeTilt (compressWeights (nonnegativeLukaWeights θ) i d)
      (ρ ^ d : ℝ≥0) (mean (stepIntegerMeasure c.law) + Δ j / N j) = η j := by
    filter_upwards [hmatch, hη, hNR.eventually_gt_atTop 0] with j hm he hNj
    change (0 : ℝ) < (N j : ℝ) at hNj
    apply relativeTilt_eq_of_match c hspan he
    let z := (ρ : ℝ) * (1 - ε j)
    have hz : InteriorTilt (nonnegativeLukaWeights θ) z := interior_relative b' hm.1
    have hzθ : InteriorTilt θ z := interior_relative b hm.1
    have hmean : tiltMean (nonnegativeLukaWeights θ) z = (K j : ℝ) / N j := by
      have hh := hm.2
      rw [lukaLeafRate_eq_of_tiltMean b hzθ] at hh
      have hsum : (n j : ℝ) = (N j : ℝ) + K j := by
        dsimp [N]
        rw [Nat.cast_sub (h j).2.1]
        ring
      rw [hsum] at hh
      have hn' : 0 < (N j : ℝ) + K j := add_pos_of_pos_of_nonneg hNj (Nat.cast_nonneg _)
      have hnz : 1 + tiltMean (nonnegativeLukaWeights θ) z ≠ 0 := by
        intro hz'
        rw [hz', div_zero, sub_zero, eq_div_iff hn'.ne'] at hh
        linarith
      field_simp [hnz, hn'.ne'] at hh
      apply (eq_div_iff hNj.ne').2
      linarith
    have hmean' := tiltMean_compress b' hd hs hspan hz
    have hzpow : z ^ d = ((ρ ^ d : ℝ≥0) : ℝ) * (1 - η j) := by
      simp only [z, η, sub_sub_cancel, NNReal.coe_pow, mul_pow]
    rw [hmean, hzpow] at hmean'
    have hμ := mean_map_affine c.law i d (mean_compressed_nonleaf b hint hd hs).1
    have hnonleaf := (nonnegative_boundary_proportions b hint).2
    change mean (stepIntegerMeasure b'.law) = (1 - δ) / δ at hnonleaf
    rw [map_boundaryStep_compressWeights b' hd hs, hnonleaf] at hμ
    have hμ' : (d : ℝ) * mean (stepIntegerMeasure c.law) = (1 - δ) / δ - i := by
      linarith only [hμ]
    apply (mul_left_cancel₀ hdR.ne')
    have ht : (d : ℝ) * tiltMean (compressWeights (nonnegativeLukaWeights θ) i d)
        ((ρ ^ d : ℝ≥0) * (1 - η j)) =
        (K j : ℝ) / N j - i := by linarith only [hmean']
    rw [ht, mul_add, hμ']
    have hNcast : (N j : ℝ) = (n j : ℝ) - K j := Nat.cast_sub (h j).2.1
    change _ = _ + (d : ℝ) * ((((K j : ℝ) - (1 - δ) * n j) / (δ * (d : ℝ))) / N j)
    field_simp [hδ.1.ne', hdR.ne', hNj.ne']
    rw [hNcast]
    linear_combination -(K j : ℝ) * mul_inv_cancel₀ hδ.1.ne'
  have hηlim : Tendsto η atTop (𝓝[>] 0) := hlim.congr' heq
  have hεη : ∀ᶠ j in atTop, ε j = uncompressTilt d (η j) := by
    filter_upwards [hmatch] with j hj
    unfold uncompressTilt η
    rw [sub_sub_cancel, ← Real.rpow_natCast_mul (sub_nonneg.mpr hj.1.2.le),
      mul_one_div_cancel (ne_of_gt hdR), Real.rpow_one, sub_sub_cancel]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    apply Tendsto.congr' (hεη.mono fun _ h => h.symm) ?_
    have hh : ContinuousAt (fun e : ℝ => (1 - e) ^ (1 / (d : ℝ))) 0 :=
      (continuousAt_const.sub continuous_id.continuousAt).rpow_const (by simp)
    have ht : Tendsto (uncompressTilt d) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have ht' := hh.tendsto.const_sub 1
      simp only [sub_zero, Real.one_rpow, sub_self] at ht'
      exact ht'.congr fun x => by rw [uncompressTilt]
    exact ht.comp (hηlim.mono_right nhdsWithin_le_nhds)
  have hv : Tendsto v atTop atTop := by
    have hh := (tendsto_neg_atBot_atTop.comp hdtop).congr' ((hdtop.eventually_lt_atBot 0).mono
      fun _ h => (abs_of_neg h).symm)
    refine tendsto_atTop_mono' _ ?_ hh
    filter_upwards [hmatch] with j hj
    exact le_div_self (abs_nonneg _) hj.1.1 hj.1.2.le
  have hcf := finiteSecondMoment_compressed_nonleaf_iff b hd hs
  have hW (hfin : FiniteSecondMoment b.law) :
      0 < variance (stepIntegerMeasure c.law) := variance_pos_of_norming hrc (hcf.mpr hfin)
  let mapsStableTiltProbability := stepIntegerMeasure_isProbability b.law
  have hαtwo (hfin : FiniteSecondMoment b.law) : α = 2 :=
    hst.1.2.2.2.2.eq_two_of_integrable_sq (stepIntegerMeasure_natural b.law) hfin
  have hC : 0 < C := by
    by_cases hfin : FiniteSecondMoment b.law
    · rw [show C = lukaNegativeConstant b.law 2 by simp only [C, hαtwo hfin]]
      exact (finite_scale_constants b hint hfin hd hs (hW hfin)).1
    · simp [C, lukaNegativeConstant, hfin, div_pos (sub_pos.mpr hst.1.1) hδ.1]
  refine ⟨hC, hεlim, hv, fun hfin => ?_⟩
  let U := (d : ℝ) ^ 2 * variance (stepIntegerMeasure c.law)
  have hU : 0 < U := mul_pos (sq_pos_of_pos hdR) (hW hfin)
  have hL : Tendsto (fun j => (N j : ℝ) / (|Δ j| / η j)) atTop
      (𝓝 (variance (stepIntegerMeasure c.law))⁻¹) := by
    simp only [hcf.mpr hfin, ↓reduceIte] at hscale
    refine hscale.congr' ?_
    filter_upwards [heq] with j hj
    rw [hj]
  have hratio : Tendsto (fun j => ε j / η j) atTop (𝓝 (1 / (d : ℝ))) :=
    ((tendsto_uncompressTilt_div d).comp hηlim).congr' (hεη.mono fun j hj => by
      change uncompressTilt d (η j) / η j = ε j / η j
      rw [hj])
  have hvN : Tendsto (fun j => v j / (n j : ℝ)) atTop (𝓝 (δ ^ 2 * U)) := by
    have ht := ((hL.inv₀ (inv_ne_zero (hW hfin).ne')).mul hfrac).div hratio
      (one_div_ne_zero hdR.ne')
    have ht := ht.const_mul (δ * (d : ℝ))
    rw [inv_inv] at ht
    have hlim : δ * (d : ℝ) * (variance (stepIntegerMeasure c.law) * δ / (1 / (d : ℝ))) = δ ^ 2 * U := by
      dsimp [U]
      field_simp
    rw [hlim] at ht
    refine ht.congr' ?_
    filter_upwards [hNR.eventually_gt_atTop 0, hη, hmatch] with j hjN he hm
    change δ * (d : ℝ) * ((((N j : ℝ) / (|Δ j| / η j))⁻¹ *
      ((N j : ℝ) / n j)) / (ε j / η j)) = |dev j| / ε j / n j
    change (0 : ℝ) < (N j : ℝ) at hjN
    rw [inv_div, div_mul_div_cancel₀ hjN.ne']
    dsimp only [Δ]
    rw [abs_div, abs_of_pos (mul_pos hδ.1 hdR)]
    field_simp [hδ.1.ne', hdR.ne', he.1.ne', hm.1.1.ne']
    unfold δ
    ring
  have ht := hvN.const_mul C
  have hCeq := (finite_scale_constants b hint hfin hd hs (hW hfin)).2.1
  have hG := (gaussian_scale_constants b hint hfin hd hs).1
  change δ * U + (1 - δ) / δ = _ at hG
  change lukaNegativeConstant b.law 2 = 1 / δ + ((1 - δ) / δ) / (δ ^ 2 * U) at hCeq
  have he : C * (δ ^ 2 * U) = _ := calc
    _ = δ * U + (1 - δ) / δ := by
      rw [show C = lukaNegativeConstant b.law 2 by simp only [C, hαtwo hfin], hCeq]
      field_simp [hδ.1.ne', hU.ne']
    _ = _ := hG
  rw [he] at ht
  exact ht.congr fun j => (mul_div_assoc _ _ _).symm

end BiconditionedTreesMaps.MapsStable
