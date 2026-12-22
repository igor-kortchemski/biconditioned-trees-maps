module

public import BiconditionedTreesMaps.Proofs.MapsTransfer
public import BiconditionedTreesMaps.Proofs.LukaBulk
import BGW.Probability.BridgeConvergence.LargeEndpointLLTAux

/-! Generating-function identities at a bulk mobile tilt. -/

public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence Set Filter
open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps.MapsBulk

open MapsTransfer BulkLLT

/-- The two formulations of a positive interior tilt coincide. -/
theorem interior_iff {q : ℕ → ℝ≥0} {b : ℝ} :
    MapInterior q b ↔ InteriorTilt (mapMobileTheta q) b := by
  unfold MapInterior InteriorTilt
  rw [radius_eq]

/-- At each interior argument the leaf rate and the factorial-moment scale
agree with the corresponding map generating-function expressions. -/
theorem interior_identities {q : ℕ → ℝ≥0} {b : ℝ}
    (hb : InteriorTilt (mapMobileTheta q) b) :
    mapA q b = lukaLeafRate (mapMobileTheta q) b ∧
    (tiltedRawSecond (mapMobileTheta q) b - tiltMean (mapMobileTheta q) b) /
      tiltMean (mapMobileTheta q) b =
        b * deriv (deriv (mapGeneratingReal q)) b / deriv (mapGeneratingReal q) b := by
  let θ := mapMobileTheta q
  let P := FormalMultilinearSeries.ofScalars ℂ (fun k => (θ k : ℂ))
  obtain ⟨ρ, hbρ, hρP⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb.2
  have hb' : b < (ρ : ℝ) := (ENNReal.ofReal_lt_coe_iff hb.1.le).mp hbρ
  have hρ : (0 : ℝ) < ρ := hb.1.trans hb'
  have hF (a : ℂ) (ha : ‖a‖ < (ρ : ℝ)) :
      HasSum (fun k : ℕ => (θ k : ℂ) * a ^ k) (mapGenerating q a) := by
    apply Summable.hasSum
    have hpa : ‖a‖ₑ < P.radius := (by exact_mod_cast ha : ‖a‖ₑ < (ρ : ℝ≥0∞)).trans hρP
    apply (P.summable_norm_mul_pow hpa).of_norm_bounded
    intro k
    simp [P, norm_pow]
  have hc : HasFPowerSeriesOnBall (mapGenerating q) P 0 (ρ : ℝ≥0∞) := by
    refine ⟨hρP.le, by exact_mod_cast hρ, ?_⟩
    intro x hx
    rw [Metric.eball, mem_ofPred_eq, edist_zero_right] at hx
    simpa [P, FormalMultilinearSeries.ofScalars_apply_eq, zero_add, mul_comm] using hF x (by exact_mod_cast hx)
  let U := Metric.eball (0 : ℂ) (ρ : ℝ≥0∞)
  have han : AnalyticOnNhd ℂ (mapGenerating q) U := hc.analyticOnNhd
  have hU : (b : ℂ) ∈ U := by
    change edist (b : ℂ) 0 < _
    rw [edist_zero_right]
    exact_mod_cast (show ‖(b : ℂ)‖ < (ρ : ℝ) by simpa [abs_of_pos hb.1] using hb')
  have hEv : ∀ᶠ z : ℝ in 𝓝 b, (z : ℂ) ∈ U :=
    Complex.continuous_ofReal.continuousAt.eventually (Metric.isOpen_eball.mem_nhds hU)
  have hDeriv : deriv (mapGeneratingReal q) =ᶠ[𝓝 b]
      fun z : ℝ => (deriv (mapGenerating q) (z : ℂ)).re := by
    filter_upwards [hEv] with z hz
    exact (han _ hz).differentiableAt.hasDerivAt.real_of_complex.deriv
  have hD₁ := hDeriv.eq_of_nhds
  have hD₂ : deriv (deriv (mapGeneratingReal q)) b =
      (deriv (deriv (mapGenerating q)) (b : ℂ)).re :=
    hDeriv.deriv_eq.trans ((han.deriv _ hU).differentiableAt.hasDerivAt.real_of_complex.deriv)
  have h₁ := hasSum_descFactorial_real_of_hasSum_ball (fun k => (θ k : ℝ))
    (mapGenerating q) hρ hF hb.1 hb' 1
  have h₂ := hasSum_descFactorial_real_of_hasSum_ball (fun k => (θ k : ℝ))
    (mapGenerating q) hρ hF hb.1 hb' 2
  simp only [Nat.descFactorial_one, pow_one, iteratedDeriv_one, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hD₁] at h₁
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one] at h₂
  simp only [Complex.mul_re, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hD₂] at h₂
  have hraw : HasSum (fun k : ℕ => (k : ℝ)^2 * (θ k : ℝ) * b^k)
      (b^2 * deriv (deriv (mapGeneratingReal q)) b + b * deriv (mapGeneratingReal q) b) := by
    convert h₂.add h₁ using 1
    ext k
    rw [Nat.cast_descFactorial_two]
    ring
  have hG : (weightPGF θ (b : ℂ)).re = mapGeneratingReal q b := rfl
  have hGsum := (weightPGF_re_eq_tsum θ b).symm.trans hG
  have hGpos : 0 < mapGeneratingReal q b :=
    weightPGF_re_pos θ hb.1 hb.2 ⟨0, by simp [θ, mapMobileTheta]⟩
  constructor
  · unfold mapA lukaLeafRate tiltMean
    change _ = 1 - (1 - (θ 0 : ℝ) / (weightPGF θ (b : ℂ)).re) /
      ((∑' k : ℕ, (k : ℝ) * (θ k : ℝ) * b ^ k) / ∑' k : ℕ, (θ k : ℝ) * b ^ k)
    rw [hG, hGsum, h₁.tsum_eq, show (θ 0 : ℝ) = 1 by simp [θ, mapMobileTheta]]
    by_cases hz : b * deriv (mapGeneratingReal q) b = 0
    · simp [hz]
    · field_simp [hz, hGpos.ne']
  · change (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b = _
    rw [tiltedRawSecond, weightPGF_re_eq_tsum, tiltMean, hGsum, h₁.tsum_eq, hraw.tsum_eq]
    rw [← sub_div, add_sub_cancel_right]
    by_cases hz : deriv (mapGeneratingReal q) b = 0
    · simp [hz]
    · field_simp [hb.1.ne', hz, hGpos.ne']

end BiconditionedTreesMaps.MapsBulk
