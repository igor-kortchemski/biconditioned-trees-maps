module

public import BiconditionedTreesMaps.Defs.MapsIIBoundary
public import BiconditionedTreesMaps.Proofs.MapsExampleAux
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

public section

set_option autoImplicit false

open BGW.Analysis.RegularVariation BGW.Probability.BridgeConvergence
open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps
namespace MapsExampleStable

noncomputable section

lemma endpoint_mobileTheta (k : ℕ) :
    mapMobileTheta (stableExampleMapWeights 2) k =
      if k = 0 then 1 else if k = 2 then 1 / 4 else 0 := by
  cases k with
  | zero => simp [mapMobileTheta]
  | succ k =>
    cases k with
    | zero => simp [mapMobileTheta, stableExampleMapWeights]
    | succ k =>
      cases k with
      | zero => norm_num [mapMobileTheta, stableExampleMapWeights]
      | succ k => simp [mapMobileTheta, stableExampleMapWeights]

lemma endpoint_mapGenerating (z : ℂ) :
    mapGenerating (stableExampleMapWeights 2) z = 1 + z ^ (2 : ℕ) / 4 := by
  unfold mapGenerating BGW.Probability.BridgeConvergence.weightPGF
  rw [tsum_eq_sum (s := {0, 2})]
  · norm_num [endpoint_mobileTheta]
    ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [endpoint_mobileTheta, hk.1, hk.2]

lemma endpoint_mapGeneratingReal (z : ℝ) :
    mapGeneratingReal (stableExampleMapWeights 2) z = 1 + z ^ (2 : ℕ) / 4 := by
  rw [mapGeneratingReal, endpoint_mapGenerating]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.add_re, Complex.one_re,
    Complex.ofReal_re, Complex.div_re, Complex.ofReal_im, zero_mul]
  norm_num
  ring

lemma endpoint_deriv : deriv (mapGeneratingReal (stableExampleMapWeights 2)) =
    fun z => z / 2 := by
  funext z
  rw [show mapGeneratingReal (stableExampleMapWeights 2) =
    fun x => 1 + x ^ (2 : ℕ) / 4 from funext endpoint_mapGeneratingReal]
  convert ((hasDerivAt_id z).pow 2).div_const 4 |>.const_add 1 |>.deriv using 1
  all_goals simp only [id_eq, Pi.pow_apply]
  all_goals ring

lemma endpoint_second_deriv : deriv (deriv (mapGeneratingReal (stableExampleMapWeights 2))) 2 = 1 / 2 := by
  rw [endpoint_deriv]
  simpa only [id_eq] using (hasDerivAt_id (2 : ℝ)).div_const 2 |>.deriv

lemma endpoint_not_spanOne : ¬ MapSpanOne (stableExampleMapWeights 2) := by
  intro h
  obtain ⟨a, b, ha, hb, hqa, hqb, hab⟩ := h 2 (by norm_num)
  have hwa : a = 2 := by
    by_contra ha2
    simp [stableExampleMapWeights, ha2] at hqa
  have hwb : b = 2 := by
    by_contra hb2
    simp [stableExampleMapWeights, hb2] at hqb
  exact hab (by rw [hwa, hwb])

lemma endpoint_radius : mapRadius (stableExampleMapWeights 2) = ∞ := by
  unfold mapRadius
  apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
  rw [FormalMultilinearSeries.ofScalars_eq_zero]
  simp [endpoint_mobileTheta, show k ≠ 0 by omega, show k ≠ 2 by omega]

lemma gamma_denominator_neg {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    Real.Gamma (1 - α) < 0 := by
  have hg := Real.Gamma_add_one (s := 1 - α) (by linarith)
  have hgpos : 0 < Real.Gamma (1 - α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [hg] at hgpos
  exact neg_of_mul_pos_right hgpos (by linarith)

lemma stable_weight_pos {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (k : ℕ) (hk : 2 ≤ k) : 0 < stableExampleMapWeights α k := by
  rw [stableExampleMapWeights, ite_eq_right hα₂.ne, ite_eq_left hk, Real.toNNReal_pos]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hg₁ := Real.Gamma_pos_of_pos (show 0 < (k : ℝ) - α by linarith)
  have hg₂ := Real.Gamma_pos_of_pos (show 0 < 1 / 2 + (k : ℝ) by linarith)
  have hnum : -Real.sqrt Real.pi < 0 := neg_neg_of_pos (Real.sqrt_pos.2 Real.pi_pos)
  have hden : 2 * Real.Gamma (1 - α) < 0 := by
    have := gamma_denominator_neg hα₁ hα₂
    linarith
  exact mul_pos (mul_pos (div_pos_of_neg_of_neg hnum hden)
    (pow_pos (by positivity) _)) (div_pos hg₁ hg₂)

lemma stable_weight_coe {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (k : ℕ) (hk : 2 ≤ k) : (stableExampleMapWeights α k : ℝ) =
      (-Real.sqrt Real.pi / (2 * Real.Gamma (1 - α))) *
        (1 / (4 * α)) ^ (k - 1) * (Real.Gamma ((k : ℝ) - α) /
          Real.Gamma (1 / 2 + (k : ℝ))) := by
  rw [stableExampleMapWeights, ite_eq_right hα₂.ne, ite_eq_left hk]
  have hp := stable_weight_pos hα₁ hα₂ k hk
  rw [stableExampleMapWeights, ite_eq_right hα₂.ne, ite_eq_left hk, Real.toNNReal_pos] at hp
  exact Real.coe_toNNReal _ hp.le

lemma stable_mobile_zero {α : ℝ} : (mapMobileTheta (stableExampleMapWeights α) 0 : ℝ) = 1 := by
  simp [mapMobileTheta]

lemma stable_mobile_one {α : ℝ} (hα₂ : α < 2) :
    (mapMobileTheta (stableExampleMapWeights α) 1 : ℝ) = 0 := by
  simp [mapMobileTheta, stableExampleMapWeights, hα₂.ne]

lemma stable_mobile_two {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    (mapMobileTheta (stableExampleMapWeights α) 2 : ℝ) * α ^ (2 : ℕ) =
      Ring.choose (α : ℝ) 2 := by
  have hg5 : Real.Gamma (1 / 2 + (2 : ℕ)) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (1 / 2 + (2 : ℕ) : ℝ) = 3 / 2 + 1 by norm_num]
    rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    rw [show Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring]
    ring
  norm_num [mapMobileTheta, stable_weight_coe hα₁ hα₂ 2 le_rfl, hg5]
  rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith : 1 - α ≠ 0)]
  rw [show Ring.choose (α : ℝ) 2 = α * (α - 1) / 2 by
    rw [Ring.choose_eq_smul]
    norm_num [descPochhammer]
    simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_one, npow_zero, one_smul, pow_one]
    ring]
  rw [show (5 / 2 : ℝ) = 1 / 2 + (2 : ℕ) by norm_num, hg5]
  have hg0 : Real.Gamma (1 - α) ≠ 0 := (gamma_denominator_neg hα₁ hα₂).ne
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hα0 : α ≠ 0 := by linarith
  field_simp [hg0, hpi, hα0]
  ring

lemma choose_succ_scaled (α : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose α (k + 1) = (α - k) * Ring.choose α k := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, nsmul_eq_mul, smul_eq_mul,
    mul_inv_rev]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma mobile_choose_succ_scaled (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1) - 1) k : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k - 1) (k - 1) : ℝ) := by
  have h₁ := MapsExample.two_mul_choose k
  have h₂ := MapsExample.two_mul_choose (k - 1)
  have hkc : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hkc] at h₂
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (Nat.succ_mul_centralBinom_succ k)
  have hc₁ := congrArg (fun n : ℕ => (n : ℝ)) h₁
  have hc₂ := congrArg (fun n : ℕ => (n : ℝ)) h₂
  push_cast at hc hc₁ hc₂
  rw [← hc₁, ← hc₂] at hc
  linear_combination hc / 2

lemma mapMobileTheta_stable_eq {α : ℝ} (k : ℕ) (hk : 1 ≤ k) :
    mapMobileTheta (stableExampleMapWeights α) k =
      Nat.choose (2 * k - 1) (k - 1) * stableExampleMapWeights α k := by
  cases k with
  | zero => simp at hk
  | succ n => rfl

lemma stable_weight_succ {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (k : ℕ) (hk : 2 ≤ k) :
    (stableExampleMapWeights α (k + 1) : ℝ) = (stableExampleMapWeights α k : ℝ) *
      (1 / (4 * α)) * (((k : ℝ) - α) / (1 / 2 + (k : ℝ))) := by
  have hnum : (k : ℝ) - α ≠ 0 := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpos : 0 < (k : ℝ) - α := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hden : (1 / 2 : ℝ) + k ≠ 0 := by positivity
  have hg1 : Real.Gamma (((k + 1 : ℕ) : ℝ) - α) =
      ((k : ℝ) - α) * Real.Gamma ((k : ℝ) - α) := by
    rw [show (((k + 1 : ℕ) : ℝ) - α) = ((k : ℝ) - α) + 1 by push_cast; ring]
    exact Real.Gamma_add_one hnum
  have hg2 : Real.Gamma (1 / 2 + ((k + 1 : ℕ) : ℝ)) =
      (1 / 2 + (k : ℝ)) * Real.Gamma (1 / 2 + (k : ℝ)) := by
    rw [show (1 / 2 + ((k + 1 : ℕ) : ℝ)) = (1 / 2 + (k : ℝ)) + 1 by push_cast; ring]
    exact Real.Gamma_add_one hden
  rw [stable_weight_coe hα₁ hα₂ (k + 1) (by omega), stable_weight_coe hα₁ hα₂ k hk]
  rw [hg1, hg2]
  simp only [Nat.add_sub_cancel]
  have hp : (1 / (4 * α)) ^ k = (1 / (4 * α)) ^ (k - 1) * (1 / (4 * α)) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hp]
  have hα0 : α ≠ 0 := by linarith
  have hGamma1 : Real.Gamma ((k : ℝ) - α) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  have hGamma2 : Real.Gamma (1 / 2 + (k : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgamma0 : Real.Gamma (1 - α) ≠ 0 := (gamma_denominator_neg hα₁ hα₂).ne
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp [hα0, hGamma1, hGamma2, hgamma0, hpi, hden]

lemma stable_mobile_succ_scaled {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (k : ℕ) (hk : 2 ≤ k) :
    ((k : ℝ) + 1) * (mapMobileTheta (stableExampleMapWeights α) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (1 / (4 * α)) *
        (((k : ℝ) - α) / (1 / 2 + (k : ℝ))) *
          (mapMobileTheta (stableExampleMapWeights α) k : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  rw [mapMobileTheta_stable_eq (k + 1) (by omega), mapMobileTheta_stable_eq k hk1]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, Nat.add_sub_cancel]
  rw [stable_weight_succ hα₁ hα₂ k hk]
  have hm := mobile_choose_succ_scaled k hk1
  linear_combination
    ((stableExampleMapWeights α k : ℝ) * (1 / (4 * α)) *
      (((k : ℝ) - α) / (1 / 2 + (k : ℝ)))) * hm

lemma stable_mobile_coefficient {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (k : ℕ) (hk : 2 ≤ k) :
    (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k =
      Ring.choose α k * (-1 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simpa using stable_mobile_two hα₁ hα₂
  | succ k hk ih =>
    have hm := stable_mobile_succ_scaled hα₁ hα₂ k hk
    have hc := choose_succ_scaled α k
    apply (mul_left_cancel₀ (show ((k : ℝ) + 1) ≠ 0 by positivity))
    rw [← mul_assoc, hm, pow_succ α k, pow_succ (-1 : ℝ) k]
    rw [show 2 * (2 * (k : ℝ) + 1) * (1 / (4 * α)) *
        (((k : ℝ) - α) / (1 / 2 + (k : ℝ))) *
          (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * (α ^ k * α) =
      (2 * (2 * (k : ℝ) + 1) * (1 / (4 * α)) *
        (((k : ℝ) - α) / (1 / 2 + (k : ℝ))) * α) *
          ((mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k) by ring]
    rw [ih]
    rw [show ((k : ℝ) + 1) * (Ring.choose α (k + 1) * ((-1 : ℝ) ^ k * -1)) =
      (((k : ℝ) + 1) * Ring.choose α (k + 1)) * ((-1 : ℝ) ^ k * -1) by ring, hc]
    have hα0 : α ≠ 0 := by linarith
    have hden : (1 / 2 : ℝ) + k ≠ 0 := by positivity
    field_simp [hα0, hden]
    ring

lemma stable_mobile_coefficient_complex {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (k : ℕ) (hk : 2 ≤ k) :
    (mapMobileTheta (stableExampleMapWeights α) k : ℂ) * (α : ℂ) ^ k =
      Ring.choose (α : ℂ) k * (-1 : ℂ) ^ k := by
  rw [← Complex.ofReal_choose]
  exact_mod_cast stable_mobile_coefficient hα₁ hα₂ k hk

lemma stable_hasSum {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (mapMobileTheta (stableExampleMapWeights α) n : ℂ) *
      ((α : ℂ) * z) ^ n / (α : ℂ))
      (z + (α : ℂ)⁻¹ * (1 - z) ^ (α : ℂ)) := by
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast (show α ≠ 0 by linarith)
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))).hasSum
    (show -z ∈ Metric.eball 0 1 by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      simpa using hz)
  have hscaled := h.mul_left (α : ℂ)⁻¹
  have hs : HasSum (fun n : ℕ => if n = 1 then z else 0) z := by
    apply hasSum_single 1
    intro n hn
    simp [hn]
  convert hscaled.add hs using 1
  · funext n
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    rcases eq_or_lt_of_le (Nat.zero_le n) with hn | hn
    · subst n
      simp [mapMobileTheta]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    by_cases hm : m = 0
    · subst m
      simp [mapMobileTheta, stableExampleMapWeights, hα₂.ne, hα0]
    have hk : 2 ≤ m + 1 := by omega
    have hc := stable_mobile_coefficient_complex hα₁ hα₂ (m + 1) hk
    simp only [ite_eq_right (show m + 1 ≠ 1 by omega), mul_pow]
    simp only [pow_succ] at hc ⊢
    field_simp [hα0]
    linear_combination (z ^ m * z) * hc
  · ring

lemma stable_mapGenerating_interior {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {z : ℂ} (hz : ‖z‖ < 1) :
    mapGenerating (stableExampleMapWeights α) ((α : ℂ) * z) / (α : ℂ) =
      z + (α : ℂ)⁻¹ * (1 - z) ^ (α : ℂ) := by
  unfold mapGenerating BGW.Probability.BridgeConvergence.weightPGF
  rw [← tsum_div_const]
  exact (stable_hasSum hα₁ hα₂ hz).tsum_eq

lemma stable_real_hasSum {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (mapMobileTheta (stableExampleMapWeights α) n : ℝ) *
      (α * r) ^ n / α) (r + α⁻¹ * (1 - r) ^ α) := by
  have hnorm : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  have h := Complex.hasSum_re (stable_hasSum hα₁ hα₂ hnorm)
  convert h using 1
  · funext n
    rw [show (mapMobileTheta (stableExampleMapWeights α) n : ℂ) * ((α : ℂ) * (r : ℂ)) ^ n /
      (α : ℂ) = (((mapMobileTheta (stableExampleMapWeights α) n : ℝ) *
        (α * r) ^ n / α : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.ofReal_re]
  · rw [show (r : ℂ) + (α : ℂ)⁻¹ * (1 - (r : ℂ)) ^ (α : ℂ) =
      ((r + α⁻¹ * (1 - r) ^ α : ℝ) : ℂ) by
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_cpow (by linarith : 0 ≤ 1 - r)]
        push_cast
        rfl]
    simp

lemma stable_scaled_summable_real {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    Summable (fun n : ℕ => (mapMobileTheta (stableExampleMapWeights α) n : ℝ) * α ^ n / α) := by
  apply summable_of_sum_range_le (c := 2) (fun n => by positivity)
  intro N
  let r : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa [r] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr0 (m : ℕ) : 0 ≤ r m := by
    dsimp [r]
    have : 1 / ((m : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      norm_num
    linarith
  have hr1 (m : ℕ) : r m < 1 := by
    dsimp [r]
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hlim : Tendsto (fun m => ∑ k ∈ Finset.range N,
      (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * (α * r m) ^ k / α) atTop
      (𝓝 (∑ k ∈ Finset.range N,
        (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k / α)) := by
    convert tendsto_finsetSum (Finset.range N) (fun k _ =>
      (((hr.const_mul α).pow k).const_mul
        (mapMobileTheta (stableExampleMapWeights α) k : ℝ)).div_const α) using 1
    all_goals simp
  apply le_of_tendsto hlim
  filter_upwards with m
  have hs := stable_real_hasSum hα₁ hα₂ (hr0 m) (hr1 m)
  have hrm0 := hr0 m
  have hrm1 := hr1 m
  calc
    (∑ k ∈ Finset.range N,
      (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * (α * r m) ^ k / α) ≤
        ∑' k : ℕ, (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * (α * r m) ^ k / α :=
      hs.summable.sum_le_tsum _ (fun k _ => by positivity)
    _ = r m + α⁻¹ * (1 - r m) ^ α := hs.tsum_eq
    _ ≤ 2 := by
      have hp : (1 - r m) ^ α ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
      have hi : α⁻¹ * (1 - r m) ^ α ≤ 1 := by
        calc
          α⁻¹ * (1 - r m) ^ α ≤ α⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hp (by positivity)
          _ ≤ 1 := by
            simpa using (inv_le_one₀ (by linarith : 0 < α)).2 (by linarith : 1 ≤ α)
      linarith [hr1 m]

lemma stable_scaled_summable {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ => (mapMobileTheta (stableExampleMapWeights α) n : ℂ) *
      ((α : ℂ) * z) ^ n / (α : ℂ)) := by
  apply (stable_scaled_summable_real hα₁ hα₂).of_norm_bounded
  intro n
  rw [norm_div, norm_mul, norm_pow, norm_mul]
  have hαnorm : ‖(α : ℂ)‖ = α := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hαnorm]
  have hθ : ‖(mapMobileTheta (stableExampleMapWeights α) n : ℂ)‖ =
      (mapMobileTheta (stableExampleMapWeights α) n : ℝ) := by simp
  rw [hθ]
  calc
    (mapMobileTheta (stableExampleMapWeights α) n : ℝ) * (α * ‖z‖) ^ n / α ≤
        (mapMobileTheta (stableExampleMapWeights α) n : ℝ) * α ^ n / α := by
      have hb : α * ‖z‖ ≤ α := by nlinarith [norm_nonneg z]
      have hp : (α * ‖z‖) ^ n ≤ α ^ n :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg z)) hb n
      have hn : (mapMobileTheta (stableExampleMapWeights α) n : ℝ) * (α * ‖z‖) ^ n ≤
          (mapMobileTheta (stableExampleMapWeights α) n : ℝ) * α ^ n :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      exact div_le_div_of_nonneg_right hn (by linarith)

lemma stable_mapGenerating_closed {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    mapGenerating (stableExampleMapWeights α) ((α : ℂ) * z) / (α : ℂ) =
      z + (α : ℂ)⁻¹ * (1 - z) ^ (α : ℂ) := by
  let t : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 1) := by
    simpa [t] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht0 (m : ℕ) : 0 ≤ t m := by
    dsimp [t]
    have : 1 / ((m : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      norm_num
    linarith
  have ht1 (m : ℕ) : t m < 1 := by
    dsimp [t]
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  let w : ℕ → ℂ := fun m => (t m : ℂ) * z
  have hw : Tendsto w atTop (𝓝 z) := by
    simpa [w] using ((Complex.continuous_ofReal.tendsto 1).comp ht).mul_const z
  have hwnorm (m : ℕ) : ‖w m‖ < 1 := by
    rw [show ‖w m‖ = t m * ‖z‖ by
      simp [w, Complex.norm_real, Real.norm_of_nonneg (ht0 m)]]
    calc
      t m * ‖z‖ ≤ t m * 1 := mul_le_mul_of_nonneg_left hz (ht0 m)
      _ < 1 := by simpa using ht1 m
  have hsum : Tendsto (fun m => ∑' n : ℕ,
      (mapMobileTheta (stableExampleMapWeights α) n : ℂ) * ((α : ℂ) * w m) ^ n / (α : ℂ))
      atTop (𝓝 (∑' n : ℕ, (mapMobileTheta (stableExampleMapWeights α) n : ℂ) *
        ((α : ℂ) * z) ^ n / (α : ℂ))) := by
    apply tendsto_tsum_of_dominated_convergence (stable_scaled_summable_real hα₁ hα₂)
    · intro n
      exact (((hw.const_mul (α : ℂ)).pow n).const_mul
        (mapMobileTheta (stableExampleMapWeights α) n : ℂ)).div_const α
    · filter_upwards with m
      intro n
      rw [norm_div, norm_mul, norm_pow, norm_mul]
      have hαnorm : ‖(α : ℂ)‖ = α := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [hαnorm]
      have hθ : ‖(mapMobileTheta (stableExampleMapWeights α) n : ℂ)‖ =
          (mapMobileTheta (stableExampleMapWeights α) n : ℝ) := by simp
      rw [hθ]
      have hb : α * ‖w m‖ ≤ α := by
        have := (hwnorm m).le
        nlinarith [norm_nonneg (w m)]
      have hp : (α * ‖w m‖) ^ n ≤ α ^ n :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hb n
      have hn : (mapMobileTheta (stableExampleMapWeights α) n : ℝ) * (α * ‖w m‖) ^ n ≤
          (mapMobileTheta (stableExampleMapWeights α) n : ℝ) * α ^ n :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      exact div_le_div_of_nonneg_right hn (by linarith)
  have hleft : Tendsto (fun m => mapGenerating (stableExampleMapWeights α) ((α : ℂ) * w m) /
      (α : ℂ)) atTop (𝓝 (mapGenerating (stableExampleMapWeights α) ((α : ℂ) * z) / (α : ℂ))) := by
    simpa only [mapGenerating, BGW.Probability.BridgeConvergence.weightPGF, tsum_div_const] using hsum
  have hzre : 0 ≤ (1 - z).re := by
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hαre : 0 < (α : ℂ).re := by exact_mod_cast (show 0 < α by linarith)
  have hc : ContinuousAt (fun u : ℂ => u ^ (α : ℂ)) (1 - z) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl hzre) hαre
  have hcp : Tendsto (fun m => (1 - w m) ^ (α : ℂ)) atTop (𝓝 ((1 - z) ^ (α : ℂ))) :=
    hc.tendsto.comp (tendsto_const_nhds.sub hw)
  have hright : Tendsto (fun m => w m + (α : ℂ)⁻¹ * (1 - w m) ^ (α : ℂ)) atTop
      (𝓝 (z + (α : ℂ)⁻¹ * (1 - z) ^ (α : ℂ))) :=
    hw.add (tendsto_const_nhds.mul hcp)
  have heq : (fun m => mapGenerating (stableExampleMapWeights α) ((α : ℂ) * w m) / (α : ℂ)) =ᶠ[atTop]
      (fun m => w m + (α : ℂ)⁻¹ * (1 - w m) ^ (α : ℂ)) :=
    Eventually.of_forall (fun m => stable_mapGenerating_interior hα₁ hα₂ (hwnorm m))
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

lemma stable_mobile_pos {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (k : ℕ) (hk : 2 ≤ k) : 0 < (mapMobileTheta (stableExampleMapWeights α) k : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  rw [mapMobileTheta_stable_eq k hk1]
  simp only [NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_pos (by exact_mod_cast Nat.choose_pos (show k - 1 ≤ 2 * k - 1 by omega))
    (stable_weight_pos hα₁ hα₂ k hk)

lemma stable_ratio_tendsto {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    Tendsto (fun k : ℕ =>
      ‖(mapMobileTheta (stableExampleMapWeights α) (k + 1) : ℂ)‖ /
        ‖(mapMobileTheta (stableExampleMapWeights α) k : ℂ)‖) atTop (𝓝 α⁻¹) := by
  let R : ℕ → ℝ := fun k => (2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) *
    (1 / (4 * α)) * (((k : ℝ) - α) / (1 / 2 + (k : ℝ)))
  have heq : (fun k : ℕ =>
      ‖(mapMobileTheta (stableExampleMapWeights α) (k + 1) : ℂ)‖ /
        ‖(mapMobileTheta (stableExampleMapWeights α) k : ℂ)‖) =ᶠ[atTop] R := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hm := stable_mobile_succ_scaled hα₁ hα₂ k hk
    have hp := stable_mobile_pos hα₁ hα₂ k hk
    simp only [R, Complex.norm_real, Real.norm_of_nonneg (stable_mobile_pos hα₁ hα₂ (k + 1) (by omega)).le,
      Real.norm_of_nonneg hp.le]
    field_simp [hp.ne', show ((k : ℝ) + 1) ≠ 0 by positivity,
      show (1 / 2 + (k : ℝ)) ≠ 0 by positivity, show α ≠ 0 by linarith] at hm ⊢
    linear_combination hm
  apply Tendsto.congr' heq.symm
  have h₁ : Tendsto (fun k : ℕ => 2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) atTop (𝓝 4) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℝ) 1 4 (d := 1) (by norm_num) using 1
    funext k
    ring
    all_goals norm_num
  have h₂ : Tendsto (fun k : ℕ => ((k : ℝ) - α) / (1 / 2 + (k : ℝ))) atTop (𝓝 1) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds (-α) (1 / 2 : ℝ) 1 (d := 1) (by norm_num) using 1
    funext k
    ring
    all_goals norm_num
  have h := (h₁.mul_const (1 / (4 * α))).mul h₂
  change Tendsto R atTop (𝓝 α⁻¹)
  convert h using 1
  field_simp [show α ≠ 0 by linarith]

lemma stable_radius {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    mapRadius (stableExampleMapWeights α) = (Real.toNNReal α : ℝ≥0∞) := by
  let r : ℝ≥0 := ⟨α⁻¹, by positivity⟩
  have hr : r ≠ 0 := by
    intro h
    have hc : (r : ℝ) = 0 := by rw [h]; rfl
    change α⁻¹ = 0 at hc
    exact (inv_ne_zero (by linarith : α ≠ 0)) hc
  have ht : Tendsto (fun k : ℕ =>
      ‖((mapMobileTheta (stableExampleMapWeights α) (k + 1) : ℝ) : ℂ)‖ /
        ‖((mapMobileTheta (stableExampleMapWeights α) k : ℝ) : ℂ)‖) atTop (𝓝 r) := by
    exact_mod_cast stable_ratio_tendsto hα₁ hα₂
  have hrad := FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℂ
    (fun k => (((mapMobileTheta (stableExampleMapWeights α) k : ℝ) : ℂ))) hr ht
  unfold mapRadius
  rw [hrad]
  simp only [Real.toNNReal_of_nonneg (by linarith : 0 ≤ α)]
  norm_cast
  apply NNReal.eq
  change (α⁻¹)⁻¹ = α
  exact inv_inv α

noncomputable def stableScaledSeries (α : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  .ofScalars ℝ (fun k => (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k / α)

noncomputable def stableScaledFunction (α : ℝ) (r : ℝ) : ℝ := r + α⁻¹ * (1 - r) ^ α

lemma stable_real_hasSum_abs {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => (mapMobileTheta (stableExampleMapWeights α) n : ℝ) *
      (α * r) ^ n / α) (stableScaledFunction α r) := by
  have hnorm : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hr
  have h := Complex.hasSum_re (stable_hasSum hα₁ hα₂ hnorm)
  convert h using 1
  · funext n
    rw [show (mapMobileTheta (stableExampleMapWeights α) n : ℂ) * ((α : ℂ) * (r : ℂ)) ^ n /
      (α : ℂ) = (((mapMobileTheta (stableExampleMapWeights α) n : ℝ) *
        (α * r) ^ n / α : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.ofReal_re]
  · rw [show (r : ℂ) + (α : ℂ)⁻¹ * (1 - (r : ℂ)) ^ (α : ℂ) =
      ((stableScaledFunction α r : ℝ) : ℂ) by
        rw [stableScaledFunction, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_cpow (by linarith [abs_lt.mp hr] : 0 ≤ 1 - r)]
        push_cast
        rfl]
    simp

lemma stable_hasPowerSeries {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    HasFPowerSeriesOnBall (stableScaledFunction α) (stableScaledSeries α) 0 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable (r := 1)
    apply (stable_scaled_summable_real hα₁ hα₂).congr
    intro n
    simp [stableScaledSeries, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ α)]
  · intro y hy
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal] at hy
    have hy' : |y| < 1 := by simpa [Real.norm_eq_abs] using hy
    convert stable_real_hasSum_abs hα₁ hα₂ hy' using 1
    · funext n
      simp [stableScaledSeries, smul_eq_mul]
      ring
    · simp

lemma stable_scaled_deriv {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {r : ℝ} (hr : |r| < 1) :
    deriv (stableScaledFunction α) r = 1 - (1 - r) ^ (α - 1) := by
  have hbase : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) using 1
    · funext x
      rfl
    · norm_num
  have hpow := hbase.rpow_const (p := α) (Or.inl (by linarith [abs_lt.mp hr] : 1 - r ≠ 0))
  have h := (hasDerivAt_id r).add (hpow.const_mul α⁻¹)
  have hd : deriv (stableScaledFunction α) r =
      1 + α⁻¹ * (-1 * α * (1 - r) ^ (α - 1)) := by
    change deriv (id + fun y : ℝ => α⁻¹ * (1 - y) ^ α) r = _
    simpa only [id_eq, Pi.add_apply] using h.deriv
  rw [hd]
  have hα0 : α ≠ 0 := by linarith
  field_simp [hα0]
  ring

lemma stable_weighted_hasSum {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) *
      (mapMobileTheta (stableExampleMapWeights α) (n + 1) : ℝ) * α ^ (n + 1) / α * r ^ n)
      (1 - (1 - r) ^ (α - 1)) := by
  have hy : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.norm_eq_abs] using hr
  have hd := (ContinuousLinearMap.apply ℝ ℝ 1).hasSum
    ((stable_hasPowerSeries hα₁ hα₂).fderiv.hasSum hy)
  rw [zero_add] at hd
  change HasSum _ (deriv (stableScaledFunction α) r) at hd
  rw [stable_scaled_deriv hα₁ hα₂ hr] at hd
  convert hd using 1
  funext n
  change _ = ((stableScaledSeries α).derivSeries n) (fun _ => r) 1
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  simp only [smul_apply, smul_eq_mul]
  rw [FormalMultilinearSeries.derivSeries_coeff_one]
  have hc : (stableScaledSeries α).coeff (n + 1) =
      (mapMobileTheta (stableExampleMapWeights α) (n + 1) : ℝ) * α ^ (n + 1) / α := by
    change (stableScaledSeries α (n + 1)) (fun _ => (1 : ℝ)) = _
    rw [stableScaledSeries, FormalMultilinearSeries.ofScalars_apply_eq]
    simp
  rw [hc, nsmul_eq_mul]
  push_cast
  ring

lemma stable_weighted_summable_real {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    Summable (fun k : ℕ => (k : ℝ) * (mapMobileTheta (stableExampleMapWeights α) k : ℝ) *
      α ^ k / α) := by
  suffices hs : Summable (fun n : ℕ => ((n : ℝ) + 1) *
      (mapMobileTheta (stableExampleMapWeights α) (n + 1) : ℝ) * α ^ (n + 1) / α) by
    exact (summable_nat_add_iff 1).mp (by simpa using hs)
  apply summable_of_sum_range_le (c := 1) (fun n => by positivity)
  intro N
  let r : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa [r] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr0 (m : ℕ) : 0 ≤ r m := by
    dsimp [r]
    have : 1 / ((m : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      norm_num
    linarith
  have hr1 (m : ℕ) : r m < 1 := by
    dsimp [r]
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hlim : Tendsto (fun m => ∑ k ∈ Finset.range N, ((k : ℝ) + 1) *
      (mapMobileTheta (stableExampleMapWeights α) (k + 1) : ℝ) * α ^ (k + 1) / α * (r m) ^ k)
      atTop (𝓝 (∑ k ∈ Finset.range N, ((k : ℝ) + 1) *
        (mapMobileTheta (stableExampleMapWeights α) (k + 1) : ℝ) * α ^ (k + 1) / α)) := by
    convert tendsto_finsetSum (Finset.range N) (fun k _ =>
      (hr.pow k).const_mul (((k : ℝ) + 1) *
        (mapMobileTheta (stableExampleMapWeights α) (k + 1) : ℝ) * α ^ (k + 1) / α)) using 1
    all_goals simp
  apply le_of_tendsto hlim
  filter_upwards with m
  have hrm0 := hr0 m
  have hrm1 := hr1 m
  have hs := stable_weighted_hasSum hα₁ hα₂ (show |r m| < 1 by
    rw [abs_of_nonneg (hr0 m)]; exact hr1 m)
  calc
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1) *
      (mapMobileTheta (stableExampleMapWeights α) (k + 1) : ℝ) * α ^ (k + 1) / α * (r m) ^ k) ≤
        ∑' k : ℕ, ((k : ℝ) + 1) * (mapMobileTheta (stableExampleMapWeights α) (k + 1) : ℝ) *
          α ^ (k + 1) / α * (r m) ^ k := hs.summable.sum_le_tsum _ (fun k _ => by positivity)
    _ = 1 - (1 - r m) ^ (α - 1) := hs.tsum_eq
    _ ≤ 1 := sub_le_self _ (Real.rpow_nonneg (by linarith) _)

lemma stable_weighted_tsum {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    (∑' k : ℕ, (k : ℝ) * (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k / α) = 1 := by
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1) *
    (mapMobileTheta (stableExampleMapWeights α) (n + 1) : ℝ) * α ^ (n + 1) / α
  have ha : Summable a := by
    simpa only [a, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (stable_weighted_summable_real hα₁ hα₂)
  have hab := Real.tendsto_tsum_powerSeries_nhdsWithin_lt ha.hasSum.tendsto_sum_nat
  have hright : Tendsto (fun r : ℝ => 1 - (1 - r) ^ (α - 1)) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ (α - 1)) 0 :=
      Real.continuousAt_rpow_const 0 (α - 1) (Or.inr (by linarith))
    have hz : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 (1 - 1)))
    simpa only [Function.comp_apply, Real.zero_rpow (by linarith : α - 1 ≠ 0), sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hc.tendsto.comp hz)
  have hfun : (fun r : ℝ => ∑' n, a n * r ^ n) =ᶠ[𝓝[<] 1]
      (fun r => 1 - (1 - r) ^ (α - 1)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
    have hsum := stable_weighted_hasSum hα₁ hα₂ (show |r| < 1 by exact abs_lt.mpr ⟨hr.1, hr.2⟩)
    exact hsum.tsum_eq
  have ht := tendsto_nhds_unique hab (hright.congr' hfun.symm)
  have hd := (stable_weighted_summable_real hα₁ hα₂).sum_add_tsum_nat_add 1
  have heq : (∑' k : ℕ, (k : ℝ) * (mapMobileTheta (stableExampleMapWeights α) k : ℝ) *
      α ^ k / α) = ∑' n, a n := by
    simpa [a] using hd.symm
  rw [heq]
  exact ht

end
end MapsExampleStable
end BiconditionedTreesMaps
