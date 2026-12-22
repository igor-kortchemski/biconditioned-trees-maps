module

public import BiconditionedTreesMaps.Defs.MapsGenerating
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public section

open scoped Nat NNReal ENNReal Topology
open Polynomial Filter

set_option autoImplicit false

namespace BiconditionedTreesMaps
namespace MapsExample

noncomputable section

lemma central_coeff (n : ℕ) :
    Ring.choose (-1 / 2 : ℂ) n * (-4 : ℂ) ^ n = Nat.centralBinom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Ring.choose_eq_smul] at ih
    rw [Ring.choose_eq_smul]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast, npow_zero, nsmul_eq_mul, smul_eq_mul, mul_inv_rev]
    field_simp at ih ⊢
    simp only [smul_eq_mul] at ih
    have hc := congrArg (fun x : ℕ => (x : ℂ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hc
    linear_combination (8 * n + 4) * ih - 2 * hc

lemma central_hasSum {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun n : ℕ => (Nat.centralBinom n : ℂ) * z ^ n)
      ((1 - 4 * z) ^ (-1 / 2 : ℂ)) := by
  have hnorm : ‖(-4 : ℂ) * z‖ < 1 := by
    calc
      ‖(-4 : ℂ) * z‖ = 4 * ‖z‖ := by norm_num [norm_mul]
      _ < 1 := by linarith
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℂ))).hasSum
    (show (-4 : ℂ) * z ∈ Metric.eball 0 1 by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      simpa using hnorm)
  convert h using 1
  · funext n
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
      mul_pow]
    rw [← mul_assoc, central_coeff]
  · congr 1; ring

lemma two_mul_choose (n : ℕ) :
    2 * Nat.choose (2 * (n + 1) - 1) n = Nat.centralBinom (n + 1) := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have h₁ : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have h₂ : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
  rw [h₁, h₂, Nat.choose_succ_succ]
  have h₃ : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n :=
    Nat.choose_symm_half n
  rw [h₃]
  omega

lemma map_coeff (n : ℕ) :
    ((mapMobileTheta
      uniformMapWeights n : ℝ≥0) : ℂ) =
      if n = 0 then 1 else (Nat.centralBinom n : ℂ) / 2 := by
  cases n with
  | zero => simp [mapMobileTheta]
  | succ n =>
    simp only [mapMobileTheta,
      uniformMapWeights, mul_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, NNReal.coe_natCast,
      Complex.ofReal_natCast]
    have h := congrArg (fun x : ℕ => (x : ℂ)) (two_mul_choose n)
    push_cast at h
    linear_combination h / 2

lemma map_hasSum {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun n : ℕ => ((mapMobileTheta
      uniformMapWeights n : ℝ≥0) : ℂ) * z ^ n)
      (1 / 2 + 1 / (2 * (1 - 4 * z) ^ (1 / 2 : ℂ))) := by
  have h := (central_hasSum hz).mul_left (1 / 2 : ℂ)
  have hs : HasSum (fun n : ℕ => if n = 0 then (1 / 2 : ℂ) else 0) (1 / 2) := by
    apply hasSum_single 0
    intro n hn
    simp [hn]
  convert h.add hs using 1
  · funext n
    rw [map_coeff]
    split_ifs with hn
    · subst n
      norm_num
    · ring
  · rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg]
    ring

open Filter BiconditionedTreesMaps
open scoped Topology ENNReal

lemma ratio_eventually :
    (fun n : ℕ =>
      ‖(((mapMobileTheta uniformMapWeights n.succ : ℝ≥0) : ℝ) : ℂ)‖ /
        ‖(((mapMobileTheta uniformMapWeights n : ℝ≥0) : ℝ) : ℂ)‖) =ᶠ[atTop]
      (fun n : ℕ => 4 - 2 * (1 / ((n : ℝ) + 1))) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [map_coeff, Nat.succ_ne_zero, ↓reduceIte, norm_div, Complex.norm_natCast]
  norm_num
  have hc := congrArg (fun x : ℕ => (x : ℝ)) (Nat.succ_mul_centralBinom_succ (m + 1))
  push_cast at hc
  have hpos : (0 : ℝ) < Nat.centralBinom (m + 1) := by exact_mod_cast Nat.centralBinom_pos (m + 1)
  have hsucc : (0 : ℝ) < Nat.centralBinom (m + 1 + 1) := by
    exact_mod_cast Nat.centralBinom_pos (m + 1 + 1)
  field_simp
  linear_combination hc

lemma radius : mapRadius uniformMapWeights = 1 / 4 := by
  unfold mapRadius
  refine (FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto _ _
    (r := (4 : ℝ≥0)) (by norm_num) ?_).trans (by norm_num)
  have ht : Tendsto (fun n : ℕ => 4 - 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 4) := by
    convert tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) using 1
    all_goals norm_num
  exact ht.congr' ratio_eventually.symm

lemma uniform_mapGenerating {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    mapGenerating uniformMapWeights z =
      1 / 2 + 1 / (2 * (1 - 4 * z) ^ (1 / 2 : ℂ)) := by
  unfold mapGenerating BGW.Probability.BridgeConvergence.weightPGF
  exact (map_hasSum hz).tsum_eq

lemma uniform_mapMinDegree : mapMinDegree uniformMapWeights = 1 := by
  unfold mapMinDegree
  apply le_antisymm
  · apply Nat.sInf_le
    norm_num [uniformMapWeights]
  · have h : {k : ℕ | 0 < k ∧ 0 < uniformMapWeights k}.Nonempty := by
      refine ⟨1, ?_⟩
      norm_num [uniformMapWeights]
    exact (Nat.sInf_mem h).1


open scoped NNReal ENNReal Topology
open Filter
open BiconditionedTreesMaps
open BiconditionedTreesMaps.MapsExample

lemma uniform_mapGeneratingReal {z : ℝ} (hz : |z| < 1 / 4) :
    mapGeneratingReal uniformMapWeights z =
      1 / 2 + (1 / 2) * (1 - 4 * z) ^ (-1 / 2 : ℝ) := by
  have hnorm : ‖(z : ℂ)‖ < 1 / 4 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hz
  have hu : 0 ≤ 1 - 4 * z := by linarith [abs_lt.mp hz]
  rw [mapGeneratingReal, uniform_mapGenerating hnorm]
  have hbase : 1 - 4 * (z : ℂ) = ((1 - 4 * z : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hbase]
  rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num]
  rw [← Complex.ofReal_cpow hu (1 / 2 : ℝ)]
  have hc : (((1 / 2 : ℝ) : ℂ) + 1 / (2 * ((1 - 4 * z : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      (((1 / 2 + 1 / (2 * (1 - 4 * z) ^ (1 / 2 : ℝ))) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc]
  simp only [Complex.ofReal_re]
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu]
  ring

noncomputable def explicitF (z : ℝ) : ℝ :=
  1 / 2 + (1 / 2) * (1 - 4 * z) ^ (-1 / 2 : ℝ)
noncomputable def explicitF₁ (z : ℝ) : ℝ := (1 - 4 * z) ^ (-3 / 2 : ℝ)
noncomputable def explicitF₂ (z : ℝ) : ℝ := 6 * (1 - 4 * z) ^ (-5 / 2 : ℝ)

lemma hasDerivAt_explicitF {b : ℝ} (hb : 0 < 1 - 4 * b) :
    HasDerivAt explicitF (explicitF₁ b) b := by
  have hbase : HasDerivAt (fun z : ℝ => 1 - 4 * z) (-4) b := by
    convert (hasDerivAt_const b (1 : ℝ)).sub ((hasDerivAt_id b).const_mul 4) using 1
    · ext z
      simp
    · ring
  have h := ((hbase.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hb.ne')).const_mul
    (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
  convert h using 1
  · rfl
  · norm_num [explicitF₁]
    ring

lemma hasDerivAt_explicitF₁ {b : ℝ} (hb : 0 < 1 - 4 * b) :
    HasDerivAt explicitF₁ (explicitF₂ b) b := by
  have hbase : HasDerivAt (fun z : ℝ => 1 - 4 * z) (-4) b := by
    convert (hasDerivAt_const b (1 : ℝ)).sub ((hasDerivAt_id b).const_mul 4) using 1
    · ext z
      simp
    · ring
  have h := hbase.rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hb.ne')
  convert h using 1
  · rfl
  · norm_num [explicitF₂]

lemma uniform_map_deriv {b : ℝ} (hb : |b| < 1 / 4) :
    deriv (mapGeneratingReal uniformMapWeights) b = explicitF₁ b := by
  have hopen : IsOpen {z : ℝ | |z| < 1 / 4} := isOpen_lt continuous_abs continuous_const
  have hev : mapGeneratingReal uniformMapWeights =ᶠ[𝓝 b] explicitF := by
    filter_upwards [hopen.mem_nhds hb] with z hz
    exact uniform_mapGeneratingReal hz
  exact hev.deriv_eq.trans (hasDerivAt_explicitF (by linarith [abs_lt.mp hb])).deriv

lemma uniform_map_deriv₂ {b : ℝ} (hb : |b| < 1 / 4) :
    deriv (deriv (mapGeneratingReal uniformMapWeights)) b = explicitF₂ b := by
  have hopen : IsOpen {z : ℝ | |z| < 1 / 4} := isOpen_lt continuous_abs continuous_const
  have hev : deriv (mapGeneratingReal uniformMapWeights) =ᶠ[𝓝 b] explicitF₁ := by
    filter_upwards [hopen.mem_nhds hb] with z hz
    exact uniform_map_deriv hz
  exact hev.deriv_eq.trans (hasDerivAt_explicitF₁ (by linarith [abs_lt.mp hb])).deriv

lemma uniform_mapA {z : ℝ} (hz₀ : 0 < z) (hzρ : z < 1 / 4) :
    mapA uniformMapWeights z = (6 * z - 1 + (1 - 4 * z) ^ (3 / 2 : ℝ)) / (2 * z) := by
  have hz : |z| < 1 / 4 := by rw [abs_of_pos hz₀]; exact hzρ
  have ht : 0 < 1 - 4 * z := by linarith
  let s := (1 - 4 * z) ^ (1 / 2 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hsq : s ^ 2 = 1 - 4 * z := by
    calc
      s ^ 2 = ((1 - 4 * z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast s 2).symm
      _ = (1 - 4 * z) ^ ((1 / 2 : ℝ) * 2) := (Real.rpow_mul ht.le _ _).symm
      _ = 1 - 4 * z := by norm_num
  have h32 : (1 - 4 * z) ^ (3 / 2 : ℝ) = (1 - 4 * z) * s := by
    calc
      (1 - 4 * z) ^ (3 / 2 : ℝ) = (1 - 4 * z) ^ (1 + (1 / 2 : ℝ)) := by norm_num
      _ = (1 - 4 * z) ^ (1 : ℝ) * (1 - 4 * z) ^ (1 / 2 : ℝ) := Real.rpow_add ht _ _
      _ = (1 - 4 * z) * s := by rw [Real.rpow_one]
  rw [mapA, uniform_mapGeneratingReal hz, uniform_map_deriv hz]
  change 1 - (explicitF z - 1) / (z * explicitF₁ z) = _
  rw [explicitF, explicitF₁, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg ht.le,
    Real.rpow_neg ht.le, h32]
  field_simp
  nlinarith [hsq]

lemma uniform_mapA_sqrt {b : ℝ} (hb₀ : 0 < b) (hbρ : b < 1 / 4) :
    let u := (1 - 4 * b) ^ (1 / 2 : ℝ)
    mapA uniformMapWeights b = 1 - 2 * u ^ 2 / (1 + u) := by
  dsimp only
  rw [uniform_mapA hb₀ hbρ]
  have ht : 0 < 1 - 4 * b := by linarith
  let u := (1 - 4 * b) ^ (1 / 2 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu_sq : u ^ 2 = 1 - 4 * b := by
    calc
      u ^ 2 = ((1 - 4 * b) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast u 2).symm
      _ = (1 - 4 * b) ^ ((1 / 2 : ℝ) * 2) := (Real.rpow_mul ht.le _ _).symm
      _ = 1 - 4 * b := by norm_num
  have h32 : (1 - 4 * b) ^ (3 / 2 : ℝ) = (1 - 4 * b) * u := by
    calc
      (1 - 4 * b) ^ (3 / 2 : ℝ) = (1 - 4 * b) ^ (1 + (1 / 2 : ℝ)) := by norm_num
      _ = (1 - 4 * b) ^ (1 : ℝ) * (1 - 4 * b) ^ (1 / 2 : ℝ) := Real.rpow_add ht _ _
      _ = (1 - 4 * b) * u := by rw [Real.rpow_one]
  have hbval : b = (1 - u ^ 2) / 4 := by nlinarith [hu_sq]
  have hu_sq_pos : 0 < 1 - u ^ 2 := by nlinarith [hu_sq]
  change (6 * b - 1 + (1 - 4 * b) ^ (3 / 2 : ℝ)) / (2 * b) =
    1 - 2 * u ^ 2 / (1 + u)
  rw [h32, hbval]
  field_simp [hu.ne', hu_sq_pos.ne']
  ring

lemma uniform_scaling {x b : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    (hb₀ : 0 < b) (hbρ : b < 1 / 4) (hAx : mapA uniformMapWeights b = x) :
    uniformMapScaleFunction x = deriv (mapGeneratingReal uniformMapWeights) b /
      (b * deriv (deriv (mapGeneratingReal uniformMapWeights)) b) := by
  have hb : |b| < 1 / 4 := by rw [abs_of_pos hb₀]; exact hbρ
  have ht : 0 < 1 - 4 * b := by linarith
  let u := (1 - 4 * b) ^ (1 / 2 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu_sq : u ^ 2 = 1 - 4 * b := by
    calc
      u ^ 2 = ((1 - 4 * b) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast u 2).symm
      _ = (1 - 4 * b) ^ ((1 / 2 : ℝ) * 2) := (Real.rpow_mul ht.le _ _).symm
      _ = 1 - 4 * b := by norm_num
  have hu₁ : u < 1 := by nlinarith [sq_nonneg (1 - u)]
  have hA : x = 1 - 2 * u ^ 2 / (1 + u) := by
    rw [← hAx, uniform_mapA_sqrt hb₀ hbρ]
  have hxrel : x * (1 + u) = 1 + u - 2 * u ^ 2 := by
    rw [hA]
    field_simp
  let v := 2 * u * (2 + u) / (1 + u)
  have hv : 0 < v := by dsimp [v]; positivity
  have hs : Real.sqrt ((1 - x) * (9 - x)) = v := by
    have hd : 0 ≤ (1 - x) * (9 - x) := mul_nonneg (by linarith) (by linarith)
    apply (Real.sqrt_eq_iff_eq_sq hd hv.le).2
    dsimp [v]
    field_simp
    nlinarith [hxrel]
  have hp3 : (1 - 4 * b) ^ (-3 / 2 : ℝ) = (u ^ 3)⁻¹ := by
    rw [← hu_sq, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]
    norm_num only [show (2 : ℝ) * (-3 / 2) = -3 by norm_num]
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hu.le]
    exact congrArg (fun t : ℝ => t⁻¹) (Real.rpow_natCast u 3)
  have hp5 : (1 - 4 * b) ^ (-5 / 2 : ℝ) = (u ^ 5)⁻¹ := by
    rw [← hu_sq, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]
    norm_num only [show (2 : ℝ) * (-5 / 2) = -5 by norm_num]
    rw [show (-5 : ℝ) = -(5 : ℝ) by norm_num, Real.rpow_neg hu.le]
    exact congrArg (fun t : ℝ => t⁻¹) (Real.rpow_natCast u 5)
  norm_num only [uniformMapScaleFunction, Nat.cast_ofNat]
  rw [hs, uniform_map_deriv hb, uniform_map_deriv₂ hb]
  change (1 - x) * (3 + x + v) / (12 * x) = explicitF₁ b / (b * explicitF₂ b)
  rw [explicitF₁, explicitF₂, hp3, hp5]
  have hbval : b = (1 - u ^ 2) / 4 := by nlinarith [hu_sq]
  have hu_sq_pos : 0 < 1 - u ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hu₁) (show 0 < 1 + u by positivity)]
  have hden : 1 + u - 2 * u ^ 2 ≠ 0 := by
    have hp : 0 < x * (1 + u) := mul_pos hx₀ (by positivity)
    rw [hxrel] at hp
    exact hp.ne'
  rw [hA, hbval]
  dsimp [v]
  field_simp [hu.ne', hden, hu_sq_pos.ne']
  ring

noncomputable def scaleU (x : ℝ) : ℝ :=
  (1 - x + Real.sqrt ((1 - x) * (9 - x))) / 4
noncomputable def scaleB (x : ℝ) : ℝ := (1 - scaleU x ^ 2) / 4

lemma scaleU_pos {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) : 0 < scaleU x := by
  let s := Real.sqrt ((1 - x) * (9 - x))
  have hd : 0 ≤ (1 - x) * (9 - x) := mul_nonneg (by linarith) (by linarith)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (1 - x) * (9 - x) := Real.sq_sqrt hd
  have hs : 1 - x < s := by
    by_contra! h
    have hmul := mul_self_le_mul_self hs₀ h
    nlinarith [hs_sq]
  dsimp [scaleU]
  change 0 < (1 - x + s) / 4
  linarith

lemma scaleU_lt_one {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) : scaleU x < 1 := by
  let s := Real.sqrt ((1 - x) * (9 - x))
  have hd : 0 ≤ (1 - x) * (9 - x) := mul_nonneg (by linarith) (by linarith)
  have hs_sq : s ^ 2 = (1 - x) * (9 - x) := Real.sq_sqrt hd
  have hs : s < 3 + x := by
    by_contra! h
    have hmul := mul_self_le_mul_self (show 0 ≤ 3 + x by linarith) h
    nlinarith [hs_sq]
  dsimp [scaleU]
  change (1 - x + s) / 4 < 1
  linarith

lemma scaleB_pos {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) : 0 < scaleB x := by
  have hu₀ := scaleU_pos hx₀ hx₁
  have hu₁ := scaleU_lt_one hx₀ hx₁
  dsimp [scaleB]
  have hp : 0 < (1 - scaleU x) * (1 + scaleU x) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

lemma scaleB_lt {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) : scaleB x < 1 / 4 := by
  have hu₀ := scaleU_pos hx₀ hx₁
  dsimp [scaleB]
  nlinarith [pow_pos hu₀ 2]

lemma uniform_exists_b {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / 4 ∧ mapA uniformMapWeights b = x := by
  refine ⟨scaleB x, scaleB_pos hx₀ hx₁, scaleB_lt hx₀ hx₁, ?_⟩
  have hu₀ := scaleU_pos hx₀ hx₁
  have hb : 1 - 4 * scaleB x = scaleU x ^ 2 := by dsimp [scaleB]; ring
  have hu : (1 - 4 * scaleB x) ^ (1 / 2 : ℝ) = scaleU x := by
    rw [hb, ← Real.rpow_natCast (scaleU x) 2, ← Real.rpow_mul hu₀.le]
    norm_num
  rw [uniform_mapA_sqrt (scaleB_pos hx₀ hx₁) (scaleB_lt hx₀ hx₁), hu]
  have hd : 0 ≤ (1 - x) * (9 - x) := mul_nonneg (by linarith) (by linarith)
  have hs_sq : (Real.sqrt ((1 - x) * (9 - x))) ^ 2 = (1 - x) * (9 - x) :=
    Real.sq_sqrt hd
  dsimp [scaleU]
  field_simp
  nlinarith [hs_sq]

lemma uniform_mapBoundedAwayFromPole : MapBoundedAwayFromPole uniformMapWeights (1 / 4) := by
  intro C hC hCpole
  have hbase_ne {z : ℂ} (hz : z ∈ C) : 1 - 4 * z ≠ 0 := by
    intro h
    have hz' : z = (1 / 4 : ℂ) := by linear_combination -h / 4
    have hz'' : z = ((1 / 4 : ℝ) : ℂ) := by norm_num at hz' ⊢; exact hz'
    exact (hCpole hz).2 hz''
  obtain ⟨δ, hδ, hδle⟩ := hC.exists_forall_le' (f := fun z : ℂ => ‖1 - 4 * z‖)
    (by fun_prop) (fun z hz => norm_pos_iff.mpr (hbase_ne hz))
  refine ⟨1 / 2 + 1 / (2 * δ ^ (1 / 2 : ℝ)), fun z hzC hz => ?_⟩
  rw [uniform_mapGenerating hz]
  have hδpow : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hpow : δ ^ (1 / 2 : ℝ) ≤ ‖(1 - 4 * z) ^ (1 / 2 : ℂ)‖ := by
    rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow hδ.le (hδle z hzC) (by norm_num)
  calc
    ‖1 / 2 + 1 / (2 * (1 - 4 * z) ^ (1 / 2 : ℂ))‖ ≤
        ‖(1 / 2 : ℂ)‖ + ‖1 / (2 * (1 - 4 * z) ^ (1 / 2 : ℂ))‖ := norm_add_le _ _
    _ = 1 / 2 + 1 / (2 * ‖(1 - 4 * z) ^ (1 / 2 : ℂ)‖) := by
      norm_num [norm_div, norm_mul]
    _ ≤ 1 / 2 + 1 / (2 * δ ^ (1 / 2 : ℝ)) := by
      gcongr

lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    ((r : ℂ) * z) ^ a = (r : ℂ) ^ a * z ^ a := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz),
    Complex.log_ofReal_mul hr hz, Complex.ofReal_log hr.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.cpow_def_of_ne_zero hz]

lemma uniform_mapPole : MapPole uniformMapWeights (1 / 4) (1 / 4) (1 / 2) := by
  unfold MapPole
  apply Asymptotics.isEquivalent_of_tendsto_one
  let L := 𝓝[{z : ℂ | ‖z - ((1 / 4 : ℝ) : ℂ)‖ < 1 / 4}] (0 : ℂ)
  have hc : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) 0 :=
    Complex.continuousAt_cpow_const_of_re_pos (by norm_num) (by norm_num)
  have hlim : Tendsto (fun z : ℂ => 1 + 2 * z ^ (1 / 2 : ℂ)) L (𝓝 1) := by
    have ht : Tendsto (fun z : ℂ => 1 + 2 * z ^ (1 / 2 : ℂ)) (𝓝 0)
        (𝓝 (1 + 2 * (0 : ℂ) ^ (1 / 2 : ℂ))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 : ℂ))).mul hc.tendsto)
    have ht' := ht.mono_left (show L ≤ 𝓝 0 from inf_le_left)
    norm_num at ht' ⊢
    exact ht'
  change Tendsto _ L (𝓝 1)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hdom : ‖((1 / 4 : ℝ) : ℂ) - z‖ < 1 / 4 := by
    rw [norm_sub_rev]
    exact hz
  have hz₀ : z ≠ 0 := by
    intro h
    subst z
    norm_num at hz
  change 1 + 2 * z ^ (1 / 2 : ℂ) = mapGenerating uniformMapWeights (((1 / 4 : ℝ) : ℂ) - z) /
    (((1 / 4 : ℝ) : ℂ) * z ^ (-(↑(1 / 2 : ℝ) : ℂ)))
  rw [uniform_mapGenerating hdom]
  have hbase : 1 - 4 * (((1 / 4 : ℝ) : ℂ) - z) = (4 : ℝ) * z := by
    push_cast
    ring
  rw [hbase, ofReal_mul_cpow (by norm_num) hz₀]
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfour : ((4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    norm_num [hsqrt]
  rw [hfour]
  rw [show -(↑(1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) by norm_num, Complex.cpow_neg]
  have hzc : z ^ (1 / 2 : ℂ) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, hz₀]
  field_simp [hzc]
  push_cast
  ring

end
end MapsExample
end BiconditionedTreesMaps
