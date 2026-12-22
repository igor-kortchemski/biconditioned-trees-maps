module

public import BiconditionedTreesMaps.Defs.TreesCoding
public import BiconditionedTreesMaps.Proofs.LukaLargePGF
public import BiconditionedTreesMaps.Proofs.LukaLargeSpan
public import BiconditionedTreesMaps.Proofs.LukaLargeRows
public import BiconditionedTreesMaps.Proofs.LukaLargeCoupling
public import BiconditionedTreesMaps.Proofs.LukaSmall
public import BiconditionedTreesMaps.Proofs.LukaSmallSquares

/-! Theorem 4.3 (iii): Łukasiewicz paths with asymptotically all vertices leaves. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps

namespace LukaLarge

open LukaSmall

/-! ## Elementary row asymptotics -/

theorem largeLeaf_D_tendsto {K : ℕ → ℕ}
    (hN : Tendsto (fun n => n + 1 - K n) atTop atTop) :
    Tendsto (fun n => ((n + 1 - K n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hN

theorem largeLeaf_D_rate {K : ℕ → ℕ} (hKle : ∀ n, K n ≤ n + 1)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    Tendsto (fun n => ((n + 1 - K n : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (1 : ℝ) - (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := hrate.const_sub 1
    simpa using this
  refine h1.congr' ?_
  filter_upwards with n
  have hcast : ((n + 1 - K n : ℕ) : ℝ) = (n : ℝ) + 1 - (K n : ℝ) := by
    rw [Nat.cast_sub (hKle n), Nat.cast_add, Nat.cast_one]
  rw [hcast, sub_div, div_self (by positivity : (n : ℝ) + 1 ≠ 0)]

theorem largeLeaf_K_tendsto {K : ℕ → ℕ}
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    Tendsto K atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  have h1 : ∀ᶠ n in atTop, (1 / 2 : ℝ) < (K n : ℝ) / ((n : ℝ) + 1) := by
    filter_upwards [Metric.tendsto_nhds.1 hrate (1 / 2) (by norm_num)] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    linarith
  have h2 : ∀ᶠ n : ℕ in atTop, (2 * (N : ℝ)) < (n : ℝ) + 1 := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    exact hnat.eventually_gt_atTop (2 * (N : ℝ))
  filter_upwards [h1, h2] with n hn1 hn2
  have hne : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hK : (1 / 2 : ℝ) * ((n : ℝ) + 1) < (K n : ℝ) := by
    have := mul_lt_mul_of_pos_right hn1 hne
    field_simp [hne.ne'] at this
    linarith
  have hKN : (N : ℝ) < (K n : ℝ) := by linarith
  exact_mod_cast hKN.le

theorem largeLeaf_x_tendsto {K : ℕ → ℕ}
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    Tendsto (fun n => K n - 1) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [tendsto_atTop.1 (largeLeaf_K_tendsto hrate) (N + 1)] with n hn
  omega

theorem largeLeaf_D_div_tendsto_zero {K : ℕ → ℕ} (hKle : ∀ n, K n ≤ n + 1)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    Tendsto (fun n => ((n + 1 - K n : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  largeLeaf_D_rate hKle hrate

theorem largeLeaf_x_rate {K : ℕ → ℕ} (hKle : ∀ n, K n ≤ n + 1) (hKpos : ∀ n, 1 ≤ K n)
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    Tendsto (fun n => ((K n - 1 : ℕ) : ℝ) / (max (n + 1 - K n) 1 : ℕ)) atTop atTop := by
  have hDrate := largeLeaf_D_rate hKle hrate
  have hDpos : ∀ᶠ n in atTop, 0 < ((n + 1 - K n : ℕ) : ℝ) / ((n : ℝ) + 1) := by
    filter_upwards [hD.eventually_gt_atTop 0] with n hn
    have hDn : 0 < (n + 1 - K n : ℕ) := hn
    positivity
  have hD_to_gt : Tendsto (fun n : ℕ => ((n + 1 - K n : ℕ) : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hDrate, hDpos⟩
  have hinv : Tendsto (fun n : ℕ => (((n + 1 - K n : ℕ) : ℝ) / ((n : ℝ) + 1))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hD_to_gt
  have hratio1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n + 1 - K n : ℕ) : ℝ)) atTop atTop := by
    refine hinv.congr' ?_
    filter_upwards [hD.eventually_gt_atTop 0] with n hn
    have hne : (((n + 1 - K n : ℕ) : ℝ) / ((n : ℝ) + 1)) ≠ 0 := by
      have hDn : 0 < (n + 1 - K n : ℕ) := hn
      positivity
    field_simp [hne]
  have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hle : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hprod : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) *
      (((n : ℝ) + 1) / ((n + 1 - K n : ℕ) : ℝ))) atTop atTop := by
    have hlow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) *
        (((n : ℝ) + 1) / ((n + 1 - K n : ℕ) : ℝ))) atTop atTop :=
      hratio1.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    refine Filter.tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [hhalf, hD.eventually_gt_atTop 0] with n hn hDn
    have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
    have hratio_nonneg : 0 ≤ ((n : ℝ) + 1) / ((n + 1 - K n : ℕ) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right hn hratio_nonneg
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 - K n : ℕ) : ℝ)) atTop atTop := by
    refine hprod.congr' ?_
    filter_upwards [hD.eventually_gt_atTop 0] with n hn
    have hDn : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hn
    field_simp [hDn.ne']
  have hsub : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 - K n : ℕ) : ℝ) - 1) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hratio.eventually_ge_atTop (M + 1)] with n hn
    linarith
  have hK_relation : ∀ᶠ n : ℕ in atTop,
      ((K n - 1 : ℕ) : ℝ) = (n : ℝ) - ((n + 1 - K n : ℕ) : ℝ) := by
    filter_upwards with n
    have hKn1 : 1 ≤ K n := hKpos n
    have hKn2 : K n ≤ n + 1 := hKle n
    have h1 : n + 1 - K n ≤ n := by omega
    have h2 : K n - 1 = n - (n + 1 - K n) := by omega
    rw [h2, Nat.cast_sub h1]
  have hmax : ∀ᶠ n : ℕ in atTop, max (n + 1 - K n) 1 = n + 1 - K n := by
    filter_upwards [hD.eventually_ge_atTop 1] with n hn
    exact max_eq_left hn
  refine hsub.congr' ?_
  filter_upwards [hD.eventually_gt_atTop 0, hmax, hK_relation] with n hnD hmaxn hKn
  have hDn : 0 < (n + 1 - K n : ℕ) := hnD
  have hDnR : ((n + 1 - K n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hDn)
  have hDcast : ((max (n + 1 - K n) 1 : ℕ) : ℝ) = ((n + 1 - K n : ℕ) : ℝ) := by rw [hmaxn]
  rw [hKn, hDcast]
  field_simp [hDnR]


/-! ## The scales of Theorem 4.3 (iii) -/

noncomputable def largeLeafB (α : ℝ) (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.sqrt (positiveRowScale ((1 + α) * ((n : ℝ) + 1) ^ 2 /
    (α * ((n + 1 - K n : ℕ) : ℝ))))

noncomputable def largeLeafS (α : ℝ) (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  positiveRowScale (Real.sqrt (((K n - 1 : ℕ) : ℝ) ^ 2 /
    (α * ((n + 1 - K n : ℕ) : ℝ))))

noncomputable def largeLeafL (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  positiveRowScale (Real.sqrt ((n + 1 - K n : ℕ) : ℝ))

theorem largeLeafB_pos (α : ℝ) (K : ℕ → ℕ) (n : ℕ) : 0 < largeLeafB α K n := by
  unfold largeLeafB positiveRowScale
  split_ifs with h
  · exact Real.sqrt_pos.2 h
  · exact Real.sqrt_pos.2 (by norm_num)

theorem largeLeafS_pos {α : ℝ} (hα : 0 < α) {K : ℕ → ℕ}
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop) (hx : Tendsto (fun n => K n - 1) atTop atTop) :
    ∀ᶠ n in atTop, 0 < largeLeafS α K n := by
  filter_upwards [hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with n hDn hxn
  have hxnR : (0 : ℝ) < ((K n - 1 : ℕ) : ℝ) := by exact_mod_cast hxn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hpos : 0 < ((K n - 1 : ℕ) : ℝ) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ)) :=
    div_pos (pow_pos hxnR 2) (mul_pos hα hDnR)
  unfold largeLeafS positiveRowScale
  rw [ite_eq_left (Real.sqrt_pos.2 hpos)]
  exact Real.sqrt_pos.2 hpos

theorem largeLeafL_pos {K : ℕ → ℕ} (n : ℕ) : 0 < largeLeafL K n := by
  unfold largeLeafL positiveRowScale
  split_ifs with h
  · exact h
  · norm_num

theorem largeLeafB_ne_zero (α : ℝ) (K : ℕ → ℕ) (n : ℕ) : largeLeafB α K n ≠ 0 :=
  (largeLeafB_pos α K n).ne'

theorem largeLeafS_ne_zero (α : ℝ) (K : ℕ → ℕ) (n : ℕ) : largeLeafS α K n ≠ 0 := by
  unfold largeLeafS positiveRowScale
  split_ifs with h
  · exact h.ne'
  · norm_num

theorem largeLeafL_ne_zero (K : ℕ → ℕ) (n : ℕ) : largeLeafL K n ≠ 0 :=
  (largeLeafL_pos n).ne'

/-- The asymptotic formula for `largeLeafB`. -/
theorem largeLeafB_eq {α : ℝ} (hα : 0 < α) {K : ℕ → ℕ}
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop) :
    ∀ᶠ n in atTop, largeLeafB α K n =
      Real.sqrt ((1 + α) / α) * ((n : ℝ) + 1) /
        Real.sqrt ((n + 1 - K n : ℕ) : ℝ) := by
  filter_upwards [hD.eventually_gt_atTop 0] with n hDn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hαR : (0 : ℝ) < α := hα
  have hvpos : 0 < (1 + α) * ((n : ℝ) + 1) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ)) := by positivity
  unfold largeLeafB positiveRowScale
  rw [ite_eq_left hvpos]
  have harg : (1 + α) * ((n : ℝ) + 1) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ)) =
      ((1 + α) / α) * (((n : ℝ) + 1) / Real.sqrt ((n + 1 - K n : ℕ) : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hDnR.le]
    field_simp [hαR.ne', hDnR.ne']
  rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- The asymptotic formula for `largeLeafL`. -/
theorem largeLeafL_eq {K : ℕ → ℕ}
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop) :
    ∀ᶠ n in atTop, largeLeafL K n = Real.sqrt ((n + 1 - K n : ℕ) : ℝ) := by
  filter_upwards [hD.eventually_gt_atTop 0] with n hDn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  unfold largeLeafL positiveRowScale
  exact ite_eq_left (Real.sqrt_pos.2 hDnR)

/-- The asymptotic formula for `largeLeafS`. -/
theorem largeLeafS_eq {α : ℝ} (hα : 0 < α) {K : ℕ → ℕ}
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop)
    (hx : Tendsto (fun n => K n - 1) atTop atTop) :
    ∀ᶠ n in atTop, largeLeafS α K n =
      Real.sqrt (((K n - 1 : ℕ) : ℝ) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ))) := by
  filter_upwards [hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with n hDn hxn
  have hxnR : (0 : ℝ) < ((K n - 1 : ℕ) : ℝ) := by exact_mod_cast hxn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hpos : 0 < ((K n - 1 : ℕ) : ℝ) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ)) :=
    div_pos (pow_pos hxnR 2) (mul_pos hα hDnR)
  unfold largeLeafS positiveRowScale
  exact ite_eq_left (Real.sqrt_pos.2 hpos)

theorem largeLeaf_S_div_B {α : ℝ} (hα : 0 < α) {K : ℕ → ℕ} (hKle : ∀ n, K n ≤ n + 1)
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop)
    (hx : Tendsto (fun n => K n - 1) atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    Tendsto (fun n => largeLeafS α K n / largeLeafB α K n) atTop (𝓝 (1 / Real.sqrt (1 + α))) := by
  have hB := largeLeafB_eq hα hD
  have hS := largeLeafS_eq hα hD hx
  have hrate' : Tendsto (fun n : ℕ => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hrate
  have hratio : Tendsto (fun n : ℕ => ((K n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := hrate'
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hsub := h1.sub h2
    have hzero : (1 : ℝ) - 0 = 1 := by norm_num
    rw [hzero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    have hK1 : ((K n - 1 : ℕ) : ℝ) = (K n : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hKle n; omega), Nat.cast_one]
    rw [hK1]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  have hlim : Tendsto (fun n : ℕ =>
      |((K n - 1 : ℕ) : ℝ)| / (Real.sqrt (1 + α) * ((n : ℝ) + 1))) atTop
      (𝓝 (1 / Real.sqrt (1 + α))) := by
    have h1 : Tendsto (fun n : ℕ => |((K n - 1 : ℕ) : ℝ)| / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have habs := hratio.abs
      rw [abs_one] at habs
      refine habs.congr' ?_
      filter_upwards with n
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h2 : Tendsto (fun n : ℕ => (Real.sqrt (1 + α))⁻¹) atTop (𝓝 (Real.sqrt (1 + α))⁻¹) :=
      tendsto_const_nhds
    have hmul := h1.mul h2
    refine hmul.congr' ?_
    filter_upwards with n
    field_simp
  refine hlim.congr' ?_
  filter_upwards [hB, hS, hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with n hBn hSn hDn hxn
  have hxnR : (0 : ℝ) < ((K n - 1 : ℕ) : ℝ) := by exact_mod_cast hxn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hBeq : Real.sqrt ((1 + α) / α) * ((n : ℝ) + 1) /
      Real.sqrt ((n + 1 - K n : ℕ) : ℝ) =
      (Real.sqrt (1 + α) * ((n : ℝ) + 1)) /
        (Real.sqrt α * Real.sqrt ((n + 1 - K n : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 1 + α)]
    field_simp
  have hnum : Real.sqrt (((K n - 1 : ℕ) : ℝ) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ))) =
      |((K n - 1 : ℕ) : ℝ)| / (Real.sqrt α * Real.sqrt ((n + 1 - K n : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_mul hα.le]
  rw [hBn, hSn, hBeq, hnum]
  have hαpos : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hDsqrt : 0 < Real.sqrt ((n + 1 - K n : ℕ) : ℝ) := Real.sqrt_pos.2 hDnR
  have h1α : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.2 (by linarith)
  have hm : 0 < (n : ℝ) + 1 := by positivity
  field_simp [hαpos.ne', hDsqrt.ne', h1α.ne', hm.ne']


theorem largeLeaf_L_div_D {K : ℕ → ℕ}
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop) :
    Tendsto (fun n => |largeLeafL K n| / ((n + 1 - K n : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hL := largeLeafL_eq hD
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 - K n : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (largeLeaf_D_tendsto hD)
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt ((n + 1 - K n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  refine hinv.congr' ?_
  filter_upwards [hL, hD.eventually_gt_atTop 0] with n hLn hDn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hsqrtpos : 0 < Real.sqrt ((n + 1 - K n : ℕ) : ℝ) := Real.sqrt_pos.2 hDnR
  rw [hLn, abs_of_pos hsqrtpos]
  have hsq : Real.sqrt ((n + 1 - K n : ℕ) : ℝ) ^ 2 = ((n + 1 - K n : ℕ) : ℝ) :=
    Real.sq_sqrt hDnR.le
  field_simp [hDnR.ne', hsqrtpos.ne']
  linarith [hsq]

theorem largeLeaf_Dcoeff_limit {α : ℝ} (hα : 0 < α) {K : ℕ → ℕ}
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop) :
    Tendsto (fun n => largeLeafL K n / largeLeafB α K n *
      (((n : ℝ) + 1) / ((n + 1 - K n : ℕ) : ℝ))) atTop (𝓝 (Real.sqrt (α / (1 + α)))) := by
  refine (tendsto_const_nhds (x := Real.sqrt (α / (1 + α)))).congr' ?_
  filter_upwards [largeLeafL_eq hD, largeLeafB_eq hα hD, hD.eventually_gt_atTop 0] with n hLn hBn hDn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hm : 0 < (n : ℝ) + 1 := by positivity
  have hDsqrt : 0 < Real.sqrt ((n + 1 - K n : ℕ) : ℝ) := Real.sqrt_pos.2 hDnR
  have h1α : 0 < Real.sqrt ((1 + α) / α) := Real.sqrt_pos.2 (by positivity)
  have hsqrt_eq : Real.sqrt (α / (1 + α)) = 1 / Real.sqrt ((1 + α) / α) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [hLn, hBn, hsqrt_eq]
  have hsqD : Real.sqrt ((n + 1 - K n : ℕ) : ℝ) ^ 2 = ((n + 1 - K n : ℕ) : ℝ) :=
    Real.sq_sqrt hDnR.le
  field_simp [hDnR.ne', hDsqrt.ne', h1α.ne', hm.ne']
  nlinarith [hsqD]

theorem largeLeaf_R_common_limit {α : ℝ} (hα : 0 < α) {K : ℕ → ℕ}
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) /
      (((n + 1 - K n : ℕ) : ℝ) * largeLeafB α K n)) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 - K n : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (largeLeaf_D_tendsto hD)
  have hc : 0 < Real.sqrt ((1 + α) / α) := Real.sqrt_pos.2 (by positivity)
  have hden_top : Tendsto (fun n : ℕ => Real.sqrt ((1 + α) / α) *
      Real.sqrt ((n + 1 - K n : ℕ) : ℝ)) atTop atTop :=
    hsqrt_top.const_mul_atTop hc
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt ((1 + α) / α) *
      Real.sqrt ((n + 1 - K n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden_top
  refine hinv.congr' ?_
  filter_upwards [largeLeafB_eq hα hD, hD.eventually_gt_atTop 0] with n hBn hDn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hm : 0 < (n : ℝ) + 1 := by positivity
  have hDsqrt : 0 < Real.sqrt ((n + 1 - K n : ℕ) : ℝ) := Real.sqrt_pos.2 hDnR
  have hcpos : 0 < Real.sqrt ((1 + α) / α) := Real.sqrt_pos.2 (by positivity)
  rw [hBn]
  have hsqD : Real.sqrt ((n + 1 - K n : ℕ) : ℝ) ^ 2 = ((n + 1 - K n : ℕ) : ℝ) :=
    Real.sq_sqrt hDnR.le
  field_simp [hDnR.ne', hDsqrt.ne', hcpos.ne', hm.ne']
  nlinarith [hsqD]

theorem largeLeaf_R_limit {α : ℝ} (hα : 0 < α) {K : ℕ → ℕ} (hKle : ∀ n, K n ≤ n + 1)
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop) :
    Tendsto (fun n => ((K n : ℝ) / ((n + 1 - K n : ℕ) : ℝ) + 1) /
      |largeLeafB α K n|) atTop (𝓝 0) := by
  refine (largeLeaf_R_common_limit hα hD).congr' ?_
  filter_upwards [hD.eventually_gt_atTop 0] with n hDn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hBpos := largeLeafB_pos α K n
  have hKD : (K n : ℝ) + ((n + 1 - K n : ℕ) : ℝ) = (n : ℝ) + 1 := by
    rw [Nat.cast_sub (hKle n), Nat.cast_add, Nat.cast_one]
    ring
  rw [abs_of_pos hBpos]
  field_simp [hDnR.ne', hBpos.ne']
  linarith [hKD]

theorem largeLeaf_R2_limit {α : ℝ} (hα : 0 < α) {K : ℕ → ℕ}
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) /
      (|largeLeafB α K n| * ((n + 1 - K n : ℕ) : ℝ))) atTop (𝓝 0) := by
  refine (largeLeaf_R_common_limit hα hD).congr' ?_
  filter_upwards [hD.eventually_gt_atTop 0] with n hDn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hBpos := largeLeafB_pos α K n
  rw [abs_of_pos hBpos]
  ring

theorem largeLeaf_hab {α : ℝ} (hα : 0 < α) :
    (1 / Real.sqrt (1 + α)) ^ 2 + (Real.sqrt (α / (1 + α))) ^ 2 = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + α),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ α / (1 + α))]
  have h1 : (1 : ℝ) + α ≠ 0 := by positivity
  field_simp [h1]



/-! ## The large-leaf Łukasiewicz bridge limit -/

private lemma map_binaryMaskLaw_eq_complement {m K : ℕ} (hKm : K ≤ m)
    (hl : 0 < WeightedBridge.normalizer binaryMaskWeights m K)
    (hl' : 0 < WeightedBridge.normalizer binaryMaskWeights m (m - K))
    {β : Type*} (g : BinaryBridge m K → β) :
    (binaryMaskLaw m K hl).map g =
      (binaryMaskLaw m (m - K) hl').map (fun l' => g (complementToK hKm l')) := by
  calc
    (binaryMaskLaw m K hl).map g =
        ((binaryMaskLaw m K hl).map (complementBinaryEquiv m K hKm)).map
          (fun l' => g ((complementBinaryEquiv m K hKm).symm l')) := by
          rw [PMF.map_comp]
          congr 1
          funext l
          simp
    _ = (binaryMaskLaw m (m - K) hl').map (fun l' => g (complementToK hKm l')) := by
          rw [binaryMaskLaw_complement m K hKm hl hl']
          rfl

theorem largeLeaf_lukaBridgeLimit (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (ρ c α : ℝ)
    (h : CompatibleLukaRows θ K) (hF : LargeEndpointPGF θ ρ c α)
    (hN : Tendsto (fun n => n + 1 - K n) atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    Tendsto (fun n => pmfProbability ((lukaBridgeLaw θ (n + 1) (K n)
      (lukaBridgeTotal_pos θ K h n)).map
      (fun a => stepPath a.val.val (largeLeafB α K n)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
  have hα : 0 < α := hF.2.2.1
  have hKle : ∀ n, K n ≤ n + 1 := fun n => (h n).2.1
  have hKpos : ∀ n, 1 ≤ K n := fun n => (h n).1
  have hm : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id
  have hmtop : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hD : Tendsto (fun n => n + 1 - K n) atTop atTop := hN
  have hx : Tendsto (fun n => K n - 1) atTop atTop := largeLeaf_x_tendsto hrate
  have hrate_x : Tendsto (fun n => ((K n - 1 : ℕ) : ℝ) / (max (n + 1 - K n) 1 : ℕ))
      atTop atTop := largeLeaf_x_rate hKle hKpos hD hrate
  have hG' : LargeEndpointPGF (nonnegativeLukaWeights θ) ρ (c / ρ) α :=
    largeEndpointPGF_nonnegativeLukaWeights θ hF
  have hDnonneg : ∀ n, 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ)
      (n + 1 - K n) (K n - 1) := fun n => nonnegativeLukaNormalizer_pos θ K h n
  have hDmask : ∀ n, 0 < WeightedBridge.normalizer binaryMaskWeights (n + 1) (n + 1 - K n) :=
    fun n => binaryMaskNormalizer_pos (fun n => n + 1 - K n) (fun n => Nat.sub_le _ _) n
  have hDmask' : ∀ n, 0 < WeightedBridge.normalizer binaryMaskWeights (n + 1) (K n) :=
    fun n => binaryMaskNormalizer_pos K hKle n
  have hp : Tendsto (fun n => pmfProbability ((WeightedBridge.law (nonnegativeLukaWeights θ)
        (n + 1 - K n) (K n - 1) (hDnonneg n)).map
      (fun s => movingWalkPath (K n - 1) (largeLeafS α K n) (n + 1 - K n)
        (extendIncrements s.val)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
    have h := largeEndpoint_bridgeLimit_reindex (nonnegativeLukaWeights θ) hG'
      (fun n => n + 1 - K n) (fun n => K n - 1) hD hx hrate_x hDnonneg
    refine h.congr fun n => ?_
    apply ProbabilityMeasure.toMeasure_injective
    let lukaLargeNonnegMeasurable : MeasurableSpace (WeightedBridge.Bridge (n + 1 - K n) (K n - 1)) := ⊤
    exact PMF.toMeasure_map _ _ (measurable_of_countable _)
  have hrate_m : Tendsto (fun n => (K n : ℝ) / (max (n + 1) 1 : ℕ)) atTop (𝓝 1) := by
    have hmax : ∀ n : ℕ, max (n + 1) 1 = n + 1 := fun n => max_eq_left (by omega)
    simpa [hmax] using hrate
  have hq : Tendsto (fun n => pmfProbability ((binaryMaskLaw (n + 1) (n + 1 - K n) (hDmask n)).map
      (fun l' : BinaryBridge (n + 1) (n + 1 - K n) =>
        movingWalkPath (n + 1 - K n) (largeLeafL K n) (n + 1)
          (extendIncrements l'.1.val)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
    have h := binaryMask_complement_limit (fun n => n + 1) K hKle hm hD hrate_m hDmask
    refine h.congr fun n => ?_
    unfold largeLeafL
    simp only [← Nat.cast_sub (hKle n)]
  have hmK : ∀ᶠ n in atTop, K n < n + 1 :=
    (hD.eventually_gt_atTop 0).mono fun n hn => by omega
  have hsep := tendsto_separatedLukaLaw_large (m := fun n => n + 1) (K := K)
    hKpos hKle hmK (fun n => WeightedBridge.law (nonnegativeLukaWeights θ)
      (n + 1 - K n) (K n - 1) (hDnonneg n))
    (fun n => binaryMaskLaw (n + 1) (n + 1 - K n) (hDmask n))
    (largeLeafB α K) (largeLeafS α K) (largeLeafL K)
    (largeLeafB_ne_zero α K) (largeLeafS_ne_zero α K) (largeLeafL_ne_zero K)
    (1 / Real.sqrt (1 + α)) (Real.sqrt (α / (1 + α))) (largeLeaf_hab hα)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hmtop)
    (largeLeaf_L_div_D hD) (largeLeaf_R_limit hα hKle hD)
    (by simpa only [Nat.cast_add, Nat.cast_one] using largeLeaf_R2_limit hα hD)
    (largeLeaf_S_div_B hα hKle hD hx hrate)
    (by simpa only [Nat.cast_add, Nat.cast_one] using largeLeaf_Dcoeff_limit hα hD) hp hq
  refine hsep.congr fun n => ?_
  apply congrArg pmfProbability
  obtain ⟨hs, hl, heq⟩ := lukaBridgeLaw_map_word_eq_separated θ (n + 1) (K n) (hKpos n) (hKle n)
    (lukaBridgeTotal_pos θ K h n)
  have hbridge : (WeightedBridge.law (nonnegativeLukaWeights θ) (n + 1 - K n) (K n - 1) hs).bind
      (fun s => (binaryMaskLaw (n + 1) (K n) hl).map
        (fun l => stepPath (separatedLukaWord s l.1) (largeLeafB α K n))) =
      (lukaBridgeLaw θ (n + 1) (K n) (lukaBridgeTotal_pos θ K h n)).map
        (fun a => stepPath a.val.val (largeLeafB α K n)) := by
    have hmap := congrArg (fun r : PMF (List ℤ) =>
      r.map (fun x : List ℤ => stepPath x (largeLeafB α K n))) heq
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap
  calc
    (WeightedBridge.law (nonnegativeLukaWeights θ) (n + 1 - K n) (K n - 1) (hDnonneg n)).bind
        (fun s => (binaryMaskLaw (n + 1) (n + 1 - K n) (hDmask n)).map
          (fun l' => stepPath (separatedLukaWord s (complementToK (hKle n) l').1)
            (largeLeafB α K n))) =
        (WeightedBridge.law (nonnegativeLukaWeights θ) (n + 1 - K n) (K n - 1) hs).bind
          (fun s => (binaryMaskLaw (n + 1) (K n) hl).map
            (fun l => stepPath (separatedLukaWord s l.1) (largeLeafB α K n))) := by
        rw [Subsingleton.elim hs (hDnonneg n)]
        congr 1
        funext s
        exact (map_binaryMaskLaw_eq_complement (hKle n) hl (hDmask n)
          (g := fun l => stepPath (separatedLukaWord s l.1) (largeLeafB α K n))).symm
    _ = (lukaBridgeLaw θ (n + 1) (K n) (lukaBridgeTotal_pos θ K h n)).map
          (fun a => stepPath a.val.val (largeLeafB α K n)) := hbridge



private lemma positiveRowScale_eq_of_pos {s : ℝ} (hs : 0 < s) : positiveRowScale s = s := by
  unfold positiveRowScale
  exact ite_eq_left hs

private lemma positiveRowScale_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < positiveRowScale s := by
  rw [positiveRowScale_eq_of_pos hs]
  exact hs

/-! ## The large-leaf square limit -/

theorem squareLimit_lukaExcursion_large (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (α : ℝ)
    (h : CompatibleLukaRows θ K) (hα : 0 < α) (hKle : ∀ n, K n ≤ n + 1)
    (hD : Tendsto (fun n => n + 1 - K n) atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1))
    (hs : ∀ n, 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n + 1 - K n) (K n - 1))
    (hlim : RowConvergesInProbability
      (fun n => WeightedBridge.law (nonnegativeLukaWeights θ) (n + 1 - K n) (K n - 1) (hs n))
      (fun n s => bridgeSquares s /
        positiveRowScale ((((K n - 1 : ℕ) : ℝ) ^ 2) / ((n + 1 - K n : ℕ) : ℝ)))
      ((α + 1) / α)) :
    RowConvergesInProbability (fun n => lukaExcursionLaw θ (n + 1) (K n) (h n).2.2)
      (fun n a => lukaSquares a.val.val.val /
        positiveRowScale ((1 + α) * ((n : ℝ) + 1) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ)))) 1 := by
  have hKpos : ∀ n, 1 ≤ K n := fun n => (h n).1
  have hx : Tendsto (fun n => K n - 1) atTop atTop := largeLeaf_x_tendsto hrate
  -- Simplification of the two scales eventually.
  let u (n : ℕ) : ℝ := positiveRowScale ((((K n - 1 : ℕ) : ℝ) ^ 2) / ((n + 1 - K n : ℕ) : ℝ))
  let v (n : ℕ) : ℝ := positiveRowScale ((1 + α) * ((n : ℝ) + 1) ^ 2 /
    (α * ((n + 1 - K n : ℕ) : ℝ)))
  have hu_pos : ∀ᶠ n in atTop, 0 < u n := by
    filter_upwards [hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with n hDn hxn
    have hxnR : (0 : ℝ) < ((K n - 1 : ℕ) : ℝ) := by exact_mod_cast hxn
    have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
    exact positiveRowScale_pos_of_pos (by positivity)
  have hv_pos : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [hD.eventually_gt_atTop 0] with n hDn
    have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
    exact positiveRowScale_pos_of_pos (by positivity)
  have hu_eq : ∀ᶠ n in atTop, u n = (((K n - 1 : ℕ) : ℝ) ^ 2) / ((n + 1 - K n : ℕ) : ℝ) := by
    filter_upwards [hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with n hDn hxn
    have hxnR : (0 : ℝ) < ((K n - 1 : ℕ) : ℝ) := by exact_mod_cast hxn
    have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
    exact positiveRowScale_eq_of_pos (by positivity)
  have hv_eq : ∀ᶠ n in atTop, v n = (1 + α) * ((n : ℝ) + 1) ^ 2 /
      (α * ((n + 1 - K n : ℕ) : ℝ)) := by
    filter_upwards [hD.eventually_gt_atTop 0] with n hDn
    have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
    exact positiveRowScale_eq_of_pos (by positivity)
  -- Limit of the coefficient c_n = u_n / v_n.
  have hc_limit : Tendsto (fun n => u n / v n) atTop (𝓝 (α / (1 + α))) := by
    have hx_ratio : Tendsto (fun n : ℕ => ((K n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := hrate
      have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have hsub := h1.sub h2
      have hzero : (1 : ℝ) - 0 = 1 := by norm_num
      rw [hzero] at hsub
      refine hsub.congr' ?_
      filter_upwards [hx.eventually_gt_atTop 0] with n hn
      have hK1 : ((K n - 1 : ℕ) : ℝ) = (K n : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := hKle n; omega), Nat.cast_one]
      rw [hK1]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    have hsq : Tendsto (fun n : ℕ => (((K n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
      simpa using hx_ratio.pow 2
    have hconst : Tendsto (fun n : ℕ => (α / (1 + α)) *
        ((((K n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 (α / (1 + α))) := by
      simpa using hsq.const_mul (α / (1 + α))
    refine hconst.congr' ?_
    filter_upwards [hu_eq, hv_eq, hD.eventually_gt_atTop 0] with n hun hvn hDn
    have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
    have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hun, hvn]
    field_simp [hDnR.ne', hα.ne', hm.ne']
  -- Limit of the additive remainder b_n.
  let bfun (n : ℕ) : ℝ := (K n : ℝ) / v n + (u n / v n) * ((α + 1) / α) - 1
  have hb_limit : Tendsto bfun atTop (𝓝 0) := by
    have hKD : Tendsto (fun n : ℕ => (K n : ℝ) / (((n : ℝ) + 1))) atTop (𝓝 1) := hrate
    have hDm : Tendsto (fun n : ℕ => ((n + 1 - K n : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      largeLeaf_D_rate hKle hrate
    have hKv : Tendsto (fun n : ℕ => (K n : ℝ) / v n) atTop (𝓝 0) := by
      have hprod : Tendsto (fun n : ℕ => (α / (1 + α)) *
          ((K n : ℝ) / ((n : ℝ) + 1)) *
          (((n + 1 - K n : ℕ) : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h := (hKD.mul hDm).const_mul (α / (1 + α))
        simpa only [mul_assoc, one_mul, mul_zero] using h
      refine hprod.congr' ?_
      filter_upwards [hv_eq, hD.eventually_gt_atTop 0] with n hvn hDn
      have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
      have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [hvn]
      field_simp [hDnR.ne', hα.ne', hm.ne']
    have hc := hc_limit.mul_const ((α + 1) / α)
    have hconst : Tendsto (fun n : ℕ => (u n / v n) * ((α + 1) / α)) atTop (𝓝 1) := by
      have hval : α / (1 + α) * ((α + 1) / α) = 1 := by
        have h1 : (1 : ℝ) + α ≠ 0 := by positivity
        field_simp [hα.ne', h1]
        ring
      have hc' : Tendsto (fun n : ℕ => (u n / v n) * ((α + 1) / α)) atTop
          (𝓝 (α / (1 + α) * ((α + 1) / α))) := hc
      rwa [hval] at hc'
    have h := (hKv.add hconst).sub_const 1
    simpa [bfun] using h
  -- Event-inclusion eventually, with ε = δ / 2.
  intro δ hδ
  have hc_le_one : ∀ᶠ n in atTop, u n / v n ≤ 1 := by
    have hlt : α / (1 + α) < 1 := by
      have h1 : (0 : ℝ) < 1 + α := by linarith
      rw [div_lt_one h1]
      linarith
    exact hc_limit.eventually (Iio_mem_nhds hlt) |>.mono fun n hn => le_of_lt hn
  have hb_small : ∀ᶠ n in atTop, |bfun n| < δ / 2 := by
    filter_upwards [Metric.tendsto_nhds.1 hb_limit (δ / 2) (half_pos hδ)] with n hn
    rwa [Real.dist_eq, sub_zero] at hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim (δ / 2) (half_pos hδ))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hc_le_one, hb_small, hu_eq, hv_eq, hD.eventually_gt_atTop 0,
    hx.eventually_gt_atTop 0] with n hcn hbn hun hvn hDn hxn
  have hxnR : (0 : ℝ) < ((K n - 1 : ℕ) : ℝ) := by exact_mod_cast hxn
  have hDnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hDn
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hupos : 0 < u n := by rw [hun]; positivity
  have hvpos : 0 < v n := by rw [hvn]; positivity
  let A : Set ℝ := {x | δ < |x / positiveRowScale ((1 + α) * ((n : ℝ) + 1) ^ 2 /
    (α * ((n + 1 - K n : ℕ) : ℝ))) - 1|}
  have hmap := congrArg (fun p : PMF ℝ => p.toOuterMeasure A)
    (map_lukaExcursionLaw_lukaSquares θ (n + 1) (K n) (hKpos n) (hKle n) (h n).2.2 (hs n))
  simp only [PMF.toOuterMeasure_map_apply] at hmap
  have hset : {a : LukaExcursion (n + 1) (K n) | δ <
      |lukaSquares a.val.val.val /
        positiveRowScale ((1 + α) * ((n : ℝ) + 1) ^ 2 /
          (α * ((n + 1 - K n : ℕ) : ℝ))) - 1|} =
      (fun a : LukaExcursion (n + 1) (K n) => lukaSquares a.val.val.val) ⁻¹' A := rfl
  rw [hset, hmap]
  apply MeasureTheory.OuterMeasure.mono
  intro s
  change δ < |((K n : ℝ) + bridgeSquares s) /
      positiveRowScale ((1 + α) * ((n : ℝ) + 1) ^ 2 /
        (α * ((n + 1 - K n : ℕ) : ℝ))) - 1| →
    δ / 2 < |bridgeSquares s / positiveRowScale ((((K n - 1 : ℕ) : ℝ) ^ 2) /
      ((n + 1 - K n : ℕ) : ℝ)) - (α + 1) / α|
  intro hsδ
  have hvscale : positiveRowScale ((1 + α) * ((n : ℝ) + 1) ^ 2 /
      (α * ((n + 1 - K n : ℕ) : ℝ))) = v n := rfl
  have huscale : positiveRowScale ((((K n - 1 : ℕ) : ℝ) ^ 2) /
      ((n + 1 - K n : ℕ) : ℝ)) = u n := rfl
  rw [hvscale] at hsδ
  rw [huscale]
  have hdeq : ((K n : ℝ) + bridgeSquares s) / v n - 1 =
      (u n / v n) * (bridgeSquares s / u n - (α + 1) / α) + bfun n := by
    dsimp only [bfun]
    field_simp [hupos.ne', hvpos.ne']
    ring
  have hbound : δ < (u n / v n) * |bridgeSquares s / u n - (α + 1) / α| + |bfun n| := by
    calc
      δ < |((K n : ℝ) + bridgeSquares s) / v n - 1| := hsδ
      _ = |(u n / v n) * (bridgeSquares s / u n - (α + 1) / α) + bfun n| := by rw [hdeq]
      _ ≤ |(u n / v n) * (bridgeSquares s / u n - (α + 1) / α)| + |bfun n| := abs_add_le _ _
      _ = (u n / v n) * |bridgeSquares s / u n - (α + 1) / α| + |bfun n| := by
          rw [abs_mul, abs_of_nonneg (div_nonneg hupos.le hvpos.le)]
  have hcnonneg : 0 ≤ u n / v n := div_nonneg hupos.le hvpos.le
  have hmain : (u n / v n) * |bridgeSquares s / u n - (α + 1) / α| ≤
      |bridgeSquares s / u n - (α + 1) / α| := by
    calc
      (u n / v n) * |bridgeSquares s / u n - (α + 1) / α|
        ≤ 1 * |bridgeSquares s / u n - (α + 1) / α| :=
          mul_le_mul_of_nonneg_right hcn (abs_nonneg _)
      _ = |bridgeSquares s / u n - (α + 1) / α| := one_mul _
  linarith

theorem largeLeaf_lukaSquareLimit (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (ρ c α : ℝ)
    (h : CompatibleLukaRows θ K) (hF : LargeEndpointPGF θ ρ c α)
    (hN : Tendsto (fun n => n + 1 - K n) atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    RowConvergesInProbability (fun n => lukaExcursionLaw θ (n + 1) (K n) (h n).2.2)
      (fun n a => lukaSquares a.val.val.val /
        positiveRowScale ((1 + α) * ((n : ℝ) + 1) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ)))) 1 := by
  have hα : 0 < α := hF.2.2.1
  have hKle : ∀ n, K n ≤ n + 1 := fun n => (h n).2.1
  have hKpos : ∀ n, 1 ≤ K n := fun n => (h n).1
  have hD : Tendsto (fun n => n + 1 - K n) atTop atTop := hN
  have hx : Tendsto (fun n => K n - 1) atTop atTop := largeLeaf_x_tendsto hrate
  have hrate_x : Tendsto (fun n => ((K n - 1 : ℕ) : ℝ) / (max (n + 1 - K n) 1 : ℕ))
      atTop atTop := largeLeaf_x_rate hKle hKpos hD hrate
  have hG' : LargeEndpointPGF (nonnegativeLukaWeights θ) ρ (c / ρ) α :=
    largeEndpointPGF_nonnegativeLukaWeights θ hF
  have hs : ∀ n, 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n + 1 - K n) (K n - 1) :=
    fun n => nonnegativeLukaNormalizer_pos θ K h n
  have hlim := largeEndpoint_squareLimit_reindex (nonnegativeLukaWeights θ) hG'
    (fun n => n + 1 - K n) (fun n => K n - 1) hD hx hrate_x hs
  exact squareLimit_lukaExcursion_large θ K α h hα hKle hD hrate hs hlim



end LukaLarge

open LukaLarge

/-- Theorem 4.3 (iii). -/
theorem theorem_4_3_iii_allRows (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (ρ c α : ℝ) (h : CompatibleLukaRows θ K)
    (_h0 : 0 < θ 0) (_hbranch : ∃ j : ℕ, 2 ≤ j ∧ 0 < θ j)
    (_hF : LargeEndpointPGF θ ρ c α)
    (_hN : Tendsto (fun n => n + 1 - K n) atTop atTop)
    (_hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1)) :
    BrownianLukaLimits θ K h
      (fun n => (1 + α) * ((n : ℝ) + 1) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ))) := by
  have hα : 0 < α := _hF.2.2.1
  have hvpos : ∀ᶠ n : ℕ in atTop,
      0 < (1 + α) * ((n : ℝ) + 1) ^ 2 / (α * ((n + 1 - K n : ℕ) : ℝ)) := by
    filter_upwards [_hN.eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < ((n + 1 - K n : ℕ) : ℝ) := by exact_mod_cast hn
    positivity
  refine ⟨hvpos, ?_, ?_⟩
  · have hbridge := largeLeaf_lukaBridgeLimit θ K ρ c α h _hF _hN _hrate
    have hexc := LukaSmall.tendsto_lukaExcursionLaw_of_tendsto_bridge θ K h
      (largeLeafB α K) (Eventually.of_forall fun n => largeLeafB_pos α K n)
      (LukaSmall.lukaBridgeTotal_pos θ K h) hbridge
    simpa only [largeLeafB] using hexc
  · exact largeLeaf_lukaSquareLimit θ K ρ c α h _hF _hN _hrate


end BiconditionedTreesMaps
