module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
public import BiconditionedTreesMaps.Proofs.LukaLargePGF
public import BiconditionedTreesMaps.Proofs.LukaLargeSpan
public import BiconditionedTreesMaps.Proofs.LukaLargeRows
public import BiconditionedTreesMaps.Proofs.LukaLargeCoupling
public import BiconditionedTreesMaps.Proofs.LukaSmall
public import BiconditionedTreesMaps.Proofs.LukaSmallSquares

/-! Theorem 4.3 (iii) along an arbitrary compatible size sequence. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps

namespace LukaLargeSizes

open LukaSmall

/-! ## Elementary row asymptotics -/

theorem largeLeaf_D_tendsto {n K : ℕ → ℕ}
    (hN : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => ((n j - K j : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hN

theorem largeLeaf_D_rate {n K : ℕ → ℕ} (hKle : ∀ j, K j ≤ n j) (hnpos : ∀ j, 1 ≤ n j)
    (hrate : Tendsto (fun j => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / (n j : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => (1 : ℝ) - (K j : ℝ) / (n j : ℝ)) atTop (𝓝 0) := by
    have := hrate.const_sub 1
    simpa using this
  refine h1.congr' ?_
  filter_upwards with j
  have hnR : (n j : ℝ) ≠ 0 := by
    exact_mod_cast (show n j ≠ 0 by have := hnpos j; omega)
  rw [Nat.cast_sub (hKle j), sub_div, div_self hnR]

theorem largeLeaf_n_tendsto {n K : ℕ → ℕ} (_hKle : ∀ j, K j ≤ n j)
    (hN : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto n atTop atTop :=
  Filter.tendsto_atTop_mono (fun j => Nat.sub_le (n j) (K j)) hN

theorem largeLeaf_K_tendsto {n K : ℕ → ℕ} (hKpos : ∀ j, 1 ≤ K j) (hKle : ∀ j, K j ≤ n j)
    (hn : Tendsto n atTop atTop)
    (hrate : Tendsto (fun j => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1)) :
    Tendsto K atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  have h1 : ∀ᶠ j in atTop, (1 / 2 : ℝ) < (K j : ℝ) / (n j : ℝ) := by
    filter_upwards [Metric.tendsto_nhds.1 hrate (1 / 2) (by norm_num)] with j hj
    rw [Real.dist_eq, abs_lt] at hj
    linarith
  have h2 : ∀ᶠ j : ℕ in atTop, (2 * (N : ℝ)) < (n j : ℝ) := by
    exact (tendsto_natCast_atTop_atTop.comp hn).eventually_gt_atTop (2 * (N : ℝ))
  filter_upwards [h1, h2] with j hj1 hj2
  have hnpos : (0 : ℝ) < (n j : ℝ) := by
    exact_mod_cast (show 0 < n j by have := hKpos j; have := hKle j; omega)
  have hK : (1 / 2 : ℝ) * (n j : ℝ) < (K j : ℝ) := by
    have := mul_lt_mul_of_pos_right hj1 hnpos
    field_simp [hnpos.ne'] at this
    linarith
  have hKN : (N : ℝ) < (K j : ℝ) := by linarith
  exact_mod_cast hKN.le

theorem largeLeaf_x_tendsto {n K : ℕ → ℕ} (hKpos : ∀ j, 1 ≤ K j) (hKle : ∀ j, K j ≤ n j)
    (hn : Tendsto n atTop atTop)
    (hrate : Tendsto (fun j => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => K j - 1) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [tendsto_atTop.1 (largeLeaf_K_tendsto hKpos hKle hn hrate) (N + 1)] with j hj
  omega

theorem largeLeaf_D_div_tendsto_zero {n K : ℕ → ℕ} (hKle : ∀ j, K j ≤ n j)
    (hnpos : ∀ j, 1 ≤ n j)
    (hrate : Tendsto (fun j => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / (n j : ℝ)) atTop (𝓝 0) :=
  largeLeaf_D_rate hKle hnpos hrate

theorem largeLeaf_x_rate {n K : ℕ → ℕ} (hKpos : ∀ j, 1 ≤ K j) (hKle : ∀ j, K j ≤ n j)
    (hnpos : ∀ j, 1 ≤ n j)
    (hD : Tendsto (fun j => n j - K j) atTop atTop)
    (hrate : Tendsto (fun j => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => ((K j - 1 : ℕ) : ℝ) / (max (n j - K j) 1 : ℕ)) atTop atTop := by
  have hDrate := largeLeaf_D_rate hKle hnpos hrate
  have hDpos : ∀ᶠ j in atTop, 0 < ((n j - K j : ℕ) : ℝ) / (n j : ℝ) := by
    filter_upwards [hD.eventually_gt_atTop 0] with j hj
    have hDj : 0 < n j - K j := hj
    have hnR : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hnpos j
    positivity
  have hD_to_gt : Tendsto (fun j : ℕ => ((n j - K j : ℕ) : ℝ) / (n j : ℝ))
      atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hDrate, hDpos⟩
  have hinv : Tendsto (fun j : ℕ => (((n j - K j : ℕ) : ℝ) / (n j : ℝ))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hD_to_gt
  have hratio1 : Tendsto (fun j : ℕ => (n j : ℝ) / ((n j - K j : ℕ) : ℝ)) atTop atTop := by
    refine hinv.congr' ?_
    filter_upwards [hD.eventually_gt_atTop 0] with j hj
    have hDj : 0 < n j - K j := hj
    have hnR : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hnpos j
    have hne : (((n j - K j : ℕ) : ℝ) / (n j : ℝ)) ≠ 0 := by positivity
    field_simp [hne]
  have hsub : Tendsto (fun j : ℕ => (n j : ℝ) / ((n j - K j : ℕ) : ℝ) - 1) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hratio1.eventually_ge_atTop (M + 1)] with j hj
    linarith
  have hratio' : Tendsto (fun j : ℕ => ((n j : ℝ) - 1) / ((n j - K j : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hratio1.eventually_ge_atTop (M + 2), hD.eventually_ge_atTop 1] with j hj hDj
    have hDpos : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n j - K j by omega)
    have hD1 : (1 : ℝ) ≤ ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
    have hle : (n j : ℝ) / ((n j - K j : ℕ) : ℝ) - 1 ≤
        ((n j : ℝ) - 1) / ((n j - K j : ℕ) : ℝ) := by
      have h1 : (n j : ℝ) / ((n j - K j : ℕ) : ℝ) - 1 =
          ((n j : ℝ) - ((n j - K j : ℕ) : ℝ)) / ((n j - K j : ℕ) : ℝ) := by
        field_simp [hDpos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) hDpos.le
    linarith
  have hsub' : Tendsto (fun j : ℕ => ((n j : ℝ) - 1) / ((n j - K j : ℕ) : ℝ) - 1)
      atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hratio'.eventually_ge_atTop (M + 1)] with j hj
    linarith
  have hK_relation : ∀ᶠ j : ℕ in atTop,
      ((K j - 1 : ℕ) : ℝ) = ((n j : ℝ) - 1) - ((n j - K j : ℕ) : ℝ) := by
    filter_upwards with j
    have h1 : n j - K j ≤ n j - 1 := by have := hKpos j; have := hKle j; omega
    have h2 : K j - 1 = (n j - 1) - (n j - K j) := by
      have := hKpos j; have := hKle j; omega
    rw [h2, Nat.cast_sub h1, Nat.cast_sub (by have := hnpos j; omega : 1 ≤ n j), Nat.cast_one]
  have hmax : ∀ᶠ j : ℕ in atTop, max (n j - K j) 1 = n j - K j := by
    filter_upwards [hD.eventually_ge_atTop 1] with j hj
    exact max_eq_left hj
  refine hsub'.congr' ?_
  filter_upwards [hD.eventually_gt_atTop 0, hmax, hK_relation] with j hDj hmaxj hKj
  have hDn : 0 < n j - K j := hDj
  have hDnR : ((n j - K j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hDn)
  have hDcast : ((max (n j - K j) 1 : ℕ) : ℝ) = ((n j - K j : ℕ) : ℝ) := by rw [hmaxj]
  rw [hKj, hDcast]
  field_simp [hDnR]

/-! ## The scales of Theorem 4.3 (iii) -/

noncomputable def largeLeafB (α : ℝ) (n K : ℕ → ℕ) (j : ℕ) : ℝ :=
  Real.sqrt (positiveRowScale ((1 + α) * (n j : ℝ) ^ 2 /
    (α * ((n j - K j : ℕ) : ℝ))))

noncomputable def largeLeafS (α : ℝ) (n K : ℕ → ℕ) (j : ℕ) : ℝ :=
  positiveRowScale (Real.sqrt (((K j - 1 : ℕ) : ℝ) ^ 2 /
    (α * ((n j - K j : ℕ) : ℝ))))

noncomputable def largeLeafL (n K : ℕ → ℕ) (j : ℕ) : ℝ :=
  positiveRowScale (Real.sqrt ((n j - K j : ℕ) : ℝ))

theorem largeLeafB_pos (α : ℝ) (n K : ℕ → ℕ) (j : ℕ) : 0 < largeLeafB α n K j := by
  unfold largeLeafB positiveRowScale
  split_ifs with h
  · exact Real.sqrt_pos.2 h
  · exact Real.sqrt_pos.2 (by norm_num)

theorem largeLeafS_pos {α : ℝ} (hα : 0 < α) {n K : ℕ → ℕ}
    (hD : Tendsto (fun j => n j - K j) atTop atTop) (hx : Tendsto (fun j => K j - 1) atTop atTop) :
    ∀ᶠ j in atTop, 0 < largeLeafS α n K j := by
  filter_upwards [hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with j hDj hxj
  have hxjR : (0 : ℝ) < ((K j - 1 : ℕ) : ℝ) := by exact_mod_cast hxj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hpos : 0 < ((K j - 1 : ℕ) : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ)) :=
    div_pos (pow_pos hxjR 2) (mul_pos hα hDjR)
  unfold largeLeafS positiveRowScale
  rw [ite_eq_left (Real.sqrt_pos.2 hpos)]
  exact Real.sqrt_pos.2 hpos

theorem largeLeafL_pos (n K : ℕ → ℕ) (j : ℕ) : 0 < largeLeafL n K j := by
  unfold largeLeafL positiveRowScale
  split_ifs with h
  · exact h
  · norm_num

theorem largeLeafB_ne_zero (α : ℝ) (n K : ℕ → ℕ) (j : ℕ) : largeLeafB α n K j ≠ 0 :=
  (largeLeafB_pos α n K j).ne'

theorem largeLeafS_ne_zero (α : ℝ) (n K : ℕ → ℕ) (j : ℕ) : largeLeafS α n K j ≠ 0 := by
  unfold largeLeafS positiveRowScale
  split_ifs with h
  · exact h.ne'
  · norm_num

theorem largeLeafL_ne_zero (n K : ℕ → ℕ) (j : ℕ) : largeLeafL n K j ≠ 0 :=
  (largeLeafL_pos n K j).ne'

/-- The asymptotic formula for `largeLeafB`. -/
theorem largeLeafB_eq {α : ℝ} (hα : 0 < α) {n K : ℕ → ℕ}
    (hD : Tendsto (fun j => n j - K j) atTop atTop) :
    ∀ᶠ j in atTop, largeLeafB α n K j =
      Real.sqrt ((1 + α) / α) * (n j : ℝ) /
        Real.sqrt ((n j - K j : ℕ) : ℝ) := by
  filter_upwards [hD.eventually_gt_atTop 0] with j hDj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hαR : (0 : ℝ) < α := hα
  have hnR : (0 : ℝ) < (n j : ℝ) := by
    exact_mod_cast (show 0 < n j by have := hDj; omega)
  have hvpos : 0 < (1 + α) * (n j : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ)) := by positivity
  unfold largeLeafB positiveRowScale
  rw [ite_eq_left hvpos]
  have harg : (1 + α) * (n j : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ)) =
      ((1 + α) / α) * ((n j : ℝ) / Real.sqrt ((n j - K j : ℕ) : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hDjR.le]
    field_simp [hαR.ne', hDjR.ne']
  rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- The asymptotic formula for `largeLeafL`. -/
theorem largeLeafL_eq {n K : ℕ → ℕ}
    (hD : Tendsto (fun j => n j - K j) atTop atTop) :
    ∀ᶠ j in atTop, largeLeafL n K j = Real.sqrt ((n j - K j : ℕ) : ℝ) := by
  filter_upwards [hD.eventually_gt_atTop 0] with j hDj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  unfold largeLeafL positiveRowScale
  exact ite_eq_left (Real.sqrt_pos.2 hDjR)

/-- The asymptotic formula for `largeLeafS`. -/
theorem largeLeafS_eq {α : ℝ} (hα : 0 < α) {n K : ℕ → ℕ}
    (hD : Tendsto (fun j => n j - K j) atTop atTop)
    (hx : Tendsto (fun j => K j - 1) atTop atTop) :
    ∀ᶠ j in atTop, largeLeafS α n K j =
      Real.sqrt (((K j - 1 : ℕ) : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ))) := by
  filter_upwards [hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with j hDj hxj
  have hxjR : (0 : ℝ) < ((K j - 1 : ℕ) : ℝ) := by exact_mod_cast hxj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hpos : 0 < ((K j - 1 : ℕ) : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ)) :=
    div_pos (pow_pos hxjR 2) (mul_pos hα hDjR)
  unfold largeLeafS positiveRowScale
  exact ite_eq_left (Real.sqrt_pos.2 hpos)

theorem largeLeaf_S_div_B {α : ℝ} (hα : 0 < α) {n K : ℕ → ℕ}
    (hKpos : ∀ j, 1 ≤ K j) (hKle : ∀ j, K j ≤ n j)
    (hD : Tendsto (fun j => n j - K j) atTop atTop)
    (hx : Tendsto (fun j => K j - 1) atTop atTop)
    (hrate : Tendsto (fun j => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => largeLeafS α n K j / largeLeafB α n K j) atTop
      (𝓝 (1 / Real.sqrt (1 + α))) := by
  have hB := largeLeafB_eq hα hD
  have hS := largeLeafS_eq hα hD hx
  have hn := largeLeaf_n_tendsto hKle hD
  have hnpos : ∀ j, 1 ≤ n j := fun j => le_trans (hKpos j) (hKle j)
  have hratio : Tendsto (fun j : ℕ => ((K j - 1 : ℕ) : ℝ) / (n j : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1) := hrate
    have h2 : Tendsto (fun j : ℕ => (n j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    have hsub := h1.sub h2
    have hzero : (1 : ℝ) - 0 = 1 := by norm_num
    rw [hzero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with j hn
    have hK1 : ((K j - 1 : ℕ) : ℝ) = (K j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K j), Nat.cast_one]
    rw [hK1]
    have hnR : (n j : ℝ) ≠ 0 := by
      exact_mod_cast (show n j ≠ 0 by have := hnpos j; omega)
    field_simp [hnR]
  have hlim : Tendsto (fun j : ℕ =>
      |((K j - 1 : ℕ) : ℝ)| / (Real.sqrt (1 + α) * (n j : ℝ))) atTop
      (𝓝 (1 / Real.sqrt (1 + α))) := by
    have h1 : Tendsto (fun j : ℕ => |((K j - 1 : ℕ) : ℝ)| / (n j : ℝ)) atTop (𝓝 1) := by
      have habs := hratio.abs
      rw [abs_one] at habs
      refine habs.congr' ?_
      filter_upwards with j
      have hnR : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hnpos j
      rw [abs_div, abs_of_pos hnR]
    have h2 : Tendsto (fun j : ℕ => (Real.sqrt (1 + α))⁻¹) atTop (𝓝 (Real.sqrt (1 + α))⁻¹) :=
      tendsto_const_nhds
    have hmul := h1.mul h2
    refine hmul.congr' ?_
    filter_upwards with j
    field_simp
  refine hlim.congr' ?_
  filter_upwards [hB, hS, hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with j hBj hSj hDj hxj
  have hxjR : (0 : ℝ) < ((K j - 1 : ℕ) : ℝ) := by exact_mod_cast hxj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hBeq : Real.sqrt ((1 + α) / α) * (n j : ℝ) /
      Real.sqrt ((n j - K j : ℕ) : ℝ) =
      (Real.sqrt (1 + α) * (n j : ℝ)) /
        (Real.sqrt α * Real.sqrt ((n j - K j : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 1 + α)]
    field_simp
  have hnum : Real.sqrt (((K j - 1 : ℕ) : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ))) =
      |((K j - 1 : ℕ) : ℝ)| / (Real.sqrt α * Real.sqrt ((n j - K j : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_mul hα.le]
  rw [hBj, hSj, hBeq, hnum]
  have hαpos : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hDsqrt : 0 < Real.sqrt ((n j - K j : ℕ) : ℝ) := Real.sqrt_pos.2 hDjR
  have h1α : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.2 (by linarith)
  have hnR : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hnpos j
  field_simp [hαpos.ne', hDsqrt.ne', h1α.ne', hnR.ne']

theorem largeLeaf_L_div_D {n K : ℕ → ℕ}
    (hD : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => |largeLeafL n K j| / ((n j - K j : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hL := largeLeafL_eq hD
  have hsqrt_top : Tendsto (fun j : ℕ => Real.sqrt ((n j - K j : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (largeLeaf_D_tendsto hD)
  have hinv : Tendsto (fun j : ℕ => (Real.sqrt ((n j - K j : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  refine hinv.congr' ?_
  filter_upwards [hL, hD.eventually_gt_atTop 0] with j hLj hDj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hsqrtpos : 0 < Real.sqrt ((n j - K j : ℕ) : ℝ) := Real.sqrt_pos.2 hDjR
  rw [hLj, abs_of_pos hsqrtpos]
  have hsq : Real.sqrt ((n j - K j : ℕ) : ℝ) ^ 2 = ((n j - K j : ℕ) : ℝ) :=
    Real.sq_sqrt hDjR.le
  field_simp [hDjR.ne', hsqrtpos.ne']
  linarith [hsq]

theorem largeLeaf_Dcoeff_limit {α : ℝ} (hα : 0 < α) {n K : ℕ → ℕ}
    (hD : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => largeLeafL n K j / largeLeafB α n K j *
      ((n j : ℝ) / ((n j - K j : ℕ) : ℝ))) atTop (𝓝 (Real.sqrt (α / (1 + α)))) := by
  refine (tendsto_const_nhds (x := Real.sqrt (α / (1 + α)))).congr' ?_
  filter_upwards [largeLeafL_eq hD, largeLeafB_eq hα hD, hD.eventually_gt_atTop 0] with j hLj hBj hDj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hnR : (0 : ℝ) < (n j : ℝ) := by
    exact_mod_cast (show 0 < n j by have := hDj; omega)
  have hDsqrt : 0 < Real.sqrt ((n j - K j : ℕ) : ℝ) := Real.sqrt_pos.2 hDjR
  have h1α : 0 < Real.sqrt ((1 + α) / α) := Real.sqrt_pos.2 (by positivity)
  have hsqrt_eq : Real.sqrt (α / (1 + α)) = 1 / Real.sqrt ((1 + α) / α) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [hLj, hBj, hsqrt_eq]
  have hsqD : Real.sqrt ((n j - K j : ℕ) : ℝ) ^ 2 = ((n j - K j : ℕ) : ℝ) :=
    Real.sq_sqrt hDjR.le
  field_simp [hDjR.ne', hDsqrt.ne', h1α.ne', hnR.ne']
  nlinarith [hsqD]

theorem largeLeaf_R_common_limit {α : ℝ} (hα : 0 < α) {n K : ℕ → ℕ}
    (hD : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j : ℕ => (n j : ℝ) /
      (((n j - K j : ℕ) : ℝ) * largeLeafB α n K j)) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun j : ℕ => Real.sqrt ((n j - K j : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (largeLeaf_D_tendsto hD)
  have hc : 0 < Real.sqrt ((1 + α) / α) := Real.sqrt_pos.2 (by positivity)
  have hden_top : Tendsto (fun j : ℕ => Real.sqrt ((1 + α) / α) *
      Real.sqrt ((n j - K j : ℕ) : ℝ)) atTop atTop :=
    hsqrt_top.const_mul_atTop hc
  have hinv : Tendsto (fun j : ℕ => (Real.sqrt ((1 + α) / α) *
      Real.sqrt ((n j - K j : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden_top
  refine hinv.congr' ?_
  filter_upwards [largeLeafB_eq hα hD, hD.eventually_gt_atTop 0] with j hBj hDj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hnR : (0 : ℝ) < (n j : ℝ) := by
    exact_mod_cast (show 0 < n j by have := hDj; omega)
  have hDsqrt : 0 < Real.sqrt ((n j - K j : ℕ) : ℝ) := Real.sqrt_pos.2 hDjR
  have hcpos : 0 < Real.sqrt ((1 + α) / α) := Real.sqrt_pos.2 (by positivity)
  rw [hBj]
  have hsqD : Real.sqrt ((n j - K j : ℕ) : ℝ) ^ 2 = ((n j - K j : ℕ) : ℝ) :=
    Real.sq_sqrt hDjR.le
  field_simp [hDjR.ne', hDsqrt.ne', hcpos.ne', hnR.ne']
  nlinarith [hsqD]

theorem largeLeaf_R_limit {α : ℝ} (hα : 0 < α) {n K : ℕ → ℕ} (hKle : ∀ j, K j ≤ n j)
    (hD : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => ((K j : ℝ) / ((n j - K j : ℕ) : ℝ) + 1) /
      |largeLeafB α n K j|) atTop (𝓝 0) := by
  refine (largeLeaf_R_common_limit hα hD).congr' ?_
  filter_upwards [hD.eventually_gt_atTop 0] with j hDj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hBpos := largeLeafB_pos α n K j
  have hKD : (K j : ℝ) + ((n j - K j : ℕ) : ℝ) = (n j : ℝ) := by
    rw [Nat.cast_sub (hKle j)]
    ring
  rw [abs_of_pos hBpos]
  field_simp [hDjR.ne', hBpos.ne']
  linarith [hKD]

theorem largeLeaf_R2_limit {α : ℝ} (hα : 0 < α) {n K : ℕ → ℕ}
    (hD : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j : ℕ => (n j : ℝ) /
      (|largeLeafB α n K j| * ((n j - K j : ℕ) : ℝ))) atTop (𝓝 0) := by
  refine (largeLeaf_R_common_limit hα hD).congr' ?_
  filter_upwards [hD.eventually_gt_atTop 0] with j hDj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hBpos := largeLeafB_pos α n K j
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
      (binaryMaskLaw m (m - K) hl').map (fun l' => g (LukaLarge.complementToK hKm l')) := by
  calc
    (binaryMaskLaw m K hl).map g =
        ((binaryMaskLaw m K hl).map (LukaLarge.complementBinaryEquiv m K hKm)).map
          (fun l' => g ((LukaLarge.complementBinaryEquiv m K hKm).symm l')) := by
          rw [PMF.map_comp]
          congr 1
          funext l
          simp
    _ = (binaryMaskLaw m (m - K) hl').map (fun l' => g (LukaLarge.complementToK hKm l')) := by
          rw [LukaLarge.binaryMaskLaw_complement m K hKm hl hl']
          rfl

theorem lukaBridgeTotal_pos (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (j : ℕ) : 0 < lukaBridgeTotal θ (n j) (K j) := by
  have hn : 0 < n j := by
    have h1 := (h j).1
    have h2 := (h j).2.1
    omega
  rw [lukaBridgeTotal_eq_mul_lukaExcursionTotal]
  exact mul_pos (by exact_mod_cast hn : (0 : ℝ≥0) < (n j : ℝ≥0)) (h j).2.2

theorem nonnegativeLukaNormalizer_pos (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (j : ℕ) :
    0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) := by
  obtain ⟨hs, _, _⟩ := lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1
    (lukaBridgeTotal_pos θ n K h j)
  exact hs

theorem largeLeaf_lukaBridgeLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (ρ c α : ℝ)
    (h : CompatibleLukaSizes θ n K) (hF : LargeEndpointPGF θ ρ c α)
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (hrate : Tendsto (fun j => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => pmfProbability ((lukaBridgeLaw θ (n j) (K j)
      (lukaBridgeTotal_pos θ n K h j)).map
      (fun a => stepPath a.val.val (largeLeafB α n K j)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
  have hα : 0 < α := hF.2.2.1
  have hKle : ∀ j, K j ≤ n j := fun j => (h j).2.1
  have hKpos : ∀ j, 1 ≤ K j := fun j => (h j).1
  have hnpos : ∀ j, 1 ≤ n j := fun j => le_trans (hKpos j) (hKle j)
  have hn : Tendsto n atTop atTop := largeLeaf_n_tendsto hKle hN
  have hmtop : Tendsto (fun j : ℕ => ((n j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hD : Tendsto (fun j => n j - K j) atTop atTop := hN
  have hx : Tendsto (fun j => K j - 1) atTop atTop :=
    largeLeaf_x_tendsto hKpos hKle hn hrate
  have hrate_x : Tendsto (fun j => ((K j - 1 : ℕ) : ℝ) / (max (n j - K j) 1 : ℕ))
      atTop atTop := largeLeaf_x_rate hKpos hKle hnpos hD hrate
  have hG' : LargeEndpointPGF (nonnegativeLukaWeights θ) ρ (c / ρ) α :=
    LukaLarge.largeEndpointPGF_nonnegativeLukaWeights θ hF
  have hDnonneg : ∀ j, 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ)
      (n j - K j) (K j - 1) := fun j => nonnegativeLukaNormalizer_pos θ n K h j
  have hDmask : ∀ j, 0 < WeightedBridge.normalizer binaryMaskWeights (n j) (n j - K j) :=
    fun j => normalizer_pos_of_le _ (by norm_num [binaryMaskWeights]) (by norm_num [binaryMaskWeights])
      (Nat.sub_le _ _)
  have hDmask' : ∀ j, 0 < WeightedBridge.normalizer binaryMaskWeights (n j) (K j) :=
    fun j => normalizer_pos_of_le _ (by norm_num [binaryMaskWeights]) (by norm_num [binaryMaskWeights])
      (hKle j)
  have hp : Tendsto (fun j => pmfProbability ((WeightedBridge.law (nonnegativeLukaWeights θ)
        (n j - K j) (K j - 1) (hDnonneg j)).map
      (fun s => movingWalkPath (K j - 1) (largeLeafS α n K j) (n j - K j)
        (extendIncrements s.val)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
    have h := LukaLarge.largeEndpoint_bridgeLimit_reindex (nonnegativeLukaWeights θ) hG'
      (fun j => n j - K j) (fun j => K j - 1) hD hx hrate_x hDnonneg
    refine h.congr fun j => ?_
    apply ProbabilityMeasure.toMeasure_injective
    let lukaLargeNonnegMeasurable : MeasurableSpace (WeightedBridge.Bridge (n j - K j) (K j - 1)) := ⊤
    exact PMF.toMeasure_map _ _ (measurable_of_countable _)
  have hrate_m : Tendsto (fun j => (K j : ℝ) / (max (n j) 1 : ℕ)) atTop (𝓝 1) := by
    have hmax : ∀ j : ℕ, max (n j) 1 = n j := fun j => max_eq_left (hnpos j)
    simpa [hmax] using hrate
  have hq : Tendsto (fun j => pmfProbability ((binaryMaskLaw (n j) (n j - K j) (hDmask j)).map
      (fun l' : BinaryBridge (n j) (n j - K j) =>
        movingWalkPath (n j - K j) (largeLeafL n K j) (n j)
          (extendIncrements l'.1.val)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
    have h := LukaLarge.binaryMask_complement_limit n K hKle hn hD hrate_m hDmask
    refine h.congr fun j => ?_
    unfold largeLeafL
    simp only [← Nat.cast_sub (hKle j)]
  have hmK : ∀ᶠ j in atTop, K j < n j :=
    (hD.eventually_gt_atTop 0).mono fun j hj => by
      have : 0 < n j - K j := hj
      omega
  have hsep := LukaLarge.tendsto_separatedLukaLaw_large (m := n) (K := K)
    hKpos hKle hmK (fun j => WeightedBridge.law (nonnegativeLukaWeights θ)
      (n j - K j) (K j - 1) (hDnonneg j))
    (fun j => binaryMaskLaw (n j) (n j - K j) (hDmask j))
    (largeLeafB α n K) (largeLeafS α n K) (largeLeafL n K)
    (largeLeafB_ne_zero α n K) (largeLeafS_ne_zero α n K) (largeLeafL_ne_zero n K)
    (1 / Real.sqrt (1 + α)) (Real.sqrt (α / (1 + α))) (largeLeaf_hab hα)
    hmtop
    (largeLeaf_L_div_D hD) (largeLeaf_R_limit hα hKle hD)
    (largeLeaf_R2_limit hα hD)
    (largeLeaf_S_div_B hα hKpos hKle hD hx hrate)
    (largeLeaf_Dcoeff_limit hα hD) hp hq
  refine hsep.congr fun j => ?_
  apply congrArg pmfProbability
  obtain ⟨hs, hl, heq⟩ := lukaBridgeLaw_map_word_eq_separated θ (n j) (K j) (hKpos j) (hKle j)
    (lukaBridgeTotal_pos θ n K h j)
  have hbridge : (WeightedBridge.law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) hs).bind
      (fun s => (binaryMaskLaw (n j) (K j) hl).map
        (fun l => stepPath (separatedLukaWord s l.1) (largeLeafB α n K j))) =
      (lukaBridgeLaw θ (n j) (K j) (lukaBridgeTotal_pos θ n K h j)).map
        (fun a => stepPath a.val.val (largeLeafB α n K j)) := by
    have hmap := congrArg (fun r : PMF (List ℤ) =>
      r.map (fun x : List ℤ => stepPath x (largeLeafB α n K j))) heq
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap
  calc
    (WeightedBridge.law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (hDnonneg j)).bind
        (fun s => (binaryMaskLaw (n j) (n j - K j) (hDmask j)).map
          (fun l' => stepPath (separatedLukaWord s (LukaLarge.complementToK (hKle j) l').1)
            (largeLeafB α n K j))) =
        (WeightedBridge.law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) hs).bind
          (fun s => (binaryMaskLaw (n j) (K j) hl).map
            (fun l => stepPath (separatedLukaWord s l.1) (largeLeafB α n K j))) := by
        rw [Subsingleton.elim hs (hDnonneg j)]
        congr 1
        funext s
        exact (map_binaryMaskLaw_eq_complement (hKle j) hl (hDmask j)
          (g := fun l => stepPath (separatedLukaWord s l.1) (largeLeafB α n K j))).symm
    _ = (lukaBridgeLaw θ (n j) (K j) (lukaBridgeTotal_pos θ n K h j)).map
          (fun a => stepPath a.val.val (largeLeafB α n K j)) := hbridge

private lemma positiveRowScale_eq_of_pos {s : ℝ} (hs : 0 < s) : positiveRowScale s = s := by
  unfold positiveRowScale
  exact ite_eq_left hs

private lemma positiveRowScale_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < positiveRowScale s := by
  rw [positiveRowScale_eq_of_pos hs]
  exact hs

/-! ## The large-leaf square limit -/

theorem squareLimit_lukaExcursion_large (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (α : ℝ)
    (h : CompatibleLukaSizes θ n K) (hα : 0 < α)
    (hD : Tendsto (fun j => n j - K j) atTop atTop)
    (hrate : Tendsto (fun j => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1))
    (hs : ∀ j, 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1))
    (hlim : RowConvergesInProbability
      (fun j => WeightedBridge.law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (hs j))
      (fun j s => bridgeSquares s /
        positiveRowScale ((((K j - 1 : ℕ) : ℝ) ^ 2) / ((n j - K j : ℕ) : ℝ)))
      ((α + 1) / α)) :
    RowConvergesInProbability (fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2)
      (fun j a => lukaSquares a.val.val.val /
        positiveRowScale ((1 + α) * (n j : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ)))) 1 := by
  have hKpos : ∀ j, 1 ≤ K j := fun j => (h j).1
  have hKle : ∀ j, K j ≤ n j := fun j => (h j).2.1
  have hnpos : ∀ j, 1 ≤ n j := fun j => le_trans (hKpos j) (hKle j)
  have hn : Tendsto n atTop atTop := largeLeaf_n_tendsto hKle hD
  have hx : Tendsto (fun j => K j - 1) atTop atTop := largeLeaf_x_tendsto hKpos hKle hn hrate
  -- Simplification of the two scales eventually.
  let u (j : ℕ) : ℝ := positiveRowScale ((((K j - 1 : ℕ) : ℝ) ^ 2) / ((n j - K j : ℕ) : ℝ))
  let v (j : ℕ) : ℝ := positiveRowScale ((1 + α) * (n j : ℝ) ^ 2 /
    (α * ((n j - K j : ℕ) : ℝ)))
  have hu_pos : ∀ᶠ j in atTop, 0 < u j := by
    filter_upwards [hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with j hDj hxj
    have hxjR : (0 : ℝ) < ((K j - 1 : ℕ) : ℝ) := by exact_mod_cast hxj
    have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
    exact positiveRowScale_pos_of_pos (by positivity)
  have hv_pos : ∀ᶠ j in atTop, 0 < v j := by
    filter_upwards [hD.eventually_gt_atTop 0] with j hDj
    have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
    have hnR : (0 : ℝ) < (n j : ℝ) := by
      exact_mod_cast (show 0 < n j by have := hDj; omega)
    exact positiveRowScale_pos_of_pos (by positivity)
  have hu_eq : ∀ᶠ j in atTop, u j = (((K j - 1 : ℕ) : ℝ) ^ 2) / ((n j - K j : ℕ) : ℝ) := by
    filter_upwards [hD.eventually_gt_atTop 0, hx.eventually_gt_atTop 0] with j hDj hxj
    have hxjR : (0 : ℝ) < ((K j - 1 : ℕ) : ℝ) := by exact_mod_cast hxj
    have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
    exact positiveRowScale_eq_of_pos (by positivity)
  have hv_eq : ∀ᶠ j in atTop, v j = (1 + α) * (n j : ℝ) ^ 2 /
      (α * ((n j - K j : ℕ) : ℝ)) := by
    filter_upwards [hD.eventually_gt_atTop 0] with j hDj
    have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
    have hnR : (0 : ℝ) < (n j : ℝ) := by
      exact_mod_cast (show 0 < n j by have := hDj; omega)
    exact positiveRowScale_eq_of_pos (by positivity)
  -- Limit of the coefficient c_n = u_n / v_n.
  have hc_limit : Tendsto (fun j => u j / v j) atTop (𝓝 (α / (1 + α))) := by
    have hx_ratio : Tendsto (fun j : ℕ => ((K j - 1 : ℕ) : ℝ) / (n j : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun j : ℕ => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1) := hrate
      have h2 : Tendsto (fun j : ℕ => (n j : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
      have hsub := h1.sub h2
      have hzero : (1 : ℝ) - 0 = 1 := by norm_num
      rw [hzero] at hsub
      refine hsub.congr' ?_
      filter_upwards [hx.eventually_gt_atTop 0] with j hj
      have hK1 : ((K j - 1 : ℕ) : ℝ) = (K j : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := hKpos j; omega : 1 ≤ K j), Nat.cast_one]
      rw [hK1]
      have hnR : (n j : ℝ) ≠ 0 := by
        exact_mod_cast (show n j ≠ 0 by have := hnpos j; omega)
      field_simp [hnR]
    have hsq : Tendsto (fun j : ℕ => (((K j - 1 : ℕ) : ℝ) / (n j : ℝ)) ^ 2) atTop (𝓝 1) := by
      simpa using hx_ratio.pow 2
    have hconst : Tendsto (fun j : ℕ => (α / (1 + α)) *
        ((((K j - 1 : ℕ) : ℝ) / (n j : ℝ)) ^ 2)) atTop (𝓝 (α / (1 + α))) := by
      simpa using hsq.const_mul (α / (1 + α))
    refine hconst.congr' ?_
    filter_upwards [hu_eq, hv_eq, hD.eventually_gt_atTop 0] with j huj hvj hDj
    have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
    have hnR : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hnpos j
    rw [huj, hvj]
    field_simp [hDjR.ne', hα.ne', hnR.ne']
  -- Limit of the additive remainder b_j.
  let bfun (j : ℕ) : ℝ := (K j : ℝ) / v j + (u j / v j) * ((α + 1) / α) - 1
  have hb_limit : Tendsto bfun atTop (𝓝 0) := by
    have hKD : Tendsto (fun j : ℕ => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1) := hrate
    have hDm : Tendsto (fun j : ℕ => ((n j - K j : ℕ) : ℝ) / (n j : ℝ)) atTop (𝓝 0) :=
      largeLeaf_D_rate hKle hnpos hrate
    have hKv : Tendsto (fun j : ℕ => (K j : ℝ) / v j) atTop (𝓝 0) := by
      have hprod : Tendsto (fun j : ℕ => (α / (1 + α)) *
          ((K j : ℝ) / (n j : ℝ)) *
          (((n j - K j : ℕ) : ℝ) / (n j : ℝ))) atTop (𝓝 0) := by
        have h := (hKD.mul hDm).const_mul (α / (1 + α))
        simpa only [mul_assoc, one_mul, mul_zero] using h
      refine hprod.congr' ?_
      filter_upwards [hv_eq, hD.eventually_gt_atTop 0] with j hvj hDj
      have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
      have hnR : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hnpos j
      rw [hvj]
      field_simp [hDjR.ne', hα.ne', hnR.ne']
    have hc := hc_limit.mul_const ((α + 1) / α)
    have hconst : Tendsto (fun j : ℕ => (u j / v j) * ((α + 1) / α)) atTop (𝓝 1) := by
      have hval : α / (1 + α) * ((α + 1) / α) = 1 := by
        have h1 : (1 : ℝ) + α ≠ 0 := by positivity
        field_simp [hα.ne', h1]
        ring
      have hc' : Tendsto (fun j : ℕ => (u j / v j) * ((α + 1) / α)) atTop
          (𝓝 (α / (1 + α) * ((α + 1) / α))) := hc
      rwa [hval] at hc'
    have h := (hKv.add hconst).sub_const 1
    simpa [bfun] using h
  -- Event-inclusion eventually, with ε = δ / 2.
  intro δ hδ
  have hc_le_one : ∀ᶠ j in atTop, u j / v j ≤ 1 := by
    have hlt : α / (1 + α) < 1 := by
      have h1 : (0 : ℝ) < 1 + α := by linarith
      rw [div_lt_one h1]
      linarith
    exact hc_limit.eventually (Iio_mem_nhds hlt) |>.mono fun j hj => le_of_lt hj
  have hb_small : ∀ᶠ j in atTop, |bfun j| < δ / 2 := by
    filter_upwards [Metric.tendsto_nhds.1 hb_limit (δ / 2) (half_pos hδ)] with j hj
    rwa [Real.dist_eq, sub_zero] at hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim (δ / 2) (half_pos hδ))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hc_le_one, hb_small, hu_eq, hv_eq, hD.eventually_gt_atTop 0,
    hx.eventually_gt_atTop 0] with j hcj hbj huj hvj hDj hxj
  have hxjR : (0 : ℝ) < ((K j - 1 : ℕ) : ℝ) := by exact_mod_cast hxj
  have hDjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hDj
  have hnR : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hnpos j
  have hupos : 0 < u j := by rw [huj]; positivity
  have hvpos : 0 < v j := by rw [hvj]; positivity
  let A : Set ℝ := {x | δ < |x / positiveRowScale ((1 + α) * (n j : ℝ) ^ 2 /
    (α * ((n j - K j : ℕ) : ℝ))) - 1|}
  have hmap := congrArg (fun p : PMF ℝ => p.toOuterMeasure A)
    (map_lukaExcursionLaw_lukaSquares θ (n j) (K j) (hKpos j) (hKle j) (h j).2.2 (hs j))
  simp only [PMF.toOuterMeasure_map_apply] at hmap
  have hset : {a : LukaExcursion (n j) (K j) | δ <
      |lukaSquares a.val.val.val /
        positiveRowScale ((1 + α) * (n j : ℝ) ^ 2 /
          (α * ((n j - K j : ℕ) : ℝ))) - 1|} =
      (fun a : LukaExcursion (n j) (K j) => lukaSquares a.val.val.val) ⁻¹' A := rfl
  rw [hset, hmap]
  apply MeasureTheory.OuterMeasure.mono
  intro s
  change δ < |((K j : ℝ) + bridgeSquares s) /
      positiveRowScale ((1 + α) * (n j : ℝ) ^ 2 /
        (α * ((n j - K j : ℕ) : ℝ))) - 1| →
    δ / 2 < |bridgeSquares s / positiveRowScale ((((K j - 1 : ℕ) : ℝ) ^ 2) /
      ((n j - K j : ℕ) : ℝ)) - (α + 1) / α|
  intro hsδ
  have hvscale : positiveRowScale ((1 + α) * (n j : ℝ) ^ 2 /
      (α * ((n j - K j : ℕ) : ℝ))) = v j := rfl
  have huscale : positiveRowScale ((((K j - 1 : ℕ) : ℝ) ^ 2) /
      ((n j - K j : ℕ) : ℝ)) = u j := rfl
  rw [hvscale] at hsδ
  rw [huscale]
  have hdeq : ((K j : ℝ) + bridgeSquares s) / v j - 1 =
      (u j / v j) * (bridgeSquares s / u j - (α + 1) / α) + bfun j := by
    dsimp only [bfun]
    field_simp [hupos.ne', hvpos.ne']
    ring
  have hbound : δ < (u j / v j) * |bridgeSquares s / u j - (α + 1) / α| + |bfun j| := by
    calc
      δ < |((K j : ℝ) + bridgeSquares s) / v j - 1| := hsδ
      _ = |(u j / v j) * (bridgeSquares s / u j - (α + 1) / α) + bfun j| := by rw [hdeq]
      _ ≤ |(u j / v j) * (bridgeSquares s / u j - (α + 1) / α)| + |bfun j| := abs_add_le _ _
      _ = (u j / v j) * |bridgeSquares s / u j - (α + 1) / α| + |bfun j| := by
          rw [abs_mul, abs_of_nonneg (div_nonneg hupos.le hvpos.le)]
  have hcnonneg : 0 ≤ u j / v j := div_nonneg hupos.le hvpos.le
  have hmain : (u j / v j) * |bridgeSquares s / u j - (α + 1) / α| ≤
      |bridgeSquares s / u j - (α + 1) / α| := by
    calc
      (u j / v j) * |bridgeSquares s / u j - (α + 1) / α|
        ≤ 1 * |bridgeSquares s / u j - (α + 1) / α| :=
          mul_le_mul_of_nonneg_right hcj (abs_nonneg _)
      _ = |bridgeSquares s / u j - (α + 1) / α| := one_mul _
  linarith

theorem largeLeaf_lukaSquareLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (ρ c α : ℝ)
    (h : CompatibleLukaSizes θ n K) (hF : LargeEndpointPGF θ ρ c α)
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (hrate : Tendsto (fun j => (K j : ℝ) / (n j : ℝ)) atTop (𝓝 1)) :
    RowConvergesInProbability (fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2)
      (fun j a => lukaSquares a.val.val.val /
        positiveRowScale ((1 + α) * (n j : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ)))) 1 := by
  have hα : 0 < α := hF.2.2.1
  have hKle : ∀ j, K j ≤ n j := fun j => (h j).2.1
  have hKpos : ∀ j, 1 ≤ K j := fun j => (h j).1
  have hnpos : ∀ j, 1 ≤ n j := fun j => le_trans (hKpos j) (hKle j)
  have hn : Tendsto n atTop atTop := largeLeaf_n_tendsto hKle hN
  have hD : Tendsto (fun j => n j - K j) atTop atTop := hN
  have hx : Tendsto (fun j => K j - 1) atTop atTop := largeLeaf_x_tendsto hKpos hKle hn hrate
  have hrate_x : Tendsto (fun j => ((K j - 1 : ℕ) : ℝ) / (max (n j - K j) 1 : ℕ))
      atTop atTop := largeLeaf_x_rate hKpos hKle hnpos hD hrate
  have hG' : LargeEndpointPGF (nonnegativeLukaWeights θ) ρ (c / ρ) α :=
    LukaLarge.largeEndpointPGF_nonnegativeLukaWeights θ hF
  have hs : ∀ j, 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) :=
    fun j => nonnegativeLukaNormalizer_pos θ n K h j
  have hlim := LukaLarge.largeEndpoint_squareLimit_reindex (nonnegativeLukaWeights θ) hG'
    (fun j => n j - K j) (fun j => K j - 1) hD hx hrate_x hs
  exact squareLimit_lukaExcursion_large θ n K α h hα hD hrate hs hlim

theorem tendsto_lukaExcursionLaw_of_tendsto_bridge_sizes (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (B : ℕ → ℝ) (hB : ∀ᶠ j in atTop, 0 < B j)
    (hb : ∀ j, 0 < lukaBridgeTotal θ (n j) (K j))
    (hlim : Tendsto (fun j => pmfProbability ((lukaBridgeLaw θ (n j) (K j) (hb j)).map
      (fun w => stepPath w.val.val (B j)))) atTop (𝓝 (BrownianD.bridgeD 1))) :
    Tendsto (fun j => pmfProbability ((lukaExcursionLaw θ (n j) (K j) (h j).2.2).map
      (fun e => stepPath e.val.val.val (B j)))) atTop (𝓝 standardExcursionD) := by
  rw [← LukaSmall.bridgeD_map_vervaatD]
  refine (BGW.Probability.tendsto_map_of_ae_continuousAt hlim
    (fun _ => measurable_vervaatD.aemeasurable)
    LukaSmall.ae_continuousAt_vervaatD_bridge).congr' ?_
  filter_upwards [hB] with j hj
  exact LukaSmall.map_vervaatD_lukaBridgeLaw θ (n j) (K j) (h j).1 (h j).2.1 (h j).2.2 (hb j) hj

end LukaLargeSizes

open LukaLargeSizes

/-- Theorem 4.3 (iii). -/
theorem theorem_4_3_iii_proof (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ c α : ℝ) (_h0 : 0 < θ 0) (_hbranch : ∃ j : ℕ, 2 ≤ j ∧ 0 < θ j)
    (_hF : LargeEndpointPGF θ ρ c α)
    (_hN : Tendsto (fun j => n j - K j) atTop atTop)
    (_hrate : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    let v := fun j => (1 + α) * (n j : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ))
    LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) standardExcursionD ∧
      LukaSquareLimit θ n K h v 1 := by
  have hα : 0 < α := _hF.2.2.1
  let v : ℕ → ℝ := fun j => (1 + α) * (n j : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ))
  have hvpos : ∀ᶠ j : ℕ in atTop, 0 < v j := by
    filter_upwards [_hN.eventually_gt_atTop 0] with j hj
    have hjR : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hj
    have hnR : (0 : ℝ) < (n j : ℝ) := by
      exact_mod_cast (show 0 < n j by have := hj; omega)
    dsimp only [v]
    positivity
  have hbridge := largeLeaf_lukaBridgeLimit θ n K ρ c α h _hF _hN _hrate
  have hBpos : ∀ᶠ j in atTop, 0 < largeLeafB α n K j :=
    Eventually.of_forall fun j => largeLeafB_pos α n K j
  have hexc := tendsto_lukaExcursionLaw_of_tendsto_bridge_sizes θ n K h
    (largeLeafB α n K) hBpos (lukaBridgeTotal_pos θ n K h) hbridge
  have hpath : LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) standardExcursionD := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hvpos] with j hj
      exact Real.sqrt_pos.2 hj
    · have hscale : ∀ᶠ j in atTop,
          largeLeafB α n K j = positiveRowScale (Real.sqrt (v j)) := by
        filter_upwards [hvpos] with j hj
        unfold largeLeafB
        rw [positiveRowScale_eq_of_pos hj, positiveRowScale_eq_of_pos (Real.sqrt_pos.2 hj)]
      refine hexc.congr' ?_
      filter_upwards [hscale] with j hj
      rw [hj]
  have hsquare : LukaSquareLimit θ n K h v 1 := by
    refine ⟨hvpos, ?_⟩
    exact largeLeaf_lukaSquareLimit θ n K ρ c α h _hF _hN _hrate
  exact ⟨hpath, hsquare⟩

end BiconditionedTreesMaps
