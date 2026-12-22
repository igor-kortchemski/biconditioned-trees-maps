module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
public import BiconditionedTreesMaps.Proofs.LukaBoundary
public import BiconditionedTreesMaps.Proofs.LukaNegativeTilt

/-! The Łukasiewicz path and square-sum limits in Theorem 4.4 (ii). -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.Skorokhod Filter MeasureTheory ProbabilityTheory Set
open BGW.StableTrees.Attraction BGW.ContinuumTrees.BrownianD
open scoped Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaNegative

open LukaBoundary LukaBoundaryCompress

/-- Sublinear leaf deviations give the limiting proportions of the two kinds
of increments and divergence of the nonleaf length. -/
theorem sublinear_proportions {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hn : Tendsto n atTop atTop)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    (hsub : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / n j) atTop (𝓝 0)) :
    let δ := lukaComplement bd.law
    Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 δ) ∧
    Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 (1 - δ)) ∧
    Tendsto (fun j => n j - K j) atTop atTop := by
  intro δ
  obtain ⟨hδ, _⟩ := nonnegative_boundary_proportions bd hint
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hN := tendsto_nonnegativeLength_fraction hn (fun j => (h j).2.1) hsub
  have hK := (tendsto_const_nhds (x := (1 : ℝ))).sub hN
  refine ⟨hN, hK.congr' ?_, ?_⟩
  · filter_upwards [hnR.eventually_gt_atTop 0] with j hj
    rw [Nat.cast_sub (h j).2.1]
    field_simp
    ring
  · apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    have hh := hnR.const_mul_atTop (half_pos hδ.1)
    refine tendsto_atTop_mono' _ ?_ hh
    filter_upwards [hN.eventually (lt_mem_nhds (half_lt_self hδ.1)),
      hnR.eventually_gt_atTop 0] with j hj hj'
    exact ((lt_div_iff₀ hj').mp hj).le

/-- The Brownian variance and the square-sum constant agree in finite variance. -/
theorem finite_scale_constants {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    (hf : FiniteSecondMoment bd.law) {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    (hvar : 0 < variance (stepIntegerMeasure
      (boundaryStep_compressWeights (boundaryStep_nonnegativeLukaWeights bd) hd hs).law)) :
    let δ := lukaComplement bd.law
    let c := boundaryStep_compressWeights (boundaryStep_nonnegativeLukaWeights bd) hd hs
    let U := (d : ℝ) ^ 2 * variance (stepIntegerMeasure c.law)
    let μ := mean (stepIntegerMeasure c.law)
    let C := lukaNegativeConstant bd.law 2
    0 < C ∧
    C = 1 / δ + ((1 - δ) / δ) / (δ ^ 2 * U) ∧
    C = 1 / δ + (δ * ((d : ℝ) * μ) ^ 2 + (1 - δ) +
        2 * i * d * (δ * μ) + δ * (i : ℝ) ^ 2) / (δ ^ 2 * U) := by
  classical
  intro δ c U μ C
  have hδ := (nonnegative_boundary_proportions bd hint).1
  have hU : 0 < U := mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hd)) hvar
  obtain ⟨hGauss, hShift⟩ := gaussian_scale_constants bd hint hf hd hs
  let m := mean (stepIntegerMeasure bd.law)
  let ell := variance (stepIntegerMeasure bd.law) + m ^ 2 - m
  change δ * U + (1 - δ) / δ = ell / m at hGauss
  have hm : m ≠ 0 := by
    intro hm
    have hp := hδ.1
    change 0 < lukaNonleafMass bd.law / m at hp
    simp [hm] at hp
  have hprod := (eq_div_iff hm).mp hGauss
  have hden : ell * δ - m * (1 - δ) = m * δ ^ 2 * U := by
    calc
      ell * δ - m * (1 - δ) =
          ((δ * U + (1 - δ) / δ) * m) * δ - m * (1 - δ) := by rw [hprod]
      _ = (δ * U + (1 - δ) / δ) * δ * m - m * (1 - δ) := by ring
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hδ.1.ne']; ring
  have he : C = 1 / δ + ((1 - δ) / δ) / (δ ^ 2 * U) := by
    change (if FiniteSecondMoment bd.law then ell / (ell * δ - m * (1 - δ)) else _) = _
    simp only [hf, ↓reduceIte]
    rw [hden, ← hprod]
    field_simp [hm, hδ.1.ne', hU.ne']
  refine ⟨?_, he, ?_⟩
  · rw [he]
    exact add_pos_of_pos_of_nonneg (one_div_pos.mpr hδ.1) (div_nonneg (div_nonneg (sub_nonneg.mpr hδ.2.le) hδ.1.le)
      (mul_nonneg (sq_nonneg δ) hU.le))
  · rw [hShift, he]

end BiconditionedTreesMaps.LukaNegative

namespace BiconditionedTreesMaps

open LukaBoundary LukaBoundaryCompress LukaBoundaryTransfer LukaSmall LukaNegative

/-- Theorem 4.4 (ii). -/
theorem theorem_4_4_ii_proof (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ : ℝ≥0) (bd : BoundaryStep θ ρ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hn : Tendsto n atTop atTop) (_h0 : 0 < θ 0)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop atBot)
    (_hsub : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / n j) atTop (𝓝 0)) :
    let C := lukaNegativeConstant bd.law α
    ∃ ε : ℕ → ℝ,
      (∀ᶠ j in atTop, ε j ∈ Set.Ioo 0 1 ∧
        lukaLeafRate θ ((ρ : ℝ) * (1 - ε j)) = (K j : ℝ) / n j) ∧
      let v := fun j => |lukaLeafDeviation bd.law (n j) (K j)| / ε j
      LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) (standardExcursionD.map (mulPath (Real.sqrt C))) ∧
      LukaSquareLimit θ n K h v C := by
  intro C
  let δ := lukaComplement bd.law
  let N (j : ℕ) := n j - K j
  let dev (j : ℕ) := lukaLeafDeviation bd.law (n j) (K j)
  have hint := _hst.1.2.2.1
  have hα := sub_pos.mpr _hst.1.1
  have hδ : δ ∈ Ioo 0 1 := (nonnegative_boundary_proportions bd hint).1
  obtain ⟨hfrac, hK, hN⟩ := sublinear_proportions h bd _hn hint _hsub
  change Tendsto N atTop atTop at hN
  have hNpos := hN.eventually_gt_atTop 0
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp _hn
  have hNR : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hdevTop : Tendsto dev atTop atBot := by
    refine (_hdev.atBot_mul_atTop₀ (_hr.1.comp _hn)).congr' ?_
    filter_upwards [(_hr.1.comp _hn).eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ (ne_of_gt hj)
  obtain ⟨i, d, hd, hs, hspan, _⟩ := exists_spanOne_nonnegativeLukaWeights bd
  obtain ⟨y, hy, hypos⟩ := exists_compressed_luka_rows h hd hs
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let w := nonnegativeLukaWeights θ
  let wc := compressWeights w i d
  let b := boundaryStep_nonnegativeLukaWeights bd
  let c := boundaryStep_compressWeights b hd hs
  let μ := mean (stepIntegerMeasure c.law)
  let W := variance (stepIntegerMeasure c.law)
  let Δ (j : ℕ) := (y j : ℝ) - (N j : ℝ) * μ
  have hΔ (j : ℕ) : (d : ℝ) * Δ j = dev j / δ - 1 :=
    compressed_luka_deviation h bd hint hd hs y hy j
  have hΔtop : Tendsto Δ atTop atBot := by
    have hh := tendsto_atBot_add_const_right _ (-1 : ℝ) (hdevTop.atBot_div_const hδ.1)
    refine (hh.atBot_div_const hdR).congr (fun j => ?_)
    change (dev j / δ + -1) / d = Δ j
    rw [← sub_eq_add_neg, ← hΔ, mul_div_cancel_left₀ _ hdR.ne']
  have hΔsub : Tendsto (fun j => Δ j / N j) atTop (𝓝 0) := by
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR
    have hh := (((_hsub.div_const δ).sub hinv).div hfrac hδ.1.ne').div_const (d : ℝ)
    simp only [zero_div, sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0, hNR.eventually_gt_atTop 0] with j hj hjN
    change ((dev j / n j / δ - 1 / n j) / ((N j : ℝ) / n j)) / (d : ℝ) = _
    rw [div_right_comm (dev j), ← sub_div, div_div_div_cancel_right₀ hj.ne', ← hΔ]
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hdR.ne']
  have hcf : FiniteSecondMoment c.law ↔ FiniteSecondMoment bd.law :=
    finiteSecondMoment_compressed_nonleaf_iff bd hd hs
  let rc := if FiniteSecondMoment bd.law then
    fun l : ℕ => Real.sqrt ((l : ℝ) * W / 2)
    else fun l : ℕ => r l / ((d : ℝ) * lukaNonleafMass bd.law ^ (1 / α))
  have ⟨hsc, hrc⟩ := boundaryStableStep_and_norming_compressed bd _hst _hr hd hs
  change StableNorming c.law α (boundarySlowFactor c.law α) rc at hrc
  let s := if FiniteSecondMoment bd.law then (d : ℝ) *
    Real.sqrt (δ * W / variance (stepIntegerMeasure bd.law))
    else mean (stepIntegerMeasure bd.law) ^ (-1 / α)
  obtain ⟨hs0, hratio⟩ := tendsto_compressed_luka_scale bd _hst _hr hd hs _hn hfrac
  change 0 < s at hs0
  change Tendsto (fun j => (d : ℝ) * rc (N j) / r (n j)) atTop (𝓝 s) at hratio
  have hΔlarge : Tendsto (fun j => Δ j / rc (N j)) atTop atBot := by
    have hnum := (_hdev.atBot_div_const hδ.1)
    have herror := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (_hr.1.comp _hn)
    have hdiv : Tendsto (fun j => dev j / r (n j) / δ - 1 / r (n j)) atTop atBot := by
      refine tendsto_atBot_mono' _ ?_
        (tendsto_atBot_add_const_right _ (1 : ℝ) hnum)
      filter_upwards [herror.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
        with j hj
      change -1 < 1 / r (n j) at hj
      change dev j / r (n j) / δ - 1 / r (n j) ≤ dev j / r (n j) / δ + 1
      linarith only [hj]
    have ht := hdiv.atBot_mul_pos (inv_pos.mpr hs0) (hratio.inv₀ hs0.ne')
    refine ht.congr' ?_
    filter_upwards [(_hr.1.comp _hn).eventually_gt_atTop 0,
      (hrc.1.comp hN).eventually_gt_atTop 0] with j hj hjc
    change 0 < rc (N j) at hjc
    change 0 < r (n j) at hj
    change (dev j / r (n j) / δ - 1 / r (n j)) * ((d : ℝ) * rc (N j) / r (n j))⁻¹ = _
    rw [div_right_comm (dev j), ← sub_div, ← hΔ, ← div_eq_mul_inv,
      div_div_div_cancel_right₀ (ne_of_gt hj), mul_div_mul_left _ _ hdR.ne']
  let η (j : ℕ) := relativeTilt wc (ρ ^ d : ℝ≥0) (μ + Δ j / N j)
  let η' (j : ℕ) := relativeTilt wc (ρ ^ d : ℝ≥0) (μ + (Δ j + 1 / (d : ℝ)) / N j)
  obtain ⟨hmatches, hη, hη', hηratio, hNV⟩ :=
    matched_tilt_comparison c hspan hsc hrc hN hΔtop hΔsub (1 / (d : ℝ))
  have hηmem (j : ℕ) : η j ∈ Ioo 0 1 := relativeTilt_mem ..
  have hη'mem (j : ℕ) : η' j ∈ Ioo 0 1 := relativeTilt_mem ..
  let ε (j : ℕ) := uncompressTilt d (η' j)
  have hεmem (j : ℕ) : ε j ∈ Ioo 0 1 := uncompressTilt_mem hd (hη'mem j)
  have hmatch : ∀ᶠ j in atTop, ε j ∈ Ioo 0 1 ∧
      lukaLeafRate θ ((ρ : ℝ) * (1 - ε j)) = (K j : ℝ) / n j := by
    filter_upwards [hmatches, hNpos, hnR.eventually_gt_atTop 0] with j hj hjN hjn
    let q := (ρ : ℝ) * (1 - ε j)
    have hq : InteriorTilt θ q := interior_relative bd (hεmem j)
    have hqw : InteriorTilt w q := interior_relative b (hεmem j)
    have hqp : q ^ d = ((ρ ^ d : ℝ≥0) : ℝ) * (1 - η' j) := by
      rw [show q = (ρ : ℝ) * (1 - ε j) from rfl, mul_pow, NNReal.coe_pow,
        uncompressTilt_pow hd (hη'mem j)]
    have hjN' : (0 : ℝ) < N j := Nat.cast_pos.mpr hjN
    have hm : tiltMean w q = (K j : ℝ) / N j := by
      rw [tiltMean_compress b hd hs hspan hqw, hqp, hj.2]
      have hxy := congrArg (fun z : ℕ => (z : ℝ)) (hy j)
      rw [Nat.cast_sub (h j).1, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hxy
      change (K j : ℝ) - 1 = i * (N j : ℝ) + d * y j at hxy
      dsimp only [Δ]
      field_simp [hdR.ne', hjN'.ne']
      linear_combination -hxy
    refine ⟨hεmem j, ?_⟩
    rw [lukaLeafRate_eq_of_tiltMean bd hq, hm]
    change 1 - 1 / (1 + (K j : ℝ) / ((n j - K j : ℕ) : ℝ)) = _
    have hKn : (K j : ℝ) + (N j : ℝ) = n j := by
      rw [show N j = n j - K j from rfl, Nat.cast_sub (h j).2.1]
      ring
    have hden : 1 + (K j : ℝ) / (N j : ℝ) = (n j : ℝ) / N j := by
      rw [← hKn, add_div, div_self hjN'.ne', add_comm]
    rw [hden, one_div_div, Nat.cast_sub (h j).2.1]
    field_simp [hjn.ne']
    ring
  refine ⟨ε, hmatch, ?_⟩
  let v (j : ℕ) := |dev j| / ε j
  let Vc (j : ℕ) := |Δ j| / η j
  let R (j : ℕ) := Real.sqrt (v j)
  let A (j : ℕ) := Real.sqrt ((α - 1) * Vc j)
  let B (j : ℕ) := Real.sqrt (Vc j)
  let S (j : ℕ) := (d : ℝ) * positiveRowScale (A j)
  let F := if FiniteSecondMoment c.law then W⁻¹ else 0
  let D := F / (δ ^ 2 * (d : ℝ) ^ 2)
  have hNV : Tendsto (fun j => (N j : ℝ) / Vc j) atTop (𝓝 F) := hNV
  have hεη : Tendsto (fun j => ε j / η j) atTop (𝓝 (1 / (d : ℝ))) := by
    have hh := ((tendsto_uncompressTilt_div d).comp hη').mul hηratio
    rw [mul_one] at hh
    exact hh.congr fun j => div_mul_div_cancel₀ (hη'mem j).1.ne'
  have hdevRatio : Tendsto (fun j => |Δ j| / |dev j|) atTop (𝓝 (1 / ((d : ℝ) * δ))) := by
    have ht := ((tendsto_const_nhds (x := (1 / δ : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atBot hdevTop)).div_const (d : ℝ)
    rw [sub_zero, div_div, mul_comm δ] at ht
    have hh := ht.abs
    rw [abs_of_pos (one_div_pos.mpr (mul_pos hdR hδ.1))] at hh
    refine hh.congr' ?_
    filter_upwards [hdevTop.eventually_lt_atBot 0] with j hj
    change |(1 / δ - 1 / dev j) / d| = _
    rw [← abs_div]
    congr 1
    calc
      _ = ((dev j / δ - 1) / d) / dev j := by field_simp [hj.ne, hδ.1.ne', hdR.ne']
      _ = _ := by rw [← hΔ, mul_div_cancel_left₀ _ hdR.ne']
  have hVc : Tendsto (fun j => Vc j / v j) atTop (𝓝 (1 / ((d : ℝ) ^ 2 * δ))) := by
    have hh := hdevRatio.mul hεη
    convert hh.congr (f₂ := fun j => Vc j / v j) (fun j => by
      change |Δ j| / |dev j| * (ε j / η j) = |Δ j| / η j / (|dev j| / ε j)
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring) using 1
    rw [← one_div_mul_one_div]
    congr 1
    ring
  have hscaled : Tendsto (fun j => (d : ℝ) ^ 2 * Vc j / v j) atTop (𝓝 (1 / δ)) := by
    have hh := hVc.const_mul ((d : ℝ) ^ 2)
    have he : (d : ℝ) ^ 2 * (1 / ((d : ℝ) ^ 2 * δ)) = 1 / δ := by
      rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hdR.ne')]
    rw [he] at hh
    exact hh.congr fun j => (mul_div_assoc ..).symm
  have hD : Tendsto (fun j => (n j : ℝ) / v j) atTop (𝓝 D) := by
    have hh := (((hfrac.inv₀ hδ.1.ne').mul hNV).mul hVc)
    have hconst : δ⁻¹ * F * (1 / ((d : ℝ) ^ 2 * δ)) = D := by
      unfold D
      field_simp [hδ.1.ne', hdR.ne']
    rw [hconst] at hh
    refine hh.congr' ?_
    filter_upwards [hNR.eventually_gt_atTop 0, hΔtop.eventually_lt_atBot 0] with j hj hjΔ
    have hjV : 0 < Vc j := div_pos (abs_pos.mpr hjΔ.ne) (hηmem j).1
    change (((N j : ℝ) / n j)⁻¹ * ((N j : ℝ) / Vc j)) * (Vc j / v j) = _
    rw [inv_div, div_mul_div_cancel₀ hj.ne', div_mul_div_cancel₀ hjV.ne']
  have hv : Tendsto v atTop atTop := by
    have ht := (tendsto_neg_atBot_atTop.comp hdevTop).congr' (by
      filter_upwards [hdevTop.eventually_lt_atBot 0] with j hj
      exact (abs_of_neg hj).symm)
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards with j
    exact le_div_self (abs_nonneg _) (hεmem j).1 (hεmem j).2.le
  have hVctop : Tendsto Vc atTop atTop := by
    have ht := (tendsto_neg_atBot_atTop.comp hΔtop).congr' (by
      filter_upwards [hΔtop.eventually_lt_atBot 0] with j hj
      exact (abs_of_neg hj).symm)
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards with j
    exact le_div_self (abs_nonneg _) (hηmem j).1 (hηmem j).2.le
  have hR : Tendsto R atTop atTop := Real.tendsto_sqrt_atTop.comp hv
  have hA : Tendsto A atTop atTop := Real.tendsto_sqrt_atTop.comp (hVctop.const_mul_atTop hα)
  have hB : Tendsto B atTop atTop := Real.tendsto_sqrt_atTop.comp hVctop
  have hS (j : ℕ) : S j ≠ 0 := by
    apply mul_ne_zero hdR.ne'
    unfold positiveRowScale
    split <;> positivity
  have hAR : Tendsto (fun j => S j / R j) atTop (𝓝 (Real.sqrt ((α - 1) / δ))) := by
    have ht := (hscaled.const_mul (α - 1)).sqrt
    rw [show (α - 1) * (1 / δ) = (α - 1) / δ from mul_one_div ..] at ht
    refine ht.congr' ?_
    filter_upwards [hA.eventually_gt_atTop 0, hVctop.eventually_gt_atTop 0] with j hjA hjV
    change 0 < A j at hjA
    have he : (α - 1) * ((d : ℝ) ^ 2 * Vc j / v j) =
        (d : ℝ) ^ 2 * ((α - 1) * Vc j) / v j := by ring
    change Real.sqrt ((α - 1) * ((d : ℝ) ^ 2 * Vc j / v j)) = S j / R j
    rw [he, Real.sqrt_div (mul_nonneg (sq_nonneg _) (mul_nonneg hα.le hjV.le)),
      Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq hdR.le]
    simp only [S, positiveRowScale, hjA, ↓reduceIte, R, A, mul_div_assoc]
  have hBR : Tendsto (fun j => ((d : ℝ) * B j / R j) ^ 2) atTop (𝓝 (1 / δ)) := by
    refine hscaled.congr' ?_
    filter_upwards [hv.eventually_gt_atTop 0, hVctop.eventually_gt_atTop 0] with j hj hjV
    rw [div_pow, mul_pow, show B j ^ 2 = Vc j from Real.sq_sqrt hjV.le,
      show R j ^ 2 = v j from Real.sq_sqrt hj.le]
  have hyfrac := tendsto_compressed_endpoint_fraction h _hn bd hint hd hs hy hfrac hK
  let shift (j : ℕ) := (K j : ℝ) + 2 * i * d * y j + (N j : ℝ) * (i : ℝ) ^ 2
  let H := 1 - δ + 2 * i * d * (δ * μ) + δ * (i : ℝ) ^ 2
  have hshift : Tendsto (fun j => shift j / (n j : ℝ)) atTop (𝓝 H) := by
    have hh := (hK.add (hyfrac.const_mul (2 * i * (d : ℝ)))).add
      (hfrac.mul_const ((i : ℝ) ^ 2))
    refine hh.congr fun j => ?_
    dsimp [shift, N]
    ring
  have hshiftR : Tendsto (fun j => shift j / R j ^ 2) atTop (𝓝 (H * D)) := by
    refine (hshift.mul hD).congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0, hv.eventually_gt_atTop 0] with j hj hjv
    rw [show R j ^ 2 = v j from Real.sq_sqrt hjv.le, div_mul_div_cancel₀ hj.ne']
  have hΔsub' : Tendsto (fun j => Δ j / (max (N j) 1 : ℕ)) atTop (𝓝 0) := by
    refine hΔsub.congr' ?_
    filter_upwards [hNpos] with j hj
    rw [max_eq_left (show 1 ≤ N j from hj)]
  obtain ⟨hpath, hsq⟩ := negativeBridgeLimits_along_rows wc N y c hN hypos hspan hsc hrc hΔlarge hΔsub'
  have heq : ∀ᶠ j in atTop, relativeTilt wc (ρ ^ d : ℝ≥0)
      ((y j : ℝ) / (max (N j) 1 : ℕ)) = η j := by
    filter_upwards [hNpos] with j hj
    rw [max_eq_left (show 1 ≤ N j from hj)]
    have hj' : (0 : ℝ) < N j := Nat.cast_pos.mpr hj
    congr 1
    dsimp [Δ]
    rw [sub_div, mul_div_cancel_left₀ _ hj'.ne']
    ring
  have hpath' : Tendsto (fun j => pmfProbability ((law wc (N j) (y j) (hypos j)).map
      (fun a => movingWalkPath (y j) (positiveRowScale (A j)) (N j)
        (extendIncrements a.val)))) atTop (𝓝 (bridgeD 1)) := by
    refine hpath.congr' ?_
    filter_upwards [heq] with j hj
    simp only [NNReal.coe_pow, Nat.cast_max, Nat.cast_one] at hj ⊢
    rw [hj]
  let Q := α - 1 + boundarySquareCorrection c.law
  have hsq' : Tendsto (fun j => pmfProbability ((law wc (N j) (y j) (hypos j)).map
      (fun a => bridgeSquares a / positiveRowScale (B j ^ 2)))) atTop
      (𝓝 (pmfProbability (PMF.pure Q))) := by
    refine hsq.congr' ?_
    filter_upwards [heq, hVctop.eventually_gt_atTop 0] with j hj hvj
    rw [show B j ^ 2 = Vc j from Real.sq_sqrt hvj.le]
    simp only [NNReal.coe_pow, Nat.cast_max, Nat.cast_one] at hj ⊢
    rw [hj]
  let p (j : ℕ) : 0 < normalizer w (N j) (K j - 1) :=
    (lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1
      (lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2)).1
  have hp := tendsto_nonleaf_path_of_compressed hd hs hy hypos p A hA hpath'
  have hC : 0 < C ∧ 0 ≤ D ∧
      C = (α - 1) / δ + D * ((1 - δ) * δ) / δ ^ 2 ∧ C = (1 / δ) * Q + H * D := by
    by_cases hfin : FiniteSecondMoment bd.law
    · have hfc := hcf.mpr hfin
      have hW : 0 < W := variance_pos_of_norming hrc hfc
      let lukaNegativeProbability := stepIntegerMeasure_isProbability bd.law
      have hαeq := _hst.1.2.2.2.2.eq_two_of_integrable_sq (stepIntegerMeasure_natural bd.law) hfin
      have hDeq : D = 1 / (δ ^ 2 * ((d : ℝ) ^ 2 * W)) := by
        simp only [D, F, hfc, ↓reduceIte, one_div, mul_inv]
        ring
      have hQ : Q = 1 + μ ^ 2 / W := by
        norm_num [Q, boundarySquareCorrection, hfc, hαeq, μ, W]
      obtain ⟨hc, hcp, hcs⟩ := finite_scale_constants bd hint hfin hd hs hW
      have hc' : lukaNegativeConstant bd.law 2 = C := by simp [C, hαeq]
      rw [hc'] at hc hcp hcs
      have hD0 : 0 ≤ D := by rw [hDeq]; positivity
      refine ⟨hc, hD0, ?_, ?_⟩
      · rw [hcp, hDeq, hαeq]
        change 1 / δ + ((1 - δ) / δ) / (δ ^ 2 * ((d : ℝ) ^ 2 * W)) =
          (2 - 1) / δ + (1 / (δ ^ 2 * ((d : ℝ) ^ 2 * W))) * ((1 - δ) * δ) / δ ^ 2
        field_simp [hδ.1.ne', hdR.ne', hW.ne']
        ring
      · rw [hcs, hDeq, hQ]
        change 1 / δ + (δ * ((d : ℝ) * μ) ^ 2 + (1 - δ) +
          2 * i * d * (δ * μ) + δ * (i : ℝ) ^ 2) / (δ ^ 2 * ((d : ℝ) ^ 2 * W)) =
          (1 / δ) * (1 + μ ^ 2 / W) + H * (1 / (δ ^ 2 * ((d : ℝ) ^ 2 * W)))
        dsimp only [H]
        field_simp [hδ.1.ne', hdR.ne', hW.ne']
        ring
    · have hfc : ¬ FiniteSecondMoment c.law := fun hc => hfin (hcf.mp hc)
      have hD0 : D = 0 := by simp [D, F, hfc]
      have hQ : Q = α - 1 := by simp [Q, boundarySquareCorrection, hfc]
      simp only [C, lukaNegativeConstant, hfin, ↓reduceIte, hD0, hQ,
        zero_mul, zero_div, add_zero, mul_zero, le_refl, true_and]
      change 0 < (α - 1) / δ ∧ (α - 1) / δ = (α - 1) / δ ∧
        (α - 1) / δ = (1 / δ) * (α - 1)
      exact ⟨div_pos hα hδ.1, rfl, by ring⟩
  have he (j : ℕ) : R j ^ 2 = v j := Real.sq_sqrt (div_nonneg (abs_nonneg _) (hεmem j).1.le)
  obtain ⟨hCpos, hD0, hCp, hCs⟩ := hC
  have hpathFinal : LukaPathLimit θ n K h R (standardExcursionD.map (mulPath (Real.sqrt C))) := by
    apply lukaPathLimit_gaussian_components h _hn hδ hfrac hK hN hR hS hAR (by simpa only [he] using hD) hD0
      (Real.sqrt_pos.mpr hCpos) _ p hp
    rw [Real.sq_sqrt hCpos.le, Real.sq_sqrt (div_nonneg hα.le hδ.1.le), hCp]
  have hsquares := lukaSquareLawLimit_of_compressed h hd hs hy hypos
    (hR.eventually_gt_atTop 0) (hB.eventually_gt_atTop 0) hBR hshiftR hsq'
  have hSQ : (pmfProbability (PMF.pure Q)).map (fun x => (1 / δ) * x + H * D) =
      pmfProbability (PMF.pure C) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map _ (PMF.pure Q).toMeasure = (PMF.pure C).toMeasure
    rw [PMF.toMeasure_map _ _ (by fun_prop), PMF.pure_map, hCs]
  rw [hSQ] at hsquares
  refine ⟨hpathFinal, ?_⟩
  exact ⟨by simpa only [he] using hsquares.1,
    (row_concentration_iff_weak _ _ _).mpr (by simpa only [he] using hsquares.2)⟩

end BiconditionedTreesMaps
