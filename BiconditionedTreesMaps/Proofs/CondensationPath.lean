module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
public import BiconditionedTreesMaps.Proofs.Condensation
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.Analysis.RegularVariation.Bridges
import BGW.StableTrees.Attraction.TransformConvergence
import BGW.StableTrees.Attraction.MonotoneDensity
import BGW.StableTrees.Attraction.LaplaceExpansion
import BGW.StableTrees.Attraction.GaussianBranchCore
import BGW.StableTrees.Scalar.LimitLaw

/-!
# Path and maximum consequences of condensation

This module transports the total-variation input of Proposition 3.6 to the path and
maximum statistics of Theorem 3.3 (iii).
-/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.OneLargeJump
open BGW.StableTrees.Attraction BGW.StableTrees.Attraction.Norming
open BGW.StableTrees.Attraction.GaussianBranch
open BGW.StableTrees.Attraction.TransformConvergence
open BGW.StableTrees.Scalar
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.CondensationPath

private lemma tailQuantile_nonneg (ν : Measure ℤ) (n : ℕ) : 0 ≤ tailQuantile ν n := by
  unfold tailQuantile
  by_cases h : {x : ℝ | 0 ≤ x ∧ ν.real {z : ℤ | x < (z : ℝ)} ≤ 1 / (n : ℝ)} = ∅
  · rw [h]
    simp
  · exact le_csInf (Set.nonempty_iff_ne_empty.mpr h) fun _ hx => hx.1

private lemma norming_nonneg (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (n : ℕ) :
    0 ≤ norming ν θ n := by
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν
  · rw [norming, ite_eq_left hsq]
    positivity
  · by_cases hlt : θ < 2
    · rw [norming, ite_eq_right hsq, ite_eq_left hlt]
      exact mul_nonneg
        (Real.rpow_nonneg ((negGamma_eq hθ.1 hlt).2.2.le) _) (tailQuantile_nonneg _ _)
    · rw [norming, ite_eq_right hsq, ite_eq_right hlt]
      positivity

/-- Canonical normings at two different attracted indices have incompatible polynomial
growth. This is the scale part of uniqueness of the attraction index. -/
theorem tendsto_norming_div_norming_zero_of_index_lt
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hstep : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    {θ α : ℝ} (hθα : θ < α)
    (hθ : ∃ b, IsStableAttracted ν θ (mean ν) b)
    (hα : ∃ b, IsStableAttracted ν α (mean ν) b) :
    Tendsto (fun n => norming ν α n / norming ν θ n) atTop (𝓝 0) := by
  have hθ' := locallimit_i ν hstep hint hθ
  have hα' := locallimit_i ν hstep hint hα
  obtain ⟨Nθ, hNθ⟩ := hθ'.pos
  obtain ⟨Nα, hNα⟩ := hα'.pos
  obtain ⟨hmonoθ, hslowθ⟩ := locallimit_ii ν hstep hint hθ
  obtain ⟨hmonoα, hslowα⟩ := locallimit_ii ν hstep hint hα
  let A : ℝ → ℝ := fun x => norming ν θ ⌊x⌋₊ / x ^ (1 / θ)
  let B : ℝ → ℝ := fun x => norming ν α ⌊x⌋₊ / x ^ (1 / α)
  have hslow : BGW.Analysis.RegularVariation.SlowlyVarying (fun x => B x / A x) := by
    intro c hc
    have h := (hslowα c hc).div (hslowθ c hc) one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [] with x
    dsimp [A, B]
    ring
  have hmeas : Measurable (fun x => B x / A x) :=
    (BGW.Analysis.RegularVariation.measurable_floor_ratio (norming ν α) (1 / α)).div
      (BGW.Analysis.RegularVariation.measurable_floor_ratio (norming ν θ) (1 / θ))
  have hnn : ∀ x : ℝ, 0 < x → 0 ≤ B x / A x := by
    intro x hx
    exact div_nonneg (div_nonneg (norming_nonneg _ hα'.alpha_mem _) (Real.rpow_nonneg hx.le _))
      (div_nonneg (norming_nonneg _ hθ'.alpha_mem _) (Real.rpow_nonneg hx.le _))
  have hδ : 0 < 1 / θ - 1 / α := sub_pos.mpr (one_div_lt_one_div_of_lt
    (by linarith [hθ'.alpha_mem.1]) hθα)
  have hlim := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_neg_mul_tendsto_zero
    hmeas hnn hslow hδ
  have hlimN := hlim.comp tendsto_natCast_atTop_atTop
  apply hlimN.congr'
  filter_upwards [eventually_ge_atTop (max Nθ Nα), eventually_gt_atTop (0 : ℕ)]
    with n hn hn0
  have hnθ : 0 < norming ν θ n := hNθ n ((le_max_left _ _).trans hn)
  have hnα : 0 < norming ν α n := hNα n ((le_max_right _ _).trans hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpθ : (n : ℝ) ^ (1 / θ) ≠ 0 := (Real.rpow_pos_of_pos hnR _).ne'
  have hpα : (n : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hnR _).ne'
  dsimp only [A, B, Function.comp_def]
  rw [Nat.floor_natCast]
  field_simp
  rw [← Real.rpow_add hnR]
  congr 1
  ring_nf

private theorem stableIndex_false_of_lt (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hstep : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    {θ α : ℝ} (hlt : θ < α)
    (hθ : ∃ b, IsStableAttracted ν θ (mean ν) b)
    (hα : ∃ b, IsStableAttracted ν α (mean ν) b) : False := by
  have hθ' := locallimit_i ν hstep hint hθ
  have hα' := locallimit_i ν hstep hint hα
  obtain ⟨Nθ, hNθ⟩ := hθ'.pos
  obtain ⟨Nα, hNα⟩ := hα'.pos
  have hN : ∀ᶠ n : ℕ in atTop, norming ν θ n ≠ 0 ∧ norming ν α n ≠ 0 := by
    filter_upwards [eventually_ge_atTop (max Nθ Nα)] with n hn
    exact ⟨(hNθ n ((le_max_left _ _).trans hn)).ne',
      (hNα n ((le_max_right _ _).trans hn)).ne'⟩
  have hq := tendsto_norming_div_norming_zero_of_index_lt ν hstep hint hlt hθ hα
  have hlimα := hα'.tendsto_centeredScaledWalk_charFun_moving hq
  have hlimθ := hθ'.tendsto_centeredScaledWalk_charFun_moving
    (s := fun _ => (1 : ℝ)) tendsto_const_nhds
  have heq : (fun n => charFun (centeredScaledWalk ν (mean ν) (norming ν α n) n)
      (norming ν α n / norming ν θ n)) =ᶠ[atTop]
      (fun n => charFun (centeredScaledWalk ν (mean ν) (norming ν θ n) n) 1) := by
    filter_upwards [hN] with n hn
    rw [centeredScaledWalk_charFun_change_scale ν (mean ν) (norming ν α n)
      (norming ν θ n) n hn.2 hn.1]
    congr 1
    field_simp [hn.1, hn.2]
  have hu := tendsto_nhds_unique hlimα (hlimθ.congr' heq.symm)
  rw [stableCF_zero (by linarith [hα'.alpha_mem.1])] at hu
  have hnrm := congrArg norm hu
  rw [norm_stableCF (by linarith [hθ'.alpha_mem.1])] at hnrm
  simp only [abs_one, Real.one_rpow, mul_one, norm_one] at hnrm
  have hcos := cos_pi_mul_div_two_neg hθ'.alpha_mem
  have hexp : Real.exp (Real.cos (Real.pi * θ / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr hcos
  linarith

/-- Two stable-attraction witnesses for the same centered integer walk have the same index. -/
theorem stableIndex_eq (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hstep : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    {θ α : ℝ}
    (hθ : ∃ b, IsStableAttracted ν θ (mean ν) b)
    (hα : ∃ b, IsStableAttracted ν α (mean ν) b) : θ = α := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact stableIndex_false_of_lt ν hstep hint hlt hθ hα
  · exact stableIndex_false_of_lt ν hstep hint hgt hα hθ

/-- Any two attraction normings at the common index are asymptotically equivalent. -/
theorem tendsto_norming_div_of_stableIndex_eq (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hstep : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    {θ : ℝ} {a b : ℕ → ℝ}
    (ha : IsStableAttracted ν θ (mean ν) a)
    (hb : IsStableAttracted ν θ (mean ν) b) :
    Tendsto (fun n => a n / b n) atTop (𝓝 1) := by
  have hcan := locallimit_i ν hstep hint ⟨a, ha⟩
  have hac := TransformConvergence.norming_ratio_tendsto_one ν ha hcan
  have hbc := TransformConvergence.norming_ratio_tendsto_one ν hb hcan
  have hdiv := hac.div hbc one_ne_zero
  rw [div_one] at hdiv
  apply hdiv.congr'
  filter_upwards [(TransformConvergence.tendsto_atTop ν hcan).eventually_gt_atTop 0,
    (TransformConvergence.tendsto_atTop ν hb).eventually_gt_atTop 0] with n hn hbn
  dsimp only [Pi.div_apply]
  field_simp

private theorem tendsto_nat_mul_truncSecondMoment_div_canonical_sq
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hstep : ν {z : ℤ | z < -1} = 0)
    (hT : BGW.Analysis.RegularVariation.IsRegVaryAtTop
      (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment ν (c * norming ν θ n) /
      norming ν θ n ^ 2) atTop
      (𝓝 (c ^ 2 / (-Real.Gamma (1 - θ)) *
        (θ / (2 - θ) * (1 / c) ^ θ))) := by
  let B := norming ν θ
  let T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)}
  let C := -Real.Gamma (1 - θ)
  have hC : 0 < C := (negGamma_eq hθ.1 hθ.2).2.2
  have hBpos : ∀ᶠ n : ℕ in atTop, 0 < B n := by
    have hpos := (LaplaceExpansion.tailNorming_tendsto_atTop hθ.1 hθ.2 hT).eventually_gt_atTop 0
    dsimp [B]
    rw [LaplaceExpansion.norming_eq_tailNorming hstep hθ.1 hθ.2 hT]
    exact hpos
  have hBtop : Tendsto B atTop atTop := by
    dsimp [B]
    rw [LaplaceExpansion.norming_eq_tailNorming hstep hθ.1 hθ.2 hT]
    exact LaplaceExpansion.tailNorming_tendsto_atTop hθ.1 hθ.2 hT
  have hcB : Tendsto (fun n => c * B n) atTop atTop := hBtop.const_mul_atTop hc
  have hK := (MonotoneDensity.truncSecondMoment_div_tendsto ν hstep hθ.1 hθ.2 hT).comp hcB
  have hTail0 := LaplaceExpansion.canonical_mul_tail_tendsto hθ.1 hθ.2 hT
    (inv_pos.mpr hc)
  have hTail : Tendsto (fun n : ℕ => (n : ℝ) * C * T (c * B n)) atTop
      (𝓝 ((1 / c) ^ θ)) := by
    rw [← LaplaceExpansion.norming_eq_tailNorming hstep hθ.1 hθ.2 hT] at hTail0
    simp only [inv_eq_one_div] at hTail0 ⊢
    apply hTail0.congr
    intro n
    dsimp [B, T, C]
    rw [show norming ν θ n / (1 / c) = c * norming ν θ n by field_simp]
  have hprod := hK.mul hTail
  have hmain := hprod.const_mul (c ^ 2 / C)
  have hTne : ∀ᶠ x : ℝ in atTop, T x ≠ 0 := by
    have hne := (hT 1 one_pos).eventually
      (isOpen_ne.mem_nhds (show ((1 : ℝ) ^ (-θ)) ≠ 0 by simp))
    filter_upwards [hne] with x hx h0
    apply hx
    simp [T, h0]
  apply hmain.congr'
  filter_upwards [hBpos, hcB.eventually hTne] with n hnB hnT
  have hB : B n ≠ 0 := hnB.ne'
  dsimp [B, T, C] at *
  field_simp [hB, hnT, hC.ne', neg_ne_zero.mp hC.ne', hc.ne']

/-- At any scale growing faster than the canonical stable norming, the row-length
multiple of a fixed tail fraction tends to zero. -/
theorem tendsto_nat_mul_tail_of_large
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hstep : ν {z : ℤ | z < -1} = 0)
    (hT : BGW.Analysis.RegularVariation.IsRegVaryAtTop
      (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ))
    {e : ℕ → ℝ} (he : Tendsto (fun n => e n / norming ν θ n) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | δ * e n < (z : ℝ)})
      atTop (𝓝 0) := by
  let T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)}
  let C := -Real.Gamma (1 - θ)
  have hC : 0 < C := (negGamma_eq hθ.1 hθ.2).2.2
  have hBtop : Tendsto (norming ν θ) atTop atTop := by
    rw [LaplaceExpansion.norming_eq_tailNorming hstep hθ.1 hθ.2 hT]
    exact LaplaceExpansion.tailNorming_tendsto_atTop hθ.1 hθ.2 hT
  have hscaled : Tendsto (fun n : ℕ => (n : ℝ) * C * T (δ * e n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let lam : ℝ := (ε / 2) ^ (1 / θ)
    have hlam : 0 < lam := Real.rpow_pos_of_pos (by positivity) _
    have hlamθ : lam ^ θ = ε / 2 := by
      dsimp [lam]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ε / 2),
        one_div_mul_cancel (by linarith [hθ.1] : θ ≠ 0), Real.rpow_one]
    have hbase := LaplaceExpansion.canonical_mul_tail_tendsto hθ.1 hθ.2 hT hlam
    have hbase' : Tendsto (fun n : ℕ => (n : ℝ) * C * T (norming ν θ n / lam))
        atTop (𝓝 (lam ^ θ)) := by
      rw [← LaplaceExpansion.norming_eq_tailNorming hstep hθ.1 hθ.2 hT] at hbase
      exact hbase
    have hbaseε : ∀ᶠ n : ℕ in atTop, (n : ℝ) * C * T (norming ν θ n / lam) < ε := by
      apply hbase'.eventually (Iio_mem_nhds (by rw [hlamθ]; linarith))
    filter_upwards [hbaseε, he.eventually_ge_atTop (1 / (δ * lam)),
      hBtop.eventually_gt_atTop 0] with n hn hr hBn
    have hr' := (le_div_iff₀ hBn).mp hr
    have hle : norming ν θ n / lam ≤ δ * e n := by
      calc
        norming ν θ n / lam = (1 / (δ * lam) * norming ν θ n) * δ := by
          field_simp
        _ ≤ e n * δ := mul_le_mul_of_nonneg_right hr' hδ.le
        _ = δ * e n := by ring
    have htail : T (δ * e n) ≤ T (norming ν θ n / lam) := by
      exact measureReal_mono (fun _ hz => lt_of_le_of_lt hle hz)
    have hmul : (n : ℝ) * C * T (δ * e n) ≤
        (n : ℝ) * C * T (norming ν θ n / lam) :=
      mul_le_mul_of_nonneg_left htail (mul_nonneg (Nat.cast_nonneg n) hC.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hC.le) measureReal_nonneg)]
    exact hmul.trans_lt hn
  have hdiv := hscaled.div_const C
  rw [zero_div] at hdiv
  apply hdiv.congr'
  filter_upwards [] with n
  dsimp [T, C]
  field_simp [hC.ne', neg_ne_zero.mp hC.ne']

/-- At any scale growing faster than the canonical stable norming, the normalized
truncated second moment tends to zero. -/
theorem tendsto_nat_mul_truncSecondMoment_div_sq_of_large
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hstep : ν {z : ℤ | z < -1} = 0)
    (hT : BGW.Analysis.RegularVariation.IsRegVaryAtTop
      (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ))
    {e : ℕ → ℝ} (he : Tendsto (fun n => e n / norming ν θ n) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment ν (δ * e n) / e n ^ 2)
      atTop (𝓝 0) := by
  have hBtop : Tendsto (norming ν θ) atTop atTop := by
    rw [LaplaceExpansion.norming_eq_tailNorming hstep hθ.1 hθ.2 hT]
    exact LaplaceExpansion.tailNorming_tendsto_atTop hθ.1 hθ.2 hT
  have heTop : Tendsto e atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hBtop
    filter_upwards [he.eventually_ge_atTop 1, hBtop.eventually_gt_atTop 0] with n hn hB
    simpa only [one_mul] using (le_div_iff₀ hB).mp hn
  have hδeTop : Tendsto (fun n => δ * e n) atTop atTop := heTop.const_mul_atTop hδ
  have htail := tendsto_nat_mul_tail_of_large ν hθ hstep hT he hδ
  have hK := (MonotoneDensity.truncSecondMoment_div_tendsto ν hstep hθ.1 hθ.2 hT).comp hδeTop
  have hprod := (htail.mul hK).const_mul (δ ^ 2)
  rw [zero_mul, mul_zero] at hprod
  have hTne : ∀ᶠ x : ℝ in atTop, ν.real {z : ℤ | x < (z : ℝ)} ≠ 0 := by
    have hne := (hT 1 one_pos).eventually
      (isOpen_ne.mem_nhds (show ((1 : ℝ) ^ (-θ)) ≠ 0 by simp))
    filter_upwards [hne] with x hx h0
    apply hx
    simp [h0]
  apply hprod.congr'
  filter_upwards [hδeTop.eventually hTne, heTop.eventually_gt_atTop 0] with n hnT he0
  have hδ0 : δ ≠ 0 := hδ.ne'
  dsimp only [Function.comp_def]
  field_simp [hδ0, he0.ne', hnT]

end BiconditionedTreesMaps.CondensationPath
