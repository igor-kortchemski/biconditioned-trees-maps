module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
public import BGW.Probability.OneLargeJump.LocalBigJump
public import BGW.Analysis.RegularVariation.SlowVariation
import Mathlib.MeasureTheory.Function.Egorov

/-!
# Basic condensation estimates

Regular variation of the boundary step law, its local regularly varying step model, and
elementary tail and moment consequences used in the proof of Proposition 3.6.
-/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.Probability.OneLargeJump
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal BigOperators

namespace BiconditionedTreesMaps.Condensation

/-- The total mass of the boundary tilt. -/
noncomputable def boundaryMass (w : ℕ → ℝ≥0) (ρ : ℝ≥0) : ℝ :=
  (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ)).toReal

lemma boundaryMass_pos {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ) :
    0 < boundaryMass w ρ :=
  ENNReal.toReal_pos bd.mass_ne_zero bd.mass_ne_top

lemma boundaryMass_ne_zero {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ) :
    boundaryMass w ρ ≠ 0 := (boundaryMass_pos bd).ne'

lemma boundaryMass_summable {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ) :
    Summable (fun k : ℕ => (w k : ℝ) * (ρ : ℝ) ^ k) := by
  have hs : Summable (WeightedBridge.tilt w 1 ρ) := by
    apply ENNReal.tsum_coe_ne_top_iff_summable.mp
    exact bd.mass_ne_top
  have hsR := NNReal.summable_coe.mpr hs
  simpa only [WeightedBridge.tilt, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one,
    one_mul, mul_comm ((ρ : ℝ) ^ _)] using hsR

lemma boundaryMass_eq_tsum {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (_bd : BoundaryStep w ρ) :
    boundaryMass w ρ = ∑' k : ℕ, (w k : ℝ) * (ρ : ℝ) ^ k := by
  rw [boundaryMass, WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    simp only [WeightedBridge.tilt, ENNReal.coe_toReal, NNReal.coe_mul,
      NNReal.coe_pow, NNReal.coe_one]
    ring
  · exact fun k => ENNReal.coe_ne_top

lemma boundaryLaw_atom {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ) (k : ℕ) :
    (bd.law k).toReal = (w k : ℝ) * (ρ : ℝ) ^ k / boundaryMass w ρ := by
  rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
    WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div, ENNReal.coe_toReal]
  simp only [WeightedBridge.tilt, NNReal.coe_mul, NNReal.coe_pow,
    boundaryMass, one_mul]
  ring

lemma boundaryLaw_apply_ne_zero {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ) {k : ℕ}
    (hk : 0 < w k) : bd.law k ≠ 0 := by
  rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
    WeightedBridge.normalizedStepLaw_apply]
  apply ENNReal.div_ne_zero.mpr
  refine ⟨?_, bd.mass_ne_top⟩
  rw [ENNReal.coe_ne_zero]
  unfold WeightedBridge.tilt
  exact mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero k bd.radius_pos.ne')) hk.ne'

lemma boundaryLaw_eq_zero_of_w_eq_zero {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ) {k : ℕ}
    (hk : w k = 0) : bd.law k = 0 := by
  rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
    WeightedBridge.normalizedStepLaw_apply]
  simp [WeightedBridge.tilt, hk]

lemma bd_law_eventually_pos {w : ℕ → ℝ≥0} {ρ : ℝ≥0} {β : ℝ}
    (bd : BoundaryStep w ρ) (htail : CondensationTail w ρ β) :
    ∀ᶠ k : ℕ in atTop, 0 < (bd.law k).toReal := by
  filter_upwards [htail.2.2.1] with k hk
  have hne : bd.law k ≠ 0 := boundaryLaw_apply_ne_zero bd hk
  exact ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)

lemma bd_law_regularlyVarying {w : ℕ → ℝ≥0} {ρ : ℝ≥0} {β : ℝ}
    (bd : BoundaryStep w ρ) (htail : CondensationTail w ρ β) :
    BGW.Analysis.RegularVariation.RegularlyVaryingSeq (-β)
      (fun k : ℕ => (bd.law k).toReal) := by
  intro c hc
  have h := htail.2.2.2 c hc
  apply h.congr'
  filter_upwards [htail.2.2.1, eventually_gt_atTop 0] with n hn hn0
  have hS := boundaryMass_ne_zero bd
  rw [boundaryLaw_atom bd ⌊c * n⌋₊, boundaryLaw_atom bd n]
  have hwn : (w n : ℝ) * (ρ : ℝ) ^ n ≠ 0 := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hρpos : (0 : ℝ) < ρ := bd.radius_pos
    have hwnpos : (0 : ℝ) < w n := by exact_mod_cast hn
    exact mul_ne_zero hwnpos.ne' (pow_pos hρpos n).ne'
  field_simp [hS, hwn]

private lemma rpow_bounds_of_Icc_one_two {ρ : ℝ} (hρ : ρ ≤ 0) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : 2 ^ ρ ≤ t ^ ρ ∧ t ^ ρ ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 / t := by
    rw [div_le_div_iff₀ (by norm_num) ht0]
    linarith
  have hle1 : 1 / t ≤ 1 := by
    rw [div_le_iff₀ ht0]
    linarith
  have hlow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf (by linarith : 0 ≤ -ρ)
  have hup := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 1 / t) hle1 (by linarith : 0 ≤ -ρ)
  have h2 : (1 / 2 : ℝ) ^ (-ρ) = 2 ^ ρ := by
    rw [one_div]
    have hinv : (2 : ℝ)⁻¹ ^ (-ρ) = ((2 : ℝ) ^ (-ρ))⁻¹ :=
      Real.inv_rpow (x := (2 : ℝ)) (y := -ρ) (by norm_num : (0 : ℝ) ≤ 2)
    have hneg : (2 : ℝ) ^ (-ρ) = ((2 : ℝ) ^ ρ)⁻¹ :=
      Real.rpow_neg (x := (2 : ℝ)) (y := ρ) (by norm_num : (0 : ℝ) ≤ 2)
    rw [hinv, hneg, inv_inv]
  have ht : (1 / t) ^ (-ρ) = t ^ ρ := by
    rw [one_div]
    have hinv : t⁻¹ ^ (-ρ) = (t ^ (-ρ))⁻¹ :=
      Real.inv_rpow (x := t) (y := -ρ) ht0.le
    have hneg : t ^ (-ρ) = (t ^ ρ)⁻¹ :=
      Real.rpow_neg (x := t) (y := ρ) ht0.le
    rw [hinv, hneg, inv_inv]
  rw [h2, ht] at hlow
  rw [ht, Real.one_rpow] at hup
  exact ⟨hlow, hup⟩

private lemma inv_le_two_mul_rpow_neg {ρ x : ℝ} (hx : 0 < x) (hxlo : 2 ^ ρ / 2 ≤ x) :
    x⁻¹ ≤ 2 * 2 ^ (-ρ) := by
  have hc0 : 0 < (2 : ℝ) ^ ρ := Real.rpow_pos_of_pos (by norm_num) ρ
  rw [inv_eq_one_div, div_le_iff₀ hx]
  have hpow : (2 : ℝ) ^ ρ * 2 ^ (-ρ) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
    simp
  have h1 : (2 : ℝ) ^ ρ ≤ 2 * x := by linarith
  calc
    (1 : ℝ) = (2 : ℝ) ^ ρ * 2 ^ (-ρ) := hpow.symm
    _ ≤ (2 * x) * 2 ^ (-ρ) := by gcongr
    _ = 2 * 2 ^ (-ρ) * x := by ring

private lemma inv_sub_inv_abs_le {ρ x u : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hxlo : 2 ^ ρ / 2 ≤ x) (hulo : 2 ^ ρ ≤ u) :
    |x⁻¹ - u⁻¹| ≤ 2 * 2 ^ (-2 * ρ) * |x - u| := by
  have hc0 : 0 < (2 : ℝ) ^ ρ := Real.rpow_pos_of_pos (by norm_num) ρ
  have heq : x⁻¹ - u⁻¹ = (u - x) / (x * u) := by
    field_simp [hx.ne', hu.ne']
  rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hx hu)]
  have hden : ((2 : ℝ) ^ ρ / 2) * (2 : ℝ) ^ ρ ≤ x * u :=
    mul_le_mul hxlo hulo (by positivity) (le_of_lt hx)
  have hdenpos : 0 < ((2 : ℝ) ^ ρ / 2) * (2 : ℝ) ^ ρ := by positivity
  have hpow : ((2 : ℝ) ^ ρ / 2) * (2 : ℝ) ^ ρ = 1 / (2 * 2 ^ (-2 * ρ)) := by
    have hsum : (2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ = (2 : ℝ) ^ (2 * ρ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have hneg : (2 : ℝ) ^ (-(2 * ρ)) = ((2 : ℝ) ^ (2 * ρ))⁻¹ :=
      Real.rpow_neg (x := (2 : ℝ)) (y := 2 * ρ) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : (2 : ℝ) ^ (-2 * ρ) = ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ)⁻¹ := by
      rw [hsum]
      simpa [neg_mul] using hneg
    rw [h2]
    field_simp [hc0.ne']
  calc
    |x - u| / (x * u) ≤ |x - u| / (((2 : ℝ) ^ ρ / 2) * (2 : ℝ) ^ ρ) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hdenpos hden
    _ = 2 * 2 ^ (-2 * ρ) * |x - u| := by
      rw [hpow]
      field_simp

/-- Adjacent ratios of a positive regularly varying sequence (with negative index) tend to one. -/
theorem regularlyVaryingSeq_succ_ratio {a : ℕ → ℝ} {ρ : ℝ} (hρ : ρ < 0)
    (hrv : BGW.Analysis.RegularVariation.RegularlyVaryingSeq ρ a)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < a n) :
    Tendsto (fun n : ℕ => a (n + 1) / a n) atTop (𝓝 1) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  let f : ℕ → ℝ → ℝ := fun n t => a ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ / a (n + 1)
  let g : ℕ → ℝ → ℝ := fun n s => a ⌊s * (n : ℝ)⌋₊ / a n
  let h : ℝ → ℝ := fun t => t ^ ρ
  have hmeas_floor (n : ℕ) :
      Measurable (fun t : ℝ => a ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ / a (n + 1)) := by
    have hfl : Measurable (fun t : ℝ => ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) :=
      Nat.measurable_floor.comp (measurable_id.mul_const _)
    exact (measurable_of_countable (fun k : ℕ => a k)).comp hfl |>.div_const _
  have hmeas_g (n : ℕ) :
      Measurable (fun s : ℝ => a ⌊s * (n : ℝ)⌋₊ / a n) := by
    have hfl : Measurable (fun s : ℝ => ⌊s * (n : ℝ)⌋₊) :=
      Nat.measurable_floor.comp (measurable_id.mul_const _)
    exact (measurable_of_countable (fun k : ℕ => a k)).comp hfl |>.div_const _
  have hmeas_h : Measurable h := by
    apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
    intro t ht
    exact (Real.continuousAt_rpow_const t ρ (Or.inl ht)).continuousWithinAt
  have hvol : volume (Icc (1 : ℝ) 2) ≠ ∞ := by
    rw [Real.volume_Icc]
    simp
  obtain ⟨Tf, hTfsub, hTfmeas, hTfvol, hf_unif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto (μ := volume) (f := f) (g := h)
      (s := Icc (1 : ℝ) 2)
      (fun n => (hmeas_floor n).stronglyMeasurable) hmeas_h.stronglyMeasurable
      measurableSet_Icc hvol
      (ae_of_all _ fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hcomp := (hrv t ht0).comp (tendsto_add_atTop_nat 1)
        have h1 : Tendsto (fun n : ℕ => a ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ / a (n + 1)) atTop
            (𝓝 (t ^ ρ)) := by
          convert hcomp using 1
          ext n
          simp [Function.comp_apply, Nat.cast_add]
        exact h1)
      (by norm_num : (0 : ℝ≥0∞) < 1 / 8)
  obtain ⟨Tg, hTgsub, hTgmeas, hTgvol, hg_unif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto (μ := volume) (f := g) (g := h)
      (s := Icc (1 : ℝ) 2)
      (fun n => (hmeas_g n).stronglyMeasurable) hmeas_h.stronglyMeasurable
      measurableSet_Icc hvol
      (ae_of_all _ fun s hs => by
        have hs0 : 0 < s := by linarith [hs.1]
        simpa [g] using hrv s hs0)
      (by norm_num : (0 : ℝ≥0∞) < 1 / 8)
  let c0 : ℝ := (2 : ℝ) ^ ρ
  have hc0 : 0 < c0 := Real.rpow_pos_of_pos (by norm_num) ρ
  let C : ℝ := 2 * 2 ^ (-ρ) + 2 * 2 ^ (-2 * ρ) + 4
  have hC : 0 < C := by
    dsimp [C]
    positivity
  rw [Metric.tendsto_nhds]
  intro τ hτ
  let ε : ℝ := min (τ / (8 * C)) (c0 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεC : ε ≤ τ / (8 * C) := min_le_left _ _
  have hεc : ε ≤ c0 / 2 := min_le_right _ _
  have hunif_f := Metric.tendstoUniformlyOn_iff.mp hf_unif ε hε
  have hunif_g := Metric.tendstoUniformlyOn_iff.mp hg_unif ε hε
  have hratio_succ : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ)) ^ ρ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hbase : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine hbase.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp [hnR]
    have := h1.rpow_const (p := ρ) (Or.inl one_ne_zero)
    simpa using this
  have hsmall_succ := hratio_succ.eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < τ / 2))
  filter_upwards [hunif_f, hunif_g, hsmall_succ, eventually_ge_atTop (max N 4)] with
    n hfn hgn hrsucc hnmax
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hnmax
  have hnN : N ≤ n := le_trans (le_max_left _ _) hnmax
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcpos : 0 < ((n : ℝ) + 1) / (n : ℝ) := by positivity
  let I : Set ℝ := Icc (1 : ℝ) (2 - 2 / (n : ℝ))
  let φ : ℝ → ℝ := fun t => t * (((n : ℝ) + 1) / (n : ℝ))
  have hvolI : (1 / 2 : ℝ≥0∞) ≤ volume I := by
    rw [Real.volume_Icc]
    have h2 : (2 : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hnpos]
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    have hval : (2 - 2 / (n : ℝ)) - 1 = 1 - 2 / (n : ℝ) := by ring
    rw [hval]
    have hreal : (1 / 2 : ℝ) ≤ 1 - 2 / (n : ℝ) := by linarith
    calc
      (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (1 - 2 / (n : ℝ)) := ENNReal.ofReal_le_ofReal hreal
  have hpre_vol : volume (φ ⁻¹' Tg) ≤ volume Tg := by
    have hφ : φ = fun t : ℝ => t * (((n : ℝ) + 1) / (n : ℝ)) := rfl
    rw [hφ, Real.volume_preimage_mul_right hcpos.ne']
    have hinv : |(((n : ℝ) + 1) / (n : ℝ))⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hcpos), inv_le_one₀ hcpos, le_div_iff₀ hnpos]
      linarith
    calc
      ENNReal.ofReal |(((n : ℝ) + 1) / (n : ℝ))⁻¹| * volume Tg
          ≤ 1 * volume Tg := by
        gcongr
        exact ENNReal.ofReal_le_one.mpr hinv
      _ = volume Tg := one_mul _
  have hvol_exc : volume (Tf ∪ φ ⁻¹' Tg) ≤ (1 / 4 : ℝ≥0∞) := by
    calc
      volume (Tf ∪ φ ⁻¹' Tg) ≤ volume Tf + volume (φ ⁻¹' Tg) := measure_union_le _ _
      _ ≤ (1 / 8 : ℝ≥0∞) + (1 / 8 : ℝ≥0∞) :=
        add_le_add hTfvol (hpre_vol.trans hTgvol)
      _ = 1 / 4 := by
        have h : ((1 / 8 : NNReal) : ℝ≥0∞) + ((1 / 8 : NNReal) : ℝ≥0∞) =
            ((1 / 4 : NNReal) : ℝ≥0∞) := by
          rw [← ENNReal.coe_add]
          norm_num
        simpa using h
  have hne : (I \ (Tf ∪ φ ⁻¹' Tg)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : I ⊆ Tf ∪ φ ⁻¹' Tg := by
      intro t ht
      by_contra hnot
      exact (Set.eq_empty_iff_forall_notMem.mp hempty) t ⟨ht, hnot⟩
    have hle := (measure_mono hsub).trans hvol_exc
    have h12 : (1 / 2 : ℝ≥0∞) ≤ (1 / 4 : ℝ≥0∞) := hvolI.trans hle
    norm_num at h12
  obtain ⟨t, htI, htnot⟩ := hne
  have ht12 : t ∈ Icc (1 : ℝ) 2 := ⟨htI.1, htI.2.trans (by
    have h2 : 0 ≤ 2 / (n : ℝ) := by positivity
    linarith)⟩
  have htTf : t ∉ Tf := fun h => htnot (Or.inl h)
  have hφTg : φ t ∉ Tg := fun h => htnot (Or.inr h)
  have hφ12 : φ t ∈ Icc (1 : ℝ) 2 := by
    constructor
    · dsimp [φ]
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        linarith
      nlinarith [htI.1]
    · dsimp [φ]
      have ht2 : t ≤ 2 - 2 / (n : ℝ) := htI.2
      calc
        t * (((n : ℝ) + 1) / (n : ℝ)) ≤ (2 - 2 / (n : ℝ)) * (((n : ℝ) + 1) / (n : ℝ)) := by
          gcongr
        _ = 2 * (1 - 1 / (n : ℝ) ^ 2) := by
          field_simp [hnpos.ne']
          ring
        _ ≤ 2 := by
          have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
          nlinarith
  have htS : t ∈ Icc (1 : ℝ) 2 \ Tf := ⟨ht12, htTf⟩
  have hφS : φ t ∈ Icc (1 : ℝ) 2 \ Tg := ⟨hφ12, hφTg⟩
  have hfn' : dist (f n t) (h t) < ε := by
    have h := hfn t htS
    rwa [dist_comm] at h
  have hgn' : dist (g n (φ t)) (h (φ t)) < ε := by
    have h := hgn (φ t) hφS
    rwa [dist_comm] at h
  have hfloor_eq : ⌊φ t * (n : ℝ)⌋₊ = ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ := by
    have harg : φ t * (n : ℝ) = t * ((n + 1 : ℕ) : ℝ) := by
      dsimp [φ]
      push_cast
      field_simp [hnpos.ne']
    rw [harg]
  have hf_val : f n t = a ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ / a (n + 1) := rfl
  have hg_val : g n (φ t) = a ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ / a n := by
    dsimp [g]
    rw [hfloor_eq]
  have hflN : N ≤ ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ := by
    apply Nat.le_floor
    have ht1 : (1 : ℝ) ≤ t := htI.1
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    push_cast
    nlinarith
  have hpos_fl : 0 < a ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ := hN _ hflN
  have hpos_n1 : 0 < a (n + 1) := hN _ (by omega)
  have hpos_n : 0 < a n := hN _ hnN
  have hratio : a (n + 1) / a n = (f n t)⁻¹ * g n (φ t) := by
    rw [hf_val, hg_val]
    field_simp [hpos_fl.ne', hpos_n1.ne', hpos_n.ne']
  have htb := rpow_bounds_of_Icc_one_two hρ.le ht12.1 ht12.2
  have hφb := rpow_bounds_of_Icc_one_two hρ.le hφ12.1 hφ12.2
  have hu_pos : 0 < h t := Real.rpow_pos_of_pos (by linarith [ht12.1]) _
  have hv_pos : 0 < h (φ t) := Real.rpow_pos_of_pos (by linarith [hφ12.1]) _
  have hφv_le : h (φ t) ≤ 1 := hφb.2
  have hf_dist : |f n t - h t| < ε := by simpa [Real.dist_eq] using hfn'
  have hg_dist : |g n (φ t) - h (φ t)| < ε := by simpa [Real.dist_eq] using hgn'
  have hf_ge : c0 / 2 ≤ f n t := by
    have h1 := (abs_le.mp hf_dist.le).1
    have hc0eq : c0 = 2 ^ ρ := rfl
    linarith [htb.1, hεc, hc0eq]
  have hf_pos : 0 < f n t := by
    have hc0half : 0 < c0 / 2 := by positivity
    exact lt_of_lt_of_le hc0half hf_ge
  have hfinv_le : (f n t)⁻¹ ≤ 2 * 2 ^ (-ρ) :=
    inv_le_two_mul_rpow_neg hf_pos (by simpa [c0] using hf_ge)
  have hdiff_le : |(f n t)⁻¹ - (h t)⁻¹| ≤ 2 * 2 ^ (-2 * ρ) * ε := by
    have := inv_sub_inv_abs_le hf_pos hu_pos (by simpa [c0] using hf_ge) htb.1
    have hdist := hf_dist.le
    calc
      |(f n t)⁻¹ - (h t)⁻¹| ≤ 2 * 2 ^ (-2 * ρ) * |f n t - h t| := this
      _ ≤ 2 * 2 ^ (-2 * ρ) * ε := by gcongr
  have hterm1 : |(f n t)⁻¹ * (g n (φ t) - h (φ t))| ≤ 2 * 2 ^ (-ρ) * ε := by
    rw [abs_mul, abs_inv, abs_of_pos hf_pos]
    exact mul_le_mul hfinv_le hg_dist.le (abs_nonneg _) (by positivity)
  have hterm2 : |((f n t)⁻¹ - (h t)⁻¹) * h (φ t)| ≤ 2 * 2 ^ (-2 * ρ) * ε := by
    rw [abs_mul, abs_of_pos hv_pos]
    calc
      |(f n t)⁻¹ - (h t)⁻¹| * h (φ t) ≤ (2 * 2 ^ (-2 * ρ) * ε) * 1 := by gcongr
      _ = 2 * 2 ^ (-2 * ρ) * ε := by ring
  have hterm3 : |(h t)⁻¹ * h (φ t) - 1| < τ / 2 := by
    have heq : (h t)⁻¹ * h (φ t) = (((n : ℝ) + 1) / (n : ℝ)) ^ ρ := by
      dsimp [h, φ]
      have htne : t ≠ 0 := by linarith [ht12.1]
      have htpos : 0 < t := by linarith [ht12.1]
      calc
        (t ^ ρ)⁻¹ * (t * (((n : ℝ) + 1) / (n : ℝ))) ^ ρ
            = (t * (((n : ℝ) + 1) / (n : ℝ))) ^ ρ / t ^ ρ := by
              rw [div_eq_mul_inv]
              ring
        _ = (((n : ℝ) + 1) / (n : ℝ)) ^ ρ := by
              rw [← Real.div_rpow (by positivity) (le_of_lt htpos)]
              congr 1
              field_simp [htne]
    rw [heq]
    simpa [Real.dist_eq] using hrsucc
  have hsum_lt : |(f n t)⁻¹ * g n (φ t) - 1| < τ := by
    have hdecomp : (f n t)⁻¹ * g n (φ t) - 1 =
        (f n t)⁻¹ * (g n (φ t) - h (φ t)) +
          ((f n t)⁻¹ - (h t)⁻¹) * h (φ t) +
          ((h t)⁻¹ * h (φ t) - 1) := by
      field_simp [hf_pos.ne', hu_pos.ne']
      ring
    rw [hdecomp]
    have htri := abs_add_le
      ((f n t)⁻¹ * (g n (φ t) - h (φ t)) + ((f n t)⁻¹ - (h t)⁻¹) * h (φ t))
      ((h t)⁻¹ * h (φ t) - 1)
    have htri2 := abs_add_le
      ((f n t)⁻¹ * (g n (φ t) - h (φ t)))
      (((f n t)⁻¹ - (h t)⁻¹) * h (φ t))
    have hsumC : 2 * 2 ^ (-ρ) + 2 * 2 ^ (-2 * ρ) ≤ C := by
      dsimp [C]
      linarith
    have hCbound : 2 * 2 ^ (-ρ) * ε + 2 * 2 ^ (-2 * ρ) * ε ≤ τ / 2 := by
      calc
        2 * 2 ^ (-ρ) * ε + 2 * 2 ^ (-2 * ρ) * ε =
            (2 * 2 ^ (-ρ) + 2 * 2 ^ (-2 * ρ)) * ε := by ring
        _ ≤ C * (τ / (8 * C)) := by
          exact mul_le_mul hsumC hεC (le_of_lt hε) (le_of_lt hC)
        _ = τ / 8 := by field_simp [hC.ne']
      linarith
    linarith [htri, htri2, hterm1, hterm2, hterm3, hCbound]
  have hgoal : dist (a (n + 1) / a n) 1 < τ := by
    simpa [Real.dist_eq, hratio] using hsum_lt
  exact hgoal


/-- Bounded shifts of a positive regularly varying sequence. -/
theorem regularlyVaryingSeq_add_ratio {a : ℕ → ℝ} {ρ : ℝ} (hρ : ρ < 0)
    (hrv : BGW.Analysis.RegularVariation.RegularlyVaryingSeq ρ a)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < a n) (j : ℕ) :
    Tendsto (fun n : ℕ => a (n + j) / a n) atTop (𝓝 1) := by
  induction j with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with n hn
    exact (div_self hn.ne').symm
  | succ j ih =>
    have hsucc := (regularlyVaryingSeq_succ_ratio hρ hrv hpos).comp
      (tendsto_add_atTop_nat j)
    have hsucc' : Tendsto (fun n : ℕ => a (n + j + 1) / a (n + j)) atTop (𝓝 1) := by
      refine hsucc.congr' ?_
      filter_upwards with n
      simp [Function.comp_apply]
    have hprod : Tendsto (fun n : ℕ => (a (n + j) / a n) * (a (n + j + 1) / a (n + j)))
        atTop (𝓝 1) := by simpa using ih.mul hsucc'
    refine hprod.congr' ?_
    have hpos_shift : ∀ᶠ n : ℕ in atTop, 0 < a (n + j) :=
      (tendsto_add_atTop_nat j).eventually hpos
    filter_upwards [hpos_shift, hpos] with n hn hpn
    have h1 : n + (j + 1) = n + j + 1 := by omega
    rw [h1]
    field_simp [hn.ne', hpn.ne']

private lemma abs_inv_sub_one_le {x ε : ℝ} (hx : 0 < x) (h : |x - 1| ≤ ε) (hε : ε ≤ 1 / 2) :
    |x⁻¹ - 1| ≤ 2 * ε := by
  have hlo : (1 / 2 : ℝ) ≤ x := by
    have := (abs_le.mp h).1
    linarith
  have heq : x⁻¹ - 1 = (1 - x) / x := by
    field_simp [hx.ne']
  rw [heq, abs_div, abs_of_pos hx, abs_sub_comm]
  calc
    |x - 1| / x ≤ ε / (1 / 2) := by
      rw [div_le_div_iff₀ hx (by norm_num)]
      nlinarith [abs_nonneg (x - 1), h, hlo]
    _ = 2 * ε := by ring

/-- Ratios at a bounded additive shift tend to one. -/
lemma tendsto_add_bounded_ratio {a : ℕ → ℝ}
    (hshift : ∀ j : ℕ, Tendsto (fun n : ℕ => a (n + j) / a n) atTop (𝓝 1))
    {k d : ℕ → ℕ} {J : ℕ}
    (hk : Tendsto k atTop atTop) (hd : ∀ᶠ n : ℕ in atTop, d n ≤ J) :
    Tendsto (fun n : ℕ => a (k n + d n) / a (k n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro τ hτ
  have hall : ∀ᶠ n : ℕ in atTop, ∀ j ≤ J, dist (a (k n + j) / a (k n)) 1 < τ := by
    have hfin : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (J + 1),
        dist (a (k n + j) / a (k n)) 1 < τ := by
      rw [Filter.eventually_all_finset]
      intro j _
      have h := (hshift j).comp hk
      exact h.eventually (Metric.ball_mem_nhds 1 hτ) |>.mono (fun n hn => by
        simpa [Function.comp_apply] using hn)
    filter_upwards [hfin] with n hn j hj
    exact hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  filter_upwards [hall, hd] with n hn hdn
  exact hn (d n) hdn

/-- Ratios at a bounded difference tend to one. -/
lemma tendsto_ratio_of_bounded_diff {a : ℕ → ℝ}
    (hshift : ∀ j : ℕ, Tendsto (fun n : ℕ => a (n + j) / a n) atTop (𝓝 1))
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < a n) {m k : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) {J : ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, m n ≤ k n + J ∧ k n ≤ m n + J) :
    Tendsto (fun n : ℕ => a (m n) / a (k n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro τ hτ
  let ε : ℝ := min (τ / 4) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hετ : ε ≤ τ / 4 := min_le_left _ _
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hUnif : ∀ (b : ℕ → ℕ), Tendsto b atTop atTop → ∀ᶠ n : ℕ in atTop, ∀ j ≤ J,
      |a (b n + j) / a (b n) - 1| ≤ ε := by
    intro b hb
    have hfin : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (J + 1),
        |a (b n + j) / a (b n) - 1| ≤ ε := by
      rw [Filter.eventually_all_finset]
      intro j _
      have h := (hshift j).comp hb
      exact h.eventually (Metric.ball_mem_nhds 1 hε) |>.mono (fun n hn => by
        simpa [Function.comp_apply, Real.dist_eq] using hn.le)
    filter_upwards [hfin] with n hn j hj
    exact hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hkU := hUnif k hk
  have hmU := hUnif m hm
  filter_upwards [hd, hkU, hmU, hm.eventually hpos, hk.eventually hpos] with
    n hdn hkUn hmUn hpm hpk
  have hbound : |a (m n) / a (k n) - 1| ≤ 2 * ε := by
    by_cases hmk : k n ≤ m n
    · have hd1 : m n = k n + (m n - k n) := by omega
      have hj : m n - k n ≤ J := by omega
      have hb := hkUn (m n - k n) hj
      rw [← hd1] at hb
      calc |a (m n) / a (k n) - 1| ≤ ε := hb
        _ ≤ 2 * ε := by linarith [hε]
    · have hmk' : m n ≤ k n := le_of_not_ge hmk
      have hd1 : k n = m n + (k n - m n) := by omega
      have hj : k n - m n ≤ J := by omega
      have hb := hmUn (k n - m n) hj
      rw [← hd1] at hb
      have hx : |a (k n) / a (m n) - 1| ≤ ε := hb
      have hinv := abs_inv_sub_one_le (div_pos hpk hpm) hx hε1
      have heq : (a (k n) / a (m n))⁻¹ = a (m n) / a (k n) := by
        field_simp [hpm.ne', hpk.ne']
      rw [heq] at hinv
      exact hinv
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hbound (by linarith)

/-- A positive regularly varying sequence admits a positive measurable slowly varying
model `L` with `a k / (L k / k ^ β) → 1`. -/
lemma exists_slowlyVarying_of_regularlyVaryingSeq {a : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hrv : BGW.Analysis.RegularVariation.RegularlyVaryingSeq (-β) a)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < a n) :
    ∃ L : ℝ → ℝ, (∀ x : ℝ, 0 < x → 0 < L x) ∧ Measurable L ∧
      BGW.Analysis.RegularVariation.SlowlyVarying L ∧
      Tendsto (fun k : ℕ => a k / (L k / (k : ℝ) ^ β)) atTop (𝓝 1) := by
  classical
  let a' : ℕ → ℝ := fun k => if 0 < a k then a k else 1
  have ha'pos : ∀ k, 0 < a' k := by
    intro k
    dsimp [a']
    split_ifs with h
    · exact h
    · exact zero_lt_one
  have ha'eq : ∀ᶠ k : ℕ in atTop, a' k = a k := by
    filter_upwards [hpos] with k hk
    simp [a', hk]
  have hrv' : BGW.Analysis.RegularVariation.RegularlyVaryingSeq (-β) a' := by
    intro c hc
    refine (hrv c hc).congr' ?_
    have hfl : Tendsto (fun n : ℕ => ⌊c * (n : ℝ)⌋₊) atTop atTop :=
      (tendsto_nat_floor_atTop (α := ℝ)).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    have hfl_ev : ∀ᶠ n : ℕ in atTop, a' ⌊c * (n : ℝ)⌋₊ = a ⌊c * (n : ℝ)⌋₊ :=
      hfl.eventually ha'eq
    filter_upwards [ha'eq, hfl_ev] with n hn hfln
    rw [hfln, hn]
  have hshift : ∀ j : ℕ, Tendsto (fun n : ℕ => a' (n + j) / a' n) atTop (𝓝 1) :=
    fun j => regularlyVaryingSeq_add_ratio (by linarith) hrv' (Eventually.of_forall ha'pos) j
  let L : ℝ → ℝ := fun x => if x = 0 then 1 else x ^ β * a' ⌊x⌋₊
  have hLpos : ∀ x : ℝ, 0 < x → 0 < L x := by
    intro x hx
    dsimp [L]
    rw [ite_eq_right hx.ne']
    exact mul_pos (Real.rpow_pos_of_pos hx β) (ha'pos _)
  have hLmeas : Measurable L := by
    have hm1 : Measurable (fun x : ℝ => a' ⌊x⌋₊) :=
      (measurable_of_countable a').comp Nat.measurable_floor
    have hm2 : Measurable (fun x : ℝ => x ^ β) :=
      (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ β)).measurable
    exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const (hm2.mul hm1)
  have hLslow : BGW.Analysis.RegularVariation.SlowlyVarying L := by
    intro c hc
    let n : ℝ → ℕ := fun x => ⌊x⌋₊
    let m : ℝ → ℕ := fun x => ⌊c * x⌋₊
    let k : ℝ → ℕ := fun x => ⌊c * (n x : ℝ)⌋₊
    have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop
    have hm : Tendsto m atTop atTop :=
      (tendsto_nat_floor_atTop (α := ℝ)).comp
        (show Tendsto (fun x : ℝ => c * x) atTop atTop from
          (tendsto_id (α := ℝ)).const_mul_atTop hc)
    have hk : Tendsto k atTop atTop := by
      have hnR : Tendsto (fun x : ℝ => (n x : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hn
      exact (tendsto_nat_floor_atTop (α := ℝ)).comp
        (show Tendsto (fun x : ℝ => c * (n x : ℝ)) atTop atTop from hnR.const_mul_atTop hc)
    have hcomp1 : Tendsto (fun x : ℝ => a' (m x) / a' (k x)) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro τ hτ
      have hshiftτ : ∀ j ≤ (⌈c⌉₊ : ℕ), ∀ᶠ x : ℝ in atTop,
          |a' (k x + j) / a' (k x) - 1| ≤ τ / 2 := by
        intro j _
        have h := (hshift j).comp hk
        have hdist := h.eventually (Metric.ball_mem_nhds (1 : ℝ) (show 0 < τ / 2 by linarith))
        filter_upwards [hdist] with x hx
        simpa [Function.comp_apply, Real.dist_eq] using hx.le
      have hfin : ∀ᶠ x : ℝ in atTop, ∀ j ∈ Finset.range (⌈c⌉₊ + 1),
          |a' (k x + j) / a' (k x) - 1| ≤ τ / 2 := by
        rw [Filter.eventually_all_finset]
        intro j hj
        exact hshiftτ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      filter_upwards [hfin, eventually_ge_atTop (0 : ℝ)] with x hx hx0
      have hflx : x < (n x : ℝ) + 1 := Nat.lt_floor_add_one x
      have hnle : (n x : ℝ) ≤ x := Nat.floor_le hx0
      have hle_cn : c * (n x : ℝ) ≤ c * x := by gcongr
      have hle_c : c * x ≤ c * (n x : ℝ) + (⌈c⌉₊ : ℝ) := by
        have hcceil : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
        nlinarith [hflx]
      have hkm : k x ≤ m x := Nat.floor_mono hle_cn
      have hmk : m x ≤ k x + ⌈c⌉₊ := by
        have h1 := Nat.floor_mono hle_c
        rwa [Nat.floor_add_natCast (by positivity : 0 ≤ c * (n x : ℝ)) (⌈c⌉₊)] at h1
      have hd : m x - k x ≤ (⌈c⌉₊ : ℕ) := by omega
      have hb := hx (m x - k x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
      have hm_eq : k x + (m x - k x) = m x := by omega
      rw [hm_eq] at hb
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hb (by linarith)
    have hcomp2 : Tendsto (fun x : ℝ => a' (k x) / a' (n x)) atTop (𝓝 (c ^ (-β))) := by
      have hbase := (hrv' c hc).comp hn
      convert hbase using 1
      ext x
      simp [k, n, Function.comp_apply]
    have hprod := hcomp1.mul hcomp2
    rw [one_mul] at hprod
    have hratio : Tendsto (fun x : ℝ => a' (m x) / a' (n x)) atTop (𝓝 (c ^ (-β))) := by
      refine hprod.congr' ?_
      filter_upwards [] with x
      have hkne : a' (k x) ≠ 0 := (ha'pos _).ne'
      field_simp [hkne]
    have hmul := hratio.const_mul (c ^ β)
    have hlim2 : c ^ β * c ^ (-β) = 1 := by
      rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
    rw [hlim2] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [L, m, n]
    rw [ite_eq_right (mul_pos hc hx).ne', ite_eq_right hx.ne',
      Real.mul_rpow hc.le hx.le]
    have hcβ : c ^ β ≠ 0 := (Real.rpow_pos_of_pos hc β).ne'
    have hxβ : x ^ β ≠ 0 := (Real.rpow_pos_of_pos hx β).ne'
    field_simp [hcβ, hxβ]
  refine ⟨L, hLpos, hLmeas, hLslow, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [ha'eq, hpos, eventually_gt_atTop 0] with k hk hpk hk0
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkpow : (k : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hkpos β).ne'
  have hfloor : ⌊(k : ℝ)⌋₊ = k := by simp
  dsimp [L]
  rw [ite_eq_right hkpos.ne', hfloor, hk]
  field_simp [hkpow, hpk.ne']

end BiconditionedTreesMaps.Condensation
