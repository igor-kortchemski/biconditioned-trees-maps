module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryPath
import BGW.Probability.SkorokhodRepresentation
import Mathlib.MeasureTheory.Integral.Indicator

/-! The leaf mask is negligible at the positive deviation scale. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.WeightedBridge BGW.Probability.BridgeConvergence BGW.Skorokhod
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaPositive

open LukaSmall LukaBoundary LukaBoundaryTransfer

/-- At every prefix the leaf mask differs from its proportional count by at most
the total number of nonleaves. -/
theorem mask_discrepancy_le_nonleaves {n K : ℕ} (hKn : K ≤ n) (l : BinaryBridge n K)
    (j : Fin (n + 1)) :
    |(K : ℝ) * j.val / n - position l.1 j| ≤ ((n - K : ℕ) : ℝ) := by
  by_cases hn : n = 0
  · subst n
    have hK : K = 0 := by omega
    subst K
    have hj : j = 0 := Fin.eq_zero j
    simp [hj]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let q (i : Fin (n + 1)) := i.val - position l.1 i
  have hq : Monotone q := by
    refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    have hi := l.2 i
    dsimp only [q, Fin.val_castSucc, Fin.val_succ]
    rw [position_succ]
    omega
  have hqm : q j ≤ n - K := by
    simpa [q, position_last] using hq (Fin.le_last j)
  have hj : (j.val : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
  have he : (K : ℝ) * j.val / n - position l.1 j =
      (q j : ℝ) - ((n - K : ℕ) : ℝ) * j.val / n := by
    dsimp only [q]
    rw [Nat.cast_sub (position_le_val l j), Nat.cast_sub hKn]
    field_simp [hn'.ne']
    ring
  have hbound : ((n - K : ℕ) : ℝ) * j.val / n ≤ ((n - K : ℕ) : ℝ) := by
    apply (div_le_iff₀ hn').mpr
    exact mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
  rw [he, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (q j), (show (q j : ℝ) ≤ ((n - K : ℕ) : ℝ) from Nat.cast_le.mpr hqm),
    show 0 ≤ ((n - K : ℕ) : ℝ) * j.val / n by positivity]

private theorem abs_eval_le_dist_zero (f : D 1 ℝ) (t : unitInterval) :
    |f t| ≤ dist f (ofContinuous (0 : C(unitInterval, ℝ))) := by
  rw [dist_eq_j1Dist, j1Dist]
  apply le_ciInf
  intro σ
  apply (le_ciSup (bddAbove_range_dist f (ofContinuous (0 : C(unitInterval, ℝ))) σ) t).trans
    (le_max_right _ _) |>.trans_eq' ?_
  rw [Real.dist_eq]
  change |f t - 0| = |f t|
  rw [sub_zero]

private theorem tendsto_mask_of_interior_fraction {n K : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hKn : ∀ j, K j ≤ n j) {γ : ℝ}
    (hγ : γ ∈ Ioo 0 1) (hfrac : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 γ))
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hvan : Tendsto (fun j => (n j : ℝ) / s j ^ 2) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => (binaryMaskLaw (n j) (K j) (binaryMask_normalizer_pos _ _ (hKn j))).toOuterMeasure
      {l | ∃ i : Fin (n j + 1), η < |((K j : ℝ) * i.val / n j - position l.1 i) / s j|})
      atTop (𝓝 0) := by
  let L (j : ℕ) := positiveRowScale (Real.sqrt ((n j : ℝ) * (γ * (1 - γ))))
  let A (j : ℕ) := BinaryBridge (n j) (K j)
  let lukaPositiveMaskDiscrete (j : ℕ) : MeasurableSpace (A j) := ⊤
  let p (j : ℕ) := binaryMaskLaw (n j) (K j) (binaryMask_normalizer_pos _ _ (hKn j))
  let F (j : ℕ) (l : A j) := movingWalkPath (K j) (L j) (n j) (extendIncrements l.1.val)
  have hweak := tendsto_mask_rows hn hKn hγ.1 hγ.2 hfrac
  obtain ⟨X, Y, hX, _, hXlaw, _, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hweak
  let O := ofContinuous (0 : C(unitInterval, ℝ))
  have hL : Tendsto (fun j => L j / s j) atTop (𝓝 0) := by
    have ht := (hvan.mul_const (γ * (1 - γ))).sqrt
    simp only [zero_mul, Real.sqrt_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0, hs.eventually_gt_atTop 0] with j hj hj'
    have hm : (0 : ℝ) < n j := Nat.cast_pos.mpr hj
    have hp : 0 < γ * (1 - γ) := mul_pos hγ.1 (sub_pos.mpr hγ.2)
    change Real.sqrt ((n j : ℝ) / s j ^ 2 * (γ * (1 - γ))) = _
    rw [div_mul_eq_mul_div, Real.sqrt_div (mul_pos hm hp).le, Real.sqrt_sq hj'.le]
    simp only [L, positiveRowScale, ite_eq_left (Real.sqrt_pos.mpr (mul_pos hm hp))]
  have hh : Tendsto (fun j => (volume : Measure unitInterval)
      ((X j) ⁻¹' {f | η < L j / s j * dist f O})) atTop (𝓝 0) := by
    let E (j : ℕ) := (X j) ⁻¹' {f | η < L j / s j * dist f O}
    have hE (j : ℕ) : MeasurableSet (E j) :=
      (measurableSet_lt measurable_const (by fun_prop)).preimage (hX j)
    have hsmall : ∀ᵐ ω : unitInterval ∂volume, ∀ᶠ j in atTop, ω ∈ E j ↔ ω ∈ (∅ : Set unitInterval) := by
      filter_upwards [hconv] with ω hw
      have hh := hL.mul ((continuous_id.dist continuous_const : Continuous (fun f => dist f O)).tendsto _ |>.comp hw)
      rw [zero_mul] at hh
      filter_upwards [hh.eventually (gt_mem_nhds hη)] with j hj
      simpa only [E, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Function.comp_apply, id_eq] using not_lt_of_ge hj.le
    simpa only [measure_empty] using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      atTop (μ := (volume : Measure unitInterval)) MeasurableSet.empty hE hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hn.eventually_gt_atTop 0, hs.eventually_gt_atTop 0] with j hj hsj
  let B : Set (D 1 ℝ) := {f | η < L j / s j * dist f O}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  have hEq : (volume : Measure unitInterval) (X j ⁻¹' B) = (p j).toOuterMeasure (F j ⁻¹' B) := by
    rw [← Measure.map_apply (hX j) hB, hXlaw]
    change (PMF.toMeasure ((p j).map (F j))) B = _
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _), Measure.map_apply (measurable_of_countable _) hB,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
  rw [hEq]
  apply (p j).toOuterMeasure_mono
  intro l hl
  obtain ⟨i, hi⟩ := hl.1
  let t : unitInterval := ⟨(i.val : ℝ) / n j, by
    refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hj)).mpr ?_⟩
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)⟩
  have hfloor : i.val = ⌊(n j : ℝ) * (t : ℝ)⌋₊ := by
    change i.val = ⌊(n j : ℝ) * ((i.val : ℝ) / n j)⌋₊
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hj.ne'), Nat.floor_natCast]
  have hF := LukaSmall.movingWalkPath_bridge_apply l.1 (L j) t i hfloor
  have hLpos : 0 < L j := by unfold L positiveRowScale; split <;> positivity
  have he : |((K j : ℝ) * i.val / n j - position l.1 i) / s j| =
      L j / s j * |F j l t| := by
    unfold F
    rw [hF, abs_div, abs_div, ← abs_sub_comm, abs_of_pos hsj, abs_of_pos hLpos]
    change |(position l.1 i : ℝ) - (K j : ℝ) * i.val / n j| / s j = _
    rw [mul_div_assoc]
    rw [mul_comm (L j / s j), div_mul_div_cancel₀ hLpos.ne']
  rw [he] at hi
  exact hi.trans_le (mul_le_mul_of_nonneg_left (abs_eval_le_dist_zero _ _) (div_nonneg hLpos.le hsj.le))

/-- Uniform mask discrepancies vanish at the positive leaf-deviation scale.
A limiting leaf proportion of one is covered by the deterministic nonleaf bound. -/
theorem tendsto_mask_bad {n K : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hKn : ∀ j, K j ≤ n j) {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hs' : ∀ j, s j = ((K j : ℝ) - (1 - δ) * n j) / δ)
    (hvan : Tendsto (fun j => (n j : ℝ) / s j ^ 2) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => (binaryMaskLaw (n j) (K j) (binaryMask_normalizer_pos _ _ (hKn j))).toOuterMeasure
      {l | ∃ i : Fin (n j + 1), η < |((K j : ℝ) * i.val / n j - position l.1 i) / s j|})
      atTop (𝓝 0) := by
  let d (j : ℕ) := (K j : ℝ) / n j
  let P (j : ℕ) := (binaryMaskLaw (n j) (K j) (binaryMask_normalizer_pos _ _ (hKn j))).toOuterMeasure
      {l | ∃ i : Fin (n j + 1), η < |((K j : ℝ) * i.val / n j - position l.1 i) / s j|}
  have hmem : ∀ᶠ j in atTop, d j ∈ Icc (1 - δ) 1 := by
    filter_upwards [hn.eventually_gt_atTop 0, hs.eventually_gt_atTop 0] with j hj hspos
    have hj' : (0 : ℝ) < n j := Nat.cast_pos.mpr hj
    have hh := (div_pos_iff_of_pos_right hδ.1).mp (hs' j ▸ hspos)
    exact ⟨(le_div_iff₀ hj').mpr (by linarith), (div_le_one hj').mpr (Nat.cast_le.mpr (hKn j))⟩
  change Tendsto P atTop (𝓝 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra! hbad
  have hf : ∃ᶠ j in atTop, ε < P j := by simpa only [Filter.Frequently, not_le] using hbad
  obtain ⟨a, ha, haBad⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨γ, hγ, b, hb, hfrac⟩ :=
    isCompact_Icc.tendsto_subseq' ((ha.eventually hmem).frequently)
  let u := a ∘ b
  have hu : Tendsto u atTop atTop := ha.comp hb.tendsto_atTop
  have hPu : Tendsto (P ∘ u) atTop (𝓝 0) := by
    by_cases hγ' : γ = 1
    · subst γ
      have hN : Tendsto (fun j => ((n (u j) - K (u j) : ℕ) : ℝ) / n (u j)) atTop (𝓝 0) := by
        have h := hfrac.const_sub (1 : ℝ)
        rw [sub_self] at h
        refine h.congr' ?_
        filter_upwards [(hn.comp hu).eventually_gt_atTop 0] with j hj
        have hj' : (n (u j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
        change 1 - d (u j) = _
        rw [Nat.cast_sub (hKn _), sub_div, div_self hj']
      have hS : Tendsto (fun j => s (u j) / n (u j)) atTop (𝓝 1) := by
        have h := (hfrac.sub_const (1 - δ)).div_const δ
        rw [sub_sub_cancel, div_self hδ.1.ne'] at h
        refine h.congr' ?_
        filter_upwards [(hn.comp hu).eventually_gt_atTop 0] with j hj
        change (d (u j) - (1 - δ)) / δ = _
        have hj' : (n (u j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
        rw [hs']
        dsimp only [d]
        field_simp [hj', hδ.1.ne']
      have hh := hN.div hS one_ne_zero
      rw [zero_div] at hh
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hh.eventually (gt_mem_nhds hη), (hn.comp hu).eventually_gt_atTop 0,
        (hs.comp hu).eventually_gt_atTop 0] with j hj hjn hjs
      change ((n (u j) - K (u j) : ℕ) : ℝ) / n (u j) / (s (u j) / n (u j)) < η at hj
      rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hjn.ne')] at hj
      have he : {l : BinaryBridge (n (u j)) (K (u j)) | ∃ i : Fin (n (u j) + 1),
          η < |((K (u j) : ℝ) * i.val / n (u j) - position l.1 i) / s (u j)|} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro l ⟨i, hi⟩
        change 0 < s (u j) at hjs
        rw [abs_div, abs_of_pos hjs] at hi
        have hle := div_le_div_of_nonneg_right (mask_discrepancy_le_nonleaves (hKn _) l i) hjs.le
        exact (hi.trans_le hle).not_ge hj.le
      simp only [Function.comp_apply, P, he, measure_empty]
    · exact tendsto_mask_of_interior_fraction (hn.comp hu) (fun j => hKn (u j))
        ⟨(sub_pos.mpr hδ.2).trans_le hγ.1, lt_of_le_of_ne hγ.2 hγ'⟩
        hfrac (hs.comp hu) (hvan.comp hu) hη
  obtain ⟨j, hj⟩ := ((ENNReal.tendsto_nhds_zero.mp hPu) ε hε).exists
  exact (haBad (b j)).not_ge hj

end BiconditionedTreesMaps.LukaPositive
