module

public import BiconditionedTreesMaps.Proofs.CondensationPathStatistics
public import BiconditionedTreesMaps.Proofs.CondensationTransport
public import BiconditionedTreesMaps.Proofs.CondensationWindows
public import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! # Theorem 3.3 (iii) -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction BGW.StableTrees.Attraction.Norming
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.CondensationPath

open BiconditionedTreesMaps.Condensation

local instance condensationPathTheoremStepProbability (p : PMF ℕ) :
    IsProbabilityMeasure (stepIntegerMeasure p) := by
  unfold stepIntegerMeasure
  infer_instance

private lemma rowConverges_of_measureReal {A : ℕ → Type}
    (p : (n : ℕ) → PMF (A n)) (f : (n : ℕ) → A n → ℝ) (c : ℝ)
    (h : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n =>
        let _ : MeasurableSpace (A n) := ⊤
        (p n).toMeasure.real {a | δ < |f n a - c|}) atTop (𝓝 0)) :
    RowConvergesInProbability p f c := by
  intro δ hδ
  have hreal := h δ hδ
  have houter : ∀ n, (p n).toOuterMeasure {a | δ < |f n a - c|} ≠ ∞ := by
    intro n
    have hle : (p n).toOuterMeasure {a | δ < |f n a - c|} ≤ 1 := by
      have hp : (p n).toOuterMeasure {a | δ < |f n a - c|} ≤ (p n).toOuterMeasure Set.univ :=
        (p n).toOuterMeasure_mono (subset_univ _)
      have huniv : (p n).toOuterMeasure Set.univ = 1 :=
        (PMF.toOuterMeasure_apply_eq_one_iff (p n) Set.univ).2 (subset_univ _)
      exact hp.trans_eq huniv
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hto : Tendsto (fun n => ((p n).toOuterMeasure {a | δ < |f n a - c|}).toReal)
      atTop (𝓝 0) := by
    refine hreal.congr' ?_
    filter_upwards with n
    let : MeasurableSpace (A n) := ⊤
    change (p n).toMeasure.real {a | δ < |f n a - c|} =
      ((p n).toOuterMeasure {a | δ < |f n a - c|}).toReal
    rw [measureReal_def, (p n).toMeasure_apply_eq_toOuterMeasure_apply (MeasurableSet.of_discrete)]
  have hzero : Tendsto (fun n => ENNReal.ofReal (((p n).toOuterMeasure
      {a | δ < |f n a - c|}).toReal)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hto
  exact hzero.congr' (Eventually.of_forall fun n => ENNReal.ofReal_toReal (houter n))

private lemma nat_div_endpointDeviation_sq_finite
    (p : PMF ℕ) (x : ℕ → ℕ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hfin : FiniteSecondMoment p) (hr : StableNorming p α L r)
    (hdev : Tendsto (fun n => endpointDeviation p x n / r n) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) / endpointDeviation p x n ^ 2) atTop (𝓝 0) := by
  let ν := stepIntegerMeasure p
  let e := endpointDeviation p x
  have hrSpec := hr.2
  simp only [hfin, ↓reduceIte] at hrSpec
  have hvar : 0 < variance ν := by
    obtain ⟨n, hra, hn⟩ := ((hr.1.eventually_gt_atTop 0).and
      (eventually_gt_atTop (0 : ℕ))).exists
    rw [hrSpec n hn] at hra
    have hh := Real.sqrt_pos.mp hra
    by_contra! hn'
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn') (by norm_num))) hh
  have hinv : Tendsto (fun n => r n / e n) atTop (𝓝 0) :=
    hdev.inv_tendsto_atTop.congr fun n => inv_div (e n) (r n)
  have hprod := (hinv.pow 2).const_mul (2 / variance ν)
  have hprod' : Tendsto (fun n => (2 / variance ν) * (r n / e n) ^ 2) atTop (𝓝 0) := by
    simpa using hprod
  apply hprod'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hr.1.eventually_gt_atTop 0,
    (tendsto_endpointDeviation_atTop p x hr.1 hdev).eventually_gt_atTop 0]
    with n hn hrn he
  have heq : (n : ℝ) / e n ^ 2 = (2 / variance ν) * (r n / e n) ^ 2 := by
    rw [hrSpec n hn]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * variance ν / 2)]
    field_simp [hrn.ne', hvar.ne', he.ne']
  exact heq.symm

private lemma stepIntegerMeasure_natural (p : PMF ℕ) :
    stepIntegerMeasure p {z : ℤ | z < 0} = 0 := by
  rw [Condensation.stepIntegerMeasure_nat, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.of_discrete)]
  have hpre : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
    ext k
    simp
  rw [hpre, measure_empty]

private lemma stable_index_and_scale
    {w : ℕ → ℝ≥0} {x : ℕ → ℕ} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    {α β : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r)
    (htail : CondensationTail w ρ β) (hβ : β < 3)
    (hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop) :
    α = β - 1 ∧ Tendsto (fun n => endpointDeviation bd.law x n / norming (stepIntegerMeasure bd.law) (β - 1) n)
      atTop atTop := by
  let ν := stepIntegerMeasure bd.law
  obtain ⟨L', hreg⟩ := Condensation.boundary_isLocalRegVaryStepLaw bd htail
  obtain ⟨hα, hα2, hint, hm, hgf⟩ := hst.1
  have hθ : 1 < β - 1 ∧ β - 1 < 2 := by constructor <;> linarith [htail.1, hβ]
  have hstep : ν {z : ℤ | z < -1} = 0 := hreg.skipFree
  have hattθ := CanonicalAttraction.isStableAttracted_of_regVary_tail hstep hint hθ.1 hθ.2
    hreg.tail_isRegVaryAtTop
  have hfin : ¬ FiniteSecondMoment bd.law :=
    Condensation.not_integrable_sq_of_index_lt_two hreg hθ.2
  have hrSpec := hr.2
  simp only [hfin, ↓reduceIte] at hrSpec
  have hattα := hgf.isStableAttracted (stepIntegerMeasure_natural bd.law) hα
    (fun _ => hfin) hr.1 hrSpec
  have hindex : α = β - 1 := (stableIndex_eq ν hstep hint (θ := β - 1) (α := α)
    ⟨norming ν (β - 1), hattθ⟩ ⟨r, hattα⟩).symm
  have hattα' : IsStableAttracted ν (β - 1) (mean ν) r := by rwa [hindex] at hattα
  have hratio : Tendsto (fun n => norming ν (β - 1) n / r n) atTop (𝓝 1) :=
    Norming.norming_isEquivalent ν hstep hint hattα'
  exact ⟨hindex, tendsto_div_atTop_of_norming_ratio hr.1 hratio hdev⟩

private lemma absTail_eq_rightTail (p : PMF ℕ) (c : ℝ) :
    (stepIntegerMeasure p).real {z : ℤ | c < |(z : ℝ)|} =
      (stepIntegerMeasure p).real {z : ℤ | c < (z : ℝ)} := by
  rw [Condensation.stepIntegerMeasure_nat, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
    Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  congr 1
  congr 1
  ext k
  simp

private lemma rowConverges_residualSquares
    {w : ℕ → ℝ≥0} {x : ℕ → ℕ} (h : CompatibleBridges w x) {e : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, 0 < e n)
    (hR : ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
      (WeightedBridge.law w n (x n) (h n)).toMeasure.real
        {a | η * e n ^ 2 < residualBridgeSquares a}) atTop (𝓝 0)) :
    RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun n a => residualBridgeSquares a / positiveRowScale (e n ^ 2)) 0 := by
  apply rowConverges_of_measureReal
  intro δ hδ
  apply (hR δ hδ).congr'
  filter_upwards [he] with n hen
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  rw [measureReal_def, measureReal_def]
  congr 1
  congr 1
  ext a
  have hR0 : 0 ≤ residualBridgeSquares a := residualBridgeSquares_nonneg a
  simp only [Set.mem_ofPred_eq, sub_zero, positiveRowScale,
    ite_eq_left (sq_pos_of_pos hen), abs_of_nonneg (div_nonneg hR0 (sq_nonneg (e n)))]
  rw [lt_div_iff₀ (sq_pos_of_pos hen)]

private lemma rowConverges_maxsq_ratio
    {w : ℕ → ℝ≥0} {x : ℕ → ℕ} {h : CompatibleBridges w x} {e : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, 0 < e n)
    (hM : RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun n a => (bridgeMaximum a : ℝ) / positiveRowScale (e n)) 1)
    (hR : RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun n a => residualBridgeSquares a / positiveRowScale (e n ^ 2)) 0) :
    RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 := by
  intro δ hδ
  have h₁ := hM (1 / 4) (by norm_num)
  have h₂ := hR (δ / 8) (by positivity)
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  rw [ENNReal.tendsto_nhds_zero] at hsum ⊢
  intro ε hε
  have hbound := hsum ε hε
  filter_upwards [hbound, he] with n hn hen
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans hn)
  intro a ha
  by_cases hu : |(bridgeMaximum a : ℝ) / positiveRowScale (e n) - 1| < 1 / 2
  · by_cases hv : |residualBridgeSquares a / positiveRowScale (e n ^ 2)| < δ / 4
    · exfalso
      refine (not_lt_of_ge (show δ ≤
        |(bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a) - 1| from ha.le)) ?_
      let u := (bridgeMaximum a : ℝ) / e n
      let v := residualBridgeSquares a / e n ^ 2
      have hu' : |u - 1| < 1 / 2 := by simpa [u, positiveRowScale, hen] using hu
      have hv' : |v| < δ / 4 := by simpa [v, positiveRowScale, hen] using hv
      have hu0 : 0 < u := by
        have : 1 / 2 < u := by linarith [abs_lt.mp hu' |>.1]
        linarith
      have hv0 : 0 ≤ v :=
        div_nonneg (residualBridgeSquares_nonneg a) (sq_nonneg (e n))
      have hMreal : 0 < (bridgeMaximum a : ℝ) :=
        (div_pos_iff_of_pos_right hen).mp hu0
      have hR0 : 0 ≤ residualBridgeSquares a := residualBridgeSquares_nonneg a
      have hQ : 0 < bridgeSquares a := by
        rw [bridgeSquares_eq_max_sq_add_residual]
        have hM' : 0 < (bridgeMaximum a : ℝ) ^ 2 := sq_pos_of_pos hMreal
        nlinarith
      have hid : (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a) = u ^ 2 / (u ^ 2 + v) := by
        rw [positiveRowScale, ite_eq_left hQ]
        field_simp [hen.ne', hQ.ne']
        rw [bridgeSquares_eq_max_sq_add_residual]
        dsimp [u, v]
        ring
      have hden : 1 / 4 ≤ u ^ 2 + v := by
        have huSq : 1 / 4 < u ^ 2 := by nlinarith [abs_lt.mp hu' |>.1]
        nlinarith
      have hden0 : u ^ 2 + v ≠ 0 := by positivity
      have hdiv : |v / (u ^ 2 + v)| < δ := by
        have hbound : |v / (u ^ 2 + v)| ≤ 4 * |v| := by
          rw [abs_div, abs_of_pos (by nlinarith [hu0, hv0] : 0 < u ^ 2 + v)]
          calc
            |v| / (u ^ 2 + v) ≤ |v| / (1 / 4) :=
              div_le_div_of_nonneg_left (abs_nonneg v) (by norm_num) hden
            _ = 4 * |v| := by ring
        exact hbound.trans_lt (by nlinarith [hv'])
      calc
        |(bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a) - 1| =
            |v / (u ^ 2 + v)| := by
          rw [hid]
          field_simp [hden0]
          ring_nf
          simp
        _ < δ := hdiv
    · exact Or.inr (by
        change δ / 8 < |residualBridgeSquares a / positiveRowScale (e n ^ 2) - 0|
        simp only [sub_zero]
        linarith [le_of_not_gt hv])
  · exact Or.inl (by
      change 1 / 4 < |(bridgeMaximum a : ℝ) / positiveRowScale (e n) - 1|
      linarith [le_of_not_gt hu])

/-- Theorem 3.3 (iii), condensation for walks. -/
theorem theorem_3_3_iii_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop)
    (_htail : CondensationTail w ρ β)
    (_hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (variance (stepIntegerMeasure bd.law)) id
        (endpointDeviation bd.law x)) :
    BridgePathLimit w x h (endpointDeviation bd.law x) uniformJumpCenteredBridge ∧
    RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 ∧
    RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun n a => (bridgeMaximum a : ℝ) / positiveRowScale (endpointDeviation bd.law x n)) 1 := by
  have htv := proposition_3_6_proof w x h ρ bd α β L r _hspan _hst _hr _hdev _htail _hthreshold
  have he : ∀ᶠ n in atTop, 0 < endpointDeviation bd.law x n :=
    (tendsto_endpointDeviation_atTop bd.law x _hr.1 _hdev).eventually_gt_atTop 0
  by_cases hfin : FiniteSecondMoment bd.law
  · have hsmall := nat_div_endpointDeviation_sq_finite bd.law x hfin _hr _hdev
    have hres : ∀ η > 0, Tendsto (fun n => (centeredStepProduct bd.law (n - 1)).real
        {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * endpointDeviation bd.law x n <
          |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
        atTop (𝓝 0) := by
      intro η hη
      simpa only [centeredStepProduct_eq_pi] using
        tendsto_pi_maxPrefix_of_finiteVariance
        ((stepIntegerMeasure bd.law).map (fun z : ℤ => (z : ℝ) +
          (-mean (stepIntegerMeasure bd.law))))
        (integral_centeredLaw_mean_zero _ _hst.1.2.2.1)
        (memLp_centeredLaw_two _ _hst.1.2.2.1 hfin) hsmall he η hη
    have hpath := bridgePathLimit_of_tv_residual w x h ρ bd r _hr.1 _hdev htv hres
    have hM := rowConverges_bridgeMaximum_div_endpointDeviation he hpath
    have hRreal := tendsto_weightedBridge_residualSquares h bd he
      (fun δ hδ => tendsto_nat_mul_truncSecondMoment_div_sq_of_finite
        (stepIntegerMeasure bd.law) hfin hsmall δ hδ)
      (fun δ hδ => tendsto_nat_mul_absTail_of_finite
        (stepIntegerMeasure bd.law) hfin hsmall he δ hδ) htv
    have hR : RowConvergesInProbability
        (fun n => WeightedBridge.law w n (x n) (h n))
        (fun n a => residualBridgeSquares a /
          positiveRowScale (endpointDeviation bd.law x n ^ 2)) 0 :=
      rowConverges_residualSquares h he hRreal
    exact ⟨hpath, rowConverges_maxsq_ratio he hM hR, hM⟩
  · have hβ : β < 3 := by
      by_contra! hnot
      have hβ3 : 3 < β := lt_of_le_of_ne hnot (Ne.symm _htail.2.1)
      have hθ2 : 2 < β - 1 := by linarith
      obtain ⟨L', hreg'⟩ := Condensation.boundary_isLocalRegVaryStepLaw bd _htail
      have hpos := Condensation.nonnegative_moment_of_local hreg' (p := 2) (by norm_num) hθ2
      apply hfin
      unfold FiniteSecondMoment
      apply hpos.congr
      change ∀ᵐ k : ℤ ∂stepIntegerMeasure bd.law,
        (max (k : ℝ) 0) ^ (2 : ℝ) = (k : ℝ) ^ 2
      rw [ae_iff]
      apply measure_mono_null _ (stepIntegerMeasure_natural bd.law)
      intro k hk
      by_contra! hz
      have hk0 : 0 ≤ k := le_of_not_gt hz
      exact hk (by rw [max_eq_left (Int.cast_nonneg hk0), Real.rpow_two])
    obtain ⟨hindex, heScale⟩ := stable_index_and_scale bd _hst _hr _htail hβ _hdev
    obtain ⟨L', hreg⟩ := Condensation.boundary_isLocalRegVaryStepLaw bd _htail
    have hθ : 1 < β - 1 ∧ β - 1 < 2 := by constructor <;> linarith [_htail.1, hβ]
    have hres : ∀ η > 0, Tendsto (fun n => (centeredStepProduct bd.law (n - 1)).real
        {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * endpointDeviation bd.law x n <
          |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
        atTop (𝓝 0) := by
      intro η hη
      simpa only [centeredStepProduct_eq_pi] using
        tendsto_pi_maxPrefix_of_stableAttracted
        (stepIntegerMeasure bd.law)
        (by
          have hst' := _hst
          obtain ⟨hα, hα2, hint, hm, hgf⟩ := hst'.1
          have hrSpec := _hr.2
          simp only [hfin, ↓reduceIte] at hrSpec
          have hatt := hgf.isStableAttracted (stepIntegerMeasure_natural bd.law) hα
            (fun _ => hfin) _hr.1 hrSpec
          have hatt' : IsStableAttracted (stepIntegerMeasure bd.law) (β - 1)
              (mean (stepIntegerMeasure bd.law)) r := by rwa [hindex] at hatt
          exact Norming.locallimit_i _ hreg.skipFree hint ⟨r, hatt'⟩)
        heScale η hη
    have hpath := bridgePathLimit_of_tv_residual w x h ρ bd r _hr.1 _hdev htv hres
    have hM := rowConverges_bridgeMaximum_div_endpointDeviation he hpath
    have hRreal := tendsto_weightedBridge_residualSquares h bd he
      (fun δ hδ => tendsto_nat_mul_truncSecondMoment_div_sq_of_large
        (stepIntegerMeasure bd.law) hθ hreg.skipFree hreg.tail_isRegVaryAtTop heScale hδ)
      (fun δ hδ => by
        have hraw := tendsto_nat_mul_tail_of_large (stepIntegerMeasure bd.law) hθ
          hreg.skipFree hreg.tail_isRegVaryAtTop heScale hδ
        apply hraw.congr'
        filter_upwards [] with n
        exact congrArg (fun t : ℝ => (n : ℝ) * t)
          (absTail_eq_rightTail bd.law _).symm)
      htv
    have hR : RowConvergesInProbability
        (fun n => WeightedBridge.law w n (x n) (h n))
        (fun n a => residualBridgeSquares a /
          positiveRowScale (endpointDeviation bd.law x n ^ 2)) 0 :=
      rowConverges_residualSquares h he hRreal
    exact ⟨hpath, rowConverges_maxsq_ratio he hM hR, hM⟩

end BiconditionedTreesMaps.CondensationPath
