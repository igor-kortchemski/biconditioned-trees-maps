module

public import BiconditionedTreesMaps.Proofs.CondensationPathTransport
import BGW.LocallyFinite.NongenericAttachedForestAuxJump
import BGW.Skorokhod.OptionalGaps
import BGW.Probability.TotalVariation.Discrete
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Data.List.GetD

/-! # Maximum and square statistics for condensation -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.OneLargeJump
open BGW.StableTrees.Attraction
open BGW.Skorokhod
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.CondensationPath

local instance condensationPathStatisticsStepProbability (p : PMF ℕ) :
    IsProbabilityMeasure (stepIntegerMeasure p) := by
  unfold stepIntegerMeasure
  infer_instance

open BGW.LocallyFinite.NongenericAttachedForest

/-- Weak convergence to a Dirac law is convergence in probability for varying discrete rows. -/
theorem rowConvergesInProbability_of_tendsto_dirac
    {A : ℕ → Type} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSingletonClass (A n)]
    (p : (n : ℕ) → PMF (A n)) (f : (n : ℕ) → A n → ℝ) (c : ℝ)
    (h : Tendsto (fun n => (pmfProbability (A := ℝ) ((p n).map (f n)))) atTop
      (𝓝 (diracProba c))) :
    RowConvergesInProbability p f c := by
  intro δ hδ
  let K : Set ℝ := {y | δ ≤ |y - c|}
  have hK : IsClosed K := isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hzero : (diracProba c : Measure ℝ) K = 0 := by
    simp [K, diracProba, Measure.dirac_apply' _ hK.measurableSet, not_le_of_gt hδ]
  have hupper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hK
  rw [hzero] at hupper
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hsmall := eventually_lt_of_limsup_lt (hupper.trans_lt hε) (by isBoundedDefault)
  filter_upwards [hsmall] with n hn
  apply (show (p n).toOuterMeasure {a | δ < |f n a - c|} < ε from ?_).le
  let _ : MeasurableSpace (A n) := ⊤
  rw [← (p n).toMeasure_apply_eq_toOuterMeasure_apply (MeasurableSet.of_discrete)]
  have hn' : (p n).toMeasure.map (f n) K < ε := by
    change ((PMF.map (f n) (p n)).toMeasure) K < ε at hn
    rw [← PMF.toMeasure_map (p n) (f := f n) (by fun_prop)] at hn
    exact hn
  rw [Measure.map_apply (Measurable.of_discrete) hK.measurableSet] at hn'
  apply (measure_mono ?_).trans_lt hn'
  intro a ha
  change δ < |f n a - c| at ha
  exact ha.le

private lemma leftLim_oneJumpPath (j v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Function.leftLim (oneJumpPath j v) ⟨v, hv⟩ =
      if 0 < v then 0 else j := by
  by_cases hv0 : 0 < v
  · simp only [hv0, ↓reduceIte]
    let t : Set.Icc (0 : ℝ) 1 := ⟨v, hv⟩
    let _ : (𝓝[<] t).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨(0 : Set.Icc (0 : ℝ) 1), hv0⟩
    apply leftLim_eq_of_tendsto
    have hev : ∀ᶠ s : Set.Icc (0 : ℝ) 1 in 𝓝[<] t, oneJumpPath j v s = 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      dsimp [t] at hs
      simp [oneJumpPath_apply, not_le_of_gt hs]
    exact tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)
  · simp only [hv0, ↓reduceIte]
    have hv' : v = 0 := le_antisymm (not_lt.mp hv0) hv.1
    subst v
    have hbot : IsBot (⟨0, hv⟩ : Set.Icc (0 : ℝ) 1) := by
      intro s
      exact s.2.1
    rw [leftLim_eq_of_isBot hbot]
    simp

private lemma leftLim_oneJumpPath_eq_zero_or_eq (j v : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    Function.leftLim (oneJumpPath j v) t = 0 ∨ Function.leftLim (oneJumpPath j v) t = j := by
  by_cases ht0 : t = 0
  · subst t
    have hbot : IsBot (0 : Set.Icc (0 : ℝ) 1) := by
      intro s
      exact s.2.1
    rw [leftLim_eq_of_isBot hbot]
    simp only [oneJumpPath_apply]
    split_ifs <;> simp
  · let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr ht0⟩
    by_cases hvt : v < (t : ℝ)
    · right
      apply leftLim_eq_of_tendsto
      have hev : ∀ᶠ s : Set.Icc (0 : ℝ) 1 in 𝓝[<] t, oneJumpPath j v s = j := by
        filter_upwards [((continuous_subtype_val.continuousAt :
          Tendsto (fun s : Set.Icc (0 : ℝ) 1 => (s : ℝ)) (𝓝 t) (𝓝 (t : ℝ))).eventually
          (show Set.Ioi v ∈ 𝓝 (t : ℝ) from Ioi_mem_nhds hvt)).filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with s hsv hs
        simp [oneJumpPath_apply, hsv.le]
      exact tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)
    · by_cases htv : (t : ℝ) < v
      · left
        apply leftLim_eq_of_tendsto
        have hev : ∀ᶠ s : Set.Icc (0 : ℝ) 1 in 𝓝[<] t, oneJumpPath j v s = 0 := by
          filter_upwards [((continuous_subtype_val.continuousAt :
            Tendsto (fun s : Set.Icc (0 : ℝ) 1 => (s : ℝ)) (𝓝 t) (𝓝 (t : ℝ))).eventually
            (show Set.Iio v ∈ 𝓝 (t : ℝ) from Iio_mem_nhds htv)).filter_mono nhdsWithin_le_nhds,
            self_mem_nhdsWithin] with s hsv hs
          simp [oneJumpPath_apply, not_le_of_gt hsv]
        exact tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)
      · have heq : (t : ℝ) = v := le_antisymm (not_lt.mp hvt) (not_lt.mp htv)
        subst v
        rw [leftLim_oneJumpPath j (t : ℝ) t.2]
        split_ifs <;> simp

private lemma maxJump_oneJumpPath (j v : ℝ) (hj : 0 ≤ j) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hv0 : 0 < v) :
    maxJump (oneJumpPath j v) = j := by
  by_cases hj0 : j = 0
  · subst j
    apply le_antisymm
    · rw [maxJump_le_iff zero_le_one hj]
      intro t
      rcases leftLim_oneJumpPath_eq_zero_or_eq 0 v t with hl | hl <;>
        by_cases hvt : v ≤ (t : ℝ) <;> simp [oneJumpPath_apply, hvt, hl]
    · exact Real.iSup_nonneg fun t => le_max_right _ _
  apply le_antisymm
  · rw [maxJump_le_iff zero_le_one hj]
    intro t
    rcases leftLim_oneJumpPath_eq_zero_or_eq j v t with hl | hl <;>
      by_cases hvt : v ≤ (t : ℝ) <;> simp [oneJumpPath_apply, hvt, hl, hj]
  · have hval : (oneJumpPath j v) ⟨v, hv⟩ - Function.leftLim (oneJumpPath j v) ⟨v, hv⟩ = j := by
      rw [oneJumpPath_apply, leftLim_oneJumpPath j v hv]
      simp [hv0]
    calc
      j = (oneJumpPath j v) ⟨v, hv⟩ - Function.leftLim (oneJumpPath j v) ⟨v, hv⟩ := hval.symm
      _ ≤ max ((oneJumpPath j v) ⟨v, hv⟩ -
        Function.leftLim (oneJumpPath j v) ⟨v, hv⟩) 0 := le_max_left _ _
      _ ≤ maxJump (oneJumpPath j v) := le_ciSup (bddAbove_maxJump _) _

/-- The maximum jump of the uniform centered one-jump bridge is deterministic. -/
theorem map_maxJump_uniformJumpCenteredBridge :
    uniformJumpCenteredBridge.map maxJump = diracProba 1 := by
  unfold uniformJumpCenteredBridge
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map
    lipschitzWith_two_maxJump.continuous.measurable (measurable_driftPath 1)]
  have hcomp : maxJump ∘ driftPath 1 = maxJump := by
    funext f
    exact maxJump_driftPath 1 f
  rw [hcomp]
  rw [oneJumpBridgeLaw_toMeasure, Measure.map_map (g := maxJump)
    (f := fun v : unitInterval => oneJumpPath 1 v)
    lipschitzWith_two_maxJump.continuous.measurable
      ((measurable_oneJumpPath 1).comp continuous_subtype_val.measurable)]
  have hae : (maxJump ∘ fun v : unitInterval => oneJumpPath 1 v) =ᵐ[volume] fun _ => 1 := by
    filter_upwards [show ∀ᵐ v : unitInterval, v ≠ 0 by simp [ae_iff, measure_singleton]] with v hv
    have hv' : (v : ℝ) ≠ 0 := by
      intro h
      apply hv
      exact Subtype.ext h
    exact maxJump_oneJumpPath 1 v zero_le_one v.2 (lt_of_le_of_ne v.2.1 (Ne.symm hv'))
  rw [Measure.map_congr hae, Measure.map_const]
  simp
  rfl

/-- The largest positive jump of a weighted moving bridge is its largest raw increment. -/
private lemma natCast_finsetSup_le {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, (f i : ℝ) ≤ r) : ((s.sup f : ℕ) : ℝ) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr]
  | @insert i s hi ih =>
      rw [Finset.sup_insert, Nat.cast_max]
      exact max_le (hf i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem maxJump_movingWalkPath {n x : ℕ} (a : WeightedBridge.Bridge n x)
    (hn : n ≠ 0) {B : ℝ} (hB : 0 < B) :
    maxJump (movingWalkPath x B n (extendIncrements a.val)) = (bridgeMaximum a : ℝ) / B := by
  apply le_antisymm
  · unfold movingWalkPath
    rw [maxJump_driftPath]
    apply (realStepPath_jump_le_iff zero_le_one
      (div_nonneg (Nat.cast_nonneg _) hB.le) hB (Nat.pos_of_ne_zero hn) _).2
    intro j hj
    rw [div_mul_cancel₀ _ hB.ne']
    have hj' : j < n := by simpa using hj
    simp only [extendIncrements, dite_eq_left hj']
    exact_mod_cast Finset.le_sup (f := a.val) (Finset.mem_univ (⟨j, hj'⟩ : Fin n))
  · apply le_of_not_gt
    intro hlt
    let u := (maxJump (movingWalkPath x B n (extendIncrements a.val)) +
      (bridgeMaximum a : ℝ) / B) / 2
    have hmu : maxJump (movingWalkPath x B n (extendIncrements a.val)) ≤ u := by
      dsimp [u]
      linarith
    have huM : u < (bridgeMaximum a : ℝ) / B := by
      dsimp [u]
      linarith
    have hu0 : 0 ≤ u := by
      have hnonneg : 0 ≤ maxJump (movingWalkPath x B n (extendIncrements a.val)) :=
        Real.iSup_nonneg fun _ => le_max_right _ _
      have hM : 0 ≤ (bridgeMaximum a : ℝ) / B := div_nonneg (Nat.cast_nonneg _) hB.le
      dsimp [u]
      linarith
    unfold movingWalkPath at hmu
    rw [maxJump_driftPath, realStepPath_jump_le_iff zero_le_one hu0 hB (Nat.pos_of_ne_zero hn)] at hmu
    have hMle : (bridgeMaximum a : ℝ) ≤ u * B := by
      apply natCast_finsetSup_le _ _ (mul_nonneg hu0 hB.le)
      intro i hi
      have hiN : i < ⌊(n : ℝ) * 1⌋₊ := by simp
      have hh := hmu i hiN
      change ((extendIncrements a.val i : ℕ) : ℝ) ≤ u * B at hh
      rw [extendIncrements, dite_eq_left (by simp)] at hh
      exact hh
    have hle : (bridgeMaximum a : ℝ) / B ≤ u := (div_le_iff₀ hB).2 hMle
    exact (not_le_of_gt huM) hle

/-- The path limit implies concentration of the maximum increment at the endpoint scale. -/
theorem rowConverges_bridgeMaximum_div_endpointDeviation
    {w : ℕ → ℝ≥0} {x : ℕ → ℕ} {h : CompatibleBridges w x}
    {e : ℕ → ℝ} (he : ∀ᶠ n in atTop, 0 < e n)
    (hpath : BridgePathLimit w x h e uniformJumpCenteredBridge) :
    RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun n a => (bridgeMaximum a : ℝ) / positiveRowScale (e n)) 1 := by
  let _ : ∀ n, MeasurableSpace (WeightedBridge.Bridge n (x n)) := fun _ => ⊤
  let _ : ∀ n, MeasurableSingletonClass (WeightedBridge.Bridge n (x n)) := fun _ => inferInstance
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpath.2
    lipschitzWith_two_maxJump.continuous
  rw [map_maxJump_uniformJumpCenteredBridge] at hm
  apply rowConvergesInProbability_of_tendsto_dirac _ _ _
  apply hm.congr'
  filter_upwards [hpath.1, he, eventually_gt_atTop (0 : ℕ)] with n hn he' hn0
  apply Subtype.ext
  change (weightedMovingBridgeLaw w x (fun j => positiveRowScale (e j)) n (h n) :
    Measure (D 1 ℝ)).map maxJump = _
  unfold weightedMovingBridgeLaw pmfProbability
  change ((WeightedBridge.law w n (x n) (h n)).toMeasure.map
    (fun p => movingWalkPath (x n) (positiveRowScale (e n)) n (extendIncrements p.val))).map maxJump =
    (PMF.map (fun a => (bridgeMaximum a : ℝ) / positiveRowScale (e n))
      (WeightedBridge.law w n (x n) (h n))).toMeasure
  rw [Measure.map_map
    lipschitzWith_two_maxJump.continuous.measurable (measurable_of_countable _)]
  rw [← PMF.toMeasure_map (WeightedBridge.law w n (x n) (h n))
    (f := fun a => (bridgeMaximum a : ℝ) / positiveRowScale (e n)) (by fun_prop)]
  have hfun : (maxJump ∘ fun p : WeightedBridge.Bridge n (x n) =>
      movingWalkPath (x n) (positiveRowScale (e n)) n (extendIncrements p.val)) =
      (fun a => (bridgeMaximum a : ℝ) / positiveRowScale (e n)) := by
    funext a
    exact maxJump_movingWalkPath a hn0.ne' (by simp [positiveRowScale, he'])
  rw [hfun]

/-- The raw square sum after erasing the first largest increment. -/
noncomputable def residualBridgeSquares {n x : ℕ} (a : WeightedBridge.Bridge n x) : ℝ :=
  ((BGW.Probability.WordStatistics.deleteMaxCounts (List.ofFn a.val)).map
    (fun d : ℕ => (d : ℝ) ^ 2)).sum

theorem residualBridgeSquares_nonneg {n x : ℕ} (a : WeightedBridge.Bridge n x) :
    0 ≤ residualBridgeSquares a := by
  unfold residualBridgeSquares
  apply List.sum_nonneg
  intro y hy
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
  exact sq_nonneg _

theorem bridgeSquares_eq_max_sq_add_residual {n x : ℕ}
    (a : WeightedBridge.Bridge n x) :
    bridgeSquares a = (bridgeMaximum a : ℝ) ^ 2 + residualBridgeSquares a := by
  cases n with
  | zero => simp [bridgeSquares, bridgeMaximum, residualBridgeSquares,
      BGW.Probability.WordStatistics.deleteMaxCounts,
      BGW.Probability.WordStatistics.listMaxDegree]
  | succ n =>
      let ds := List.ofFn a.val
      have hne : ds ≠ [] := by simp [ds]
      have hp := (BGW.Probability.WordStatistics.listMaxDegree_mem hne)
      have hperm := (List.perm_cons_erase hp).map (fun d : ℕ => (d : ℝ) ^ 2)
      have hs := hperm.sum_eq
      have hmax : bridgeMaximum a = BGW.Probability.WordStatistics.listMaxDegree ds := by
        change (Finset.univ.sup a.val : ℕ) = ds.toFinset.sup id
        rw [← Fin.univ_image_def, Finset.sup_image]
        rfl
      rw [hmax]
      rw [bridgeSquares, residualBridgeSquares, ← List.sum_ofFn]
      simpa only [BGW.Probability.WordStatistics.deleteMaxCounts, ds, List.map_ofFn,
        Function.comp_def, List.map_cons, List.sum_cons] using hs

private lemma deleted_rawSquares_eq_residual {n x : ℕ} (a : WeightedBridge.Bridge n x)
    (m : ℝ) (hn : n ≠ 0) :
    (let residual := BGW.Probability.WordStatistics.deleteMaxCounts (List.ofFn a.val)
      ∑ i : Fin (n - 1),
        (have hi : (i : ℕ) < residual.length := by
          rw [BGW.Probability.WordStatistics.length_deleteMaxCounts (by simp [hn]), List.length_ofFn]
          exact i.isLt
        ((residual[i.val] : ℝ) - m + m) ^ 2)) = residualBridgeSquares a := by
  let residual := BGW.Probability.WordStatistics.deleteMaxCounts (List.ofFn a.val)
  have hlen : residual.length = n - 1 := by
    dsimp [residual]
    rw [BGW.Probability.WordStatistics.length_deleteMaxCounts (by simp [hn]), List.length_ofFn]
  have hofn : (List.ofFn fun i : Fin (n - 1) => (residual.getD i 0 : ℝ)) =
      residual.map (fun d : ℕ => (d : ℝ)) := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk₁ hk₂
    have hk : k < residual.length := by simpa using hk₂
    simp only [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem _ _ hk]
  unfold residualBridgeSquares
  rw [show (fun d : ℕ => (d : ℝ) ^ 2) =
    (fun d : ℝ => d ^ 2) ∘ (fun d : ℕ => (d : ℝ)) from rfl]
  rw [← List.map_map, ← hofn, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) < residual.length := by rw [hlen]; exact i.isLt
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ hi]
  ring

private lemma measureReal_le_add_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : Set Ω) (hA : MeasurableSet A) :
    P.real A ≤ Q.real A + tvDist P Q := by
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (Set.subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  linarith [le_abs_self (P.real A - Q.real A)]

lemma centeredStepProduct_eq_pi (p : PMF ℕ) (n : ℕ) :
    centeredStepProduct p n = Measure.pi fun _ : Fin n =>
      (stepIntegerMeasure p).map (fun z : ℤ => (z : ℝ) + (-mean (stepIntegerMeasure p))) := by
  unfold centeredStepProduct
  congr 1
  funext i
  change (PMF.map (fun k : ℝ => k - mean (stepIntegerMeasure p))
    (p.map (fun k : ℕ => (k : ℝ)))).toMeasure = _
  rw [PMF.map_comp]
  change ((p.map (fun k : ℕ => (k : ℝ) - mean (stepIntegerMeasure p))).toMeasure) = _
  rw [← PMF.toMeasure_map p (f := fun k : ℕ => (k : ℝ) - mean (stepIntegerMeasure p))
    (by fun_prop)]
  dsimp [stepIntegerMeasure]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1

/-- Residual raw squares concentrate at zero at scale `e²` under the deleted bridge law. -/
theorem tendsto_deletedBridge_residualSquares
    {w : ℕ → ℝ≥0} {x : ℕ → ℕ} (h : CompatibleBridges w x)
    {ρ : ℝ≥0} (bd : BoundaryStep w ρ) {e : ℕ → ℝ}
    (he : ∀ᶠ n : ℕ in atTop, 0 < e n)
    (hmoment : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => (n : ℝ) * truncSecondMoment (stepIntegerMeasure bd.law) (δ * e n) / e n ^ 2)
      atTop (𝓝 0))
    (htail : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => (n : ℝ) * (stepIntegerMeasure bd.law).real
        {z : ℤ | δ * e n < |(z : ℝ)|}) atTop (𝓝 0))
    (htv : Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n).real
      {y | η * e n ^ 2 < ∑ i, (y i + mean (stepIntegerMeasure bd.law)) ^ 2}) atTop (𝓝 0) := by
  have hprod := tendsto_pi_rawSquares_div_sq (stepIntegerMeasure bd.law) he hmoment htail η hη
  have hsum := hprod.add htv
  rw [add_zero] at hsum
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
  have hset : MeasurableSet {y : Fin (n - 1) → ℝ |
      η * e n ^ 2 < ∑ i, (y i + mean (stepIntegerMeasure bd.law)) ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  let _ : IsFiniteMeasure (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n) := by
    unfold deletedBridgeLaw
    infer_instance
  let _ : IsFiniteMeasure (centeredStepProduct bd.law (n - 1)) := by
    unfold centeredStepProduct
    infer_instance
  simpa only [centeredStepProduct_eq_pi] using
    measureReal_le_add_tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1)) _ hset

/-- The same residual-square concentration under the original weighted bridge law. -/
theorem tendsto_weightedBridge_residualSquares
    {w : ℕ → ℝ≥0} {x : ℕ → ℕ} (h : CompatibleBridges w x)
    {ρ : ℝ≥0} (bd : BoundaryStep w ρ) {e : ℕ → ℝ}
    (he : ∀ᶠ n : ℕ in atTop, 0 < e n)
    (hmoment : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => (n : ℝ) * truncSecondMoment (stepIntegerMeasure bd.law) (δ * e n) / e n ^ 2)
      atTop (𝓝 0))
    (htail : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => (n : ℝ) * (stepIntegerMeasure bd.law).real
        {z : ℤ | δ * e n < |(z : ℝ)|}) atTop (𝓝 0))
    (htv : Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n =>
      let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
      (WeightedBridge.law w n (x n) (h n)).toMeasure.real
        {a | η * e n ^ 2 < residualBridgeSquares a}) atTop (𝓝 0) := by
  have hd := tendsto_deletedBridge_residualSquares h bd he hmoment htail htv η hη
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  let _ : IsFiniteMeasure (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n) := by
    unfold deletedBridgeLaw
    infer_instance
  unfold deletedBridgeLaw
  rw [measureReal_def]
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
    (measurableSet_lt measurable_const (by fun_prop))]
  congr 1
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [deleted_rawSquares_eq_residual (m := mean (stepIntegerMeasure bd.law)) _ hn.ne']

end BiconditionedTreesMaps.CondensationPath
