module

public import BiconditionedTreesMaps.Proofs.CondensationPathLimit
import BGW.MetricMeasure.WeakPerturbation
import BGW.Probability.OneLargeJump.RandomJumpBridge
import BiconditionedTreesMaps.Proofs.CondensationRotation
import BGW.Skorokhod.ProductPaths
import BGW.Skorokhod.Postcomp
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # Transport from the conditioned product law to the weighted bridge -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.OneLargeJump BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGW.Skorokhod
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.CondensationPath

local instance condensationPathStepProbability (p : PMF ℕ) :
    IsProbabilityMeasure (stepIntegerMeasure p) := by
  unfold stepIntegerMeasure
  infer_instance

private noncomputable def conditionedLaw (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (x : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure (Fin n → ℝ) :=
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ => ρ
  let E : Set (Fin n → ℝ) := {y | ∑ i, y i ∈ Ioc (x n) (x n + 1)}
  if h : P E = 0 then diracProba 0 else
    ⟨ProbabilityTheory.cond P E, ProbabilityTheory.cond_isProbabilityMeasure h⟩

private lemma conditionedLaw_toMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (x : ℕ → ℝ) (n : ℕ)
    (h : (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Ioc (x n) (x n + 1)} ≠ 0) :
    (conditionedLaw ρ x n : Measure (Fin n → ℝ)) =
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
        {y | ∑ i, y i ∈ Ioc (x n) (x n + 1)} := by
  simp only [conditionedLaw, h, ↓reduceDIte]
  rfl

private lemma eventually_window_ne_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {x : ℕ → ℝ}
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n => ρ)
      {y | ∑ i, y i ∈ Ioc (x n) (x n + 1)} ≠ 0 := by
  have hlt := (tendsto_order.1 htv).2 1 zero_lt_one
  filter_upwards [hlt] with n hn hzero
  have hc : ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
      {y | ∑ i, y i ∈ Ioc (x n) (x n + 1)} = 0 := by
    rw [ProbabilityTheory.cond_eq_zero]
    exact Or.inr hzero
  rw [hc, Measure.map_zero, tvDist_zero_left, probReal_univ] at hn
  exact (lt_irrefl 1 hn)

private lemma eventually_conditionedLaw_toMeasure
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {x : ℕ → ℝ}
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (conditionedLaw ρ x n : Measure (Fin n → ℝ)) =
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
        {y | ∑ i, y i ∈ Ioc (x n) (x n + 1)} := by
  filter_upwards [eventually_window_ne_zero ρ htv] with n hn
  exact conditionedLaw_toMeasure ρ x n hn

private lemma tendsto_conditionedLaw_finStepPath
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {x b : ℕ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hb : Tendsto b atTop atTop)
    (hx : Tendsto (fun n => x n / b n) atTop (𝓝 κ))
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0))
    (hres : ∀ η > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
        {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * b n <
          |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
        atTop (𝓝 0)) :
    Tendsto (fun n => (conditionedLaw ρ x n).map (finStepPath n (b n))) atTop
      (𝓝 (oneJumpBridgeLaw κ)) := by
  have hgeneric := tendsto_cond_finStepPath ρ hκ hb hx htv hres
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  apply (hgeneric f).congr'
  filter_upwards [eventually_conditionedLaw_toMeasure ρ htv] with n hn
  rw [ProbabilityMeasure.toMeasure_map, hn]

private theorem continuous_driftPath' (c : ℝ) : Continuous (driftPath c) := by
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t => c * (t : ℝ), by fun_prop⟩
  let φ : C(ℝ × ℝ, ℝ) := ⟨fun p => p.1 - p.2, continuous_fst.sub continuous_snd⟩
  have hc := (D.continuous_postcomp φ).comp
    ((continuous_prodWithCont (T := 1) (E := ℝ) (F := ℝ)).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : D 1 ℝ => g))))
  apply hc.congr
  intro x
  apply BGW.Skorokhod.ext
  intro t
  rfl

private lemma dist_drift_finStepPath_le (m B x : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hB : 0 < B) (hx : x = B + (n : ℝ) * m) (c : Fin n → ℝ) :
    dist (driftPath (x / B) (finStepPath n B (fun i => c i + m)))
      (driftPath 1 (finStepPath n B c)) ≤ |m| / B := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  apply (dist_le_iSup_dist _ _).trans
  refine ciSup_le fun t => ?_
  let k := ⌊(n : ℝ) * (t : ℝ)⌋₊
  let S := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)
  have hmnR : (k : ℝ) ≤ n := by
    calc
      (k : ℝ) ≤ (n : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hnR.le t.2.1)
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left t.2.2 hnR.le
      _ = n := mul_one _
  have hmn : k ≤ n := by exact_mod_cast hmnR
  have hcard : S.card = k := by
    rw [show S.card = min n k by simpa [S] using
      (Fin.card_filter_val_lt (n := n) (m := k))]
    exact min_eq_right hmn
  have hsum : (∑ i ∈ S, (c i + m)) = (∑ i ∈ S, c i) + S.card * m := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hk_low : (k : ℝ) ≤ (n : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hnR.le t.2.1)
  have hk_up : (n : ℝ) * (t : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs : |(k : ℝ) - (n : ℝ) * (t : ℝ)| ≤ 1 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have herror : |m * ((k : ℝ) - (n : ℝ) * (t : ℝ)) / B| ≤ |m| / B := by
    rw [abs_div, abs_of_pos hB, abs_mul]
    calc
      |m| * |(k : ℝ) - (n : ℝ) * (t : ℝ)| / B ≤ |m| * 1 / B :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (abs_nonneg m)) hB.le
      _ = |m| / B := by ring
  rw [show driftPath (x / B) (finStepPath n B (fun i => c i + m)) t =
      (∑ i ∈ S, (c i + m)) / B - (x / B) * (t : ℝ) by
    change (finStepPath n B (fun i => c i + m)) t - (x / B) * (t : ℝ) = _
    rw [finStepPath_apply]
    ]
  rw [show driftPath 1 (finStepPath n B c) t = (∑ i ∈ S, c i) / B - (t : ℝ) by
    change (finStepPath n B c) t - 1 * (t : ℝ) = _
    rw [finStepPath_apply]
    simp
    apply congrArg (fun z : ℝ => z / B)
    apply Finset.sum_congr rfl
    intro i hi
    rfl]
  rw [Real.dist_eq, hsum, hcard, hx]
  convert herror using 1
  field_simp [hB.ne']
  ring_nf

/-- The total-variation and residual inputs give the endpoint-centered weighted path limit. -/
theorem bridgePathLimit_of_tv_residual (w : ℕ → ℝ≥0) (x : ℕ → ℕ)
    (h : CompatibleBridges w x) (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop)
    (hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop)
    (htv : Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0))
    (hres : ∀ η > 0, Tendsto (fun n : ℕ => (centeredStepProduct bd.law (n - 1)).real
      {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * endpointDeviation bd.law x n <
        |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
      atTop (𝓝 0)) :
    BridgePathLimit w x h (endpointDeviation bd.law x) uniformJumpCenteredBridge := by
  let ν := stepIntegerMeasure bd.law
  let m := mean ν
  let e := endpointDeviation bd.law x
  let Q : Measure ℝ := ν.map (fun z : ℤ => (z : ℝ) + (-m))
  let _ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (ν.map _))
  have heTop : Tendsto e atTop atTop := tendsto_endpointDeviation_atTop bd.law x hr hdev
  have hepos : ∀ᶠ n in atTop, 0 < e n := heTop.eventually_gt_atTop 0
  have htv' : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
      (Measure.pi fun _ : Fin n => Q) {y | ∑ i, y i ∈ Ioc (e n - 1) (e n - 1 + 1)}).map
      (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => Q)) atTop (𝓝 0) := by
    apply htv.congr'
    filter_upwards [] with n
    rw [Condensation.deletedBridge_tv_eq w x h ρ bd n]
    simp only [Q, e, ν, m, sub_add_cancel]
  have hx : Tendsto (fun n => (e n - 1) / e n) atTop (𝓝 1) := by
    have hi := tendsto_inv_atTop_zero.comp heTop
    have hh : Tendsto (fun n : ℕ => 1 - (e n)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hi
    simp only [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hepos] with n hn
    field_simp
  have hres' : ∀ η > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => Q).real
      {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * e n <
        |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
      atTop (𝓝 0) := by
    intro η hη
    have hQ : ∀ n : ℕ, centeredStepProduct bd.law (n - 1) =
        Measure.pi fun _ : Fin (n - 1) => Q := by
      intro n
      unfold centeredStepProduct
      congr 1
      funext i
      change (PMF.map (fun k : ℝ => k - mean (stepIntegerMeasure bd.law))
        (bd.law.map (fun k : ℕ => (k : ℝ)))).toMeasure = Q
      rw [PMF.map_comp]
      change ((bd.law.map (fun k : ℕ => (k : ℝ) - mean (stepIntegerMeasure bd.law))).toMeasure) = Q
      rw [← PMF.toMeasure_map bd.law (f := fun k : ℕ => (k : ℝ) - m) (by fun_prop)]
      dsimp [Q, ν, m, stepIntegerMeasure]
      rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      congr 1
    apply (hres η hη).congr'
    filter_upwards [] with n
    rw [hQ n]
  have hbase := tendsto_conditionedLaw_finStepPath Q zero_lt_one heTop hx htv' hres'
  let P : (n : ℕ) → ProbabilityMeasure (Fin n → ℝ) := fun n => conditionedLaw Q (fun j => e j - 1) n
  let B : ℕ → ℝ := fun n => positiveRowScale (e n)
  let F : (n : ℕ) → (Fin n → ℝ) → D 1 ℝ := fun n c =>
    driftPath ((x n : ℝ) / B n) (finStepPath n (B n) (fun i => c i + m))
  let G : (n : ℕ) → (Fin n → ℝ) → D 1 ℝ := fun n c =>
    driftPath 1 (finStepPath n (B n) c)
  have hF : ∀ n, Measurable (F n) := by
    intro n
    exact (measurable_driftPath _).comp ((measurable_finStepPath _ _).comp (by fun_prop))
  have hG : ∀ n, Measurable (G n) := by
    intro n
    exact (measurable_driftPath _).comp (measurable_finStepPath _ _)
  have hGlim : Tendsto (fun n => (P n).map (G n)) atTop
      (𝓝 ((oneJumpBridgeLaw 1).map (driftPath 1))) := by
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hbase
      (continuous_driftPath' 1)
    apply hm.congr'
    filter_upwards [hepos] with n he
    apply Subtype.ext
    change (((P n : Measure (Fin n → ℝ)).map (finStepPath n (e n))).map (driftPath 1)) =
      (P n : Measure (Fin n → ℝ)).map (G n)
    rw [Measure.map_map (measurable_driftPath 1) (measurable_finStepPath _ _)]
    simp only [G, B, positiveRowScale, he, ↓reduceIte]
    congr 1
  have herr : ∀ ε > 0, Tendsto (fun n =>
      (P n : Measure (Fin n → ℝ)).real {c | ε < dist (F n c) (G n c)}) atTop (𝓝 0) := by
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => |m| / B n) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      exact heTop.congr' (hepos.mono fun n hn => by simp [B, positiveRowScale, hn])
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_order.1 hlim).2 ε hε, hepos, eventually_gt_atTop (0 : ℕ)]
      with n hn he hn0
    have hempty : {c : Fin n → ℝ | ε < dist (F n c) (G n c)} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      apply not_lt_of_ge
      apply (dist_drift_finStepPath_le m (B n) (x n) hn0.ne' (by simp [B, positiveRowScale, he])
        (by
          rw [show B n = e n by simp [B, positiveRowScale, he]]
          dsimp [e, m, ν, endpointDeviation]
          ring) c).trans
      exact hn.le
    simp [hempty]
  have hweak := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hF hG herr hGlim
  refine ⟨hepos, ?_⟩
  apply hweak.congr'
  filter_upwards [eventually_conditionedLaw_toMeasure Q htv', hepos] with n hn he
  have hpos : 0 < WeightedBridge.normalizer (stepWeights bd.law) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one bd.radius_pos
      bd.mass_ne_zero bd.mass_ne_top n (x n)).2 (h n)
  have hlaw : WeightedBridge.law w n (x n) (h n) =
      WeightedBridge.law (stepWeights bd.law) n (x n) hpos := by
    symm
    simpa [BoundaryStep.law, normalizedTiltAt] using
      (weightedLaw_normalizedTilt w zero_lt_one bd.radius_pos bd.mass_ne_zero bd.mass_ne_top
        n (x n) (h n))
  have hcenter : Measurable (Condensation.centeredCountVector (1 - m) (n := n)) :=
    Condensation.measurable_centeredCountVector _ _
  have hcond : (Measure.pi fun _ : Fin n => Q)[|
      {y : Fin n → ℝ | ∑ i, y i ∈ Ioc (e n - 1) (e n - 1 + 1)}] =
      ((Measure.pi fun _ : Fin n => bd.law.toMeasure)[|
        {ω : Fin n → ℕ | ∑ i, ω i = x n}]).map
        (Condensation.centeredCountVector (1 - m)) := by
    have hB : MeasurableSet {y : Fin n → ℝ | ∑ i, y i ∈ Ioc (e n - 1) (e n - 1 + 1)} :=
      measurableSet_Ioc.preimage (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
    have hpre : Condensation.centeredCountVector (1 - m) ⁻¹'
        {y : Fin n → ℝ | ∑ i, y i ∈ Ioc (e n - 1) (e n - 1 + 1)} =
        {ω : Fin n → ℕ | ∑ i, ω i = x n} := by
      convert Condensation.centeredCountVector_preimage_window (γ := 1 - m) (n := n)
        (x := x n) using 1
      dsimp [e, m, ν, endpointDeviation]
      ring
    rw [← hpre, ← Condensation.cond_map_preimage (Measure.pi fun _ : Fin n => bd.law.toMeasure)
      (Condensation.centeredCountVector (1 - m)) hcenter _ hB]
    have hpi : (Measure.pi fun _ : Fin n => bd.law.toMeasure).map
        (Condensation.centeredCountVector (1 - m)) = Measure.pi fun _ : Fin n => Q := by
      change (Measure.pi fun _ : Fin n => bd.law.toMeasure).map
        (fun z i => (z i : ℝ) - 1 + (1 - m)) = _
      rw [Measure.pi_map_pi (μ := fun _ : Fin n => bd.law.toMeasure)
        (f := fun _ : Fin n => fun z : ℕ => (z : ℝ) - 1 + (1 - m))
        (fun _ => (measurable_of_countable _).aemeasurable)]
      apply congrArg (fun μ : Fin n → Measure ℝ => Measure.pi μ)
      funext i
      dsimp [Q, m, ν]
      rw [stepIntegerMeasure, Measure.map_map (measurable_of_countable _)
        (measurable_of_countable _)]
      congr 1
      funext z
      simp only [Function.comp_apply]
      push_cast
      ring
    rw [hpi]
  apply Subtype.ext
  change ((P n : Measure (Fin n → ℝ)).map (F n)) = _
  rw [hn, hcond]
  have hfun : F n ∘ Condensation.centeredCountVector (1 - m) =
      (fun c : Fin n → ℕ => movingWalkPath (x n) (B n) n (extendIncrements c)) := by
    funext c
    apply BGW.Skorokhod.ext
    intro t
    change (F n) (Condensation.centeredCountVector (1 - m) c) t = _
    simp only [F, Condensation.centeredCountVector]
    change (finStepPath n (B n) (fun i => (c i : ℝ) - 1 + (1 - m) + m)) t -
      ((x n : ℝ) / B n) * (t : ℝ) = (movingWalkPath (x n) (B n) n (extendIncrements c)) t
    unfold movingWalkPath finStepPath
    rw [BGW.Skorokhod.realStepPath_apply]
    change _ = (realStepPath 1 n (B n) (fun i => ((extendIncrements c i : ℕ) : ℝ))) t -
      ((x n : ℝ) / B n) * (t : ℝ)
    rw [BGW.Skorokhod.realStepPath_apply]
    congr 1
    apply congrArg (fun z : ℝ => z / B n)
    unfold RealWalk.partialSum
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hi' : i < n <;> simp [extendIncrements, hi']
  rw [Measure.map_map (hF n) hcenter, hfun]
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  let _ : MeasurableSingletonClass (WeightedBridge.Bridge n (x n)) := inferInstance
  rw [← Condensation.weightedLaw_map_val_eq_cond_pi bd.law n (x n) hpos]
  rw [show (WeightedBridge.law (stepWeights bd.law) n (x n) hpos) =
    WeightedBridge.law w n (x n) (h n) from hlaw.symm]
  have hmoving : Measurable (fun c : Fin n → ℕ =>
      movingWalkPath (x n) (B n) n (extendIncrements c)) :=
    hfun.symm ▸ (hF n).comp hcenter
  rw [Measure.map_map hmoving (measurable_of_countable _)]
  rfl

end BiconditionedTreesMaps.CondensationPath
