module

public import BiconditionedTreesMaps.Proofs.LukaNegativeDensity
public import BiconditionedTreesMaps.Proofs.LukaBoundaryBridgeRows
public import BiconditionedTreesMaps.Proofs.LukaBoundaryNorming
import BiconditionedTreesMaps.Proofs.StableLLT
import BGW.MetricMeasure.WeakPerturbation
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Negative endpoint deviations along compatible rows of varying length. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.StableTrees.Attraction BGW.Skorokhod
open BGW.ContinuumTrees.BrownianD
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaNegative

/-- A baseline scale between the stable norming and the row length. -/
theorem exists_intermediate_scale {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hsub : Tendsto (fun n => r n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ g : ℕ → ℝ, Tendsto g atTop atTop ∧
      Tendsto (fun n => g n / n) atTop (𝓝 0) ∧ Tendsto (fun n => g n / r n) atTop atTop := by
  let a (n : ℕ) := Real.sqrt (r n / n)
  have hapos : ∀ᶠ n in atTop, 0 < a n := by
    filter_upwards [hr.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hrn hn
    exact Real.sqrt_pos.mpr (div_pos hrn (Nat.cast_pos.mpr hn))
  have ha0 : Tendsto a atTop (𝓝 0) := by simpa [a] using hsub.sqrt
  have ha := tendsto_nhdsWithin_iff.mpr ⟨ha0, hapos⟩
  let g (n : ℕ) := r n / a n
  have hinv := (ha : Tendsto a atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  have hg : Tendsto g atTop atTop := by
    simpa only [g, div_eq_mul_inv, Pi.inv_apply] using hr.atTop_mul_atTop₀ hinv
  refine ⟨g, hg, ha0.congr' ?_, hinv.congr' ?_⟩
  · filter_upwards [hapos, hr.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
      with n han hrn hn
    have hh : a n ^ 2 = r n / n := Real.sq_sqrt (div_nonneg hrn.le (Nat.cast_nonneg _))
    change a n = (r n / a n) / n
    rw [div_right_comm, ← hh, pow_two, mul_div_cancel_right₀ _ han.ne']
  · filter_upwards [hr.eventually_gt_atTop 0] with n hrn
    change (a n)⁻¹ = r n / a n / r n
    rw [div_right_comm, div_self hrn.ne', one_div]

private theorem boundary_mean_above_minimum {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (a : ℕ) (hmin : ∀ k, 0 < w k → a ≤ k)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law)) :
    (a : ℝ) < mean (stepIntegerMeasure bd.law) := by
  let p := bd.law
  have hatom (k : ℕ) : p k ≠ 0 ↔ 0 < w k := by
    change normalizedStepLaw (tilt w 1 ρ) bd.mass_ne_zero bd.mass_ne_top k ≠ 0 ↔ _
    rw [normalizedStepLaw_apply, ENNReal.div_ne_zero]
    simp [tilt, bd.mass_ne_top, bd.radius_pos.ne', pos_iff_ne_zero]
  let f (k : ℕ) := (k : ℝ) - a
  change Integrable (fun z : ℤ => (z : ℝ)) (Measure.map (fun k : ℕ => (k : ℤ)) p.toMeasure)
    at hint
  rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable] at hint
  have hint' : Integrable (fun k : ℕ => (k : ℝ)) p.toMeasure := by
    convert hint using 1
    funext k
    exact (Int.cast_natCast k).symm
  have hi : Integrable f p.toMeasure := by
    exact hint'.sub (integrable_const (a : ℝ))
  have hnn : 0 ≤ᵐ[p.toMeasure] f := by
    change ∀ᵐ k ∂p.toMeasure, 0 ≤ f k
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
    intro k hk hkn
    change p k ≠ 0 at hk
    have hh := hmin k ((hatom k).mp hk)
    exact hkn (sub_nonneg.mpr (by exact_mod_cast hh))
  obtain ⟨k, hk, hw⟩ := LukaBoundaryCompress.exists_pos_weight_above_of_boundaryStep bd a
  have hpm : 0 < p.toMeasure (Function.support f) := by
    have hmem : {k} ⊆ Function.support f := by
      intro j hj
      have hj' : j = k := hj
      rw [hj']
      exact (sub_pos.mpr (by exact_mod_cast hk : (a : ℝ) < k)).ne'
    apply lt_of_lt_of_le _ (measure_mono hmem)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact pos_iff_ne_zero.mpr ((hatom k).mpr hw)
  have hh := (integral_pos_iff_support_of_nonneg_ae hnn hi).mpr hpm
  rw [show (∫ k, f k ∂p.toMeasure) = mean (stepIntegerMeasure p) - a from ?_] at hh
  · exact sub_pos.mp hh
  · unfold f mean stepIntegerMeasure
    rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
    rw [integral_sub hint' (integrable_const _)]
    simp

/-- Every length admits a compatible baseline with a sublinear deviation that
is large and negative relative to the stable scale. -/
theorem exists_negative_baseline {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (hspan : WeightSpanOne w)
    {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r) :
    ∃ x : ℕ → ℕ, CompatibleBridges w x ∧
      Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atBot ∧
      Tendsto (fun n => endpointDeviation bd.law x n / (max n 1 : ℕ)) atTop (𝓝 0) := by
  obtain ⟨g, hg, hgn, hgr⟩ := exists_intermediate_scale hr.1
    (LukaBoundary.stableNorming_div_length bd hst hr)
  have hex : ∃ k, 0 < w k := by
    obtain ⟨k, _, hk⟩ := LukaBoundaryCompress.exists_pos_weight_above_of_boundaryStep bd 0
    exact ⟨k, hk⟩
  let a := Nat.find hex
  have hmin (k : ℕ) (hk : 0 < w k) : a ≤ k := Nat.find_min' hex hk
  let μ := mean (stepIntegerMeasure bd.law)
  have ha : (a : ℝ) < μ := boundary_mean_above_minimum bd a hmin hst.1.2.2.1
  obtain ⟨k, hk, hw⟩ := LukaBoundaryCompress.exists_pos_weight_above_of_boundaryStep bd (a + ⌊μ⌋₊ + 1)
  have hak : a ≤ k := hmin k hw
  have hμk : μ < (k : ℝ) := (Nat.lt_floor_add_one μ).trans_le
    (by exact_mod_cast (show ⌊μ⌋₊ + 1 ≤ k by omega))
  obtain ⟨x, hx, hlim⟩ := LukaBoundary.exists_compatible_baseline
    (b := k - a) (Nat.find_spec hex) (by rwa [Nat.add_sub_of_le hak]) hmin hspan ha
    (by rwa [Nat.cast_sub hak, add_sub_cancel]) hg hgn (-1)
  change Tendsto (fun n => endpointDeviation bd.law x n / g n) atTop (𝓝 (-1)) at hlim
  refine ⟨x, hx, ?_, ?_⟩
  · have hh := hlim.neg.pos_mul_atTop (by norm_num : (0 : ℝ) < -(-1)) hgr
    have ht := tendsto_neg_atTop_atBot.comp hh
    refine ht.congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with n hn
    change -(-(endpointDeviation bd.law x n / g n) * (g n / r n)) = _
    rw [neg_mul, neg_neg, div_mul_div_cancel₀ hn.ne']
  · have hh := hlim.mul hgn
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    rw [max_eq_left (show 1 ≤ n from hn'), div_mul_div_cancel₀ hn.ne']

/-- The normalized boundary parameter gives an interior tilt of the original weights. -/
theorem interior_relative {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : InteriorTilt w ((ρ : ℝ) * (1 - u)) := by
  have hρ : (0 : ℝ) < ρ := bd.radius_pos
  refine ⟨mul_pos hρ (sub_pos.mpr hu.2), ?_⟩
  rw [bd.radius_eq, ENNReal.ofReal_lt_coe_iff (mul_pos hρ (sub_pos.mpr hu.2)).le]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (sub_lt_self 1 hu.1) hρ

/-- Strict monotonicity of the mean deficit in the distance from the radius. -/
theorem strictMono_meanDeficit {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    (hspan : WeightSpanOne w) : StrictMonoOn (meanDeficit bd.law) (Ioo 0 1) := by
  intro u hu v hv huv
  rw [meanDeficit, meanDeficit, tiltMean_normalized bd, tiltMean_normalized bd]
  have hρ : (0 : ℝ) < ρ := bd.radius_pos
  exact sub_lt_sub_left (BulkLLT.tiltMean_strictMono hspan
    (interior_relative bd hv).1 (interior_relative bd hu).1
    (mul_lt_mul_of_pos_left (sub_lt_sub_left huv 1) hρ) (interior_relative bd hu).2) _

/-- The tilt distances tend to zero when the matched endpoint rates approach the boundary mean. -/
theorem relative_tilt_tendsto {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    (hspan : WeightSpanOne w)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    {u : ℕ → ℝ} (hu : ∀ᶠ j in atTop, u j ∈ Ioo 0 1)
    (hmu : Tendsto (fun j => meanDeficit bd.law (u j)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝[>] 0) := by
  have hlim := (tendsto_tiltMean_normalized bd.law hint).comp one_sub_tendsto_left
  have hf : Tendsto (meanDeficit bd.law) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun u => mean (stepIntegerMeasure bd.law) -
      tiltMean (stepWeights bd.law) (1 - u)) (𝓝[>] 0) (𝓝 0)
    simpa only [sub_self, Function.comp_apply] using hlim.const_sub (mean (stepIntegerMeasure bd.law))
  have hpos (v : ℝ) (hv : v ∈ Ioo 0 1) : 0 < meanDeficit bd.law v := by
    have hmono := strictMono_meanDeficit bd hspan
    have hnonneg (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 ≤ meanDeficit bd.law x := by
      by_contra! hneg
      have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioo 0 x := Ioo_mem_nhdsGT hx.1
      obtain ⟨y, hy, hxy⟩ := (hy.and (hf.eventually (Ioi_mem_nhds hneg))).exists
      exact hxy.not_ge (hmono ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2).le
    exact (hnonneg (v / 2) ⟨half_pos hv.1, (half_lt_self hv.1).trans hv.2⟩).trans_lt
      (hmono ⟨half_pos hv.1, (half_lt_self hv.1).trans hv.2⟩ hv (half_lt_self hv.1))
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, hu.mono fun _ h => h.1⟩
  · intro a ha
    exact hu.mono fun _ h => ha.trans h.1
  · intro a ha
    let v := min (a / 2) (1 / 2)
    have hv : v ∈ Ioo 0 1 := ⟨lt_min (half_pos ha) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
    have hva : v < a := (min_le_left _ _).trans_lt (half_lt_self ha)
    filter_upwards [hu, hmu.eventually (gt_mem_nhds (hpos v hv))] with j hj hd
    exact (lt_of_not_ge (fun h => hd.not_ge ((strictMono_meanDeficit bd hspan).monotoneOn hv hj h))).trans hva

/-- A fixed selector for the interior parameter at a prescribed mean. -/
noncomputable def relativeTilt (w : ℕ → ℝ≥0) (ρ t : ℝ) : ℝ := by
  classical
  exact if h : ∃ ε ∈ Ioo (0 : ℝ) 1, tiltMean w (ρ * (1 - ε)) = t then h.choose else 1 / 2

theorem relativeTilt_mem (w : ℕ → ℝ≥0) (ρ t : ℝ) :
    relativeTilt w ρ t ∈ Ioo 0 1 := by
  classical
  unfold relativeTilt
  split
  · rename_i h
    exact h.choose_spec.1
  · exact ⟨by norm_num, by norm_num⟩

theorem relativeTilt_eq_of_match {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    (hspan : WeightSpanOne w) {t ε : ℝ} (hε : ε ∈ Ioo 0 1)
    (hmean : tiltMean w ((ρ : ℝ) * (1 - ε)) = t) :
    relativeTilt w ρ t = ε := by
  classical
  have h : ∃ u ∈ Ioo (0 : ℝ) 1, tiltMean w ((ρ : ℝ) * (1 - u)) = t := ⟨ε, hε, hmean⟩
  unfold relativeTilt
  rw [dite_eq_left h]
  apply (strictMono_meanDeficit bd hspan).injOn h.choose_spec.1 hε
  simp only [meanDeficit, tiltMean_normalized bd, h.choose_spec.2, hmean]

/-- For targets between the minimum and the boundary mean, the selector attains the target. -/
theorem relativeTilt_matches {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    (hspan : WeightSpanOne w)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    {t : ℝ} (hmin : (leastPositiveDegree w : ℝ) < t)
    (hmax : t < mean (stepIntegerMeasure bd.law)) :
    tiltMean w ((ρ : ℝ) * (1 - relativeTilt w ρ t)) = t := by
  classical
  have ht : 0 ≤ t := (Nat.cast_nonneg _).trans hmin.le
  have hlim := (tendsto_tiltMean_normalized bd.law hint).comp one_sub_tendsto_left
  have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨u, hu, hut⟩ := (hu.and
    (hlim.eventually (Ioi_mem_nhds hmax))).exists
  have hut' : t < tiltMean w ((ρ : ℝ) * (1 - u)) := by
    rw [← tiltMean_normalized bd]
    exact hut
  have hup : ENNReal.ofReal t < upperTiltMean w :=
    (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hut')).mpr hut' |>.trans_le
      (le_iSup (fun q : {b : ℝ // InteriorTilt w b} => ENNReal.ofReal (tiltMean w q))
        ⟨_, interior_relative bd hu⟩)
  obtain ⟨q, hq, hmean⟩ := BulkLLT.exists_interior_mean hspan hmin hup
  have hρ : (0 : ℝ) < ρ := bd.radius_pos
  have hqρ := hq.2
  rw [bd.radius_eq, ENNReal.ofReal_lt_coe_iff hq.1.le] at hqρ
  let ε := 1 - q / (ρ : ℝ)
  have hε : ε ∈ Ioo 0 1 :=
    ⟨sub_pos.mpr ((div_lt_one hρ).mpr hqρ), sub_lt_self _ (div_pos hq.1 hρ)⟩
  have heq : tiltMean w ((ρ : ℝ) * (1 - ε)) = t := by
    rw [show (ρ : ℝ) * (1 - ε) = q by
      rw [show 1 - ε = q / ρ by simp [ε], mul_div_cancel₀ _ hρ.ne'], hmean]
  rw [relativeTilt_eq_of_match bd hspan hε heq]
  exact heq

/-- The selector matches any sequence approaching the boundary mean from below. -/
theorem eventually_relativeTilt_matches {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    (hspan : WeightSpanOne w)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 (mean (stepIntegerMeasure bd.law))))
    (hlt : ∀ᶠ j in atTop, t j < mean (stepIntegerMeasure bd.law)) :
    ∀ᶠ j in atTop, tiltMean w ((ρ : ℝ) * (1 - relativeTilt w ρ (t j))) = t j := by
  have hμ : (leastPositiveDegree w : ℝ) < mean (stepIntegerMeasure bd.law) :=
    boundary_mean_above_minimum bd _ (fun k hk => Nat.sInf_le hk.ne') hint
  filter_upwards [ht.eventually (Ioi_mem_nhds hμ), hlt] with j hj hj'
  exact relativeTilt_matches bd hspan hint hj hj'

/-- Concentration on discrete rows is equivalent to weak convergence to a point mass. -/
theorem row_concentration_iff_weak {A : ℕ → Type} [∀ j, Countable (A j)]
    (p : ∀ j, PMF (A j)) (F : ∀ j, A j → ℝ) (c : ℝ) :
    RowConvergesInProbability p F c ↔
      Tendsto (fun j => pmfProbability ((p j).map (F j))) atTop
        (𝓝 (pmfProbability (PMF.pure c))) := by
  let lukaNegativeDiscrete (j : ℕ) : MeasurableSpace (A j) := ⊤
  let P (j : ℕ) := pmfProbability (p j)
  have hmap (G : ∀ j, A j → ℝ) (j : ℕ) :
      (P j).map (G j) = pmfProbability ((p j).map (G j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact PMF.toMeasure_map _ _ (by fun_prop)
  constructor
  · intro h
    have hc : Tendsto (fun j => (P j).map (fun _ => c)) atTop
        (𝓝 (pmfProbability (PMF.pure c))) := by
      refine (tendsto_const_nhds (x := pmfProbability (PMF.pure c))).congr (fun j => ?_)
      rw [hmap (fun _ _ => c)]
      exact congrArg pmfProbability (PMF.map_const _ _).symm
    have herr (ε : ℝ) (hε : 0 < ε) : Tendsto (fun j =>
        (P j : Measure (A j)).real {a | ε < dist (F j a) c}) atTop (𝓝 0) := by
      have hh := ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤) |>.comp (h ε hε)
      refine hh.congr (fun j => ?_)
      change ((p j).toOuterMeasure {a | ε < |F j a - c|}).toReal =
        ((p j).toMeasure {a | ε < dist (F j a) c}).toReal
      simp only [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete, Real.dist_eq]
    have hr := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P
      (F := F) (G := fun _ _ => c) (fun _ => by fun_prop) (fun _ => measurable_const) herr hc
    simpa only [hmap] using hr
  · intro h ε hε
    let E := {x : ℝ | ε < |x - c|}
    have hc : c ∉ closure E := by
      have hs : IsClosed {x : ℝ | ε ≤ |x - c|} := isClosed_le continuous_const (by fun_prop)
      have hh := closure_minimal (s := E) (t := {x : ℝ | ε ≤ |x - c|})
        (fun x hx => show ε ≤ |x - c| from le_of_lt hx) hs
      exact fun he => (not_le_of_gt hε) (by simpa using hh he)
    have hzero (S : Set ℝ) (hs : MeasurableSet S) (hcS : c ∉ S) :
        (pmfProbability (PMF.pure c) : Measure ℝ) S = 0 := by
      simp [pmfProbability, PMF.toMeasure_pure, Measure.dirac_apply' _ hs, hcS]
    have hb := hzero (frontier E) isClosed_frontier.measurableSet (fun h => hc h.1)
    have he := hzero E (measurableSet_lt measurable_const (by fun_prop)) (fun h => hc (subset_closure h))
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hb
    rw [he] at ht
    refine ht.congr (fun j => ?_)
    rw [← hmap, ProbabilityMeasure.toMeasure_map, Measure.map_apply (by fun_prop)
      (measurableSet_lt measurable_const (by fun_prop))]
    exact PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete

/-- The Brownian bridge and square-sum limits of Theorem 3.3 (ii) along arbitrary
compatible lengths tending to infinity. -/
theorem negativeBridgeLimits_along_rows (w : ℕ → ℝ≥0) (n k : ℕ → ℕ) {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hk : ∀ j, 0 < normalizer w (n j) (k j))
    (hspan : WeightSpanOne w) (hst : BoundaryStableStep bd.law α L)
    (hr : StableNorming bd.law α L r)
    (hdev : Tendsto (fun j => ((k j : ℝ) - (n j : ℝ) * mean (stepIntegerMeasure bd.law)) /
      r (n j)) atTop atBot)
    (hsub : Tendsto (fun j => ((k j : ℝ) - (n j : ℝ) * mean (stepIntegerMeasure bd.law)) /
      (max (n j) 1 : ℕ)) atTop (𝓝 0)) :
    let V (j : ℕ) := |(k j : ℝ) - n j * mean (stepIntegerMeasure bd.law)| /
      relativeTilt w ρ ((k j : ℝ) / (max (n j) 1 : ℕ))
    Tendsto (fun j => pmfProbability ((law w (n j) (k j) (hk j)).map
      (fun a => movingWalkPath (k j) (positiveRowScale (Real.sqrt ((α - 1) * V j)))
        (n j) (extendIncrements a.val)))) atTop (𝓝 (bridgeD 1)) ∧
    Tendsto (fun j => pmfProbability ((law w (n j) (k j) (hk j)).map
      (fun a => bridgeSquares a / positiveRowScale (V j)))) atTop
      (𝓝 (pmfProbability (PMF.pure (α - 1 + boundarySquareCorrection bd.law)))) := by
  classical
  intro V
  let A (l y : ℕ) := 0 < normalizer w l y
  let Δ (l y : ℕ) := (y : ℝ) - l * mean (stepIntegerMeasure bd.law)
  let param (l y : ℕ) := (Δ l y / r l, Δ l y / (max l 1 : ℕ))
  let v (l y : ℕ) := |Δ l y| / relativeTilt w ρ ((y : ℝ) / (max l 1 : ℕ))
  let Q := pmfProbability (PMF.pure (α - 1 + boundarySquareCorrection bd.law))
  let laws (l y : ℕ) : ProbabilityMeasure (D 1 ℝ) × ProbabilityMeasure ℝ :=
    if h : A l y then
      (pmfProbability ((law w l y h).map (fun a =>
        movingWalkPath y (positiveRowScale (Real.sqrt ((α - 1) * v l y))) l (extendIncrements a.val))),
        pmfProbability ((law w l y h).map (fun a => bridgeSquares a / positiveRowScale (v l y))))
    else (bridgeD 1, Q)
  obtain ⟨x₀, hx₀, hdev₀, hsub₀⟩ := exists_negative_baseline bd hspan hst hr
  have hall (x : ℕ → ℕ) (hx : ∀ l, A l (x l))
      (hp : Tendsto (fun l => param l (x l)) atTop (atBot ×ˢ 𝓝 0)) :
      Tendsto (fun l => laws l (x l)) atTop (𝓝 (bridgeD 1, Q)) := by
    have hl := tendsto_fst.comp hp
    have hs := tendsto_snd.comp hp
    obtain ⟨ε, hε, hpath, _⟩ :=
      theorem_3_3_ii_proof w x ρ bd α L r hx hspan hst hr hl hs
    obtain ⟨εsq, hεsq, hsq⟩ :=
      proposition_A_4_proof w x ρ bd α L r hx hspan hst hr hl hs
    have hv (u : ℕ → ℝ) (hu : MatchesBoundary w ρ x u) :
        ∀ᶠ l in atTop, v l (x l) = |endpointDeviation bd.law x l| / u l := by
      filter_upwards [hu.2] with l he
      change |Δ l (x l)| / relativeTilt w ρ (endpointRate x l) = _
      rw [relativeTilt_eq_of_match bd hspan (hu.1 l) he.2]
      rfl
    have hP : Tendsto (fun l => (laws l (x l)).1) atTop (𝓝 (bridgeD 1)) := by
      refine hpath.2.congr' ?_
      filter_upwards [hv ε hε] with l hv
      simp only [laws, hx l, ↓reduceDIte, hv, mul_div_assoc]
      apply ProbabilityMeasure.toMeasure_injective
      let lukaNegativeBridgeDiscrete : MeasurableSpace (Bridge l (x l)) := ⊤
      exact PMF.toMeasure_map _ _ (fun _ _ => trivial)
    have hQ := (row_concentration_iff_weak _ _ _).mp hsq.2
    have hQ' : Tendsto (fun l => (laws l (x l)).2) atTop (𝓝 Q) := by
      refine hQ.congr' ?_
      filter_upwards [hv εsq hεsq] with l hv
      simp only [laws, hx l, ↓reduceDIte, hv]
    exact hP.prodMk_nhds hQ'
  have ht := LukaBoundary.tendsto_along_rows A param laws hn hk
    (hdev.prodMk hsub) x₀ hx₀ (hdev₀.prodMk hsub₀) hall
  have hP := (continuous_fst.tendsto (bridgeD 1, Q)).comp ht
  have hQ := (continuous_snd.tendsto (bridgeD 1, Q)).comp ht
  exact ⟨hP.congr (fun j => by simp [laws, A, hk j, V, v, Δ]),
    hQ.congr (fun j => by simp [laws, A, hk j, V, v, Δ])⟩

end BiconditionedTreesMaps.LukaNegative
