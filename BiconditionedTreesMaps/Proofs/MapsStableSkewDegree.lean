module

public import BiconditionedTreesMaps.Proofs.MapsStableSkew
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxClock

/-! Maximum jumps give large-degree events in the finite stable regime. -/

public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BiconditionedTreesMaps.MapsStable

open MapsTransfer LukaBoundary LukaBoundaryCompress

/-- An upper bound on the absolute increments bounds every jump of the
discrete step path, including the terminal jump. -/
theorem maxAbsJump_stepPath_le (x : List ℤ) {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hx : ∀ z ∈ x, |(z : ℝ)| ≤ C) :
    maxAbsJump (stepPath x r) ≤ C / r := by
  unfold maxAbsJump
  apply ciSup_le
  intro t
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (a := (0 : unitInterval)) isBot_bot, sub_self, abs_zero]
    exact div_nonneg hC hr.le
  by_cases hn : x = []
  · subst x
    have he : (stepPath [] r : unitInterval → ℝ) = fun _ => 0 := by
      funext s
      simp [stepPath]
    let mapsStableLeftNeBot : (𝓝[<] t).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr ht⟩
    rw [he, leftLim_eq_of_tendsto (tendsto_const_nhds (x := (0 : ℝ))), sub_self, abs_zero]
    exact div_nonneg hC hr.le
  have hn' : 0 < x.length := List.length_pos_iff.mpr hn
  have ht' : 0 < t := bot_lt_iff_ne_bot.mpr ht
  rw [BGW.Laminations.SimplyGeneratedNoncrossingPartition.leftLim_stepPath x r hn' ht']
  let a := (x.length : ℝ) * (t : ℝ)
  let i := (⌈a⌉ - 1).toNat
  let j := ⌊a⌋₊
  change |((x.take j).sum : ℝ) / r - ((x.take i).sum : ℝ) / r| ≤ _
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have hal : a ≤ x.length := mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2
  have hj : j ≤ x.length := Nat.floor_le_of_le hal
  have hfloor : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have hceil : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have h1 := Int.ceil_lt_add_one a
  have h2 := Int.lt_floor_add_one a
  have hceilfloor : ⌊a⌋ ≤ ⌈a⌉ ∧ ⌈a⌉ ≤ ⌊a⌋ + 1 := by
    constructor
    · exact_mod_cast hfloor.trans hceil
    · have hlt : (⌈a⌉ : ℝ) < ((⌊a⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
      have hlt' : ⌈a⌉ < ⌊a⌋ + 2 := by exact_mod_cast hlt
      omega
  have hjcast : (j : ℤ) = ⌊a⌋ := by
    dsimp [j]
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr ha)]
  have hij : i ≤ j ∧ j ≤ i + 1 := by
    dsimp [i]
    omega
  rcases Nat.eq_or_lt_of_le hij.1 with h | h
  · rw [h, sub_self, abs_zero]
    exact div_nonneg hC hr.le
  · have hs : j = i + 1 := by omega
    have hi : i < x.length := by omega
    rw [hs, List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton,
      Int.cast_add, add_div, add_sub_cancel_left, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hx _ (List.getElem_mem hi)) hr.le

/-- The maximum absolute jump is positive if the squared-jump sum is positive. -/
theorem maxAbsJump_pos_of_jumpSquareSum_pos (f : D 1 ℝ) (hf : 0 < jumpSquareSum f) :
    0 < maxAbsJump f := by
  obtain ⟨t, ht⟩ : ∃ t : unitInterval, pathJump f t ≠ 0 := by
    by_contra! h
    simp [jumpSquareSum, h] at hf
  have hb : |pathJump f t| ≤ maxAbsJump f :=
    le_ciSup (bddAbove_absJump f) t
  exact (abs_pos.mpr ht).trans_le hb

/-- Weak convergence to paths with positive squared-jump sum gives a
uniformly positive probability of an absolute jump above a fixed threshold. -/
theorem eventually_positive_maxAbsJump_tail
    {μ : ℕ → ProbabilityMeasure (D 1 ℝ)} {Q : ProbabilityMeasure (D 1 ℝ)}
    (hμ : Tendsto μ atTop (𝓝 Q)) (hQ : (Q.map jumpSquareSum : Measure ℝ) (Iic 0) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ p : ℝ≥0∞, 0 < p ∧
      ∀ᶠ j in atTop, p ≤ (μ j : Measure (D 1 ℝ)) {f | c < maxAbsJump f} := by
  let S (i : ℕ) := {f : D 1 ℝ | (1 : ℝ) / (i + 1) < maxAbsJump f}
  have hQ' : (Q : Measure (D 1 ℝ)) (jumpSquareSum ⁻¹' Iic 0) = 0 := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_jumpSquareSum
      measurableSet_Iic] at hQ
    exact hQ
  have hn : (Q : Measure (D 1 ℝ)) (⋃ i, S i) ≠ 0 := by
    intro hz
    have hu : (Set.univ : Set (D 1 ℝ)) ⊆ (⋃ i, S i) ∪ jumpSquareSum ⁻¹' Iic 0 := by
      intro f _
      by_cases hf : 0 < jumpSquareSum f
      · apply Or.inl
        obtain ⟨i, hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
          (maxAbsJump_pos_of_jumpSquareSum_pos f hf)).exists
        exact mem_iUnion.mpr ⟨i, hi⟩
      · exact Or.inr (le_of_not_gt hf)
    have hbound := (measure_mono (μ := (Q : Measure (D 1 ℝ))) hu).trans
      (measure_union_le (⋃ i, S i) (jumpSquareSum ⁻¹' Iic 0))
    simp [hz, hQ'] at hbound
  obtain ⟨i, hi⟩ := exists_measure_pos_of_not_measure_iUnion_null hn
  have hopen : IsOpen (S i) := isOpen_lt continuous_const lipschitzWith_two_maxAbsJump.continuous
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hopen
  let p := (Q : Measure (D 1 ℝ)) (S i) / 2
  have hp0 : 0 < p := ENNReal.div_pos hi.ne' (by norm_num)
  have hplt : p < (Q : Measure (D 1 ℝ)) (S i) :=
    ENNReal.half_lt_self hi.ne' (measure_ne_top _ _)
  exact ⟨_, by positivity, p, hp0, (eventually_lt_of_lt_liminf (hplt.trans_le hp)).mono
    (fun _ hj => hj.le)⟩

private theorem maxAbsJump_le_profileSup {n K : ℕ} (a : LukaExcursion n K)
    {r : ℝ} (hr : 0 < r) :
    maxAbsJump (stepPath a.val.val.val r) ≤ (((excursionProfile a).sup : ℝ) + 1) / r := by
  apply maxAbsJump_stepPath_le _ hr (by positivity)
  intro z hz
  have h := a.val.val.property.2.1 z hz
  by_cases hz' : z ≤ 0
  · have hzr : (z : ℝ) ≤ 0 := by exact_mod_cast hz'
    have hzmin : (-1 : ℝ) ≤ z := by exact_mod_cast h
    rw [abs_of_nonpos hzr]
    linarith [Nat.cast_nonneg (α := ℝ) (excursionProfile a).sup]
  · have hz' : 0 < z := lt_of_not_ge hz'
    have hm : (z + 1).toNat ∈ excursionProfile a := by
      change (z + 1).toNat ∈ wordProfile a.val.val.val
      unfold wordProfile
      apply Multiset.mem_filter.mpr
      refine ⟨Multiset.mem_coe.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩), ?_⟩
      omega
    have hc : ((z + 1).toNat : ℝ) = (z : ℝ) + 1 := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z + 1))
    have hj : ((z + 1).toNat : ℝ) ≤ (excursionProfile a).sup := by
      exact_mod_cast Multiset.le_sup hm
    rw [abs_of_nonneg (show (0 : ℝ) ≤ z by exact_mod_cast hz'.le)]
    linarith

/-- A stable Boltzmann map has an all-face half-degree of the norming order
with probability bounded away from zero. -/
theorem stable_profileSup_tail {q : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (hn : ∀ j, 2 ≤ n j) (hN : Tendsto n atTop atTop)
    (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    (h : CompatibleLukaSizes (mapMobileTheta q) n K)
    {ρ : ℝ≥0} (b : BoundaryStep (mapMobileTheta q) ρ) {α : ℝ} (hα : α < 2)
    {L : ℝ → ℝ} {r : ℕ → ℝ} {lam : ℝ}
    (hst : BoundaryStableStep b.law α L) (hr : StableNorming b.law α L r)
    (hdev : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    ∃ c : ℝ, 0 < c ∧ ∃ p : ℝ≥0∞, 0 < p ∧ ∀ᶠ j in atTop,
      p ≤ (boltzmannMapPMF q (n j) (K j) (hZ j)).toOuterMeasure
        {M | c * r (n j) ≤ (mapHalfDegrees M.val).sup} := by
  let mapsStableStepProbability : IsProbabilityMeasure (stepIntegerMeasure b.law) := stepIntegerMeasure_isProbability b.law
  have hfin : ¬ FiniteSecondMoment b.law := fun hf =>
    hα.ne (hst.1.2.2.2.2.eq_two_of_integrable_sq (stepIntegerMeasure_natural b.law) hf)
  have he : Real.sqrt (lukaBoundaryVarianceFactor b.law) = 1 := by
    simp [lukaBoundaryVarianceFactor, hfin]
  obtain ⟨hpath, _⟩ := theorem_4_4_i_proof (mapMobileTheta q) n K h ρ b α L r lam
    hN (by simp [mapMobileTheta]) hst hr hdev
  let E := lukaDurationExcursion α (mapBoundaryMean b) lam (mapBoundaryComplement b)
  have hm : 0 < mapBoundaryMean b := by
    obtain ⟨hd, _⟩ := nonnegative_boundary_proportions b hst.1.2.2.1
    have ha := lukaNonleafMass_pos_of_boundaryStep b
    have hd' : 0 < lukaNonleafMass b.law / mapBoundaryMean b := hd.1
    exact (div_pos_iff.mp hd').elim (fun h => h.2) (fun h => (ha.not_gt h.1).elim)
  have hlim : Tendsto (fun j => pmfProbability
      ((lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2).map
        (fun a => stepPath a.val.val.val (positiveRowScale (r (n j)))))) atTop (𝓝 E) := by
    have he' : (mulPath (T := 1) (1 : ℝ)) = id := by
      funext f
      ext t
      simp [mulPath]
    have hmap (P : ProbabilityMeasure (D 1 ℝ)) : P.map id = P := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id
    simpa only [he, he', hmap, E, mapBoundaryMean, mapBoundaryComplement, lukaComplement_eq] using hpath.2
  obtain ⟨c, hc, p, hp, htail⟩ := eventually_positive_maxAbsJump_tail
    hlim (stableExcursion_jumpSquareSum_Iic_zero ⟨hst.1.1, hα⟩ hm)
  refine ⟨c / 2, half_pos hc, p, hp, ?_⟩
  have hR := hr.1.comp hN
  filter_upwards [htail, hR.eventually_gt_atTop (2 / c)] with j hj hrj
  have hrj' : 0 < r (n j) := (div_pos (by norm_num) hc).trans hrj
  let S : Set (Multiset ℕ) := {d | c / 2 * r (n j) ≤ (d.sup : ℝ)}
  have hprof := congrArg (fun P : PMF (Multiset ℕ) => P.toOuterMeasure S)
    (boltzmann_profile_eq_excursion q (hn j) (hZ j))
  simp only [PMF.toOuterMeasure_map_apply] at hprof
  change p ≤ (boltzmannMapPMF q (n j) (K j) (hZ j)).toOuterMeasure
    ((fun M => mapHalfDegrees M.val) ⁻¹' S)
  rw [hprof]
  let A := {f : D 1 ℝ | c < maxAbsJump f}
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const lipschitzWith_two_maxAbsJump.continuous).measurableSet
  let μ := lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2
  let F : LukaExcursion (n j) (K j) → D 1 ℝ :=
    fun a => stepPath a.val.val.val (positiveRowScale (r (n j)))
  change p ≤ (μ.map F).toMeasure A at hj
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA, PMF.toOuterMeasure_map_apply] at hj
  refine hj.trans (measure_mono ?_)
  intro a ha
  have ha' : c < maxAbsJump (stepPath a.val.val.val (r (n j))) := by
    change c < maxAbsJump (F a) at ha
    simpa only [F, positiveRowScale, ite_eq_left hrj'] using ha
  have hi := (lt_div_iff₀ hrj').mp (ha'.trans_le (maxAbsJump_le_profileSup a hrj'))
  have hh : 2 < r (n j) * c := (div_lt_iff₀ hc).mp hrj
  change c / 2 * r (n j) ≤ ((excursionProfile a).sup : ℝ)
  nlinarith

end BiconditionedTreesMaps.MapsStable
