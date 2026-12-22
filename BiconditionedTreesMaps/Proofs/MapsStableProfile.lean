module

public import BiconditionedTreesMaps.Proofs.MapsStableGaussian
import BGW.MetricMeasure.WeakPerturbation
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Transfer of the stable square-sum law to the all-face factorial moment. -/

public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps.MapsStable

open MapsTransfer LukaBoundary

/-- Weak convergence of the normalized excursion square sum transfers to the
normalized factorial moment of the Boltzmann degree profile. -/
theorem tendsto_profileMomentLaw {q : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (hn : ∀ j, 2 ≤ n j) (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    (h : CompatibleLukaSizes (mapMobileTheta q) n K)
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) {Q : ProbabilityMeasure ℝ}
    (hq : LukaSquareLawLimit (mapMobileTheta q) n K h u Q) :
    Tendsto (fun j => pmfProbability ((boltzmannMapPMF q (n j) (K j) (hZ j)).map
      (fun a => profileMoment (mapHalfDegrees a.val) / positiveRowScale (u j))))
      atTop (𝓝 Q) := by
  let A (j : ℕ) := LukaExcursion (n j) (K j)
  let mapsStableExcursionMeasurable (j : ℕ) : MeasurableSpace (A j) := ⊤
  let p (j : ℕ) := lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2
  let G (j : ℕ) (a : A j) := lukaSquares a.val.val.val / positiveRowScale (u j)
  let F (j : ℕ) (a : A j) := profileMoment (excursionProfile a) / positiveRowScale (u j)
  have he (j : ℕ) (a : A j) : F j a = G j a - 1 / positiveRowScale (u j) := by
    simp only [F, G, excursionProfile, profileMoment_excursion, sub_div]
  have hmap (U : (j : ℕ) → A j → ℝ) (j : ℕ) :
      (pmfProbability (p j)).map (U j) = pmfProbability ((p j).map (U j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact PMF.toMeasure_map _ _ measurable_from_top
  have hG : Tendsto (fun j => (pmfProbability (p j)).map (G j)) atTop (𝓝 Q) := by
    simp_rw [hmap]
    exact hq.2
  have hF := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun j => pmfProbability (p j)) (F := F)
    (fun _ => measurable_from_top) (fun _ => measurable_from_top) ?_ hG
  · refine hF.congr fun j => ?_
    rw [hmap]
    have hprof := boltzmann_profile_eq_excursion q (hn j) (hZ j)
    have hprof' := congrArg (fun p : PMF (Multiset ℕ) =>
      p.map (fun d => profileMoment d / positiveRowScale (u j))) hprof
    simp only [PMF.map_comp] at hprof'
    exact congrArg pmfProbability hprof'.symm
  · intro ε hε
    have hsmall := (tendsto_inv_atTop_zero.comp hu).eventually_lt_const hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsmall, hu.eventually_gt_atTop 0] with j hj hjpos
    have hempty : {a : A j | ε < dist (F j a) (G j a)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a
      change ¬ ε < dist (F j a) (G j a)
      rw [Real.dist_eq, he, sub_right_comm, sub_self, zero_sub, abs_neg, positiveRowScale,
        ite_eq_left hjpos, one_div, abs_of_nonneg (inv_nonneg.mpr hjpos.le)]
      exact not_lt_of_ge hj.le
    rw [hempty]
    simp

/-- Stable norming yields the limiting normalized all-face factorial-moment law
in the non-Gaussian finite-drift regime. -/
theorem stable_profileMomentLaw {q : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (hn : ∀ j, 2 ≤ n j) (hN : Tendsto n atTop atTop)
    (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    (h : CompatibleLukaSizes (mapMobileTheta q) n K)
    {ρ : ℝ≥0} (b : BoundaryStep (mapMobileTheta q) ρ) {α : ℝ} (hα : α < 2)
    {L : ℝ → ℝ} {r : ℕ → ℝ} {lam : ℝ}
    (hst : BoundaryStableStep b.law α L) (hr : StableNorming b.law α L r)
    (hdev : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let E := lukaDurationExcursion α (mapBoundaryMean b) lam (mapBoundaryComplement b)
    Tendsto (fun j => pmfProbability ((boltzmannMapPMF q (n j) (K j) (hZ j)).map
      (fun a => profileMoment (mapHalfDegrees a.val) / positiveRowScale (r (n j) ^ 2))))
      atTop (𝓝 (E.map jumpSquareSum)) := by
  intro E
  obtain ⟨_, hs⟩ := theorem_4_4_i_proof (mapMobileTheta q) n K h ρ b α L r lam
    hN (by simp [mapMobileTheta]) hst hr hdev
  simp only [ite_eq_right hα.ne] at hs
  have hR := hr.1.comp hN
  have hR2 : Tendsto (fun j => r (n j) ^ 2) atTop atTop := by
    simpa [pow_two] using hR.atTop_mul_atTop₀ hR
  exact tendsto_profileMomentLaw hn hZ h hR2 hs.2

/-- If every positive threshold has a tail bounded away from zero along a subsequence
for a continuous map statistic, the map laws have no deterministic weak limit. -/
theorem not_tendsto_diracProba_of_statisticTail (μ : ℕ → MapLaw)
    (F : BGW.MetricMeasure.MeasuredGHSpace.{0} → ℝ) (hF : Continuous F)
    (htail : ∀ R > 0, ∃ p : ℝ≥0∞, 0 < p ∧
      ∃ᶠ j in atTop, p ≤ (μ j : Measure _) {X | R ≤ F X}) (X : BGW.MetricMeasure.MeasuredGHSpace.{0}) :
    ¬ Tendsto μ atTop (𝓝 (diracProba X)) := by
  intro hlim
  let R := max 1 (F X + 1)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hFX : F X < R := (lt_add_one _).trans_le (le_max_right _ _)
  let A := {Y | R ≤ F Y}
  have hA : IsClosed A := isClosed_le continuous_const hF
  have hnull : (diracProba X : Measure _) A = 0 := by
    rw [diracProba_toMeasure_apply' _ hA.measurableSet]
    have hx : X ∉ A := not_le_of_gt hFX
    rw [Set.indicator_apply, ite_eq_right hx]
  have hfront : (diracProba X : Measure _) (frontier A) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono (frontier_subset_closure.trans hA.closure_subset)).trans_eq hnull)
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfront
  rw [hnull] at ht
  obtain ⟨p, hp, hfreq⟩ := htail R hR
  obtain ⟨j, hj, hj'⟩ := (hfreq.and_eventually (ht.eventually_lt_const hp)).exists
  exact (not_lt_of_ge hj) hj'

end BiconditionedTreesMaps.MapsStable
