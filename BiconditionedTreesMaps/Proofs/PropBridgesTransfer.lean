module

public import BiconditionedTreesMaps.Proofs.PropBridgesAtoms
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal
import BGW.StableTrees.Scalar.DensityPositive

/-! Transfer from unconditioned walk laws and residual atoms to stable bridges. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod BGW.StableTrees
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.PropBridges

private theorem stableDrift_continuousAt {α lam : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (a : ℝ≥0) (ha : a ≤ 1) :
    ∀ᵐ f : D 1 ℝ ∂(((stableProcessLaw α 1).map (driftPath lam) :
      ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)),
      ContinuousAt f ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩ := by
  let t : Set.Icc (0 : ℝ) 1 := ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩
  have hm : MeasurableSet {f : D 1 ℝ | ContinuousAt f t} := by
    simp_rw [continuousAt_iff_leftLim_eq]
    exact measurableSet_eq_fun (measurable_leftLim_eval t) (measurable_eval t)
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff (measurable_driftPath lam).aemeasurable hm]
  filter_upwards [ae_continuousAt_stableProcessLaw hα one_pos t] with f hf
  exact continuousAt_driftPath_apply hf

private theorem residual_argument {x : ℕ → ℕ} {B center : ℕ → ℝ} {lam a : ℝ}
    (hB : Tendsto B atTop atTop)
    (hend : Tendsto (fun n => ((x n : ℝ) - center n) / B n) atTop (𝓝 lam))
    {u : ℕ → ℝ} {U : ℝ} (hu : Tendsto u atTop (𝓝 U)) :
    Tendsto (fun n => (((x n : ℤ) - round (u n * B n + (x n : ℝ) * a) : ℤ) -
        center n * (1 - a)) / B n) atTop (𝓝 (lam * (1 - a) - U)) := by
  let e := fun n => u n * B n + (x n : ℝ) * a - (round (u n * B n + (x n : ℝ) * a) : ℝ)
  have he : Tendsto (fun n => e n / B n) atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero.comp hB).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hinv
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hinv.eventually (gt_mem_nhds hε), hB.eventually_gt_atTop 0] with n hn hBn
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hBn]
    exact (div_le_div_of_nonneg_right (abs_sub_round _) hBn.le).trans_lt
      (by simpa only [div_eq_mul_inv, Function.comp_apply] using hn)
  have hlim := ((hend.mul_const (1 - a)).sub hu).add he
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hB.eventually_gt_atTop 0] with n hn
  simp only [Int.cast_sub, Int.cast_natCast, e]
  field_simp
  ring

/-- Stable bridge convergence from weak walk convergence and scaled residual local limits. -/
theorem tendsto_bridge_of_walk_and_residual (μ : PMF ℕ) (θ : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n))
    {α lam : ℝ} (hα : 1 < α ∧ α ≤ 2) {B center : ℕ → ℝ}
    (hB : Tendsto B atTop atTop)
    (hend : Tendsto (fun n => ((x n : ℝ) - center n) / B n) atTop (𝓝 lam))
    (hden : Tendsto (fun n => B n * (sumMeasureZ (movingStepLaw μ θ hθ n) n {(x n : ℤ)}).toReal)
      atTop (𝓝 (Scalar.stableDensity α lam)))
    (hres : ∀ (a : ℝ≥0), a ∈ Ioo (0 : ℝ≥0) 1 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |B n * (sumMeasureZ (movingStepLaw μ θ hθ n) (n - ⌊(a : ℝ) * n⌋₊) {k}).toReal -
        stableDensityAt α (1 - a) (((k : ℝ) - center n * (1 - a)) / B n)| < ε)
    (hwalk : Tendsto (fun n => movingWalkLaw (movingStepLaw μ θ hθ) x B n) atTop
      (𝓝 ((stableProcessLaw α 1).map (driftPath lam))))
    (hdrift : Tendsto (fun n : ℕ => (x n : ℝ) / (n * B n)) atTop (𝓝 0))
    (hinitial : ∀ {r q : ℝ}, 0 < r → 0 < q →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        (movingWalkLaw (movingStepLaw μ θ hθ) x B n : Measure (D 1 ℝ))
          {f | ∃ t : Icc (0 : ℝ) 1, (t : ℝ) ≤ c ∧ r < |f t|} ≤ ENNReal.ofReal q) :
    Tendsto (fun n => movingBridgeLaw μ x B n (hpos n)) atTop
      (𝓝 (centeredStableBridgeLaw α lam)) := by
  let ν := movingStepLaw μ θ hθ
  have hBpos := hB.eventually_gt_atTop 0
  have hpin := stableDensity_pos hα lam
  have hbound (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y : D (a : ℝ) ℝ,
        0 ≤ movingPrefixDensity ν x B n a y ∧ movingPrefixDensity ν x B n a y ≤ C := by
    have haR : (a : ℝ) < 1 := by exact_mod_cast ha.2
    obtain ⟨C, hC⟩ := stableDensityAt_le_of_ge hα (sub_pos.mpr haR)
    apply exists_movingPrefixDensity_bound_of_scaledLLT B B hBpos hpin hden
    refine ⟨C + 1, ?_⟩
    filter_upwards [hres a ha 1 one_pos] with n hn k
    exact (sub_lt_iff_lt_add.mp (abs_lt.mp (hn k)).2).le.trans
      (by linarith [hC (1 - a) le_rfl (((k : ℝ) - center n * (1 - (a : ℝ))) / B n)])
  apply tendsto_of_prefixLaw_tendsto
  · intro a ha
    refine tendsto_prefixLaw_of_withDensity
      (fun n => movingWalkLaw ν x B n) (fun n => movingBridgeLaw μ x B n (hpos n))
      ((stableProcessLaw α 1).map (driftPath lam)) (centeredStableBridgeLaw α lam) ha
      (fun n => movingPrefixDensity ν x B n a) (stablePrefixDensityAt α lam a)
      hwalk (stableDrift_continuousAt hα a ha.2.le)
      (hBpos.mono fun n hn =>
        movingBridgeLaw_prefix_withDensity_of_ne_zero μ θ x hθ B ha n (hpos n) hn.ne')
      (prefixLaw_centeredStableBridgeLaw_eq_withDensity hα lam ha)
      (fun n => measurable_movingPrefixDensity _ _ _ n a)
      (measurable_stablePrefixDensityAt lam a) ?_ (hbound a ha)
    intro y Y hy
    let k := fun n => (x n : ℤ) - round (endValue a (y n) * B n + (x n : ℝ) * (a : ℝ))
    let arg := fun n => ((k n : ℝ) - center n * (1 - (a : ℝ))) / B n
    have hEnd : Tendsto (fun n => endValue a (y n)) atTop (𝓝 (endValue a Y)) :=
      ((lipschitzWith_one_eval_right (E := ℝ) a.coe_nonneg).continuous.tendsto Y).comp hy
    have harg : Tendsto arg atTop (𝓝 (lam * (1 - (a : ℝ)) - endValue a Y)) :=
      residual_argument hB hend hEnd
    have herr : Tendsto (fun n => B n *
        (sumMeasureZ (ν n) (n - ⌊(a : ℝ) * n⌋₊) {k n}).toReal -
          stableDensityAt α (1 - (a : ℝ)) (arg n)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards [hres a ha ε hε] with n hn
      simpa only [Real.dist_eq, sub_zero] using hn (k n)
    have hnum : Tendsto (fun n => B n *
        (sumMeasureZ (ν n) (n - ⌊(a : ℝ) * n⌋₊) {k n}).toReal) atTop
        (𝓝 (stableDensityAt α (1 - (a : ℝ)) (lam * (1 - (a : ℝ)) - endValue a Y))) := by
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
        herr.add (((stableDensityAt_continuous (t := 1 - (a : ℝ)) hα).tendsto _).comp harg)
    refine (hnum.div hden hpin.ne').congr' ?_
    filter_upwards [hBpos] with n hn
    simp only [movingPrefixDensity, Pi.div_apply, k, ν, mul_div_mul_left _ _ hn.ne']
  · intro ε η hε hη
    have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨C, hC⟩ := hbound (1 / 2) ha
    exact movingBridge_terminalWindow_of_initial_bound μ θ x hθ B hBpos hdrift hinitial
      hpos ha ⟨C, hC.mono fun _ hn y => (hn y).2⟩ hε hη
  · exact fun hε hη => centeredStableBridgeLaw_terminalWindow hα lam hε hη

end BiconditionedTreesMaps.PropBridges
