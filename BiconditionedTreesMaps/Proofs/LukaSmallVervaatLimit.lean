module

public import BiconditionedTreesMaps.Proofs.LukaSmallVervaat
import BGW.ContinuumTrees.BrownianBridgeUniqueMinimum
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.VervaatComparison
import BGW.Skorokhod.VervaatContinuity
import BGW.Skorokhod.VervaatMeasurable

/-! Transfer from a Łukasiewicz bridge limit to an excursion limit. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Skorokhod BGW.ContinuumTrees
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace BiconditionedTreesMaps.LukaSmall

theorem ae_continuousAt_vervaatD_bridge :
    ∀ᵐ f ∂(BrownianD.bridgeD 1 : Measure (D 1 ℝ)), ContinuousAt vervaatD f := by
  rw [BrownianD.coe_bridgeD]
  simp only [NNReal.coe_one, one_smul]
  rw [ae_map_iff measurable_ofContinuous.aemeasurable (measurableSet_of_continuousAt vervaatD)]
  filter_upwards [BrownianBridge.ae_endpoints, BrownianBridge.ae_existsUnique_isMin,
    BrownianBridge.ae_firstMinimum_mem_Ioo] with g he huniq hint
  let f := ofContinuous (T := 1) g
  have hc : Continuous f := g.continuous
  have hl (t : unitInterval) : Function.leftLim f t = f t :=
    hc.continuousAt.continuousWithinAt.leftLim_eq
  have hmin (t : unitInterval)
      (ht : min (Function.leftLim f t) (f t) = ⨅ s, f s) : ∀ s, g t ≤ g s := by
    rw [hl, min_self] at ht
    intro s
    change f t ≤ f s
    exact ht.trans_le (ciInf_le (isBounded_range f).bddBelow s)
  obtain ⟨t, _, ht⟩ := huniq
  have hunique (s : unitInterval)
      (hs : min (Function.leftLim f s) (f s) = ⨅ u, f u) : s = vervaatTime f :=
    (ht s (hmin s hs)).trans (ht _ (hmin _ (min_leftLim_vervaatTime f))).symm
  have hint' : 0 < (vervaatTime f : ℝ) ∧ (vervaatTime f : ℝ) < 1 := by
    change 0 < (vervaatTime (ofContinuous g) : ℝ) ∧ (vervaatTime (ofContinuous g) : ℝ) < 1
    rw [vervaatTime_ofContinuous]
    exact hint
  exact (continuousAt_vervaatD (f := f) he.1 hc.continuousAt hunique hint' hc.continuousAt).1

theorem bridgeD_map_vervaatD :
    (BrownianD.bridgeD 1).map vervaatD = standardExcursionD := by
  apply Subtype.ext
  change Measure.map vervaatD (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) =
    Measure.map ofContinuous (StandardBrownianExcursion.law : Measure C(unitInterval, ℝ))
  rw [BrownianD.coe_bridgeD, StandardBrownianExcursion.law_eq_vervaatBridge]
  simp only [NNReal.coe_one, one_smul, BrownianBridge.coe_law, VervaatBridge.coe_law]
  rw [Measure.map_map measurable_vervaatD measurable_ofContinuous,
    Measure.map_map (measurable_vervaatD.comp measurable_ofContinuous) BrownianBridge.measurable_path,
    Measure.map_map measurable_ofContinuous VervaatBridge.measurable_path]
  congr 1
  funext ω
  exact vervaatD_ofContinuous _ ((BrownianBridge.path_zero ω).trans (BrownianBridge.path_one ω).symm)

theorem map_vervaatD_lukaBridgeLaw (θ : ℕ → ℝ≥0) (m k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (he : 0 < lukaExcursionTotal θ m k)
    (hb : 0 < lukaBridgeTotal θ m k) {B : ℝ} (hB : 0 < B) :
    (pmfProbability ((lukaBridgeLaw θ m k hb).map (fun w => stepPath w.val.val B))).map vervaatD =
      pmfProbability ((lukaExcursionLaw θ m k he).map (fun e => stepPath e.val.val.val B)) := by
  obtain ⟨_, hlaw⟩ := map_lukaVervaatRotate_eq_lukaExcursionLaw θ m k hk hkm he
  have hstep (w : LukaBridge m k) :
      vervaatD (stepPath w.val.val B) = stepPath (w.val.val.rotate (vervaatIndex w.val.val)) B := by
    apply vervaatD_stepPath _ hB
    refine ⟨w.val.val.length, ?_, le_rfl, ?_⟩
    · have hlen := w.val.property.1
      omega
    · rw [List.take_length, w.val.property.2.2]
      decide
  have hm : ((lukaBridgeLaw θ m k hb).map (fun w => stepPath w.val.val B)).map vervaatD =
      (lukaExcursionLaw θ m k he).map (fun e => stepPath e.val.val.val B) := by
    rw [PMF.map_comp, show vervaatD ∘ (fun w : LukaBridge m k => stepPath w.val.val B) =
        (fun x => stepPath x B) ∘ (fun w : LukaBridge m k => w.val.val.rotate (vervaatIndex w.val.val))
        from funext hstep, ← PMF.map_comp, hlaw, PMF.map_comp]
    rfl
  apply Subtype.ext
  exact (PMF.toMeasure_map vervaatD _ measurable_vervaatD).trans (congrArg PMF.toMeasure hm)

/-- Weak convergence of the rescaled bridge paths transfers to their excursion paths. -/
theorem tendsto_lukaExcursionLaw_of_tendsto_bridge (θ : ℕ → ℝ≥0) (K : ℕ → ℕ)
    (h : CompatibleLukaRows θ K) (B : ℕ → ℝ) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hb : ∀ n, 0 < lukaBridgeTotal θ (n + 1) (K n))
    (hlim : Tendsto (fun n => pmfProbability ((lukaBridgeLaw θ (n + 1) (K n) (hb n)).map
      (fun w => stepPath w.val.val (B n)))) atTop (𝓝 (BrownianD.bridgeD 1))) :
    Tendsto (fun n => pmfProbability ((lukaExcursionLaw θ (n + 1) (K n) (h n).2.2).map
      (fun e => stepPath e.val.val.val (B n)))) atTop (𝓝 standardExcursionD) := by
  rw [← bridgeD_map_vervaatD]
  refine (BGW.Probability.tendsto_map_of_ae_continuousAt hlim
    (fun _ => measurable_vervaatD.aemeasurable) ae_continuousAt_vervaatD_bridge).congr' ?_
  filter_upwards [hB] with n hn
  exact map_vervaatD_lukaBridgeLaw θ (n + 1) (K n) (h n).1 (h n).2.1 (h n).2.2 (hb n) hn

end BiconditionedTreesMaps.LukaSmall
