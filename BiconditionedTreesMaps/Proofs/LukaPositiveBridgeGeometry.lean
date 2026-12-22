module

public import BiconditionedTreesMaps.Proofs.LukaPositiveTransfer
import BiconditionedTreesMaps.Proofs.LukaSmallTimeChange
import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump
import BGW.Probability.SkorokhodRepresentationLift
import Mathlib.MeasureTheory.Integral.Indicator

/-! Prefix estimates from convergence to the centered one-jump bridge. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.WeightedBridge BGW.Probability.BridgeConvergence
open BGW.Probability.OneLargeJump BGW.Skorokhod Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaPositive

/-- An aligned approximation to a centered one-jump bridge gives a one-jump
estimate at every lattice prefix. -/
theorem one_jump_prefix_of_aligned_bridge {m x : ℕ} (a : Bridge m x) (hm : 0 < m)
    {μ e s : ℝ} (he : 0 < e) (hscale : s = e + 1) (hex : e = (x : ℝ) - μ * m)
    {v : unitInterval} (hv : 0 < (v : ℝ)) (σ : TimeChange 1) {E F : ℝ}
    (hdisp : ∀ t, |(σ t : ℝ) - t| ≤ E)
    (htime : ∀ t, |movingWalkPath x e m (extendIncrements a.val) (σ t) -
      ((if (v : ℝ) ≤ t then 1 else 0) - (t : ℝ))| ≤ F) :
    ∃ g : Fin m, ∀ i ≤ m, |(∑ k : Fin m with k.val < i, (a.val k : ℝ)) / s -
      ((if g.val < i then 1 else 0) + μ * i / s)| ≤ F + E + 1 / s := by
  let z := (m : ℝ) * (σ v : ℝ)
  let c := ⌈z⌉₊
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hvσ : 0 < (σ v : ℝ) := by
    have hh := σ.strictMono (show (⊥ : unitInterval) < v from hv)
    rwa [OrderIso.map_bot] at hh
  have hc : 0 < c := by
    change 0 < ⌈z⌉₊
    rw [Nat.lt_ceil, Nat.cast_zero]
    exact mul_pos hm' hvσ
  have hcm : c ≤ m :=
    Nat.ceil_le.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (σ v).2.2 hm'.le)
  let g : Fin m := ⟨c - 1, by omega⟩
  refine ⟨g, ?_⟩
  intro i hi
  let u : unitInterval := ⟨(i : ℝ) / m, by
    refine ⟨by positivity, (div_le_one hm').mpr (Nat.cast_le.mpr hi)⟩⟩
  let t := σ.symm u
  have hu : σ t = u := σ.apply_symm_apply u
  have htu : |(u : ℝ) - t| ≤ E := by simpa only [hu] using hdisp t
  have hvt : (v : ℝ) ≤ t ↔ g.val < i := by
    have hh : v ≤ t ↔ σ v ≤ u := by rw [← hu]; exact σ.le_iff_le.symm
    change v ≤ t ↔ c - 1 < i
    rw [hh]
    have hci : c - 1 < i ↔ c ≤ i := by omega
    rw [hci, Nat.ceil_le]
    change (σ v : ℝ) ≤ (i : ℝ) / m ↔ (m : ℝ) * (σ v : ℝ) ≤ i
    rw [le_div_iff₀ hm', mul_comm (σ v : ℝ)]
  let j : Fin (m + 1) := ⟨i, by omega⟩
  have hfloor : j.val = ⌊(m : ℝ) * (u : ℝ)⌋₊ := by
    change i = ⌊(m : ℝ) * ((i : ℝ) / m)⌋₊
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hm'.ne', Nat.floor_natCast]
  let P := ∑ k : Fin m with k.val < i, (a.val k : ℝ)
  have hpos : (position a j : ℝ) = P := by
    unfold position P
    push_cast
    rfl
  have hp := htime t
  rw [hu, LukaSmall.movingWalkPath_bridge_apply a e u j hfloor, hpos] at hp
  simp only [hvt, sub_div] at hp
  let D : ℝ := if g.val < i then 1 else 0
  have hD : |D| ≤ 1 := by dsimp [D]; split <;> norm_num
  have hlin : P / e - (D + μ * i / e) =
      (P / e - (x : ℝ) * (u : ℝ) / e - (D - (t : ℝ))) + ((u : ℝ) - t) := by
    dsimp only [u]
    field_simp [he.ne', hm'.ne']
    linear_combination - (i : ℝ) * hex
  have hh : |P / e - (D + μ * i / e)| ≤ F + E := by
    rw [hlin]
    exact (abs_add_le _ _).trans (add_le_add hp htu)
  have hs : 0 < s := by linarith
  have hf : 0 ≤ F + E := (abs_nonneg _).trans hh
  have hratio : 0 ≤ e / s := div_nonneg he.le hs.le
  have hratio' : e / s ≤ 1 := (div_le_one hs).mpr (by linarith)
  have halg : P / s - (D + μ * i / s) =
      (e / s) * (P / e - (D + μ * i / e)) - D * (1 / s) := by
    field_simp [he.ne', hs.ne']
    linear_combination -D * hscale
  change |P / s - (D + μ * i / s)| ≤ _
  rw [halg]
  calc
    _ ≤ |e / s| * |P / e - (D + μ * i / e)| + |D| * |1 / s| := by
      simpa only [abs_mul] using abs_sub ((e / s) * (P / e - (D + μ * i / e))) (D * (1 / s))
    _ ≤ 1 * (F + E) + 1 * (1 / s) := by
      rw [abs_of_nonneg hratio, abs_of_nonneg (one_div_nonneg.mpr hs.le)]
      exact add_le_add (mul_le_mul hratio' hh (abs_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_right hD (one_div_nonneg.mpr hs.le))
    _ = _ := by ring

/-- Uniform nonleaf prefix control at the original scale, with a single jump
whose location may depend on the sampled bridge. -/
def NonleafPrefixBound {m x : ℕ} (a : Bridge m x) (μ s η : ℝ) : Prop :=
  ∃ g : Fin m, ∀ i ≤ m, |(∑ k : Fin m with k.val < i, (a.val k : ℝ)) / s -
    ((if g.val < i then 1 else 0) + μ * i / s)| ≤ η

/-- Weak convergence to the centered one-jump bridge implies uniform
nonleaf prefix control in probability. -/
theorem tendsto_nonleaf_prefix_bad_of_bridgeLimit {m x : ℕ → ℕ}
    (p : ∀ j, PMF (Bridge (m j) (x j))) {μ : ℝ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (hm : ∀ᶠ j in atTop, 0 < m j)
    (hex : ∀ j, s j - 1 = (x j : ℝ) - μ * m j)
    (hp : Tendsto (fun j => pmfProbability ((p j).map (fun a =>
      movingWalkPath (x j) (positiveRowScale (s j - 1)) (m j) (extendIncrements a.val))))
      atTop (𝓝 uniformJumpCenteredBridge)) :
    ∀ η > 0, Tendsto (fun j => (p j).toOuterMeasure {a | ¬ NonleafPrefixBound a μ (s j) η})
      atTop (𝓝 0) := by
  intro η hη
  let A (j : ℕ) := Bridge (m j) (x j)
  let lukaPositiveDiscrete (j : ℕ) : MeasurableSpace (A j) := ⊤
  let P (j : ℕ) := pmfProbability (p j)
  let F (j : ℕ) (a : A j) :=
    movingWalkPath (x j) (positiveRowScale (s j - 1)) (m j) (extendIncrements a.val)
  let ν : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  let f (v : unitInterval) := driftPath 1 (oneJumpPath 1 (v : ℝ))
  have hf : Measurable f := (measurable_driftPath 1).comp
    ((measurable_oneJumpPath 1).comp continuous_subtype_val.measurable)
  have heq : ν.map f = uniformJumpCenteredBridge := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, uniformJumpCenteredBridge]
    rw [oneJumpBridgeLaw_toMeasure, Measure.map_map
      (measurable_driftPath 1) (show Measurable (fun v : unitInterval => oneJumpPath 1 (v : ℝ)) from
        (measurable_oneJumpPath 1).comp continuous_subtype_val.measurable)]
    rfl
  have hp' : Tendsto (fun j => (P j).map (F j)) atTop (𝓝 (ν.map f)) := by
    rw [heq]
    refine hp.congr (fun j => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    exact (PMF.toMeasure_map _ _ (measurable_of_countable _)).symm
  obtain ⟨τ, X, hX, hXlaw, hVlaw, hconv⟩ :=
    BGW.Probability.exists_representation_with_lift (fun j => (P j).map (F j)) ν f hf hp'
  let Ω := unitInterval × unitInterval
  let M : Measure Ω := τ
  have hEmb (j : ℕ) : MeasurableEmbedding (F j) := by
    have hpos : positiveRowScale (s j - 1) ≠ 0 := by unfold positiveRowScale; split <;> positivity
    exact ⟨LukaSmall.movingWalkPath_bridge_injective hpos, measurable_of_countable _,
      fun E _ => ((Set.to_countable E).image _).measurableSet⟩
  let lukaPositiveNonempty (j : ℕ) : Nonempty (A j) := ⟨(p j).support_nonempty.choose⟩
  let Z (j : ℕ) := (hEmb j).invFun ∘ X j
  have hZ (j : ℕ) : Measurable (Z j) := (hEmb j).measurable_invFun.comp (hX j)
  have hZlaw (j : ℕ) : M.map (Z j) = (p j).toMeasure := by
    rw [← Measure.map_map (hEmb j).measurable_invFun (hX j), hXlaw,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map (hEmb j).measurable_invFun (hEmb j).measurable]
    have hleft : (hEmb j).invFun ∘ F j = id := funext (hEmb j).leftInverse_invFun
    rw [hleft, Measure.map_id]
    rfl
  have hZX (j : ℕ) : ∀ᵐ ω ∂M, F j (Z j ω) = X j ω := by
    have hR : ∀ᵐ y ∂M.map (X j), F j ((hEmb j).invFun y) = y := by
      rw [hXlaw, ProbabilityMeasure.toMeasure_map]
      exact (ae_map_iff (hEmb j).measurable.aemeasurable
        (measurableSet_eq_fun ((hEmb j).measurable.comp (hEmb j).measurable_invFun)
          measurable_id)).mpr (Eventually.of_forall fun a =>
            congrArg (F j) ((hEmb j).leftInverse_invFun a))
    exact ae_of_ae_map (hX j).aemeasurable hR
  have hV : ∀ᵐ ω : Ω ∂M, 0 < (ω.2 : ℝ) := by
    have hv : ∀ᵐ v : unitInterval ∂M.map Prod.snd, 0 < (v : ℝ) := by
      rw [hVlaw]
      change ∀ᵐ v : unitInterval ∂volume, 0 < (v : ℝ)
      filter_upwards [show ∀ᵐ v : unitInterval ∂volume, v ≠ 0 by simp [ae_iff, measure_singleton]]
        with v hv
      exact lt_of_le_of_ne v.2.1 (fun hz => hv (Subtype.ext hz.symm))
    exact ae_of_ae_map measurable_snd.aemeasurable hv
  let Bad (j : ℕ) := {a : A j | ¬ NonleafPrefixBound a μ (s j) η}
  have hGood : ∀ᵐ ω ∂M, ∀ᶠ j in atTop, ω ∉ Z j ⁻¹' Bad j := by
    filter_upwards [hconv, ae_all_iff.mpr hZX, hV] with ω hw hz hv
    have hh : Tendsto (fun j => F j (Z j ω)) atTop (𝓝 (f ω.2)) :=
      hw.congr (fun j => (hz j).symm)
    obtain ⟨σ, hdisp, hpath⟩ := tendsto_iff_exists_timeChange.mp hh
    have h3 : 0 < η / 3 := by positivity
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hs
    filter_upwards [hm, hs.eventually_gt_atTop 1,
      hdisp.eventually (gt_mem_nhds h3), hpath.eventually (gt_mem_nhds h3),
      hinv.eventually (gt_mem_nhds h3)] with j hjm hjs hjd hjp hji
    have hpos : 0 < s j - 1 := sub_pos.mpr hjs
    have hd (t : unitInterval) : |(σ j t : ℝ) - t| ≤ η / 3 := by
      have hb : BddAbove (range fun t : unitInterval => |(σ j t : ℝ) - t|) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨u, rfl⟩
        exact abs_le.mpr ⟨by linarith [(σ j u).2.1, u.2.2],
          by linarith [(σ j u).2.2, u.2.1]⟩
      exact (le_ciSup hb t).trans hjd.le
    have htime (t : unitInterval) : |movingWalkPath (x j) (s j - 1) (m j)
        (extendIncrements (Z j ω).val) (σ j t) -
        ((if (ω.2 : ℝ) ≤ t then 1 else 0) - (t : ℝ))| ≤ η / 3 := by
      have hb : BddAbove (range fun t => dist ((F j (Z j ω)) (σ j t)) (f ω.2 t)) := by
        simpa only [dist_comm] using bddAbove_range_dist (f ω.2) (F j (Z j ω)) (σ j)
      have hh := (le_ciSup hb t).trans hjp.le
      simpa only [Real.dist_eq, F, positiveRowScale, hpos, ↓reduceIte, f, driftPath_apply,
        oneJumpPath_apply, one_mul] using hh
    obtain ⟨g, hg⟩ := one_jump_prefix_of_aligned_bridge (Z j ω) hjm hpos
      (by ring) (hex j) hv (σ j) hd htime
    simp only [Set.mem_preimage, Bad, Set.mem_ofPred_eq, not_not]
    refine ⟨g, fun i hi => (hg i hi).trans ?_⟩
    change 1 / s j < η / 3 at hji
    linarith
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := M) (A := ∅) MeasurableSet.empty
    (fun j => MeasurableSet.of_discrete.preimage (hZ j))
    (hGood.mono (fun _ hw => hw.mono (fun _ h => by simpa using h)))
  rw [measure_empty] at ht
  refine ht.congr (fun j => ?_)
  rw [← Measure.map_apply (hZ j) MeasurableSet.of_discrete, hZlaw,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]

end BiconditionedTreesMaps.LukaPositive
