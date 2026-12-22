module

public import BiconditionedTreesMaps.Proofs.LukaPositiveBridgeGeometry
public import BiconditionedTreesMaps.Proofs.LukaPositiveMask
import BGW.MetricMeasure.WeakPerturbation

/-! The excursion path limit from nonleaf and mask prefix control. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability.WeightedBridge BGW.Probability.BridgeConvergence BGW.Skorokhod
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaPositive

open LukaSmall LukaBoundaryTransfer

private theorem toOuterMeasure_bind_map_le {A B C : Type*}
    (p : PMF A) (q : PMF B) (F : A → B → C) (U : Set A) (V : Set B) (W : Set C)
    (h : ∀ a b, F a b ∈ W → a ∈ U ∨ b ∈ V) :
    (p.bind fun a => q.map (F a)).toOuterMeasure W ≤ p.toOuterMeasure U + q.toOuterMeasure V := by
  classical
  have hv : q.toOuterMeasure V = ∑' a : A, p a * q.toOuterMeasure V := by
    rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, hv, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  simp only [PMF.toOuterMeasure_map_apply]
  by_cases ha : a ∈ U
  · simp only [Set.indicator_of_mem ha]
    have hq : q.toOuterMeasure (F a ⁻¹' W) ≤ 1 :=
      (measure_mono (subset_univ _)).trans_eq
        ((PMF.toOuterMeasure_apply_eq_one_iff q Set.univ).mpr (subset_univ _))
    calc
      _ ≤ p a * 1 := by gcongr
      _ ≤ _ := by simp
  · rw [Set.indicator_of_notMem ha]
    simp only [zero_add]
    have hq : q.toOuterMeasure (F a ⁻¹' W) ≤ q.toOuterMeasure V :=
      measure_mono (fun b hb => (h a b hb).resolve_left ha)
    gcongr

private theorem weak_of_distance_tail {A : ℕ → Type} [∀ j, Countable (A j)]
    {S : Type} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (p : ∀ j, PMF (A j)) (F : ∀ j, A j → S) (c : S)
    (h : ∀ ε > 0, Tendsto (fun j => (p j).toOuterMeasure {a | ε < dist (F j a) c}) atTop (𝓝 0)) :
    Tendsto (fun j => pmfProbability ((p j).map (F j))) atTop (𝓝 (pmfProbability (PMF.pure c))) := by
  let lukaPositivePathDiscrete (j : ℕ) : MeasurableSpace (A j) := ⊤
  let P (j : ℕ) := pmfProbability (p j)
  have he (G : ∀ j, A j → S) (j : ℕ) :
      (P j).map (G j) = pmfProbability ((p j).map (G j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact PMF.toMeasure_map _ _ (by fun_prop)
  have hc : Tendsto (fun j => (P j).map (fun _ => c)) atTop
      (𝓝 (pmfProbability (PMF.pure c))) := by
    refine tendsto_const_nhds.congr (fun j => ?_)
    rw [he (fun _ _ => c)]
    exact congrArg pmfProbability (PMF.map_const _ _).symm
  have hh (ε : ℝ) (hε : 0 < ε) : Tendsto (fun j =>
      (P j : Measure (A j)).real {a | ε < dist (F j a) c}) atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h ε hε)
    refine hh.congr (fun j => ?_)
    change ((p j).toOuterMeasure _).toReal = ((p j).toMeasure _).toReal
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
  simpa only [he] using BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P
    (F := F) (G := fun _ _ => c) (fun _ => by fun_prop) (fun _ => measurable_const) hh hc

/-- Uniform nonleaf prefix control together with mask concentration gives the
padded excursion path limit after discrete rotation. -/
theorem excursion_path_of_prefix_control {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) (hn : Tendsto n atTop atTop)
    (hp : ∀ j, 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1))
    {μ : ℝ} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hs' : ∀ j, s j = (K j : ℝ) - μ * (n j - K j : ℕ))
    (hres : ∀ η > 0, Tendsto (fun j =>
      (law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (hp j)).toOuterMeasure
      {a | ¬ NonleafPrefixBound a μ (s j) η}) atTop (𝓝 0))
    (hmask : ∀ η > 0, Tendsto (fun j =>
      (binaryMaskLaw (n j) (K j) (binaryMask_normalizer_pos _ _ (h j).2.1)).toOuterMeasure
      {l | ∃ i : Fin (n j + 1), η < |((K j : ℝ) * i.val / n j - position l.1 i) / s j|})
      atTop (𝓝 0)) :
    Tendsto (fun j => pmfProbability ((lukaExcursionLaw θ (n j) (K j) (h j).2.2).map
      (fun a => lukaExtendedPath a.val.val.val (positiveRowScale (s j))))) atTop
      (𝓝 (pmfProbability (PMF.pure lukaCondensationPath))) := by
  apply weak_of_distance_tail
  intro ε hε
  obtain ⟨η, hη, m, hm⟩ := exists_uniform_prefix_tolerance ε hε
  let b := η / (3 * (1 + |μ + 1|))
  have hb : 0 < b := div_pos hη (by positivity)
  have hbudget : 3 * (b + |μ + 1| * b) = η := by
    dsimp only [b]
    field_simp [show (1 : ℝ) + |μ + 1| ≠ 0 by positivity]
  have htail := (hres b hb).add (hmask b hb)
  rw [add_zero] at htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hn.eventually_ge_atTop m, hs.eventually_gt_atTop 0] with j hj hsj
  obtain ⟨hbj, hv⟩ := map_lukaVervaatRotate_eq_lukaExcursionLaw θ (n j) (K j) (h j).1
    (h j).2.1 (h j).2.2
  obtain ⟨_, hl, hh⟩ := lukaBridgeLaw_map_word_eq_separated θ (n j) (K j)
    (h j).1 (h j).2.1 hbj
  let R (w : List ℤ) := w.rotate (vervaatIndex w)
  let W := {w : List ℤ | ε < dist (lukaExtendedPath w (positiveRowScale (s j))) lukaCondensationPath}
  have hw : (lukaExcursionLaw θ (n j) (K j) (h j).2.2).map (fun e => e.val.val.val) =
      (law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (hp j)).bind (fun a =>
        (binaryMaskLaw (n j) (K j) hl).map (fun l => R (separatedLukaWord a l.1))) := by
    rw [← hv, show (fun w : LukaBridge (n j) (K j) => w.val.val.rotate (vervaatIndex w.val.val)) =
      R ∘ (fun w : LukaBridge (n j) (K j) => w.val.val) from rfl, ← PMF.map_comp, ← hh, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
  have hw' := congrArg (fun (v : PMF (List ℤ)) => v.toOuterMeasure W) hw
  rw [PMF.toOuterMeasure_map_apply] at hw'
  change (lukaExcursionLaw θ (n j) (K j) (h j).2.2).toOuterMeasure
    ((fun e : LukaExcursion (n j) (K j) => e.val.val.val) ⁻¹' W) ≤ _
  rw [hw']
  apply toOuterMeasure_bind_map_le
  intro a l har
  change ¬ NonleafPrefixBound a μ (s j) b ∨
    ∃ i : Fin (n j + 1), b < |((K j : ℝ) * i.val / n j - position l.1 i) / s j|
  by_contra! hbad
  obtain ⟨g, hg⟩ := hbad.1
  obtain ⟨g', hg', hgood⟩ := one_jump_prefix_separated a l g hsj (hs' j) hg hbad.2
  let w := separatedLukaWord a l.1
  have htree : IsTreeExcursion (R w) := isTreeExcursion_rotate_vervaatIndex
    (separatedLukaWord_mem_bridgeWords (h j).1 a l)
  have hlen : (R w).length = n j := by simp [R, w, separatedLukaWord]
  obtain ⟨g'', hgl, hrot⟩ := one_jump_prefix_rotate hg' (vervaatIndex w) hgood
  have hdist := hm (R w) (s j) (by rwa [hlen]) htree hsj
    ⟨g'', hgl, fun i hi => (hrot i hi).trans_eq hbudget⟩
  have hlt : ε < dist (lukaExtendedPath (R w) (s j)) lukaCondensationPath := by
    simpa only [W, Set.mem_ofPred_eq, positiveRowScale, hsj, ↓reduceIte] using har
  exact hlt.not_ge hdist

end BiconditionedTreesMaps.LukaPositive
