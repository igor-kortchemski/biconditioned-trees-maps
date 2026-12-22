module

public import BiconditionedTreesMaps.Proofs.MapsStableSkew
import BGW.RandomMaps.MapComputation
import BGW.Combinatorics.Dissection.MomentConvergence

/-! Diameter bounds from labels of the BDG/JS mobile. -/

public section

set_option autoImplicit false

open BGW.PlaneTree BGW.RandomMaps BGW.MetricMeasure
open BGW.Combinatorics.Dissection
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BiconditionedTreesMaps.MapsStable

/-- The diameter of the whole metric carrier of a measured map. -/
noncomputable def mapDiameter (X : MeasuredGHSpace.{0}) : ℝ :=
  ghDiam X.underlyingGH

/-- Diameter is continuous for the measured Gromov–Hausdorff–Prokhorov topology. -/
theorem continuous_mapDiameter : Continuous mapDiameter :=
  lipschitzWith_ghDiam.continuous.comp MeasuredGHSpace.continuous_underlyingGH

/-- Spatial rescaling multiplies the diameter by the same factor. -/
theorem mapDiameter_scale (c : ℝ) (hc : 0 < c) (X : MeasuredGHSpace.{0}) :
    mapDiameter (MeasuredGHSpace.scale c hc X) = c * mapDiameter X := by
  induction X using Quotient.inductionOn with
  | _ X =>
    change mapDiameter (MeasuredGHSpace.scale c hc (toMeasuredGHSpace X)) =
      c * mapDiameter (toMeasuredGHSpace X)
    simp only [mapDiameter, MeasuredGHSpace.scale_toMeasuredGHSpace,
      MeasuredGHSpace.underlyingGH_toMeasuredGHSpace, ghDiam_toGHSpace]
    let r : Set.Ioi (0 : ℝ) := ⟨c, hc⟩
    change Metric.diam (Set.univ : Set (ScaledMetric r X)) =
      c * Metric.diam (Set.univ : Set X)
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (mul_nonneg hc.le Metric.diam_nonneg)
      intro u _ v _
      obtain ⟨x, rfl⟩ := (ScaledMetric.equiv r X).surjective u
      obtain ⟨y, rfl⟩ := (ScaledMetric.equiv r X).surjective v
      change dist (ScaledMetric.toScaled r x) (ScaledMetric.toScaled r y) ≤ _
      rw [ScaledMetric.dist_toScaled]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) hc.le
    · rw [← le_div_iff₀' hc]
      apply Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hc.le)
      intro x _ y _
      rw [le_div_iff₀ hc, mul_comm, ← ScaledMetric.dist_toScaled r]
      exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

private theorem mapSimpleGraph_eq_rotationGraph {m : ℕ} (R : BDGJSRotationSystem m) :
    mapSimpleGraph R = mapsRotationGraph R := by
  ext v w
  rw [mapSimpleGraph_adj]
  rfl

/-- The absolute difference between two shifted leaf labels bounds the unpointed
map diameter from below. -/
theorem abs_shiftedLeafLabel_sub_le_mapDiameter {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T ε).val)
    (u v : LeafVertex T.val.tree) :
    |(shiftedLabel T.val u.val : ℝ) - (shiftedLabel T.val v.val : ℝ)| ≤
      mapDiameter (mapSpace (MapsRootedMap.ofRaw R.forgetPoint)) := by
  obtain ⟨e, he⟩ := bdgjs_shiftedLabel_eq_dist hn T ε R hR
  have hm (w : LeafVertex T.val.tree) :
      (shiftedLabel T.val w.val : ℝ) =
        ((mapsRotationGraph R.rotation).dist (e w).val R.point : ℝ) := by
    rw [← mapSimpleGraph_eq_rotationGraph]
    exact_mod_cast he w
  let R₀ : RawOrientedRootedMap (n - 1) := ⟨R.rotation, R.rootDart⟩
  have hforget : R.forgetPoint = R₀ := by
    have hη (P : RawOrientedRootedMap (n - 1)) : P = ⟨P.rotation, P.rootDart⟩ := by cases P; rfl
    rw [hη R.forgetPoint, RawOrientedPointedMap.forgetPoint_rotation,
      RawOrientedPointedMap.forgetPoint_rootDart]
  let S := rawMapSpace R₀
  let x : S := (e u).val
  let y : S := (e v).val
  let o : S := R.point
  have hx : (shiftedLabel T.val u.val : ℝ) = dist x o := hm u
  have hy : (shiftedLabel T.val v.val : ℝ) = dist y o := hm v
  rw [hx, hy, hforget]
  change _ ≤ mapDiameter (toMeasuredGHSpace S)
  unfold mapDiameter
  rw [MeasuredGHSpace.underlyingGH_toMeasuredGHSpace, ghDiam_toGHSpace]
  exact (abs_dist_sub_le x y o).trans
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))

/-- The absolute value of a local bridge at a child index bounds the
diameter of the map obtained by forgetting the distinguished point. -/
theorem abs_labelBridgeAt_le_mapDiameter {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool)
    (u : InternalVertex T.val.tree) (i : Fin (outdegree u.val)) :
    |((labelBridgeAt T.val u).value i.succ : ℝ)| ≤
      mapDiameter (mapSpace ((mapsRootedEquivBGW _).symm
        (forgetPoint (bdgjsMap hn T ε).val))) := by
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective (bdgjsMap hn T ε).val
  rw [← hR, forgetPoint_ofRaw, mapsRootedEquivBGW_symm_ofRaw]
  let L := T.val
  let v := childVertex u.val i
  let a := bdgjsWhiteContourLeaf L (L.tree.dfsEquiv.symm v)
  let b := bdgjsWhiteContourLeaf L (L.tree.dfsEquiv.symm u.val)
  have ha : L.label a.val = L.label v :=
    (bdgjs_whiteContour_label L _).trans (congrArg L.label (L.tree.dfsEquiv.apply_symm_apply v))
  have hb : L.label b.val = L.label u.val :=
    (bdgjs_whiteContour_label L _).trans
      (congrArg L.label (L.tree.dfsEquiv.apply_symm_apply u.val))
  have he : (labelBridgeAt L u).value i.succ = shiftedLabel L a.val - shiftedLabel L b.val := by
    rw [shiftedLabel_sub, ha, hb]
    exact (labelBridgeAt_value L u).2 i
  have he' : ((labelBridgeAt L u).value i.succ : ℝ) =
      (shiftedLabel L a.val : ℝ) - (shiftedLabel L b.val : ℝ) := by exact_mod_cast he
  change |((labelBridgeAt L u).value i.succ : ℝ)| ≤ _
  rw [he']
  exact abs_shiftedLeafLabel_sub_le_mapDiameter hn T ε R hR a b

/-- Uniformly positive diameter tails at arbitrarily large thresholds exclude
weak convergence to a deterministic measured space. -/
theorem not_tendsto_diracProba_of_diameterTail (μ : ℕ → MapLaw)
    (htail : ∀ R > 0, ∃ p : ℝ≥0∞, 0 < p ∧
      ∃ᶠ j in atTop, p ≤ (μ j : Measure _) {X | R ≤ mapDiameter X})
    (X : MeasuredGHSpace.{0}) :
    ¬ Tendsto μ atTop (𝓝 (diracProba X)) :=
  not_tendsto_diracProba_of_statisticTail μ mapDiameter continuous_mapDiameter htail X

end BiconditionedTreesMaps.MapsStable
