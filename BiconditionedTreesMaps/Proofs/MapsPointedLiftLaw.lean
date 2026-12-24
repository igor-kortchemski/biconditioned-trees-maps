module

public import BiconditionedTreesMaps.Proofs.MapsPointedLift
public import BiconditionedTreesMaps.Defs.MapsGeometry
public import LevyMaps.Statements.MapDefinitions

/-! Laws and geometric statistics of uniformly pointed rooted maps. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory BGW.MetricMeasure BGW.RandomMaps
open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps.MapsTransfer

local instance mapsPointedLiftLawMeasurableSpace (m : ℕ) :
    MeasurableSpace (OrientedRootedPointedBipartiteMap m) := ⊤

private def rootedOfPointed {m : ℕ} (P : LevyMaps.PointedMap m) : MapsRootedMap m :=
  (mapsRootedEquivBGW m).symm (forgetPoint P)

private theorem toBGW_rootedOfPointed {m : ℕ} (P : LevyMaps.PointedMap m) :
    (rootedOfPointed P).toBGW = forgetPoint P :=
  (mapsRootedEquivBGW m).apply_symm_apply (forgetPoint P)

private theorem faceDegrees_rootedOfPointed {m : ℕ} (P : LevyMaps.PointedMap m) :
    LevyMaps.faceDegrees P = (mapHalfDegrees (rootedOfPointed P)).map (fun k => 2 * k) := by
  obtain ⟨R, rfl⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective P
  classical
  unfold LevyMaps.faceDegrees rootedOfPointed
  rw [OrientedRootedPointedBipartiteMap.elim_ofRaw, forgetPoint_ofRaw,
    mapsRootedEquivBGW_symm_ofRaw, mapHalfDegrees_ofRaw]
  simp only [RawOrientedPointedMap.forgetPoint_rotation]
  unfold LevyMaps.rawFaceDegrees rawHalfDegrees
  rw [Multiset.map_map]
  apply Multiset.map_congr (Multiset.ext.mpr (fun a => by simp))
  intro f _
  change faceDegree f = 2 * (faceDegree f / 2)
  obtain ⟨k, hk, hdeg⟩ := (mapHalfDegrees_spec_ofRaw
    (⟨R.rotation, R.rootDart⟩ : RawOrientedRootedMap m)).1 f
  rw [hdeg]
  omega


private theorem vertexCount_rootedOfPointed {m : ℕ}
    (P : LevyMaps.PointedMap m) :
    mapsVertexCount (rootedOfPointed P) = orientedVertexCount P := by
  rw [mapsVertexCount_eq_BGW]
  rw [show mapsRootedEquivBGW m (rootedOfPointed P) = forgetPoint P from
    (mapsRootedEquivBGW m).apply_symm_apply (forgetPoint P)]
  obtain ⟨R, rfl⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective P
  rw [forgetPoint_ofRaw, unpointedVertexCount_ofRaw, orientedVertexCount_ofRaw,
    RawOrientedPointedMap.forgetPoint_rotation]

private theorem orientedVertexCount_eq_of_faceDegrees {m : ℕ}
    {P Q : LevyMaps.PointedMap m}
    (h : LevyMaps.faceDegrees P = LevyMaps.faceDegrees Q) :
    orientedVertexCount P = orientedVertexCount Q := by
  obtain ⟨R, rfl⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective P
  obtain ⟨S, rfl⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective Q
  classical
  unfold LevyMaps.faceDegrees at h
  rw [OrientedRootedPointedBipartiteMap.elim_ofRaw,
    OrientedRootedPointedBipartiteMap.elim_ofRaw] at h
  rw [orientedVertexCount_ofRaw, orientedVertexCount_ofRaw]
  have hc := congrArg Multiset.card h
  have hcR : (LevyMaps.rawFaceDegrees R).card =
      Nat.card (OrbitClass (facePerm R.rotation)) := by
    simp [LevyMaps.rawFaceDegrees, ← Nat.card_eq_fintype_card]
  have hcS : (LevyMaps.rawFaceDegrees S).card =
      Nat.card (OrbitClass (facePerm S.rotation)) := by
    simp [LevyMaps.rawFaceDegrees, ← Nat.card_eq_fintype_card]
  rw [hcR, hcS] at hc
  have hR := R.rotation.genus_zero
  have hS := S.rotation.genus_zero
  rw [← mapsFacePerm_eq] at hR hS
  omega

private noncomputable def pointingPMF {n K : ℕ} (M : MapsRootedCell n K) :
    PMF (LevyMaps.PointedMap (n - 1)) :=
  BGW.RandomMaps.bdgjsUniformPointPMF (n - 1) M.val.toBGW

private theorem uniformPoint_apply {n K : ℕ} (M : MapsRootedCell n K)
    (P : LevyMaps.PointedMap (n - 1)) :
    pointingPMF M P = (by
      classical
      exact if forgetPoint P = M.val.toBGW then (K + 1 : ℝ≥0∞)⁻¹ else 0) := by
  exact BGW.RandomMaps.bdgjsUniformPointPMF_apply (mapsRootedCellEquivBGW n K M) P

private theorem pointedLift_apply_singleton {n K : ℕ} (p : PMF (MapsRootedCell n K))
    (P : LevyMaps.PointedMap (n - 1)) :
    pointedLift p {P} =
      if h : orientedVertexCount P = K + 1 then
        p ⟨rootedOfPointed P, by rw [vertexCount_rootedOfPointed, h]⟩ * (K + 1 : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  rw [pointedLift, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  refine (PMF.bind_apply (p := p) (f := fun M : MapsRootedCell n K =>
    (pointingPMF M :
      PMF (LevyMaps.PointedMap (n - 1)))) (b := P)).trans ?_
  rw [tsum_fintype]
  split_ifs with h
  · let M : MapsRootedCell n K :=
      ⟨rootedOfPointed P, by rw [vertexCount_rootedOfPointed, h]⟩
    rw [Finset.sum_eq_single M]
    · rw [uniformPoint_apply, ite_eq_left]
      change forgetPoint P = (rootedOfPointed P).toBGW
      exact (toBGW_rootedOfPointed P).symm
    · intro N _ hNM
      rw [uniformPoint_apply, ite_eq_right, mul_zero]
      intro hPN
      apply hNM
      apply Subtype.ext
      apply MapsRootedMap.toBGW_injective
      change N.val.toBGW = (rootedOfPointed P).toBGW
      exact hPN.symm.trans (toBGW_rootedOfPointed P).symm
    · simp
  · apply Finset.sum_eq_zero
    intro M _
    rw [uniformPoint_apply, ite_eq_right, mul_zero]
    intro hPM
    apply h
    calc
      orientedVertexCount P = mapsVertexCount (rootedOfPointed P) :=
        (vertexCount_rootedOfPointed P).symm
      _ = unpointedVertexCount (mapsRootedEquivBGW (n - 1) (rootedOfPointed P)) :=
        mapsVertexCount_eq_BGW _
      _ = unpointedVertexCount (forgetPoint P) :=
        congrArg unpointedVertexCount
          ((mapsRootedEquivBGW (n - 1)).apply_symm_apply (forgetPoint P))
      _ = unpointedVertexCount M.val.toBGW := by rw [hPM]
      _ = mapsVertexCount M.val := (mapsVertexCount_eq_BGW M.val).symm
      _ = K + 1 := M.2

private theorem mapSimpleGraph_eq_mapsRotationGraph {m : ℕ} (R : BDGJSRotationSystem m) :
    mapSimpleGraph R = mapsRotationGraph R := by
  ext v w
  rw [mapSimpleGraph_adj]
  rfl

private theorem uniformPMF_apply_pointedLift {X : Type*} [Fintype X] [Nonempty X] (x : X) :
    (uniformPMF : PMF X) x = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  simp [uniformPMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply]

private theorem rawMapSpace_forgetPoint {m : ℕ} (R : RawOrientedPointedMap m) :
    toMeasuredGHSpace (LevyMaps.rawMapSpace R) =
      toMeasuredGHSpace (BiconditionedTreesMaps.rawMapSpace R.forgetPoint) := by
  classical
  let R₀ : RawOrientedRootedMap m := ⟨R.rotation, R.rootDart⟩
  have hR : R.forgetPoint = R₀ := by
    have hη (P : RawOrientedRootedMap m) : P = ⟨P.rotation, P.rootDart⟩ := by
      cases P
      rfl
    rw [hη R.forgetPoint, RawOrientedPointedMap.forgetPoint_rotation,
      RawOrientedPointedMap.forgetPoint_rootDart]
  rw [hR, MeasuredGHSpace.toMeasuredGHSpace_eq_iff]
  let e : LevyMaps.MapVertex R ≃ OrbitClass R₀.rotation.vertex :=
    { toFun := fun u => u.orbit
      invFun := fun v => ⟨v⟩
      left_inv := fun u => by cases u; rfl
      right_inv := fun v => rfl }
  let I : LevyMaps.rawMapSpace R ≃ᵢ BiconditionedTreesMaps.rawMapSpace R₀ :=
    { toEquiv := e
      isometry_toFun := Isometry.of_dist_eq fun u v => by
        change ((mapsRotationGraph R₀.rotation).dist (e u) (e v) : ℝ) =
          ((mapSimpleGraph R.rotation).dist u.orbit v.orbit : ℝ)
        rw [mapSimpleGraph_eq_mapsRotationGraph]
        rfl }
  refine ⟨I, ?_⟩
  let _ : Fintype (LevyMaps.MapVertex R) := LevyMaps.MapVertex.instFintype R
  let _ : Fintype (LevyMaps.rawMapSpace R) := LevyMaps.MapVertex.instFintype R
  let _ : Fintype (OrbitClass R₀.rotation.vertex) :=
    Fintype.ofFinite (OrbitClass R₀.rotation.vertex)
  let _ : Fintype (BiconditionedTreesMaps.rawMapSpace R₀) :=
    Fintype.ofFinite (OrbitClass R₀.rotation.vertex)
  let _ : Nonempty (OrbitClass R₀.rotation.vertex) := mapsRawVertexNonempty R₀
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply I.continuous.measurable (MeasurableSet.singleton b)]
  have hpre : I ⁻¹' {b} = {I.symm b} := by
    ext x
    exact I.eq_symm_apply.symm
  rw [hpre]
  unfold LevyMaps.rawMapSpace BiconditionedTreesMaps.rawMapSpace pmfLaw
  unfold CompactMeasuredSpace.of
  simp only [ProbabilityMeasure.coe_mk]
  change (Measure.uniformOfFinset (Finset.univ : Finset (LevyMaps.MapVertex R)))
      {(I.symm b : LevyMaps.MapVertex R)} =
    (@PMF.toMeasure _ (@borel _ (mapsRawVertexMetric R₀).toUniformSpace.toTopologicalSpace)
      (uniformPMF : PMF (OrbitClass R₀.rotation.vertex))) {(b : OrbitClass R₀.rotation.vertex)}
  refine (Measure.uniformOfFinset_apply_singleton
    (s := (Finset.univ : Finset (LevyMaps.MapVertex R))) (I.symm b)).trans ?_
  refine (ite_eq_left (Finset.mem_univ (I.symm b : LevyMaps.MapVertex R))).trans ?_
  change (Fintype.card (LevyMaps.MapVertex R) : ℝ≥0∞)⁻¹ = _
  refine (congrArg (fun k : ℕ => (k : ℝ≥0∞)⁻¹) (Fintype.card_congr e)).trans ?_
  exact ((PMF.toMeasure_apply_singleton _ _ (isClosed_singleton.measurableSet :
      MeasurableSet ({b} : Set (BiconditionedTreesMaps.rawMapSpace R₀)))).trans
    (uniformPMF_apply_pointedLift (b : OrbitClass R₀.rotation.vertex))).symm

private theorem mapSpace_rootedOfPointed {m : ℕ} (P : LevyMaps.PointedMap m) :
    LevyMaps.mapSpace P = BiconditionedTreesMaps.mapSpace (rootedOfPointed P) := by
  obtain ⟨R, rfl⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective P
  unfold LevyMaps.mapSpace rootedOfPointed
  rw [OrientedRootedPointedBipartiteMap.elim_ofRaw, forgetPoint_ofRaw,
    mapsRootedEquivBGW_symm_ofRaw]
  exact rawMapSpace_forgetPoint R

private theorem pointingPMF_map_eq_pure {n K : ℕ} (M : MapsRootedCell n K)
    {Y : Type*} (f : LevyMaps.PointedMap (n - 1) → Y) (y : Y)
    (hf : ∀ P, forgetPoint P = M.val.toBGW → f P = y) :
    (pointingPMF M).map f = PMF.pure y := by
  classical
  let _ : Fintype (LevyMaps.PointedMap (n - 1)) :=
    @Fintype.ofFinite _ (OrientedRootedPointedBipartiteMap.instFinite (n - 1))
  ext X
  rw [PMF.map_apply, tsum_fintype]
  have hterm (P : LevyMaps.PointedMap (n - 1)) :
      (if X = f P then pointingPMF M P else 0) =
        if X = y then pointingPMF M P else 0 := by
    by_cases hP : forgetPoint P = M.val.toBGW
    · rw [hf P hP]
    · have hz : pointingPMF M P = 0 := by
        rw [uniformPoint_apply, ite_eq_right]
        exact hP
      simp [hz]
  simp_rw [hterm]
  by_cases hX : X = y
  · subst X
    simp only [eq_self, ite_true, PMF.pure_apply_self]
    exact (tsum_fintype (f := fun P : LevyMaps.PointedMap (n - 1) =>
      pointingPMF M P)).symm.trans (PMF.tsum_coe _)
  · simp [PMF.pure_apply, hX]

private theorem cell_two_le_n {n K : ℕ} (M : MapsRootedCell n K) : 2 ≤ n := by
  obtain ⟨R, _⟩ := Quotient.exists_rep M.val
  have h := R.rootDart.isLt
  omega

private theorem cell_K_le_n {n K : ℕ} (M : MapsRootedCell n K) : K ≤ n := by
  classical
  obtain ⟨R, hR⟩ := Quotient.exists_rep M.val
  change MapsRootedMap.ofRaw R = M.val at hR
  have hv := M.2
  rw [← hR] at hv
  change Nat.card (OrbitClass R.rotation.vertex) = K + 1 at hv
  have hc := mapHalfDegrees_card M
  rw [← hR, mapHalfDegrees_ofRaw] at hc
  have he := R.rotation.genus_zero
  rw [← mapsFacePerm_eq] at he
  have hn : 2 ≤ n := by have := R.rootDart.isLt; omega
  have hf : (rawHalfDegrees R.rotation).card =
      Nat.card (OrbitClass (facePerm R.rotation)) := by
    simp [rawHalfDegrees, ← Nat.card_eq_fintype_card]
  rw [hf] at hc
  omega

private theorem codingSteps_eq_of_forgetPoint {n K : ℕ} (M : MapsRootedCell n K)
    (P : LevyMaps.PointedMap (n - 1)) (hP : forgetPoint P = M.val.toBGW) :
    LevyMaps.codingSteps P = profileSteps K (mapHalfDegrees M.val) := by
  classical
  have hroot : rootedOfPointed P = M.val :=
    MapsRootedMap.toBGW_injective ((toBGW_rootedOfPointed P).trans hP)
  have hc := mapHalfDegrees_card M
  have hn := cell_two_le_n M
  have hK := cell_K_le_n M
  unfold LevyMaps.codingSteps profileSteps
  rw [faceDegrees_rootedOfPointed, hroot]
  simp only [Multiset.card_map, Multiset.map_map]
  have hid (d : Multiset ℕ) :
      d.map (fun x : ℕ => (((2 * x) / 2 : ℕ) : ℤ) - 1) =
        d.map (fun k : ℕ => (k : ℤ) - 1) := by
    apply Multiset.map_congr rfl
    intro x _
    rw [Nat.mul_div_cancel_left x (by omega)]
  change (mapHalfDegrees M.val).map
        (fun x : ℕ => (((2 * x) / 2 : ℕ) : ℤ) - 1) +
      Multiset.replicate (n - 1 + 1 - (mapHalfDegrees M.val).card) (-1 : ℤ) = _
  rw [hid, hc]
  have hcount : n - 1 + 1 - (n - K) = K := by omega
  rw [hcount]

private theorem uniformPoint_coding_event {n K : ℕ} (M : MapsRootedCell n K)
    (S : Set (Multiset ℤ)) :
    (pointingPMF M).toMeasure
        {P | LevyMaps.codingSteps P ∈ S} =
      (by classical exact if profileSteps K (mapHalfDegrees M.val) ∈ S then 1 else 0) := by
  classical
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial), PMF.toOuterMeasure_apply]
  by_cases hS : profileSteps K (mapHalfDegrees M.val) ∈ S
  · simp only [hS, ite_true]
    have hInd (P : LevyMaps.PointedMap (n - 1)) :
        {P | LevyMaps.codingSteps P ∈ S}.indicator
          (pointingPMF M) P =
          pointingPMF M P := by
      by_cases hP : LevyMaps.codingSteps P ∈ S
      · simp [Set.indicator, hP]
      · have hzero : pointingPMF M P = 0 := by
          rw [uniformPoint_apply, ite_eq_right]
          intro hforget
          exact hP ((codingSteps_eq_of_forgetPoint M P hforget).symm ▸ hS)
        simp [Set.indicator, hP, hzero]
    simp_rw [hInd]
    exact PMF.tsum_coe _
  · simp only [hS, ite_false]
    apply ENNReal.tsum_eq_zero.mpr
    intro P
    by_cases hP : LevyMaps.codingSteps P ∈ S
    · have hzero : pointingPMF M P = 0 := by
        rw [uniformPoint_apply, ite_eq_right]
        intro hforget
        rw [codingSteps_eq_of_forgetPoint M P hforget] at hP
        exact hS hP
      simp [Set.indicator, hP, hzero]
    · simp [Set.indicator, hP]

/-- Uniformly pointing a random rooted map produces a probability measure. -/
theorem isProbabilityMeasure_pointedLift {n K : ℕ} (p : PMF (MapsRootedCell n K)) :
    IsProbabilityMeasure (pointedLift p) := by
  unfold pointedLift
  infer_instance

/-- The pointed lift depends only on the multiset of face degrees whenever the rooted law depends
only on the multiset of face half-degrees. -/
theorem dependsOnFaceDegrees_pointedLift {n K : ℕ} (p : PMF (MapsRootedCell n K))
    (hp : ∀ M N, mapHalfDegrees M.val = mapHalfDegrees N.val → p M = p N) :
    LevyMaps.DependsOnFaceDegrees (pointedLift p) := by
  intro P Q hdeg
  rw [pointedLift_apply_singleton, pointedLift_apply_singleton]
  have hcount : orientedVertexCount P = orientedVertexCount Q :=
    orientedVertexCount_eq_of_faceDegrees hdeg
  have hprofile : mapHalfDegrees (rootedOfPointed P) = mapHalfDegrees (rootedOfPointed Q) := by
    have h := congrArg (Multiset.map (fun k : ℕ => k / 2)) hdeg
    rw [faceDegrees_rootedOfPointed, faceDegrees_rootedOfPointed, Multiset.map_map,
      Multiset.map_map] at h
    change (mapHalfDegrees (rootedOfPointed P)).map (fun x => 2 * x / 2) =
      (mapHalfDegrees (rootedOfPointed Q)).map (fun x => 2 * x / 2) at h
    have hid (d : Multiset ℕ) : d.map (fun x => 2 * x / 2) = d := by
      calc
        d.map (fun x => 2 * x / 2) = d.map id := by
          apply Multiset.map_congr rfl
          intro x _
          exact Nat.mul_div_cancel_left x (by omega)
        _ = d := Multiset.map_id d
    rw [hid, hid] at h
    exact h
  by_cases hP : orientedVertexCount P = K + 1
  · have hQ : orientedVertexCount Q = K + 1 := hcount.symm.trans hP
    simp only [hP, hQ, dite_true]
    exact congrArg (· * (K + 1 : ℝ≥0∞)⁻¹) (hp _ _ hprofile)
  · have hQ : ¬ orientedVertexCount Q = K + 1 := fun hQ => hP (hcount.trans hQ)
    simp only [hP, hQ, dite_false]

/-- The coding increments of the pointed lift are the face half-degree increments together with
`K` copies of `-1`. -/
theorem pointedLift_codingSteps {n K : ℕ} (p : PMF (MapsRootedCell n K)) (S : Set (Multiset ℤ)) :
    pointedLift p {m | LevyMaps.codingSteps m ∈ S} =
      p.toOuterMeasure {M | profileSteps K (mapHalfDegrees M.val) ∈ S} := by
  classical
  rw [pointedLift]
  refine (PMF.toMeasure_bind_apply (p := p) (f := fun M : MapsRootedCell n K =>
    (pointingPMF M :
      PMF (LevyMaps.PointedMap (n - 1)))) _ (by trivial)).trans ?_
  simp_rw [uniformPoint_coding_event]
  rw [PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro M
  by_cases hS : profileSteps K (mapHalfDegrees M.val) ∈ S <;>
    simp [Set.indicator, hS]

/-- Rescaling the uniformly pointed lift agrees with rescaling the original rooted sampling law. -/
theorem rescaledMapLaw_pointedLift {n K : ℕ} (p : PMF (MapsRootedCell n K))
    [IsProbabilityMeasure (pointedLift p)] {r : ℝ} (hr : 0 < r) :
    LevyMaps.rescaledMapLaw (pointedLift p) r hr =
      scaledSamplingLaw p (Real.sqrt (2 * r))⁻¹ (by positivity) := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  change (pointedLift p).map
      (fun m => MeasuredGHSpace.scale (Real.sqrt (2 * r))⁻¹ (by positivity)
        (LevyMaps.mapSpace m)) =
    (p.map (fun M => MeasuredGHSpace.scale (Real.sqrt (2 * r))⁻¹ (by positivity)
      (BiconditionedTreesMaps.mapSpace M.val))).toMeasure
  have hfibre (M : MapsRootedCell n K) (P : LevyMaps.PointedMap (n - 1))
      (hP : forgetPoint P = M.val.toBGW) :
      MeasuredGHSpace.scale (Real.sqrt (2 * r))⁻¹ (by positivity) (LevyMaps.mapSpace P) =
        MeasuredGHSpace.scale (Real.sqrt (2 * r))⁻¹ (by positivity)
          (BiconditionedTreesMaps.mapSpace M.val) := by
    have hroot : rootedOfPointed P = M.val :=
      MapsRootedMap.toBGW_injective ((toBGW_rootedOfPointed P).trans hP)
    rw [mapSpace_rootedOfPointed, hroot]
  rw [pointedLift, PMF.toMeasure_map _ _ measurable_from_top]
  change ((p.bind (fun M : MapsRootedCell n K => pointingPMF M)).map
    (fun m => MeasuredGHSpace.scale (Real.sqrt (2 * r))⁻¹ (by positivity)
      (LevyMaps.mapSpace m))).toMeasure = _
  rw [PMF.map_bind]
  have hmap (M : MapsRootedCell n K) :
      (pointingPMF M).map (fun m : LevyMaps.PointedMap (n - 1) =>
        MeasuredGHSpace.scale (Real.sqrt (2 * r))⁻¹ (by positivity) (LevyMaps.mapSpace m)) =
        PMF.pure (MeasuredGHSpace.scale (Real.sqrt (2 * r))⁻¹ (by positivity)
          (BiconditionedTreesMaps.mapSpace M.val)) :=
    pointingPMF_map_eq_pure M _ _ (hfibre M)
  simp_rw [hmap]
  rfl

end BiconditionedTreesMaps.MapsTransfer
