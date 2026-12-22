module

public import BiconditionedTreesMaps.Defs.MapsGeometry
public import BiconditionedTreesMaps.Proofs.MapsTransferData
public import BiconditionedTreesMaps.Proofs.MapsTransferBoundary

/-! Degree-profile transport for biconditioned Boltzmann maps. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.PlaneTree BGW.RandomMaps BGW.Probability ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology
open scoped MobileShapeCell ShapeBridgeSignCell
open scoped OrientedRootedMapCell OrientedPointedMapCell LabelledMobileCell

namespace BiconditionedTreesMaps.MapsTransfer

noncomputable section

/-- The positive outdegrees encoded by a Łukasiewicz word, with multiplicity. -/
def excursionProfile {n K : ℕ} (a : LukaExcursion n K) : Multiset ℕ :=
  wordProfile a.val.val.val

/-- The project and BGW use the same local bridge counts. -/
theorem mapMobileTheta_eq (q : ℕ → ℝ≥0) : mapMobileTheta q = mobileTheta q := by
  funext k
  cases k <;> simp [mapMobileTheta]

/-- The degree profile ignores the point in the BDG/JS bijection. -/
theorem profile_bdgjsMap {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool) :
    mapHalfDegrees ((mapsRootedEquivBGW _).symm (forgetPoint (bdgjsMap hn T ε).1)) =
      (T.1.tree.degrees : Multiset ℕ).filter (0 < ·) := by
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective (bdgjsMap hn T ε).1
  rw [← hR, forgetPoint_ofRaw, mapsRootedEquivBGW_symm_ofRaw, mapHalfDegrees_ofRaw,
    RawOrientedPointedMap.forgetPoint_rotation]
  exact rawHalfDegrees_of_mobile hn T ε R hR

private theorem map_weighted {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (W : X → ℝ≥0) (V : Y → ℝ≥0) (he : ∀ x, V (e x) = W x)
    (hW : 0 < ∑ x, W x) (hV : 0 < ∑ y, V y) :
    (weightedFinitePMFNNReal W hW).map e = weightedFinitePMFNNReal V hV := by
  unfold weightedFinitePMFNNReal
  exact (map_weightedFinitePMF e _ _ (fun x => by rw [he]) _ _ _ _).2

private theorem sum_weighted {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (W : X → ℝ≥0) (V : Y → ℝ≥0) (he : ∀ x, V (e x) = W x) :
    (∑ y, V y) = ∑ x, W x := by
  rw [← Equiv.sum_comp e V]
  exact Finset.sum_congr rfl fun x _ => he x

private def shapeEquiv (n K : ℕ) : MobileShapeCell n K ≃ BiconditionedPlaneTree n K :=
  Equiv.subtypeEquivRight fun t => by
    simp only [treeACount, degreeCount, List.count_eq_countP, Set.mem_singleton_iff]
    have hp : (fun k : ℕ => k == 0) = (fun k : ℕ => decide (k = 0)) := by
      funext k
      cases k <;> rfl
    rw [hp]

private def shapeCode (n K : ℕ) : MobileShapeCell n K ≃ LukaExcursion n K :=
  (shapeEquiv n K).trans (lukaTreeEquiv n K)

private theorem shapeCode_weight (q : ℕ → ℝ≥0) {n K : ℕ} (s : MobileShapeCell n K) :
    lukaWordWeight (mapMobileTheta q) (shapeCode n K s).val.val.val =
      (s.val.weight (fun k => (mobileTheta q k : ℝ≥0∞))).toNNReal := by
  change lukaWordWeight (mapMobileTheta q) s.val.increments = _
  rw [WalksTrees.lukaWordWeight_increments, mapMobileTheta_eq, PlaneTree.weight]
  induction s.val.degrees with
  | nil => simp
  | cons k ks ih => simp [ENNReal.toNNReal_mul, ← ih]

private theorem shapeCode_profile {n K : ℕ} (s : MobileShapeCell n K) :
    excursionProfile (shapeCode n K s) = (s.val.degrees : Multiset ℕ).filter (0 < ·) := by
  change (↑(s.val.increments.map fun z => (z + 1).toNat) : Multiset ℕ).filter (0 < ·) = _
  simp [increments, List.map_map, Function.comp_def]

private theorem pointedWeight_ofRaw {n K : ℕ} (q : ℕ → ℝ≥0)
    (R : RawOrientedPointedMap (n - 1))
    (hR : orientedVertexCount (OrientedRootedPointedBipartiteMap.ofRaw R) = K + 1) :
    pointedMapWeight q (⟨OrientedRootedPointedBipartiteMap.ofRaw R, hR⟩ :
      OrientedPointedMapCell n K) = mapFaceWeight q (MapsRootedMap.ofRaw R.forgetPoint) := by
  rw [pointedMapWeight_eq_forgetPoint]
  change orientedRootedMapWeight q (forgetPoint (OrientedRootedPointedBipartiteMap.ofRaw R)) = _
  rw [forgetPoint_ofRaw, mapsFaceWeight_eq_BGW, mapsRootedEquivBGW_ofRaw]

private theorem pointedWeight_pos {n K : ℕ} (q : ℕ → ℝ≥0)
    (h : 0 < mapPartition q n K) :
    0 < ∑ P : OrientedPointedMapCell n K, pointedMapWeight q P := by
  classical
  have hh : 0 < ∑ M : MapsRootedCell n K, mapFaceWeight q M.val := h
  obtain ⟨M, _, hM⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => zero_le)).mp hh
  obtain ⟨R, hR⟩ := Quotient.exists_rep M.val
  change MapsRootedMap.ofRaw R = M.val at hR
  let S : RawOrientedPointedMap (n - 1) :=
    ⟨R.rotation, R.rootDart, orbit R.rotation.vertex R.rootDart⟩
  have hv : orientedVertexCount (OrientedRootedPointedBipartiteMap.ofRaw S) = K + 1 := by
    rw [orientedVertexCount_ofRaw]
    change mapsVertexCount (MapsRootedMap.ofRaw R) = K + 1
    rw [hR]
    exact M.property
  refine Finset.sum_pos' (fun _ _ => zero_le)
    ⟨⟨OrientedRootedPointedBipartiteMap.ofRaw S, hv⟩, Finset.mem_univ _, ?_⟩
  rw [pointedWeight_ofRaw]
  have hs : S.forgetPoint = R :=
    congrArg₂ RawOrientedRootedMap.mk S.forgetPoint_rotation S.forgetPoint_rootDart
  rwa [hs, hR]

private def shapeWeight (q : ℕ → ℝ≥0) {n K : ℕ} (s : MobileShapeCell n K) : ℝ≥0 :=
  (s.val.weight (fun k => (mobileTheta q k : ℝ≥0∞))).toNNReal

private theorem shapeWeight_pos {n K : ℕ} (q : ℕ → ℝ≥0) (hn : 2 ≤ n)
    (h : 0 < mapPartition q n K) : 0 < ∑ s : MobileShapeCell n K, shapeWeight q s := by
  have hp := pointedWeight_pos q h
  rw [bdgjs_sum_weight hn q, bdgjs_sum_labelledMobileWeight] at hp
  exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ≥0) < 2)).mp hp

/-- A positive Boltzmann partition function gives a compatible excursion law. -/
theorem excursionTotal_pos {n K : ℕ} (q : ℕ → ℝ≥0) (hn : 2 ≤ n)
    (h : 0 < mapPartition q n K) : 0 < lukaExcursionTotal (mapMobileTheta q) n K := by
  unfold lukaExcursionTotal
  rw [sum_weighted (shapeCode n K) (shapeWeight q) _ (shapeCode_weight q)]
  exact shapeWeight_pos q hn h

private theorem pointing_profile {n K : ℕ} (M : OrientedRootedMapCell n K) :
    (bdgjsUniformPointPMF (n - 1) M.val).map
      (fun P => mapHalfDegrees ((mapsRootedEquivBGW _).symm (forgetPoint P))) = PMF.pure (mapHalfDegrees ((mapsRootedEquivBGW _).symm M.val)) := by
  classical
  let p := bdgjsUniformPointPMF (n - 1) M.val
  have hP (P : OrientedRootedPointedBipartiteMap (n - 1)) (h : P ∈ p.support) :
      forgetPoint P = M.val := by
    have hne := (p.mem_support_iff P).mp h
    change bdgjsUniformPointPMF (n - 1) M.val P ≠ 0 at hne
    by_contra hn
    simp [bdgjsUniformPointPMF_apply M P, hn] at hne
  calc
    _ = p.map (Function.const _ (mapHalfDegrees ((mapsRootedEquivBGW _).symm M.val))) := by
      ext d
      simp only [PMF.map_apply]
      apply tsum_congr
      intro P
      by_cases h : P ∈ p.support
      · rw [hP P h]
        rfl
      · have hz := not_ne_iff.mp (mt (p.mem_support_iff P).mpr h)
        have hz' : bdgjsUniformPointPMF (n - 1) M.val P = 0 := hz
        simp only [hz, hz', ite_self]
    _ = _ := PMF.map_const _ _

private theorem profile_shapeBridgeSign {n K : ℕ} (q : ℕ → ℝ≥0) (hn : 2 ≤ n)
    (h : 0 < ∑ s : MobileShapeCell n K, shapeWeight q s) :
    (shapeBridgeSignLaw q h).map (fun x =>
      mapHalfDegrees ((mapsRootedEquivBGW _).symm (forgetPoint (bdgjsMap hn x.1 x.2).val))) =
    (weightedFinitePMFNNReal (shapeWeight q) h).map
      (fun s => (s.val.degrees : Multiset ℕ).filter (0 < ·)) := by
  let f := fun t : PlaneTree => (t.degrees : Multiset ℕ).filter (0 < ·)
  have he : (fun x : OrientedLabelledMobileCell n K =>
      mapHalfDegrees ((mapsRootedEquivBGW _).symm (forgetPoint (bdgjsMap hn x.1 x.2).val))) =
      f ∘ (fun x => x.1.val.tree) := funext fun x => profile_bdgjsMap hn x.1 x.2
  rw [he, ← PMF.map_comp, shapeBridgeSignLaw_map_tree q h, PMF.map_comp]
  rfl

/-- The all-face half-degree profile of a Boltzmann map is the image of the excursion law. -/
theorem boltzmann_profile_eq_excursion {n K : ℕ} (q : ℕ → ℝ≥0) (hn : 2 ≤ n)
    (h : 0 < mapPartition q n K) :
    (boltzmannMapPMF q n K h).map (fun M => mapHalfDegrees M.val) =
      (lukaExcursionLaw (mapMobileTheta q) n K (excursionTotal_pos q hn h)).map
        excursionProfile := by
  let e := mapsRootedCellEquivBGW n K
  let W (M : OrientedRootedMapCell n K) := orientedRootedMapWeight q M.val
  have he (M : MapsRootedCell n K) : W (e M) = mapFaceWeight q M.val :=
    (mapsFaceWeight_eq_BGW q M.val).symm
  have hR : 0 < ∑ M, W M := (sum_weighted e _ W he).symm ▸ h
  let r := weightedFinitePMFNNReal W hR
  let p := weightedFinitePMFNNReal (pointedMapWeight q) (pointedWeight_pos q h)
  let hp := fun P : OrientedRootedPointedBipartiteMap (n - 1) =>
    mapHalfDegrees ((mapsRootedEquivBGW _).symm (forgetPoint P))
  have heLaw : (boltzmannMapPMF q n K h).map e = r :=
    map_weighted e _ W he h hR
  have hpoint : r.bind (fun M => bdgjsUniformPointPMF (n - 1) M.val) =
      p.map Subtype.val := bdgjs_uniformPoint_law q hR
  have hprofile : (boltzmannMapPMF q n K h).map (fun M => mapHalfDegrees M.val) =
      (p.map Subtype.val).map hp := by
    rw [← hpoint, PMF.map_bind]
    dsimp only [hp]
    simp_rw [pointing_profile]
    change _ = r.map (fun M => mapHalfDegrees ((mapsRootedEquivBGW _).symm M.val))
    rw [← heLaw, PMF.map_comp]
    congr 1
    funext M
    exact (congrArg mapHalfDegrees ((mapsRootedEquivBGW _).symm_apply_apply M.val)).symm
  let hS := shapeWeight_pos q hn h
  have hT : 0 < ∑ x : OrientedLabelledMobileCell n K, labelledMobileWeight q x.1 := by
    rw [bdgjs_sum_labelledMobileWeight]
    exact mul_pos (by norm_num) hS
  have hlabel := bdgjs_law hn q hT
  rw [← (bdgjs_shapeBridgeSign_law q hS).2] at hlabel
  have hpLaw : (shapeBridgeSignLaw q hS).map (bdgjs_orientedEquiv hn) = p := hlabel
  rw [hprofile, ← hpLaw, PMF.map_comp, PMF.map_comp]
  have hforward : (hp ∘ Subtype.val) ∘ (bdgjs_orientedEquiv hn : OrientedLabelledMobileCell n K → _) =
      (fun x => mapHalfDegrees ((mapsRootedEquivBGW _).symm (forgetPoint (bdgjsMap hn x.1 x.2).val))) :=
    funext fun x => congrArg (fun y : OrientedPointedMapCell n K => hp y.val)
      (bdgjs_orientedEquiv_apply hn x)
  rw [hforward, profile_shapeBridgeSign]
  have hcode :
      (weightedFinitePMFNNReal (shapeWeight q) hS).map (shapeCode n K) =
        lukaExcursionLaw (mapMobileTheta q) n K (excursionTotal_pos q hn h) :=
    map_weighted (shapeCode n K) (shapeWeight q) _ (shapeCode_weight q) _ _
  rw [← hcode, PMF.map_comp]
  congr 1
  funext s
  exact (shapeCode_profile s).symm

/-- Compatibility of Boltzmann cells with at least two vertices supplies compatibility
of the corresponding excursion rows. -/
theorem compatibleLukaSizes_of_mapPartition (q : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (hK : ∀ j, 1 ≤ K j) (hnK : ∀ j, K j < n j)
    (hZ : ∀ j, 0 < mapPartition q (n j) (K j)) :
    CompatibleLukaSizes (mapMobileTheta q) n K := by
  intro j
  exact ⟨hK j, (hnK j).le, excursionTotal_pos q (by have := hK j; have := hnK j; omega) (hZ j)⟩

private theorem probability_profile_of_excursion {n K : ℕ → ℕ} {q : ℕ → ℝ≥0}
    (hn : ∀ j, 2 ≤ n j) (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    (h : CompatibleLukaSizes (mapMobileTheta q) n K)
    (f : ℕ → Multiset ℕ → ℝ) (c : ℝ)
    (hl : RowConvergesInProbability
      (fun j => lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2)
      (fun j a => f j (excursionProfile a)) c) :
    RowConvergesInProbability (fun j => boltzmannMapPMF q (n j) (K j) (hZ j))
      (fun j M => f j (mapHalfDegrees M.val)) c := by
  intro δ hδ
  refine (hl δ hδ).congr' (Eventually.of_forall fun j => ?_)
  let S : Set (Multiset ℕ) := {d | δ < |f j d - c|}
  exact (PMF.toOuterMeasure_map_apply _ _ S).symm.trans <|
    (congrArg (fun p : PMF (Multiset ℕ) => p.toOuterMeasure S)
      (boltzmann_profile_eq_excursion q (hn j) (hZ j))).symm.trans
      (PMF.toOuterMeasure_map_apply _ _ S)

/-- The same Brownian degree estimates hold under Boltzmann map sampling. -/
theorem brownianData_boltzmann_of_excursion {n K : ℕ → ℕ} {q : ℕ → ℝ≥0}
    (hn : ∀ j, 2 ≤ n j) (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    (h : CompatibleLukaSizes (mapMobileTheta q) n K) {w : ℕ → ℝ}
    (hl : BrownianData (fun j => lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2)
      (fun _ x => excursionProfile x) w) :
    BrownianData (fun j => boltzmannMapPMF q (n j) (K j) (hZ j))
      (fun _ M => mapHalfDegrees M.val) w := by
  refine ⟨hl.scale, ?_, ?_⟩
  · exact probability_profile_of_excursion hn hZ h
      (fun j d => profileMoment d / w j) 1 hl.moment
  · exact probability_profile_of_excursion hn hZ h
      (fun _ d => (d.sup : ℝ) / Real.sqrt (profileMoment d)) 0 hl.maximum

/-- The Brownian sphere limit for a boundary array with arbitrary diverging face counts. -/
theorem sphere_boundary {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {m : ℕ → ℕ} (a : (j : ℕ) → BoundaryRow (m j + 1))
    (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun j => (a j).verticesSubOne) atTop atTop)
    (hp : Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop (𝓝 0))
    (hd : Tendsto (fun j => (a j).delta / (a j).sigma) atTop (𝓝 0)) :
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (3 / (2 * (a j).sigma)))
      (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) (a j).sigma_pos))))
      atTop (𝓝 B) := by
  obtain ⟨hfg, hfp, hfd⟩ := quadrangulation_sphere_premises
  exact sphere_boundary_of_counts hIP a hm hg hp hd quadrangulationArray hfg hfp hfd

/-- Compatibility makes the unlabelled shape weights have positive total mass. -/
theorem boltzmann_shapeWeight_pos {n K : ℕ} (q : ℕ → ℝ≥0) (hn : 2 ≤ n)
    (h : 0 < mapPartition q n K) :
    0 < ∑ s : MobileShapeCell n K,
      (s.val.weight (fun k => (mobileTheta q k : ℝ≥0∞))).toNNReal :=
  shapeWeight_pos q hn h

/-- Sampling the shape, bridges and sign, then applying BDG/JS and forgetting
the point, gives the Boltzmann distribution of the unpointed map. -/
theorem boltzmann_map_eq_shapeBridgeSign {n K : ℕ} {Y : Type*}
    (q : ℕ → ℝ≥0) (hn : 2 ≤ n) (h : 0 < mapPartition q n K)
    (F : MapsRootedMap (n - 1) → Y) :
    (boltzmannMapPMF q n K h).map (fun M => F M.val) =
      (shapeBridgeSignLaw q (boltzmann_shapeWeight_pos q hn h)).map
        (fun x => F ((mapsRootedEquivBGW _).symm (forgetPoint (bdgjsMap hn x.1 x.2).val))) := by
  classical
  let e := mapsRootedCellEquivBGW n K
  let W (M : OrientedRootedMapCell n K) := orientedRootedMapWeight q M.val
  have hw (M : MapsRootedCell n K) : W (e M) = mapFaceWeight q M.val :=
    (mapsFaceWeight_eq_BGW q M.val).symm
  have hR : 0 < ∑ M, W M := (sum_weighted e _ W hw).symm ▸ h
  let r := weightedFinitePMFNNReal W hR
  let p := weightedFinitePMFNNReal (pointedMapWeight q) (pointedWeight_pos q h)
  let G (P : OrientedRootedPointedBipartiteMap (n - 1)) :=
    F ((mapsRootedEquivBGW _).symm (forgetPoint P))
  have hr : (boltzmannMapPMF q n K h).map e = r := map_weighted e _ W hw h hR
  have hpoint : r.bind (fun M => bdgjsUniformPointPMF (n - 1) M.val) =
      p.map Subtype.val := bdgjs_uniformPoint_law q hR
  have hforget (M : OrientedRootedMapCell n K) :
      (bdgjsUniformPointPMF (n - 1) M.val).map G =
        PMF.pure (F ((mapsRootedEquivBGW _).symm M.val)) := by
    let P := bdgjsUniformPointPMF (n - 1) M.val
    have hs (x) (hx : x ∈ P.support) : forgetPoint x = M.val := by
      by_contra hn
      have hh := (P.mem_support_iff x).mp hx
      change bdgjsUniformPointPMF (n - 1) M.val x ≠ 0 at hh
      simp [bdgjsUniformPointPMF_apply M x, hn] at hh
    calc
      _ = P.map (Function.const _ (F ((mapsRootedEquivBGW _).symm M.val))) := by
        change P.map G = P.map (Function.const _ (F ((mapsRootedEquivBGW _).symm M.val)))
        ext y
        simp only [PMF.map_apply]
        apply tsum_congr
        intro x
        by_cases hx : x ∈ P.support
        · simp only [G, hs x hx, Function.const_apply]
          rfl
        · have hz := not_ne_iff.mp (mt (P.mem_support_iff x).mpr hx)
          simp only [hz, ite_self]
      _ = _ := PMF.map_const _ _
  have hpush : (boltzmannMapPMF q n K h).map (fun M => F M.val) = (p.map Subtype.val).map G := by
    rw [← hpoint, PMF.map_bind]
    simp_rw [hforget]
    change _ = r.map (fun M => F ((mapsRootedEquivBGW _).symm M.val))
    rw [← hr, PMF.map_comp]
    congr 1
    funext M
    exact (congrArg F ((mapsRootedEquivBGW _).symm_apply_apply M.val)).symm
  let hS := boltzmann_shapeWeight_pos q hn h
  have hT : 0 < ∑ x : OrientedLabelledMobileCell n K, labelledMobileWeight q x.1 := by
    rw [bdgjs_sum_labelledMobileWeight]
    exact mul_pos (by norm_num) hS
  have hlabel := bdgjs_law hn q hT
  rw [← (bdgjs_shapeBridgeSign_law q hS).2] at hlabel
  have hpLaw : (shapeBridgeSignLaw q hS).map (bdgjs_orientedEquiv hn) = p := hlabel
  rw [hpush, ← hpLaw, PMF.map_comp, PMF.map_comp]
  congr 1
  funext x
  exact congrArg (fun y : OrientedPointedMapCell n K => G y.val)
    (bdgjs_orientedEquiv_apply hn x)

end
end BiconditionedTreesMaps.MapsTransfer
