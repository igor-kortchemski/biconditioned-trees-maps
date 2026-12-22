module

public import BiconditionedTreesMaps.Defs.MapsGenerating
public import BiconditionedTreesMaps.Defs.MapsInvariance
public import BGW.RandomMaps.MapComputation
import BGW.Looptrees.Discrete
import Mathlib.Data.Finset.Sort

/-! Witnesses and comparison proofs using the computation rules of BGW's public
constructors. The statement-facing map spaces and laws are defined in the modules above. -/

@[expose] public section

set_option autoImplicit false

open scoped NNReal ENNReal BigOperators Topology
open Filter BGW BGW.PlaneTree BGW.RandomMaps

namespace BiconditionedTreesMaps

noncomputable section

/-- Raw rooted-map isomorphisms induce equality in the project quotient. -/
theorem mapsRooted_ofRaw_eq_of_iso {m : ℕ} (R S : RawOrientedRootedMap m)
    (h : RawOrientedRootedMapIso R S) : MapsRootedMap.ofRaw R = MapsRootedMap.ofRaw S :=
  @Quotient.sound _ (mapsRootedSetoid m) R S h

/-- The project and BGW quotients identify the same raw representatives. -/
def mapsRootedEquivBGW (m : ℕ) : MapsRootedMap m ≃ OrientedRootedBipartiteMap m where
  toFun := MapsRootedMap.toBGW
  invFun := OrientedRootedBipartiteMap.elim MapsRootedMap.ofRaw
    mapsRooted_ofRaw_eq_of_iso
  left_inv := fun M => Quotient.inductionOn M fun R =>
    OrientedRootedBipartiteMap.elim_ofRaw _ _ R
  right_inv := fun M => OrientedRootedBipartiteMap.inductionOn M fun R => by
    rw [OrientedRootedBipartiteMap.elim_ofRaw]
    rfl

/-- The quotient equivalence sends a raw representative to the same representative. -/
@[simp] theorem mapsRootedEquivBGW_ofRaw {m : ℕ} (R : RawOrientedRootedMap m) :
    mapsRootedEquivBGW m (MapsRootedMap.ofRaw R) = OrientedRootedBipartiteMap.ofRaw R := rfl

/-- The inverse quotient equivalence sends a raw representative to the same representative. -/
@[simp] theorem mapsRootedEquivBGW_symm_ofRaw {m : ℕ} (R : RawOrientedRootedMap m) :
    (mapsRootedEquivBGW m).symm (OrientedRootedBipartiteMap.ofRaw R) = MapsRootedMap.ofRaw R :=
  (Equiv.symm_apply_eq _).2 (mapsRootedEquivBGW_ofRaw R).symm

/-- Vertex counts agree on the two quotients. -/
theorem mapsVertexCount_eq_BGW {m : ℕ} (M : MapsRootedMap m) :
    mapsVertexCount M = unpointedVertexCount (mapsRootedEquivBGW m M) := by
  refine Quotient.inductionOn M fun R => ?_
  change Nat.card (OrbitClass R.rotation.vertex) =
    unpointedVertexCount (mapsRootedEquivBGW m (MapsRootedMap.ofRaw R))
  simp

/-- The same equivalence restricts to each edge-and-vertex cell. -/
def mapsRootedCellEquivBGW (n K : ℕ) : MapsRootedCell n K ≃ OrientedRootedMapCell n K :=
  (mapsRootedEquivBGW (n - 1)).subtypeEquiv
    (fun M => by rw [mapsVertexCount_eq_BGW])

/-- Face weights agree with BGW under the same-representative equivalence. -/
theorem mapsFaceWeight_eq_BGW {m : ℕ} (q : ℕ → ℝ≥0) (M : MapsRootedMap m) :
    mapFaceWeight q M = orientedRootedMapWeight q (mapsRootedEquivBGW m M) := by
  classical
  refine Quotient.inductionOn M ?_
  intro R
  let _ : Fintype (OrbitClass (facePerm R.rotation)) := Fintype.ofFinite _
  change ((rawHalfDegrees R.rotation).map q).prod =
    orientedRootedMapWeight q (mapsRootedEquivBGW m (MapsRootedMap.ofRaw R))
  rw [mapsRootedEquivBGW_ofRaw, orientedRootedMapWeight_ofRaw, rawHalfDegrees, Multiset.map_map]
  rfl

/-- The boundary statistic agrees with BGW under the rooted-map equivalence. -/
theorem mapsPerimeter_eq_BGW {m : ℕ} (M : MapsRootedMap m) :
    mapsPerimeter M = (mapsRootedEquivBGW m M).toBoundaryMap.perimeter :=
  Quotient.inductionOn M fun R => by
    change mapsPerimeter (MapsRootedMap.ofRaw R) =
      (mapsRootedEquivBGW m (MapsRootedMap.ofRaw R)).toBoundaryMap.perimeter
    rw [mapsRootedEquivBGW_ofRaw]
    exact mapsPerimeter_eq_BGW_ofRaw R

/-- The same representatives give a bijection of prescribed-degree boundary fibers. -/
def mapsBoundaryFiberEquivBGW (p : ℕ) (inner : Multiset ℕ) :
    BoundaryMapFiber p inner ≃
      {M : OrientedRootedMapCell (1 + p + inner.sum) (p + inner.sum - inner.card) //
        M.1.toBoundaryMap.perimeter = 2 * p ∧
        mapHalfDegrees ((mapsRootedEquivBGW (1 + p + inner.sum - 1)).symm M.1) = p ::ₘ inner} :=
  (mapsRootedCellEquivBGW _ _).subtypeEquiv fun M => by
    change (mapsPerimeter M.1 = 2 * p ∧ _) ↔
      ((mapsRootedEquivBGW _ M.1).toBoundaryMap.perimeter = 2 * p ∧
        mapHalfDegrees ((mapsRootedEquivBGW _).symm (mapsRootedEquivBGW _ M.1)) = p ::ₘ inner)
    rw [mapsPerimeter_eq_BGW, Equiv.symm_apply_apply]

private def mapsZeroMobile (t : PlaneTree) : WellLabelledPlaneTree where
  tree := t
  label := fun _ => 0
  label_root := rfl
  label_first := by intros; norm_num
  label_step := by intros; norm_num
  label_last := by intros; rfl

private def mapsDegreeSpine : List ℕ → PlaneTree
  | [] => leaf
  | k :: ks => node (mapsDegreeSpine ks :: List.replicate (k - 1) leaf)

private theorem mapsDegreeSpine_degrees (ks : List ℕ) (h : ∀ k ∈ ks, 0 < k) :
    (mapsDegreeSpine ks).degrees = ks ++ List.replicate (ks.sum - ks.length + 1) 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk := h k List.mem_cons_self
    have hrs (j) (hj : j ∈ ks) := h j (List.mem_cons_of_mem k hj)
    have hlen := List.length_le_sum_of_one_le ks hrs
    have hrepl (r : ℕ) : (List.replicate r ([0] : List ℕ)).flatten = List.replicate r 0 := by
      induction r with
      | zero => rfl
      | succ r ih => simp only [List.replicate_succ, List.flatten_cons, ih,
          List.singleton_append]
    simp only [mapsDegreeSpine, degrees_node, List.length_cons, List.length_replicate,
      List.map_cons, List.flatten_cons, List.map_replicate, show leaf.degrees = [0] from rfl,
      hrepl, ih hrs, List.cons_append, List.append_assoc, ← List.replicate_add,
      List.sum_cons]
    rw [show k - 1 + 1 = k by omega,
      show ks.sum - ks.length + 1 + (k - 1) = k + ks.sum - (ks.length + 1) + 1 by omega]

private theorem mapsVertexDegrees (t : PlaneTree) :
    (Finset.univ : Finset t.Vertex).val.map outdegree = (t.degrees : Multiset ℕ) := by
  classical
  rw [← Finset.map_univ_equiv t.dfsEquiv, Finset.map_val, Multiset.map_map]
  have hfin : (Finset.univ : Finset (Fin t.size)).val = (List.finRange t.size : Multiset _) := by
    rw [← Fin.sort_univ, Finset.sort_eq]
  rw [hfin]
  change (↑((List.finRange t.size).map (outdegree ∘ t.dfsEquiv.toEmbedding)) : Multiset ℕ) = _
  rw [← List.ofFn_eq_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_ofFn, Function.comp_apply, Equiv.toEmbedding_apply]
  have hdeg := BGW.Looptrees.childCount_dfsEquiv t ⟨j, by simpa using hj⟩
  rw [BGW.Looptrees.childCount, fringe_subtree] at hdeg
  simpa only [outdegree_eq_rootDegree, Option.map_some, Option.getD_some] using hdeg

private theorem mapsInternalDegrees (t : PlaneTree) :
    (Finset.univ : Finset (InternalVertex t)).val.map (fun u => outdegree u.1) =
      (t.degrees : Multiset ℕ).filter (0 < ·) := by
  classical
  rw [← mapsVertexDegrees, Multiset.filter_map, ← Finset.filter_val,
    ← Finset.univ_val_map_subtype_val, Multiset.map_map]
  rfl

/-- The raw half-degree multiset of a BDG/JS image is the positive degree multiset of its tree. -/
theorem rawHalfDegrees_of_mobile {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T ε).1) :
    rawHalfDegrees R.rotation = (T.1.tree.degrees : Multiset ℕ).filter (0 < ·) := by
  classical
  obtain ⟨E, _, hE, _⟩ := bdgjs_faceDegree hn T ε R hR
  let _ : Fintype (OrbitClass (facePerm R.rotation)) := Fintype.ofFinite _
  rw [← mapsInternalDegrees]
  change (Finset.univ : Finset (OrbitClass (facePerm R.rotation))).val.map _ = _
  rw [← Finset.map_univ_equiv E, Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro u _
  simp [hE]

/-- A raw rooted map has positive even face degrees, and the half-degrees sum to the edge count. -/
theorem mapHalfDegrees_spec_ofRaw {m : ℕ} (R : RawOrientedRootedMap m) :
    (∀ f : OrbitClass (facePerm R.rotation), ∃ k : ℕ, 0 < k ∧ faceDegree f = 2 * k) ∧
    (mapHalfDegrees (MapsRootedMap.ofRaw R)).sum = m := by
  let R' : RawOrientedPointedMap (m + 1 - 1) :=
    ⟨R.rotation, R.rootDart, orbit R.rotation.vertex R.rootDart⟩
  let K := Nat.card (OrbitClass R.rotation.vertex) - 1
  have hV : 0 < Nat.card (OrbitClass R.rotation.vertex) := by
    let _ : Nonempty (OrbitClass R.rotation.vertex) := ⟨orbit R.rotation.vertex R.rootDart⟩
    exact Nat.card_pos
  have hn : 2 ≤ m + 1 := by have := R.rootDart.isLt; omega
  let P : OrientedPointedMapCell (m + 1) K := ⟨OrientedRootedPointedBipartiteMap.ofRaw R', by
    rw [orientedVertexCount_ofRaw]
    change Nat.card (OrbitClass R.rotation.vertex) = K + 1
    omega⟩
  let T := bdgjsTree hn P
  let ε := bdgjsSign hn P
  have hR : OrientedRootedPointedBipartiteMap.ofRaw R' = (bdgjsMap hn T ε).1 :=
    (congrArg Subtype.val (bdgjsMap_bdgjsTree hn P)).symm
  constructor
  · obtain ⟨E, _, hE, _⟩ := bdgjs_faceDegree hn T ε R' hR
    intro f
    obtain ⟨u, hu⟩ := E.surjective f
    exact ⟨outdegree u.1, u.2, hu ▸ hE u⟩
  · rw [mapHalfDegrees_ofRaw]
    change (rawHalfDegrees R'.rotation).sum = m
    rw [rawHalfDegrees_of_mobile hn T ε R' hR]
    have hsum (s : Multiset ℕ) : (s.filter (0 < ·)).sum = s.sum := by
      induction s using Multiset.induction with
      | empty => rfl
      | cons k s ih =>
        cases k <;> simp [ih]
    rw [hsum]
    change T.1.tree.degrees.sum = m
    have h := sum_degrees_add_one T.1.tree
    rw [T.2.1] at h
    omega

/-- Every positive boundary half-perimeter and positive multiset of inner half-degrees
is realized by a rooted bipartite map. -/
theorem boundaryMapFiber_nonempty (p : ℕ) (inner : Multiset ℕ) (hp : 0 < p)
    (hi : ∀ k ∈ inner, 0 < k) : Nonempty (BoundaryMapFiber p inner) := by
  classical
  let d := p ::ₘ inner
  let ks := d.toList
  have hd : (ks : Multiset ℕ) = d := Multiset.coe_toList d
  have hpos : ∀ k ∈ ks, 0 < k := by
    intro k hk
    have hm : k ∈ d := hd ▸ (Multiset.mem_coe.mpr hk)
    rcases Multiset.mem_cons.mp hm with rfl | hm
    · exact hp
    · exact hi k hm
  let t := mapsDegreeSpine ks
  have hdeg := mapsDegreeSpine_degrees ks hpos
  have hlen := List.length_le_sum_of_one_le ks hpos
  have hcard : ks.length = inner.card + 1 := by simpa [d] using congrArg Multiset.card hd
  have hsum : ks.sum = p + inner.sum := by simpa [d] using congrArg Multiset.sum hd
  let n := 1 + p + inner.sum
  let K := p + inner.sum - inner.card
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hzero : ks.count 0 = 0 := List.count_eq_zero.mpr (fun hm => Nat.lt_irrefl _ (hpos _ hm))
  let T : LabelledMobileCell n K := ⟨mapsZeroMobile t, by
    change t.size = n
    rw [← length_degrees, hdeg, List.length_append, List.length_replicate]
    dsimp [n]
    omega, by
    change t.degreeCount 0 = K
    rw [degreeCount, hdeg, List.count_append, hzero]
    simp only [List.count_replicate, beq_self_eq_true, ite_true, Nat.zero_add]
    dsimp [K]
    omega⟩
  let P := bdgjsMap hn T true
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective P.1
  have hprofile : rawHalfDegrees R.rotation = d := by
    rw [rawHalfDegrees_of_mobile hn T true R hR]
    change (t.degrees : Multiset ℕ).filter (0 < ·) = d
    rw [hdeg, ← Multiset.coe_add, Multiset.filter_add]
    have hkeep : (ks : Multiset ℕ).filter (0 < ·) = ks :=
      Multiset.filter_eq_self.mpr fun k hk => hpos k (Multiset.mem_coe.mp hk)
    have hdrop : (List.replicate (ks.sum - ks.length + 1) (0 : ℕ) : Multiset ℕ).filter
         (0 < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun k hk => by
        rw [List.eq_of_mem_replicate (Multiset.mem_coe.mp hk)]
        exact Nat.lt_irrefl _
    rw [hkeep, hdrop, add_zero, hd]
  have hmem : p ∈ rawHalfDegrees R.rotation := by rw [hprofile]; exact Multiset.mem_cons_self _ _
  obtain ⟨f, _, hf⟩ := Multiset.mem_map.mp hmem
  obtain ⟨dart, hdart⟩ := Quotient.exists_rep f
  let S : RawOrientedRootedMap (n - 1) := ⟨R.rotation, R.rotation.edge.symm dart⟩
  let M : MapsRootedCell n K := ⟨MapsRootedMap.ofRaw S, by
    change Nat.card (OrbitClass R.rotation.vertex) = K + 1
    rw [← orientedVertexCount_ofRaw R, hR]
    exact P.2⟩
  refine ⟨⟨M, ?_, (mapHalfDegrees_ofRaw S).trans hprofile⟩⟩
  change faceDegree (orbit (facePerm R.rotation)
    (R.rotation.edge (R.rotation.edge.symm dart))) = _
  rw [Equiv.apply_symm_apply]
  change orbit (facePerm R.rotation) dart = f at hdart
  rw [hdart]
  obtain ⟨E, _, hE, _⟩ := bdgjs_faceDegree hn T true R hR
  obtain ⟨u, rfl⟩ := E.surjective f
  rw [hE] at hf ⊢
  omega

/-- There is a rooted quadrangulation with (m) inner quadrangles and a quadrangular boundary. -/
theorem quadrangulationFiber_nonempty (m : ℕ) :
    Nonempty (BoundaryMapFiber 2 (Multiset.replicate m 2)) :=
  boundaryMapFiber_nonempty 2 _ (by decide)
    (fun k hk => by rw [Multiset.eq_of_mem_replicate hk]; decide)

/-- Every feasible positive vertex count gives a nonempty rooted-map cell. -/
theorem orientedMapCell_nonempty (n K : ℕ) (hK : 0 < K) (hnK : K < n) :
    Nonempty (MapsRootedCell n K) := by
  let inner : Multiset ℕ := Multiset.replicate (n - K - 1) 1
  have hn : 1 + K + inner.sum = n := by simp [inner]; omega
  have hk : K + inner.sum - inner.card = K := by simp [inner]
  obtain ⟨M⟩ := boundaryMapFiber_nonempty K inner hK
    (fun k hk => by exact (Multiset.eq_of_mem_replicate hk).symm ▸ Nat.zero_lt_one)
  have h := M.1
  change MapsRootedCell (1 + K + inner.sum) (K + inner.sum - inner.card) at h
  rw [hn, hk] at h
  exact ⟨h⟩

/-- Uniform weights have positive partition function on feasible positive cells. -/
theorem uniformMapPartition_pos (n K : ℕ) (hK : 0 < K) (hnK : K < n) :
    0 < mapPartition uniformMapWeights n K := by
  let _ := orientedMapCell_nonempty n K hK hnK
  simpa [mapPartition, orientedRootedMapWeight_uniform] using
    (Fintype.card_pos (α := MapsRootedCell n K))


/-- All diverging size sequences in the uniform model satisfy the standing map assumptions. -/
theorem uniformMapSetup (n K : ℕ → ℕ) (hK : Tendsto K atTop atTop)
    (hF : Tendsto (fun j => n j - K j) atTop atTop) : MapSetup uniformMapWeights n K := by
  refine ⟨⟨2, le_rfl, zero_lt_one⟩, ?_, hK, hF, ?_⟩
  · intro d hd
    refine ⟨d, 1, by omega, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
    rw [Nat.mod_self, Nat.mod_eq_of_lt hd]
    decide
  · filter_upwards [hK.eventually_ge_atTop 1, hF.eventually_ge_atTop 1] with j hj hj'
    exact uniformMapPartition_pos _ _ (by omega) (by omega)

/-- A concrete diverging size sequence in the small-vertex-proportion regime. -/
theorem uniformMap_smallEndpoint_witness :
    ∃ n K : ℕ → ℕ, MapSetup uniformMapWeights n K ∧
      0 < mapRadius uniformMapWeights ∧ 0 < uniformMapWeights 1 ∧ 0 < uniformMapWeights 2 ∧
      Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 0) := by
  let K (j : ℕ) := j + 2
  let n (j : ℕ) := K j ^ 2
  have hK : Tendsto K atTop atTop := tendsto_add_atTop_nat 2
  have hF : Tendsto (fun j => n j - K j) atTop atTop := by
    apply tendsto_atTop_mono _ hK
    intro j
    dsimp [n, K]
    refine Nat.le_sub_of_add_le ?_
    nlinarith
  refine ⟨n, K, uniformMapSetup n K hK hF, uniformMapRadius_pos, zero_lt_one, zero_lt_one, ?_⟩
  have hK' : Tendsto (fun j => (K j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK
  refine (tendsto_inv_atTop_zero.comp hK').congr' (Eventually.of_forall fun j => ?_)
  dsimp [n, K]
  push_cast
  field_simp


/-- The filling array has a quadrangular boundary and (j+1) inner quadrangles in row (j). -/
def quadrangulationArray : PrescribedBoundaryArray := fun j =>
  { perimeterHalf := 2
    perimeter_pos := by decide
    inner := Multiset.replicate (j + 1) 2
    inner_card := by simp
    inner_pos := fun k hk => by rw [Multiset.eq_of_mem_replicate hk]; decide
    nondigon := ⟨2, by simp, le_rfl⟩
    realized := quadrangulationFiber_nonempty (j + 1) }

/-- The inner moment of the quadrangulation filling array is `sqrt (2 (j+1))`. -/
theorem quadrangulation_sigma (j : ℕ) :
    (quadrangulationArray j).sigma = Real.sqrt (2 * (j + 1 : ℝ)) := by
  unfold BoundaryRow.sigma
  apply congrArg Real.sqrt
  change ((Multiset.replicate (j + 1) 2).map
    (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1))).sum = _
  simp [Multiset.map_replicate]
  ring

/-- The largest inner half-degree in the quadrangulation filling array is two. -/
theorem quadrangulation_delta (j : ℕ) : (quadrangulationArray j).delta = 2 := by
  unfold BoundaryRow.delta
  apply le_antisymm
  · apply Multiset.sup_le.mpr
    intro k hk
    exact (Multiset.eq_of_mem_replicate hk).le
  · exact Multiset.le_sup (s := (quadrangulationArray j).inner) (a := 2)
      (by simp [quadrangulationArray])

/-- Quadrangulations realize all three premises of the sphere field. -/
theorem quadrangulation_sphere_premises :
    BoundaryArrayGrows quadrangulationArray ∧
    Tendsto (fun j => (quadrangulationArray j).perimeterHalf / (quadrangulationArray j).sigma)
      atTop (𝓝 0) ∧
    Tendsto (fun j => (quadrangulationArray j).delta / (quadrangulationArray j).sigma)
      atTop (𝓝 0) := by
  have hv : ∀ j, (quadrangulationArray j).verticesSubOne = j + 3 := by
    intro j
    simp [quadrangulationArray, BoundaryRow.verticesSubOne]
    omega
  have hσ : Tendsto (fun j => (quadrangulationArray j).sigma) atTop atTop := by
    simp only [quadrangulation_sigma]
    exact Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2) |>.congr' (Eventually.of_forall fun j => by simp))
  refine ⟨(tendsto_add_atTop_nat 3).congr' (Eventually.of_forall fun j => (hv j).symm), ?_, ?_⟩
  · change Tendsto (fun j => (2 : ℝ) / (quadrangulationArray j).sigma) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop hσ
  · simpa only [quadrangulation_delta, Nat.cast_ofNat] using
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hσ

/-- The prescribed-degree hypothesis fixes the sphere law uniquely via quadrangulations. -/
theorem mapInvariancePrinciple_sphere_unique {B C : MapLaw}
    (hB : MapInvariancePrinciple B) (hC : MapInvariancePrinciple C) : B = C := by
  obtain ⟨hg, hp, hd⟩ := quadrangulation_sphere_premises
  exact tendsto_nhds_unique (hB.sphere quadrangulationArray hg hp hd)
    (hC.sphere quadrangulationArray hg hp hd)


example : ∃ n K : ℕ → ℕ, Tendsto K atTop atTop ∧
    Tendsto (fun j => n j - K j) atTop atTop := by
  obtain ⟨n, K, h, _⟩ := uniformMap_smallEndpoint_witness
  exact ⟨n, K, h.vertices, h.faces⟩


end
end BiconditionedTreesMaps
