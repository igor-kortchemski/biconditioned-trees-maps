module

public import BGW.RandomMaps.LabelledMobile
public import BGW.RandomMaps.ScoopAuxSplitFill
public import BGW.MetricMeasure.MeasuredScaling
public import Mathlib.Data.Multiset.Lattice
import BGW.Tree.DFS
import BGW.RandomMaps.PlanarRotationComparison
import BGW.Looptrees.Discrete
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

open scoped NNReal ENNReal BigOperators
open BGW BGW.PlaneTree BGW.RandomMaps BGW.MetricMeasure MeasureTheory

namespace BiconditionedTreesMaps

noncomputable section

/-- The state space for distributional convergence in the GHP topology. -/
abbrev MapLaw := ProbabilityMeasure MeasuredGHSpace.{0}

/-- The probability measure induced by a PMF. -/
def pmfLaw {X : Type*} [MeasurableSpace X] (p : PMF X) : ProbabilityMeasure X :=
  ⟨p.toMeasure, PMF.toMeasure.isProbabilityMeasure p⟩

/-- A nonempty finite space has positive total unit weight. -/
theorem mapsUnitWeight_pos (X : Type*) [Fintype X] [Nonempty X] :
    0 < ∑ _ : X, (1 : ℝ≥0) := by
  simpa using Fintype.card_pos (α := X)

/-- The uniform PMF of a nonempty finite space. -/
def uniformPMF {X : Type*} [Fintype X] [Nonempty X] : PMF X :=
  BGW.Probability.weightedFinitePMFNNReal (fun _ : X => 1) (mapsUnitWeight_pos X)

private theorem uniformPMF_apply {X : Type*} [Fintype X] [Nonempty X] (x : X) :
    (uniformPMF : PMF X) x = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  simp [uniformPMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply]

/-- Dart conjugacy induces an equivalence on orbits. This mirrors the orbit transport in
`BGW.RandomMaps.LabelledMobileAuxBase`. -/
def mapOrbitEquiv {D : Type*} {f g : Equiv.Perm D}
    (e : D ≃ D) (h : ∀ d, e (f d) = g (e d)) : OrbitClass f ≃ OrbitClass g := by
  have hc : e * f * e⁻¹ = g := by
    ext d
    change e (f (e.symm d)) = g d
    rw [h, e.apply_symm_apply]
  have hcycle (a b : D) : f.SameCycle a b ↔ g.SameCycle (e a) (e b) := by
    rw [← hc, Equiv.Perm.sameCycle_conj]
    simp
  exact Quotient.congr e hcycle

/-- The oriented rooted isomorphism relation of BGW is an equivalence. -/
theorem mapsRootedIso_equivalence (m : ℕ) : Equivalence (@RawOrientedRootedMapIso m) := by
  let h := @OrientedRootedBipartiteMap.ofRaw_eq_iff m
  exact ⟨fun R => (h (R := R) (S := R)).mp rfl,
    fun hrs => h.mp (h.mpr hrs).symm,
    fun hrs hst => h.mp ((h.mpr hrs).trans (h.mpr hst))⟩

/-- The public counterpart of BGW's `orientedRootedMapSetoid`. -/
def mapsRootedSetoid (m : ℕ) : Setoid (RawOrientedRootedMap m) :=
  ⟨RawOrientedRootedMapIso, mapsRootedIso_equivalence m⟩

/-- The public quotient corresponding to BGW's `OrientedRootedBipartiteMap`. -/
def MapsRootedMap (m : ℕ) := Quotient (mapsRootedSetoid m)

namespace MapsRootedMap

/-- The raw quotient constructor, corresponding to BGW's `OrientedRootedBipartiteMap.ofRaw`. -/
def ofRaw {m : ℕ} (R : RawOrientedRootedMap m) : MapsRootedMap m :=
  Quotient.mk _ R

/-- Elimination on raw representatives, as in `OrientedRootedBipartiteMap.elim`. -/
protected def elim {m : ℕ} {X : Sort*} (f : RawOrientedRootedMap m → X)
    (h : ∀ R S, RawOrientedRootedMapIso R S → f R = f S) : MapsRootedMap m → X :=
  Quotient.lift f h

/-- Same-representative map into BGW's quotient. -/
def toBGW {m : ℕ} : MapsRootedMap m → OrientedRootedBipartiteMap m :=
  MapsRootedMap.elim OrientedRootedBipartiteMap.ofRaw
    (fun _ _ h => OrientedRootedBipartiteMap.ofRaw_eq_iff.mpr h)

/-- The same-representative map reflects equality. -/
theorem toBGW_injective {m : ℕ} : Function.Injective (@toBGW m) := by
  intro M N
  refine Quotient.inductionOn₂ M N fun R S h => Quotient.sound ?_
  exact OrientedRootedBipartiteMap.ofRaw_eq_iff.mp h

end MapsRootedMap

/-- The public version of BGW's `rawVertexCount`. -/
def mapsRawVertexCount {m : ℕ} (R : BDGJSRotationSystem m) : ℕ :=
  Nat.card (OrbitClass R.vertex)

/-- Dart relabelling preserves vertex counts, as in BGW's `rawVertexCount_orientedRootedIso`. -/
theorem mapsRawVertexCount_iso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : mapsRawVertexCount R.rotation = mapsRawVertexCount S.rotation := by
  obtain ⟨e, _, hv, _⟩ := OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp h
  exact Nat.card_congr (mapOrbitEquiv e hv)

/-- The vertex count on the quotient, corresponding to BGW's `unpointedVertexCount`. -/
def mapsVertexCount {m : ℕ} : MapsRootedMap m → ℕ :=
  MapsRootedMap.elim (fun R => mapsRawVertexCount R.rotation) (fun _ _ => mapsRawVertexCount_iso)

/-- The counterpart of BGW's `OrientedRootedMapCell`. -/
abbrev MapsRootedCell (n K : ℕ) :=
  {M : MapsRootedMap (n - 1) // mapsVertexCount M = K + 1}

/-- Finiteness of the rooted-map cell, inherited from BGW's finite quotient. -/
theorem mapsRootedFinite (m : ℕ) : Finite (MapsRootedMap m) :=
  @Finite.of_injective _ _ (OrientedRootedBipartiteMap.instFinite m)
    MapsRootedMap.toBGW MapsRootedMap.toBGW_injective

/-- Finite enumeration, as in `OrientedRootedMapCell.instFintype`. -/
instance mapsRootedCellFintype (n K : ℕ) : Fintype (MapsRootedCell n K) :=
  letI := mapsRootedFinite (n - 1)
  Fintype.ofFinite _

/-- Adjacency induced by a dart and its opposite, mirroring
`BGW.RandomMaps.LabelledMobileAuxContour`. -/
def mapsRotationAdj {m : ℕ} (R : BDGJSRotationSystem m)
    (v w : OrbitClass R.vertex) : Prop :=
  ∃ d, orbit R.vertex d = v ∧ orbit R.vertex (R.edge d) = w

theorem mapsRotationAdj_symm {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Symm (mapsRotationAdj R) := by
  constructor
  rintro v w ⟨d, rfl, rfl⟩
  exact ⟨R.edge d, rfl, by rw [R.edge_involutive]⟩

theorem mapsRotationAdj_irrefl {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Irrefl (mapsRotationAdj R) := by
  constructor
  rintro v ⟨d, hv, hvd⟩
  obtain ⟨c, hα, hσ⟩ := R.bipartite
  have hc (i : ℤ) (x : Fin (2 * m)) : c ((R.vertex ^ i) x) = c x := by
    induction i using Int.induction_on generalizing x with
    | zero => rfl
    | succ i ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact (ih (R.vertex x)).trans (hσ x)
    | pred i ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      have hi : c (R.vertex.symm x) = c x := by
        rw [← hσ]
        simp
      exact (ih (R.vertex.symm x)).trans hi
  have horb : orbit R.vertex d = orbit R.vertex (R.edge d) :=
    hv.trans hvd.symm
  obtain ⟨i, hi⟩ := Quotient.eq.mp horb
  have hcd := hc i d
  rw [hi] at hcd
  have hflip := hα d
  rw [hcd] at hflip
  cases hd : c d <;> simp [hd] at hflip

/-- The vertex graph of the rotation system, mirroring the graph in
`BGW.RandomMaps.LabelledMobileAuxContour`. -/
def mapsRotationGraph {m : ℕ} (R : BDGJSRotationSystem m) : SimpleGraph (OrbitClass R.vertex) where
  Adj := mapsRotationAdj R
  symm := mapsRotationAdj_symm R
  loopless := mapsRotationAdj_irrefl R

/-- The face permutation is edge reversal followed by vertex rotation. -/
theorem mapsFacePerm_eq {m : ℕ} (R : BDGJSRotationSystem m) :
    facePerm R = R.edge.trans R.vertex := by
  obtain ⟨S, rfl⟩ := (bipartitePlanarRotationEquiv m).surjective R
  rw [bipartitePlanarRotationEquiv_facePerm, bipartitePlanarRotationEquiv_apply_edge,
    bipartitePlanarRotationEquiv_apply_vertex]
  rfl

/-- Reachability in the rotation graph, mirroring the connectedness lemma in
`BGW.RandomMaps.LabelledMobileAuxContour`. -/
theorem mapsRotationGraph_connected {m : ℕ} (R : BDGJSRotationSystem m) :
    (mapsRotationGraph R).Connected := by
  cases m with
  | zero =>
    have hv : IsEmpty (OrbitClass R.vertex) :=
      ⟨fun q => Quotient.inductionOn q (fun d => Fin.elim0 d)⟩
    have hf : IsEmpty (OrbitClass (facePerm R)) :=
      ⟨fun q => Quotient.inductionOn q (fun d => Fin.elim0 d)⟩
    have h := R.genus_zero
    have hvc : Nat.card (OrbitClass R.vertex) = 0 := @Nat.card_of_isEmpty _ hv
    have hfc : Nat.card (OrbitClass (facePerm R)) = 0 := @Nat.card_of_isEmpty _ hf
    rw [← mapsFacePerm_eq, hvc, hfc] at h
    omega
  | succ m =>
    let root : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    refine { nonempty := ⟨orbit R.vertex root⟩, preconnected := ?_ }
    intro v w
    induction v using Quotient.inductionOn with
    | _ d =>
      induction w using Quotient.inductionOn with
      | _ e =>
        obtain ⟨gs, hgs, hd⟩ := R.connected d e
        have hstep (g : Equiv.Perm (Fin (2 * (m + 1)))) (hg : g ∈ gs)
            (x : Fin (2 * (m + 1))) :
            (mapsRotationGraph R).Reachable (orbit R.vertex x)
              (orbit R.vertex (g x)) := by
          rcases hgs g hg with rfl | rfl | rfl | rfl
          · exact (show (mapsRotationGraph R).Adj _ _ from ⟨x, rfl, rfl⟩).reachable
          · have ha : (mapsRotationGraph R).Adj (orbit R.vertex (R.edge.symm x))
                (orbit R.vertex x) :=
              ⟨R.edge.symm x, rfl, by rw [R.edge.apply_symm_apply]⟩
            exact ha.reachable.symm
          · have he : orbit R.vertex (R.vertex x) = orbit R.vertex x :=
              Quotient.sound (show R.vertex.SameCycle (R.vertex x) x from ⟨-1, by
              change R.vertex.symm (R.vertex x) = x
              exact R.vertex.symm_apply_apply x⟩)
            rw [he]
          · have he : orbit R.vertex (R.vertex.symm x) = orbit R.vertex x :=
              Quotient.sound (show R.vertex.SameCycle (R.vertex.symm x) x from ⟨1, by
              change R.vertex (R.vertex.symm x) = x
              exact R.vertex.apply_symm_apply x⟩)
            rw [he]
        have hreach : ∀ (l : List (Equiv.Perm (Fin (2 * (m + 1))))), l ⊆ gs →
            ∀ x : Fin (2 * (m + 1)), (mapsRotationGraph R).Reachable
              (orbit R.vertex x)
              (orbit R.vertex (l.foldl (fun x g => g x) x)) := by
          intro l
          induction l with
          | nil => intro hl x; exact .rfl
          | cons g l ih =>
            intro hl x
            exact (hstep g (hl (List.mem_cons_self)) x).trans
              (ih (fun a ha => hl (List.mem_cons_of_mem g ha)) (g x))
        rw [← hd]
        exact hreach gs (fun _ h => h) d

/-- The vertex orbit of the root dart witnesses nonemptiness. -/
theorem mapsRawVertexNonempty {m : ℕ} (R : RawOrientedRootedMap m) :
    Nonempty (OrbitClass R.rotation.vertex) :=
  ⟨orbit R.rotation.vertex R.rootDart⟩

/-- The vertex graph of the raw map is connected. -/
theorem mapsRawConnected {m : ℕ} (R : RawOrientedRootedMap m) :
    (mapsRotationGraph R.rotation).Connected :=
  mapsRotationGraph_connected R.rotation

/-- The vertex graph metric on the raw map. -/
@[instance_reducible] def mapsRawVertexMetric {m : ℕ} (R : RawOrientedRootedMap m) :
    MetricSpace (OrbitClass R.rotation.vertex) :=
  SimpleGraph.Connected.metricSpace (mapsRawConnected R)

/-- Finiteness of the vertex orbit space. -/
theorem mapsRawVertexFinite {m : ℕ} (R : RawOrientedRootedMap m) :
    Finite (OrbitClass R.rotation.vertex) := inferInstance

/-- Compactness of the vertex orbit space in graph distance. -/
theorem mapsRawVertexCompact {m : ℕ} (R : RawOrientedRootedMap m) :
    @CompactSpace (OrbitClass R.rotation.vertex)
      (mapsRawVertexMetric R).toUniformSpace.toTopologicalSpace := by
  let _ := mapsRawVertexMetric R
  infer_instance

/-- The graph metric topology agrees with its Borel measurable structure. -/
theorem mapsRawVertexBorel {m : ℕ} (R : RawOrientedRootedMap m) :
    @BorelSpace (OrbitClass R.rotation.vertex)
      (mapsRawVertexMetric R).toUniformSpace.toTopologicalSpace
      (@borel _ (mapsRawVertexMetric R).toUniformSpace.toTopologicalSpace) := by
  let V := OrbitClass R.rotation.vertex
  let _ : TopologicalSpace V := (mapsRawVertexMetric R).toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace V := borel V
  exact ⟨rfl⟩

/-- The finite vertex metric space of a raw map, with uniform probability. -/
def rawMapSpace {m : ℕ} (R : RawOrientedRootedMap m) : CompactMeasuredSpace.{0} :=
  let V := OrbitClass R.rotation.vertex
  letI mapsVertexMetric := mapsRawVertexMetric R
  letI mapsVertexNonempty := mapsRawVertexNonempty R
  letI mapsVertexFinite := mapsRawVertexFinite R
  letI mapsVertexFintype := @Fintype.ofFinite V mapsVertexFinite
  letI mapsVertexCompact := mapsRawVertexCompact R
  letI mapsVertexMeasurable := @borel V mapsVertexMetric.toUniformSpace.toTopologicalSpace
  letI mapsVertexBorel := mapsRawVertexBorel R
  @CompactMeasuredSpace.of V mapsVertexMetric mapsVertexNonempty mapsVertexCompact
    mapsVertexMeasurable mapsVertexBorel
    (@pmfLaw V mapsVertexMeasurable (@uniformPMF V mapsVertexFintype mapsVertexNonempty))

private def mapsGraphIso {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Fin (2*m) ≃ Fin (2*m))
    (ha : ∀ d, e (R.edge d) = S.edge (e d))
    (hv : ∀ d, e (R.vertex d) = S.vertex (e d)) :
    mapsRotationGraph R ≃g mapsRotationGraph S := by
  let E := mapOrbitEquiv e hv
  refine ⟨E, fun {a b} => ?_⟩
  constructor
  · rintro ⟨d, hd, hd'⟩
    refine ⟨e.symm d, E.injective ?_, E.injective ?_⟩
    · change orbit S.vertex (e (e.symm d)) = E a
      simpa using hd
    · change orbit S.vertex (e (R.edge (e.symm d))) = E b
      simpa [ha] using hd'
  · rintro ⟨d, rfl, rfl⟩
    refine ⟨e d, rfl, ?_⟩
    change orbit S.vertex (S.edge (e d)) = orbit S.vertex (e (R.edge d))
    rw [ha]

private theorem mapsDist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (e : G ≃g H) (u v : V) : H.dist (e u) (e v) ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  simpa [hp] using SimpleGraph.dist_le (p.map e.toHom)

private theorem rawMapSpace_iso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : (rawMapSpace R).MeasuredIsometry (rawMapSpace S) := by
  obtain ⟨e, he, hv, _⟩ := OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp h
  let F := mapsGraphIso e he hv
  let I : rawMapSpace R ≃ᵢ rawMapSpace S :=
    ⟨F.toEquiv, Isometry.of_dist_eq fun a b => by
      change ((mapsRotationGraph S.rotation).dist (F a) (F b) : ℝ) =
        ((mapsRotationGraph R.rotation).dist a b : ℝ)
      exact_mod_cast le_antisymm (mapsDist_le (mapsRotationGraph_connected _) F a b)
        (by
          have hback := mapsDist_le (mapsRotationGraph_connected _) F.symm (F a) (F b)
          rw [show F.symm (F a) = a from F.toEquiv.symm_apply_apply a,
            show F.symm (F b) = b from F.toEquiv.symm_apply_apply b] at hback
          exact hback)⟩
  refine ⟨I, ?_⟩
  let _ : Fintype (rawMapSpace R) := Fintype.ofFinite (OrbitClass R.rotation.vertex)
  let _ : Fintype (rawMapSpace S) := Fintype.ofFinite (OrbitClass S.rotation.vertex)
  change Measure.map I (pmfLaw uniformPMF : ProbabilityMeasure (rawMapSpace R)).val =
    (pmfLaw uniformPMF : ProbabilityMeasure (rawMapSpace S)).val
  rw [pmfLaw, pmfLaw, PMF.toMeasure_map _ _ I.continuous.measurable]
  congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (I.symm b)]
  · rw [ite_eq_left (I.apply_symm_apply b).symm, uniformPMF_apply, uniformPMF_apply,
      Fintype.card_congr I.toEquiv]
  · intro a _ ha
    exact ite_eq_right (fun hab => ha (I.injective (hab.symm.trans (I.apply_symm_apply b).symm)))
  · simp

theorem rawMapSpace_eq_of_iso {m : ℕ} (R S : RawOrientedRootedMap m)
    (h : RawOrientedRootedMapIso R S) :
    toMeasuredGHSpace (rawMapSpace R) = toMeasuredGHSpace (rawMapSpace S) :=
  (MeasuredGHSpace.toMeasuredGHSpace_eq_iff _ _).mpr (rawMapSpace_iso h)

/-- The whole vertex set with graph distance and uniform vertex probability. -/
def mapSpace {m : ℕ} : MapsRootedMap m → MeasuredGHSpace.{0} :=
  MapsRootedMap.elim (fun R => toMeasuredGHSpace (rawMapSpace R))
    rawMapSpace_eq_of_iso

/-- Finiteness of the face orbit space. -/
theorem mapsRawFaceFinite {m : ℕ} (R : BDGJSRotationSystem m) :
    Finite (OrbitClass (facePerm R)) := inferInstance

/-- The multiset of half-degrees of the face orbits on raw darts. -/
def rawHalfDegrees {m : ℕ} (R : BDGJSRotationSystem m) : Multiset ℕ :=
  letI _mapsFaceFinite := mapsRawFaceFinite R
  letI mapsFaceFintype : Fintype (OrbitClass (facePerm R)) := Fintype.ofFinite _
  (@Finset.univ _ mapsFaceFintype).val.map (fun f => faceDegree f / 2)

private theorem mapsFacePerm_conj {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Fin (2 * m) ≃ Fin (2 * m))
    (ha : ∀ d, e (R.edge d) = S.edge (e d))
    (hv : ∀ d, e (R.vertex d) = S.vertex (e d)) :
    ∀ d, e (facePerm R d) = facePerm S (e d) := by
  intro d
  simp [mapsFacePerm_eq, ha, hv]

private theorem mapsFaceDegree_conj {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Fin (2 * m) ≃ Fin (2 * m))
    (hf : ∀ d, e (facePerm R d) = facePerm S (e d))
    (f : OrbitClass (facePerm R)) :
    faceDegree f = faceDegree (mapOrbitEquiv e hf f) := by
  rw [faceDegree_eq_natCard_orbit, faceDegree_eq_natCard_orbit]
  apply Nat.card_congr (e.subtypeEquiv ?_)
  intro d
  let E := mapOrbitEquiv e hf
  change orbit (facePerm R) d = f ↔ E (orbit (facePerm R) d) = E f
  exact E.injective.eq_iff.symm

theorem rawHalfDegrees_iso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : rawHalfDegrees R.rotation = rawHalfDegrees S.rotation := by
  obtain ⟨e, ha, hv, _⟩ := OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp h
  let hf := mapsFacePerm_conj e ha hv
  let E := mapOrbitEquiv e hf
  let _ : Fintype (OrbitClass (facePerm R.rotation)) := Fintype.ofFinite _
  let _ : Fintype (OrbitClass (facePerm S.rotation)) := Fintype.ofFinite _
  change (Finset.univ : Finset (OrbitClass (facePerm R.rotation))).val.map _ =
    (Finset.univ : Finset (OrbitClass (facePerm S.rotation))).val.map _
  conv_rhs => rw [← Finset.map_univ_equiv E]
  rw [Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro f _
  exact congrArg (· / 2) (mapsFaceDegree_conj e hf f)

/-- Half-degrees of all faces, including the face to the right of the root. -/
def mapHalfDegrees {m : ℕ} : MapsRootedMap m → Multiset ℕ :=
  MapsRootedMap.elim (fun R => rawHalfDegrees R.rotation)
    (fun _ _ => rawHalfDegrees_iso)

theorem mapHalfDegrees_ofRaw {m : ℕ} (R : RawOrientedRootedMap m) :
    mapHalfDegrees (MapsRootedMap.ofRaw R) = rawHalfDegrees R.rotation := by
  rfl

/-- A map with `n-1` edges and `K+1` vertices has `n-K` faces. -/
theorem mapHalfDegrees_card {n K : ℕ} (M : MapsRootedCell n K) :
    (mapHalfDegrees M.1).card = n - K := by
  obtain ⟨R, hR⟩ := Quotient.exists_rep M.1
  change MapsRootedMap.ofRaw R = M.1 at hR
  have hv := M.2
  rw [← hR] at hv ⊢
  change Nat.card (OrbitClass R.rotation.vertex) = K + 1 at hv
  rw [mapHalfDegrees_ofRaw]
  have he := R.rotation.genus_zero
  rw [← mapsFacePerm_eq] at he
  have hn : 2 ≤ n := by have := R.rootDart.isLt; omega
  have hf : (rawHalfDegrees R.rotation).card = Nat.card (OrbitClass (facePerm R.rotation)) := by
    simp [rawHalfDegrees, ← Nat.card_eq_fintype_card]
  rw [hf]
  omega

/-- The product over the half-degrees of all faces, mirroring the Boltzmann weight
in `BGW.RandomMaps.LabelledMobile`. -/
def mapFaceWeight (q : ℕ → ℝ≥0) {m : ℕ} (M : MapsRootedMap m) : ℝ≥0 :=
  ((mapHalfDegrees M).map q).prod

/-- The Boltzmann weight is the product over this list of half-degrees. -/
theorem orientedRootedMapWeight_eq_product (q : ℕ → ℝ≥0) {m : ℕ}
    (M : MapsRootedMap m) :
    mapFaceWeight q M = ((mapHalfDegrees M).map q).prod := rfl

/-- The degree of the face to the right of the root dart, corresponding to
`BoundaryMap.perimeter` after `OrientedRootedBipartiteMap.toBoundaryMap`. -/
def mapsRawPerimeter {m : ℕ} (R : RawOrientedRootedMap m) : ℕ :=
  faceDegree (orbit (facePerm R.rotation) (R.rotation.edge R.rootDart))

/-- Perimeter is unchanged by a root-preserving dart relabelling. -/
theorem mapsRawPerimeter_iso {m : ℕ} (R S : RawOrientedRootedMap m)
    (h : RawOrientedRootedMapIso R S) : mapsRawPerimeter R = mapsRawPerimeter S := by
  obtain ⟨e, ha, hv, hr⟩ := OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp h
  unfold mapsRawPerimeter
  rw [mapsFaceDegree_conj e (mapsFacePerm_conj e ha hv)]
  change faceDegree (orbit (facePerm S.rotation) (e (R.rotation.edge R.rootDart))) = _
  rw [ha, hr]

/-- The boundary perimeter on the rooted quotient. -/
def mapsPerimeter {m : ℕ} : MapsRootedMap m → ℕ :=
  MapsRootedMap.elim mapsRawPerimeter mapsRawPerimeter_iso

/-- The new encoding gives the same right-root face perimeter as BGW. -/
theorem mapsPerimeter_eq_BGW_ofRaw {m : ℕ} (R : RawOrientedRootedMap m) :
    mapsPerimeter (MapsRootedMap.ofRaw R) =
      (OrientedRootedBipartiteMap.ofRaw R).toBoundaryMap.perimeter := by
  rw [OrientedRootedBipartiteMap.toBoundaryMap_ofRaw, BoundaryMap.perimeter_ofRaw]
  change mapsRawPerimeter R = R.toBoundary.perimeter
  rw [mapsRawPerimeter, faceDegree_eq_natCard_orbit, RawBoundaryMap.perimeter]
  apply Nat.card_congr (Equiv.subtypeEquivRight fun d => ?_)
  rw [RawOrientedRootedMap.toBoundary_isExternal_iff]
  exact ⟨fun h => Quotient.eq.mp h.symm, fun h => (Quotient.sound h).symm⟩

/-- The library's boundary perimeter is the full degree of its external face. -/
theorem mapBoundary_perimeter_ofRaw {m : ℕ} (R : RawOrientedRootedMap m) :
    (OrientedRootedBipartiteMap.ofRaw R).toBoundaryMap.perimeter =
      R.toBoundary.rotation.faceDegree R.toBoundary.externalFace := by
  rw [OrientedRootedBipartiteMap.toBoundaryMap_ofRaw, BoundaryMap.perimeter_ofRaw,
    RawBoundaryMap.perimeter_eq_faceDegree]

/-- The finite total Boltzmann weight of a cell of rooted maps. -/
def mapPartition (q : ℕ → ℝ≥0) (n K : ℕ) : ℝ≥0 :=
  ∑ M : MapsRootedCell n K, mapFaceWeight q M.1

/-- Sampling by the Boltzmann weights on a positive-weight size cell. -/
def boltzmannMapPMF (q : ℕ → ℝ≥0) (n K : ℕ) (h : 0 < mapPartition q n K) :
    PMF (MapsRootedCell n K) :=
  BGW.Probability.weightedFinitePMFNNReal (fun M => mapFaceWeight q M.1) h

/-- The one-point metric space is compact. -/
theorem mapsUnitCompact : CompactSpace Unit := inferInstance

/-- The law of the one-point measured metric space. -/
def singletonMapLaw : MapLaw :=
  letI _mapsSingletonCompact := mapsUnitCompact
  pmfLaw (PMF.pure (toMeasuredGHSpace
    (CompactMeasuredSpace.of Unit (pmfLaw (PMF.pure ())))))

/-- The mass assigned to a map equals its Boltzmann weight divided by the partition function. -/
theorem boltzmannMapPMF_apply (q : ℕ → ℝ≥0) (n K : ℕ) (h : 0 < mapPartition q n K)
    (M : MapsRootedCell n K) :
    boltzmannMapPMF q n K h M = (mapFaceWeight q M.1 : ℝ≥0∞) /
      (mapPartition q n K : ℝ≥0∞) := by
  simp only [boltzmannMapPMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply, mapPartition, ENNReal.ofNNReal_finsetSum]

/-- Extract the positive partition function on valid indices. -/
theorem mapsLawPartition_pos (q : ℕ → ℝ≥0) (n K : ℕ) (c : ℝ)
    (h : 0 < mapPartition q n K ∧ 0 < c) : 0 < mapPartition q n K := h.1

/-- Extract the positive scale on valid indices. -/
theorem mapsLawScale_pos (q : ℕ → ℝ≥0) (n K : ℕ) (c : ℝ)
    (h : 0 < mapPartition q n K ∧ 0 < c) : 0 < c := h.2

/-- The scaled metric-measure law of the biconditioned Boltzmann map. Invalid indices
may be filled by the one-point law when forming sequences with eventual compatibility. -/
def boltzmannMapLaw (q : ℕ → ℝ≥0) (n K : ℕ) (c : ℝ) : MapLaw :=
  if h : 0 < mapPartition q n K ∧ 0 < c then
    pmfLaw ((boltzmannMapPMF q n K (mapsLawPartition_pos q n K c h)).map
      (fun M => MeasuredGHSpace.scale c (mapsLawScale_pos q n K c h) (mapSpace M.1)))
  else singletonMapLaw

/-- The probability of a measurable set is the sum of the masses of maps whose scaled
metric spaces land in that set. -/
theorem boltzmannMapLaw_apply (q : ℕ → ℝ≥0) (n K : ℕ) {c : ℝ}
    (h : 0 < mapPartition q n K) (hc : 0 < c) (S : Set MeasuredGHSpace.{0})
    (hS : MeasurableSet S) :
    (boltzmannMapLaw q n K c : Measure MeasuredGHSpace.{0}) S =
      ∑ M : MapsRootedCell n K,
        S.indicator (fun _ => boltzmannMapPMF q n K h M)
          (MeasuredGHSpace.scale c hc (mapSpace M.1)) := by
  let _ : MeasurableSpace (MapsRootedCell n K) := ⊤
  rw [boltzmannMapLaw, dite_eq_left ⟨h, hc⟩]
  change ((boltzmannMapPMF q n K h).map
    (fun M => MeasuredGHSpace.scale c hc (mapSpace M.1))).toMeasure S = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top hS,
    PMF.toMeasure_apply _ (measurable_from_top hS), tsum_fintype]
  rfl

/-- Bounded continuous expectations under the map law are the finite PMF averages. -/
theorem boltzmannMapLaw_integral (q : ℕ → ℝ≥0) (n K : ℕ) {c : ℝ}
    (h : 0 < mapPartition q n K) (hc : 0 < c) (f : BoundedContinuousFunction
      MeasuredGHSpace.{0} ℝ) :
    (∫ x, f x ∂(boltzmannMapLaw q n K c : Measure MeasuredGHSpace.{0})) =
      ∑ M : MapsRootedCell n K,
        (boltzmannMapPMF q n K h M).toReal * f (MeasuredGHSpace.scale c hc (mapSpace M.1)) := by
  let _ : MeasurableSpace (MapsRootedCell n K) := ⊤
  let _ : MeasurableSingletonClass (MapsRootedCell n K) := ⟨fun _ => trivial⟩
  rw [boltzmannMapLaw, dite_eq_left ⟨h, hc⟩]
  change (∫ x, f x ∂((boltzmannMapPMF q n K h).map
    (fun M => MeasuredGHSpace.scale c hc (mapSpace M.1))).toMeasure) = _
  rw [← PMF.toMeasure_map _ _ measurable_from_top,
    integral_map measurable_from_top.aemeasurable f.continuous.aestronglyMeasurable,
    PMF.integral_eq_sum]
  rfl

/-- Uniform weights, with index zero unused for map faces. -/
def uniformMapWeights : ℕ → ℝ≥0 := fun _ => 1

/-- Unit face weights assign weight one to every rooted map. -/
theorem orientedRootedMapWeight_uniform {m : ℕ} (M : MapsRootedMap m) :
    mapFaceWeight uniformMapWeights M = 1 := by
  change ((mapHalfDegrees M).map (fun _ => (1 : ℝ≥0))).prod = 1
  exact Multiset.prod_map_one

/-- Under unit face weights the finite Boltzmann PMF is uniform. -/
theorem boltzmannMapPMF_uniform (n K : ℕ) (h : 0 < mapPartition uniformMapWeights n K)
    (M : MapsRootedCell n K) :
    boltzmannMapPMF uniformMapWeights n K h M = (Fintype.card (MapsRootedCell n K) :
      ℝ≥0∞)⁻¹ := by
  simp [boltzmannMapPMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply, orientedRootedMapWeight_uniform]

/-- The uniform law on rooted maps in the given cell, completed by a point mass at invalid
indices. -/
def uniformMapLaw (n K : ℕ) (c : ℝ) : MapLaw := boltzmannMapLaw uniformMapWeights n K c

/-- The finite fiber with a prescribed inner-face profile and marked boundary degree.
The edge count is the half-perimeter plus the sum of inner half-degrees. The vertex
count is the edge count minus the inner face count plus one. -/
abbrev BoundaryMapFiber (p : ℕ) (inner : Multiset ℕ) :=
  {M : MapsRootedCell (1 + p + inner.sum) (p + inner.sum - inner.card) //
    mapsPerimeter M.1 = 2 * p ∧ mapHalfDegrees M.1 = p ::ₘ inner}

/-- A deterministic row of the prescribed-degree model, indexed by its inner-face count. -/
structure BoundaryRow (m : ℕ) where
  perimeterHalf : ℕ
  perimeter_pos : 0 < perimeterHalf
  inner : Multiset ℕ
  inner_card : inner.card = m
  inner_pos : ∀ k ∈ inner, 0 < k
  nondigon : ∃ k ∈ inner, 2 ≤ k
  realized : Nonempty (BoundaryMapFiber perimeterHalf inner)

namespace BoundaryRow

/-- The square-root factorial moment of the inner half-degrees. -/
def sigma {m : ℕ} (a : BoundaryRow m) : ℝ :=
  Real.sqrt (a.inner.map (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1))).sum

/-- The largest inner half-degree. -/
def delta {m : ℕ} (a : BoundaryRow m) : ℕ := a.inner.sup

private theorem mapsInnerSum_pos (s : Multiset ℕ) (h : ∀ k ∈ s, 0 < k)
    (hbig : ∃ k ∈ s, 2 ≤ k) :
    0 < (s.map (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1))).sum := by
  obtain ⟨k, hk, h2⟩ := hbig
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hk
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have hr : 0 ≤ (r.map (fun x : ℕ => (x : ℝ) * ((x : ℝ) - 1))).sum := by
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    have hjp : (1 : ℝ) ≤ j := by exact_mod_cast h j (Multiset.mem_cons_of_mem hj)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hjp)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h2
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) hr

/-- A nondigon makes the inner factorial moment strictly positive. -/
theorem sigma_pos {m : ℕ} (a : BoundaryRow m) : 0 < a.sigma :=
  Real.sqrt_pos.2 (mapsInnerSum_pos a.inner a.inner_pos a.nondigon)

/-- The vertex-count parameter, one less than the number of vertices. -/
def verticesSubOne {m : ℕ} (a : BoundaryRow m) : ℕ :=
  a.perimeterHalf + a.inner.sum - m

/-- The vertex-count parameter is the half-perimeter plus the inner excess degree sum. -/
theorem verticesSubOne_eq {m : ℕ} (a : BoundaryRow m) :
    a.verticesSubOne = a.perimeterHalf + (a.inner.map (fun k : ℕ => k - 1)).sum := by
  have hsum (s : Multiset ℕ) (h : ∀ k ∈ s, 0 < k) :
      (s.map (fun k : ℕ => k - 1)).sum + s.card = s.sum := by
    induction s using Multiset.induction with
    | empty => rfl
    | cons k s ih =>
      have hk := h k (Multiset.mem_cons_self _ _)
      have hs := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      omega
  have hs := hsum a.inner a.inner_pos
  rw [a.inner_card] at hs
  unfold verticesSubOne
  omega

/-- Finiteness of the boundary fiber of each prescribed row. -/
theorem fiberFinite {m : ℕ} (a : BoundaryRow m) :
    Finite (BoundaryMapFiber a.perimeterHalf a.inner) := inferInstance

/-- The uniform law on the boundary fiber, with the whole-map distance scaled by (c). -/
def boundaryLaw {m : ℕ} (a : BoundaryRow m) (c : ℝ) (hc : 0 < c) : MapLaw := by
  classical
  let _ := a.realized
  let _ := a.fiberFinite
  let _ : Fintype (BoundaryMapFiber a.perimeterHalf a.inner) := Fintype.ofFinite _
  exact pmfLaw (uniformPMF.map (fun M : BoundaryMapFiber a.perimeterHalf a.inner =>
    MeasuredGHSpace.scale c hc (mapSpace M.1.1)))

end BoundaryRow

end
end BiconditionedTreesMaps
