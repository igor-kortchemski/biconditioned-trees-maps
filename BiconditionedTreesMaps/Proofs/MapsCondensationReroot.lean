module

public import BiconditionedTreesMaps.Proofs.MapsTransfer
import BGW.RandomMaps.MapComputation

/-! Swapping the root and a marked dart in a rooted map. -/

public section

set_option autoImplicit false

open BGW.RandomMaps BGW.MetricMeasure ProbabilityTheory
open scoped ENNReal BigOperators

namespace BiconditionedTreesMaps.MapsCondensation

private theorem conjugacy_unique {m : ℕ} (R S : RawOrientedRootedMap m)
    (e f : Fin (2 * m) ≃ Fin (2 * m))
    (he : ∀ i, e (R.rotation.edge i) = S.rotation.edge (e i))
    (hf : ∀ i, f (R.rotation.edge i) = S.rotation.edge (f i))
    (hv : ∀ i, e (R.rotation.vertex i) = S.rotation.vertex (e i))
    (hw : ∀ i, f (R.rotation.vertex i) = S.rotation.vertex (f i))
    (hr : e R.rootDart = f R.rootDart) :
    e = f := by
  apply Equiv.ext
  intro i
  obtain ⟨gs, hg, hi⟩ := R.rotation.connected R.rootDart i
  have hstep (g : Equiv.Perm (Fin (2 * m))) (hg :
      g = R.rotation.edge ∨ g = R.rotation.edge.symm ∨
      g = R.rotation.vertex ∨ g = R.rotation.vertex.symm)
      (j : Fin (2 * m)) (hj : e j = f j) : e (g j) = f (g j) := by
    have hinv (a b : Equiv.Perm (Fin (2 * m)))
        (ha : ∀ j, e (a j) = b (e j)) (hb : ∀ j, f (a j) = b (f j)) :
        e (a.symm j) = f (a.symm j) := by
      apply b.injective
      rw [← ha, ← hb, Equiv.apply_symm_apply, hj]
    rcases hg with rfl | rfl | rfl | rfl
    · rw [he, hf, hj]
    · exact hinv _ _ he hf
    · rw [hv, hw, hj]
    · exact hinv _ _ hv hw
  have hfold (l : List (Equiv.Perm (Fin (2 * m)))) (hl : ∀ g ∈ l,
      g = R.rotation.edge ∨ g = R.rotation.edge.symm ∨
        g = R.rotation.vertex ∨ g = R.rotation.vertex.symm)
      (j : Fin (2 * m)) (hj : e j = f j) :
      e (l.foldl (fun x g => g x) j) = f (l.foldl (fun x g => g x) j) := by
    induction l generalizing j with
    | nil => exact hj
    | cons g l ih =>
      exact ih (fun g hg => hl g (List.mem_cons_of_mem _ hg)) _
        (hstep g (hl g List.mem_cons_self) j hj)
  rw [← hi]
  exact hfold gs hg _ hr

/-- Select a raw representative of each rooted map. This supplies coordinates
for its darts. -/
noncomputable def rootedRepresentative {m : ℕ} (M : MapsRootedMap m) :
    RawOrientedRootedMap m :=
  (Quotient.exists_rep M).choose

@[simp] theorem ofRaw_rootedRepresentative {m : ℕ} (M : MapsRootedMap m) :
    MapsRootedMap.ofRaw (rootedRepresentative M) = M :=
  (Quotient.exists_rep M).choose_spec

private def rerootRaw {m : ℕ} (R : RawOrientedRootedMap m) (i : Fin (2 * m)) :
    RawOrientedRootedMap m := ⟨R.rotation, i⟩

private noncomputable def rerootIso {m : ℕ} (M : MapsRootedMap m) (i : Fin (2 * m)) :
    Fin (2 * m) ≃ Fin (2 * m) :=
  (OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp
    ((Quotient.eq (r := mapsRootedSetoid m)).mp
      (ofRaw_rootedRepresentative (MapsRootedMap.ofRaw (rerootRaw (rootedRepresentative M) i))).symm)).choose

private theorem rerootIso_spec {m : ℕ} (M : MapsRootedMap m) (i : Fin (2 * m)) :
    let R := rootedRepresentative M
    let N := MapsRootedMap.ofRaw (rerootRaw R i)
    let S := rootedRepresentative N
    let e := rerootIso M i
    (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      e i = S.rootDart :=
  (OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp
    ((Quotient.eq (r := mapsRootedSetoid m)).mp
      (ofRaw_rootedRepresentative (MapsRootedMap.ofRaw (rerootRaw (rootedRepresentative M) i))).symm)).choose_spec

private noncomputable def swapDart {m : ℕ} (z : MapsRootedMap m × Fin (2 * m)) :
    MapsRootedMap m × Fin (2 * m) :=
  (MapsRootedMap.ofRaw (rerootRaw (rootedRepresentative z.1) z.2),
    rerootIso z.1 z.2 (rootedRepresentative z.1).rootDart)

private theorem swapDart_involutive {m : ℕ} : Function.Involutive (@swapDart m) := by
  rintro ⟨M, i⟩
  let R := rootedRepresentative M
  let z := swapDart (M, i)
  let N := z.1
  let S := rootedRepresentative N
  let e := rerootIso M i
  obtain ⟨he, hv, hr⟩ := rerootIso_spec M i
  have hi : e R.rootDart = z.2 := rfl
  have hM : MapsRootedMap.ofRaw (rerootRaw S z.2) = M := by
    rw [← ofRaw_rootedRepresentative M]
    apply Quotient.sound
    exact (mapsRootedIso_equivalence m).symm
      (show RawOrientedRootedMapIso R (rerootRaw S z.2) from OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mpr ⟨e, he, hv, hi⟩)
  have he' : rerootIso N z.2 = e.symm := by
    have hh := rerootIso_spec N z.2
    change (∀ d, rerootIso N z.2 (S.rotation.edge d) =
      (rootedRepresentative (MapsRootedMap.ofRaw (rerootRaw S z.2))).rotation.edge
        (rerootIso N z.2 d)) ∧
      (∀ d, rerootIso N z.2 (S.rotation.vertex d) =
        (rootedRepresentative (MapsRootedMap.ofRaw (rerootRaw S z.2))).rotation.vertex
          (rerootIso N z.2 d)) ∧
      rerootIso N z.2 z.2 = (rootedRepresentative (MapsRootedMap.ofRaw (rerootRaw S z.2))).rootDart at hh
    rw [hM] at hh
    change (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) at he
    change (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) at hv
    refine conjugacy_unique (rerootRaw S z.2) R _ _ hh.1 ?_ hh.2.1 ?_ ?_
    · intro d
      change e.symm (S.rotation.edge d) = R.rotation.edge (e.symm d)
      apply e.injective
      rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · intro d
      change e.symm (S.rotation.vertex d) = R.rotation.vertex (e.symm d)
      apply e.injective
      rw [hv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · change rerootIso N z.2 z.2 = e.symm z.2
      rw [hh.2.2, ← hi, Equiv.symm_apply_apply]
  apply Prod.ext
  · exact hM
  · change rerootIso N z.2 S.rootDart = i
    change e i = S.rootDart at hr
    rw [he', ← hr, Equiv.symm_apply_apply]

/-- Swapping the root with a marked dart is a bijection on rooted maps
equipped with one extra dart. -/
noncomputable def swapRootMarkedDart (m : ℕ) :
    (MapsRootedMap m × Fin (2 * m)) ≃ (MapsRootedMap m × Fin (2 * m)) :=
  swapDart_involutive.toPerm swapDart

/-- The extra root does not affect the underlying measured metric space. -/
theorem swapRootMarkedDart_space {m : ℕ} (z : MapsRootedMap m × Fin (2 * m)) :
    mapSpace (swapRootMarkedDart m z).1 = mapSpace z.1 := by
  change mapSpace (MapsRootedMap.ofRaw (rerootRaw (rootedRepresentative z.1) z.2)) = _
  conv_rhs => rw [← ofRaw_rootedRepresentative z.1]
  rfl

/-- The extra root does not affect the half-degree profile. -/
theorem swapRootMarkedDart_profile {m : ℕ} (z : MapsRootedMap m × Fin (2 * m)) :
    mapHalfDegrees (swapRootMarkedDart m z).1 = mapHalfDegrees z.1 := by
  change mapHalfDegrees (MapsRootedMap.ofRaw (rerootRaw (rootedRepresentative z.1) z.2)) = _
  conv_rhs => rw [← ofRaw_rootedRepresentative z.1]
  rfl

/-- The swapped map has as root face the right face of the marked dart. -/
theorem swapRootMarkedDart_perimeter {m : ℕ} (M : MapsRootedMap m) (i : Fin (2 * m)) :
    mapsPerimeter (swapRootMarkedDart m (M, i)).1 =
      faceDegree (orbit (facePerm (rootedRepresentative M).rotation)
        ((rootedRepresentative M).rotation.edge i)) := by rfl

/-- Each face of half-degree `p` supplies exactly `2 * p` choices of a dart
with that face on its right. -/
theorem card_markedDarts_of_halfDegree {m : ℕ} (M : MapsRootedMap m) (p : ℕ) :
    Nat.card {i : Fin (2 * m) //
      mapsPerimeter (swapRootMarkedDart m (M, i)).1 = 2 * p} =
      2 * p * (mapHalfDegrees M).count p := by
  classical
  let R := rootedRepresentative M
  let F := OrbitClass (facePerm R.rotation)
  let rightFace : Fin (2 * m) → F := fun i =>
    orbit (facePerm R.rotation) (R.rotation.edge i)
  let P := {f : F // faceDegree f = 2 * p}
  let fibers : P → Type := fun f => {d : Fin (2 * m) // orbit (facePerm R.rotation) d = f.1}
  let E : {i : Fin (2 * m) // faceDegree (rightFace i) = 2 * p} ≃ Sigma fibers := {
    toFun := fun i => ⟨⟨rightFace i.1, i.2⟩, ⟨R.rotation.edge i.1, rfl⟩⟩
    invFun := fun z => ⟨R.rotation.edge.symm z.2.1, by
      change faceDegree (orbit (facePerm R.rotation) (R.rotation.edge
        (R.rotation.edge.symm z.2.1))) = 2 * p
      rw [Equiv.apply_symm_apply, z.2.2]
      exact z.1.2⟩
    left_inv := fun i => Subtype.ext (R.rotation.edge.symm_apply_apply i.1)
    right_inv := by
      rintro ⟨⟨f, hf⟩, ⟨d, hd⟩⟩
      change orbit (facePerm R.rotation) d = f at hd
      subst f
      apply Sigma.subtype_ext
      · apply Subtype.ext
        change rightFace (R.rotation.edge.symm d) = _
        simp [rightFace]
      · exact R.rotation.edge.apply_symm_apply d
  }
  let mapsCondensationFaceFintype : Fintype F := Fintype.ofFinite F
  let mapsCondensationPFintype : Fintype P := Fintype.ofFinite P
  change Nat.card {i : Fin (2 * m) // faceDegree (rightFace i) = 2 * p} =
    2 * p * (mapHalfDegrees M).count p
  have hcount : Nat.card P = (mapHalfDegrees M).count p := by
    conv_rhs => rw [← ofRaw_rootedRepresentative M, mapHalfDegrees_ofRaw]
    rw [rawHalfDegrees, Multiset.count_map]
    have htest (f : F) : (p = faceDegree f / 2) = (faceDegree f = 2 * p) := by
      obtain ⟨k, _, hk⟩ := (mapHalfDegrees_spec_ofRaw R).1 f
      rw [hk]
      simp [eq_comm]
    simp only [htest]
    rw [← Finset.filter_val, ← Finset.card_def]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [Nat.card_congr E, Nat.card_sigma]
  conv_lhs =>
    enter [2, f]
    change Nat.card {d : Fin (2 * m) // orbit (facePerm R.rotation) d = f.1}
    rw [← faceDegree_eq_natCard_orbit, f.2]
  rw [Finset.sum_const, nsmul_eq_mul]
  change Fintype.card P * (2 * p) = _
  rw [← Nat.card_eq_fintype_card, hcount, Nat.mul_comm]

/-- The extra root does not affect the vertex count. -/
theorem swapRootMarkedDart_vertexCount {m : ℕ} (z : MapsRootedMap m × Fin (2 * m)) :
    mapsVertexCount (swapRootMarkedDart m z).1 = mapsVertexCount z.1 := by
  change mapsVertexCount (MapsRootedMap.ofRaw (rerootRaw (rootedRepresentative z.1) z.2)) = _
  conv_rhs => rw [← ofRaw_rootedRepresentative z.1]
  rfl

/-- Count maps of a specified profile and unrooted-space property by exchanging
the root with a dart incident to a face of the specified half-degree. -/
theorem count_profile_mul_eq_count_rooted_mul {m : ℕ} (K p : ℕ) (d : Multiset ℕ)
    (A : MeasuredGHSpace.{0} → Prop) :
    Nat.card {M : MapsRootedMap m //
      mapsVertexCount M = K ∧ mapHalfDegrees M = d ∧ A (mapSpace M)} *
        (2 * p * d.count p) =
      Nat.card {M : MapsRootedMap m //
        mapsVertexCount M = K ∧ mapHalfDegrees M = d ∧ A (mapSpace M) ∧
          mapsPerimeter M = 2 * p} * (2 * m) := by
  classical
  let X := {M : MapsRootedMap m //
    mapsVertexCount M = K ∧ mapHalfDegrees M = d ∧ A (mapSpace M)}
  let Y := {M : MapsRootedMap m //
    mapsVertexCount M = K ∧ mapHalfDegrees M = d ∧ A (mapSpace M) ∧ mapsPerimeter M = 2 * p}
  let W : X → Type := fun M =>
    {i : Fin (2 * m) // mapsPerimeter (swapRootMarkedDart m (M.1, i)).1 = 2 * p}
  let g := swapRootMarkedDart m
  have g_inv (z : MapsRootedMap m × Fin (2 * m)) : g (g z) = z :=
    swapDart_involutive z
  have hcount : Nat.card (Sigma W) = Nat.card X * (2 * p * d.count p) := by
    let mapsCondensationRootedFinite := mapsRootedFinite m
    let mapsCondensationXFintype : Fintype X := Fintype.ofFinite X
    rw [Nat.card_sigma]
    have hW (M : X) : Nat.card (W M) = 2 * p * d.count p := by
      exact (card_markedDarts_of_halfDegree M.1 p).trans (by rw [M.2.2.1])
    simp only [hW, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rfl
  let e : Sigma W ≃ Y × Fin (2 * m) := {
    toFun := fun z => by
      let w := g (z.1.1, z.2.1)
      refine (⟨w.1, ?_, ?_, ?_, z.2.2⟩, w.2)
      · exact (swapRootMarkedDart_vertexCount _).trans z.1.2.1
      · exact (swapRootMarkedDart_profile _).trans z.1.2.2.1
      · exact (swapRootMarkedDart_space _).symm ▸ z.1.2.2.2
    invFun := fun z => by
      let w := g (z.1.1, z.2)
      refine ⟨⟨w.1, ?_, ?_, ?_⟩, ⟨w.2, ?_⟩⟩
      · exact (swapRootMarkedDart_vertexCount _).trans z.1.2.1
      · exact (swapRootMarkedDart_profile _).trans z.1.2.2.1
      · exact (swapRootMarkedDart_space _).symm ▸ z.1.2.2.2.1
      · change mapsPerimeter (g (g (z.1.1, z.2))).1 = _
        rw [g_inv]
        exact z.1.2.2.2.2
    left_inv := by
      intro z
      apply Sigma.subtype_ext
      · apply Subtype.ext
        exact congrArg Prod.fst (g_inv (z.1.1, z.2.1))
      · exact congrArg Prod.snd (g_inv (z.1.1, z.2.1))
    right_inv := by
      intro z
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst (g_inv (z.1.1, z.2))
      · change (g (g (z.1.1, z.2))).2 = z.2
        exact congrArg Prod.snd (g_inv (z.1.1, z.2))
  }
  change Nat.card X * _ = Nat.card Y * _
  rw [← hcount, Nat.card_congr e, Nat.card_prod, Nat.card_fin]

private theorem map_uniform_apply {X : Type} {Z : Type*} [Fintype X] [Nonempty X]
    (f : X → Z) (z : Z) :
    ((uniformPMF : PMF X).map f) z =
      (Nat.card {x // f x = z} : ℝ≥0∞) / Nat.card X := by
  classical
  rw [PMF.map_apply, tsum_fintype, div_eq_mul_inv]
  simp only [uniformPMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply]
  have hsum : (∑ _ : X, (1 : ℝ≥0∞)) = Nat.card X := by
    simp [Nat.card_eq_fintype_card]
  simp only [ENNReal.coe_one, hsum, one_div, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, eq_comm (a := z)]

private theorem uniform_image_eq {X Y : Type} {Z : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Z) (g : Y → Z) {u v : ℕ} (hu : 0 < u)
    (ht : Nat.card X * u = Nat.card Y * v)
    (h : ∀ z, Nat.card {x // f x = z} * u = Nat.card {y // g y = z} * v) :
    (uniformPMF : PMF X).map f = (uniformPMF : PMF Y).map g := by
  ext z
  rw [map_uniform_apply, map_uniform_apply]
  have hX0 : Nat.card X ≠ 0 := Nat.card_pos.ne'
  have hY0 : Nat.card Y ≠ 0 := Nat.card_pos.ne'
  have hl : (Nat.card {x // f x = z} : ℝ≥0∞) / Nat.card X ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (by exact_mod_cast hX0)
  have hr : (Nat.card {y // g y = z} : ℝ≥0∞) / Nat.card Y ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (by exact_mod_cast hY0)
  rw [← ENNReal.ofReal_toReal hl, ← ENNReal.ofReal_toReal hr]
  congr 1
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [div_eq_div_iff (by exact_mod_cast hX0) (by exact_mod_cast hY0)]
  have hX : (Nat.card X : ℝ) * u = Nat.card Y * v := by exact_mod_cast ht
  have hz : (Nat.card {x // f x = z} : ℝ) * u = Nat.card {y // g y = z} * v := by
    exact_mod_cast h z
  apply mul_right_cancel₀ (show (u : ℝ) ≠ 0 by exact_mod_cast hu.ne')
  calc
    _ = (Nat.card {x // f x = z} : ℝ) * (Nat.card Y * u) := by ring
    _ = (Nat.card {y // g y = z} : ℝ) * (v * Nat.card Y) := by linear_combination Nat.card Y * hz
    _ = _ := by linear_combination - (Nat.card {y // g y = z} : ℝ) * hX

/-- The uniform profile law on unrooted measured spaces equals the law of the
same profile with its root face prescribed to have half-degree `a.perimeterHalf`. -/
theorem scaledProfileLaw_eq_boundaryLaw {n K m : ℕ}
    (d : MapsTransfer.RealizedProfile n K) (a : BoundaryRow m)
    (hd : d.val = a.perimeterHalf ::ₘ a.inner)
    (hn : n = 1 + a.perimeterHalf + a.inner.sum)
    (hK : K = a.perimeterHalf + a.inner.sum - a.inner.card)
    (c : ℝ) (hc : 0 < c) :
    MapsTransfer.scaledProfileLaw d c hc = a.boundaryLaw c hc := by
  classical
  subst n
  subst K
  let n := 1 + a.perimeterHalf + a.inner.sum
  let K := a.perimeterHalf + a.inner.sum - a.inner.card
  let X := {M : MapsRootedCell n K // mapHalfDegrees M.val = d.val}
  let Y := BoundaryMapFiber a.perimeterHalf a.inner
  let P (A : MeasuredGHSpace.{0} → Prop) := {M : MapsRootedMap (n - 1) //
    mapsVertexCount M = K + 1 ∧ mapHalfDegrees M = d.val ∧ A (mapSpace M)}
  let Q (A : MeasuredGHSpace.{0} → Prop) := {M : MapsRootedMap (n - 1) //
    mapsVertexCount M = K + 1 ∧ mapHalfDegrees M = d.val ∧ A (mapSpace M) ∧
      mapsPerimeter M = 2 * a.perimeterHalf}
  let X_A (A : MeasuredGHSpace.{0} → Prop) := {M : X // A (mapSpace M.1.1)}
  let Y_A (A : MeasuredGHSpace.{0} → Prop) := {M : Y // A (mapSpace M.1.1)}
  let e (A) : X_A A ≃ P A := {
    toFun := fun M => ⟨M.1.1.1, M.1.1.2, M.1.2, M.2⟩
    invFun := fun M => ⟨⟨⟨M.1, M.2.1⟩, M.2.2.1⟩, M.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let f (A) : Y_A A ≃ Q A := {
    toFun := fun M => ⟨M.1.1.1, M.1.1.2, M.1.2.2.trans hd.symm, M.2, M.1.2.1⟩
    invFun := fun M => ⟨⟨⟨M.1, M.2.1⟩, M.2.2.2.2, M.2.2.1.trans hd⟩, M.2.2.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let mapsCondensationNonemptyX : Nonempty X := by
    obtain ⟨M, hM⟩ := d.property
    exact ⟨⟨M, hM⟩⟩
  let mapsCondensationNonemptyY : Nonempty Y := a.realized
  let mapsCondensationFintypeX : Fintype X := Fintype.ofFinite _
  let mapsCondensationFintypeY : Fintype Y := Fintype.ofFinite _
  have ht (A : MeasuredGHSpace.{0} → Prop) :
      Nat.card (X_A A) * (2 * a.perimeterHalf * d.val.count a.perimeterHalf) =
        Nat.card (Y_A A) * (2 * (n - 1)) := by
    rw [Nat.card_congr (e A), Nat.card_congr (f A)]
    exact count_profile_mul_eq_count_rooted_mul (K + 1) a.perimeterHalf d.val A
  have hp : 0 < d.val.count a.perimeterHalf := by
    rw [Multiset.count_pos, hd]
    exact Multiset.mem_cons_self _ _
  unfold MapsTransfer.scaledProfileLaw MapsTransfer.profilePMF MapsTransfer.uniformFiber
    BoundaryRow.boundaryLaw
  rw [PMF.map_comp]
  congr 1
  change (uniformPMF : PMF X).map (fun M => MeasuredGHSpace.scale c hc (mapSpace M.1.1)) =
    (uniformPMF : PMF Y).map (fun M => MeasuredGHSpace.scale c hc (mapSpace M.1.1))
  refine uniform_image_eq (X := X) (Y := Y) (Z := MeasuredGHSpace.{0})
    (fun M => MeasuredGHSpace.scale c hc (mapSpace M.1.1))
    (fun M => MeasuredGHSpace.scale c hc (mapSpace M.1.1)) (u := 2 * a.perimeterHalf * d.val.count a.perimeterHalf)
    (v := 2 * (n - 1)) (by have := a.perimeter_pos; positivity) ?_ ?_
  · have hx : Nat.card (X_A fun _ => True) = Nat.card X :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
    have hy : Nat.card (Y_A fun _ => True) = Nat.card Y :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
    rw [← hx, ← hy]
    exact ht (fun _ => True)
  · intro z
    exact ht (fun S => MeasuredGHSpace.scale c hc S = z)

end BiconditionedTreesMaps.MapsCondensation
