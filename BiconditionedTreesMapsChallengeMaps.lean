/- Portions from random-trees-lean, copyright (c) 2026 Igor Kortchemski.
Released under the Apache 2.0 license. -/
module

public import Mathlib

/-!
Rooted bipartite maps are encoded by dart permutations modulo relabelling.
Boltzmann weights are products over face half-degrees. The laws use the
whole vertex metric space with uniform mass and the GHP topology.
`MapInvariancePrinciple` is an explicit hypothesis supplying Marzouk's
prescribed-degree limit results. Its sphere field characterizes the Brownian
sphere parameter, since quadrangulations with boundary length four meet its
premises and their laws have at most one limit.

Four definition holes are pinned by compared characterizations.
Every measured-space class has a representative. `dist_toMeasuredGHSpace`
fixes its GHP distances by the common-embedding infimum. `metricSpace_dist` fixes the metric for each connectedness
witness by shortest-path distance. `dist_point` fixes the coding pseudometric
using the path values and the interval minimum. In each case the distance
determines the entire (pseudo)metric structure by extensionality.
`maps_law_eq_iff` fixes all finite-dimensional Gaussian marginals by their means
and covariances. Evaluation cylinders generate the continuous-path Borel
σ-algebra, so those marginals determine the Brownian bridge law.
-/

@[expose] public section
noncomputable section
universe u
set_option autoImplicit false
set_option warn.sorry false
set_option linter.auxLemma false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.style.longLine false
set_option maxHeartbeats 0
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ProbabilityTheory ENNReal NNReal BigOperators Topology Asymptotics
-- Reached theorem bodies are compared under their original names. Elaborate the
-- proofs locally, normalize universe levels, and add kernel-checked declarations
-- with the private auxiliary names used by the development and dependency.
open Lean Elab Command in
private meta def reachedName (name : String) : Name :=
  (name.splitOn ".").foldl (fun n part =>
    match part.toNat? with | some i => .num n i | none => .str n part) .anonymous
open Lean Elab Command in
elab "reachedProof " name:str " : " ty:term " := " proof:term : command => withFreshMacroScope do
  let helper ← MonadQuotation.addMacroScope `mapsReachedProof
  elabCommand (← `(theorem $(mkIdent helper) : $ty := $proof))
  let some (.thmInfo info) := (← getEnv).find? ((← getCurrNamespace) ++ helper)
    | throwError "could not find the elaborated proof"
  let original := reachedName name.getString
  let value := info.value.replace fun
    | .const n levels => some (.const n (levels.map Level.normalize))
    | _ => none
  liftCoreM <| addDecl (.thmDecl { info with name := original, all := [original], value })
macro "reached% " name:str : term => pure (Lean.mkIdent (reachedName name.getString))
namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
/-- The connected-graph path metric, pinned by `metricSpace_dist`. -/
@[instance_reducible] noncomputable def Connected.metricSpace (hG : G.Connected) : MetricSpace V where
  dist u v := (G.dist u v : ℝ)
  dist_self := by sorry
  dist_comm := by sorry
  dist_triangle := by sorry
  eq_of_dist_eq_zero := by sorry
theorem Connected.metricSpace_dist (hG : G.Connected) (x y : V) :
    @Dist.dist V (hG.metricSpace.toDist) x y = (G.dist x y : ℝ) := rfl
end SimpleGraph
namespace BGW.Probability
/-- The law `x ↦ W x / ∑ y, W y` on a finite type, for weights whose total is neither `0` nor `∞`. -/
noncomputable def weightedFinitePMF {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) : PMF X := PMF.normalize W (by rwa [tsum_fintype]) (by rwa [tsum_fintype])
/-- The mass of a point is its weight divided by the total weight. -/
theorem weightedFinitePMF_apply {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) (x : X) :
    weightedFinitePMF W h0 htop x = W x / ∑ y, W y := by rw [weightedFinitePMF, PMF.normalize_apply, tsum_fintype, div_eq_mul_inv]
/-- The law `x ↦ W x / ∑ y, W y` for weights in `ℝ≥0` with a positive total. -/
noncomputable def weightedFinitePMFNNReal {X : Type*} [Fintype X] (W : X → ℝ≥0) (h : 0 < ∑ x, W x) : PMF X :=
  weightedFinitePMF (fun x => (W x : ℝ≥0∞))
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact_mod_cast h.ne')
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact ENNReal.coe_ne_top)
end BGW.Probability
namespace BGW.RandomMaps
/-- Permutation orbits, quotienting by Mathlib's `SameCycle` relation. -/
abbrev OrbitClass {D : Type*} (f : Equiv.Perm D) := Quotient (Equiv.Perm.SameCycle.setoid f)
/-- The orbit containing a chosen dart. -/
def orbit {D : Type*} (f : Equiv.Perm D) (d : D) : OrbitClass f := Quotient.mk _ d
/-- Reachability by a finite word in `α`, `σ`, and their inverses. -/
def RotationConnected {D : Type*} (α σ : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
      (gs.foldl (fun x g => g x) d = e)
/-- A connected bipartite genus-zero rotation system on `2m` darts. -/
structure BDGJSRotationSystem (m : ℕ) where
  /-- The fixed-point-free involution pairing the two darts of each edge. -/
  edge : Equiv.Perm (Fin (2 * m))
  /-- The cyclic permutation of darts around vertices. -/
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  bipartite : ∃ c : Fin (2 * m) → Bool,
    (∀ d, c (edge d) = !c d) ∧ ∀ d, c (vertex d) = c d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2
/-- The face permutation, applying `α` first and then `σ`. -/
def facePerm {m : ℕ} (R : BDGJSRotationSystem m) : Equiv.Perm (Fin (2 * m)) := R.edge.trans R.vertex
/-- A raw oriented rooted map before choosing a point. -/
structure RawOrientedRootedMap (m : ℕ) where
  /-- The underlying rotation system. -/
  rotation : BDGJSRotationSystem m
  /-- The distinguished oriented root dart. -/
  rootDart : Fin (2 * m)
/-- Isomorphism preserving rotations and the root dart before pointing. -/
def RawOrientedRootedMapIso {m : ℕ} (R S : RawOrientedRootedMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart
theorem rawOrientedRootedMapIso_equivalence (m : ℕ) :
    Equivalence (@RawOrientedRootedMapIso m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R; exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
  · rintro R S ⟨e, hα, hσ, hr⟩; have hα' : ∀ d, e.symm (S.rotation.edge d) = R.rotation.edge (e.symm d) := by
      intro d; apply e.injective; simpa using (hα (e.symm d)).symm
    have hσ' : ∀ d, e.symm (S.rotation.vertex d) = R.rotation.vertex (e.symm d) := by
      intro d; apply e.injective; simpa using (hσ (e.symm d)).symm
    exact ⟨e.symm, hα', hσ', by apply e.injective; simpa using hr.symm⟩
  · rintro R S T ⟨e, hα, hσ, hr⟩ ⟨e', hα', hσ', hr'⟩; refine ⟨e.trans e', ?_, ?_, ?_⟩
    · intro d; simp only [Equiv.trans_apply, hα, hα']
    · intro d; simp only [Equiv.trans_apply, hσ, hσ']
    · simp only [Equiv.trans_apply, hr, hr']
namespace OrientedRootedBipartiteMap
/-- An oriented rooted isomorphism in terms of commuting darts and the root. -/
theorem rawOrientedRootedMapIso_iff {m : ℕ} {R S : RawOrientedRootedMap m} :
    RawOrientedRootedMapIso R S ↔ ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      e R.rootDart = S.rootDart := by
  constructor
  · rintro ⟨e, hα, hσ, hr⟩; exact ⟨e, hα, hσ, hr⟩
  · rintro ⟨e, hα, hσ, hr⟩; exact ⟨e, hα, hσ, hr⟩
end OrientedRootedBipartiteMap
theorem finite_rawOrientedRootedMap (m : ℕ) : Finite (RawOrientedRootedMap m) := by
  let _ : Finite (BDGJSRotationSystem m) :=
    Finite.of_injective (fun R => (R.edge, R.vertex)) (by
      intro R S h; have he := congrArg Prod.fst h; have hv := congrArg Prod.snd h; cases R; cases S; cases he; cases hv
      rfl)
  let E : RawOrientedRootedMap m ≃ BDGJSRotationSystem m × Fin (2 * m) :=
    { toFun := fun R => (R.rotation, R.rootDart)
      invFun := fun x => { rotation := x.1, rootDart := x.2 }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm
/-- The cardinality of one face orbit, counted with corner multiplicity. -/
def faceDegree {m : ℕ} {R : BDGJSRotationSystem m} (f : OrbitClass (facePerm R)) : ℕ := Nat.card {d // orbit (facePerm R) d = f}
/-- The degree of a face is the number of darts in its face orbit. -/
theorem faceDegree_eq_natCard_orbit {m : ℕ} {R : BDGJSRotationSystem m} (f : OrbitClass (facePerm R)) :
    faceDegree f = Nat.card {d : Fin (2 * m) // orbit (facePerm R) d = f} := by rw [faceDegree]
end BGW.RandomMaps
namespace BGW.MetricMeasure
variable {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
/-- The costs of all common ambient realizations in the same universe, with their Borel measurable structures and isometric embeddings
of the whole carriers. The compactness and Borel assumptions are not used by the formula; they fix its domain. Compactness of both
carriers, together with their nonemptiness (automatic for the carriers of probability measures, as in `CompactMeasuredSpace`), makes
the Hausdorff distance between the embedded carriers finite. Compactness alone does not exclude an empty carrier facing a nonempty one,
in which case Mathlib's real `hausdorffDist` takes its default value `0`. The Borel assumptions make the isometric embeddings
measurable, so that the pushforward measures in the Lévy–Prokhorov term are meaningful (`Measure.map` of a non-measurable map is `0`);
they play no role in the finiteness of the Hausdorff term. -/
@[nolint unusedArguments]
def ghpCosts [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y] (μ : Measure X) (ν : Measure Y) : Set ℝ :=
  {r | ∃ Z : Type u, ∃ m : MetricSpace Z,
    letI := m
    letI : TopologicalSpace Z := m.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace Z := borel Z
    ∃ i : X → Z, ∃ j : Y → Z, Isometry i ∧ Isometry j ∧
      r = levyProkhorovDist (μ.map i) (ν.map j) + hausdorffDist (range i) (range j)}
/-- The GHP infimum on represented compact measured spaces, before passage to measure-preserving isometry classes. Its compactness and
Borel assumptions fix the domain, as explained for `ghpCosts`: they are what makes the costs meaningful, for nonempty carriers. -/
noncomputable def ghpDistance [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) : ℝ := sInf (ghpCosts μ ν)
/-- A nonempty compact metric space equipped with a Borel probability measure. Carriers lie in one fixed universe; the type of all
represented spaces lies in the next universe. No full-support assumption is imposed. -/
structure CompactMeasuredSpace where
  /-- The whole underlying space, including points outside the measure support. -/
  carrier : Type u
  /-- The metric structure on the carrier. -/
  metric : MetricSpace carrier
  nonempty : Nonempty carrier
  compact : @CompactSpace carrier metric.toUniformSpace.toTopologicalSpace
  /-- The measurable structure, required below to be the Borel structure. -/
  measurable : MeasurableSpace carrier
  borel : @BorelSpace carrier metric.toUniformSpace.toTopologicalSpace measurable
  /-- The probability measure on the carrier, without a full-support requirement. -/
  law : @ProbabilityMeasure carrier measurable
namespace CompactMeasuredSpace
instance instCoeSortTypeSucc : CoeSort CompactMeasuredSpace.{u} (Type u) := ⟨carrier⟩
instance instMetricSpaceCarrier (X : CompactMeasuredSpace) : MetricSpace X := X.metric
instance instNonemptyCarrier (X : CompactMeasuredSpace) : Nonempty X := X.nonempty
instance instCompactSpaceCarrier (X : CompactMeasuredSpace) : CompactSpace X := X.compact
instance instMeasurableSpaceCarrier (X : CompactMeasuredSpace) : MeasurableSpace X := X.measurable
instance instBorelSpaceCarrier (X : CompactMeasuredSpace) : BorelSpace X := X.borel
/-- Bundle an existing space and its actual probability measure. -/
def of (X : Type u) [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) : CompactMeasuredSpace.{u} where
  carrier := X
  metric := inferInstance
  nonempty := inferInstance
  compact := inferInstance
  measurable := inferInstance
  borel := inferInstance
  law := μ
/-- The GHP infimum on represented spaces. -/
noncomputable def distance (X Y : CompactMeasuredSpace.{u}) : ℝ := ghpDistance (X.law : Measure X) (Y.law : Measure Y)
end CompactMeasuredSpace
/-- A compact metric probability space together with one distinguished point. -/
structure RootedCompactMeasuredSpace where
  /-- The underlying compact metric probability space. -/
  space : CompactMeasuredSpace.{u}
  /-- The distinguished point of the whole carrier, with no support requirement. -/
  root : space
namespace CompactMeasuredSpace
/-- Measure-preserving isometry of the whole compact space. Null-measure points are retained, unlike a quotient identifying only the
measure supports. -/
def MeasuredIsometry (X Y : CompactMeasuredSpace.{u}) : Prop := ∃ e : X ≃ᵢ Y, (X.law : Measure X).map e = (Y.law : Measure Y)
theorem measuredIsometry_refl (X : CompactMeasuredSpace.{u}) : MeasuredIsometry X X := by
  refine ⟨IsometryEquiv.refl X, ?_⟩; exact Measure.map_id
theorem measuredIsometry_symm {X Y : CompactMeasuredSpace.{u}} (h : MeasuredIsometry X Y) : MeasuredIsometry Y X := by
  obtain ⟨e, he⟩ := h; refine ⟨e.symm, ?_⟩
  rw [← he, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
  simp only [Function.comp_def, e.symm_apply_apply, Measure.map_id']
theorem measuredIsometry_trans {X Y Z : CompactMeasuredSpace.{u}}
    (hXY : MeasuredIsometry X Y) (hYZ : MeasuredIsometry Y Z) : MeasuredIsometry X Z := by
  obtain ⟨e, he⟩ := hXY; obtain ⟨f, hf⟩ := hYZ; refine ⟨e.trans f, ?_⟩; change (X.law : Measure X).map (f ∘ e) = _
  rw [← Measure.map_map f.continuous.measurable e.continuous.measurable, he, hf]
/-- The whole-space measured-isometry equivalence relation on compact measured spaces. -/
def measuredIsometrySetoid : Setoid CompactMeasuredSpace.{u} where
  r := MeasuredIsometry
  iseqv := ⟨measuredIsometry_refl, measuredIsometry_symm, measuredIsometry_trans⟩
end CompactMeasuredSpace
/-- Compact measured spaces modulo measure-preserving isometry of the whole space, equipped below with the GHP topology. -/
def MeasuredGHSpace : Type (u + 1) := Quotient CompactMeasuredSpace.measuredIsometrySetoid.{u}
/-- Take the class of a compact measured space under whole-space measured isometry. -/
def toMeasuredGHSpace (X : CompactMeasuredSpace.{u}) : MeasuredGHSpace.{u} := Quotient.mk CompactMeasuredSpace.measuredIsometrySetoid X
namespace MeasuredGHSpace
/-- The GHP pseudometric, pinned by `dist_toMeasuredGHSpace`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace MeasuredGHSpace.{u} := sorry
-- The GHP metric hole contributes the original height to the Borel instance.
run_cmd Lean.modifyEnv fun env =>
  Lean.setDefHeightOverride env `BGW.MetricMeasure.MeasuredGHSpace.instPseudoMetricSpace 34
noncomputable instance instMeasurableSpace : MeasurableSpace MeasuredGHSpace.{u} := borel _
instance instBorelSpace : BorelSpace MeasuredGHSpace.{u} := ⟨rfl⟩
/-- Distances in the quotient are literally the original ambient infima. -/
theorem dist_toMeasuredGHSpace (X Y : CompactMeasuredSpace.{u}) :
    dist (toMeasuredGHSpace X) (toMeasuredGHSpace Y) = CompactMeasuredSpace.distance X Y := by sorry
/-- Equality in this quotient means whole-space measured isometry, including points outside the measure support. -/
theorem toMeasuredGHSpace_eq_iff (X Y : CompactMeasuredSpace.{u}) :
    toMeasuredGHSpace X = toMeasuredGHSpace Y ↔ CompactMeasuredSpace.MeasuredIsometry X Y := Quotient.eq
end MeasuredGHSpace
namespace RootedCompactMeasuredSpace
/-- A whole-carrier isometry preserving the measure and the distinguished point. -/
def MeasuredIsometry (X Y : RootedCompactMeasuredSpace.{u}) : Prop :=
  ∃ e : X.space ≃ᵢ Y.space,
    (X.space.law : Measure X.space).map e = (Y.space.law : Measure Y.space) ∧
      e X.root = Y.root
theorem measuredIsometry_refl (X : RootedCompactMeasuredSpace.{u}) :
    MeasuredIsometry X X := ⟨IsometryEquiv.refl X.space, Measure.map_id, rfl⟩
theorem measuredIsometry_symm {X Y : RootedCompactMeasuredSpace.{u}}
    (h : MeasuredIsometry X Y) : MeasuredIsometry Y X := by
  obtain ⟨e, he, hroot⟩ := h; refine ⟨e.symm, ?_, ?_⟩
  · rw [← he, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp only [Function.comp_def, e.symm_apply_apply, Measure.map_id']
  · rw [← hroot, e.symm_apply_apply]
theorem measuredIsometry_trans {X Y Z : RootedCompactMeasuredSpace.{u}}
    (hXY : MeasuredIsometry X Y) (hYZ : MeasuredIsometry Y Z) :
    MeasuredIsometry X Z := by
  obtain ⟨e, he, heroot⟩ := hXY; obtain ⟨f, hf, hfroot⟩ := hYZ; refine ⟨e.trans f, ?_, ?_⟩
  · change (X.space.law : Measure X.space).map (f ∘ e) = _
    rw [← Measure.map_map f.continuous.measurable e.continuous.measurable, he, hf]
  · change f (e X.root) = Z.root; rw [heroot, hfroot]
/-- Root- and measure-preserving isometry is the equivalence relation used for the quotient. -/
def measuredIsometrySetoid : Setoid RootedCompactMeasuredSpace.{u} where
  r := MeasuredIsometry
  iseqv := ⟨measuredIsometry_refl, measuredIsometry_symm, measuredIsometry_trans⟩
end RootedCompactMeasuredSpace
/-- Rooted compact metric probability spaces modulo whole-carrier measured rooted isometry. -/
def RootedMeasuredGHSpace : Type (u + 1) := Quotient RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
/-- Take the class under whole-carrier isometries preserving the root and measure. -/
def toRootedMeasuredGHSpace (X : RootedCompactMeasuredSpace.{u}) : RootedMeasuredGHSpace.{u} :=
  Quotient.mk RootedCompactMeasuredSpace.measuredIsometrySetoid X
namespace RootedMeasuredGHSpace
/-- Forget the root while keeping the whole compact measured space. -/
def forgetRoot : RootedMeasuredGHSpace.{u} → MeasuredGHSpace.{u} :=
  Quotient.lift (fun X : RootedCompactMeasuredSpace.{u} ↦ toMeasuredGHSpace X.space) (by
    intro X Y h; obtain ⟨e, he, -⟩ := h; exact Quotient.sound ⟨e, he⟩)
end RootedMeasuredGHSpace
/-- A carrier whose distances are multiplied by one fixed positive real number. -/
def ScaledMetric (_c : Set.Ioi (0 : ℝ)) (X : Type u) : Type u := X
namespace ScaledMetric
variable (c : Set.Ioi (0 : ℝ)) {X : Type u}
/-- View a point in the carrier whose distances are scaled by `c`. -/
def toScaled (x : X) : ScaledMetric c X := x
/-- Recover the original point from the scaled carrier. -/
def ofScaled (x : ScaledMetric c X) : X := x
@[simp] theorem ofScaled_toScaled (x : X) : ofScaled c (toScaled c x) = x := rfl
@[simp] theorem toScaled_ofScaled (x : ScaledMetric c X) : toScaled c (ofScaled c x) = x := rfl
def equiv (X : Type u) : X ≃ ScaledMetric c X where
  toFun := toScaled c
  invFun := ofScaled c
  left_inv := ofScaled_toScaled c
  right_inv := toScaled_ofScaled c
reachedProof "_private.BGW.MetricMeasure.RootedScalingBase.0.BGW.MetricMeasure.ScaledMetric.instNonempty._proof_1" :
    ∀ (c : Set.Ioi (0 : ℝ)) {T : Type*} [Nonempty T], Nonempty (ScaledMetric c T) :=
  fun _ {T} [inst : Nonempty T] => inst
instance instNonempty [Nonempty X] : Nonempty (ScaledMetric c X) := (reached% "_private.BGW.MetricMeasure.RootedScalingBase.0.BGW.MetricMeasure.ScaledMetric.instNonempty._proof_1") c
instance instTopologicalSpace [TopologicalSpace X] : TopologicalSpace (ScaledMetric c X) := inferInstanceAs (TopologicalSpace X)
instance instMeasurableSpace [MeasurableSpace X] : MeasurableSpace (ScaledMetric c X) := inferInstanceAs (MeasurableSpace X)
reachedProof "_private.BGW.MetricMeasure.RootedScalingBase.0.BGW.MetricMeasure.ScaledMetric.instCompactSpace._proof_1" :
    ∀ (c : Set.Ioi (0 : ℝ)) {T : Type*} [TopologicalSpace T] [CompactSpace T], CompactSpace (ScaledMetric c T) :=
  fun _ {T} [TopologicalSpace T] [inst : CompactSpace T] => inst
instance instCompactSpace [TopologicalSpace X] [CompactSpace X] : CompactSpace (ScaledMetric c X) := (reached% "_private.BGW.MetricMeasure.RootedScalingBase.0.BGW.MetricMeasure.ScaledMetric.instCompactSpace._proof_1") c
reachedProof "_private.BGW.MetricMeasure.RootedScalingBase.0.BGW.MetricMeasure.ScaledMetric.instBorelSpace._proof_1" :
    ∀ (c : Set.Ioi (0 : ℝ)) {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T], BorelSpace (ScaledMetric c T) :=
  fun _ {T} [TopologicalSpace T] [MeasurableSpace T] [inst : BorelSpace T] => inst
instance instBorelSpace [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] : BorelSpace (ScaledMetric c X) := (reached% "_private.BGW.MetricMeasure.RootedScalingBase.0.BGW.MetricMeasure.ScaledMetric.instBorelSpace._proof_1") c
@[fun_prop] theorem measurable_toScaled [MeasurableSpace X] :
    Measurable (toScaled c : X → ScaledMetric c X) := measurable_id
@[fun_prop] theorem measurable_ofScaled [MeasurableSpace X] :
    Measurable (ofScaled c : ScaledMetric c X → X) := measurable_id
instance instMetricSpace [MetricSpace X] : MetricSpace (ScaledMetric c X) :=
  MetricSpace.ofDistTopology (fun x y => (c : ℝ) * dist (ofScaled c x) (ofScaled c y))
    (by intro x; simp) (by intro x y; rw [dist_comm]) (by
      intro x y z; simpa only [mul_add] using
        mul_le_mul_of_nonneg_left (dist_triangle (ofScaled c x) (ofScaled c y) (ofScaled c z))
          c.property.le)
    (by
      intro s; change IsOpen (s : Set X) ↔
        ∀ x : X, x ∈ (s : Set X) → ∃ ε > 0, ∀ y : X,
          (c : ℝ) * dist x y < ε → y ∈ (s : Set X)
      constructor
      · intro hs x hx; obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff (α := X)).mp hs x hx
        refine ⟨(c : ℝ) * ε, mul_pos c.property hε, fun y hy => hball ?_⟩; have hxy : dist (x : X) (y : X) < ε := by
          by_contra hn
          have hp := mul_nonneg c.property.le (sub_nonneg.mpr (le_of_not_gt hn))
          nlinarith
        change dist (y : X) (x : X) < ε; rw [dist_comm]; exact hxy
      · intro hs; apply (Metric.isOpen_iff (α := X)).mpr; intro x hx; obtain ⟨ε, hε, hball⟩ := hs x hx
        refine ⟨ε / (c : ℝ), div_pos hε c.property, fun y hy => hball y ?_⟩
        change dist (y : X) (x : X) < ε / (c : ℝ) at hy; rw [dist_comm (y : X) (x : X)] at hy
        have hprod := (lt_div_iff₀ c.property).mp hy
        nlinarith)
    (by
      intro x y h; change (c : ℝ) * dist (ofScaled c x) (ofScaled c y) = 0 at h; change ofScaled c x = ofScaled c y
      exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left c.property.ne'))
variable (c : Set.Ioi (0 : ℝ)) {X Y : Type u}
def map (f : X → Y) : ScaledMetric c X → ScaledMetric c Y := fun x => toScaled c (f (ofScaled c x))
theorem measurable_map [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) : Measurable (map c f) := (measurable_toScaled c).comp (hf.comp (measurable_ofScaled c))
theorem isometry_map [MetricSpace X] [MetricSpace Y] {f : X → Y} (hf : Isometry f) : Isometry (map c f) := by
  apply Isometry.of_dist_eq; intro x y; change (c : ℝ) * dist (f (ofScaled c x)) (f (ofScaled c y)) =
    (c : ℝ) * dist (ofScaled c x) (ofScaled c y)
  rw [hf.dist_eq]
def isometryEquiv [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) :
    ScaledMetric c X ≃ᵢ ScaledMetric c Y :=
  ⟨(equiv c X).symm.trans (e.toEquiv.trans (equiv c Y)),
    isometry_map c (X := X) (Y := Y) (f := (e : X → Y)) e.isometry⟩
theorem map_measure_toScaled [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) {f : X → Y} (hf : Measurable f) :
    (μ.map (toScaled c)).map (map c f) = (μ.map f).map (toScaled c) := by
  rw [Measure.map_map (measurable_map c hf) (measurable_toScaled c),
    Measure.map_map (measurable_toScaled c) hf]
  rfl
end ScaledMetric
namespace CompactMeasuredSpace
/-- Multiply distances by `factor > 0`, transporting the unchanged probability measure. -/
noncomputable def scale (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u}) :
    CompactMeasuredSpace.{u} :=
  of (ScaledMetric ⟨factor, hfactor⟩ X)
    (X.law.map (ScaledMetric.toScaled ⟨factor, hfactor⟩))
/-- Whole-carrier measured isometries remain so after positive spatial scaling. -/
theorem measuredIsometry_scale (factor : ℝ) (hfactor : 0 < factor)
    {X Y : CompactMeasuredSpace.{u}} (h : MeasuredIsometry X Y) :
    MeasuredIsometry (scale factor hfactor X) (scale factor hfactor Y) := by
  obtain ⟨e, he⟩ := h; let c : Set.Ioi (0 : ℝ) := ⟨factor, hfactor⟩
  refine ⟨ScaledMetric.isometryEquiv c (X := X) (Y := Y) e, ?_⟩
  change ((X.law : Measure X).map (ScaledMetric.toScaled c)).map
      (ScaledMetric.map c e) = (Y.law : Measure Y).map (ScaledMetric.toScaled c)
  rw [ScaledMetric.map_measure_toScaled c _ e.continuous.measurable, he]
end CompactMeasuredSpace
namespace MeasuredGHSpace
/-- Positive spatial scaling on whole-carrier unrooted measured isometry classes. -/
noncomputable def scale (factor : ℝ) (hfactor : 0 < factor) :
    MeasuredGHSpace.{u} → MeasuredGHSpace.{u} :=
  Quotient.map (CompactMeasuredSpace.scale factor hfactor)
    (fun _ _ h => CompactMeasuredSpace.measuredIsometry_scale factor hfactor h)
end MeasuredGHSpace
end BGW.MetricMeasure
open BGW BGW.RandomMaps BGW.MetricMeasure MeasureTheory
namespace BiconditionedTreesMaps
abbrev MapLaw := ProbabilityMeasure MeasuredGHSpace.{0}
def pmfLaw {X : Type*} [MeasurableSpace X] (p : PMF X) : ProbabilityMeasure X := ⟨p.toMeasure, PMF.toMeasure.isProbabilityMeasure p⟩
theorem mapsUnitWeight_pos (X : Type*) [Fintype X] [Nonempty X] :
    0 < ∑ _ : X, (1 : ℝ≥0) := by simpa using Fintype.card_pos (α := X)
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
theorem mapsRootedIso_equivalence (m : ℕ) : Equivalence (@RawOrientedRootedMapIso m) := rawOrientedRootedMapIso_equivalence m
-- These BGW bodies are hidden when the development imports them. Ignore the
-- local height of the rooted-map relation when Lean computes the setoid height,
-- and the local height of faceDegree when it computes the face statistics' heights.
run_cmd Lean.modifyEnv fun env =>
  let env := Lean.setDefHeightOverride env `BGW.RandomMaps.RawOrientedRootedMapIso 0
  Lean.setDefHeightOverride env `BGW.RandomMaps.faceDegree 0
def mapsRootedSetoid (m : ℕ) : Setoid (RawOrientedRootedMap m) := ⟨RawOrientedRootedMapIso, mapsRootedIso_equivalence m⟩
def MapsRootedMap (m : ℕ) := Quotient (mapsRootedSetoid m)
namespace MapsRootedMap
protected def elim {m : ℕ} {X : Sort*} (f : RawOrientedRootedMap m → X)
    (h : ∀ R S, RawOrientedRootedMapIso R S → f R = f S) : MapsRootedMap m → X := Quotient.lift f h
end MapsRootedMap
def mapsRawVertexCount {m : ℕ} (R : BDGJSRotationSystem m) : ℕ := Nat.card (OrbitClass R.vertex)
theorem mapsRawVertexCount_iso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : mapsRawVertexCount R.rotation = mapsRawVertexCount S.rotation := by
  obtain ⟨e, _, hv, _⟩ := OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp h
  exact Nat.card_congr (mapOrbitEquiv e hv)
def mapsVertexCount {m : ℕ} : MapsRootedMap m → ℕ :=
  MapsRootedMap.elim (fun R => mapsRawVertexCount R.rotation) (fun _ _ => mapsRawVertexCount_iso)
abbrev MapsRootedCell (n K : ℕ) := {M : MapsRootedMap (n - 1) // mapsVertexCount M = K + 1}
theorem mapsRootedFinite (m : ℕ) : Finite (MapsRootedMap m) :=
  letI := finite_rawOrientedRootedMap m
  Quotient.finite _
instance mapsRootedCellFintype (n K : ℕ) : Fintype (MapsRootedCell n K) :=
  letI := mapsRootedFinite (n - 1)
  Fintype.ofFinite _
/-- Adjacency induced by a dart and its opposite, mirroring `BGW.RandomMaps.LabelledMobileAuxContour`. -/
def mapsRotationAdj {m : ℕ} (R : BDGJSRotationSystem m)
    (v w : OrbitClass R.vertex) : Prop := ∃ d, orbit R.vertex d = v ∧ orbit R.vertex (R.edge d) = w
theorem mapsRotationAdj_symm {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Symm (mapsRotationAdj R) := by
  constructor; rintro v w ⟨d, rfl, rfl⟩; exact ⟨R.edge d, rfl, by rw [R.edge_involutive]⟩
theorem mapsRotationAdj_irrefl {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Irrefl (mapsRotationAdj R) := by
  constructor; rintro v ⟨d, hv, hvd⟩; obtain ⟨c, hα, hσ⟩ := R.bipartite
  have hc (i : ℤ) (x : Fin (2 * m)) : c ((R.vertex ^ i) x) = c x := by
    induction i using Int.induction_on generalizing x with
    | zero => rfl
    | succ i ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply]; exact (ih (R.vertex x)).trans (hσ x)
    | pred i ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply]; have hi : c (R.vertex.symm x) = c x := by
        rw [← hσ]; simp
      exact (ih (R.vertex.symm x)).trans hi
  have horb : orbit R.vertex d = orbit R.vertex (R.edge d) :=
    hv.trans hvd.symm
  obtain ⟨i, hi⟩ := Quotient.eq.mp horb; have hcd := hc i d; rw [hi] at hcd; have hflip := hα d; rw [hcd] at hflip
  cases hd : c d <;> simp [hd] at hflip
/-- The vertex graph of the rotation system, mirroring the graph in `BGW.RandomMaps.LabelledMobileAuxContour`. -/
def mapsRotationGraph {m : ℕ} (R : BDGJSRotationSystem m) : SimpleGraph (OrbitClass R.vertex) where
  Adj := mapsRotationAdj R
  symm := mapsRotationAdj_symm R
  loopless := mapsRotationAdj_irrefl R
/-- The face permutation is edge reversal followed by vertex rotation. -/
theorem mapsFacePerm_eq {m : ℕ} (R : BDGJSRotationSystem m) :
    facePerm R = R.edge.trans R.vertex := rfl
/-- Reachability in the rotation graph, mirroring the connectedness lemma in `BGW.RandomMaps.LabelledMobileAuxContour`. -/
theorem mapsRotationGraph_connected {m : ℕ} (R : BDGJSRotationSystem m) : (mapsRotationGraph R).Connected := by
  cases m with
  | zero =>
    have emptyOrbit (f : Equiv.Perm (Fin 0)) : IsEmpty (OrbitClass f) :=
      ⟨fun q => Quotient.inductionOn q (fun d => Fin.elim0 d)⟩
    have h := R.genus_zero; have hvc : Nat.card (OrbitClass R.vertex) = 0 := @Nat.card_of_isEmpty _ (emptyOrbit R.vertex)
    have hfc : Nat.card (OrbitClass (facePerm R)) = 0 := @Nat.card_of_isEmpty _ (emptyOrbit (facePerm R))
    rw [← mapsFacePerm_eq, hvc, hfc] at h; omega
  | succ m =>
    let root : Fin (2 * (m + 1)) := ⟨0, by omega⟩; refine { nonempty := ⟨orbit R.vertex root⟩, preconnected := ?_ }
    intro v w; refine Quotient.inductionOn₂ v w ?_
    intro d e
    obtain ⟨gs, hgs, hd⟩ := R.connected d e; have hstep (g : Equiv.Perm (Fin (2 * (m + 1)))) (hg : g ∈ gs)
        (x : Fin (2 * (m + 1))) :
        (mapsRotationGraph R).Reachable (orbit R.vertex x)
          (orbit R.vertex (g x)) := by
      rcases hgs g hg with rfl | rfl | rfl | rfl
      · exact (show (mapsRotationGraph R).Adj _ _ from ⟨x, rfl, rfl⟩).reachable
      · have ha : (mapsRotationGraph R).Adj (orbit R.vertex (R.edge.symm x))
            (orbit R.vertex x) :=
          ⟨R.edge.symm x, rfl, by rw [R.edge.apply_symm_apply]⟩
        exact ha.reachable.symm
      · rw [show orbit R.vertex (R.vertex x) = orbit R.vertex x from
          Quotient.sound (R.vertex.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ x))]
      · rw [show orbit R.vertex (R.vertex.symm x) = orbit R.vertex x from
          Quotient.sound (R.vertex.sameCycle_symm_apply_left.mpr (Equiv.Perm.SameCycle.refl _ x))]
    have hreach : ∀ (l : List (Equiv.Perm (Fin (2 * (m + 1))))), l ⊆ gs →
        ∀ x : Fin (2 * (m + 1)), (mapsRotationGraph R).Reachable
          (orbit R.vertex x)
          (orbit R.vertex (l.foldl (fun x g => g x) x)) := by
      intro l
      induction l with
      | nil => intro hl x; exact .rfl
      | cons g l ih =>
        intro hl x; exact (hstep g (hl (List.mem_cons_self)) x).trans
          (ih (fun a ha => hl (List.mem_cons_of_mem g ha)) (g x))
    rw [← hd]; exact hreach gs (fun _ h => h) d
theorem mapsRawVertexNonempty {m : ℕ} (R : RawOrientedRootedMap m) :
    Nonempty (OrbitClass R.rotation.vertex) := ⟨orbit R.rotation.vertex R.rootDart⟩
/-- The vertex graph of the raw map is connected. -/
theorem mapsRawConnected {m : ℕ} (R : RawOrientedRootedMap m) :
    (mapsRotationGraph R.rotation).Connected := mapsRotationGraph_connected R.rotation
@[instance_reducible] def mapsRawVertexMetric {m : ℕ} (R : RawOrientedRootedMap m) :
    MetricSpace (OrbitClass R.rotation.vertex) := SimpleGraph.Connected.metricSpace (mapsRawConnected R)
theorem mapsRawVertexFinite {m : ℕ} (R : RawOrientedRootedMap m) :
    Finite (OrbitClass R.rotation.vertex) := inferInstance
theorem mapsRawVertexCompact {m : ℕ} (R : RawOrientedRootedMap m) :
    @CompactSpace (OrbitClass R.rotation.vertex)
      (mapsRawVertexMetric R).toUniformSpace.toTopologicalSpace := by
  let _ := mapsRawVertexMetric R; infer_instance
theorem mapsRawVertexBorel {m : ℕ} (R : RawOrientedRootedMap m) :
    @BorelSpace (OrbitClass R.rotation.vertex)
      (mapsRawVertexMetric R).toUniformSpace.toTopologicalSpace
      (@borel _ (mapsRawVertexMetric R).toUniformSpace.toTopologicalSpace) := by
  let V := OrbitClass R.rotation.vertex
  let _ : TopologicalSpace V := (mapsRawVertexMetric R).toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace V := borel V; exact ⟨rfl⟩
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
private def mapsGraphIso {m : ℕ} {R S : BDGJSRotationSystem m} (e : Fin (2*m) ≃ Fin (2*m))
    (ha : ∀ d, e (R.edge d) = S.edge (e d)) (hv : ∀ d, e (R.vertex d) = S.vertex (e d)) :
    mapsRotationGraph R ≃g mapsRotationGraph S := by
  let E := mapOrbitEquiv e hv; refine ⟨E, fun {a b} => ?_⟩; constructor
  · rintro ⟨d, hd, hd'⟩; refine ⟨e.symm d, E.injective ?_, E.injective ?_⟩
    · change orbit S.vertex (e (e.symm d)) = E a; simpa using hd
    · change orbit S.vertex (e (R.edge (e.symm d))) = E b; simpa [ha] using hd'
  · rintro ⟨d, rfl, rfl⟩; refine ⟨e d, rfl, ?_⟩; change orbit S.vertex (S.edge (e d)) = orbit S.vertex (e (R.edge d))
    rw [ha]
private theorem mapsDist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (e : G ≃g H) (u v : V) : H.dist (e u) (e v) ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v; simpa [hp] using SimpleGraph.dist_le (p.map e.toHom)
private theorem rawMapSpace_iso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : (rawMapSpace R).MeasuredIsometry (rawMapSpace S) := by
  obtain ⟨e, he, hv, _⟩ := OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp h; let F := mapsGraphIso e he hv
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
  refine ⟨I, ?_⟩; let _ : Fintype (rawMapSpace R) := Fintype.ofFinite (OrbitClass R.rotation.vertex)
  let _ : Fintype (rawMapSpace S) := Fintype.ofFinite (OrbitClass S.rotation.vertex)
  change Measure.map I (pmfLaw uniformPMF : ProbabilityMeasure (rawMapSpace R)).val =
    (pmfLaw uniformPMF : ProbabilityMeasure (rawMapSpace S)).val
  rw [pmfLaw, pmfLaw, PMF.toMeasure_map _ _ I.continuous.measurable]; congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (I.symm b)]
  · rw [ite_eq_left (I.apply_symm_apply b).symm, uniformPMF_apply, uniformPMF_apply,
      Fintype.card_congr I.toEquiv]
  · intro a _ ha; exact ite_eq_right (fun hab => ha (I.injective (hab.symm.trans (I.apply_symm_apply b).symm)))
  · simp
theorem rawMapSpace_eq_of_iso {m : ℕ} (R S : RawOrientedRootedMap m) (h : RawOrientedRootedMapIso R S) :
    toMeasuredGHSpace (rawMapSpace R) = toMeasuredGHSpace (rawMapSpace S) :=
  (MeasuredGHSpace.toMeasuredGHSpace_eq_iff _ _).mpr (rawMapSpace_iso h)
/-- The whole vertex set with graph distance and uniform vertex probability. -/
def mapSpace {m : ℕ} : MapsRootedMap m → MeasuredGHSpace.{0} :=
  MapsRootedMap.elim (fun R => toMeasuredGHSpace (rawMapSpace R))
    rawMapSpace_eq_of_iso
theorem mapsRawFaceFinite {m : ℕ} (R : BDGJSRotationSystem m) :
    Finite (OrbitClass (facePerm R)) := inferInstance
/-- The multiset of half-degrees of the face orbits on raw darts. -/
def rawHalfDegrees {m : ℕ} (R : BDGJSRotationSystem m) : Multiset ℕ :=
  letI _mapsFaceFinite := mapsRawFaceFinite R
  letI mapsFaceFintype : Fintype (OrbitClass (facePerm R)) := Fintype.ofFinite _
  (@Finset.univ _ mapsFaceFintype).val.map (fun f => faceDegree f / 2)
private theorem mapsFacePerm_conj {m : ℕ} {R S : BDGJSRotationSystem m} (e : Fin (2 * m) ≃ Fin (2 * m))
    (ha : ∀ d, e (R.edge d) = S.edge (e d)) (hv : ∀ d, e (R.vertex d) = S.vertex (e d)) :
    ∀ d, e (facePerm R d) = facePerm S (e d) := by
  intro d; simp [mapsFacePerm_eq, ha, hv]
private theorem mapsFaceDegree_conj {m : ℕ} {R S : BDGJSRotationSystem m} (e : Fin (2 * m) ≃ Fin (2 * m))
    (hf : ∀ d, e (facePerm R d) = facePerm S (e d)) (f : OrbitClass (facePerm R)) :
    faceDegree f = faceDegree (mapOrbitEquiv e hf f) := by
  rw [faceDegree_eq_natCard_orbit, faceDegree_eq_natCard_orbit]; apply Nat.card_congr (e.subtypeEquiv ?_); intro d
  let E := mapOrbitEquiv e hf; change orbit (facePerm R) d = f ↔ E (orbit (facePerm R) d) = E f
  exact E.injective.eq_iff.symm
theorem rawHalfDegrees_iso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : rawHalfDegrees R.rotation = rawHalfDegrees S.rotation := by
  obtain ⟨e, ha, hv, _⟩ := OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp h
  let hf := mapsFacePerm_conj e ha hv; let E := mapOrbitEquiv e hf
  let _ : Fintype (OrbitClass (facePerm R.rotation)) := Fintype.ofFinite _
  let _ : Fintype (OrbitClass (facePerm S.rotation)) := Fintype.ofFinite _
  change (Finset.univ : Finset (OrbitClass (facePerm R.rotation))).val.map _ =
    (Finset.univ : Finset (OrbitClass (facePerm S.rotation))).val.map _
  conv_rhs => rw [← Finset.map_univ_equiv E]
  rw [Finset.map_val, Multiset.map_map]; apply Multiset.map_congr rfl; intro f _
  exact congrArg (· / 2) (mapsFaceDegree_conj e hf f)
/-- Half-degrees of all faces, including the face to the right of the root. -/
def mapHalfDegrees {m : ℕ} : MapsRootedMap m → Multiset ℕ :=
  MapsRootedMap.elim (fun R => rawHalfDegrees R.rotation)
    (fun _ _ => rawHalfDegrees_iso)
/-- The product over the half-degrees of all faces, mirroring the Boltzmann weight in `BGW.RandomMaps.LabelledMobile`. -/
def mapFaceWeight (q : ℕ → ℝ≥0) {m : ℕ} (M : MapsRootedMap m) : ℝ≥0 := ((mapHalfDegrees M).map q).prod
/-- The degree of the face to the right of the root dart, corresponding to `BoundaryMap.perimeter` after
`OrientedRootedBipartiteMap.toBoundaryMap`. -/
def mapsRawPerimeter {m : ℕ} (R : RawOrientedRootedMap m) : ℕ := faceDegree (orbit (facePerm R.rotation) (R.rotation.edge R.rootDart))
/-- Perimeter is unchanged by a root-preserving dart relabelling. -/
theorem mapsRawPerimeter_iso {m : ℕ} (R S : RawOrientedRootedMap m)
    (h : RawOrientedRootedMapIso R S) : mapsRawPerimeter R = mapsRawPerimeter S := by
  obtain ⟨e, ha, hv, hr⟩ := OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mp h; unfold mapsRawPerimeter
  rw [mapsFaceDegree_conj e (mapsFacePerm_conj e ha hv)]
  change faceDegree (orbit (facePerm S.rotation) (e (R.rotation.edge R.rootDart))) = _; rw [ha, hr]
def mapsPerimeter {m : ℕ} : MapsRootedMap m → ℕ := MapsRootedMap.elim mapsRawPerimeter mapsRawPerimeter_iso
def mapPartition (q : ℕ → ℝ≥0) (n K : ℕ) : ℝ≥0 := ∑ M : MapsRootedCell n K, mapFaceWeight q M.1
/-- Sampling by the Boltzmann weights on a positive-weight size cell. -/
def boltzmannMapPMF (q : ℕ → ℝ≥0) (n K : ℕ) (h : 0 < mapPartition q n K) :
    PMF (MapsRootedCell n K) := BGW.Probability.weightedFinitePMFNNReal (fun M => mapFaceWeight q M.1) h
theorem mapsUnitCompact : CompactSpace Unit := inferInstance
def singletonMapLaw : MapLaw :=
  letI _mapsSingletonCompact := mapsUnitCompact
  pmfLaw (PMF.pure (toMeasuredGHSpace
    (CompactMeasuredSpace.of Unit (pmfLaw (PMF.pure ())))))
theorem mapsLawPartition_pos (q : ℕ → ℝ≥0) (n K : ℕ) (c : ℝ)
    (h : 0 < mapPartition q n K ∧ 0 < c) : 0 < mapPartition q n K := h.1
theorem mapsLawScale_pos (q : ℕ → ℝ≥0) (n K : ℕ) (c : ℝ) (h : 0 < mapPartition q n K ∧ 0 < c) : 0 < c := h.2
/-- The scaled metric-measure law of the biconditioned Boltzmann map. Invalid indices may be filled by the one-point law when forming
sequences with eventual compatibility. -/
def boltzmannMapLaw (q : ℕ → ℝ≥0) (n K : ℕ) (c : ℝ) : MapLaw :=
  if h : 0 < mapPartition q n K ∧ 0 < c then
    pmfLaw ((boltzmannMapPMF q n K (mapsLawPartition_pos q n K c h)).map
      (fun M => MeasuredGHSpace.scale c (mapsLawScale_pos q n K c h) (mapSpace M.1)))
  else singletonMapLaw
/-- Uniform weights, with index zero unused for map faces. -/
def uniformMapWeights : ℕ → ℝ≥0 := fun _ => 1
/-- The uniform law on rooted maps in the given cell, completed by a point mass at invalid indices. -/
def uniformMapLaw (n K : ℕ) (c : ℝ) : MapLaw := boltzmannMapLaw uniformMapWeights n K c
/-- The finite fiber with a prescribed inner-face profile and marked boundary degree. The edge count is the half-perimeter plus the sum
of inner half-degrees. The vertex count is the edge count minus the inner face count plus one. -/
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
def sigma {m : ℕ} (a : BoundaryRow m) : ℝ := Real.sqrt (a.inner.map (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1))).sum
def delta {m : ℕ} (a : BoundaryRow m) : ℕ := a.inner.sup
private theorem mapsInnerSum_pos (s : Multiset ℕ) (h : ∀ k ∈ s, 0 < k) (hbig : ∃ k ∈ s, 2 ≤ k) :
    0 < (s.map (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1))).sum := by
  obtain ⟨k, hk, h2⟩ := hbig; obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hk
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have hr : 0 ≤ (r.map (fun x : ℕ => (x : ℝ) * ((x : ℝ) - 1))).sum := by
    apply Multiset.sum_nonneg; intro x hx; obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    have hjp : (1 : ℝ) ≤ j := by exact_mod_cast h j (Multiset.mem_cons_of_mem hj)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hjp)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h2
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) hr
/-- A nondigon makes the inner factorial moment strictly positive. -/
theorem sigma_pos {m : ℕ} (a : BoundaryRow m) : 0 < a.sigma := Real.sqrt_pos.2 (mapsInnerSum_pos a.inner a.inner_pos a.nondigon)
def verticesSubOne {m : ℕ} (a : BoundaryRow m) : ℕ := a.perimeterHalf + a.inner.sum - m
theorem fiberFinite {m : ℕ} (a : BoundaryRow m) :
    Finite (BoundaryMapFiber a.perimeterHalf a.inner) := inferInstance
/-- The uniform law on the boundary fiber, with the whole-map distance scaled by (c). -/
def boundaryLaw {m : ℕ} (a : BoundaryRow m) (c : ℝ) (hc : 0 < c) : MapLaw := by
  classical
  let _ := a.realized; let _ := a.fiberFinite
  let _ : Fintype (BoundaryMapFiber a.perimeterHalf a.inner) := Fintype.ofFinite _
  exact pmfLaw (uniformPMF.map (fun M : BoundaryMapFiber a.perimeterHalf a.inner =>
    MeasuredGHSpace.scale c hc (mapSpace M.1.1)))
end BoundaryRow
end BiconditionedTreesMaps
attribute [-instance] CommCStarAlgebra.toNormedCommRing
namespace BGW.Probability.BridgeConvergence
/-- The complex generating series of arbitrary nonnegative weights. As with `complexStepPGF`, `tsum` totalizes a nonsummable series to
zero. -/
noncomputable def weightPGF (w : ℕ → ℝ≥0) (z : ℂ) : ℂ := ∑' k : ℕ, (w k : ℂ) * z ^ k
end BGW.Probability.BridgeConvergence
attribute [instance] CommCStarAlgebra.toNormedCommRing
-- Use the complex norm and scalar-action instances from the development's imports.
attribute [-instance] CommCStarAlgebra.toNormedCommRing NonUnitalCStarAlgebra.toNormedSpace
open BGW.RandomMaps
namespace BiconditionedTreesMaps
/-- Offspring weights obtained by counting the local label bridges. This mirrors `mobileTheta` in `BGW.RandomMaps.LabelledMobile`. -/
def mapMobileTheta (q : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | k + 1 => Nat.choose (2 * (k + 1) - 1) k * q (k + 1)
def mapGenerating (q : ℕ → ℝ≥0) (z : ℂ) : ℂ := BGW.Probability.BridgeConvergence.weightPGF (mapMobileTheta q) z
theorem mapsComplexTopologicalRing : IsTopologicalRing ℂ := inferInstance
def mapRadius (q : ℕ → ℝ≥0) : ℝ≥0∞ :=
  letI _mapsComplexRing := mapsComplexTopologicalRing
  (FormalMultilinearSeries.ofScalars ℂ (fun k => ((mapMobileTheta q k : ℝ) : ℂ))).radius
def mapGeneratingReal (q : ℕ → ℝ≥0) (z : ℝ) : ℝ := (mapGenerating q z).re
def mapMinDegree (q : ℕ → ℝ≥0) : ℕ := sInf {k : ℕ | 0 < k ∧ 0 < q k}
/-- The interior function (A) of the generating series. -/
def mapA (q : ℕ → ℝ≥0) (z : ℝ) : ℝ := 1 - (mapGeneratingReal q z - 1) / (z * deriv (mapGeneratingReal q) z)
/-- The positive real interior of the disk of convergence. -/
def MapInterior (q : ℕ → ℝ≥0) (z : ℝ) : Prop := 0 < z ∧ ENNReal.ofReal z < mapRadius q
def mapAUpper (q : ℕ → ℝ≥0) : ℝ := sSup (mapA q '' {z | MapInterior q z})
/-- The strictly positive face weights have lattice span one. -/
def MapSpanOne (q : ℕ → ℝ≥0) : Prop := ∀ d : ℕ, 1 < d → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 0 < q a ∧ 0 < q b ∧ a % d ≠ b % d
/-- Standing assumptions on weights and sizes for biconditioned Boltzmann maps. -/
structure MapSetup (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) : Prop where
  nondigon : ∃ k : ℕ, 2 ≤ k ∧ 0 < q k
  spanOne : MapSpanOne q
  vertices : Tendsto K atTop atTop
  faces : Tendsto (fun j => n j - K j) atTop atTop
  compatible : ∀ᶠ j in atTop, 0 < mapPartition q (n j) (K j)
/-- The published boundedness condition away from the pole, tested on interior values in every compact subset of the punctured closed
disk. -/
def MapBoundedAwayFromPole (q : ℕ → ℝ≥0) (ρ : ℝ) : Prop :=
  ∀ C : Set ℂ, IsCompact C → C ⊆ {z : ℂ | ‖z‖ ≤ ρ ∧ z ≠ (ρ : ℂ)} →
    ∃ B : ℝ, ∀ z ∈ C, ‖z‖ < ρ → ‖mapGenerating q z‖ ≤ B
/-- The pole asymptotics along the interior of the convergence disk. -/
def MapPole (q : ℕ → ℝ≥0) (ρ c α : ℝ) : Prop :=
  (fun z : ℂ => mapGenerating q ((ρ : ℂ) - z))
    ~[𝓝[{z : ℂ | ‖z - (ρ : ℂ)‖ < ρ}] (0 : ℂ)]
    (fun z : ℂ => (c : ℂ) * z ^ (-(α : ℂ)))
/-- The explicit scaling function of Theorem 1.2 (`thm:cartes_unif`). -/
def uniformMapScaleFunction (x : ℝ) : ℝ :=
  (1 - x) * ((↑(3 : ℕ) : ℝ) + x + Real.sqrt ((1 - x) * ((↑(9 : ℕ) : ℝ) - x))) /
    ((↑(12 : ℕ) : ℝ) * x)
end BiconditionedTreesMaps
namespace BGW.ContinuumTrees.BrownianBridge
/-- The continuous Brownian bridge law, pinned by `maps_law_eq_iff`. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) := sorry
-- Preserve the bridge law's height for the excursion law and CRT built from it.
run_cmd Lean.modifyEnv fun env =>
  Lean.setDefHeightOverride env `BGW.ContinuumTrees.BrownianBridge.law 53
end BGW.ContinuumTrees.BrownianBridge
namespace BGW.ContinuumTrees.Coding
/-- The minimum of the coding function on the unordered closed interval between two times. -/
noncomputable def intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ := sInf (g '' Set.uIcc s t)
/-- The real-valued pseudodistance coded by `g`. -/
noncomputable def codingDist (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ := g s + g t - 2 * intervalMin g s t
private def clampInterval (s t r : unitInterval) : unitInterval := max (min s t) (min (max s t) r)
private theorem range_clampInterval (s t : unitInterval) :
    Set.range (clampInterval s t) = Set.uIcc s t := by
  ext r
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
  · intro hr; refine ⟨r, ?_⟩; change max (min s t) (min (max s t) r) = r; rw [min_eq_right hr.2, max_eq_right hr.1]
private theorem continuous_clampInterval :
    Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
      clampInterval p.1.1 p.1.2 p.2) :=
  (continuous_fst.fst.min continuous_fst.snd).max
    ((continuous_fst.fst.max continuous_fst.snd).min continuous_snd)
/-- The interval minimum is continuous as both endpoints vary. -/
theorem continuous_intervalMin (g : C(unitInterval, ℝ)) :
    Continuous (fun p : unitInterval × unitInterval => intervalMin g p.1 p.2) := by
  have hcont : Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
      g (clampInterval p.1.1 p.1.2 p.2)) := g.continuous.comp continuous_clampInterval
  have hmin : Continuous (fun p : unitInterval × unitInterval =>
      sInf ((fun r => g (clampInterval p.1 p.2 r)) '' (Set.univ : Set unitInterval))) :=
    (isCompact_univ : IsCompact (Set.univ : Set unitInterval)).continuous_sInf hcont
  have himage (s t : unitInterval) :
      (fun r => g (clampInterval s t r)) '' (Set.univ : Set unitInterval) =
        g '' Set.uIcc s t := by
    rw [Set.image_univ]; change Set.range (g ∘ clampInterval s t) = _; rw [Set.range_comp, range_clampInterval]
  change Continuous (fun p : unitInterval × unitInterval => sInf (g '' Set.uIcc p.1 p.2))
  simpa only [himage] using hmin
/-- The coding pseudodistance is continuous in the original topology of the time interval. -/
theorem continuous_codingDist (g : C(unitInterval, ℝ)) :
    Continuous (fun p : unitInterval × unitInterval => codingDist g p.1 p.2) :=
  ((g.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)).sub
    (continuous_const.mul (continuous_intervalMin g))
/-- A fresh carrier for the coding pseudometric, distinct from the usual metric time interval. -/
structure Point (g : C(unitInterval, ℝ)) where
  /-- The time parameter represented by this point of the coding pseudometric. -/
  time : unitInterval
instance instNonemptyPoint (g : C(unitInterval, ℝ)) : Nonempty (Point g) := ⟨⟨0⟩⟩
/-- The excursion coding pseudometric, pinned by `dist_point`. -/
noncomputable instance instPseudoMetricSpacePoint (g : C(unitInterval, ℝ)) : PseudoMetricSpace (Point g) where
  dist s t := codingDist g s.time t.time
  dist_self := by sorry
  dist_comm := by sorry
  dist_triangle := by sorry
theorem dist_point (g : C(unitInterval, ℝ)) (x y : Point g) :
    dist x y = codingDist g x.time y.time := rfl
/-- The standard metric quotient of the coding pseudometric. Its metric is supplied by Mathlib. -/
abbrev Space (g : C(unitInterval, ℝ)) : Type := SeparationQuotient (Point g)
noncomputable def projection (g : C(unitInterval, ℝ)) (t : unitInterval) : Space g := SeparationQuotient.mk (⟨t⟩ : Point g)
theorem projection_surjective (g : C(unitInterval, ℝ)) : Function.Surjective (projection g) := by
  intro x; obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk x; exact ⟨p.time, rfl⟩
@[simp] theorem dist_projection (g : C(unitInterval, ℝ)) (s t : unitInterval) :
    dist (projection g s) (projection g t) = codingDist g s t := rfl
/-- Continuity uses the usual time topology, not the topology of the coding pseudometric. -/
theorem continuous_projection (g : C(unitInterval, ℝ)) : Continuous (projection g) := by
  rw [continuous_iff_continuous_dist]; simpa only [dist_projection] using continuous_codingDist g
instance instCompactSpaceSpace (g : C(unitInterval, ℝ)) : CompactSpace (Space g) :=
  Function.Surjective.compactSpace (continuous_projection g) (projection_surjective g)

noncomputable instance instMeasurableSpaceSpace (g : C(unitInterval, ℝ)) : MeasurableSpace (Space g) := borel (Space g)
instance instBorelSpaceSpace (g : C(unitInterval, ℝ)) : BorelSpace (Space g) := ⟨rfl⟩
noncomputable def root (g : C(unitInterval, ℝ)) : Space g := projection g 0
/-- The pushforward of Lebesgue probability on the unit interval. -/
noncomputable def mass (g : C(unitInterval, ℝ)) : ProbabilityMeasure (Space g) :=
  ⟨Measure.map (projection g) (volume : Measure unitInterval), inferInstance⟩
/-- The coded tree with its natural probability mass measure, on the whole metric carrier. -/
noncomputable def compactMeasuredSpace (g : C(unitInterval, ℝ)) :
    BGW.MetricMeasure.CompactMeasuredSpace := BGW.MetricMeasure.CompactMeasuredSpace.of (Space g) (mass g)
/-- The coded compact measured tree rooted at the image of time zero. -/
noncomputable def rootedCompactMeasuredSpace (g : C(unitInterval, ℝ)) :
    BGW.MetricMeasure.RootedCompactMeasuredSpace where
  space := compactMeasuredSpace g
  root := root g
end BGW.ContinuumTrees.Coding
open BGW.MetricMeasure
namespace BGW.ContinuumTrees.Coding
noncomputable def rootedMeasuredGHSpace (g : C(unitInterval, ℝ)) : RootedMeasuredGHSpace :=
  toRootedMeasuredGHSpace (rootedCompactMeasuredSpace g)
end BGW.ContinuumTrees.Coding
open BGW.MetricMeasure
namespace BGW.ContinuumTrees.StandardBrownianExcursion
noncomputable def radialPath (b : Fin 3 → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2)
  continuous_toFun := by fun_prop
/-- The duration-one BES(3) bridge law from zero to zero, constructed as the radius of three independent scalar bridges. Its support
property is `ae_endpoints_nonneg` and its identification with the Vervaat law is `law_eq_vervaatBridge`. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  let bridges : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
    ⟨Measure.pi (fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))),
      inferInstance⟩
  bridges.map radialPath
end BGW.ContinuumTrees.StandardBrownianExcursion
open MeasureTheory BGW.MetricMeasure BGW.ContinuumTrees
namespace BiconditionedTreesMaps
def crtCoding (g : C(unitInterval, ℝ)) : MeasuredGHSpace.{0} := (Coding.rootedMeasuredGHSpace g).forgetRoot
def crtLaw : MapLaw := StandardBrownianExcursion.law.map crtCoding

abbrev PrescribedBoundaryArray := (j : ℕ) → BoundaryRow (j + 1)
def BoundaryArrayGrows (a : PrescribedBoundaryArray) : Prop := Tendsto (fun j => (a j).verticesSubOne) atTop atTop
/-- Prescribed-degree compactness and the sphere and excursion CRT limits.
The sphere field fixes `sphereLaw` by uniqueness of the quadrangulation limit. -/
structure MapInvariancePrinciple (sphereLaw : MapLaw) : Prop where
  compact : ∀ a : PrescribedBoundaryArray, BoundaryArrayGrows a →
    IsCompact (closure (Set.range (fun j =>
      (a j).boundaryLaw (Real.sqrt ((a j).sigma + (a j).perimeterHalf))⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (a j).sigma_pos (Nat.cast_nonneg _)))))))
  sphere : ∀ a : PrescribedBoundaryArray, BoundaryArrayGrows a →
    Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop (𝓝 0) →
    Tendsto (fun j => (a j).delta / (a j).sigma) atTop (𝓝 0) →
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (3 / (2 * (a j).sigma)))
      (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) (a j).sigma_pos))))
      atTop (𝓝 sphereLaw)
  tree : ∀ a : PrescribedBoundaryArray, BoundaryArrayGrows a →
    Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop atTop →
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (2 * (a j).perimeterHalf))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num)
        (Nat.cast_pos.mpr (a j).perimeter_pos))))) atTop (𝓝 crtLaw)

/-- Example 5.1 (`ex:cartes`). For unit face weights the smallest positive half-degree is
one and the generating series has radius one quarter. The generating function and its
associated function `A` have explicit formulas, yielding the scaling function for the
uniform model. The series satisfies the large-endpoint conditions with exponent one half. -/
theorem example_5_1 :
    mapMinDegree uniformMapWeights = 1 ∧ mapRadius uniformMapWeights = 1 / 4 ∧
    (∀ z : ℂ, ‖z‖ < 1 / 4 →
      mapGenerating uniformMapWeights z = 1 / 2 + 1 / (2 * (1 - 4 * z) ^ (1 / 2 : ℂ))) ∧
    (∀ z : ℝ, 0 < z → z < 1 / 4 →
      mapA uniformMapWeights z = (6 * z - 1 + (1 - 4 * z) ^ (3 / 2 : ℝ)) / (2 * z)) ∧
    (∀ x : ℝ, 0 < x → x < 1 →
      (∃ b : ℝ, 0 < b ∧ b < 1 / 4 ∧ mapA uniformMapWeights b = x) ∧
      (∀ b : ℝ, 0 < b → b < 1 / 4 → mapA uniformMapWeights b = x →
        uniformMapScaleFunction x = deriv (mapGeneratingReal uniformMapWeights) b /
          (b * deriv (deriv (mapGeneratingReal uniformMapWeights)) b))) ∧
    MapBoundedAwayFromPole uniformMapWeights (1 / 4) ∧
    MapPole uniformMapWeights (1 / 4) (1 / 4) (1 / 2) := sorry

/-- Theorem 5.2 (i) (`thm:CV_cartes`, `thm:gencrit`). For a bulk vertex proportion
`τ ∈ (1 - 1/k₀, A(ρ))`, there is a point `b ∈ (0, ρ)` with `A(b) = τ`, and for every such `b`
the biconditioned Boltzmann map converges in law in GHP to the Brownian sphere at the
scale determined by `b`. The premise `0 < mapRadius q` is the paper’s standing convention
`ρ > 0` from Section 3.1. -/
theorem theorem_5_2_i (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (τ : ℝ)
    (_hρ : 0 < mapRadius q)
    (_hτ₀ : 1 - 1 / (mapMinDegree q : ℝ) < τ) (_hτρ : τ < mapAUpper q)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    (∃ b : ℝ, MapInterior q b ∧ mapA q b = τ) ∧
    ∀ b : ℝ, MapInterior q b → mapA q b = τ →
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        ((4 * b * deriv (deriv (mapGeneratingReal q)) b * (n j : ℝ) /
          (9 * deriv (mapGeneratingReal q) b)) ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) := sorry

/-- Theorem 5.2 (ii) (`thm:CV_cartes`, `thm:gencrit0`). When the vertex proportion
tends to zero, with positive radius and positive first two face weights, scaling graph distances by
`(8K/9)⁻¹/⁴` gives the Brownian sphere limit in law in GHP. The premise `0 < mapRadius q`
is the paper’s standing convention `ρ > 0` from Section 3.1. -/
theorem theorem_5_2_ii (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (_hρ : 0 < mapRadius q) (_hq₁ : 0 < q 1) (_hq₂ : 0 < q 2)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 0)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((8 * (K j : ℝ) / 9) ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) := sorry

/-- Theorem 5.2 (iii) (`thm:CV_cartes`, `thm:nongenneg`). When the vertex proportion
tends to one and the generating function satisfies the pole conditions, the
biconditioned Boltzmann map converges in law in GHP to the Brownian sphere at the
large-endpoint scale. The boundedness hypothesis tests interior points of each compact
subset of the punctured closed disk, a weaker condition than the published boundedness
on compact subsets of the punctured closed disk. -/
theorem theorem_5_2_iii (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (ρ c α : ℝ)
    (_hρ : 0 < ρ) (_hradius : mapRadius q = ENNReal.ofReal ρ)
    (_hc : 0 < c) (_hα : 0 < α) (_hbounded : MapBoundedAwayFromPole q ρ)
    (_hpole : MapPole q ρ c α)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((4 * (1 + α) * (n j : ℝ) ^ 2 / (9 * α * ((n j : ℝ) - K j))) ^
        (-(1 : ℝ) / 4))) atTop (𝓝 B) := sorry

/-- Theorem 1.2 (`thm:cartes_unif`). When the numbers of vertices and faces both diverge,
uniform bipartite maps with prescribed edge and vertex counts, with distances rescaled
by the explicit function of their vertex proportion, converge in law in GHP to the
Brownian sphere. -/
theorem theorem_1_2 (B : MapLaw) (_hIP : MapInvariancePrinciple B) (n K : ℕ → ℕ)
    (_hK : Tendsto K atTop atTop) (_hF : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => uniformMapLaw (n j) (K j)
      ((9 * uniformMapScaleFunction ((K j : ℝ) / n j) / (4 * n j)) ^
        (1 / 4 : ℝ))) atTop (𝓝 B) := sorry
end BiconditionedTreesMaps
/-- The Brownian bridge is determined by its Gaussian evaluations, mean and covariance. -/
theorem BGW.ContinuumTrees.BrownianBridge.maps_law_eq_iff
    (μ : ProbabilityMeasure C(unitInterval, ℝ)) :
    μ = BGW.ContinuumTrees.BrownianBridge.law ↔
      IsGaussianProcess (fun t (f : C(unitInterval, ℝ)) => f t) (μ : Measure C(unitInterval, ℝ)) ∧
      (∀ t : unitInterval, ∫ f : C(unitInterval, ℝ), f t ∂(μ : Measure C(unitInterval, ℝ)) = 0) ∧
      (∀ s t : unitInterval,
        cov[fun f : C(unitInterval, ℝ) => f s, fun f : C(unitInterval, ℝ) => f t;
          (μ : Measure C(unitInterval, ℝ))] = min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)) := by sorry
end
