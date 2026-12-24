/-
Portions from random-trees-lean, copyright (c) 2026 Igor Kortchemski.
Copyright (c) 2026 Igor Kortchemski; excerpts on Brownian motion: copyright (c) 2023, 2025 Rémy Degenne.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski; for the excerpts, Rémy Degenne and Peter Pfaffelhuber
-/
module

public import Mathlib
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
The statements and their numbers are those of the published paper: Igor Kortchemski and
Cyril Marzouk, Ann. Appl. Probab. 33(5) (2023), 3755–3802. In particular Theorem
5.2 (iii) assumes boundedness away from the singularity, where arXiv version 3 differs.

Rooted bipartite maps are encoded by dart permutations modulo relabelling.
Boltzmann weights are products over face half-degrees, and generating functions
encode the offspring weights. The laws use the whole vertex metric space with
uniform mass and the GHP topology. Example 5.1 gives the explicit formulas for
unit face weights; Theorems 1.2 and 5.2 give convergence to the Brownian sphere of
the library `BrownianMap` without an invariance principle.

Three definitions are left as holes and determined by selected theorems: the GHP
pseudometric (`dist_toMeasuredGHSpace`, an infimum over common isometric embeddings),
the path metric of a connected graph (`metricSpace_dist`) and the Brownian bridge law
(`maps_law_eq_iff`, by its Gaussian marginals, means and covariances). The Brownian sphere is
coded by a law `E` with `IsLabelledExcursionLaw E` (a Brownian excursion with its Brownian
labels); `existsUnique_isLabelledExcursionLaw` states that there is exactly one such law.
The holes marked "construction hole" are proofs used inside its definition.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe u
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
/-- The cardinality of one face orbit, counted with corner multiplicity. -/
def faceDegree {m : ℕ} {R : BDGJSRotationSystem m} (f : OrbitClass (facePerm R)) : ℕ := Nat.card {d // orbit (facePerm R) d = f}
end BGW.RandomMaps
namespace BGW.MetricMeasure
variable {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
/-- The set of sums of the Hausdorff and Lévy–Prokhorov costs over common isometric embeddings. The compactness and Borel
assumptions do not enter the formula; they make the Hausdorff distance finite and the embeddings measurable. -/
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
end MeasuredGHSpace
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
theorem mapsRootedIso_equivalence (m : ℕ) : Equivalence (@RawOrientedRootedMapIso m) := by sorry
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
theorem mapsRootedFinite (m : ℕ) : Finite (MapsRootedMap m) := by sorry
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
theorem mapsRawVertexNonempty {m : ℕ} (R : RawOrientedRootedMap m) :
    Nonempty (OrbitClass R.rotation.vertex) := ⟨orbit R.rotation.vertex R.rootDart⟩
/-- The vertex graph of the raw map is connected. -/
theorem mapsRawConnected {m : ℕ} (R : RawOrientedRootedMap m) :
    (mapsRotationGraph R.rotation).Connected := by sorry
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
theorem rawMapSpace_eq_of_iso {m : ℕ} (R S : RawOrientedRootedMap m) (h : RawOrientedRootedMapIso R S) :
    toMeasuredGHSpace (rawMapSpace R) = toMeasuredGHSpace (rawMapSpace S) := by sorry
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
theorem rawHalfDegrees_iso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : rawHalfDegrees R.rotation = rawHalfDegrees S.rotation := by sorry
/-- Half-degrees of all faces, including the face to the right of the root. -/
def mapHalfDegrees {m : ℕ} : MapsRootedMap m → Multiset ℕ :=
  MapsRootedMap.elim (fun R => rawHalfDegrees R.rotation)
    (fun _ _ => rawHalfDegrees_iso)
/-- The product over the half-degrees of all faces, mirroring the Boltzmann weight in `BGW.RandomMaps.LabelledMobile`. -/
def mapFaceWeight (q : ℕ → ℝ≥0) {m : ℕ} (M : MapsRootedMap m) : ℝ≥0 := ((mapHalfDegrees M).map q).prod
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
end BiconditionedTreesMaps
attribute [-instance] CommCStarAlgebra.toNormedCommRing
namespace BGW.Probability.BridgeConvergence
/-- The complex generating series of arbitrary nonnegative weights. By convention `tsum` gives a nonsummable
series the value zero. -/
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
end BGW.ContinuumTrees.Coding
namespace BGW.ContinuumTrees.StandardBrownianExcursion
noncomputable def radialPath (b : Fin 3 → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2)
  continuous_toFun := by fun_prop
/-- The duration-one BES(3) bridge law from zero to zero, the law of the standard Brownian
excursion, constructed as the radius of three independent scalar bridges. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  let bridges : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
    ⟨Measure.pi (fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))),
      inferInstance⟩
  bridges.map radialPath
end BGW.ContinuumTrees.StandardBrownianExcursion
open MeasureTheory ProbabilityTheory BGW.MetricMeasure BGW.ContinuumTrees BGW.ContinuumTrees.Coding
namespace BrownianMap
/-- The law of a centred Gaussian label process with covariance `min_{[s,t]} e`. -/
structure IsBrownianLabelLaw (e : C(unitInterval, ℝ)) (ν : Measure C(unitInterval, ℝ)) : Prop where
  gaussian : IsGaussianProcess (fun (t : unitInterval) (z : C(unitInterval, ℝ)) => z t) ν
  mean : ∀ t, ∫ z, z t ∂ν = 0
  covariance : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t
/-- The law of the standard Brownian excursion with its Brownian labels. -/
def IsLabelledExcursionLaw (L : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ))) : Prop :=
  ∃ κ : Kernel C(unitInterval, ℝ) C(unitInterval, ℝ), IsMarkovKernel κ ∧
    (L : Measure (C(unitInterval, ℝ) × C(unitInterval, ℝ))) =
      (StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)) ⊗ₘ κ ∧
    ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)), IsBrownianLabelLaw e (κ e)
/-- The labelled Brownian excursion exists and its law is unique. -/
theorem existsUnique_isLabelledExcursionLaw : ∃! L, IsLabelledExcursionLaw L := sorry
/-- A continuous function on the square that is a pseudometric on the unit interval. -/
structure IsPseudometricCode (c : C(unitInterval × unitInterval, ℝ)) : Prop where
  self : ∀ s, c (s, s) = 0
  comm : ∀ s t, c (s, t) = c (t, s)
  triangle : ∀ s t u, c (s, u) ≤ c (s, t) + c (t, u)
/-- The continuous pseudometrics on the unit interval. -/
abbrev PseudometricCode := {c : C(unitInterval × unitInterval, ℝ) // IsPseudometricCode c}

namespace PseudometricCode
/-- The unit interval, carrying a pseudometric `c` instead of its usual distance. -/
@[ext]
structure Point (c : PseudometricCode) where
  /-- The time represented by the point. -/
  time : unitInterval
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
theorem Point.instPseudoMetricSpace._proof_1 (c : PseudometricCode) (x y : c.Point) :
    ↑(NNReal.mk ((fun p q => c.1 (p.time, q.time)) x y)
      (@dist_nonneg' (c.Point) x y (fun p q => c.1 (p.time, q.time))
        (fun p => c.2.self p.time) (fun p q => c.2.comm p.time q.time)
        (fun p q r => c.2.triangle p.time q.time r.time))) =
      ENNReal.ofReal (c.1 (x.time, y.time)) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_2 (c : PseudometricCode) :
    @uniformity c.Point
        (UniformSpace.ofDist (fun p q => c.1 (p.time, q.time))
          (fun p => c.2.self p.time) (fun p q => c.2.comm p.time q.time)
          (fun p q r => c.2.triangle p.time q.time r.time)) =
      ⨅ ε, ⨅ (_ : ε > 0), Filter.principal
        {p : c.Point × c.Point | c.1 (p.1.time, p.2.time) < ε} := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_3 (c : PseudometricCode) :
    (@Bornology.cobounded c.Point
      (Bornology.ofDist (fun p q => c.1 (p.time, q.time))
        (fun p q => c.2.comm p.time q.time)
        (fun p q r => c.2.triangle p.time q.time r.time))).sets =
      {s | ∃ C, ∀ (x : c.Point), x ∈ sᶜ → ∀ (y : c.Point), y ∈ sᶜ →
        c.1 (x.time, y.time) ≤ C} := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_4 (c : PseudometricCode) (p : c.Point) :
    c.1 (p.time, p.time) = 0 := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_5 (c : PseudometricCode) (p q : c.Point) :
    c.1 (p.time, q.time) = c.1 (q.time, p.time) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_6 (c : PseudometricCode) (p q r : c.Point) :
    c.1 (p.time, r.time) ≤ c.1 (p.time, q.time) + c.1 (q.time, r.time) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_7 (c : PseudometricCode) (x y : c.Point) :
    0 ≤ c.1 (x.time, y.time) := sorry -- construction hole
noncomputable instance Point.instPseudoMetricSpace (c : PseudometricCode) :
    PseudoMetricSpace (Point c) :=
  PseudoMetricSpace.mk
    (toDist := Dist.mk (fun p q => c.1 (p.time, q.time)))
    (Point.instPseudoMetricSpace._proof_4 c)
    (Point.instPseudoMetricSpace._proof_5 c)
    (Point.instPseudoMetricSpace._proof_6 c)
    (fun x y => ↑(NNReal.mk ((fun p q => c.1 (p.time, q.time)) x y)
      (Point.instPseudoMetricSpace._proof_7 c x y)))
    (Point.instPseudoMetricSpace._proof_1 c)
    (UniformSpace.ofDist (fun p q => c.1 (p.time, q.time))
      (Point.instPseudoMetricSpace._proof_4 c)
      (Point.instPseudoMetricSpace._proof_5 c)
      (Point.instPseudoMetricSpace._proof_6 c))
    (Point.instPseudoMetricSpace._proof_2 c)
    (Bornology.ofDist (fun p q => c.1 (p.time, q.time))
      (Point.instPseudoMetricSpace._proof_5 c)
      (Point.instPseudoMetricSpace._proof_6 c))
    (Point.instPseudoMetricSpace._proof_3 c)
/-- The metric space obtained by identifying times at zero coding distance. -/
abbrev Quotient (c : PseudometricCode) := SeparationQuotient (Point c)
instance Quotient.instCompactSpace (c : PseudometricCode) : CompactSpace c.Quotient := sorry -- construction hole
instance Quotient.instNonempty (c : PseudometricCode) : Nonempty c.Quotient := sorry -- construction hole
noncomputable instance Quotient.instMeasurableSpace (c : PseudometricCode) :
    MeasurableSpace c.Quotient := borel _
instance Quotient.instBorelSpace (c : PseudometricCode) : BorelSpace c.Quotient := ⟨rfl⟩
/-- The projection of times to the coded metric space. -/
noncomputable def proj (c : PseudometricCode) (s : unitInterval) : c.Quotient :=
  SeparationQuotient.mk ⟨s⟩
theorem mass._proof_1 (c : PseudometricCode) :
    @IsProbabilityMeasure c.Quotient (PseudometricCode.Quotient.instMeasurableSpace c)
      (@Measure.map unitInterval c.Quotient
        (@Subtype.instMeasurableSpace ℝ (fun x => x ∈ unitInterval) Real.measurableSpace)
        (PseudometricCode.Quotient.instMeasurableSpace c) c.proj
        (@volume unitInterval unitInterval.instMeasureSpaceElemReal)) := sorry -- construction hole
/-- The image of Lebesgue measure on the coded metric space. -/
noncomputable def mass (c : PseudometricCode) : ProbabilityMeasure c.Quotient :=
  ⟨(volume : Measure unitInterval).map c.proj, mass._proof_1 c⟩
/-- The compact measured metric space coded by a pseudometric on the unit interval. -/
noncomputable def compactMeasuredSpace (c : PseudometricCode) : CompactMeasuredSpace.{0} :=
  CompactMeasuredSpace.of c.Quotient c.mass
/-- The measured isometry class of the space coded by a pseudometric on the unit interval. -/
noncomputable def space (c : PseudometricCode) : MeasuredGHSpace.{0} :=
  toMeasuredGHSpace c.compactMeasuredSpace
end PseudometricCode

theorem cyclicMin._proof_1 : Std.MinEqOr ℝ := sorry -- construction hole
theorem cyclicMin._proof_2 : Std.MaxEqOr ℝ := sorry -- construction hole

section
attribute [local instance high] cyclicMin._proof_1 cyclicMin._proof_2
/-- The larger of the minima of `z` on the two closed arcs of the circle joining `s` and `t`. -/
noncomputable def cyclicMin (z : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  max (intervalMin z s t) (min (intervalMin z 0 (min s t)) (intervalMin z (max s t) 1))
end
theorem cyclicCost._proof_1 : (1 + 1).AtLeastTwo := sorry -- construction hole
section
attribute [local instance high] cyclicCost._proof_1
/-- The cyclic label cost between two times, extended by symmetry. -/
noncomputable def cyclicCost (z : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  z s + z t - 2 * cyclicMin z s t
end
open scoped Classical in
/-- The cost of one link: free in the same tree vertex, the cyclic label cost otherwise. -/
noncomputable def chainLink (e z : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  if codingDist e s t = 0 then 0 else cyclicCost z s t
/-- The infimum of the costs of the finite chains `s, r₁, …, r_k, t`. -/
noncomputable def dStar (e z : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  ⨅ l : List unitInterval, ((s :: l).zipWith (chainLink e z) (l ++ [t])).sum
theorem continuous_dStar (e z : C(unitInterval, ℝ)) :
    Continuous fun p : unitInterval × unitInterval => dStar e z p.1 p.2 := sorry -- construction hole
theorem dStarCode._proof_1 (e z : C(unitInterval, ℝ)) :
    IsPseudometricCode (ContinuousMap.mk (fun p : unitInterval × unitInterval => dStar e z p.1 p.2)
      (continuous_dStar e z)) := sorry -- construction hole
/-- The chain pseudometric coded as a continuous pseudometric on the unit interval. -/
noncomputable def dStarCode (e z : C(unitInterval, ℝ)) : PseudometricCode :=
  ⟨⟨fun p => dStar e z p.1 p.2, continuous_dStar e z⟩, dStarCode._proof_1 e z⟩
/-- The measured isometry class of the Brownian sphere coded by `(e, z)`. -/
noncomputable def sphere (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) : MeasuredGHSpace.{0} :=
  (dStarCode p.1 p.2).space
/-- The law of the coded space, for a law on pairs of excursion and label paths. -/
noncomputable def sphereLaw (L : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ))) :
    ProbabilityMeasure MeasuredGHSpace.{0} :=
  L.map sphere
end BrownianMap
namespace BiconditionedTreesMaps
/-- Theorem 1.2 (`thm:cartes_unif`). When the numbers of vertices and faces both diverge,
uniform bipartite maps with prescribed edge and vertex counts, with distances rescaled
by the explicit function of their vertex proportion, converge in law in GHP to the
Brownian sphere. -/
theorem theorem_1_2 (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E) (n K : ℕ → ℕ)
    (_hK : Tendsto K atTop atTop) (_hF : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => uniformMapLaw (n j) (K j)
      ((9 * uniformMapScaleFunction ((K j : ℝ) / n j) / (4 * n j)) ^
        (1 / 4 : ℝ))) atTop (𝓝 (BrownianMap.sphereLaw E)) := sorry

/-- Theorem 5.2 (i) (`thm:CV_cartes`, `thm:gencrit`). For a bulk vertex proportion
`τ ∈ (1 - 1/k₀, A(ρ))`, there is a point `b ∈ (0, ρ)` with `A(b) = τ`, and for every such `b`
the biconditioned Boltzmann map converges in law in GHP to the Brownian sphere at the
scale determined by `b`. The premise `0 < mapRadius q` is the paper’s standing assumption `ρ > 0`. -/
theorem theorem_5_2_i (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (τ : ℝ)
    (_hρ : 0 < mapRadius q)
    (_hτ₀ : 1 - 1 / (mapMinDegree q : ℝ) < τ) (_hτρ : τ < mapAUpper q)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    (∃ b : ℝ, MapInterior q b ∧ mapA q b = τ) ∧
    ∀ b : ℝ, MapInterior q b → mapA q b = τ →
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        ((4 * b * deriv (deriv (mapGeneratingReal q)) b * (n j : ℝ) /
          (9 * deriv (mapGeneratingReal q) b)) ^ (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := sorry

/-- Theorem 5.2 (ii) (`thm:CV_cartes`, `thm:gencrit0`). When the vertex proportion tends to
zero, with positive radius and positive first two face weights, scaling graph distances by
`(8K/9)⁻¹/⁴` gives the Brownian sphere limit in law in GHP. The premise `0 < mapRadius q` is the
paper’s standing assumption `ρ > 0`. -/
theorem theorem_5_2_ii (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (_hρ : 0 < mapRadius q) (_hq₁ : 0 < q 1) (_hq₂ : 0 < q 2)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 0)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((8 * (K j : ℝ) / 9) ^ (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := sorry

/-- Theorem 5.2 (iii) (`thm:CV_cartes`, `thm:nongenneg`). When the vertex proportion tends
to one and the generating function satisfies the pole conditions, the biconditioned
Boltzmann map converges in law in GHP to the Brownian sphere at the large-endpoint scale. -/
theorem theorem_5_2_iii (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (ρ c α : ℝ)
    (_hρ : 0 < ρ) (_hradius : mapRadius q = ENNReal.ofReal ρ)
    (_hc : 0 < c) (_hα : 0 < α) (_hbounded : MapBoundedAwayFromPole q ρ)
    (_hpole : MapPole q ρ c α)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((4 * (1 + α) * (n j : ℝ) ^ 2 / (9 * α * ((n j : ℝ) - K j))) ^
        (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := sorry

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
