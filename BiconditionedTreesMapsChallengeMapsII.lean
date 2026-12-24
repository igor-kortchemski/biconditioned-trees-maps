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
Cyril Marzouk, Ann. Appl. Probab. 33(5) (2023), 3755–3802. Theorem 5.4 (iii) corrects
the printed statement, as its docstring explains.

Boltzmann-weighted rooted bipartite maps with prescribed numbers of edges and vertices,
and uniform maps with a boundary and prescribed face degrees, are encoded by dart
permutations modulo relabelling. Theorems 5.4 (i), (ii) and 5.5 have no unproved
hypothesis; the limit in Theorem 5.4 (i), (ii) is the Brownian sphere of the library
`BrownianMap`. Theorem 5.4 (iii) keeps one named hypothesis, `MapTreeLimit`: convergence
to the Brownian CRT, a cited result that is not proved here.

Four definitions are left as holes and determined by selected theorems: the GHP
pseudometric (`dist_toMeasuredGHSpace`, an infimum over common isometric embeddings),
the path metric of a connected graph (`metricSpace_dist`), the Brownian bridge law
(`maps_law_eq_iff`, by its Gaussian marginals, means and covariances) and the coding
pseudometric of an excursion (`dist_point`). The Brownian sphere is
coded by a law `E` with `IsLabelledExcursionLaw E` (a Brownian excursion with its Brownian
labels); `existsUnique_isLabelledExcursionLaw` states that there is exactly one such law.
The holes marked "construction hole" are proofs used inside its definition.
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
-- Reached theorem bodies are compared under their original names; private auxiliaries are added locally.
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
noncomputable def weightedFinitePMF {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) : PMF X := PMF.normalize W (by rwa [tsum_fintype]) (by rwa [tsum_fintype])
theorem weightedFinitePMF_apply {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) (x : X) :
    weightedFinitePMF W h0 htop x = W x / ∑ y, W y := by rw [weightedFinitePMF, PMF.normalize_apply, tsum_fintype, div_eq_mul_inv]
noncomputable def weightedFinitePMFNNReal {X : Type*} [Fintype X] (W : X → ℝ≥0) (h : 0 < ∑ x, W x) : PMF X :=
  weightedFinitePMF (fun x => (W x : ℝ≥0∞))
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact_mod_cast h.ne')
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact ENNReal.coe_ne_top)
end BGW.Probability
namespace BGW.RandomMaps
abbrev OrbitClass {D : Type*} (f : Equiv.Perm D) := Quotient (Equiv.Perm.SameCycle.setoid f)
def orbit {D : Type*} (f : Equiv.Perm D) (d : D) : OrbitClass f := Quotient.mk _ d
def RotationConnected {D : Type*} (α σ : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
      (gs.foldl (fun x g => g x) d = e)
structure BDGJSRotationSystem (m : ℕ) where
  edge : Equiv.Perm (Fin (2 * m))
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  bipartite : ∃ c : Fin (2 * m) → Bool,
    (∀ d, c (edge d) = !c d) ∧ ∀ d, c (vertex d) = c d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2
def facePerm {m : ℕ} (R : BDGJSRotationSystem m) : Equiv.Perm (Fin (2 * m)) := R.edge.trans R.vertex
structure RawOrientedRootedMap (m : ℕ) where
  rotation : BDGJSRotationSystem m
  rootDart : Fin (2 * m)
def RawOrientedRootedMapIso {m : ℕ} (R S : RawOrientedRootedMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart
namespace OrientedRootedBipartiteMap
theorem rawOrientedRootedMapIso_iff {m : ℕ} {R S : RawOrientedRootedMap m} :
    RawOrientedRootedMapIso R S ↔ ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      e R.rootDart = S.rootDart := by
  constructor
  · rintro ⟨e, hα, hσ, hr⟩; exact ⟨e, hα, hσ, hr⟩
  · rintro ⟨e, hα, hσ, hr⟩; exact ⟨e, hα, hσ, hr⟩
end OrientedRootedBipartiteMap
def faceDegree {m : ℕ} {R : BDGJSRotationSystem m} (f : OrbitClass (facePerm R)) : ℕ := Nat.card {d // orbit (facePerm R) d = f}
end BGW.RandomMaps
namespace BGW.MetricMeasure
variable {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
/-- The set of sums of the Hausdorff and Lévy–Prokhorov costs over common isometric embeddings. -/
@[nolint unusedArguments]
def ghpCosts [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y] (μ : Measure X) (ν : Measure Y) : Set ℝ :=
  {r | ∃ Z : Type u, ∃ m : MetricSpace Z,
    letI := m
    letI : TopologicalSpace Z := m.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace Z := borel Z
    ∃ i : X → Z, ∃ j : Y → Z, Isometry i ∧ Isometry j ∧
      r = levyProkhorovDist (μ.map i) (ν.map j) + hausdorffDist (range i) (range j)}
noncomputable def ghpDistance [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) : ℝ := sInf (ghpCosts μ ν)
structure CompactMeasuredSpace where
  carrier : Type u
  metric : MetricSpace carrier
  nonempty : Nonempty carrier
  compact : @CompactSpace carrier metric.toUniformSpace.toTopologicalSpace
  measurable : MeasurableSpace carrier
  borel : @BorelSpace carrier metric.toUniformSpace.toTopologicalSpace measurable
  law : @ProbabilityMeasure carrier measurable
namespace CompactMeasuredSpace
instance instCoeSortTypeSucc : CoeSort CompactMeasuredSpace.{u} (Type u) := ⟨carrier⟩
instance instMetricSpaceCarrier (X : CompactMeasuredSpace) : MetricSpace X := X.metric
instance instNonemptyCarrier (X : CompactMeasuredSpace) : Nonempty X := X.nonempty
instance instCompactSpaceCarrier (X : CompactMeasuredSpace) : CompactSpace X := X.compact
instance instMeasurableSpaceCarrier (X : CompactMeasuredSpace) : MeasurableSpace X := X.measurable
instance instBorelSpaceCarrier (X : CompactMeasuredSpace) : BorelSpace X := X.borel
def of (X : Type u) [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) : CompactMeasuredSpace.{u} where
  carrier := X
  metric := inferInstance
  nonempty := inferInstance
  compact := inferInstance
  measurable := inferInstance
  borel := inferInstance
  law := μ
noncomputable def distance (X Y : CompactMeasuredSpace.{u}) : ℝ := ghpDistance (X.law : Measure X) (Y.law : Measure Y)
end CompactMeasuredSpace
structure RootedCompactMeasuredSpace where
  space : CompactMeasuredSpace.{u}
  root : space
namespace CompactMeasuredSpace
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
def measuredIsometrySetoid : Setoid CompactMeasuredSpace.{u} where
  r := MeasuredIsometry
  iseqv := ⟨measuredIsometry_refl, measuredIsometry_symm, measuredIsometry_trans⟩
end CompactMeasuredSpace
def MeasuredGHSpace : Type (u + 1) := Quotient CompactMeasuredSpace.measuredIsometrySetoid.{u}
def toMeasuredGHSpace (X : CompactMeasuredSpace.{u}) : MeasuredGHSpace.{u} := Quotient.mk CompactMeasuredSpace.measuredIsometrySetoid X
namespace MeasuredGHSpace
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace MeasuredGHSpace.{u} := sorry
-- The GHP metric hole contributes the original height to the Borel instance.
run_cmd Lean.modifyEnv fun env =>
  Lean.setDefHeightOverride env `BGW.MetricMeasure.MeasuredGHSpace.instPseudoMetricSpace 34
noncomputable instance instMeasurableSpace : MeasurableSpace MeasuredGHSpace.{u} := borel _
instance instBorelSpace : BorelSpace MeasuredGHSpace.{u} := ⟨rfl⟩
theorem dist_toMeasuredGHSpace (X Y : CompactMeasuredSpace.{u}) :
    dist (toMeasuredGHSpace X) (toMeasuredGHSpace Y) = CompactMeasuredSpace.distance X Y := by sorry
end MeasuredGHSpace
namespace RootedCompactMeasuredSpace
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
def measuredIsometrySetoid : Setoid RootedCompactMeasuredSpace.{u} where
  r := MeasuredIsometry
  iseqv := ⟨measuredIsometry_refl, measuredIsometry_symm, measuredIsometry_trans⟩
end RootedCompactMeasuredSpace
def RootedMeasuredGHSpace : Type (u + 1) := Quotient RootedCompactMeasuredSpace.measuredIsometrySetoid.{u}
def toRootedMeasuredGHSpace (X : RootedCompactMeasuredSpace.{u}) : RootedMeasuredGHSpace.{u} :=
  Quotient.mk RootedCompactMeasuredSpace.measuredIsometrySetoid X
namespace RootedMeasuredGHSpace
def forgetRoot : RootedMeasuredGHSpace.{u} → MeasuredGHSpace.{u} :=
  Quotient.lift (fun X : RootedCompactMeasuredSpace.{u} ↦ toMeasuredGHSpace X.space) (by
    intro X Y h; obtain ⟨e, he, -⟩ := h; exact Quotient.sound ⟨e, he⟩)
end RootedMeasuredGHSpace
def ScaledMetric (_c : Set.Ioi (0 : ℝ)) (X : Type u) : Type u := X
namespace ScaledMetric
variable (c : Set.Ioi (0 : ℝ)) {X : Type u}
def toScaled (x : X) : ScaledMetric c X := x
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
noncomputable def scale (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u}) :
    CompactMeasuredSpace.{u} :=
  of (ScaledMetric ⟨factor, hfactor⟩ X)
    (X.law.map (ScaledMetric.toScaled ⟨factor, hfactor⟩))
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
def mapsRotationGraph {m : ℕ} (R : BDGJSRotationSystem m) : SimpleGraph (OrbitClass R.vertex) where
  Adj := mapsRotationAdj R
  symm := mapsRotationAdj_symm R
  loopless := mapsRotationAdj_irrefl R
theorem mapsRawVertexNonempty {m : ℕ} (R : RawOrientedRootedMap m) : Nonempty (OrbitClass R.rotation.vertex) := ⟨orbit R.rotation.vertex R.rootDart⟩
theorem mapsRawConnected {m : ℕ} (R : RawOrientedRootedMap m) :
    (mapsRotationGraph R.rotation).Connected := by sorry
@[instance_reducible] def mapsRawVertexMetric {m : ℕ} (R : RawOrientedRootedMap m) :
    MetricSpace (OrbitClass R.rotation.vertex) := SimpleGraph.Connected.metricSpace (mapsRawConnected R)
theorem mapsRawVertexFinite {m : ℕ} (R : RawOrientedRootedMap m) : Finite (OrbitClass R.rotation.vertex) := inferInstance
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
def mapSpace {m : ℕ} : MapsRootedMap m → MeasuredGHSpace.{0} :=
  MapsRootedMap.elim (fun R => toMeasuredGHSpace (rawMapSpace R))
    rawMapSpace_eq_of_iso
theorem mapsRawFaceFinite {m : ℕ} (R : BDGJSRotationSystem m) : Finite (OrbitClass (facePerm R)) := inferInstance
def rawHalfDegrees {m : ℕ} (R : BDGJSRotationSystem m) : Multiset ℕ :=
  letI _mapsFaceFinite := mapsRawFaceFinite R
  letI mapsFaceFintype : Fintype (OrbitClass (facePerm R)) := Fintype.ofFinite _
  (@Finset.univ _ mapsFaceFintype).val.map (fun f => faceDegree f / 2)
theorem rawHalfDegrees_iso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : rawHalfDegrees R.rotation = rawHalfDegrees S.rotation := by sorry
def mapHalfDegrees {m : ℕ} : MapsRootedMap m → Multiset ℕ :=
  MapsRootedMap.elim (fun R => rawHalfDegrees R.rotation)
    (fun _ _ => rawHalfDegrees_iso)
def mapFaceWeight (q : ℕ → ℝ≥0) {m : ℕ} (M : MapsRootedMap m) : ℝ≥0 := ((mapHalfDegrees M).map q).prod
def mapsRawPerimeter {m : ℕ} (R : RawOrientedRootedMap m) : ℕ := faceDegree (orbit (facePerm R.rotation) (R.rotation.edge R.rootDart))
theorem mapsRawPerimeter_iso {m : ℕ} (R S : RawOrientedRootedMap m)
    (h : RawOrientedRootedMapIso R S) : mapsRawPerimeter R = mapsRawPerimeter S := by sorry
def mapsPerimeter {m : ℕ} : MapsRootedMap m → ℕ := MapsRootedMap.elim mapsRawPerimeter mapsRawPerimeter_iso
def mapPartition (q : ℕ → ℝ≥0) (n K : ℕ) : ℝ≥0 := ∑ M : MapsRootedCell n K, mapFaceWeight q M.1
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
def boltzmannMapLaw (q : ℕ → ℝ≥0) (n K : ℕ) (c : ℝ) : MapLaw :=
  if h : 0 < mapPartition q n K ∧ 0 < c then
    pmfLaw ((boltzmannMapPMF q n K (mapsLawPartition_pos q n K c h)).map
      (fun M => MeasuredGHSpace.scale c (mapsLawScale_pos q n K c h) (mapSpace M.1)))
  else singletonMapLaw
abbrev BoundaryMapFiber (p : ℕ) (inner : Multiset ℕ) :=
  {M : MapsRootedCell (1 + p + inner.sum) (p + inner.sum - inner.card) //
    mapsPerimeter M.1 = 2 * p ∧ mapHalfDegrees M.1 = p ::ₘ inner}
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
def verticesSubOne {m : ℕ} (a : BoundaryRow m) : ℕ := a.perimeterHalf + a.inner.sum - m
theorem fiberFinite {m : ℕ} (a : BoundaryRow m) : Finite (BoundaryMapFiber a.perimeterHalf a.inner) := inferInstance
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
noncomputable def weightPGF (w : ℕ → ℝ≥0) (z : ℂ) : ℂ := ∑' k : ℕ, (w k : ℂ) * z ^ k
end BGW.Probability.BridgeConvergence
attribute [instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CommCStarAlgebra.toNormedCommRing NonUnitalCStarAlgebra.toNormedSpace
open BGW.RandomMaps
namespace BiconditionedTreesMaps
def mapMobileTheta (q : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | k + 1 => Nat.choose (2 * (k + 1) - 1) k * q (k + 1)
def mapGenerating (q : ℕ → ℝ≥0) (z : ℂ) : ℂ := BGW.Probability.BridgeConvergence.weightPGF (mapMobileTheta q) z
theorem mapsComplexTopologicalRing : IsTopologicalRing ℂ := inferInstance
def mapRadius (q : ℕ → ℝ≥0) : ℝ≥0∞ :=
  letI _mapsComplexRing := mapsComplexTopologicalRing
  (FormalMultilinearSeries.ofScalars ℂ (fun k => ((mapMobileTheta q k : ℝ) : ℂ))).radius
def mapGeneratingReal (q : ℕ → ℝ≥0) (z : ℝ) : ℝ := (mapGenerating q z).re
def mapA (q : ℕ → ℝ≥0) (z : ℝ) : ℝ := 1 - (mapGeneratingReal q z - 1) / (z * deriv (mapGeneratingReal q) z)
def MapInterior (q : ℕ → ℝ≥0) (z : ℝ) : Prop := 0 < z ∧ ENNReal.ofReal z < mapRadius q
def MapSpanOne (q : ℕ → ℝ≥0) : Prop := ∀ d : ℕ, 1 < d → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 0 < q a ∧ 0 < q b ∧ a % d ≠ b % d
structure MapSetup (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) : Prop where
  nondigon : ∃ k : ℕ, 2 ≤ k ∧ 0 < q k
  spanOne : MapSpanOne q
  vertices : Tendsto K atTop atTop
  faces : Tendsto (fun j => n j - K j) atTop atTop
  compatible : ∀ᶠ j in atTop, 0 < mapPartition q (n j) (K j)
end BiconditionedTreesMaps
namespace BGW.ContinuumTrees.BrownianBridge
/-- The continuous Brownian bridge law, pinned by `maps_law_eq_iff`. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) := sorry
run_cmd Lean.modifyEnv fun env =>
  Lean.setDefHeightOverride env `BGW.ContinuumTrees.BrownianBridge.law 53
end BGW.ContinuumTrees.BrownianBridge
namespace BGW.ContinuumTrees.Coding
noncomputable def intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ := sInf (g '' Set.uIcc s t)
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
theorem continuous_codingDist (g : C(unitInterval, ℝ)) :
    Continuous (fun p : unitInterval × unitInterval => codingDist g p.1 p.2) :=
  ((g.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)).sub
    (continuous_const.mul (continuous_intervalMin g))
structure Point (g : C(unitInterval, ℝ)) where
  time : unitInterval
instance instNonemptyPoint (g : C(unitInterval, ℝ)) : Nonempty (Point g) := ⟨⟨0⟩⟩
/-- The excursion coding pseudometric, pinned by `dist_point`. -/
noncomputable instance instPseudoMetricSpacePoint (g : C(unitInterval, ℝ)) : PseudoMetricSpace (Point g) where
  dist s t := codingDist g s.time t.time
  dist_self := by sorry
  dist_comm := by sorry
  dist_triangle := by sorry
theorem dist_point (g : C(unitInterval, ℝ)) (x y : Point g) : dist x y = codingDist g x.time y.time := rfl
abbrev Space (g : C(unitInterval, ℝ)) : Type := SeparationQuotient (Point g)
noncomputable def projection (g : C(unitInterval, ℝ)) (t : unitInterval) : Space g := SeparationQuotient.mk (⟨t⟩ : Point g)
theorem projection_surjective (g : C(unitInterval, ℝ)) : Function.Surjective (projection g) := by
  intro x; obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk x; exact ⟨p.time, rfl⟩
@[simp] theorem dist_projection (g : C(unitInterval, ℝ)) (s t : unitInterval) :
    dist (projection g s) (projection g t) = codingDist g s t := rfl
theorem continuous_projection (g : C(unitInterval, ℝ)) : Continuous (projection g) := by
  rw [continuous_iff_continuous_dist]; simpa only [dist_projection] using continuous_codingDist g
instance instCompactSpaceSpace (g : C(unitInterval, ℝ)) : CompactSpace (Space g) :=
  Function.Surjective.compactSpace (continuous_projection g) (projection_surjective g)
noncomputable instance instMeasurableSpaceSpace (g : C(unitInterval, ℝ)) : MeasurableSpace (Space g) := borel (Space g)
instance instBorelSpaceSpace (g : C(unitInterval, ℝ)) : BorelSpace (Space g) := ⟨rfl⟩
noncomputable def root (g : C(unitInterval, ℝ)) : Space g := projection g 0
noncomputable def mass (g : C(unitInterval, ℝ)) : ProbabilityMeasure (Space g) :=
  ⟨Measure.map (projection g) (volume : Measure unitInterval), inferInstance⟩
noncomputable def compactMeasuredSpace (g : C(unitInterval, ℝ)) :
    BGW.MetricMeasure.CompactMeasuredSpace := BGW.MetricMeasure.CompactMeasuredSpace.of (Space g) (mass g)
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
theorem Point.instPseudoMetricSpace._proof_4 (c : PseudometricCode) (p : c.Point) : c.1 (p.time, p.time) = 0 := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_5 (c : PseudometricCode) (p q : c.Point) : c.1 (p.time, q.time) = c.1 (q.time, p.time) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_6 (c : PseudometricCode) (p q r : c.Point) : c.1 (p.time, r.time) ≤ c.1 (p.time, q.time) + c.1 (q.time, r.time) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_7 (c : PseudometricCode) (x y : c.Point) : 0 ≤ c.1 (x.time, y.time) := sorry -- construction hole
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
open MeasureTheory BGW.MetricMeasure BGW.ContinuumTrees
namespace BiconditionedTreesMaps
def crtCoding (g : C(unitInterval, ℝ)) : MeasuredGHSpace.{0} := (Coding.rootedMeasuredGHSpace g).forgetRoot
def crtLaw : MapLaw := StandardBrownianExcursion.law.map crtCoding
abbrev PrescribedBoundaryArray := (j : ℕ) → BoundaryRow (j + 1)
def BoundaryArrayGrows (a : PrescribedBoundaryArray) : Prop := Tendsto (fun j => (a j).verticesSubOne) atTop atTop
theorem MapTreeLimit._proof_2 : (1 + 1).AtLeastTwo := by sorry
theorem MapTreeLimit._proof_3 : ∀ (a : PrescribedBoundaryArray) (j : ℕ),
    @LT.lt.{0} ℝ (@Preorder.toLT.{0} ℝ (@PartialOrder.toPreorder.{0} ℝ Real.partialOrder))
      (@OfNat.ofNat.{0} ℝ (nat_lit 0) (@Zero.toOfNat0.{0} ℝ (@MulZeroClass.toZero.{0} ℝ
        (@MulZeroOneClass.toMulZeroClass.{0} ℝ (@MonoidWithZero.toMulZeroOneClass.{0} ℝ
          (@GroupWithZero.toMonoidWithZero.{0} ℝ (@DivisionSemiring.toGroupWithZero.{0} ℝ
            (@Semifield.toDivisionSemiring.{0} ℝ (@Field.toSemifield.{0} ℝ Real.instField)))))))))
      (@Inv.inv.{0} ℝ (@InvOneClass.toInv.{0} ℝ (@DivInvOneMonoid.toInvOneClass.{0} ℝ
        (@DivisionMonoid.toDivInvOneMonoid.{0} ℝ (@GroupWithZero.toDivisionMonoid.{0} ℝ
          (@DivisionSemiring.toGroupWithZero.{0} ℝ (@Semifield.toDivisionSemiring.{0} ℝ
            (@Field.toSemifield.{0} ℝ Real.instField)))))))
        (Real.sqrt (@HMul.hMul.{0, 0, 0} ℝ ℝ ℝ (@instHMul.{0} ℝ Real.instMul)
          (@OfNat.ofNat.{0} ℝ (nat_lit 2) (@instOfNatAtLeastTwo.{0} ℝ (nat_lit 2)
            Real.instNatCast MapTreeLimit._proof_2))
          (@Nat.cast.{0} ℝ Real.instNatCast ((a j).perimeterHalf : ℕ))))) := by sorry
theorem MapTreeLimit._proof_4 :
    @OpensMeasurableSpace.{1} MeasuredGHSpace.{0}
      (@UniformSpace.toTopologicalSpace.{1} MeasuredGHSpace.{0}
        (@PseudoMetricSpace.toUniformSpace.{1} MeasuredGHSpace.{0} MeasuredGHSpace.instPseudoMetricSpace.{0}))
      MeasuredGHSpace.instMeasurableSpace.{0} := by sorry
/-- The cited limit used by Theorem 5.4 (iii) (part of Theorem 1.3 of Marzouk, Ann. H. Lebesgue 5, 2022). The maps are uniform
with prescribed inner half-degrees `k` and `σ² = ∑ k (k - 1)`. If the half-perimeter dominates `σ`, distances divided by the
square root of the perimeter converge to the Brownian tree. -/
def MapTreeLimit : Prop :=
  ∀ a : PrescribedBoundaryArray, BoundaryArrayGrows a →
    Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop atTop →
    Tendsto (fun j => (a j).boundaryLaw
      (Real.sqrt (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2)
        Real.instNatCast MapTreeLimit._proof_2) * ((a j).perimeterHalf : ℝ)))⁻¹
      (MapTreeLimit._proof_3 a j)) atTop
      (@nhds MapLaw
        (@MeasureTheory.ProbabilityMeasure.instTopologicalSpace.{1} MeasuredGHSpace.{0}
          MeasuredGHSpace.instMeasurableSpace.{0}
          (@UniformSpace.toTopologicalSpace.{1} MeasuredGHSpace.{0}
            (@PseudoMetricSpace.toUniformSpace.{1} MeasuredGHSpace.{0}
              MeasuredGHSpace.instPseudoMetricSpace.{0}))
          MapTreeLimit._proof_4)
        crtLaw)
end BiconditionedTreesMaps
theorem BGW.ContinuumTrees.BrownianBridge.maps_law_eq_iff
    (μ : ProbabilityMeasure C(unitInterval, ℝ)) :
    μ = BGW.ContinuumTrees.BrownianBridge.law ↔
      IsGaussianProcess (fun t (f : C(unitInterval, ℝ)) => f t) (μ : Measure C(unitInterval, ℝ)) ∧
      (∀ t : unitInterval, ∫ f : C(unitInterval, ℝ), f t ∂(μ : Measure C(unitInterval, ℝ)) = 0) ∧
      (∀ s t : unitInterval,
        cov[fun f : C(unitInterval, ℝ) => f s, fun f : C(unitInterval, ℝ) => f t;
          (μ : Measure C(unitInterval, ℝ))] = min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)) := by sorry
end
set_option warn.sorry false
set_option linter.auxLemma false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical ENNReal NNReal BigOperators ProbabilityTheory Asymptotics Topology
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))
open BGW BGW.Probability
theorem BiconditionedTreesMaps.weightRadius._proof_1 :
  @IsTopologicalRing Complex
  (@UniformSpace.toTopologicalSpace Complex
    (@PseudoMetricSpace.toUniformSpace Complex
      (@SeminormedRing.toPseudoMetricSpace Complex
        (@SeminormedCommRing.toSeminormedRing Complex
          (@NormedCommRing.toSeminormedCommRing Complex
            (@CommCStarAlgebra.toNormedCommRing Complex instCommCStarAlgebraComplex))))))
  (@NonAssocRing.toNonUnitalNonAssocRing Complex
    (@Ring.toNonAssocRing Complex
      (@DivisionRing.toRing Complex (@Field.toDivisionRing Complex Complex.instField)))) := by sorry
namespace BiconditionedTreesMaps
open BGW BGW.Probability
attribute [local instance high] weightRadius._proof_1 in
noncomputable def weightRadius (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)).radius
end BiconditionedTreesMaps
namespace BGW.Probability.WeightedBridge
noncomputable def stepTotalMass (v : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ∑' k, (v k : ℝ≥0∞)
def tilt (w : ℕ → ℝ≥0) (a b : ℝ≥0) : ℕ → ℝ≥0 :=
  fun k => a * b ^ k * w k
end BGW.Probability.WeightedBridge
namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Probability.BridgeConvergence
structure BoundaryStep (w : ℕ → ℝ≥0) (ρ : ℝ≥0) where
  radius_pos : 0 < ρ
  radius_eq : weightRadius w = (ρ : ℝ≥0∞)
  mass_ne_zero : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ 0
  mass_ne_top : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ ∞
end BiconditionedTreesMaps
theorem BiconditionedTreesMaps.WalkGaussianLLT._proof_1 : (1 + 1).AtLeastTwo := by sorry
namespace BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge
noncomputable def stepIntegerMeasure (ν : PMF ℕ) : Measure ℤ :=
  Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure
end BGW.Probability.BridgeConvergence
namespace BGW.Probability.RandomWalk
noncomputable def mean (ν : Measure ℤ) : ℝ := ∫ z, (z : ℝ) ∂ν
end BGW.Probability.RandomWalk
namespace BGW.Analysis.RegularVariation
def SlowlyVarying (ℓ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ => ℓ (a * x) / ℓ x) atTop (𝓝 1)
end BGW.Analysis.RegularVariation
namespace BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
noncomputable def generatingFunction (ν : Measure ℤ) (s : ℝ) : ℝ :=
  ∫ z, s ^ z ∂ν
structure IsGeneratingFunctionStable (ν : Measure ℤ) (α : ℝ) (L : ℝ → ℝ) : Prop where
  slowlyVarying : SlowlyVarying L
  expansion : ∀ s ∈ Ioo (0 : ℝ) 1, generatingFunction ν s =
    1 - mean ν + mean ν * s + (1 - s) ^ α * L (1 / (1 - s))
end BGW.StableTrees.Attraction
namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def StableStep (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  1 < α ∧ α ≤ twoReal[WalkGaussianLLT._proof_1] ∧
  Integrable (fun k : ℤ => (k : ℝ)) (stepIntegerMeasure p) ∧
  0 < mean (stepIntegerMeasure p) ∧
  IsGeneratingFunctionStable (stepIntegerMeasure p) α L
def BoundaryStableStep (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  StableStep p α L ∧ generatingFunction (stepIntegerMeasure p) 0 =
    1 - mean (stepIntegerMeasure p) + L 1
end BiconditionedTreesMaps
namespace BGW.Probability.WeightedBridge
noncomputable def normalizedStepLaw (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) : PMF ℕ :=
  PMF.normalize (fun k => (v k : ℝ≥0∞)) hv0 hvtop
end BGW.Probability.WeightedBridge
namespace BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge
noncomputable def normalizedTiltStepLaw (w : ℕ → ℝ≥0) (a q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞) : PMF ℕ :=
  WeightedBridge.normalizedStepLaw (WeightedBridge.tilt w a q) hq0 hqtop
noncomputable def normalizedTiltAt (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) : PMF ℕ :=
  normalizedTiltStepLaw w 1 q hq0 hqtop
end BGW.Probability.BridgeConvergence
namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence
noncomputable def BoundaryStep.law {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep w ρ) : PMF ℕ :=
  normalizedTiltAt w ρ b.mass_ne_zero b.mass_ne_top
end BiconditionedTreesMaps
namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def FiniteSecondMoment (p : PMF ℕ) : Prop :=
  Integrable (fun k : ℤ => (k : ℝ) ^ 2) (stepIntegerMeasure p)
end BiconditionedTreesMaps
namespace BGW.Probability.RandomWalk
noncomputable def variance (ν : Measure ℤ) : ℝ := ∫ z, ((z : ℝ) - mean ν) ^ 2 ∂ν
end BGW.Probability.RandomWalk
namespace BiconditionedTreesMaps
open BGW BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
def StableNorming (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  Tendsto r atTop atTop ∧
  if FiniteSecondMoment p then
    ∀ n : ℕ, 0 < n → r n = Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure p) / twoReal[WalkGaussianLLT._proof_1])
  else
    (fun n => r n ^ α) ~[atTop] (fun n => (n : ℝ) * L (r n))
end BiconditionedTreesMaps
namespace BGW.Analysis.RegularVariation
open Filter
open scoped Topology
def RegularlyVaryingSeq (ρ : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => a ⌊c * n⌋₊ / a n) atTop (𝓝 (c ^ ρ))
end BGW.Analysis.RegularVariation
namespace BiconditionedTreesMaps
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
noncomputable section
def mapBoundaryMean {q : ℕ → ℝ≥0} {ρ : ℝ≥0} (b : BoundaryStep (mapMobileTheta q) ρ) : ℝ :=
  mean (stepIntegerMeasure b.law)
def mapBoundaryComplement {q : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep (mapMobileTheta q) ρ) : ℝ :=
  (1 - (b.law 0).toReal) / mapBoundaryMean b
def mapBoundaryExcess {q : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep (mapMobileTheta q) ρ) (n K : ℕ) : ℝ :=
  (K : ℝ) - (1 - mapBoundaryComplement b) * n
theorem stableExampleMapWeights._proof_3 : (3 + 1).AtLeastTwo :=
  @Nat.instAtLeastTwoHAddOfNat 3 (@Nat.instNeZeroSucc 2)
def mapBoundaryFiniteScale {q : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep (mapMobileTheta q) ρ) (n : ℕ) : ℝ :=
  (@OfNat.ofNat ℝ (nat_lit 4)
      (@instOfNatAtLeastTwo ℝ (nat_lit 4) Real.instNatCast stableExampleMapWeights._proof_3)) *
    (n : ℝ) * (∫ z : ℤ, (z : ℝ) * ((z : ℝ) - 1) ∂(stepIntegerMeasure b.law)) /
    (9 * mapBoundaryMean b)
end
end BiconditionedTreesMaps
namespace BiconditionedTreesMaps
open BGW BGW.Analysis.RegularVariation BGW.MetricMeasure
open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
/-- Theorem 5.4 (i) (`thm:nongenstable`, `thm:nongenstable_drift`). If the stable index is two
and `λₙ / rₙ` has a finite limit, distances multiplied by `v^(-1/4)` give the Brownian
sphere in GHP, where `v` depends on whether the boundary law has finite variance. -/
theorem theorem_5_4_i (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law 2 L) (_norming : StableNorming b.law 2 L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
      else 8 * r (n j) ^ 2 / (9 * mapBoundaryMean b)
    (∀ᶠ j in atTop, 0 < v j) ∧
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := sorry
/-- Theorem 5.4 (ii) (`thm:nongenstable`, `thm:nongenstable_gaussien`). If `λₙ / rₙ → -∞` and
`λₙ / n → 0`, there are tilts `ρ (1 - εₙ)` with `εₙ → 0` that match the vertex proportion,
and distances multiplied by `v^(-1/4)` give the Brownian sphere in GHP. -/
theorem theorem_5_4_ii (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (_hE : BrownianMap.IsLabelledExcursionLaw E)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop atBot)
    (_sublinear : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / (n j : ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, MapInterior q ((ρ : ℝ) * (1 - ε j)) ∧
        0 < ε j ∧ mapA q ((ρ : ℝ) * (1 - ε j)) = (K j : ℝ) / n j) ∧
      let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
        else 4 * (α - 1) * |mapBoundaryExcess b (n j) (K j)| /
          (9 * mapBoundaryComplement b * ε j)
      (∀ᶠ j in atTop, 0 < v j) ∧
        Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
          (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 (BrownianMap.sphereLaw E)) := sorry
/-- Theorem 5.4 (iii) (`thm:nongenstable`, `thm:nongenstable_condensation`). Let `λₙ` be the
excess `mapBoundaryExcess` and `d = 1 - A(ρ)` (`mapBoundaryComplement`). If `λₙ / rₙ → ∞`,
distances multiplied by `(2λₙ/d)^(-1/2)` give the Brownian CRT in GHP, under `MapTreeLimit`.
Three corrections to the printed theorem: the scale there is `(2λₙ)^(-1/2)`; the weights
`θ(k) ρ^k`, not `θ(k) ρ^(-k)`, vary regularly; in finite variance the printed threshold
`√(c log n)` becomes `λₙ/d - 1 ≥ √(c N log N)`, with `N = n - Kₙ` and
`c > (β - 3) Var(Z | Z > 0)`, where `Z` has law `b.law`. -/
theorem theorem_5_4_iii (_hTree : MapTreeLimit)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop atTop)
    (_hβ : 2 < β) (_hβ₃ : β ≠ 3)
    (_tail : RegularlyVaryingSeq (-β) (fun k => (mapMobileTheta q k : ℝ) * (ρ : ℝ) ^ k))
    (_threshold : FiniteSecondMoment b.law →
      ∃ c : ℝ, (β - 3) * ((variance (stepIntegerMeasure b.law) + mapBoundaryMean b ^ 2) /
          (mapBoundaryMean b * mapBoundaryComplement b) - (1 / mapBoundaryComplement b) ^ 2) < c ∧
        ∀ᶠ j in atTop, Real.sqrt (c * ((n j : ℝ) - K j) * Real.log ((n j : ℝ) - K j)) ≤
          mapBoundaryExcess b (n j) (K j) / mapBoundaryComplement b - 1) :
    let v := fun j => 2 * mapBoundaryExcess b (n j) (K j) / mapBoundaryComplement b
    (∀ᶠ j in atTop, 0 < v j) ∧
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        (v j ^ (-(1 : ℝ) / 2))) atTop (𝓝 crtLaw) := sorry
/-- Theorem 5.5 (`thm:skewed_stable`). If the stable index is strictly between one and two and
`λₙ / rₙ` has a finite limit, the laws with distances multiplied by `rₙ^(-1/2)` are tight in
GHP and do not converge to any deterministic compact measured space. -/
theorem theorem_5_5 (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (_hα : α < 2) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let laws := fun j => boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹
    (∀ᶠ j in atTop, 0 < r (n j)) ∧
      IsTightMeasureSet (Set.range fun j => (laws j : Measure MeasuredGHSpace.{0})) ∧
        ∀ X : MeasuredGHSpace.{0}, ¬ Tendsto laws atTop (𝓝 (diracProba X)) := sorry
end BiconditionedTreesMaps
