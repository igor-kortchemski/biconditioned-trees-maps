module

public import BiconditionedTreesMaps.Defs.MapsFinite
public import BiconditionedTreesMaps.Defs.WalksBase
import Mathlib.Analysis.SpecificLimits.Basic

/-! Disintegration of finite Boltzmann laws over their degree profiles. -/

public section

set_option autoImplicit false

open ProbabilityTheory Filter MeasureTheory BGW.MetricMeasure
open scoped Classical ENNReal NNReal BigOperators Topology

namespace BiconditionedTreesMaps.MapsTransfer

noncomputable section

/-- A profile realized by a map in the size cell. -/
abbrev RealizedProfile (n K : ℕ) :=
  Set.range (fun M : MapsRootedCell n K => mapHalfDegrees M.val)

/-- The profile of a map as an element of the finite image. -/
def realizedProfile {n K : ℕ} (M : MapsRootedCell n K) : RealizedProfile n K :=
  ⟨mapHalfDegrees M.val, ⟨M, rfl⟩⟩

/-- The value of the realized profile records exactly the map's face half-degrees. -/
@[simp] theorem realizedProfile_val {n K : ℕ} (M : MapsRootedCell n K) :
    (realizedProfile M).val = mapHalfDegrees M.val := by rfl

/-- The uniform PMF supported on a nonempty fiber of a finite carrier. -/
@[expose] def uniformFiber {X Y : Type} [Finite X] (g : X → Y) (d : Set.range g) : PMF X := by
  classical
  let _ : Nonempty {x // g x = d.val} := by
    obtain ⟨x, hx⟩ := d.property
    exact ⟨⟨x, hx⟩⟩
  let _ : Fintype {x // g x = d.val} := Fintype.ofFinite _
  exact (uniformPMF : PMF {x // g x = d.val}).map Subtype.val

/-- The mass of a uniform fiber atom is the reciprocal fiber cardinality. -/
theorem uniformFiber_apply {X Y : Type} [Finite X] (g : X → Y) (d : Set.range g)
    (x : X) :
    uniformFiber g d x = (by
      classical
      exact if g x = d.val then (Nat.card {z // g z = d.val} : ℝ≥0∞)⁻¹ else 0) := by
  classical
  unfold uniformFiber
  rw [PMF.map_apply]
  by_cases hx : g x = d.val
  · rw [ite_eq_left hx, tsum_eq_single (⟨x, hx⟩ : {z // g z = d.val})]
    · simp [uniformPMF, BGW.Probability.weightedFinitePMFNNReal,
        BGW.Probability.weightedFinitePMF_apply, ← Nat.card_eq_fintype_card]
    · intro z hne
      exact ite_eq_right fun h => hne (Subtype.ext h.symm)
  · rw [ite_eq_right hx]
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    exact ite_eq_right fun (he : x = z.val) => hx (he.symm ▸ z.property)

private theorem map_apply_fiber {X Y : Type} [Fintype X] (g : X → Y) (p : PMF X)
    (hc : ∀ x y, g x = g y → p x = p y) (x : X) :
    (p.map g) (g x) = (Nat.card {z // g z = g x} : ℝ≥0∞) * p x := by
  classical
  rw [PMF.map_apply]
  calc
    _ = ∑' z, ({z | g z = g x} : Set X).indicator p z := by
      exact tsum_congr fun z => by simp [Set.indicator, eq_comm (a := g x) (b := g z)]
    _ = ∑' z : {z // g z = g x}, p z.val := (tsum_subtype _ _).symm
    _ = _ := by
      let mapsTransferFiberFintype : Fintype {z // g z = g x} := Fintype.ofFinite _
      rw [tsum_fintype, Nat.card_eq_fintype_card]
      have hh (z : {z // g z = g x}) : p z.val = p x := hc _ _ z.property
      simp only [hh, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- A PMF constant on each fiber disintegrates into uniform fiber PMFs. -/
theorem bind_uniformFiber {X Y : Type} [Fintype X] (g : X → Y) (p : PMF X)
    (hc : ∀ x y, g x = g y → p x = p y) :
    (p.map (fun x => (⟨g x, x, rfl⟩ : Set.range g))).bind (uniformFiber g) = p := by
  classical
  let g' (x : X) : Set.range g := ⟨g x, x, rfl⟩
  let mapsTransferProfileFinite : Finite (Set.range g) := Finite.Set.finite_range g
  let mapsTransferProfileFintype : Fintype (Set.range g) := Fintype.ofFinite _
  ext x
  change ((p.map g').bind (uniformFiber g)) x = _
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (g' x)]
  · rw [uniformFiber_apply, ite_eq_left rfl,
      map_apply_fiber g' p (fun y z h => hc y z (congrArg Subtype.val h))]
    have hcard : Nat.card {z // g' z = g' x} = Nat.card {z // g z = g x} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)
    rw [hcard, mul_comm _ (p x), mul_assoc, ENNReal.mul_inv_cancel, mul_one]
    · have hsmall : Nonempty {z // g z = g x} := ⟨⟨x, rfl⟩⟩
      exact_mod_cast (Nat.card_pos (α := {z // g z = g x})).ne'
    · exact ENNReal.natCast_ne_top _
  · intro d _ hd
    rw [uniformFiber_apply, ite_eq_right (fun he => hd (Subtype.ext he.symm)), mul_zero]
  · simp

/-- The uniform law on rooted maps with a given realized profile. -/
@[expose] def profilePMF {n K : ℕ} (d : RealizedProfile n K) : PMF (MapsRootedCell n K) :=
  uniformFiber (fun M : MapsRootedCell n K => mapHalfDegrees M.val) d

/-- The Boltzmann law is a mixture of uniform laws on realized degree-profile fibers. -/
theorem boltzmannMapPMF_bind_profilePMF (q : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < mapPartition q n K) :
    ((boltzmannMapPMF q n K h).map realizedProfile).bind profilePMF =
      boltzmannMapPMF q n K h := by
  apply bind_uniformFiber
  intro x y he
  rw [boltzmannMapPMF_apply, boltzmannMapPMF_apply, mapFaceWeight, mapFaceWeight, he]

private theorem eventually_uniform_of_selections {A : ℕ → Type}
    {e f : (j : ℕ) → A j → ℝ} {c : ℝ} (he : ∀ j x, 0 ≤ e j x)
    (h : ∀ (u : ℕ → ℕ) (x : ∀ i, A (u i)), Tendsto u atTop atTop →
      Tendsto (fun i => e (u i) (x i)) atTop (𝓝 0) →
      Tendsto (fun i => f (u i) (x i)) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ j in atTop, ∀ x : A j, e j x ≤ η → |f j x - c| ≤ ε := by
  by_contra! hbad
  have hex (i : ℕ) : ∃ j ≥ i, ∃ x : A j,
      e j x ≤ 1 / ((i : ℝ) + 1) ∧ ε < |f j x - c| := by
    have hh := hbad (1 / ((i : ℝ) + 1)) (by positivity)
    exact frequently_atTop.mp hh i
  choose u hu x hx using hex
  have hu' := tendsto_atTop_mono hu tendsto_id
  have he' : Tendsto (fun i => e (u i) (x i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => he _ _) (fun i => (hx i).1) tendsto_one_div_add_atTop_nhds_zero_nat
  have hf := Metric.tendsto_nhds.1 (h u x hu' he') ε hε
  obtain ⟨i, hi⟩ := hf.exists
  exact (not_lt_of_ge (hx i).2.le) (by rwa [Real.dist_eq] at hi)

private theorem sum_atom_toReal {X : Type} [Fintype X] (p : PMF X) :
    ∑ x, (p x).toReal = 1 := by
  have hh : ∑ x : X, p x = 1 := (tsum_fintype (f := fun x : X => p x)).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), hh, ENNReal.toReal_one]

private theorem sum_bad_toReal {X : Type} [Fintype X] (p : PMF X) (s : Set X) :
    (∑ x with x ∈ s, (p x).toReal) = (p.toOuterMeasure s).toReal := by
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), PMF.toOuterMeasure_apply,
    tsum_fintype, Finset.sum_filter]
  congr 1

/-- Uniformly bounded row test expectations transfer through their finite mixtures
when the controlling error tends to zero in probability and vanishing-error
deterministic selections give the prescribed limit. -/
theorem tendsto_finite_mixture {A : ℕ → Type} [∀ j, Fintype (A j)]
    (p : (j : ℕ) → PMF (A j)) {e f : (j : ℕ) → A j → ℝ} {c C : ℝ}
    (he : ∀ j x, 0 ≤ e j x) (hf : ∀ j x, |f j x - c| ≤ C)
    (hp : RowConvergesInProbability p e 0)
    (h : ∀ (u : ℕ → ℕ) (x : ∀ i, A (u i)), Tendsto u atTop atTop →
      Tendsto (fun i => e (u i) (x i)) atTop (𝓝 0) →
      Tendsto (fun i => f (u i) (x i)) atTop (𝓝 c)) :
    Tendsto (fun j => ∑ x, (p j x).toReal * f j x) atTop (𝓝 c) := by
  classical
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨η, hη, hgood⟩ := eventually_uniform_of_selections he h (half_pos hε)
  let bad (j : ℕ) : Set (A j) := {x | η < e j x}
  have hb : Tendsto (fun j => (p j).toOuterMeasure (bad j)) atTop (𝓝 0) :=
    (hp η hη).congr' (Eventually.of_forall fun j => by
      congr 1
      ext x
      simp [bad, abs_of_nonneg (he j x)])
  have hsmall : Tendsto (fun j => C * ((p j).toOuterMeasure (bad j)).toReal) atTop (𝓝 0) := by
    simpa using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hb |>.const_mul C
  filter_upwards [hgood, hsmall.eventually_lt_const (half_pos hε)] with j hj hbad
  rw [Real.dist_eq]
  have hid : (∑ x, (p j x).toReal * f j x) - c =
      ∑ x, (p j x).toReal * (f j x - c) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_atom_toReal, one_mul]
  rw [hid]
  calc
    |∑ x, (p j x).toReal * (f j x - c)| ≤ ∑ x, (p j x).toReal * |f j x - c| := by
      simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
        (Finset.abs_sum_le_sum_abs (fun x => (p j x).toReal * (f j x - c)) Finset.univ)
    _ ≤ ∑ x, ((p j x).toReal * (ε / 2) +
        if x ∈ bad j then (p j x).toReal * C else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ bad j
      · rw [ite_eq_left hx]
        exact (mul_le_mul_of_nonneg_left (hf j x) ENNReal.toReal_nonneg).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right hx, add_zero]
        exact mul_le_mul_of_nonneg_left (hj x (le_of_not_gt hx)) ENNReal.toReal_nonneg
    _ = ε / 2 + C * ((p j).toOuterMeasure (bad j)).toReal := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_atom_toReal, one_mul, ← Finset.sum_filter,
        ← Finset.sum_mul, sum_bad_toReal, mul_comm C]
    _ < ε := by linarith

/-- The name of a fiber, viewed in the image of its defining statistic. -/
@[expose] def fiberIndex {X Y : Type} (g : X → Y) (x : X) : Set.range g :=
  ⟨g x, x, rfl⟩

/-- A statistic of a finite carrier has a finite image. -/
noncomputable scoped instance mapsTransferFiberIndexFintype {X Y : Type} [Finite X]
    (g : X → Y) : Fintype (Set.range g) :=
  @Fintype.ofFinite _ (Finite.Set.finite_range g)

/-- The law of the measured map obtained from a finite sampling law and a metric scale. -/
@[expose] def scaledSamplingLaw {n K : ℕ} (p : PMF (MapsRootedCell n K))
    (c : ℝ) (hc : 0 < c) : MapLaw :=
  pmfLaw (p.map
    (fun M => MeasuredGHSpace.scale c hc (mapSpace M.val)))

private theorem scaledSamplingLaw_integral {n K : ℕ} (p : PMF (MapsRootedCell n K))
    {c : ℝ} (hc : 0 < c) (f : BoundedContinuousFunction MeasuredGHSpace.{0} ℝ) :
    (∫ x, f x ∂(scaledSamplingLaw p c hc : Measure MeasuredGHSpace.{0})) =
      ∑ M : MapsRootedCell n K,
        (p M).toReal * f (MeasuredGHSpace.scale c hc (mapSpace M.val)) := by
  let mapsTransferMeasurableCell : MeasurableSpace (MapsRootedCell n K) := ⊤
  let mapsTransferMeasurableSingletonCell : MeasurableSingletonClass (MapsRootedCell n K) :=
    ⟨fun _ => trivial⟩
  change (∫ x, f x ∂(p.map
    (fun M => MeasuredGHSpace.scale c hc (mapSpace M.val))).toMeasure) = _
  rw [← PMF.toMeasure_map _ _ measurable_from_top,
    integral_map measurable_from_top.aemeasurable f.continuous.aestronglyMeasurable,
    PMF.integral_eq_sum]
  rfl

/-- The measured map law at a fixed value of a map statistic. -/
@[expose] def scaledFiberLaw {n K : ℕ} {Y : Type} (g : MapsRootedCell n K → Y)
    (d : Set.range g) (c : ℝ) (hc : 0 < c) : MapLaw :=
  scaledSamplingLaw (uniformFiber g d) c hc

/-- On compatible cells the Boltzmann map law scales its finite sampling PMF. -/
theorem boltzmannMapLaw_eq_scaledSamplingLaw (q : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < mapPartition q n K) {c : ℝ} (hc : 0 < c) :
    boltzmannMapLaw q n K c = scaledSamplingLaw (boltzmannMapPMF q n K h) c hc := by
  rw [boltzmannMapLaw, dite_eq_left ⟨h, hc⟩]
  rfl

/-- Bounded continuous tests of a sampling law constant on each fiber average the uniform fiber laws. -/
theorem scaledSamplingLaw_integral_eq_fiber_average {n K : ℕ}
    (μ : PMF (MapsRootedCell n K)) {Y : Type} (g : MapsRootedCell n K → Y)
    (hg : ∀ M N, g M = g N → μ M = μ N) {c : ℝ} (hc : 0 < c)
    (f : BoundedContinuousFunction MeasuredGHSpace.{0} ℝ) :
    (∫ x, f x ∂(scaledSamplingLaw μ c hc : Measure MeasuredGHSpace.{0})) =
      ∑ d : Set.range g, ((μ).map (fiberIndex g) d).toReal *
        (∫ x, f x ∂(scaledFiberLaw g d c hc : Measure MeasuredGHSpace.{0})) := by
  rw [scaledSamplingLaw_integral μ hc f]
  simp_rw [scaledFiberLaw, scaledSamplingLaw_integral _ hc f]
  let p := (μ).map (fiberIndex g)
  let test (M : MapsRootedCell n K) := f (MeasuredGHSpace.scale c hc (mapSpace M.val))
  change (∑ M, (μ M).toReal * test M) =
    ∑ d, (p d).toReal * ∑ M, (uniformFiber g d M).toReal * test M
  have hm (M : MapsRootedCell n K) :
      (μ M).toReal =
        ∑ d, (p d).toReal * (uniformFiber g d M).toReal := by
    have hb : μ = p.bind (uniformFiber g) :=
      (bind_uniformFiber g μ hg).symm
    rw [hb, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun d _ =>
      ENNReal.mul_ne_top (p.apply_ne_top d) ((uniformFiber g d).apply_ne_top M))]
    simp only [ENNReal.toReal_mul]
  simp_rw [hm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Bounded continuous tests of Boltzmann maps are averaged over the profile fiber laws. -/
theorem boltzmann_integral_eq_fiber_average (q : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < mapPartition q n K) {Y : Type} (g : MapsRootedCell n K → Y)
    (hg : ∀ M N, g M = g N → mapHalfDegrees M.val = mapHalfDegrees N.val) {c : ℝ} (hc : 0 < c)
    (f : BoundedContinuousFunction MeasuredGHSpace.{0} ℝ) :
    (∫ x, f x ∂(boltzmannMapLaw q n K c : Measure MeasuredGHSpace.{0})) =
      ∑ d : Set.range g, ((boltzmannMapPMF q n K h).map (fiberIndex g) d).toReal *
        (∫ x, f x ∂(scaledFiberLaw g d c hc : Measure MeasuredGHSpace.{0})) := by
  rw [boltzmannMapLaw_eq_scaledSamplingLaw q n K h hc]
  exact scaledSamplingLaw_integral_eq_fiber_average _ g
    (fun M N he => by
      rw [boltzmannMapPMF_apply, boltzmannMapPMF_apply, mapFaceWeight, mapFaceWeight, hg M N he]) hc f

/-- The measured map law at fixed degree profile. -/
@[expose] def scaledProfileLaw {n K : ℕ} (d : RealizedProfile n K) (c : ℝ) (hc : 0 < c) : MapLaw :=
  pmfLaw ((profilePMF d).map
    (fun M => MeasuredGHSpace.scale c hc (mapSpace M.val)))

/-- Bounded continuous tests of Boltzmann maps are averaged over the profile fiber laws. -/
theorem boltzmann_integral_eq_profile_average (q : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < mapPartition q n K) {c : ℝ} (hc : 0 < c)
    (f : BoundedContinuousFunction MeasuredGHSpace.{0} ℝ) :
    (∫ x, f x ∂(boltzmannMapLaw q n K c : Measure MeasuredGHSpace.{0})) =
      ∑ d : RealizedProfile n K, ((boltzmannMapPMF q n K h).map realizedProfile d).toReal *
        (∫ x, f x ∂(scaledProfileLaw d c hc : Measure MeasuredGHSpace.{0})) :=
  boltzmann_integral_eq_fiber_average q n K h (fun M => mapHalfDegrees M.val)
    (fun _ _ hMN => hMN) hc f

/-- Weak convergence of the finite mixture follows from concentration of the
profile error and weak convergence along every deterministic selection with vanishing error. -/
theorem tendsto_scaledSamplingLaw_of_fiber_selections {B : MapLaw}
    {n K : ℕ → ℕ} (μ : (j : ℕ) → PMF (MapsRootedCell (n j) (K j)))
    {Y : Type} (g : (j : ℕ) → MapsRootedCell (n j) (K j) → Y)
    (hg : ∀ j M N, g j M = g j N → μ j M = μ j N)
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j) (e : (j : ℕ) → Set.range (g j) → ℝ)
    (he : ∀ j d, 0 ≤ e j d)
    (hp : RowConvergesInProbability
      (fun j => (μ j).map (fiberIndex (g j))) e 0)
    (hdet : ∀ (u : ℕ → ℕ) (d : ∀ i, Set.range (g (u i))),
      Tendsto u atTop atTop → Tendsto (fun i => e (u i) (d i)) atTop (𝓝 0) →
      Tendsto (fun i => scaledFiberLaw (g (u i)) (d i) (c (u i)) (hc (u i))) atTop (𝓝 B)) :
    Tendsto (fun j => scaledSamplingLaw (μ j) (c j) (hc j)) atTop (𝓝 B) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [scaledSamplingLaw_integral_eq_fiber_average (μ _) (g _) (hg _) (hc _) f]
  have hb (P : MapLaw) : |∫ x, f x ∂(P : Measure MeasuredGHSpace.{0})| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs, Measure.real] using
      (norm_integral_le_of_norm_le_const
        (μ := (P : Measure MeasuredGHSpace.{0})) (Eventually.of_forall f.norm_coe_le_norm))
  refine tendsto_finite_mixture _ he (C := 2 * ‖f‖) ?_ hp ?_
  · intro j d
    exact (abs_sub _ _).trans (by linarith [hb (scaledFiberLaw (g j) d (c j) (hc j)), hb B])
  · intro u d hu hd
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hdet u d hu hd) f

/-- Weak convergence of the Boltzmann mixture follows from concentration of the
profile error and weak convergence along every deterministic selection with vanishing error. -/
theorem tendsto_boltzmannMapLaw_of_fiber_selections {B : MapLaw}
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : ∀ j, 0 < mapPartition q (n j) (K j))
    {Y : Type} (g : (j : ℕ) → MapsRootedCell (n j) (K j) → Y)
    (hg : ∀ j M N, g j M = g j N → mapHalfDegrees M.val = mapHalfDegrees N.val)
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j) (e : (j : ℕ) → Set.range (g j) → ℝ)
    (he : ∀ j d, 0 ≤ e j d)
    (hp : RowConvergesInProbability
      (fun j => (boltzmannMapPMF q (n j) (K j) (h j)).map (fiberIndex (g j))) e 0)
    (hdet : ∀ (u : ℕ → ℕ) (d : ∀ i, Set.range (g (u i))),
      Tendsto u atTop atTop → Tendsto (fun i => e (u i) (d i)) atTop (𝓝 0) →
      Tendsto (fun i => scaledFiberLaw (g (u i)) (d i) (c (u i)) (hc (u i))) atTop (𝓝 B)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j) (c j)) atTop (𝓝 B) := by
  have ht := tendsto_scaledSamplingLaw_of_fiber_selections
    (fun j => boltzmannMapPMF q (n j) (K j) (h j)) g
    (fun j M N he => by
      rw [boltzmannMapPMF_apply, boltzmannMapPMF_apply, mapFaceWeight, mapFaceWeight, hg j M N he])
    c hc e he hp hdet
  exact ht.congr fun j => (boltzmannMapLaw_eq_scaledSamplingLaw q _ _ (h j) (hc j)).symm

/-- Weak convergence of the Boltzmann mixture follows from concentration of the
profile error and weak convergence along every deterministic selection with vanishing error. -/
theorem tendsto_boltzmannMapLaw_of_profile_selections {B : MapLaw}
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : ∀ j, 0 < mapPartition q (n j) (K j))
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j) (e : (j : ℕ) → RealizedProfile (n j) (K j) → ℝ)
    (he : ∀ j d, 0 ≤ e j d)
    (hp : RowConvergesInProbability
      (fun j => (boltzmannMapPMF q (n j) (K j) (h j)).map realizedProfile) e 0)
    (hdet : ∀ (u : ℕ → ℕ) (d : ∀ i, RealizedProfile (n (u i)) (K (u i))),
      Tendsto u atTop atTop → Tendsto (fun i => e (u i) (d i)) atTop (𝓝 0) →
      Tendsto (fun i => scaledProfileLaw (d i) (c (u i)) (hc (u i))) atTop (𝓝 B)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j) (c j)) atTop (𝓝 B) := by
  exact tendsto_boltzmannMapLaw_of_fiber_selections q n K h
    (fun _ M => mapHalfDegrees M.val) (fun _ _ _ hMN => hMN) c hc e he hp hdet

end
end BiconditionedTreesMaps.MapsTransfer
