module

public import BiconditionedTreesMaps.Proofs.MapsStableSkewBridge
public import BiconditionedTreesMaps.Proofs.MapsStableSkewDegree
public import BiconditionedTreesMaps.Proofs.MapsStableSkewDiameter
import BGW.RandomMaps.MapComputation

/-! Conditional bridge events under the independent signed mobile law. -/

public section

set_option autoImplicit false

open BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps BGW.Probability ProbabilityTheory MeasureTheory Set
open scoped ENNReal NNReal BigOperators MobileShapeCell ShapeBridgeSignCell LabelBridge

namespace BiconditionedTreesMaps.MapsStable

open MapsTransfer

/-- A uniform conditional lower bound over a set of shapes gives an unconditional
lower bound weighted by the shape probability. -/
theorem conditional_finite_mass_lower {A : Type*} {B : A → Type*} [∀ a, Finite (B a)]
    (μ : PMF A) (ν : PMF (Sigma B))
    (hatom : ∀ a b, ν ⟨a, b⟩ = μ a * (Nat.card (B a) : ℝ≥0∞)⁻¹)
    (G : Set A) (T : Set (Sigma B)) (p : ℝ≥0∞)
    (h : ∀ a ∈ G, p ≤ (Nat.card {b : B a // ⟨a, b⟩ ∈ T} : ℝ≥0∞) *
      (Nat.card (B a) : ℝ≥0∞)⁻¹) :
    p * μ.toOuterMeasure G ≤ ν.toOuterMeasure T := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left,
    ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : a ∈ G
  · rw [indicator_of_mem ha, mul_comm p]
    let C : Set (B a) := {b | ⟨a, b⟩ ∈ T}
    have he (b : B a) : T.indicator ν ⟨a, b⟩ = C.indicator (fun b => ν ⟨a, b⟩) b := by
      by_cases hb : ⟨a, b⟩ ∈ T
      · rw [indicator_of_mem hb, indicator_of_mem (show b ∈ C from hb)]
      · rw [indicator_of_notMem hb, indicator_of_notMem (show b ∉ C from hb)]
    simp_rw [he]
    rw [← tsum_subtype]
    let mapsStableGoodFintype := Fintype.ofFinite C
    simp_rw [hatom]
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_left_comm]
    exact mul_le_mul_right (h a ha) _
  · rw [indicator_of_notMem ha, mul_zero]
    exact zero_le

private theorem signed_coordinate_fraction {I : Type*} [DecidableEq I]
    {B : I → Type*} [∀ i, Finite (B i)] [∀ i, Nonempty (B i)] [Finite I]
    (i : I) (P : B i → Prop) {p : ℝ} (hp : 0 ≤ p)
    (h : p * (Nat.card (B i) : ℝ) ≤ (Nat.card {b : B i // P b} : ℝ)) :
    ENNReal.ofReal p ≤
      (Nat.card {z : ((j : I) → B j) × Bool // P (z.1 i)} : ℝ≥0∞) *
      (Nat.card (((j : I) → B j) × Bool) : ℝ≥0∞)⁻¹ := by
  let V := (j : I) → B j
  let U := {b : V // P (b i)}
  have he : Nat.card {z : V × Bool // P (z.1 i)} = Nat.card U * 2 := by
    let e : {z : V × Bool // P (z.1 i)} ≃ U × Bool :=
      { toFun := fun z => (⟨z.val.1, z.property⟩, z.val.2)
        invFun := fun z => ⟨(z.1.val, z.2), z.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hcard : (Nat.card U : ℝ) * (Nat.card (B i) : ℝ) =
      (Nat.card V : ℝ) * (Nat.card {b : B i // P b} : ℝ) := by
    exact_mod_cast card_pi_coordinate i P
  have hb : (0 : ℝ) < Nat.card (B i) := by exact_mod_cast Nat.card_pos (α := B i)
  have hc : p * (Nat.card V : ℝ) ≤ (Nat.card U : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hb).mp
    rw [hcard, mul_right_comm p]
    simpa only [mul_comm (p * (Nat.card (B i) : ℝ))] using
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Nat.card V))
  have hz : (Nat.card (V × Bool) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := V × Bool)).ne'
  apply (ENNReal.le_div_iff_mul_le (Or.inl hz) (Or.inl (ENNReal.natCast_ne_top _))).mpr
  rw [← ENNReal.ofReal_natCast (Nat.card (V × Bool)), ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  rw [he, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  push_cast
  linarith

private def degreeMaximum (t : PlaneTree) : ℕ :=
  ((t.degrees : Multiset ℕ).filter (0 < ·)).sup

private theorem exists_internal_of_degreeMaximum_pos (t : PlaneTree)
    (ht : 0 < degreeMaximum t) : ∃ u : InternalVertex t, outdegree u.val = degreeMaximum t := by
  have hsup (d : Multiset ℕ) : d.sup = 0 ∨ d.sup ∈ d := by
    induction d using Multiset.induction with
    | empty => exact Or.inl rfl
    | cons k d ih =>
      rw [Multiset.sup_cons]
      rcases le_total k d.sup with h | h
      · rw [sup_eq_right.mpr h]
        exact ih.imp_right Multiset.mem_cons_of_mem
      · rw [sup_eq_left.mpr h]
        exact Or.inr (Multiset.mem_cons_self _ _)
  have hm := (hsup ((t.degrees : Multiset ℕ).filter (0 < ·))).resolve_left ht.ne'
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp (Multiset.mem_filter.mp hm).1)
  let j : Fin t.size := ⟨i, by simpa only [length_degrees] using hi⟩
  have hd := BGW.Looptrees.childCount_dfsEquiv t j
  rw [BGW.Looptrees.childCount, fringe_subtree] at hd
  have hd' : outdegree (t.dfsEquiv j) = degreeMaximum t := by
    rw [outdegree_eq_rootDegree]
    exact hd.trans he
  exact ⟨⟨t.dfsEquiv j, hd'.symm ▸ ht⟩, hd'⟩

/-- A row-level diameter estimate from the large-face event. The exponential
factor comes from reflection in the selected large face's local bridge. -/
theorem boltzmann_diameter_tail_of_large_face {n K : ℕ}
    (q : ℕ → ℝ≥0) (hn : 2 ≤ n) (hZ : 0 < mapPartition q n K)
    {d h : ℕ} (hd : 2 ≤ d) (hh : 0 < h) (hdh : 2 * h ≤ d - 1)
    {A : ℝ} (hA : (h : ℝ) * ((h : ℝ) + 1) ≤ A * ((d - 1 : ℕ) : ℝ)) :
    ENNReal.ofReal (Real.exp (-(4 * A))) *
      (boltzmannMapPMF q n K hZ).toOuterMeasure {M | d ≤ (mapHalfDegrees M.val).sup} ≤
      (boltzmannMapPMF q n K hZ).toOuterMeasure {M | (h : ℝ) ≤ mapDiameter (mapSpace M.val)} := by
  classical
  let hS := boltzmann_shapeWeight_pos q hn hZ
  let μ := weightedFinitePMFNNReal
    (fun s : MobileShapeCell n K => (s.val.weight (fun k => (mobileTheta q k : ℝ≥0∞))).toNNReal) hS
  let P := shapeBridgeSignLaw q hS
  let decode (x : OrientedLabelledMobileCell n K) : ShapeBridgeSignCell n K :=
    ⟨⟨x.1.val.tree, x.1.property⟩, labelBridgeAt x.1.val, x.2⟩
  let G : Set (MobileShapeCell n K) := {s | d ≤ degreeMaximum s.val}
  let T : Set (ShapeBridgeSignCell n K) :=
    {z | ∃ u : InternalVertex z.1.val, ∃ i, (z.2.1 u).value i ≤ -(h : ℤ)}
  let F (x : OrientedLabelledMobileCell n K) :=
    (mapsRootedEquivBGW _).symm (forgetPoint (bdgjsMap hn x.1 x.2).val)
  have hcond := conditional_finite_mass_lower μ (P.map decode) (G := G) (T := T)
    (p := ENNReal.ofReal (Real.exp (-(4 * A)))) (by
      intro s z
      have hh := shapeBridgeSignLaw_map_localBridges_apply q hS ⟨s, z⟩
      change ((P.map decode) ⟨s, z⟩) = _ at hh
      rw [hh, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
        Nat.cast_mul, Nat.cast_ofNat,
        ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by simp)), mul_assoc])
  have hs : ∀ s ∈ G, ENNReal.ofReal (Real.exp (-(4 * A))) ≤
      (Nat.card {z : BridgeChoices s.val × Bool // (⟨s, z⟩ : ShapeBridgeSignCell n K) ∈ T} :
        ℝ≥0∞) * (Nat.card (BridgeChoices s.val × Bool) : ℝ≥0∞)⁻¹ := by
    intro s hsg
    have hdeg : d ≤ degreeMaximum s.val := hsg
    obtain ⟨u, hu⟩ := exists_internal_of_degreeMaximum_pos s.val (by omega)
    let k := outdegree u.val - 1
    have hk : 0 < k := by dsimp [k]; omega
    have hku : k + 1 = outdegree u.val := by dsimp [k]; omega
    let B (i : InternalVertex s.val) := LabelBridge (outdegree i.val)
    let mapsStableLocalFinite (i : InternalVertex s.val) : Finite (B i) := inferInstanceAs (Finite (LabelBridge (outdegree i.val)))
    let mapsStableLocalNonempty (i : InternalVertex s.val) : Nonempty (B i) := ⟨LabelBridge.zero _⟩
    let good (b : B u) := ∃ i, b.value i ≤ -(h : ℤ)
    have hcounts : Real.exp (-(4 * A)) * (Nat.card (B u) : ℝ) ≤
        (Nat.card {b : B u // good b} : ℝ) := by
      have hdk : d - 1 ≤ k := by dsimp [k]; omega
      have hA' : (h : ℝ) * ((h : ℝ) + 1) ≤ A * k := by
        have hAnon : 0 ≤ A := by
          have hd' : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
          by_contra! hneg
          exact (not_lt_of_ge ((by positivity : 0 ≤ (h : ℝ) * ((h : ℝ) + 1)).trans hA))
            (mul_neg_of_neg_of_pos hneg hd')
        exact hA.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hdk) hAnon)
      have hh' := exp_mul_card_le_card_labelBridge_min k h hk (hdh.trans hdk) hA'
      rw [hku] at hh'
      exact hh'
    have hselected := signed_coordinate_fraction (B := B) u good (Real.exp_nonneg _) hcounts
    refine hselected.trans (mul_le_mul_left ?_ _)
    exact_mod_cast Nat.card_le_card_of_injective
      (fun z : {z : BridgeChoices s.val × Bool // good (z.1 u)} =>
        (⟨z.val, ⟨u, z.property⟩⟩ :
          {z : BridgeChoices s.val × Bool // (⟨s, z⟩ : ShapeBridgeSignCell n K) ∈ T}))
      (fun a b hab => Subtype.ext (congrArg (fun z => z.val) hab))
  specialize hcond hs
  rw [PMF.toOuterMeasure_map_apply] at hcond
  have hmass : (boltzmannMapPMF q n K hZ).toOuterMeasure {M | d ≤ (mapHalfDegrees M.val).sup} =
      μ.toOuterMeasure G := by
    let J : Set ℕ := Ici d
    have h := congrArg (fun p : PMF ℕ => p.toOuterMeasure J)
      (boltzmann_map_eq_shapeBridgeSign q hn hZ (fun M => (mapHalfDegrees M).sup))
    simp only [PMF.toOuterMeasure_map_apply] at h
    let V : Set PlaneTree := {t | d ≤ degreeMaximum t}
    have htree := congrArg (fun p : PMF PlaneTree => p.toOuterMeasure V)
      (shapeBridgeSignLaw_map_tree q hS)
    simp only [PMF.toOuterMeasure_map_apply] at htree
    refine h.trans ((congrArg P.toOuterMeasure ?_).trans htree)
    ext x
    change d ≤ (mapHalfDegrees (F x)).sup ↔ d ≤ degreeMaximum x.1.val.tree
    dsimp only [F]
    rw [profile_bdgjsMap]
    rfl
  rw [hmass]
  refine hcond.trans ?_
  let J : Set ℝ := Ici (h : ℝ)
  have hmap := congrArg (fun p : PMF ℝ => p.toOuterMeasure J)
    (boltzmann_map_eq_shapeBridgeSign q hn hZ (mapDiameter ∘ mapSpace))
  simp only [PMF.toOuterMeasure_map_apply, Function.comp_apply] at hmap
  change _ ≤ (boltzmannMapPMF q n K hZ).toOuterMeasure _
  rw [show {M : MapsRootedCell n K | (h : ℝ) ≤ mapDiameter (mapSpace M.val)} =
    (fun M : MapsRootedCell n K => mapDiameter (mapSpace M.val)) ⁻¹' J from rfl, hmap]
  apply measure_mono
  intro x hx
  obtain ⟨u, i, hi⟩ := (show decode x ∈ T from hx)
  cases i using Fin.cases with
  | zero =>
    change (labelBridgeAt x.1.val u).value 0 ≤ -(h : ℤ) at hi
    rw [(labelBridgeAt x.1.val u).start] at hi
    omega
  | succ i =>
    have hb := abs_labelBridgeAt_le_mapDiameter hn x.1 x.2 u i
    change (labelBridgeAt x.1.val u).value i.succ ≤ -(h : ℤ) at hi
    have hi' : ((labelBridgeAt x.1.val u).value i.succ : ℝ) ≤ -(h : ℝ) := by exact_mod_cast hi
    exact (by linarith [neg_le_abs ((labelBridgeAt x.1.val u).value i.succ : ℝ)] :
      (h : ℝ) ≤ |((labelBridgeAt x.1.val u).value i.succ : ℝ)|).trans hb

end BiconditionedTreesMaps.MapsStable
