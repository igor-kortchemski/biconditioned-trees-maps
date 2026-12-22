module

public import BiconditionedTreesMaps.Proofs.MapsTransferGeometry
public import BiconditionedTreesMaps.Proofs.MapsTransferMixture

/-! The boundary face and the all-face profile of a rooted map. -/

public section

set_option autoImplicit false

open BGW.RandomMaps BGW.MetricMeasure ProbabilityTheory MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace BiconditionedTreesMaps.MapsTransfer

/-- The boundary face contributes its half-perimeter once to the all-face profile.
Deleting it leaves positive half-degrees with the required total and face count. -/
theorem exists_innerProfile {n K : ℕ} (M : MapsRootedCell n K) :
    ∃ (p : ℕ) (inner : Multiset ℕ), 0 < p ∧ (∀ k ∈ inner, 0 < k) ∧
      mapsPerimeter M.val = 2 * p ∧ mapHalfDegrees M.val = p ::ₘ inner ∧
      p + inner.sum = n - 1 ∧ inner.card + 1 = n - K := by
  obtain ⟨R, hR⟩ := Quotient.exists_rep M.val
  change MapsRootedMap.ofRaw R = M.val at hR
  obtain ⟨hpos, hsum⟩ := mapHalfDegrees_spec_ofRaw R
  let f := orbit (facePerm R.rotation) (R.rotation.edge R.rootDart)
  obtain ⟨p, hp, hf⟩ := hpos f
  have hpMem : p ∈ rawHalfDegrees R.rotation := by
    unfold rawHalfDegrees
    apply Multiset.mem_map.mpr
    exact ⟨f, by simp, by omega⟩
  obtain ⟨inner, hinner⟩ := Multiset.exists_cons_of_mem hpMem
  have hprof : mapHalfDegrees M.val = p ::ₘ inner := by
    rw [← hR, mapHalfDegrees_ofRaw]
    exact hinner
  have hall (k : ℕ) (hk : k ∈ inner) : 0 < k := by
    have hk' : k ∈ rawHalfDegrees R.rotation :=
      hinner.symm ▸ Multiset.mem_cons_of_mem hk
    unfold rawHalfDegrees at hk'
    obtain ⟨g, _, rfl⟩ := Multiset.mem_map.mp hk'
    obtain ⟨l, hl, hg⟩ := hpos g
    omega
  have hc := mapHalfDegrees_card M
  rw [hprof, Multiset.card_cons] at hc
  refine ⟨p, inner, hp, hall, ?_, hprof, ?_, hc⟩
  · rw [← hR]
    exact hf
  · simpa only [hR, hprof, Multiset.sum_cons] using hsum

/-- A realized profile and its root half-perimeter determine the exact boundary fiber. -/
def rootedProfileFiberEquiv {n K p : ℕ} {inner : Multiset ℕ}
    (hn : n = 1 + p + inner.sum) (hK : K = p + inner.sum - inner.card) :
    {M : MapsRootedCell n K //
      mapsPerimeter M.val = 2 * p ∧ mapHalfDegrees M.val = p ::ₘ inner} ≃
      BoundaryMapFiber p inner := by
  subst n
  subst K
  exact Equiv.refl _

/-- The two size parameters of a rooted map are recovered from its boundary profile. -/
theorem sizes_eq_of_rootedProfile {n K p : ℕ} {inner : Multiset ℕ}
    (M : MapsRootedCell n K)
    (hs : p + inner.sum = n - 1) (hc : inner.card + 1 = n - K) :
    n = 1 + p + inner.sum ∧ K = p + inner.sum - inner.card := by
  obtain ⟨R, _⟩ := Quotient.exists_rep M.val
  have hR := R.rootDart.isLt
  constructor <;> omega

/-- The boundary face contributes its factorial moment additively. -/
theorem boundary_profileMoment {m : ℕ} (a : BoundaryRow m) :
    profileMoment (a.perimeterHalf ::ₘ a.inner) =
      (a.perimeterHalf : ℝ) * ((a.perimeterHalf : ℝ) - 1) + a.sigma ^ 2 := by
  have hσ := a.sigma_pos
  unfold BoundaryRow.sigma at hσ
  have h := Real.sq_sqrt (Real.sqrt_pos.mp hσ).le
  simp only [profileMoment, Multiset.map_cons, Multiset.sum_cons, BoundaryRow.sigma, h]

/-- On deterministic good profiles the inner factorial moment has the same asymptotic
scale as the all-face factorial moment. -/
theorem tendsto_boundarySigma_div {m : ℕ → ℕ} (a : (j : ℕ) → BoundaryRow (m j))
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) (hwInf : Tendsto w atTop atTop)
    (hMoment : Tendsto (fun j => profileMoment ((a j).perimeterHalf ::ₘ (a j).inner) / w j)
      atTop (𝓝 1))
    (hPerimeter : Tendsto (fun j => (a j).perimeterHalf / Real.sqrt (w j)) atTop (𝓝 0)) :
    Tendsto (fun j => (a j).sigma / Real.sqrt (w j)) atTop (𝓝 1) := by
  have hInv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hwInf)
  have hBoundary : Tendsto (fun j =>
      ((a j).perimeterHalf : ℝ) * ((a j).perimeterHalf - 1) / w j) atTop (𝓝 0) := by
    have ht := (hPerimeter.pow 2).sub (hPerimeter.mul hInv)
    norm_num only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at ht
    refine ht.congr fun j => ?_
    have hh := Real.sq_sqrt (hw j).le
    have hpos := Real.sqrt_pos.2 (hw j)
    dsimp only [Function.comp_apply]
    calc
      _ = ((a j).perimeterHalf : ℝ) * ((a j).perimeterHalf - 1) /
          (Real.sqrt (w j)) ^ 2 := by field_simp
      _ = _ := by rw [hh]
  have hInner := hMoment.sub hBoundary
  have hSq : Tendsto (fun j => (a j).sigma ^ 2 / w j) atTop (𝓝 1) := by
    rw [sub_zero] at hInner
    refine hInner.congr fun j => ?_
    rw [boundary_profileMoment, add_div, add_sub_cancel_left]
  have ht := (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp hSq
  rw [Real.sqrt_one] at ht
  refine ht.congr fun j => ?_
  rw [Function.comp_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (a j).sigma_pos.le]

/-- The Brownian distance multiplier is the prescribed-boundary multiplier with the
inner square-root moment replaced by the reference square-root scale. -/
theorem brownianScale_eq_sqrt {w : ℝ} (hw : 0 < w) :
    (4 * w / 9) ^ (-(1 : ℝ) / 4) = Real.sqrt (3 / (2 * Real.sqrt w)) := by
  have hp : (0 : ℝ) < 4 * w / 9 := by positivity
  have hsw := Real.sqrt_pos.2 hw
  have hs : Real.sqrt (4 * w / 9) = 2 * Real.sqrt w / 3 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
    have h9 : Real.sqrt 9 = 3 := by
      simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)
    rw [h4, h9]
  have hleft : ((4 * w / 9) ^ (-(1 : ℝ) / 4)) ^ (2 : ℕ) =
      (Real.sqrt (4 * w / 9))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    rw [show -(1 : ℝ) / 4 * (↑(2 : ℕ) : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  have hright := Real.sq_sqrt (show 0 ≤ 3 / (2 * Real.sqrt w) by positivity)
  have he : ((4 * w / 9) ^ (-(1 : ℝ) / 4)) ^ (2 : ℕ) =
      (Real.sqrt (3 / (2 * Real.sqrt w))) ^ (2 : ℕ) := by
    rw [hleft, hs, hright]
    field_simp
  have hpos : 0 < (4 * w / 9) ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hp _
  nlinarith [Real.sqrt_nonneg (3 / (2 * Real.sqrt w))]

/-- Record the root perimeter jointly with the multiset of all face half-degrees. -/
@[expose] noncomputable def rootedProfile {n K : ℕ} (M : MapsRootedCell n K) : ℕ × Multiset ℕ :=
  (mapsPerimeter M.val, mapHalfDegrees M.val)

private theorem uniformPMF_map_equiv {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (e : X ≃ Y) :
    (uniformPMF : PMF X).map e = (uniformPMF : PMF Y) := by
  unfold uniformPMF BGW.Probability.weightedFinitePMFNNReal
  exact (BGW.Probability.map_weightedFinitePMF e (fun _ => 1) (fun _ => 1) (fun _ => rfl) _ _ _ _).2

/-- Each joint perimeter-profile fiber gives the corresponding prescribed-boundary law. -/
theorem scaledRootedProfileLaw_eq_boundaryLaw {n K m : ℕ}
    (d : Set.range (@rootedProfile n K)) (a : BoundaryRow m)
    (hd : d.val = (2 * a.perimeterHalf, a.perimeterHalf ::ₘ a.inner))
    (hn : n = 1 + a.perimeterHalf + a.inner.sum)
    (hK : K = a.perimeterHalf + a.inner.sum - a.inner.card)
    (c : ℝ) (hc : 0 < c) :
    scaledFiberLaw rootedProfile d c hc = a.boundaryLaw c hc := by
  classical
  subst n
  subst K
  let g := @rootedProfile (1 + a.perimeterHalf + a.inner.sum) (a.perimeterHalf + a.inner.sum - a.inner.card)
  let e : {M // g M = d.val} ≃ BoundaryMapFiber a.perimeterHalf a.inner :=
    Equiv.subtypeEquivRight fun M => by rw [hd]; simp [g, rootedProfile]
  let _ := a.fiberFinite
  let _ := a.realized
  let _ : Fintype (BoundaryMapFiber a.perimeterHalf a.inner) := Fintype.ofFinite _
  let _ : Nonempty {M // g M = d.val} :=
    Nonempty.map e.symm a.realized
  let _ : Fintype {M // g M = d.val} := Fintype.ofFinite _
  unfold scaledFiberLaw scaledSamplingLaw uniformFiber BoundaryRow.boundaryLaw
  congr 1
  rw [← uniformPMF_map_equiv e, PMF.map_comp, PMF.map_comp]
  rfl

/-- Consecutive positive rescalings multiply their factors on unrooted measured spaces. -/
theorem scale_mul (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (X : MeasuredGHSpace.{0}) :
    MeasuredGHSpace.scale c hc (MeasuredGHSpace.scale d hd X) =
      MeasuredGHSpace.scale (c * d) (mul_pos hc hd) X := by
  induction X using Quotient.inductionOn with
  | _ X =>
    apply Quotient.sound
    let a : Set.Ioi (0 : ℝ) := ⟨c, hc⟩
    let b : Set.Ioi (0 : ℝ) := ⟨d, hd⟩
    let ab : Set.Ioi (0 : ℝ) := ⟨c * d, mul_pos hc hd⟩
    let e : ScaledMetric a (ScaledMetric b X) ≃ᵢ ScaledMetric ab X :=
      { toEquiv := (ScaledMetric.equiv a (ScaledMetric b X)).symm.trans
          ((ScaledMetric.equiv b X).symm.trans (ScaledMetric.equiv ab X))
        isometry_toFun := by
          apply Isometry.of_dist_eq
          intro x y
          change (c * d) * dist
            (ScaledMetric.ofScaled b (ScaledMetric.ofScaled a x))
            (ScaledMetric.ofScaled b (ScaledMetric.ofScaled a y)) =
            c * (d * dist
              (ScaledMetric.ofScaled b (ScaledMetric.ofScaled a x))
              (ScaledMetric.ofScaled b (ScaledMetric.ofScaled a y)))
          exact mul_assoc _ _ _ }
    refine ⟨e, ?_⟩
    change (((X.law : Measure X).map (ScaledMetric.toScaled b)).map
      (ScaledMetric.toScaled a)).map (ScaledMetric.toScaled ab ∘
        (ScaledMetric.ofScaled b ∘ ScaledMetric.ofScaled a)) = _
    rw [← Measure.map_map (ScaledMetric.measurable_toScaled ab)
      ((ScaledMetric.measurable_ofScaled b).comp (ScaledMetric.measurable_ofScaled a)),
      ← Measure.map_map (ScaledMetric.measurable_ofScaled b)
        (ScaledMetric.measurable_ofScaled a), ScaledMetric.map_ofScaled_map_toScaled,
      ScaledMetric.map_ofScaled_map_toScaled]
    rfl

/-- Rescaling a prescribed-boundary law multiplies its distance multiplier. -/
theorem boundaryLaw_map_scale {m : ℕ} (a : BoundaryRow m) (c d : ℝ)
    (hc : 0 < c) (hd : 0 < d) :
    (a.boundaryLaw d hd).map (MeasuredGHSpace.scale c hc) =
      a.boundaryLaw (c * d) (mul_pos hc hd) := by
  classical
  unfold BoundaryRow.boundaryLaw
  apply Subtype.ext
  change Measure.map (MeasuredGHSpace.scale c hc) (PMF.toMeasure _) = PMF.toMeasure _
  rw [PMF.toMeasure_map _ _ (MeasuredGHSpace.measurable_scale c hc), PMF.map_comp]
  congr 2
  funext M
  exact scale_mul c d hc hd _

private theorem boundaryLaw_congr_scale {m : ℕ} (a : BoundaryRow m)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c = d) :
    a.boundaryLaw c hc = a.boundaryLaw d hd := by
  subst d
  rfl

/-- The Brownian boundary limit at the reference factorial-moment scale. -/
theorem sphere_boundary_referenceScale {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {m : ℕ → ℕ} (a : (j : ℕ) → BoundaryRow (m j + 1)) (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun j => (a j).verticesSubOne) atTop atTop)
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hs : Tendsto (fun j => (a j).sigma / Real.sqrt (w j)) atTop (𝓝 1))
    (hp : Tendsto (fun j => (a j).perimeterHalf / Real.sqrt (w j)) atTop (𝓝 0))
    (hd : Tendsto (fun j => (a j).delta / Real.sqrt (w j)) atTop (𝓝 0)) :
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (3 / (2 * Real.sqrt (w j))))
      (by have := Real.sqrt_pos.2 (hw j); positivity)) atTop (𝓝 B) := by
  have hp' : Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop (𝓝 0) := by
    have hh := hp.div hs one_ne_zero
    rw [zero_div] at hh
    refine hh.congr fun j => ?_
    simp only [Pi.div_apply]
    field_simp [Real.sqrt_ne_zero'.2 (hw j), (a j).sigma_pos.ne']
  have hd' : Tendsto (fun j => (a j).delta / (a j).sigma) atTop (𝓝 0) := by
    have hh := hd.div hs one_ne_zero
    rw [zero_div] at hh
    refine hh.congr fun j => ?_
    simp only [Pi.div_apply]
    field_simp [Real.sqrt_ne_zero'.2 (hw j), (a j).sigma_pos.ne']
  let r (j : ℕ) : Set.Ioi (0 : ℝ) :=
    ⟨Real.sqrt ((a j).sigma / Real.sqrt (w j)),
      Real.sqrt_pos.2 (div_pos (a j).sigma_pos (Real.sqrt_pos.2 (hw j)))⟩
  have hr : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 1) := by
    change Tendsto (fun j => Real.sqrt ((a j).sigma / Real.sqrt (w j))) atTop (𝓝 1)
    simpa only [Real.sqrt_one, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have ht := tendsto_scale_laws (sphere_boundary hIP a hm hg hp' hd') r hr
  refine ht.congr fun j => ?_
  refine (boundaryLaw_map_scale (a j) _ _ _ _).trans ?_
  have hsc : (r j : ℝ) * Real.sqrt (3 / (2 * (a j).sigma)) =
      Real.sqrt (3 / (2 * Real.sqrt (w j))) := by
    have hpσ := (a j).sigma_pos
    have hpw := Real.sqrt_pos.2 (hw j)
    dsimp [r]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  apply boundaryLaw_congr_scale
  exact hsc

end BiconditionedTreesMaps.MapsTransfer
