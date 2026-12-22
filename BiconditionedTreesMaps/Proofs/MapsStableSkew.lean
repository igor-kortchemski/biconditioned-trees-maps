module

public import BiconditionedTreesMaps.Proofs.MapsStableSkewMixture
public import BiconditionedTreesMaps.Proofs.MapsStableSkewJumps
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Compact containment for scaled samples of rooted maps. -/

public section

set_option autoImplicit false

open BGW.MetricMeasure BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.MapsStable

open MapsTransfer LukaBoundary

private theorem boundaryLaw_eq_of_scale_eq {m : ℕ} (a : BoundaryRow m)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c = d) :
    a.boundaryLaw c hc = a.boundaryLaw d hd := by
  subst d
  rfl

/-- Uniform compact containment of the rescaling factors on high-probability
rooted profiles transfers prescribed-degree tightness to sampled maps. -/
theorem tight_of_samplingBoundaryProfiles {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {n K : ℕ → ℕ} (p : (j : ℕ) → PMF (MapsRootedCell (n j) (K j)))
    (hp : ∀ j M N, rootedProfile M = rootedProfile N → p j M = p j N)
    (hK : Tendsto K atTop atTop) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃
      (good : (j : ℕ) → Set (Set.range (@rootedProfile (n j) (K j))))
      (a : (j : ℕ) → good j → BoundaryRow (m j + 1)) (l u : ℝ),
      0 < l ∧
      (∀ j d, d.val.val = (2 * (a j d).perimeterHalf,
        (a j d).perimeterHalf ::ₘ (a j d).inner)) ∧
      (∀ j d, n j = 1 + (a j d).perimeterHalf + (a j d).inner.sum) ∧
      (∀ j d, K j = (a j d).verticesSubOne) ∧
      (∀ j d, c j * Real.sqrt ((a j d).sigma + (a j d).perimeterHalf) ∈ Icc l u) ∧
      (∀ᶠ j in atTop, (p j).toOuterMeasure ((fiberIndex rootedProfile) ⁻¹' (good j)ᶜ) ≤ ε)) :
    IsTightMeasureSet (Set.range fun j => (scaledSamplingLaw (p j) (c j) (hc j) :
      Measure MeasuredGHSpace.{0})) := by
  let A (j : ℕ) := Set.range (@rootedProfile (n j) (K j))
  let p' (j : ℕ) := (p j).map (fiberIndex rootedProfile)
  let F (j : ℕ) (M : MapsRootedCell (n j) (K j)) :=
    MeasuredGHSpace.scale (c j) (hc j) (mapSpace M.val)
  let ν (j : ℕ) (d : A j) := (uniformFiber rootedProfile d).map (F j)
  let mapsStableProfileFinite (j : ℕ) : Finite (A j) :=
    Finite.Set.finite_range _
  have he (j : ℕ) : (p' j).bind (ν j) = (p j).map (F j) := by
    change (p' j).bind (fun d => (uniformFiber rootedProfile d).map (F j)) = _
    rw [← PMF.map_bind]
    exact congrArg (PMF.map (F j)) (bind_uniformFiber rootedProfile (p j) (hp j))
  suffices ht : IsTightMeasureSet (Set.range fun j => ((p' j).bind (ν j)).toMeasure) by
    change IsTightMeasureSet (Set.range fun j => ((p j).map (F j)).toMeasure)
    simpa only [he] using ht
  apply tight_of_boundary_mixture hIP p' ν hm hK
  intro ε hε
  obtain ⟨G, a, l, u, hl, hprof, hn, hsize, hscale, hbad⟩ := h ε hε
  let s (j : ℕ) (d : G j) := Real.sqrt ((a j d).sigma + (a j d).perimeterHalf)
  have hs (j : ℕ) (d : G j) : 0 < s j d :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (a j d).sigma_pos (Nat.cast_nonneg _))
  let f (j : ℕ) (d : G j) : Ioi (0 : ℝ) := ⟨c j * s j d, mul_pos (hc j) (hs j d)⟩
  let C := (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Icc l u
  have hC : IsCompact C := by
    apply Subtype.isCompact_iff.mpr
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr]
    · exact isCompact_Icc
    · exact fun _ hx => hl.trans_le hx.1
  refine ⟨G, a, f, C, hC, hscale, fun j d => (hsize j d).le, ?_, ?_⟩
  · intro j d
    change scaledFiberLaw rootedProfile d.val (c j) (hc j) = _
    rw [scaledRootedProfileLaw_eq_boundaryLaw d.val (a j d) (hprof j d)
      (hn j d) (by exact (hsize j d).trans (by rw [BoundaryRow.verticesSubOne, (a j d).inner_card]))]
    have hfactor : 0 < (f j d).val := (f j d).property
    change (a j d).boundaryLaw _ _ =
      ((a j d).boundaryLaw (s j d)⁻¹ (inv_pos.mpr (hs j d))).map
        (MeasuredGHSpace.scale (f j d).val hfactor)
    rw [boundaryLaw_map_scale _ _ _ hfactor (inv_pos.mpr (hs j d))]
    have hmul : (f j d).val * (s j d)⁻¹ = c j := by
      change c j * s j d * (s j d)⁻¹ = c j
      rw [mul_assoc, mul_inv_cancel₀ (hs j d).ne', mul_one]
    exact boundaryLaw_eq_of_scale_eq (a j d) (hc j) _ hmul.symm
  · refine hbad.mono fun j hj => ?_
    change ((p j).map (fiberIndex rootedProfile)).toOuterMeasure (G j)ᶜ ≤ ε
    rwa [PMF.toOuterMeasure_map_apply]

/-- Bounds on the normalized all-face moment place the relative boundary
rescaling in an explicit compact positive interval. -/
theorem boundary_scale_mem_interval {m : ℕ} (a : BoundaryRow m)
    {r l u : ℝ} (hr : 1 ≤ r) (hl : 0 < l)
    (h : profileMoment (a.perimeterHalf ::ₘ a.inner) / r ^ 2 ∈ Icc l u) :
    (Real.sqrt r)⁻¹ * Real.sqrt (a.sigma + a.perimeterHalf) ∈
      Icc (Real.sqrt (Real.sqrt l)) (Real.sqrt (2 * Real.sqrt u + 1)) := by
  let p : ℝ := a.perimeterHalf
  let w := profileMoment (a.perimeterHalf ::ₘ a.inner)
  have he : w = p * (p - 1) + a.sigma ^ 2 := boundary_profileMoment a
  have hp : 1 ≤ p := by
    change (1 : ℝ) ≤ (a.perimeterHalf : ℝ)
    exact_mod_cast (show 1 ≤ a.perimeterHalf from a.perimeter_pos)
  have hσ := a.sigma_pos
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hlo : l * r ^ 2 ≤ w := (le_div_iff₀ (pow_pos hr' _)).mp h.1
  have hhi : w ≤ u * r ^ 2 := (div_le_iff₀ (pow_pos hr' _)).mp h.2
  have hu : 0 ≤ u := hl.le.trans (h.1.trans h.2)
  have hrl : Real.sqrt l * r ≤ a.sigma + p := by
    have hsq := Real.sq_sqrt hl.le
    have h₁ : (Real.sqrt l * r) ^ 2 ≤ w := by nlinarith
    have h₂ : w ≤ (a.sigma + p) ^ 2 := by
      rw [he]
      nlinarith [mul_nonneg hσ.le (show 0 ≤ p by linarith)]
    exact le_of_sq_le_sq (h₁.trans h₂) (by linarith)
  have hru : a.sigma + p ≤ (2 * Real.sqrt u + 1) * r := by
    have hsq := Real.sq_sqrt hu
    have hb : w ≤ (Real.sqrt u * r) ^ 2 := by nlinarith
    have hpp : 0 ≤ p - 1 := sub_nonneg.mpr hp
    have h₁ : a.sigma ^ 2 ≤ w := by rw [he]; nlinarith [mul_nonneg (by linarith : 0 ≤ p) hpp]
    have h₂ : (p - 1) ^ 2 ≤ w := by rw [he]; nlinarith
    have h₃ := le_of_sq_le_sq (h₁.trans hb) (mul_nonneg (Real.sqrt_nonneg u) hr'.le)
    have h₄ := le_of_sq_le_sq (h₂.trans hb) (mul_nonneg (Real.sqrt_nonneg u) hr'.le)
    nlinarith
  have hn : 0 ≤ a.sigma + p := by linarith
  change _ ∈ Icc _ _
  rw [← div_eq_inv_mul, ← Real.sqrt_div hn]
  exact ⟨Real.sqrt_le_sqrt ((le_div_iff₀ hr').mpr hrl),
    Real.sqrt_le_sqrt ((div_le_iff₀ hr').mpr hru)⟩

/-- A realized profile with moment below the single-face value has a
prescribed-boundary representation with a nondigon inner face. -/
theorem exists_boundaryRow_of_profileMoment_lt {n K : ℕ}
    (d : Set.range (@rootedProfile n K)) (hfaces : 2 ≤ n - K)
    (hsmall : profileMoment d.val.2 < (K : ℝ) * ((K : ℝ) - 1)) :
    ∃ a : BoundaryRow (n - K - 2 + 1),
      d.val = (2 * a.perimeterHalf, a.perimeterHalf ::ₘ a.inner) ∧
        n = 1 + a.perimeterHalf + a.inner.sum ∧ K = a.verticesSubOne := by
  obtain ⟨M, hM⟩ := d.property
  obtain ⟨p, inner, hp, hall, hper, hprof, hsum, hcard⟩ := exists_innerProfile M
  have he : d.val = (2 * p, p ::ₘ inner) := by
    rw [← hM, rootedProfile, hper, hprof]
  obtain ⟨hn, hK⟩ := sizes_eq_of_rootedProfile M hsum hcard
  have hbig : ∃ k ∈ inner, 2 ≤ k := by
    by_contra! h
    have hinner : ∀ k ∈ inner, k = 1 := fun k hk => by have := hall k hk; have := h k hk; omega
    have hcounts : inner.sum = inner.card ∧ profileMoment inner = 0 := by
      clear hsmall he hK hn hM hper hprof hsum hcard hall hp h
      induction inner using Multiset.induction with
      | empty => simp [profileMoment]
      | cons k t ih =>
        have hk := hinner k (Multiset.mem_cons_self _ _)
        have ht := ih (fun i hi => hinner i (Multiset.mem_cons_of_mem hi))
        obtain ⟨hs, hm⟩ := ht
        simp [hk, hs, profileMoment] at hm ⊢
        exact ⟨Nat.add_comm _ _, hm⟩
    have hpK : p = K := by omega
    rw [he, ← hpK] at hsmall
    have hzero := hcounts.2
    unfold profileMoment at hzero hsmall
    simp only [Multiset.map_cons, Multiset.sum_cons, hzero, add_zero, lt_self_iff_false] at hsmall
  let a : BoundaryRow (n - K - 2 + 1) :=
    { perimeterHalf := p
      perimeter_pos := hp
      inner := inner
      inner_card := by omega
      inner_pos := hall
      nondigon := hbig
      realized := ⟨rootedProfileFiberEquiv hn hK ⟨M, hper, hprof⟩⟩ }
  refine ⟨a, he, hn, ?_⟩
  change K = p + inner.sum - (n - K - 2 + 1)
  omega

/-- A positive weak limit on the real line gives high-probability compact
intervals bounded away from zero for all sufficiently late laws. -/
theorem eventually_measure_compl_Icc_le {Q : ProbabilityMeasure ℝ}
    {μ : ℕ → ProbabilityMeasure ℝ} (hμ : Tendsto μ atTop (𝓝 Q))
    (hQ : (Q : Measure ℝ) (Iic 0) = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ l u : ℝ, 0 < l ∧ ∀ᶠ j in atTop, (μ j : Measure ℝ) (Icc l u)ᶜ ≤ ε := by
  let l (j : ℕ) := (1 : ℝ) / (j + 1)
  let u (j : ℕ) := (j : ℝ) + 1
  let S (j : ℕ) := (Ioo (l j) (u j))ᶜ
  have hclosed (j : ℕ) : IsClosed (S j) := isOpen_Ioo.isClosed_compl
  have hant : Antitone S := by
    intro i j hij
    apply compl_subset_compl.mpr
    have hu : u i ≤ u j := by dsimp [u]; gcongr
    have hl : l j ≤ l i := by
      dsimp [l]
      exact one_div_le_one_div_of_le (by positivity) hu
    exact Ioo_subset_Ioo hl hu
  have hlu : Tendsto u atTop atTop := by
    exact tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcap : (⋂ j, S j) = Iic 0 := by
    ext x
    constructor
    · intro hx
      by_contra hpos
      have hxpos : 0 < x := lt_of_not_ge hpos
      obtain ⟨j, hj, hj'⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
        hxpos).and (hlu.eventually_gt_atTop x)).exists
      exact (mem_iInter.mp hx j) ⟨hj, hj'⟩
    · intro hx
      exact mem_iInter.mpr fun j hj => (not_lt_of_ge
        (hx.trans (show 0 ≤ l j by dsimp [l]; positivity))) hj.1
  have hlim := tendsto_measure_iInter_atTop
    (μ := (Q : Measure ℝ)) (fun j => (hclosed j).measurableSet.nullMeasurableSet)
    hant ⟨0, measure_ne_top _ _⟩
  rw [hcap, hQ] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually_lt_const hε).exists
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ (hclosed j)
  have he := eventually_lt_of_limsup_lt (hport.trans_lt hj)
  refine ⟨l j, u j, by dsimp [l]; positivity, he.mono fun k hk => ?_⟩
  have hsub : Ioo (l j) (u j) ⊆ Icc (l j) (u j) := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  exact (measure_mono (compl_subset_compl.mpr hsub)).trans hk.le

/-- Tightness at inverse square-root scale from a positive weak limit of the
normalized all-face moment, with negligible norming compared to vertex count. -/
theorem tight_of_positive_profileMomentLimit {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {n K : ℕ → ℕ} (p : (j : ℕ) → PMF (MapsRootedCell (n j) (K j)))
    (hp : ∀ j M N, rootedProfile M = rootedProfile N → p j M = p j N)
    (hK : Tendsto K atTop atTop) (hF : Tendsto (fun j => n j - K j) atTop atTop)
    {r : ℕ → ℝ} (hr : ∀ j, 1 ≤ r j)
    (hKr : Tendsto (fun j => (K j : ℝ) / r j) atTop atTop)
    {Q : ProbabilityMeasure ℝ} (hQ : (Q : Measure ℝ) (Iic 0) = 0)
    (hμ : Tendsto (fun j => pmfProbability ((p j).map
      (fun a => profileMoment (mapHalfDegrees a.val) / r j ^ 2))) atTop (𝓝 Q)) :
    IsTightMeasureSet (Set.range fun j => (scaledSamplingLaw (p j) (Real.sqrt (r j))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le (hr j)))) : Measure MeasuredGHSpace.{0})) := by
  let c (j : ℕ) := (Real.sqrt (r j))⁻¹
  have hr' (j : ℕ) : 0 < r j := zero_lt_one.trans_le (hr j)
  have hc (j : ℕ) : 0 < c j := inv_pos.mpr (Real.sqrt_pos.mpr (hr' j))
  apply tight_of_samplingBoundaryProfiles hIP p hp hK
    ((tendsto_sub_atTop_nat 2).comp hF) c hc
  intro ε hε
  obtain ⟨l, u, hl, hmass⟩ := eventually_measure_compl_Icc_le hμ hQ hε
  let G (j : ℕ) : Set (Set.range (@rootedProfile (n j) (K j))) :=
    {d | (2 ≤ n j - K j ∧ u * r j ^ 2 < (K j : ℝ) * ((K j : ℝ) - 1)) ∧
      profileMoment d.val.2 / r j ^ 2 ∈ Icc l u}
  have hex (j : ℕ) (d : G j) : ∃ a : BoundaryRow (n j - K j - 2 + 1),
      d.val.val = (2 * a.perimeterHalf, a.perimeterHalf ::ₘ a.inner) ∧
        n j = 1 + a.perimeterHalf + a.inner.sum ∧ K j = a.verticesSubOne := by
    obtain ⟨⟨hf, hk⟩, hh⟩ := d.property
    exact exists_boundaryRow_of_profileMoment_lt d.val hf
      (((div_le_iff₀ (pow_pos (hr' j) _)).mp hh.2).trans_lt hk)
  choose a ha using hex
  refine ⟨G, a, Real.sqrt (Real.sqrt l), Real.sqrt (2 * Real.sqrt u + 1),
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hl), (fun j d => (ha j d).1),
    (fun j d => (ha j d).2.1), (fun j d => (ha j d).2.2), ?_, ?_⟩
  · intro j d
    apply boundary_scale_mem_interval (a j d) (hr j) hl
    have hh := d.property.2
    rw [(ha j d).1] at hh
    exact hh
  · have hbig : ∀ᶠ j in atTop, u * r j ^ 2 < (K j : ℝ) * ((K j : ℝ) - 1) := by
      have ht := ((hKr.atTop_mul_atTop₀ hKr).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [ht.eventually_gt_atTop u, hK.eventually_ge_atTop 2] with j hj hkj
      have hkj' : (2 : ℝ) ≤ K j := by exact_mod_cast hkj
      have hj' : u < 1 / 2 * ((K j : ℝ) / r j * ((K j : ℝ) / r j)) := hj
      have hsq : 0 < r j ^ 2 := pow_pos (hr' j) _
      have hhalf : u * r j ^ 2 < (K j : ℝ) ^ 2 / 2 := by
        have hprod := mul_lt_mul_of_pos_right hj' hsq
        convert hprod using 1
        field_simp [(hr' j).ne']
      exact hhalf.trans_le (by nlinarith)
    filter_upwards [hmass, hF.eventually_ge_atTop 2, hbig] with j hj hf hk
    let V := (Icc l u)ᶜ
    let g (M : MapsRootedCell (n j) (K j)) :=
      profileMoment (mapHalfDegrees M.val) / r j ^ 2
    have hset : (fiberIndex rootedProfile) ⁻¹' (G j)ᶜ = g ⁻¹' V := by
      ext M
      change ¬ ((2 ≤ n j - K j ∧ u * r j ^ 2 < (K j : ℝ) * ((K j : ℝ) - 1)) ∧
        g M ∈ Icc l u) ↔ ¬ g M ∈ Icc l u
      simp only [hf, hk, and_self, true_and]
    rw [hset, ← PMF.toOuterMeasure_map_apply]
    have hV : MeasurableSet V := isClosed_Icc.measurableSet.compl
    rw [← ((p j).map g).toMeasure_apply_eq_toOuterMeasure_apply hV]
    exact hj

/-- The tightness and eventual positivity conclusions of Theorem 5.5. -/
theorem stable_boltzmann_tight (B : MapLaw) (hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (hα : α < 2) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (hst : BoundaryStableStep b.law α L) (hr : StableNorming b.law α L r)
    (hdev : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    (∀ᶠ j in atTop, 0 < r (n j)) ∧ IsTightMeasureSet (Set.range fun j =>
      (boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹ :
        Measure MeasuredGHSpace.{0})) := by
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.sub_le _ _) setup.faces
  have hR := hr.1.comp hn
  refine ⟨hR.eventually_gt_atTop 0, ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (setup.compatible.and
    (setup.vertices.eventually_gt_atTop 0 |>.and
      ((setup.faces.eventually_gt_atTop 0).and (hR.eventually_ge_atTop 1))))
  let f := fun j : ℕ => j + J
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat J
  let N := n ∘ f
  let H := K ∘ f
  have hrow (j : ℕ) : 0 < mapPartition q (N j) (H j) ∧ 0 < H j ∧ H j < N j ∧ 1 ≤ r (N j) := by
    obtain ⟨hz, hk, hF, hrj⟩ := hJ (f j) (by dsimp [f]; omega)
    exact ⟨hz, hk, by change K (f j) < n (f j); omega, hrj⟩
  let hZ (j : ℕ) := (hrow j).1
  have h := compatibleLukaSizes_of_mapPartition q N H
    (fun j => (hrow j).2.1) (fun j => (hrow j).2.2.1) hZ
  have hN := hn.comp hf
  let R (j : ℕ) := r (N j)
  have hR1 (j : ℕ) : 1 ≤ R j := (hrow j).2.2.2
  have hRpos (j : ℕ) : 0 < R j := zero_lt_one.trans_le (hR1 j)
  have hα' : 1 < α ∧ α < 2 := ⟨hst.1.1, hα⟩
  obtain ⟨hδ, _⟩ := nonnegative_boundary_proportions b hst.1.2.2.1
  have hm : 0 < mapBoundaryMean b := by
    have ha := lukaNonleafMass_pos_of_boundaryStep b
    have hd := hδ.1
    change 0 < lukaNonleafMass b.law / mapBoundaryMean b at hd
    exact (div_pos_iff.mp hd).elim (fun h => h.2) (fun h => (ha.not_gt h.1).elim)
  have hdev' : Tendsto (fun j => lukaLeafDeviation b.law (N j) (H j) / r (N j)) atTop (𝓝 lam) :=
    hdev.comp hf
  obtain ⟨_, _, hfrac, _⟩ := finite_boundary_proportions h b hN hst hr hdev'
  have hsub := (stableNorming_div_length b hst hr).comp hN
  have hsub' : Tendsto (fun j => R j / (N j : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hsub, Eventually.of_forall fun j => div_pos (hRpos j)
      (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hrow j).2.2.1))⟩
  have hInv : Tendsto (fun j => (N j : ℝ) / R j) atTop atTop := by
    exact hsub'.inv_tendsto_nhdsGT_zero.congr (fun j => inv_div _ _)
  have hhalf : 0 < (1 - lukaComplement b.law) / 2 := half_pos (sub_pos.mpr hδ.2)
  have hKr : Tendsto (fun j => (H j : ℝ) / R j) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hInv.const_mul_atTop hhalf)
    filter_upwards [hfrac.eventually_const_lt (by linarith : (1 - lukaComplement b.law) / 2 <
      1 - lukaComplement b.law)] with j hj
    have hpos : (0 : ℝ) < N j := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hrow j).2.2.1)
    have hbound := mul_le_mul_of_nonneg_right hj.le (div_nonneg hpos.le (hRpos j).le)
    exact hbound.trans_eq (by field_simp [hpos.ne'])
  let p (j : ℕ) := boltzmannMapPMF q (N j) (H j) (hZ j)
  have hprof := stable_profileMomentLaw
    (fun j => show 2 ≤ N j by have := (hrow j).2; omega)
    hN hZ h b hα hst hr hdev'
  have hlim : Tendsto (fun j => pmfProbability ((p j).map
      (fun a => profileMoment (mapHalfDegrees a.val) / R j ^ 2))) atTop
      (𝓝 ((lukaDurationExcursion α (mapBoundaryMean b) lam (mapBoundaryComplement b)).map
        jumpSquareSum)) := by
    refine hprof.congr ?_
    intro j
    rw [positiveRowScale, ite_eq_left (pow_pos (hRpos j) _)]
  have ht := tight_of_positive_profileMomentLimit hIP p
    (fun j M N he => by
      have hp := congrArg Prod.snd he
      change mapHalfDegrees M.val = mapHalfDegrees N.val at hp
      dsimp [p]
      rw [boltzmannMapPMF_apply, boltzmannMapPMF_apply, mapFaceWeight, mapFaceWeight, hp])
    (setup.vertices.comp hf) (setup.faces.comp hf) hR1 hKr
    (stableExcursion_jumpSquareSum_Iic_zero hα' hm) hlim
  apply tight_range_of_eventually_compact
  intro ε hε
  obtain ⟨C, hC, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  refine ⟨C, hC, ?_⟩
  rw [← map_add_atTop_eq_nat J]
  change ∀ᶠ j in atTop, (boltzmannMapLaw q (N j) (H j) (Real.sqrt (R j))⁻¹ :
    Measure MeasuredGHSpace.{0}) Cᶜ ≤ ε
  exact Eventually.of_forall fun j => by
    rw [boltzmannMapLaw_eq_scaledSamplingLaw q (N j) (H j) (hZ j)
      (inv_pos.mpr (Real.sqrt_pos.mpr (hRpos j)))]
    exact hmass _ ⟨j, rfl⟩

end BiconditionedTreesMaps.MapsStable
