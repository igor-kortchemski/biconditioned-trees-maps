module

public import BiconditionedTreesMaps.Proofs.MapsPointedLift
public import BiconditionedTreesMaps.Proofs.MapsTransferSphere
public import BiconditionedTreesMaps.Proofs.MapsBrownianSteps

/-! Transfer of the Brownian degree data to the Brownian sphere via pointed maps. -/

public section

set_option autoImplicit false

open Filter MeasureTheory BGW.MetricMeasure
open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps.MapsTransfer

private lemma profileSteps_card (K : ℕ) (d : Multiset ℕ) :
    (profileSteps K d).card = d.card + K := by
  simp [profileSteps]

private lemma profileSteps_sum (K : ℕ) (d : Multiset ℕ) :
    (profileSteps K d).sum = (d.sum : ℤ) - (d.card : ℤ) - (K : ℤ) := by
  unfold profileSteps
  rw [Multiset.sum_add]
  have hmap : (d.map (fun k : ℕ => (k : ℤ) - 1)).sum = (d.sum : ℤ) - (d.card : ℤ) := by
    induction d using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
      push_cast
      ring
  rw [hmap]
  have hrep : (Multiset.replicate K (-1 : ℤ)).sum = -(K : ℤ) := by
    rw [Multiset.sum_replicate]
    simp
  rw [hrep]
  ring

private lemma profileSteps_sq_sum (K : ℕ) (d : Multiset ℕ) :
    ((profileSteps K d).map fun x : ℤ => (x : ℝ) ^ 2).sum =
      profileMoment d - (d.sum : ℝ) + (d.card : ℝ) + (K : ℝ) := by
  unfold profileSteps
  rw [Multiset.map_add, Multiset.sum_add]
  have h1 : ((d.map (fun k : ℕ => (k : ℤ) - 1)).map fun x : ℤ => (x : ℝ) ^ 2).sum =
      profileMoment d - (d.sum : ℝ) + (d.card : ℝ) := by
    induction d using Multiset.induction with
    | empty => simp [profileMoment]
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, profileMoment, ih]
      push_cast
      ring
  have h2 : ((Multiset.replicate K (-1 : ℤ)).map fun x : ℤ => (x : ℝ) ^ 2).sum = (K : ℝ) := by
    rw [Multiset.map_replicate, Multiset.sum_replicate]
    simp
  rw [h1, h2]

private lemma abs_le_max_one_sup_of_mem_profileSteps {K : ℕ} {d : Multiset ℕ}
    (hpos : ∀ k ∈ d, 0 < k) {x : ℤ} (hx : x ∈ profileSteps K d) :
    |(x : ℝ)| ≤ max 1 (d.sup : ℝ) := by
  unfold profileSteps at hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
    have hk1 : (1 : ℕ) ≤ k := hpos k hk
    have hub : k ≤ d.sup := Multiset.le_sup hk
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hubR : (k : ℝ) ≤ (d.sup : ℝ) := by exact_mod_cast hub
    have hnonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hcast : ((((k : ℤ) - 1 : ℤ)) : ℝ) = (k : ℝ) - 1 := by push_cast; rfl
    rw [hcast, abs_of_nonneg hnonneg]
    have h1 : (1 : ℝ) ≤ max 1 (d.sup : ℝ) := le_max_left _ _
    linarith [le_trans hubR (le_max_right (1 : ℝ) (d.sup : ℝ))]
  · obtain ⟨-, rfl⟩ := Multiset.mem_replicate.mp hx
    have hcast : ((-1 : ℤ) : ℝ) = -(1 : ℝ) := by norm_num
    rw [hcast, abs_neg, abs_one]
    exact le_max_left _ _

private lemma scaledSamplingLaw_map_scale {n K : ℕ} (p : PMF (MapsRootedCell n K))
    {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    (scaledSamplingLaw p c hc).map (MeasuredGHSpace.scale k hk) =
      scaledSamplingLaw p (k * c) (mul_pos hk hc) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (MeasuredGHSpace.scale k hk)
      (PMF.toMeasure (p.map (fun M => MeasuredGHSpace.scale c hc (mapSpace M.val)))) =
    PMF.toMeasure (p.map (fun M => MeasuredGHSpace.scale (k * c) (mul_pos hk hc) (mapSpace M.val)))
  rw [PMF.toMeasure_map _ _ (MeasuredGHSpace.measurable_scale k hk)]
  have hfun : (fun M : MapsRootedCell n K =>
      MeasuredGHSpace.scale k hk (MeasuredGHSpace.scale c hc (mapSpace M.val))) =
      (fun M => MeasuredGHSpace.scale (k * c) (mul_pos hk hc) (mapSpace M.val)) := by
    funext M
    exact scale_mul k c hk hc _
  rw [PMF.map_comp]
  simp only [Function.comp_def]
  rw [hfun]

private lemma scaledSamplingLaw_congr {n K : ℕ} (p : PMF (MapsRootedCell n K))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a = b) :
    scaledSamplingLaw p a ha = scaledSamplingLaw p b hb := by
  subst b
  rfl

private lemma scaledSphereLaw_map_sqrt_three
    (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ))) :
    (LevyMaps.scaledSphereLaw (1 / 2) (by norm_num) E).map
      (MeasuredGHSpace.scale (Real.sqrt 3) (Real.sqrt_pos.2 (by norm_num))) =
      BrownianMap.sphereLaw E := by
  let k : ℝ := Real.sqrt 3
  have hk : 0 < k := Real.sqrt_pos.2 (by norm_num)
  apply ProbabilityMeasure.toMeasure_injective
  unfold LevyMaps.scaledSphereLaw
  change Measure.map (MeasuredGHSpace.scale k hk)
      (Measure.map (MeasuredGHSpace.scale (LevyMaps.brownianFactor (1 / 2))
        (LevyMaps.brownianFactor_pos (by norm_num))) (BrownianMap.sphereLaw E : Measure _)) =
    (BrownianMap.sphereLaw E : Measure _)
  rw [Measure.map_map (MeasuredGHSpace.measurable_scale k hk)
    (MeasuredGHSpace.measurable_scale _ _)]
  have hcomp : (MeasuredGHSpace.scale k hk ∘
      MeasuredGHSpace.scale (LevyMaps.brownianFactor (1 / 2))
        (LevyMaps.brownianFactor_pos (by norm_num))) = id := by
    funext X
    show MeasuredGHSpace.scale k hk
      (MeasuredGHSpace.scale (LevyMaps.brownianFactor (1 / 2))
        (LevyMaps.brownianFactor_pos (by norm_num)) X) = X
    have hbf : 0 < LevyMaps.brownianFactor (1 / 2) :=
      LevyMaps.brownianFactor_pos (by norm_num)
    rw [scale_mul k _ hk hbf X]
    have hkb : k * LevyMaps.brownianFactor (1 / 2) = 1 := by
      dsimp [k, LevyMaps.brownianFactor]
      have h2 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h2, Real.one_rpow]
      have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
      field_simp
    have hscale_eq : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b), a = b →
        MeasuredGHSpace.scale a ha X = MeasuredGHSpace.scale b hb X := by
      intro a b ha hb hab
      subst b
      rfl
    exact (hscale_eq (mul_pos hk hbf) zero_lt_one hkb).trans (MeasuredGHSpace.scale_one X)
  rw [hcomp, Measure.map_id]

/-- Brownian degree data for the pointed lift imply convergence to the Brownian sphere. -/
theorem sphereTransfer_sphereLaw_of_pointedLift
    (hProb : ∀ {n K : ℕ} (p : PMF (MapsRootedCell n K)), IsProbabilityMeasure (pointedLift p))
    (hDep : ∀ {n K : ℕ} (p : PMF (MapsRootedCell n K)),
      (∀ M N, mapHalfDegrees M.val = mapHalfDegrees N.val → p M = p N) →
      LevyMaps.DependsOnFaceDegrees (pointedLift p))
    (hSteps : ∀ {n K : ℕ} (p : PMF (MapsRootedCell n K)) (S : Set (Multiset ℤ)),
      pointedLift p {m | LevyMaps.codingSteps m ∈ S} =
        p.toOuterMeasure {M | profileSteps K (mapHalfDegrees M.val) ∈ S})
    (hSpace : ∀ {n K : ℕ} (p : PMF (MapsRootedCell n K)) [IsProbabilityMeasure (pointedLift p)]
      {r : ℝ} (hr : 0 < r), LevyMaps.rescaledMapLaw (pointedLift p) r hr =
        scaledSamplingLaw p (Real.sqrt (2 * r))⁻¹ (by positivity))
    (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (hE : BrownianMap.IsLabelledExcursionLaw E) : SphereTransfer (BrownianMap.sphereLaw E) := by
  intro q n K hZ hK hF w hw hData
  let c : ℕ → ℝ := fun j => Real.sqrt (3 / (2 * Real.sqrt (w j)))
  have hc : ∀ j, 0 < c j := by
    intro j
    have := Real.sqrt_pos.2 (hw j)
    dsimp [c]
    positivity
  let e : (j : ℕ) → RealizedProfile (n j) (K j) → ℝ :=
    fun j d => max |profileMoment d.val / w j - 1|
      |(d.val.sup : ℝ) / Real.sqrt (profileMoment d.val)|
  have he : ∀ j d, 0 ≤ e j d := fun j d => (abs_nonneg _).trans (le_max_left _ _)
  have heM : RowConvergesInProbability
      (fun j => boltzmannMapPMF q (n j) (K j) (hZ j))
      (fun j M => e j (realizedProfile M)) 0 := by
    apply probability_of_small_errors hData.moment hData.maximum
    intro δ hδ
    refine ⟨δ, hδ, δ, hδ, Eventually.of_forall fun j M h₁ h₂ => ?_⟩
    rw [sub_zero, abs_of_nonneg (he _ _)]
    simp only [sub_zero] at h₂
    dsimp only [e]
    rw [realizedProfile_val]
    exact max_le h₁ h₂
  have heLaw : RowConvergesInProbability
      (fun j => (boltzmannMapPMF q (n j) (K j) (hZ j)).map realizedProfile)
      (fun j d => e j d) 0 := by
    intro δ hδ
    refine (heM δ hδ).congr fun j => ?_
    let S : Set (RealizedProfile (n j) (K j)) := {d | δ < |e j d - 0|}
    simpa only [S, Set.preimage_ofPred_eq] using
      (PMF.toOuterMeasure_map_apply realizedProfile
        (boltzmannMapPMF q (n j) (K j) (hZ j)) S).symm
  have hconv : Tendsto (fun j => boltzmannMapLaw q (n j) (K j) (c j)) atTop
      (𝓝 (BrownianMap.sphereLaw E)) := by
    refine tendsto_boltzmannMapLaw_of_profile_selections (B := BrownianMap.sphereLaw E)
      q n K hZ c hc e he heLaw ?_
    intro u d hu herr
    let p : ∀ i, PMF (MapsRootedCell (n (u i)) (K (u i))) := fun i => profilePMF (d i)
    let s : ℕ → Multiset ℤ := fun i => profileSteps (K (u i)) (d i).val
    let N : ℕ → ℕ := fun i => n (u i) - 1
    let μ : ∀ i, Measure (LevyMaps.PointedMap (N i)) := fun i => pointedLift (p i)
    let r : ℕ → ℝ := fun i => Real.sqrt (w (u i))
    have sphereTransfer_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i => hProb (p i)
    choose Mi hMi using fun i => (d i).property
    choose qi ini hqi hposi hperi hprofi hs_i hc_i using fun i => exists_innerProfile (Mi i)
    have hdprof (i : ℕ) : (d i).val = qi i ::ₘ ini i := by
      exact (hMi i).symm.trans (hprofi i)
    have hdcard (i : ℕ) : (d i).val.card = n (u i) - K (u i) := by
      rw [← hMi i]
      exact mapHalfDegrees_card (Mi i)
    have hdsum (i : ℕ) : (d i).val.sum = n (u i) - 1 := by
      rw [hdprof i, Multiset.sum_cons]
      exact hs_i i
    have hposd (i : ℕ) : ∀ k ∈ (d i).val, 0 < k := by
      intro k hk
      rw [hdprof i, Multiset.mem_cons] at hk
      rcases hk with rfl | hk
      · exact hqi i
      · exact hposi i k hk
    have hKltn (i : ℕ) : K (u i) < n (u i) := by
      have h1 := hc_i i
      have h2 := hs_i i
      have h3 := hqi i
      omega
    have hn2 (i : ℕ) : 2 ≤ n (u i) := by
      have h1 := hs_i i
      have h2 := hqi i
      omega
    have hN : Tendsto N atTop atTop := by
      refine tendsto_atTop.2 fun B => ?_
      filter_upwards [tendsto_atTop.1 (hK.comp hu) 1,
        tendsto_atTop.1 (hF.comp hu) (B + 1)] with i hKi hFi
      simp only [Function.comp_apply] at hKi hFi
      dsimp [N]
      omega
    have hp_const (i : ℕ) (M₁ M₂ : MapsRootedCell (n (u i)) (K (u i)))
        (heq : mapHalfDegrees M₁.val = mapHalfDegrees M₂.val) :
        p i M₁ = p i M₂ := by
      change uniformFiber (fun X : MapsRootedCell (n (u i)) (K (u i)) =>
        mapHalfDegrees X.val) (d i) M₁ =
        uniformFiber (fun X : MapsRootedCell (n (u i)) (K (u i)) =>
        mapHalfDegrees X.val) (d i) M₂
      rw [uniformFiber_apply, uniformFiber_apply, heq]
    have hμ : ∀ i, LevyMaps.DependsOnFaceDegrees (μ i) := fun i => hDep (p i) (hp_const i)
    have hs_ae : ∀ i, ∀ᵐ m ∂(μ i), LevyMaps.codingSteps m = s i := by
      intro i
      rw [ae_iff]
      have hset : {m : LevyMaps.PointedMap (n (u i) - 1) |
          ¬ LevyMaps.codingSteps m = s i} =
          {m | LevyMaps.codingSteps m ∈ ({s i}ᶜ : Set (Multiset ℤ))} := by
        ext m
        simp [Set.mem_compl_iff]
      rw [hset, hSteps (p i) ({s i}ᶜ)]
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro M hM hMs
      have hne : p i M ≠ 0 := ((p i).mem_support_iff M).mp hM
      have hmd : mapHalfDegrees M.val = (d i).val := by
        by_contra hnot
        refine hne ?_
        change uniformFiber (fun X : MapsRootedCell (n (u i)) (K (u i)) =>
          mapHalfDegrees X.val) (d i) M = 0
        rw [uniformFiber_apply]
        simp [hnot]
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff] at hMs
      exact hMs (by rw [hmd])
    have hcards : ∀ i, (s i).card = N i + 1 := by
      intro i
      dsimp [s, N]
      rw [profileSteps_card, hdcard i]
      have := hKltn i
      omega
    have hsum_s : ∀ i, (s i).sum = -1 := by
      intro i
      dsimp [s]
      rw [profileSteps_sum, hdcard i, hdsum i]
      have hn1 : 1 ≤ n (u i) := by have := hn2 i; omega
      have hcint : ((n (u i) - 1 : ℕ) : ℤ) + 1 = (n (u i) : ℤ) := by
        exact_mod_cast (show (n (u i) - 1) + 1 = n (u i) by omega)
      have hkcast : ((n (u i) - K (u i) : ℕ) : ℤ) + (K (u i) : ℤ) = (n (u i) : ℤ) := by
        exact_mod_cast (show (n (u i) - K (u i)) + K (u i) = n (u i) by
          have := hKltn i; omega)
      linarith
    have hsq_s : ∀ i, ((s i).map fun x : ℤ => (x : ℝ) ^ 2).sum =
        profileMoment (d i).val + 1 := by
      intro i
      dsimp [s]
      rw [profileSteps_sq_sum]
      have hck : ((d i).val.card : ℝ) + (K (u i) : ℝ) = (n (u i) : ℝ) := by
        exact_mod_cast (show (d i).val.card + K (u i) = n (u i) by
          rw [hdcard i]; have := hKltn i; omega)
      have hsR : ((d i).val.sum : ℝ) + 1 = (n (u i) : ℝ) := by
        exact_mod_cast (show (d i).val.sum + 1 = n (u i) by
          rw [hdsum i]; have := hn2 i; omega)
      linarith
    have hrpos : ∀ i, 0 < r i := fun i => Real.sqrt_pos.2 (hw (u i))
    have hwTop : Tendsto (fun i => w (u i)) atTop atTop := hData.scale.comp hu
    have hrTop : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp hwTop
    have hMlim : Tendsto (fun i => profileMoment (d i).val / w (u i)) atTop (𝓝 1) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [Real.dist_eq]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun i => le_max_left _ _) herr
    have hDlim : Tendsto (fun i => ((d i).val.sup : ℝ) / Real.sqrt (profileMoment (d i).val))
        atTop (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [Real.dist_eq, sub_zero]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun i => le_max_right _ _) herr
    have hDr : Tendsto (fun i => ((d i).val.sup : ℝ) / Real.sqrt (w (u i))) atTop (𝓝 0) := by
      have hh := hDlim.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hMlim)
      rw [zero_mul] at hh
      refine hh.congr' ?_
      filter_upwards [hMlim.eventually_const_lt (by norm_num : (0 : ℝ) < 1)] with i hi
      have hMi := (div_pos_iff_of_pos_right (hw (u i))).mp hi
      simp only [Function.comp_apply, Real.sqrt_div hMi.le]
      field_simp [Real.sqrt_ne_zero'.2 hMi, Real.sqrt_ne_zero'.2 (hw (u i))]
    have hsumlim : Tendsto (fun i => ((s i).sum : ℝ) / r i) atTop (𝓝 0) := by
      refine ((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop hrTop).congr' ?_
      filter_upwards with i
      rw [hsum_s i]
      norm_num
    have hsqlim : Tendsto (fun i => ((s i).map fun x : ℤ => (x : ℝ) ^ 2).sum / r i ^ 2)
        atTop (𝓝 1) := by
      have hbase : Tendsto (fun i => (profileMoment (d i).val + 1) / w (u i)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun i => 1 / w (u i)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hwTop
        have hh := hMlim.add hinv
        rw [add_zero] at hh
        refine hh.congr fun i => ?_
        rw [add_div]
      refine hbase.congr' ?_
      filter_upwards with i
      dsimp [r]
      rw [hsq_s i, Real.sq_sqrt (hw (u i)).le]
    have hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ s i, |(x : ℝ)| ≤ ε * r i := by
      intro ε hε
      have h1 : Tendsto (fun i => 1 / r i) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hrTop
      have hev := (h1.eventually_le_const hε).and (hDr.eventually_le_const hε)
      filter_upwards [hev] with i hi x hx
      have hrpi : 0 < r i := hrpos i
      have h1le : 1 ≤ ε * r i := (div_le_iff₀ hrpi).mp hi.1
      have hsuple : ((d i).val.sup : ℝ) ≤ ε * r i := (div_le_iff₀ hrpi).mp hi.2
      exact (abs_le_max_one_sup_of_mem_profileSteps (hposd i) hx).trans (max_le h1le hsuple)
    have hres := @tendsto_rescaledMapLaw_of_steps E hE N hN μ sphereTransfer_prob hμ s hs_ae
      hcards r hrpos hrTop hsumlim hsqlim hmax
    have hscale_pos : ∀ i, 0 < (Real.sqrt (2 * r i))⁻¹ := fun i =>
      inv_pos.mpr (Real.sqrt_pos.2 (mul_pos (by norm_num) (hrpos i)))
    have hss : Tendsto (fun i => scaledSamplingLaw (p i) (Real.sqrt (2 * r i))⁻¹ (hscale_pos i))
        atTop (𝓝 (LevyMaps.scaledSphereLaw (1 / 2) (by norm_num) E)) :=
      hres.congr fun i => @hSpace (n (u i)) (K (u i)) (p i) (sphereTransfer_prob i) (r i) (hrpos i)
    let k : ℝ := Real.sqrt 3
    have hk : 0 < k := Real.sqrt_pos.2 (by norm_num)
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      hss (MeasuredGHSpace.continuous_scale k hk)
    have hLHS : ∀ i, (scaledSamplingLaw (p i) (Real.sqrt (2 * r i))⁻¹ (hscale_pos i)).map
        (MeasuredGHSpace.scale k hk) =
        scaledProfileLaw (d i) (c (u i)) (hc (u i)) := by
      intro i
      rw [scaledSamplingLaw_map_scale (p i) (hscale_pos i) hk]
      have hval : k * (Real.sqrt (2 * r i))⁻¹ = c (u i) := by
        dsimp [k, c, r]
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3) (2 * Real.sqrt (w (u i))),
          div_eq_mul_inv]
      have hsc := scaledSamplingLaw_congr (p i) (mul_pos hk (hscale_pos i)) (hc (u i)) hval
      rw [hsc]
      rfl
    have hmap' : Tendsto (fun i => scaledProfileLaw (d i) (c (u i)) (hc (u i))) atTop
        (𝓝 ((LevyMaps.scaledSphereLaw (1 / 2) (by norm_num) E).map
          (MeasuredGHSpace.scale k hk))) :=
      hmap.congr fun i => hLHS i
    have hRHS : (LevyMaps.scaledSphereLaw (1 / 2) (by norm_num) E).map
        (MeasuredGHSpace.scale k hk) = BrownianMap.sphereLaw E := by
      dsimp [k]
      exact scaledSphereLaw_map_sqrt_three E
    rwa [hRHS] at hmap'
  refine hconv.congr fun j => ?_
  exact congrArg (boltzmannMapLaw q (n j) (K j)) (brownianScale_eq_sqrt (hw j)).symm

end BiconditionedTreesMaps.MapsTransfer
