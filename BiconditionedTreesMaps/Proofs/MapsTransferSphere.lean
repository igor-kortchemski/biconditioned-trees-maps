module

public import BiconditionedTreesMaps.Proofs.MapsTransferRootProfile

/-! The Brownian sphere transfer along joint root-perimeter and degree profiles. -/

public section

set_option autoImplicit false

open Filter ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace BiconditionedTreesMaps.MapsTransfer

private theorem profileMoment_eq_zero_of_le_one (d : Multiset ℕ)
    (h : ∀ k ∈ d, k ≤ 1) : profileMoment d = 0 := by
  induction d using Multiset.induction with
  | empty => simp [profileMoment]
  | cons k d ih =>
    have hk := h k (Multiset.mem_cons_self _ _)
    have hz : (k : ℝ) * ((k : ℝ) - 1) = 0 := by
      interval_cases k <;> norm_num
    simp only [profileMoment, Multiset.map_cons, Multiset.sum_cons]
    rw [hz, zero_add]
    exact ih fun t ht => h t (Multiset.mem_cons_of_mem ht)

/-- A deterministic sequence of joint fibers satisfying the all-face Brownian estimates
converges at the reference factorial-moment scale. -/
theorem sphere_rootedProfile {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {n K : ℕ → ℕ} (d : (j : ℕ) → Set.range (@rootedProfile (n j) (K j)))
    (hK : Tendsto K atTop atTop) (hF : Tendsto (fun j => n j - K j) atTop atTop)
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) (hwInf : Tendsto w atTop atTop)
    (hM : Tendsto (fun j => profileMoment (d j).val.2 / w j) atTop (𝓝 1))
    (hD : Tendsto (fun j => ((d j).val.2.sup : ℝ) / Real.sqrt (w j)) atTop (𝓝 0)) :
    Tendsto (fun j => scaledFiberLaw rootedProfile (d j)
      (Real.sqrt (3 / (2 * Real.sqrt (w j)))) (by have := Real.sqrt_pos.2 (hw j); positivity))
      atTop (𝓝 B) := by
  classical
  choose M hMraw using fun j => (d j).property
  choose p inner hp hinner hper hprof hsum hcard using fun j => exists_innerProfile (M j)
  have he (j : ℕ) : (d j).val = (2 * p j, p j ::ₘ inner j) := by
    rw [← hMraw j]
    exact Prod.ext (hper j) (hprof j)
  have hple (j : ℕ) : p j ≤ (d j).val.2.sup := by
    apply Multiset.le_sup
    rw [he]
    exact Multiset.mem_cons_self _ _
  have hp0 : Tendsto (fun j => (p j : ℝ) / Real.sqrt (w j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun j =>
      div_le_div_of_nonneg_right (by exact_mod_cast hple j) (Real.sqrt_nonneg _)) hD
  have hδle (j : ℕ) : (inner j).sup ≤ (d j).val.2.sup := by
    apply Multiset.sup_le.mpr
    intro k hk
    exact Multiset.le_sup (by rw [he]; exact Multiset.mem_cons_of_mem hk)
  have hδ0 : Tendsto (fun j => ((inner j).sup : ℝ) / Real.sqrt (w j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun j =>
      div_le_div_of_nonneg_right (by exact_mod_cast hδle j) (Real.sqrt_nonneg _)) hD
  have hbig : ∀ᶠ j in atTop, ∃ k ∈ inner j, 2 ≤ k := by
    filter_upwards [hM.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
      hp0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with j hj hjp
    by_contra! h
    have hz := profileMoment_eq_zero_of_le_one (inner j)
      (fun k hk => by have := h k hk; omega)
    rw [he] at hj
    have heq : profileMoment (p j ::ₘ inner j) = (p j : ℝ) * ((p j : ℝ) - 1) := by
      have hcons : profileMoment (p j ::ₘ inner j) =
          (p j : ℝ) * ((p j : ℝ) - 1) + profileMoment (inner j) := by
        simp only [profileMoment, Multiset.map_cons, Multiset.sum_cons]
      rw [hcons, hz, add_zero]
    rw [heq] at hj
    have hs := Real.sqrt_pos.2 (hw j)
    have hsq := Real.sq_sqrt (hw j).le
    have hmul := (lt_div_iff₀ (hw j)).mp hj
    have hle := (div_lt_iff₀ hs).mp hjp
    nlinarith [Nat.cast_nonneg (α := ℝ) (p j)]
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hbig.and (hF.eventually_ge_atTop 2))
  apply (tendsto_add_atTop_iff_nat J).mp
  let u := fun j : ℕ => j + J
  have hu : Tendsto u atTop atTop := tendsto_add_atTop_nat J
  let m := fun j => n (u j) - K (u j) - 2
  have hm : Tendsto m atTop atTop := (tendsto_sub_atTop_nat 2).comp (hF.comp hu)
  have hsize (j : ℕ) := sizes_eq_of_rootedProfile (M j) (hsum j) (hcard j)
  let a (j : ℕ) : BoundaryRow (m j + 1) :=
    { perimeterHalf := p (u j)
      perimeter_pos := hp _
      inner := inner (u j)
      inner_card := by
        dsimp [m]
        have := (hJ (u j) (by dsimp [u]; omega)).2
        have := hcard (u j)
        omega
      inner_pos := hinner _
      nondigon := (hJ (u j) (by dsimp [u]; omega)).1
      realized := ⟨rootedProfileFiberEquiv (hsize (u j)).1 (hsize (u j)).2
        ⟨M (u j), hper _, hprof _⟩⟩ }
  have hg : Tendsto (fun j => (a j).verticesSubOne) atTop atTop := by
    refine (hK.comp hu).congr fun j => ?_
    change K (u j) = p (u j) + (inner (u j)).sum - (m j + 1)
    rw [← (a j).inner_card]
    exact (hsize (u j)).2
  have hMa : Tendsto (fun j => profileMoment ((a j).perimeterHalf ::ₘ (a j).inner) / w (u j))
      atTop (𝓝 1) := (hM.comp hu).congr fun j => by
        change profileMoment (d (u j)).val.2 / w (u j) = _
        rw [he]
  have hs := tendsto_boundarySigma_div a (fun j => hw (u j)) (hwInf.comp hu) hMa (hp0.comp hu)
  refine (sphere_boundary_referenceScale hIP a hm hg (fun j => hw (u j)) hs
    (hp0.comp hu) (hδ0.comp hu)).congr fun j => ?_
  exact (scaledRootedProfileLaw_eq_boundaryLaw (d (u j)) (a j) (he (u j))
    (hsize (u j)).1 (hsize (u j)).2 _ _).symm

/-- Brownian degree data imply the sphere limit for sampling laws constant on joint fibers. -/
theorem sphere_of_samplingBrownianData {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {n K : ℕ → ℕ} (p : (j : ℕ) → PMF (MapsRootedCell (n j) (K j)))
    (hp : ∀ j M N, rootedProfile M = rootedProfile N → p j M = p j N)
    (hK : Tendsto K atTop atTop) (hF : Tendsto (fun j => n j - K j) atTop atTop)
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hData : BrownianData p
      (fun _ M => mapHalfDegrees M.val) w) :
    Tendsto (fun j => scaledSamplingLaw (p j) (Real.sqrt (3 / (2 * Real.sqrt (w j))))
      (by have := Real.sqrt_pos.2 (hw j); positivity)) atTop (𝓝 B) := by
  let c (j : ℕ) := Real.sqrt (3 / (2 * Real.sqrt (w j)))
  have hc (j : ℕ) : 0 < c j := by
    have := Real.sqrt_pos.2 (hw j)
    dsimp [c]
    positivity
  let e (j : ℕ) (d : ℕ × Multiset ℕ) :=
    max |profileMoment d.2 / w j - 1| |(d.2.sup : ℝ) / Real.sqrt (profileMoment d.2)|
  have he (j : ℕ) (d : ℕ × Multiset ℕ) : 0 ≤ e j d := (abs_nonneg _).trans (le_max_left _ _)
  have heM : RowConvergesInProbability p
      (fun j M => e j (rootedProfile M)) 0 := by
    apply probability_of_small_errors hData.moment hData.maximum
    intro δ hδ
    refine ⟨δ, hδ, δ, hδ, Eventually.of_forall fun j M h₁ h₂ => ?_⟩
    rw [sub_zero, abs_of_nonneg (he _ _)]
    simp only [sub_zero] at h₂
    exact max_le h₁ h₂
  have heLaw : RowConvergesInProbability
      (fun j => (p j).map (fiberIndex rootedProfile))
      (fun j d => e j d.val) 0 := by
    intro δ hδ
    refine (heM δ hδ).congr fun j => ?_
    let S : Set (Set.range (@rootedProfile (n j) (K j))) := {a | δ < |e j a.val - 0|}
    exact (PMF.toOuterMeasure_map_apply (fiberIndex rootedProfile)
      (p j) S).symm
  apply tendsto_scaledSamplingLaw_of_fiber_selections p (fun _ => rootedProfile) hp
    c hc (fun j d => e j d.val) (fun j d => he j d.val) heLaw
  intro u d hu herror
  have hM : Tendsto (fun i => profileMoment (d i).val.2 / w (u i)) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => le_max_left _ _) herror
  have hD : Tendsto (fun i => ((d i).val.2.sup : ℝ) /
      Real.sqrt (profileMoment (d i).val.2)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => le_max_right _ _) herror
  have hDr : Tendsto (fun i => ((d i).val.2.sup : ℝ) / Real.sqrt (w (u i))) atTop (𝓝 0) := by
    have hh := hD.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hM)
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hM.eventually_const_lt (by norm_num : (0 : ℝ) < 1)] with i hi
    have hMi := (div_pos_iff_of_pos_right (hw (u i))).mp hi
    simp only [Function.comp_apply, Real.sqrt_div hMi.le]
    field_simp [Real.sqrt_ne_zero'.2 hMi, Real.sqrt_ne_zero'.2 (hw (u i))]
  exact sphere_rootedProfile hIP d (hK.comp hu) (hF.comp hu) (fun i => hw (u i))
    (hData.scale.comp hu) hM hDr

/-- Brownian degree data imply the biconditioned Boltzmann sphere limit. -/
theorem sphere_of_brownianData {B : MapLaw} (hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    (hK : Tendsto K atTop atTop) (hF : Tendsto (fun j => n j - K j) atTop atTop)
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hData : BrownianData (fun j => boltzmannMapPMF q (n j) (K j) (hZ j))
      (fun _ M => mapHalfDegrees M.val) w) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j) ((4 * w j / 9) ^ (-(1 : ℝ) / 4)))
      atTop (𝓝 B) := by
  have ht := sphere_of_samplingBrownianData hIP
    (fun j => boltzmannMapPMF q (n j) (K j) (hZ j))
    (fun j M N he => by
      have hh := congrArg Prod.snd he
      change mapHalfDegrees M.val = mapHalfDegrees N.val at hh
      rw [boltzmannMapPMF_apply, boltzmannMapPMF_apply, mapFaceWeight, mapFaceWeight, hh])
    hK hF hw hData
  refine ht.congr fun j => ?_
  have hp := Real.sqrt_pos.2 (hw j)
  exact (boltzmannMapLaw_eq_scaledSamplingLaw q _ _ (hZ j) (by positivity)).symm.trans
    (congrArg (boltzmannMapLaw q (n j) (K j)) (brownianScale_eq_sqrt (hw j)).symm)

/-- Brownian degree data imply convergence of the biconditioned Boltzmann maps to `B`. This is the
only property of the limit law that Theorems 1.2, 5.2 and 5.4 (i), (ii) use. -/
@[expose] def SphereTransfer (B : MapLaw) : Prop :=
  ∀ (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (hZ : ∀ j, 0 < mapPartition q (n j) (K j)),
    Tendsto K atTop atTop → Tendsto (fun j => n j - K j) atTop atTop →
    ∀ {w : ℕ → ℝ}, (∀ j, 0 < w j) →
      BrownianData (fun j => boltzmannMapPMF q (n j) (K j) (hZ j))
        (fun _ M => mapHalfDegrees M.val) w →
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j) ((4 * w j / 9) ^ (-(1 : ℝ) / 4)))
        atTop (𝓝 B)

/-- The invariance principle for prescribed degrees gives the transfer. -/
theorem sphereTransfer_of_invariance {B : MapLaw} (hIP : MapInvariancePrinciple B) :
    SphereTransfer B :=
  fun q n K hZ hK hF _ hw hData => sphere_of_brownianData hIP q n K hZ hK hF hw hData

/-- Uniform maps with deterministic all-face profiles have the Brownian sphere limit
when the factorial moments concentrate at the reference scale and the largest face
is negligible. -/
theorem sphere_uniformProfile {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {n K : ℕ → ℕ} (d : (j : ℕ) → RealizedProfile (n j) (K j))
    (hK : Tendsto K atTop atTop) (hF : Tendsto (fun j => n j - K j) atTop atTop)
    {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) (hwInf : Tendsto w atTop atTop)
    (hM : Tendsto (fun j => profileMoment (d j).val / w j) atTop (𝓝 1))
    (hD : Tendsto (fun j => ((d j).val.sup : ℝ) / Real.sqrt (profileMoment (d j).val)) atTop (𝓝 0)) :
    Tendsto (fun j => scaledProfileLaw (d j) (Real.sqrt (3 / (2 * Real.sqrt (w j))))
      (by have := Real.sqrt_pos.2 (hw j); positivity)) atTop (𝓝 B) := by
  let p := fun j => profilePMF (d j)
  have hp (j : ℕ) (M N : MapsRootedCell (n j) (K j)) (he : rootedProfile M = rootedProfile N) :
      p j M = p j N := by
    have hh := congrArg Prod.snd he
    change mapHalfDegrees M.val = mapHalfDegrees N.val at hh
    change uniformFiber (fun X => mapHalfDegrees X.val) (d j) M =
      uniformFiber (fun X => mapHalfDegrees X.val) (d j) N
    rw [uniformFiber_apply, uniformFiber_apply, hh]
  have hconc (f : ℕ → Multiset ℕ → ℝ) (c : ℝ)
      (hf : Tendsto (fun j => f j (d j).val) atTop (𝓝 c)) :
      RowConvergesInProbability p (fun j M => f j (mapHalfDegrees M.val)) c := by
    intro δ hδ
    have hgood := Metric.tendsto_nhds.1 hf δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hgood] with j hj
    rw [Real.dist_eq] at hj
    rw [PMF.toOuterMeasure_apply]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro M
    by_cases hM : mapHalfDegrees M.val = (d j).val
    · have hnot : M ∉ {a : MapsRootedCell (n j) (K j) |
          δ < |f j (mapHalfDegrees a.val) - c|} := by
        change ¬ δ < |f j (mapHalfDegrees M.val) - c|
        rw [hM]
        exact not_lt_of_ge hj.le
      rw [Set.indicator_apply, ite_eq_right hnot]
    · have hz : p j M = 0 := by
        change uniformFiber (fun X => mapHalfDegrees X.val) (d j) M = 0
        rw [uniformFiber_apply, ite_eq_right hM]
      rw [Set.indicator_apply, hz, ite_self]
  exact sphere_of_samplingBrownianData hIP p hp hK hF hw
    ⟨hwInf, hconc (fun j d => profileMoment d / w j) 1 hM,
      hconc (fun _ d => (d.sup : ℝ) / Real.sqrt (profileMoment d)) 0 hD⟩

end BiconditionedTreesMaps.MapsTransfer
