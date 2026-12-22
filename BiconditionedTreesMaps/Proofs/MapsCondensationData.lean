module

public import BiconditionedTreesMaps.Proofs.MapsTransfer
public import BiconditionedTreesMaps.Proofs.MapsStableGaussian
public import BiconditionedTreesMaps.Proofs.LukaPositive

/-! Prescribed boundaries and degree estimates in the condensation regime. -/

public section

set_option autoImplicit false

open Filter Set BGW.MetricMeasure BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Analysis.RegularVariation MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace BiconditionedTreesMaps.MapsCondensation

open MapsTransfer LukaBoundary LukaPositive

private noncomputable def treeFiller : PrescribedBoundaryArray := fun j =>
  { perimeterHalf := j + 1
    perimeter_pos := Nat.succ_pos _
    inner := Multiset.replicate (j + 1) 2
    inner_card := by simp
    inner_pos := fun k hk => by rw [Multiset.eq_of_mem_replicate hk]; decide
    nondigon := ⟨2, by simp, le_rfl⟩
    realized := boundaryMapFiber_nonempty _ _ (Nat.succ_pos _)
      (fun k hk => by rw [Multiset.eq_of_mem_replicate hk]; decide) }

private theorem treeFiller_sigma (j : ℕ) :
    (treeFiller j).sigma = Real.sqrt (2 * (j + 1 : ℝ)) := by
  exact quadrangulation_sigma j

private theorem treeFiller_grows : BoundaryArrayGrows treeFiller := by
  refine tendsto_atTop_mono (fun j => ?_) tendsto_id
  change j ≤ (j + 1) + (Multiset.replicate (j + 1) (2 : ℕ)).sum - (j + 1)
  simp
  omega

private theorem treeFiller_ratio :
    Tendsto (fun j => (treeFiller j).perimeterHalf / (treeFiller j).sigma) atTop atTop := by
  have hN : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine ((Real.tendsto_sqrt_atTop.comp (hN.atTop_div_const (by norm_num : (0 : ℝ) < 2)))).congr ?_
  intro j
  rw [treeFiller_sigma]
  have h : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  change Real.sqrt (((j : ℝ) + 1) / 2) = ((j + 1 : ℕ) : ℝ) / Real.sqrt (2 * (j + 1 : ℝ))
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ = Real.sqrt ((((j : ℝ) + 1)^2) / (2 * (j + 1 : ℝ))) := by
      congr 1
      field_simp [h.ne']
    _ = _ := by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h.le]

/-- The prescribed-boundary tree limit at a reference half-perimeter,
along arbitrary diverging face and vertex counts. -/
theorem tree_boundary_referenceScale {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {m : ℕ → ℕ} (a : (j : ℕ) → BoundaryRow (m j + 1))
    (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun j => (a j).verticesSubOne) atTop atTop)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hp : Tendsto (fun j => (a j).perimeterHalf / s j) atTop (𝓝 1))
    (hσ : Tendsto (fun j => (a j).sigma / s j) atTop (𝓝 0)) :
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (2 * s j))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hs j))))) atTop (𝓝 crtLaw) := by
  have hratio : Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop atTop := by
    have hh := hσ.div hp one_ne_zero
    rw [zero_div] at hh
    have ht : Tendsto (fun j => (a j).sigma / s j / ((a j).perimeterHalf / s j))
        atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hh, Eventually.of_forall fun j => ?_⟩
      exact div_pos (div_pos (a j).sigma_pos (hs j))
        (div_pos (Nat.cast_pos.mpr (a j).perimeter_pos) (hs j))
    refine ht.inv_tendsto_nhdsGT_zero.congr fun j => ?_
    have hp' : (0 : ℝ) < (a j).perimeterHalf := Nat.cast_pos.mpr (a j).perimeter_pos
    change ((a j).sigma / s j / ((a j).perimeterHalf / s j))⁻¹ = _
    rw [inv_div]
    field_simp [(hs j).ne', (a j).sigma_pos.ne', hp'.ne']
  have ht := tree_boundary_of_counts hIP a hm hg hratio treeFiller treeFiller_grows treeFiller_ratio
  let r (j : ℕ) : Set.Ioi (0 : ℝ) := ⟨Real.sqrt ((a j).perimeterHalf / s j),
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (a j).perimeter_pos) (hs j))⟩
  have hr : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 1) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hp
    rw [Real.sqrt_one] at hh
    exact hh.congr (fun _ => rfl)
  refine (tendsto_scale_laws ht r hr).congr fun j => ?_
  have hrj : 0 < (r j : ℝ) := (r j).property
  have hp0 : 0 < (Real.sqrt (2 * (a j).perimeterHalf))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr (a j).perimeter_pos)))
  change ((a j).boundaryLaw _ hp0).map (MeasuredGHSpace.scale _ hrj) = _
  rw [boundaryLaw_map_scale _ _ _ hrj hp0]
  have he : (r j : ℝ) * (Real.sqrt (2 * (a j).perimeterHalf))⁻¹ =
      (Real.sqrt (2 * s j))⁻¹ := by
    have hp' : (0 : ℝ) < (a j).perimeterHalf := Nat.cast_pos.mpr (a j).perimeter_pos
    dsimp [r]
    rw [← div_eq_mul_inv, ← Real.sqrt_div (div_nonneg hp'.le (hs j).le), ← Real.sqrt_inv]
    congr 1
    field_simp [hp'.ne', (hs j).ne']
  have eqScale {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (he : c = d) :
      (a j).boundaryLaw c hc = (a j).boundaryLaw d hd := by
    subst d
    rfl
  exact eqScale _ _ he

/-- The nonleaf variance in the tree threshold agrees with the map expression. -/
theorem mapNonleafVariance_eq {q : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep (mapMobileTheta q) ρ) (hm : mapBoundaryMean b ≠ 0) :
    lukaNonleafVariance b.law =
      (variance (stepIntegerMeasure b.law) + mapBoundaryMean b ^ 2) /
        (mapBoundaryMean b * mapBoundaryComplement b) - (1 / mapBoundaryComplement b) ^ 2 := by
  let m := mapBoundaryMean b
  let a := lukaNonleafMass b.law
  let V := variance (stepIntegerMeasure b.law)
  have ha : 0 < a := lukaNonleafMass_pos_of_boundaryStep b
  change (V + m ^ 2) / a - (m / a) ^ 2 =
    (V + m ^ 2) / (m * (a / m)) - (1 / (a / m)) ^ 2
  have hm' : m ≠ 0 := hm
  rw [mul_div_cancel₀ _ hm', div_div_eq_mul_div, one_mul]

/-- At the condensation scale, the two scalar inputs of the tree theorem
apply under the compatible map sizes and the map form of the threshold. -/
theorem condensation_excursion_estimates {q : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes (mapMobileTheta q) n K)
    {ρ : ℝ≥0} (b : BoundaryStep (mapMobileTheta q) ρ) {α β : ℝ}
    {L : ℝ → ℝ} {r : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hst : BoundaryStableStep b.law α L) (hr : StableNorming b.law α L r)
    (hdev : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop atTop)
    (hβ : 2 < β) (hβ₃ : β ≠ 3)
    (htail : RegularlyVaryingSeq (-β) (fun k => (mapMobileTheta q k : ℝ) * (ρ : ℝ) ^ k))
    (hthreshold : FiniteSecondMoment b.law →
      ∃ c : ℝ, (β - 3) * ((variance (stepIntegerMeasure b.law) + mapBoundaryMean b ^ 2) /
          (mapBoundaryMean b * mapBoundaryComplement b) - (1 / mapBoundaryComplement b) ^ 2) < c ∧
        ∀ᶠ j in atTop, Real.sqrt (c * ((n j : ℝ) - K j) * Real.log ((n j : ℝ) - K j)) ≤
          mapBoundaryExcess b (n j) (K j) / mapBoundaryComplement b - 1) :
    let s := fun j => mapBoundaryExcess b (n j) (K j) / mapBoundaryComplement b
    let law := fun j => lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2
    Tendsto s atTop atTop ∧
    RowConvergesInProbability law
      (fun _ a => (lukaMaximum a.val.val.val : ℝ) ^ 2 / lukaSquares a.val.val.val) 1 ∧
    RowConvergesInProbability law
      (fun j a => (lukaMaximum a.val.val.val : ℝ) / positiveRowScale (s j)) 1 := by
  intro s law
  have ht : CondensationTail (mapMobileTheta q) ρ β := by
    refine ⟨hβ, hβ₃, ?_, htail⟩
    have hl := (htail 1 one_pos).eventually_const_lt (by norm_num : (0 : ℝ) < 1 ^ (-β))
    filter_upwards [hl] with k hk
    have hk' : (0 : ℝ) < (mapMobileTheta q k : ℝ) * (ρ : ℝ)^k := by
      by_contra! hz
      have hzero : (mapMobileTheta q k : ℝ) * (ρ : ℝ)^k = 0 :=
        le_antisymm hz (by positivity)
      simp [hzero] at hk
    by_contra! hz
    have hz' : (mapMobileTheta q k : ℝ) = 0 := by
      exact_mod_cast le_antisymm hz (by positivity)
    simp [hz'] at hk'
  have hm : mapBoundaryMean b ≠ 0 := by
    have hd := (nonnegative_boundary_proportions b hst.1.2.2.1).1.1
    change 0 < lukaNonleafMass b.law / mapBoundaryMean b at hd
    exact fun hz => by rw [hz, div_zero] at hd; exact (lt_irrefl _ hd)
  have hth (hf : FiniteSecondMoment b.law) :
      CondensationThreshold β (lukaNonleafVariance b.law) (fun j => n j - K j)
        (fun j => lukaLeafDeviation b.law (n j) (K j) / lukaComplement b.law - 1) := by
    obtain ⟨c, hc, htail⟩ := hthreshold hf
    refine ⟨c, (mapNonleafVariance_eq b hm).symm ▸ hc, ?_⟩
    filter_upwards [htail] with j hj
    rw [Nat.cast_sub (h j).2.1]
    exact hj
  obtain ⟨_, _, hD, hM⟩ := theorem_4_4_iii_proof (mapMobileTheta q) n K h ρ b α β L r
    hn (by simp [mapMobileTheta]) hst hr hdev ht hth
  exact ⟨(length_div_positive_scale_sq b hst hr hn hdev).1, hD, hM⟩

/-- The maximum face half-degree of an excursion is one plus the
maximum increment. -/
theorem excursionProfile_sup_eq {n K : ℕ} (a : LukaExcursion n K) (hn : 2 ≤ n) :
    ((excursionProfile a).sup : ℤ) - 1 = lukaMaximum a.val.val.val := by
  let w := a.val.val.val
  have hw := a.val.val.property
  have hlen : w.length = n := hw.1
  have hne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hm : w.max? ≠ none := fun h => hne (List.max?_eq_none_iff.mp h)
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hm
  have hz' : z = lukaMaximum w := by simp [lukaMaximum, hz]
  have hspec := List.max?_eq_some_iff.mp hz
  have hz0 : 0 ≤ z := by
    by_contra! h
    have he (k : ℤ) (hk : k ∈ w) : k = -1 := by
      have hh := hw.2.1 k hk
      have hkz := hspec.2 k hk
      omega
    have hs : w.sum = -1 := hw.2.2
    have hr := List.eq_replicate_of_mem he
    rw [hr, List.sum_replicate_int, hlen] at hs
    omega
  have hsup : (excursionProfile a).sup = (z + 1).toNat := by
    apply le_antisymm
    · apply Multiset.sup_le.mpr
      intro k hk
      change k ∈ wordProfile w at hk
      obtain ⟨v, hv, rfl⟩ :=
        List.mem_map.mp (Multiset.mem_coe.mp (Multiset.mem_filter.mp hk).1)
      exact Int.toNat_le_toNat (by have := hspec.2 v hv; omega)
    · apply Multiset.le_sup
      change (z + 1).toNat ∈ wordProfile w
      exact Multiset.mem_filter.mpr
        ⟨Multiset.mem_coe.mpr (List.mem_map.mpr ⟨z, hspec.1, rfl⟩), by omega⟩
  change ((excursionProfile a).sup : ℤ) - 1 = lukaMaximum w
  rw [← hz', hsup, Int.toNat_of_nonneg (by omega)]
  omega

/-- Transport concentration of the two maximum-based observables to
the Boltzmann all-face profile. -/
theorem condensation_observables_to_maps {q : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (hn : ∀ j, 2 ≤ n j) (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    (h : CompatibleLukaSizes (mapMobileTheta q) n K) {s : ℕ → ℝ}
    (hD : RowConvergesInProbability
      (fun j => lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2)
      (fun _ a => (lukaMaximum a.val.val.val : ℝ)^2 / lukaSquares a.val.val.val) 1)
    (hM : RowConvergesInProbability
      (fun j => lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2)
      (fun j a => (lukaMaximum a.val.val.val : ℝ) / positiveRowScale (s j)) 1) :
    let p := fun j => boltzmannMapPMF q (n j) (K j) (hZ j)
    RowConvergesInProbability p (fun _ M =>
      (((mapHalfDegrees M.val).sup : ℝ) - 1)^2 / (profileMoment (mapHalfDegrees M.val) + 1)) 1 ∧
    RowConvergesInProbability p (fun j M =>
      (((mapHalfDegrees M.val).sup : ℝ) - 1) / positiveRowScale (s j)) 1 := by
  intro p
  have ht (f : ℕ → Multiset ℕ → ℝ) (hf : RowConvergesInProbability
      (fun j => lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2)
      (fun j a => f j (excursionProfile a)) 1) :
      RowConvergesInProbability p (fun j M => f j (mapHalfDegrees M.val)) 1 := by
    intro δ hδ
    refine (hf δ hδ).congr fun j => ?_
    let S : Set (Multiset ℕ) := {d | δ < |f j d - 1|}
    have he := congrArg (fun μ : PMF (Multiset ℕ) => μ.toOuterMeasure S)
      (boltzmann_profile_eq_excursion q (hn j) (hZ j))
    simp only [PMF.toOuterMeasure_map_apply] at he
    exact he.symm
  have hsup (j : ℕ) (a : LukaExcursion (n j) (K j)) :
      ((excursionProfile a).sup : ℝ) - 1 = (lukaMaximum a.val.val.val : ℝ) := by
    exact_mod_cast excursionProfile_sup_eq a (hn j)
  constructor
  · apply ht (fun _ d => ((d.sup : ℝ) - 1)^2 / (profileMoment d + 1))
    intro δ hδ
    refine (hD δ hδ).congr fun j => ?_
    congr 1
    ext a
    have hh : profileMoment (excursionProfile a) + 1 = lukaSquares a.val.val.val := by
      change profileMoment (wordProfile a.val.val.val) + 1 = _
      rw [profileMoment_excursion, sub_add_cancel]
    simp only [mem_ofPred_eq, hsup, hh]
  · apply ht (fun j d => ((d.sup : ℝ) - 1) / positiveRowScale (s j))
    intro δ hδ
    refine (hM δ hδ).congr fun j => ?_
    congr 1
    ext a
    simp only [mem_ofPred_eq, hsup]


/-- Removing the perimeter contribution from the factorial moment gives
vanishing normalized inner moment when it accounts for the full limit. -/
theorem sigma_div_tendsto_zero {m : ℕ → ℕ} (a : (j : ℕ) → BoundaryRow (m j))
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hsTop : Tendsto s atTop atTop)
    (hp : Tendsto (fun j => (a j).perimeterHalf / s j) atTop (𝓝 1))
    (hW : Tendsto (fun j => profileMoment ((a j).perimeterHalf ::ₘ (a j).inner) / s j ^ 2)
      atTop (𝓝 1)) :
    Tendsto (fun j => (a j).sigma / s j) atTop (𝓝 0) := by
  have hh := hW.sub ((hp.pow 2).sub (hp.mul (tendsto_inv_atTop_zero.comp hsTop)))
  norm_num only [one_pow, mul_zero, sub_zero, sub_self] at hh
  have hsquare : Tendsto (fun j => ((a j).sigma / s j) ^ 2) atTop (𝓝 0) := by
    refine hh.congr fun j => ?_
    simp only [Function.comp_apply, boundary_profileMoment]
    field_simp [(hs j).ne']
    ring
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsquare
  rw [Real.sqrt_zero] at ht
  exact ht.congr (fun j => Real.sqrt_sq (div_nonneg (a j).sigma_pos.le (hs j).le))

end BiconditionedTreesMaps.MapsCondensation
