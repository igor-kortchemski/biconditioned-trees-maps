module

public import BiconditionedTreesMaps.Proofs.MapsCondensationProfiles
public import BiconditionedTreesMaps.Proofs.MapsCondensationExceptional

/-! CRT convergence for biconditioned Boltzmann maps in the condensation regime. -/

public section

set_option autoImplicit false

open BGW.Analysis.RegularVariation BGW.MetricMeasure
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

namespace MapsCondensation

open MapsTransfer

/-- The profile mixture converges to the CRT under the scalar condensation
estimates and vanishing probability of fewer than two nondigons. -/
theorem tree_of_condensationData (hTree : MapTreeLimit)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    (hK : Tendsto K atTop atTop) (hF : Tendsto (fun j => n j - K j) atTop atTop)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hsTop : Tendsto s atTop atTop)
    (hD : RowConvergesInProbability (fun j => boltzmannMapPMF q (n j) (K j) (hZ j))
      (fun j M => (((mapHalfDegrees M.val).sup : ℝ) - 1) / s j) 1)
    (hQ : RowConvergesInProbability (fun j => boltzmannMapPMF q (n j) (K j) (hZ j))
      (fun _ M => (((mapHalfDegrees M.val).sup : ℝ) - 1)^2 /
        (profileMoment (mapHalfDegrees M.val) + 1)) 1)
    (hgood : Tendsto (fun j => (boltzmannMapPMF q (n j) (K j) (hZ j)).toOuterMeasure
      {M | ¬ HasTwoNondigons (mapHalfDegrees M.val)}) atTop (𝓝 0)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j) (Real.sqrt (2 * s j))⁻¹) atTop (𝓝 crtLaw) := by
  classical
  let P (j : ℕ) := boltzmannMapPMF q (n j) (K j) (hZ j)
  let f (j : ℕ) (d : Multiset ℕ) := ((d.sup : ℝ) - 1) / s j
  let g (d : Multiset ℕ) := ((d.sup : ℝ) - 1)^2 / (profileMoment d + 1)
  let b (d : Multiset ℕ) : ℝ := if HasTwoNondigons d then 0 else 1
  let E (j : ℕ) (d : Multiset ℕ) := max (max |f j d - 1| |g d - 1|) (b d)
  have he (j : ℕ) (d : Multiset ℕ) : 0 ≤ E j d :=
    (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hsmall : RowConvergesInProbability P (fun j M =>
      max |f j (mapHalfDegrees M.val) - 1| |g (mapHalfDegrees M.val) - 1|) 0 := by
    apply probability_of_small_errors hD hQ
    intro δ hδ
    refine ⟨δ, hδ, δ, hδ, Eventually.of_forall fun j M h₁ h₂ => ?_⟩
    rw [sub_zero, abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))]
    exact max_le h₁ h₂
  have hb : RowConvergesInProbability P (fun _ M => b (mapHalfDegrees M.val)) 0 := by
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgood
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun j => measure_mono ?_)
    intro M hM hG
    change δ < |b (mapHalfDegrees M.val) - 0| at hM
    simp [b, hG, not_lt_of_ge hδ.le] at hM
  have hsmall' : RowConvergesInProbability P (fun j M => E j (mapHalfDegrees M.val)) 0 := by
    apply probability_of_small_errors hsmall hb
    intro δ hδ
    refine ⟨δ, hδ, δ, hδ, Eventually.of_forall fun j M h₁ h₂ => ?_⟩
    rw [sub_zero, abs_of_nonneg (he _ _)]
    have h₁' : max |f j (mapHalfDegrees M.val) - 1| |g (mapHalfDegrees M.val) - 1| ≤ δ :=
      le_trans (le_abs_self _) (by simpa only [sub_zero] using h₁)
    exact max_le h₁' (le_trans (le_abs_self _) (by simpa only [sub_zero] using h₂))
  let c (j : ℕ) := (Real.sqrt (2 * s j))⁻¹
  have hc (j : ℕ) : 0 < c j := by dsimp [c]; have := hs j; positivity
  apply tendsto_boltzmannMapLaw_of_profile_selections q n K hZ c hc
    (fun j d => E j d.val) (fun j d => he j d.val)
  · intro δ hδ
    refine (hsmall' δ hδ).congr fun j => ?_
    let S : Set (RealizedProfile (n j) (K j)) := {d | δ < |E j d.val - 0|}
    simpa only [S, Set.preimage_ofPred_eq, realizedProfile_val] using
      (PMF.toOuterMeasure_map_apply realizedProfile (P j) S).symm
  · intro u d hu herr
    have hmax : Tendsto (fun i => f (u i) (d i).val) atTop (𝓝 1) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [Real.dist_eq]
      exact squeeze_zero (fun _ => abs_nonneg _)
        (fun _ => (le_max_left _ _).trans (le_max_left _ _)) herr
    have hsq : Tendsto (fun i => g (d i).val) atTop (𝓝 1) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [Real.dist_eq]
      exact squeeze_zero (fun _ => abs_nonneg _)
        (fun _ => (le_max_right _ _).trans (le_max_left _ _)) herr
    have htwo : ∀ᶠ i in atTop, HasTwoNondigons (d i).val := by
      filter_upwards [herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
      by_contra hn
      have hh : b (d i).val ≤ E (u i) (d i).val := le_max_right _ _
      rw [show b (d i).val = 1 by simp [b, hn]] at hh
      exact (not_lt_of_ge hh) hi
    exact tree_uniformProfile hTree d (hK.comp hu) (hF.comp hu) (fun i => hs (u i))
      (hsTop.comp hu) hmax hsq (by simpa only [HasTwoNondigons] using htwo)

end MapsCondensation

open MapsCondensation MapsTransfer

/-- Theorem 5.4 (iii) (`thm:nongenstable`, `thm:nongenstable_condensation`), from the limit of maps with a large boundary. -/
theorem theorem_5_4_iii_of_tree (_hTree : MapTreeLimit)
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
        (v j ^ (-(1 : ℝ) / 2))) atTop (𝓝 crtLaw) := by
  intro v
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (_setup.compatible.and
    ((_setup.vertices.eventually_gt_atTop 0).and (_setup.faces.eventually_gt_atTop 0)))
  let f := fun j : ℕ => j + J
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat J
  let N := n ∘ f
  let H := K ∘ f
  have hrow (j : ℕ) : 0 < mapPartition q (N j) (H j) ∧ 0 < H j ∧ H j < N j := by
    obtain ⟨hz, hk, hF⟩ := hJ (f j) (by dsimp [f]; omega)
    exact ⟨hz, hk, by change K (f j) < n (f j); omega⟩
  let hZ (j : ℕ) := (hrow j).1
  have hlt (j : ℕ) : H j < N j := (hrow j).2.2
  have hn₂ (j : ℕ) : 2 ≤ N j := by have := (hrow j).2; omega
  have h := compatibleLukaSizes_of_mapPartition q N H (fun j => (hrow j).2.1) hlt hZ
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun j => (hlt j).le) (_setup.vertices.comp hf)
  have hH : Tendsto H atTop atTop := _setup.vertices.comp hf
  have hF : Tendsto (fun j => N j - H j) atTop atTop := _setup.faces.comp hf
  obtain ⟨hsTop, hQ, hD⟩ := condensation_excursion_estimates h b hN _stable _norming
    (_drift.comp hf) _hβ _hβ₃ _tail (by
      intro hh
      obtain ⟨c, hc, hbound⟩ := _threshold hh
      exact ⟨c, hc, hf.eventually hbound⟩)
  obtain ⟨hQ', hD'⟩ := condensation_observables_to_maps hn₂ hZ h hQ hD
  have hgood := tendsto_exceptional_profile hn₂ hlt hZ h hH hF b.radius_pos
    (by linarith : 0 < β) _tail _setup.nondigon
  let s j := mapBoundaryExcess b (N j) (H j) / mapBoundaryComplement b
  let t j := positiveRowScale (s j)
  have htpos (j : ℕ) : 0 < t j := by
    dsimp [t, positiveRowScale]
    split <;> positivity
  have htTop : Tendsto t atTop atTop := hsTop.congr' <| by
    filter_upwards [hsTop.eventually_gt_atTop 0] with j hj
    exact (ite_eq_left hj).symm
  have hconv := tree_of_condensationData _hTree q N H hZ hH hF htpos htTop hD' hQ' hgood
  have hv : ∀ᶠ j in atTop, v (f j) = 2 * t j := by
    filter_upwards [hsTop.eventually_gt_atTop 0] with j hj
    change 2 * mapBoundaryExcess b (N j) (H j) / mapBoundaryComplement b = 2 * t j
    rw [mul_div_assoc]
    simp only [t, s, positiveRowScale, ite_eq_left hj]
  constructor
  · have hh := hv.mono fun j hj => hj ▸ (mul_pos (by norm_num) (htpos j))
    change {j | 0 < v j} ∈ (atTop : Filter ℕ)
    rw [← map_add_atTop_eq_nat J]
    exact hh
  · apply (tendsto_add_atTop_iff_nat J).mp
    refine hconv.congr' (hv.mono fun j hj => ?_)
    change boltzmannMapLaw q (N j) (H j) (Real.sqrt (2 * t j))⁻¹ =
      boltzmannMapLaw q (N j) (H j) (v (f j) ^ (-(1 : ℝ) / 2))
    rw [hj, neg_div, Real.rpow_neg (mul_nonneg (by norm_num) (htpos j).le), Real.sqrt_eq_rpow]

/-- Theorem 5.4 (iii) (`thm:nongenstable`, `thm:nongenstable_condensation`). -/
theorem theorem_5_4_iii_proof (B : MapLaw) (_hIP : MapInvariancePrinciple B)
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
        (v j ^ (-(1 : ℝ) / 2))) atTop (𝓝 crtLaw) :=
  theorem_5_4_iii_of_tree _hIP.tree q n K _setup ρ b α β L r _stable _norming _drift _hβ _hβ₃ _tail _threshold

end BiconditionedTreesMaps
