module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
import BiconditionedTreesMaps.Proofs.CondensationStable
public import BiconditionedTreesMaps.Proofs.CondensationModerate
import BiconditionedTreesMaps.Proofs.CondensationWindows
import BGW.StableTrees.Attraction.CanonicalAttraction
import BGW.StableTrees.Attraction.GeneratingFunctionSource
import BGW.StableTrees.Attraction.TransformConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Condensation of the weighted bridge

Stable-scale inputs and total variation estimates for the residual after deletion
of the first maximum.
-/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.OneLargeJump BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGW.StableTrees.Attraction BGW.StableTrees.Attraction.Norming
open BGW.StableTrees.Scalar BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.Condensation

local instance condensationStepProbability (p : PMF ℕ) :
    IsProbabilityMeasure (stepIntegerMeasure p) := by
  unfold stepIntegerMeasure
  infer_instance

private theorem stepIntegerMeasure_below_zero (p : PMF ℕ) :
    stepIntegerMeasure p {z : ℤ | z < 0} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.of_discrete)]
  have he : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
    ext k
    simp
  rw [he, measure_empty]

/-- On centered lattice laws, the normalized product sum has the normalized walk law. -/
theorem pi_map_centered_sum (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) (m a : ℝ) :
    (Measure.pi fun _ : Fin n => ν.map (fun k : ℤ => (k : ℝ) + (-m))).map
      (fun y => (∑ i, y i) / a) =
      TransformConvergence.centeredScaledWalk ν m a n := by
  let f : (Fin n → ℤ) → (Fin n → ℝ) := fun z i => (z i : ℝ) + (-m)
  rw [← Measure.pi_map_pi (μ := fun _ : Fin n => ν)
    (f := fun _ : Fin n => fun k : ℤ => (k : ℝ) + (-m))
    (fun _ => (measurable_of_countable _).aemeasurable)]
  change ((Measure.pi fun _ : Fin n => ν).map f).map _ = _
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _),
    TransformConvergence.centeredScaledWalk_eq_map,
    BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic.intWalk_eq_map_sum,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext z
  simp only [Function.comp_apply, f, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Stable attraction implies tightness of finite products at the attracting scale. -/
theorem stable_product_sum_tight (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ m : ℝ} {a : ℕ → ℝ} (ha : IsStableAttracted ν θ m a) :
    ∀ τ > (0 : ℝ), ∃ A : ℝ, ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => ν.map (fun k : ℤ => (k : ℝ) + (-m))).real
        {y | A * a n < |∑ i, y i|} ≤ τ := by
  obtain ⟨Q, -, hQ⟩ := ha.tendsto_centeredScaledWalkProb
  obtain ⟨N, hN⟩ := ha.pos
  intro τ hτ
  let F : ℕ → Set ℝ := fun K => {y : ℝ | (K : ℝ) ≤ |y|}
  have hclosed (K : ℕ) : IsClosed (F K) :=
    isClosed_le continuous_const continuous_abs
  have hinter : (⋂ K, F K) = ∅ := by
    ext y
    simp only [mem_iInter, F, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    obtain ⟨K, hK⟩ := exists_nat_gt |y|
    exact fun h => (not_le_of_gt hK) (h K)
  have hsmall : Tendsto (fun K => (Q : Measure ℝ) (F K)) atTop (𝓝 0) := by
    simpa only [hinter, measure_empty, Function.comp_def] using
      (tendsto_measure_iInter_atTop (μ := (Q : Measure ℝ)) (s := F)
        (fun K => (hclosed K).measurableSet.nullMeasurableSet)
        (by
          intro i j hij y hy
          exact (show (i : ℝ) ≤ j from Nat.cast_le.mpr hij).trans hy)
        ⟨0, measure_ne_top _ _⟩)
  obtain ⟨K, hK⟩ := (hsmall.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hτ))).exists
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ (hclosed K)
  have hev := eventually_lt_of_limsup_lt (hlim.trans_lt hK)
  refine ⟨K, ?_⟩
  filter_upwards [hev, eventually_ge_atTop N] with n hn hnN
  let P := Measure.pi fun _ : Fin n => ν.map (fun k : ℤ => (k : ℝ) + (-m))
  have hre : (TransformConvergence.centeredScaledWalkProb ν m a n : Measure ℝ)
      (F K) = P ((fun y : Fin n → ℝ => (∑ i, y i) / a n) ⁻¹' F K) := by
    change TransformConvergence.centeredScaledWalk ν m (a n) n (F K) = _
    rw [← pi_map_centered_sum, Measure.map_apply (by fun_prop) (hclosed K).measurableSet]
  have hsub : {y : Fin n → ℝ | (K : ℝ) * a n < |∑ i, y i|} ⊆
      (fun y : Fin n → ℝ => (∑ i, y i) / a n) ⁻¹' F K := by
    intro y hy
    change (K : ℝ) ≤ |(∑ i, y i) / a n|
    rw [abs_div, abs_of_pos (hN n hnN), le_div_iff₀ (hN n hnN)]
    exact hy.le
  apply (ENNReal.toReal_le_of_le_ofReal hτ.le)
  exact (measure_mono hsub).trans (hre ▸ hn.le)

/-- The stable lattice local limit yields a uniform bound on centered unit windows. -/
theorem stable_product_sum_concentration (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ : ℝ} {a : ℕ → ℝ} (hint : Integrable (fun k : ℤ => (k : ℝ)) ν)
    (hspan : HasSpan ν 1) (ha : IsStableAttracted ν θ (mean ν) a) (hmono : Monotone a) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ,
      (Measure.pi fun _ : Fin n => ν.map (fun k : ℤ => (k : ℝ) + (-mean ν))).real
        {y | ∑ i, y i ∈ Ioc x (x + 1)} ≤ C / a n := by
  obtain ⟨C, -, hC⟩ := exists_stableDensity_le (α := θ)
  obtain ⟨N, hN⟩ := AbstractLaw.llt_abstract ν hint (not_isLatticeLaw_of_hasSpan_one hspan)
    hmono ha zero_lt_one
  obtain ⟨N', hN'⟩ := ha.pos
  refine ⟨C + 1, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop N'] with n hn hn'
  intro x
  rw [pi_centered_real_Ioc_eq_intWalkProb, le_div_iff₀ (hN' n hn')]
  have h := (abs_le.mp (hN n hn (⌊x + n * mean ν⌋ + 1))).2
  rw [mul_comm]
  linarith [(abs_le.mp (hC ((((⌊x + n * mean ν⌋ + 1 : ℤ) : ℝ) - n * mean ν) / a n))).2]

/-- Express both laws in the total variation distance using the centered boundary lattice. -/
theorem deletedBridge_tv_eq (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (n : ℕ) :
    tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1)) =
    tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n =>
        (stepIntegerMeasure bd.law).map (fun k : ℤ => (k : ℝ) + (-mean (stepIntegerMeasure bd.law))))
        {y | ∑ i, y i ∈ Ioc (endpointDeviation bd.law x n - 1) (endpointDeviation bd.law x n)}).map
      (alSwapDrop n))
      (Measure.pi fun _ : Fin (n - 1) =>
        (stepIntegerMeasure bd.law).map (fun k : ℤ => (k : ℝ) + (-mean (stepIntegerMeasure bd.law)))) := by
  rw [deletedBridgeLaw_eq_alSwapDrop_cond h ρ bd n, centeredIncrementLaw_eq_map_stepIntegerMeasure]
  congr 1
  unfold centeredStepProduct
  congr 1
  funext i
  change ((bd.law.map (fun k : ℕ => (k : ℝ))).map
    (fun z : ℝ => z - mean (stepIntegerMeasure bd.law))).toMeasure = _
  rw [PMF.map_comp, ← centeredIncrementLaw_eq_map_stepIntegerMeasure,
    ← PMF.toMeasure_map bd.law (f := (fun z : ℝ => z - mean (stepIntegerMeasure bd.law)) ∘
      (fun k : ℕ => (k : ℝ))) (by fun_prop),
    centeredIncrementLaw]
  congr 1
  funext k
  simp only [Function.comp_apply]
  ring

private theorem threshold_div_norming {e a r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun n => a n / r n) atTop (𝓝 1))
    (he : Tendsto (fun n => e n / r n) atTop atTop) :
    Tendsto (fun n => (e n - 1) / a n) atTop atTop := by
  rw [Filter.tendsto_atTop] at he ⊢
  intro b
  let B := max b 0
  filter_upwards [he (2 * B + 1), hr.eventually_ge_atTop 1,
    hratio.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2))] with n hen hrn han
  have hrp : 0 < r n := by linarith
  have hap : 0 < a n := (div_pos_iff_of_pos_right hrp).mp han.1
  have hB : 0 ≤ B := le_max_right _ _
  have hau : a n ≤ 2 * r n := (div_le_iff₀ hrp).mp han.2.le
  have hel : (2 * B + 1) * r n ≤ e n := (le_div_iff₀ hrp).mp hen
  apply (le_max_left b 0).trans
  apply (le_div_iff₀ hap).mpr
  calc
    B * a n ≤ B * (2 * r n) := mul_le_mul_of_nonneg_left hau hB
    _ ≤ e n - 1 := by linarith

private theorem centered_tv_tendsto_of_eventually (w : ℕ → ℝ≥0) (x : ℕ → ℕ)
    (h : CompatibleBridges w x) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (htv : ∀ τ > (0 : ℝ), ∀ᶠ n in atTop,
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n =>
        (stepIntegerMeasure bd.law).map (fun k : ℤ => (k : ℝ) + (-mean (stepIntegerMeasure bd.law))))
        {y | ∑ i, y i ∈ Ioc (endpointDeviation bd.law x n - 1) (endpointDeviation bd.law x n)}).map
        (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) =>
          (stepIntegerMeasure bd.law).map (fun k : ℤ => (k : ℝ) + (-mean (stepIntegerMeasure bd.law)))) ≤ τ) :
    Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [htv (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg,
    deletedBridge_tv_eq w x h ρ bd n]
  linarith

/-- Proposition 3.6 in the stable, infinite-variance regime with tail exponent below three. -/
theorem deletedBridge_tv_tendsto_stable (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (hspan : WeightSpanOne w) (hst : BoundaryStableStep bd.law α L)
    (hr : StableNorming bd.law α L r)
    (hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop)
    (htail : CondensationTail w ρ β) (hβ : β < 3) (hfin : ¬ FiniteSecondMoment bd.law) :
    Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0) := by
  let ν := stepIntegerMeasure bd.law
  let a := norming ν α
  obtain ⟨_, hreg⟩ := boundary_isLocalRegVaryStepLaw bd htail
  obtain ⟨hα, _, hint, _, hgf⟩ := hst.1
  have hrL := hr.2
  rw [ite_eq_right hfin] at hrL
  have hnat := stepIntegerMeasure_below_zero bd.law
  have hattr : IsStableAttracted ν α (mean ν) r :=
    hgf.isStableAttracted hnat hα (fun _ => hfin) hr.1 hrL
  have ha : IsStableAttracted ν α (mean ν) a :=
    locallimit_i ν hreg.skipFree hint ⟨r, hattr⟩
  have hmono : Monotone a := (locallimit_ii ν hreg.skipFree hint ⟨r, hattr⟩).1
  have haTop := TransformConvergence.tendsto_atTop ν ha
  have hd := threshold_div_norming hr.1 (norming_isEquivalent ν hreg.skipFree hint hattr) hdev
  have htv := hreg.tvDist_swapDrop_moderate (show β - 1 < 2 by linarith)
    (γ := -mean ν) (show (∫ k : ℤ, (k : ℝ) ∂ν) = - -mean ν by simp [mean])
    haTop (stable_product_sum_tight ν ha)
    (stable_product_sum_concentration ν hint (boundary_hasSpan bd hspan) ha hmono) hd
  apply centered_tv_tendsto_of_eventually w x h ρ bd
  intro τ hτ
  filter_upwards [htv τ hτ] with n hn
  simpa only [sub_add_cancel] using hn _ le_rfl

/-- Proposition 3.6 for endpoints with an eventual positive linear lower bound on their excess. -/
theorem deletedBridge_tv_tendsto_linear (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (β : ℝ) (htail : CondensationTail w ρ β)
    (hd : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ endpointDeviation bd.law x n) :
    Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0) := by
  let ν := stepIntegerMeasure bd.law
  obtain ⟨_, hreg⟩ := boundary_isLocalRegVaryStepLaw bd htail
  obtain ⟨ε, hε, hd⟩ := hd
  have hd' : ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, δ * (n : ℝ) ≤ endpointDeviation bd.law x n - 1 := by
    refine ⟨ε / 2, by positivity, ?_⟩
    filter_upwards [hd, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / ε)]
      with n hn hn'
    have hmul := (div_le_iff₀ hε).mp hn'
    linarith
  have htv := hreg.tvDist_swapDrop_linear_of_eventually_ge
    (γ := -mean ν) (show (∫ k : ℤ, (k : ℝ) ∂ν) = - -mean ν by simp [mean]) hd'
  apply centered_tv_tendsto_of_eventually w x h ρ bd
  intro τ hτ
  filter_upwards [htv τ hτ] with n hn
  simpa only [sub_add_cancel] using hn _ le_rfl

private theorem finiteSecondMoment_of_index_gt_two (p : PMF ℕ)
    {θ : ℝ} {L : ℝ → ℝ} (hν : IsLocalRegVaryStepLaw (stepIntegerMeasure p) θ L)
    (hθ : 2 < θ) : FiniteSecondMoment p := by
  apply (nonnegative_moment_of_local hν two_pos hθ).congr
  change ∀ᵐ k : ℤ ∂stepIntegerMeasure p, (max (k : ℝ) 0) ^ (2 : ℝ) = (k : ℝ) ^ 2
  rw [ae_iff]
  apply measure_mono_null _ (stepIntegerMeasure_below_zero p)
  intro k hk
  by_contra! h
  have hk0 : 0 ≤ k := le_of_not_gt h
  exact hk (by rw [max_eq_left (Int.cast_nonneg hk0), Real.rpow_two])

private theorem sqrt_threshold_shift {θ σ₂ : ℝ} {e : ℕ → ℝ} (hθ : 2 < θ) (hσ : 0 < σ₂)
    (h : CondensationThreshold (θ + 1) σ₂ id e) :
    ∃ c : ℝ, (θ - 2) * σ₂ < c ∧
      ∀ᶠ n : ℕ in atTop, lowerEndpoint c n ≤ e n - 1 := by
  obtain ⟨C, hC, hE⟩ := h
  have hc' : (θ - 2) * σ₂ < C := by convert hC using 1; ring
  obtain ⟨c, hc, hcC⟩ := exists_between hc'
  have hc0 := (mul_pos (sub_pos.mpr hθ) hσ).trans hc
  have hd : 0 < Real.sqrt C - Real.sqrt c :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hc0.le hcC)
  have hlim : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n)) atTop atTop := by
    have hh := lowerEndpoint_tendsto_atTop (c := 1) zero_lt_one
    unfold lowerEndpoint at hh
    simpa only [one_mul] using hh
  have hbig := (hlim.const_mul_atTop hd).eventually_ge_atTop 1
  refine ⟨c, hc, ?_⟩
  filter_upwards [hbig, hE] with n hn hnE
  change lowerEndpoint C n ≤ e n at hnE
  have hfac (u : ℝ) (hu : 0 ≤ u) :
      lowerEndpoint u n = Real.sqrt u * Real.sqrt ((n : ℝ) * Real.log n) := by
    unfold lowerEndpoint
    rw [mul_assoc, Real.sqrt_mul hu]
  rw [hfac C (hc0.trans hcC).le] at hnE
  rw [hfac c hc0.le]
  linarith only [hn, hnE]

private theorem centered_tail_negligible (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ : ℝ} {L : ℝ → ℝ} (hν : IsLocalRegVaryStepLaw ν θ L) (hθ : 2 < θ)
    (hm : 0 ≤ mean ν) {d : ℕ → ℝ}
    (hd : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) ≤ d n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (ν.map (fun k : ℤ => (k : ℝ) + (-mean ν))).real (Ioi (δ * d n))) atTop (𝓝 0) := by
  obtain ⟨p, hp₂, hpθ⟩ := exists_between hθ
  have hp : 0 < p := by linarith
  have hI := nonnegative_moment_of_local hν hp hpθ
  let D := ∫ k : ℤ, (max (k : ℝ) 0) ^ p ∂ν
  let r := p / 2 - 1
  have hr : 0 < r := by dsimp [r]; linarith
  have hlim := ((tendsto_rpow_neg_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D / δ ^ p)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  · filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpos := Real.sqrt_pos.mpr hnR
    have hmon := Set.Ioi_subset_Ioi (mul_le_mul_of_nonneg_left hdn hδ.le)
    have htail := translated_tail_le_of_moment hm hp.le hI (mul_pos hδ hpos)
    calc
      _ ≤ (n : ℝ) * (D / (δ * Real.sqrt n) ^ p) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono hmon).trans htail) hnR.le
      _ = _ := by
        dsimp [Function.comp_def, r]
        rw [Real.mul_rpow hδ.le hpos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hnR.le,
          show 1 / 2 * p = p / 2 by ring, show -(p / 2 - 1) = 1 - p / 2 by ring,
          Real.rpow_sub hnR, Real.rpow_one]
        ring

private theorem product_pred_tight (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {a : ℕ → ℝ} (hmono : Monotone a) (ha : IsStableAttracted ν 2 (mean ν) a) :
    ∀ τ > (0 : ℝ), ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => ν.map (fun k : ℤ => (k : ℝ) + (-mean ν))).real
        {y | A * a n < |∑ i, y i|} ≤ τ := by
  intro τ hτ
  obtain ⟨A, hA⟩ := stable_product_sum_tight ν ha τ hτ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hA
  obtain ⟨N', hN'⟩ := ha.pos
  refine ⟨max A 1, ?_⟩
  filter_upwards [eventually_ge_atTop (max N N' + 1)] with n hn
  have hnN : N ≤ n - 1 := by have := le_max_left N N'; omega
  have hnN' : N' ≤ n - 1 := by have := le_max_right N N'; omega
  apply (measureReal_mono ?_).trans (hN _ hnN)
  intro y hy
  exact lt_of_le_of_lt (by
    calc
      A * a (n - 1) ≤ max A 1 * a (n - 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hN' _ hnN').le
      _ ≤ max A 1 * a n := mul_le_mul_of_nonneg_left (hmono (Nat.sub_le _ _))
        (zero_le_one.trans (le_max_right _ _))) hy

/-- Uniform local ratio above the finite-variance threshold. The linear part uses
the library's linear big-jump estimate. The sublinear part uses the truncated tilt. -/
theorem finiteVariance_window_sum_ratio (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ : ℝ} {L : ℝ → ℝ} (hν : IsLocalRegVaryStepLaw ν θ L) (hθ : 2 < θ)
    (hm : 0 ≤ mean ν) (hvar : 0 < variance ν)
    (h₂ : Integrable (fun k : ℤ => (k : ℝ) ^ 2) ν)
    {c : ℝ} (hc : (θ - 2) * variance ν < c) {a d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop)
    (had : Tendsto (fun n => a n / d n) atTop (𝓝 0))
    (ha : IsStableAttracted ν 2 (mean ν) a) (hmono : Monotone a)
    (hmin : ∀ᶠ n : ℕ in atTop, lowerEndpoint c n ≤ d n) :
    ∀ τ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      |(Measure.pi fun _ : Fin n => ν.map (fun k : ℤ => (k : ℝ) + (-mean ν))).real
        {y | (∑ i, y i) ∈ Ioc x (x + 1)} /
        ((n : ℝ) * (ν.map (fun k : ℤ => (k : ℝ) + (-mean ν))).real (Ioc x (x + 1))) - 1| ≤ τ := by
  let ρ := ν.map (fun k : ℤ => (k : ℝ) + (-mean ν))
  let : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (ν.map _))
  have hmean : (∫ k : ℤ, (k : ℝ) ∂ν) = - -mean ν := by simp [mean]
  have hc0 := (mul_pos (sub_pos.mpr hθ) hvar).trans hc
  have hdsqrt : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) ≤ d n :=
    (eventually_lowerEndpoint_ge_sqrt hc0).mp (hmin.mono fun _ h h' => h'.trans h)
  obtain ⟨δ, hδ, hδhalf, hsmall⟩ := finiteVariance_small_max_window ν hν hθ hm hvar h₂ hc
  obtain ⟨K, hK, hfar⟩ := window_comparison (-mean ν) δ hν.one_lt hν.pos hν.measurable
    hν.slowlyVarying hν.local_asymp (translatedStepLaw_real_Ioc ν (-mean ν))
    hδ (hδhalf.trans (by norm_num))
  intro τ hτ
  let η := min (τ / (3 + K)) 1
  have hη : 0 < η := lt_min (div_pos hτ (by positivity)) zero_lt_one
  have hητ : (3 + K) * η ≤ τ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  obtain ⟨A, hA⟩ := product_pred_tight ν hmono ha η hη
  let A' := max A 1
  have hA' : 0 < A' := zero_lt_one.trans_le (le_max_right _ _)
  have hnear := hν.window_ratio (-mean ν) hd had A' hA' η hη
  have htail := (centered_tail_negligible ν hν hθ hm hdsqrt hδ).eventually_le_const hη
  have hratio := had.const_mul A'
  rw [mul_zero] at hratio
  have hratio' := hratio.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ := ha.pos
  filter_upwards [hmin, hsmall η hη, hd.eventually_forall_ge_atTop hfar, hnear, hA, htail, hratio',
    hν.window_pos (-mean ν) hd, hν.window_sum_ratio_linear hmean 1 zero_lt_one τ hτ,
    hd.eventually_gt_atTop 0, eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)]
    with n hn hsmalln hfarn hnearn hAn htailn hratn hwinn hlin hdn han hn0
  intro x hx
  by_cases hxn : x ≤ n
  · have hscale : A' * a n ≤ (1 / 2) * x := by
      rw [← mul_div_assoc] at hratn
      have hh := (div_le_iff₀ hdn).mp hratn
      exact hh.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
    have hcut : δ * x + A' * a n ≤ x := by
      linarith only [hscale, mul_le_mul_of_nonneg_right hδhalf (hdn.trans_le hx).le]
    have htight : (Measure.pi fun _ : Fin (n - 1) => ρ).real
          {y | A' * a n < |∑ i, y i|} ≤ η :=
      (measureReal_mono (fun _ hy => lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN n han).le) hy)).trans hAn
    have hmax : ((n - 1 : ℕ) : ℝ) * ρ.real (Ioi (δ * x)) ≤ η := by
      have hm' := measureReal_mono (μ := ρ) (Ioi_subset_Ioi (mul_le_mul_of_nonneg_left hx hδ.le))
      refine le_trans ?_ htailn
      exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) hm' measureReal_nonneg (Nat.cast_nonneg _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    have hbd := window_sum_bounds ρ x (δ * x) (A' * a (j + 1)) η K hcut hη.le
      (min_le_right _ _) hK.le (fun s hs => hnearn x s hx hs) (hfarn x hx)
      htight hmax (hwinn x hx) (hsmalln x (hn.trans hx) hxn)
    exact hbd.trans hητ
  · exact hlin x (by simpa using (le_of_not_ge hxn : (n : ℝ) ≤ x))

/-- Proposition 3.6 in the finite-variance regime above the logarithmic threshold. -/
theorem deletedBridge_tv_tendsto_finiteVariance
    (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (hm : 0 ≤ mean (stepIntegerMeasure bd.law))
    (hr : StableNorming bd.law α L r)
    (hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop)
    (htail : CondensationTail w ρ β) (hβ : 3 < β) (h₂ : FiniteSecondMoment bd.law)
    (hthreshold : CondensationThreshold β (variance (stepIntegerMeasure bd.law)) id
      (endpointDeviation bd.law x)) :
    Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0) := by
  let ν := stepIntegerMeasure bd.law
  let a := norming ν 2
  let d := fun n => endpointDeviation bd.law x n - 1
  let Q := ν.map (fun k : ℤ => (k : ℝ) + (-mean ν))
  let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (ν.map _))
  obtain ⟨_, hreg⟩ := boundary_isLocalRegVaryStepLaw bd htail
  have hθ : 2 < β - 1 := by linarith
  have hrf := hr.2
  rw [ite_eq_left h₂] at hrf
  have hvar : 0 < variance ν := by
    obtain ⟨n, hra, hn⟩ := ((hr.1.eventually_gt_atTop 0).and
      (eventually_gt_atTop (0 : ℕ))).exists
    rw [hrf n hn] at hra
    have hh := (Real.sqrt_pos.mp hra)
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn) (by norm_num))) hh
  have hattr := CanonicalAttraction.isStableAttracted_of_finiteVariance (ν := ν) hreg.integrable h₂ hvar
  have hmono : Monotone a := (locallimit_ii ν hreg.skipFree hreg.integrable ⟨a, hattr⟩).1
  have hratio : Tendsto (fun n => a n / r n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hr.1.eventually_gt_atTop 0] with n hn hn'
    change 1 = norming ν 2 n / r n
    rw [norming_eq_sqrt_variance h₂, ← hrf n hn, div_self hn'.ne']
  have hda := threshold_div_norming hr.1 hratio hdev
  have had : Tendsto (fun n => a n / d n) atTop (𝓝 0) :=
    hda.inv_tendsto_atTop.congr fun n => inv_div (d n) (a n)
  obtain ⟨c, hc, hmin⟩ := sqrt_threshold_shift hθ hvar
    (by simpa only [sub_add_cancel] using hthreshold)
  have hc0 := (mul_pos (sub_pos.mpr hθ) hvar).trans hc
  have hd : Tendsto d atTop atTop :=
    tendsto_atTop_mono' _ hmin (lowerEndpoint_tendsto_atTop hc0)
  have hdsqrt : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) ≤ d n :=
    (eventually_lowerEndpoint_ge_sqrt hc0).mp (hmin.mono fun _ h h' => h'.trans h)
  have h26 := finiteVariance_window_sum_ratio ν hreg hθ hm hvar h₂ hc hd had hattr hmono hmin
  have h32 : ∀ A > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, d n ≤ x → |y| ≤ A * a n →
      1 - Q.real (Ioc (x - y) (x - y + 1)) / Q.real (Ioc x (x + 1)) ≤ τ := by
    intro A hA τ hτ
    filter_upwards [hreg.window_ratio (-mean ν) hd had A hA τ hτ] with n hn
    intro x y hx hy
    linarith only [(abs_le.mp (hn x y hx hy)).1]
  have htail : Tendsto (fun n : ℕ => (n : ℝ) * Q.real (Ioi (d n))) atTop (𝓝 0) := by
    simpa only [one_mul] using centered_tail_negligible ν hreg hθ hm hdsqrt one_pos
  obtain ⟨N, hN⟩ := hattr.pos
  have htv := al_criterion Q d d a ((eventually_ge_atTop N).mono hN) hda h26 h32
    (product_pred_tight ν hmono hattr) (hreg.tail_shift (-mean ν) hd had htail)
  apply centered_tv_tendsto_of_eventually w x h ρ bd
  intro τ hτ
  filter_upwards [htv τ hτ] with n hn
  simpa only [d, sub_add_cancel] using hn (d n) (max_self (d n)).le

end BiconditionedTreesMaps.Condensation

namespace BiconditionedTreesMaps

open Condensation

/-- Proposition 3.6, `prop:dTV`. The centered increments after deleting the first
maximum converge in total variation to the independent centered boundary steps. -/
theorem proposition_3_6_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop)
    (_htail : CondensationTail w ρ β)
    (_hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (variance (stepIntegerMeasure bd.law)) id
        (endpointDeviation bd.law x)) :
    Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0) := by
  obtain ⟨_, hreg⟩ := boundary_isLocalRegVaryStepLaw bd _htail
  have : IsProbabilityMeasure (stepIntegerMeasure bd.law) := by
    unfold stepIntegerMeasure
    infer_instance
  rcases lt_or_gt_of_ne _htail.2.1 with hβ | hβ
  · exact deletedBridge_tv_tendsto_stable w x h ρ bd α β L r _hspan _hst _hr _hdev _htail hβ
      (not_integrable_sq_of_index_lt_two hreg (by linarith))
  · have hfin := finiteSecondMoment_of_index_gt_two bd.law hreg (by linarith)
    exact deletedBridge_tv_tendsto_finiteVariance w x h ρ bd α β L r _hst.1.2.2.2.1.le
      _hr _hdev _htail hβ hfin (_hthreshold hfin)

end BiconditionedTreesMaps
