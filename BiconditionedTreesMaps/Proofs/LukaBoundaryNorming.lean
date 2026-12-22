module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryBaseline
import BGW.Analysis.RegularVariation.SlowVariation

/-! Scale comparisons and an all-length baseline for boundary laws. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.StableTrees.Attraction
open BGW.Analysis.RegularVariation Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology Asymptotics

namespace BiconditionedTreesMaps.LukaBoundary
open LukaBoundaryCompress

theorem stepIntegerMeasure_natural (p : PMF ℕ) :
    stepIntegerMeasure p {z : ℤ | z < 0} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.of_discrete]
  have he : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
    ext k
    simp
  rw [he, measure_empty]

/-- At infinite variance, the source scale gives attraction with that same scale. -/
theorem isStableAttracted_of_boundaryNorming {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep p α L) (hr : StableNorming p α L r)
    (hfin : ¬ FiniteSecondMoment p) :
    letI : IsProbabilityMeasure (stepIntegerMeasure p) := stepIntegerMeasure_isProbability p
    IsStableAttracted (stepIntegerMeasure p) α (mean (stepIntegerMeasure p)) r := by
  let lukaBoundaryProbability : IsProbabilityMeasure (stepIntegerMeasure p) :=
    stepIntegerMeasure_isProbability p
  have hs := hr.2
  simp only [hfin, ↓reduceIte] at hs
  exact hst.1.2.2.2.2.isStableAttracted (stepIntegerMeasure_natural p) hst.1.1 (fun _ => hfin) hr.1 hs

private theorem abs_slowFactor_sublinear {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L) :
    Tendsto (fun x : ℝ => x ^ (1 - α) * |L x|) atTop (𝓝 0) := by
  let G (s : ℝ) :=
    (∑' k : ℕ, (w k : ℝ) * ((ρ : ℝ) * s) ^ k) /
      (∑' k : ℕ, (w k : ℝ) * (ρ : ℝ) ^ k)
  let F (x : ℝ) := |x ^ α * (G (1 - x⁻¹) - 1 + mean (stepIntegerMeasure bd.law) * x⁻¹)|
  have hG : Measurable G := by
    unfold G
    exact (Measurable.tsum (fun _ => by fun_prop)).div_const _
  have hFm : Measurable F := by unfold F; fun_prop
  have he : ∀ᶠ x in atTop, F x = |L x| := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ((inv_le_one₀ hx0).2 hx.le), sub_le_self _ (inv_nonneg.mpr hx0.le)⟩
    have hg : generatingFunction (stepIntegerMeasure bd.law) (1 - x⁻¹) = G (1 - x⁻¹) :=
      BGW.Probability.BridgeConvergence.generatingFunction_stepIntegerMeasure_tilt
        w ρ bd.mass_ne_zero bd.mass_ne_top hs
    dsimp only [F]
    rw [← hg, ← hst.1.2.2.2.2.slowFactor_eq hx]
  have hF : SlowlyVarying F := by
    intro c hc
    have hc' : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
    have h : Tendsto (fun x => |L (c * x) / L x|) atTop (𝓝 1) := by
      simpa only [abs_one] using (hst.1.2.2.2.2.slowlyVarying c hc).abs
    apply h.congr'
    filter_upwards [he, hc'.eventually he] with x hx hcx
    simp [hx, hcx, abs_div]
  have ht := SlowVariation.slow_rpow_neg_mul_tendsto_zero hFm (fun _ _ => abs_nonneg _) hF
    (sub_pos.mpr hst.1.1)
  rw [neg_sub] at ht
  exact ht.congr' (he.mono fun _ hx => by rw [hx])

/-- Stable norming is sublinear at every index in the boundary theorem. -/
theorem stableNorming_div_length {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r) :
    Tendsto (fun n => r n / (n : ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := hr.2
  by_cases hf : FiniteSecondMoment bd.law
  · simp only [hf, ↓reduceIte] at hs
    let V := Real.sqrt (variance (stepIntegerMeasure bd.law) / 2)
    have ht := (tendsto_const_nhds (x := V)).div_atTop (Real.tendsto_sqrt_atTop.comp hN)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hs n hn, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp [V]
    field_simp [Real.sqrt_ne_zero'.mpr hp, hp.ne']
    rw [Real.sq_sqrt hp.le]
  · simp only [hf, ↓reduceIte] at hs
    have hrp := hr.1.eventually_gt_atTop 0
    have ht := (Asymptotics.isEquivalent_iff_tendsto_one
      (hrp.mono fun _ h => (Real.rpow_pos_of_pos h α).ne')).mp hs.symm
    have hsmall := (abs_slowFactor_sublinear bd hst).comp hr.1
    have hsmall' : Tendsto (fun n => r n ^ (1 - α) * L (r n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact hsmall.congr' (hrp.mono fun _ h => by
        dsimp only [Function.comp_apply]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h.le _)])
    have hprod := (ht.inv₀ one_ne_zero).mul hsmall'
    simp only [inv_one, one_mul, Pi.div_apply, inv_div] at hprod
    refine hprod.congr' ?_
    filter_upwards [hrp, hN.eventually_gt_atTop 0, ht.eventually (lt_mem_nhds zero_lt_one)]
      with n hn hn' hLpos
    have hp : r n ^ α ≠ 0 := (Real.rpow_pos_of_pos hn α).ne'
    rw [Real.rpow_sub hn, Real.rpow_one]
    have hL : L (r n) ≠ 0 := by
      intro hz
      simp [hz] at hLpos
    field_simp

private theorem boundary_mean_above_minimum {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (a : ℕ) (hmin : ∀ k, 0 < w k → a ≤ k)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law)) :
    (a : ℝ) < mean (stepIntegerMeasure bd.law) := by
  let p := bd.law
  have hatom (k : ℕ) : p k ≠ 0 ↔ 0 < w k := by
    change normalizedStepLaw (tilt w 1 ρ) bd.mass_ne_zero bd.mass_ne_top k ≠ 0 ↔ _
    rw [normalizedStepLaw_apply, ENNReal.div_ne_zero]
    simp [tilt, bd.mass_ne_top, bd.radius_pos.ne', pos_iff_ne_zero]
  let f (k : ℕ) := (k : ℝ) - a
  change Integrable (fun z : ℤ => (z : ℝ)) (Measure.map (fun k : ℕ => (k : ℤ)) p.toMeasure)
    at hint
  rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable] at hint
  have hint' : Integrable (fun k : ℕ => (k : ℝ)) p.toMeasure := by
    convert hint using 1
    funext k
    exact (Int.cast_natCast k).symm
  have hi : Integrable f p.toMeasure := by
    exact hint'.sub (integrable_const (a : ℝ))
  have hnn : 0 ≤ᵐ[p.toMeasure] f := by
    change ∀ᵐ k ∂p.toMeasure, 0 ≤ f k
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
    intro k hk hkn
    change p k ≠ 0 at hk
    have hh := hmin k ((hatom k).mp hk)
    exact hkn (sub_nonneg.mpr (by exact_mod_cast hh))
  obtain ⟨k, hk, hw⟩ := exists_pos_weight_above_of_boundaryStep bd a
  have hpm : 0 < p.toMeasure (Function.support f) := by
    have hmem : {k} ⊆ Function.support f := by
      intro j hj
      have hj' : j = k := hj
      rw [hj']
      exact (sub_pos.mpr (by exact_mod_cast hk : (a : ℝ) < k)).ne'
    apply lt_of_lt_of_le _ (measure_mono hmem)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact pos_iff_ne_zero.mpr ((hatom k).mpr hw)
  have hh := (integral_pos_iff_support_of_nonneg_ae hnn hi).mpr hpm
  rw [show (∫ k, f k ∂p.toMeasure) = mean (stepIntegerMeasure p) - a from ?_] at hh
  · exact sub_pos.mp hh
  · unfold f mean stepIntegerMeasure
    rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
    rw [integral_sub hint' (integrable_const _)]
    simp

/-- At a positive finite boundary and span one, rounding produces a reachable
baseline at every sufficiently large length. -/
theorem exists_boundary_baseline {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hspan : WeightSpanOne w) (hst : BoundaryStableStep bd.law α L)
    (hr : StableNorming bd.law α L r) (lam : ℝ) :
    ∃ x : ℕ → ℕ, CompatibleBridges w x ∧
      Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop (𝓝 lam) := by
  have hex : ∃ k, 0 < w k := by
    obtain ⟨k, _, hk⟩ := exists_pos_weight_above_of_boundaryStep bd 0
    exact ⟨k, hk⟩
  let a := Nat.find hex
  have hmin (k : ℕ) (hk : 0 < w k) : a ≤ k := Nat.find_min' hex hk
  let μ := mean (stepIntegerMeasure bd.law)
  have hμ : (a : ℝ) < μ := boundary_mean_above_minimum bd a hmin hst.1.2.2.1
  obtain ⟨k, hk, hw⟩ := exists_pos_weight_above_of_boundaryStep bd (a + ⌊μ⌋₊ + 1)
  have hak : a ≤ k := hmin k hw
  have hμk : μ < (k : ℝ) := (Nat.lt_floor_add_one μ).trans_le (by exact_mod_cast (show ⌊μ⌋₊ + 1 ≤ k by omega))
  refine exists_compatible_baseline (b := k - a) (Nat.find_spec hex) ?_ hmin hspan hμ ?_
    hr.1 (stableNorming_div_length bd hst hr) lam
  · rwa [Nat.add_sub_of_le hak]
  · rwa [Nat.cast_sub hak, add_sub_cancel]

/-- The infinite-variance norming comparison allows deterministic row lengths with repetitions. -/
theorem tendsto_infinite_norming_ratio {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep p α L) (hr : StableNorming p α L r)
    (hfin : ¬ FiniteSecondMoment p) {n N : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (hN : Tendsto (fun j => (N j : ℝ) / n j) atTop (𝓝 c)) :
    Tendsto (fun j => r (N j) / r (n j)) atTop (𝓝 (c ^ (1 / α))) := by
  let lukaBoundaryProbability : IsProbabilityMeasure (stepIntegerMeasure p) :=
    stepIntegerMeasure_isProbability p
  have hattr := isStableAttracted_of_boundaryNorming hst hr hfin
  let x (l : ℕ) := ⌊c * (l : ℝ)⌋₊
  have hx : Tendsto (fun l => (x l : ℝ) / l) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp tendsto_natCast_atTop_atTop
  exact tendsto_along_rows (fun _ _ => True) (fun l k => (k : ℝ) / l) (fun l k => r k / r l)
    hn (fun _ => trivial) hN x (fun _ => trivial) hx (fun y _ hy =>
      TransformConvergence.tendsto_div_of_tendsto_div' _ hattr hattr hc hy)

end BiconditionedTreesMaps.LukaBoundary
