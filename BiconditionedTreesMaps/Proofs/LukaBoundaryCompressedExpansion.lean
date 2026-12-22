module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryMoments
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.StableTrees.Attraction.TailTransfer

/-! Generating-function and moment identities for the compressed nonleaf law. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction Filter MeasureTheory Set
open scoped Asymptotics Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

open LukaBoundaryCompress

/-- Deleting leaves and then compressing preserves finiteness of the second moment. -/
theorem finiteSecondMoment_compressed_nonleaf_iff {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hs
    FiniteSecondMoment c.law ↔ FiniteSecondMoment bd.law := by
  intro b c
  rw [← finiteSecondMoment_nonnegative_boundary_iff bd]
  change FiniteSecondMoment c.law ↔ FiniteSecondMoment b.law
  rw [← map_boundaryStep_compressWeights b hd hs, finiteSecondMoment_map_affine_iff _ _ hd]

/-- First moments of the offspring and compressed nonleaf laws differ by the nonleaf mass,
lattice span and shift. -/
theorem mean_compressed_nonleaf {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hs
    Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure c.law) ∧
      lukaNonleafMass bd.law * ((d : ℝ) * mean (stepIntegerMeasure c.law) + (i : ℝ) + 1) =
        mean (stepIntegerMeasure bd.law) := by
  intro b c
  obtain ⟨hb, hm⟩ := nonnegative_boundary_mean bd hint
  change Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure b.law) at hb
  change lukaNonleafMass bd.law * (mean (stepIntegerMeasure b.law) + 1) = _ at hm
  rw [← map_boundaryStep_compressWeights b hd hs] at hb hm
  have hc := (integrable_map_affine_iff c.law i hd).mp hb
  exact ⟨hc, by rwa [mean_map_affine c.law i d hc] at hm⟩

/-- The nonleaf mass and lattice substitution give the compressed generating function. -/
theorem generatingFunction_compressed_nonleaf {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {i d : ℕ} (hd : 0 < d)
    (hsupp : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hsupp
    lukaNonleafMass bd.law * s ^ (i + 1) *
        generatingFunction (stepIntegerMeasure c.law) (s ^ d) =
      generatingFunction (stepIntegerMeasure bd.law) s - (bd.law 0).toReal := by
  intro b c
  have h := generatingFunction_nonnegative_boundary bd (s := s) ⟨hs.1.le, hs.2.le⟩
  change lukaNonleafMass bd.law * s * generatingFunction (stepIntegerMeasure b.law) s = _ at h
  rw [← map_boundaryStep_compressWeights b hd hsupp, generatingFunction_map_affine _ _ _ hs.1] at h
  simpa only [pow_succ, mul_assoc, mul_left_comm] using h

/-- Exact remainder after simultaneous leaf deletion and lattice compression. -/
theorem generatingFunction_compressed_nonleaf_remainder {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    {i d : ℕ} (hd : 0 < d)
    (hsupp : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hsupp
    let μ := mean (stepIntegerMeasure c.law)
    lukaNonleafMass bd.law * s ^ (i + 1) *
        (generatingFunction (stepIntegerMeasure c.law) (s ^ d) - 1 + μ * (1 - s ^ d)) =
      (1 - s) ^ α * L (1 / (1 - s)) -
        lukaNonleafMass bd.law *
          (s ^ (i + 1) - 1 + ((i : ℝ) + 1) * (1 - s) +
            μ * (s ^ (i + 1) * (s ^ d - 1) + (d : ℝ) * (1 - s))) := by
  intro b c μ
  have hg := generatingFunction_compressed_nonleaf bd hd hsupp hs
  have hm := (mean_compressed_nonleaf bd hst.1.2.2.1 hd hsupp).2
  change _ * (_ * μ + _ + 1) = _ at hm
  change _ * _ * generatingFunction (stepIntegerMeasure c.law) (s ^ d) = _ at hg
  rw [hst.1.2.2.2.2.expansion s hs, ← hm] at hg
  unfold lukaNonleafMass at hg ⊢
  linear_combination hg

private theorem one_sub_pow_geometric (s : ℝ) (k : ℕ) :
    1 - s ^ k = (1 - s) * ∑ j ∈ Finset.range k, s ^ j := by
  have h := geom_sum_mul_neg s k
  linarith

private theorem pow_remainder_geometric (s : ℝ) (k : ℕ) :
    s ^ k - 1 + (k : ℝ) * (1 - s) =
      (1 - s) ^ 2 * ∑ j ∈ Finset.range k, ∑ h ∈ Finset.range j, s ^ h := by
  have h := one_sub_pow_geometric s k
  calc
    _ = (1 - s) * ∑ j ∈ Finset.range k, (1 - s ^ j) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      linear_combination -h
    _ = _ := by
      simp only [one_sub_pow_geometric s, ← Finset.mul_sum]
      ring

/-- The extra polynomial in the compressed remainder has an explicit quadratic factor. -/
theorem compressed_remainder_polynomial_factor (s μ : ℝ) (i d : ℕ) :
    s ^ (i + 1) - 1 + ((i : ℝ) + 1) * (1 - s) +
        μ * (s ^ (i + 1) * (s ^ d - 1) + (d : ℝ) * (1 - s)) =
      (1 - s) ^ 2 *
        ((∑ j ∈ Finset.range (i + 1), ∑ h ∈ Finset.range j, s ^ h) +
          μ * ((∑ j ∈ Finset.range d, ∑ h ∈ Finset.range j, s ^ h) +
            (∑ j ∈ Finset.range (i + 1), s ^ j) * (∑ j ∈ Finset.range d, s ^ j))) := by
  have hi := pow_remainder_geometric s (i + 1)
  push_cast at hi
  have hd := pow_remainder_geometric s d
  have hp := congrArg₂ (· * ·) (one_sub_pow_geometric s (i + 1))
    (one_sub_pow_geometric s d)
  linear_combination hi + μ * hd + μ * hp

private theorem tendsto_reciprocal_deficit :
    Tendsto (fun s : ℝ => 1 / (1 - s)) (𝓝[<] 1) atTop := by
  have hu : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Continuous (fun s : ℝ => 1 - s) := by fun_prop
      simpa using (h.continuousWithinAt (s := Iio (1 : ℝ)) (x := 1)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
      exact sub_pos.mpr hs
  have h : Tendsto (fun s : ℝ => (1 - s)⁻¹) (𝓝[<] 1) atTop :=
    hu.inv_tendsto_nhdsGT_zero
  simpa only [one_div] using h

/-- The quadratic contribution to the remainder is negligible whenever the original
stable remainder dominates the quadratic scale. -/
theorem tendsto_compressed_nonleaf_remainder_ratio {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    {i d : ℕ} (hd : 0 < d)
    (hsupp : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    (hsmall : Tendsto (fun s : ℝ => (1 - s) ^ (2 : ℕ) /
      ((1 - s) ^ α * L (1 / (1 - s)))) (𝓝[<] 1) (𝓝 0)) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hsupp
    let μ := mean (stepIntegerMeasure c.law)
    Tendsto (fun s : ℝ =>
      lukaNonleafMass bd.law * s ^ (i + 1) *
        (generatingFunction (stepIntegerMeasure c.law) (s ^ d) - 1 + μ * (1 - s ^ d)) /
      ((1 - s) ^ α * L (1 / (1 - s)))) (𝓝[<] 1) (𝓝 1) := by
  intro b c μ
  let P (s : ℝ) := lukaNonleafMass bd.law *
        ((∑ j ∈ Finset.range (i + 1), ∑ h ∈ Finset.range j, s ^ h) +
          μ * ((∑ j ∈ Finset.range d, ∑ h ∈ Finset.range j, s ^ h) +
            (∑ j ∈ Finset.range (i + 1), s ^ j) * (∑ j ∈ Finset.range d, s ^ j)))
  have hP : Continuous P := by unfold P; fun_prop
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    ((hP.continuousAt.continuousWithinAt : ContinuousWithinAt P (Iio (1 : ℝ)) 1).tendsto.mul hsmall)
  simp only [mul_zero, sub_zero] at hlim
  have hu := tendsto_reciprocal_deficit
  have hne : ∀ᶠ x in atTop, L x ≠ 0 := by
    have h := (hst.1.2.2.2.2.slowlyVarying 2 two_pos).eventually
      (eventually_ne_nhds one_ne_zero)
    filter_upwards [h] with x hx hzero
    exact hx (by simp [hzero])
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num), hu.eventually hne] with s hs hL
  have hre := generatingFunction_compressed_nonleaf_remainder bd hst hd hsupp hs
  change _ * _ * (generatingFunction (stepIntegerMeasure c.law) (s ^ d) - 1 + μ * (1 - s ^ d)) =
    _ at hre
  rw [compressed_remainder_polynomial_factor] at hre
  rw [hre]
  have hden := mul_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) α).ne' hL
  rw [sub_div, div_self hden]
  congr 1
  dsimp only [P]
  ring

private theorem stepIntegerMeasure_lt_zero (p : PMF ℕ) :
    stepIntegerMeasure p {z : ℤ | z < 0} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.of_discrete]
  have h : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
    ext k
    simp
  rw [h, measure_empty]

/-- At Gaussian index with infinite second moment, the original remainder dominates
the quadratic correction from deletion and compression. -/
theorem tendsto_quadratic_div_remainder_gaussian {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law 2 L)
    (hinf : ¬ FiniteSecondMoment bd.law) :
    Tendsto (fun s : ℝ => (1 - s) ^ (2 : ℕ) /
      ((1 - s) ^ (2 : ℝ) * L (1 / (1 - s)))) (𝓝[<] 1) (𝓝 0) := by
  have : IsProbabilityMeasure (stepIntegerMeasure bd.law) :=
    stepIntegerMeasure_isProbability bd.law
  have hL := hst.1.2.2.2.2.tendsto_atTop_of_not_integrable_sq
    (stepIntegerMeasure_lt_zero bd.law) hinf
  refine ((hL.comp tendsto_reciprocal_deficit).inv_tendsto_atTop).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
  simp only [Pi.inv_apply, Real.rpow_two]
  rw [div_mul_eq_div_div, div_self (pow_ne_zero _ (sub_pos.mpr hs).ne'), one_div]
  rfl

private theorem generatingFunction_remainder_nonneg (p : PMF ℕ)
    (hp : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 ≤ generatingFunction (stepIntegerMeasure p) s - 1 +
      mean (stepIntegerMeasure p) * (1 - s) := by
  have : IsProbabilityMeasure (stepIntegerMeasure p) := stepIntegerMeasure_isProbability p
  have hnat : ∀ᵐ z : ℤ ∂stepIntegerMeasure p, 0 ≤ z := by
    rw [ae_iff]
    simpa only [not_le] using stepIntegerMeasure_lt_zero p
  have hpow : Integrable (fun z : ℤ => s ^ z) (stepIntegerMeasure p) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [zpow_natCast, Real.norm_of_nonneg (pow_nonneg hs.1 _)]
    exact pow_le_one₀ hs.1 hs.2
  have hpoint : (fun z : ℤ => 1 + (s - 1) * (z : ℝ)) ≤ᵐ[stepIntegerMeasure p]
      (fun z : ℤ => s ^ z) := by
    filter_upwards [hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simpa only [Int.cast_natCast, zpow_natCast, mul_comm (s - 1)] using
      one_add_mul_sub_le_pow (a := s) (by linarith [hs.1]) k
  have hle := integral_mono_ae ((integrable_const (1 : ℝ)).add (hp.const_mul (s - 1)))
    hpow hpoint
  simp only [Pi.add_apply] at hle
  rw [integral_add (integrable_const _) (hp.const_mul _), integral_const_mul] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  unfold generatingFunction mean
  linarith

private theorem slowFactor_eventually_nonneg {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ}
    (hst : BoundaryStableStep bd.law α L) : ∀ᶠ x in atTop, 0 ≤ L x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((inv_le_one₀ hx0).2 hx.le), sub_le_self _ (inv_nonneg.mpr hx0.le)⟩
  rw [hst.1.2.2.2.2.slowFactor_eq hx]
  have h := generatingFunction_remainder_nonneg bd.law hst.1.2.2.1 hs
  rw [sub_sub_cancel] at h
  exact mul_nonneg (Real.rpow_nonneg hx0.le _) h

open BGW.Analysis.RegularVariation in
private theorem exists_measurable_slowlyVarying_abs_tail {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ}
    (hst : BoundaryStableStep bd.law α L) :
    ∃ F : ℝ → ℝ, Measurable F ∧ (∀ x, 0 ≤ F x) ∧ SlowlyVarying F ∧
      ∀ᶠ x in atTop, F x = |L x| := by
  let G (s : ℝ) :=
    (∑' k : ℕ, (θ k : ℝ) * ((ρ : ℝ) * s) ^ k) /
      (∑' k : ℕ, (θ k : ℝ) * (ρ : ℝ) ^ k)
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
      generatingFunction_stepIntegerMeasure_tilt θ ρ bd.mass_ne_zero bd.mass_ne_top hs
    dsimp only [F]
    rw [← hg, ← hst.1.2.2.2.2.slowFactor_eq hx]
  refine ⟨F, hFm, fun x => abs_nonneg _, ?_, he⟩
  intro c hc
  have hc' : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have h : Tendsto (fun x => |L (c * x) / L x|) atTop (𝓝 1) := by
    simpa only [abs_one] using (hst.1.2.2.2.2.slowlyVarying c hc).abs
  apply h.congr'
  filter_upwards [he, hc'.eventually he] with x hx hcx
  simp [hx, hcx, abs_div]

/-- At non-Gaussian stable index, the original remainder dominates the quadratic
correction from deletion and compression. -/
theorem tendsto_quadratic_div_remainder_stable {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    (hα : α < 2) :
    Tendsto (fun s : ℝ => (1 - s) ^ (2 : ℕ) /
      ((1 - s) ^ α * L (1 / (1 - s)))) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨F, hFm, hF0, hF, he⟩ := exists_measurable_slowlyVarying_abs_tail bd hst
  have h := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_mul_tendsto_atTop hFm
    (fun x _ => hF0 x) hF (sub_pos.mpr hα)
  have heq : ∀ᶠ x in atTop, x ^ (2 - α) * F x = x ^ (2 - α) * |L x| :=
    he.mono (fun x hx => by rw [hx])
  have ht := ((h.congr' heq).comp tendsto_reciprocal_deficit).inv_tendsto_atTop
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
  have hs0 : 0 < 1 - s := sub_pos.mpr hs
  change (((1 / (1 - s)) ^ (2 - α)) * |L (1 / (1 - s))|)⁻¹ = _
  rw [Function.comp_apply, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le α),
    abs_of_nonneg (sq_nonneg (1 - s)), one_div, Real.inv_rpow hs0.le, mul_inv,
    Real.rpow_sub hs0,
    Real.rpow_two, div_eq_mul_inv, mul_inv]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc]

/-- The factor determined by a generating-function expansion, including at the argument one. -/
noncomputable def boundarySlowFactor (p : PMF ℕ) (α x : ℝ) : ℝ :=
  x ^ α * (generatingFunction (stepIntegerMeasure p) (1 - x⁻¹) - 1 +
    mean (stepIntegerMeasure p) * x⁻¹)

/-- In infinite variance the compressed slow factor differs asymptotically by the
reciprocal nonleaf mass and the inverse span to the stable index. -/
theorem tendsto_compressed_slowFactor_ratio {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    (hinf : ¬ FiniteSecondMoment bd.law) {i d : ℕ} (hd : 0 < d)
    (hsupp : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hsupp
    Tendsto (fun x => boundarySlowFactor c.law α x / L x) atTop
      (𝓝 ((lukaNonleafMass bd.law * (d : ℝ) ^ α)⁻¹)) := by
  intro b c
  let a := lukaNonleafMass bd.law
  let S (x : ℝ) := (1 - x⁻¹) ^ (d : ℝ)⁻¹
  let H (x : ℝ) := ∑ j ∈ Finset.range d, S x ^ j
  have ha : 0 < a := lukaNonleafMass_pos_of_boundaryStep bd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hSdom {x : ℝ} (hx : 1 < x) : S x ∈ Ioo 0 1 := by
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hu := sub_pos.mpr ((inv_lt_one₀ hx0).2 hx)
    exact ⟨Real.rpow_pos_of_pos hu _, Real.rpow_lt_one hu.le
      (sub_lt_self _ (inv_pos.mpr hx0)) (inv_pos.mpr hdR)⟩
  have hS_pow {x : ℝ} (hx : 1 < x) : S x ^ d = 1 - x⁻¹ := by
    dsimp only [S]
    rw [← Real.rpow_mul_natCast (sub_nonneg.mpr ((inv_le_one₀
      (zero_lt_one.trans hx)).2 hx.le)), inv_mul_cancel₀ hdR.ne', Real.rpow_one]
  have hS₀ : Tendsto S atTop (𝓝 1) := by
    have hh : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa only [Real.one_rpow] using hh.rpow_const (p := (d : ℝ)⁻¹) (Or.inl one_ne_zero)
  have hS : Tendsto S atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hS₀
      ((eventually_gt_atTop 1).mono fun _ hx => (hSdom hx).2)
  have hH : Tendsto H atTop (𝓝 (d : ℝ)) := by
    have hh := tendsto_finsetSum (s := Finset.range d) (fun j _ => hS₀.pow j)
    simpa [H] using hh
  have hY {x : ℝ} (hx : 1 < x) : 1 / (1 - S x) = H x * x := by
    have he := one_sub_pow_geometric (S x) d
    rw [hS_pow hx, sub_sub_cancel] at he
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
    apply (div_eq_iff (sub_pos.mpr (hSdom hx).2).ne').mpr
    calc
      1 = x⁻¹ * x := (inv_mul_cancel₀ hx0).symm
      _ = _ := by rw [he]; ring
  obtain ⟨F, hFm, hF0, hF, he⟩ := exists_measurable_slowlyVarying_abs_tail bd hst
  have heL : ∀ᶠ x in atTop, F x = L x := by
    filter_upwards [he, slowFactor_eventually_nonneg bd hst] with x hx hL
    rwa [abs_of_nonneg hL] at hx
  have hYtop := tendsto_reciprocal_deficit.comp hS
  have hL : Tendsto (fun x => L (1 / (1 - S x)) / L x) atTop (𝓝 1) := by
    refine (TailTransfer.slow_ratio_tendsto hFm (fun x _ => hF0 x) hF hdR tendsto_id hH).congr' ?_
    filter_upwards [heL, hYtop.eventually heL, eventually_gt_atTop (1 : ℝ)] with x hx hy hx1
    change F (1 / (1 - S x)) = _ at hy
    simp only [id_eq, ← hY hx1, hx, hy, Function.comp_apply]
  have hsmall : Tendsto (fun s : ℝ => (1 - s) ^ (2 : ℕ) /
      ((1 - s) ^ α * L (1 / (1 - s)))) (𝓝[<] 1) (𝓝 0) := by
    rcases hst.1.2.1.lt_or_eq with hα | rfl
    · exact tendsto_quadratic_div_remainder_stable bd hst hα
    · exact tendsto_quadratic_div_remainder_gaussian bd hst hinf
  have hratio := (tendsto_compressed_nonleaf_remainder_ratio bd hst hd hsupp hsmall).comp hS
  have hD : Tendsto (fun x => a * S x ^ (i + 1) * H x ^ α) atTop
      (𝓝 (a * (d : ℝ) ^ α)) := by
    simpa only [one_pow, mul_one] using ((hS₀.pow (i + 1)).const_mul a).mul
      (hH.rpow_const (p := α) (Or.inl hdR.ne'))
  have hlim := (hratio.mul hL).div hD (mul_ne_zero ha.ne' (Real.rpow_pos_of_pos hdR _).ne')
  simp only [one_mul] at hlim
  have hne : ∀ᶠ x in atTop, L x ≠ 0 :=
    (TailTransfer.eventually_pos_of_slowlyVarying' (fun x _ => hF0 x) hF).mp
      (heL.mono fun x hx hpos => (hx ▸ hpos).ne')
  rw [one_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hYtop.eventually hne] with x hx hLy
  change L (1 / (1 - S x)) ≠ 0 at hLy
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hSx := hSdom hx
  have hu : 0 < 1 - S x := sub_pos.mpr hSx.2
  have hgeom : H x * (1 - S x) = x⁻¹ := by
    have h := one_sub_pow_geometric (S x) d
    rw [hS_pow hx, sub_sub_cancel, mul_comm] at h
    exact h.symm
  have hHx : 0 < H x := by
    apply Finset.sum_pos' (fun _ _ => pow_nonneg hSx.1.le _)
    exact ⟨0, Finset.mem_range.mpr hd, by simp⟩
  have hp : H x ^ α * (1 - S x) ^ α = (x ^ α)⁻¹ := by
    rw [← Real.mul_rpow hHx.le hu.le, hgeom, Real.inv_rpow hx0.le]
  change ((a * S x ^ (i + 1) *
      (generatingFunction (stepIntegerMeasure c.law) (S x ^ d) - 1 +
        mean (stepIntegerMeasure c.law) * (1 - S x ^ d))) /
      ((1 - S x) ^ α * L (1 / (1 - S x))) *
    (L (1 / (1 - S x)) / L x)) / (a * S x ^ (i + 1) * H x ^ α) = _
  rw [hS_pow hx, sub_sub_cancel]
  unfold boundarySlowFactor
  have hA := mul_ne_zero ha.ne' (pow_ne_zero (i + 1) hSx.1.ne')
  have hAinv := mul_inv_cancel₀ hA
  have hLinv := mul_inv_cancel₀ hLy
  have hinv := congrArg Inv.inv hp
  simp only [mul_inv, inv_inv] at hinv
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (a * S x ^ (i + 1) * (a⁻¹ * (S x ^ (i + 1))⁻¹)) *
        (L (1 / (1 - S x)) * (L (1 / (1 - S x)))⁻¹) *
        ((H x ^ α)⁻¹ * ((1 - S x) ^ α)⁻¹) *
        (generatingFunction (stepIntegerMeasure c.law) (1 - x⁻¹) - 1 +
          mean (stepIntegerMeasure c.law) * x⁻¹) * (L x)⁻¹ := by ring
    _ = _ := by
      rw [← mul_inv, hAinv, hLinv, hinv]
      simp

private theorem boundarySlowFactor_eq (p : PMF ℕ) {α s : ℝ} (hs : s < 1) :
    (1 - s) ^ α * boundarySlowFactor p α (1 / (1 - s)) =
      generatingFunction (stepIntegerMeasure p) s - 1 +
        mean (stepIntegerMeasure p) * (1 - s) := by
  have h : 0 < 1 - s := sub_pos.mpr hs
  unfold boundarySlowFactor
  rw [one_div, inv_inv, sub_sub_cancel, Real.inv_rpow h.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos h α).ne', one_mul]

private theorem mean_pos_of_boundaryWeight {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep w ρ)
    (hi : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure b.law)) :
    0 < mean (stepIntegerMeasure b.law) := by
  obtain ⟨k, hk, hw⟩ := exists_pos_weight_above_of_boundaryStep b 0
  have hm : b.law k ≠ 0 := by
    rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
      BGW.Probability.WeightedBridge.normalizedStepLaw_apply]
    apply ENNReal.div_ne_zero.mpr ⟨?_, b.mass_ne_top⟩
    exact ENNReal.coe_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero one_ne_zero (pow_ne_zero _ b.radius_pos.ne')) hw.ne')
  have hn : ∀ᵐ z : ℤ ∂stepIntegerMeasure b.law, 0 ≤ (z : ℝ) := by
    rw [ae_iff]
    simpa only [not_le, Int.cast_lt_zero] using stepIntegerMeasure_lt_zero b.law
  unfold mean
  refine (integral_pos_iff_support_of_nonneg_ae hn hi).mpr ?_
  have hsubset : {(k : ℤ)} ⊆ Function.support (fun z : ℤ => (z : ℝ)) := by
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    simp [hk.ne']
  refine lt_of_lt_of_le ?_ (measure_mono hsubset)
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  rw [show (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} by ext j; simp,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact pos_iff_ne_zero.mpr hm

private theorem slowlyVarying_of_ratio {F L : ℝ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hL : BGW.Analysis.RegularVariation.SlowlyVarying L)
    (h : Tendsto (fun x => F x / L x) atTop (𝓝 a)) :
    BGW.Analysis.RegularVariation.SlowlyVarying F := by
  intro c hc
  have hc' : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have ht := ((h.comp hc').mul (hL c hc)).div h ha
  rw [mul_one, div_self ha] at ht
  refine ht.congr' ?_
  have hn : ∀ᶠ x in atTop, F x / L x ≠ 0 := h.eventually (eventually_ne_nhds ha)
  filter_upwards [hn, hc'.eventually hn] with x hx hcx
  have hFx : F x ≠ 0 := fun hzero => hx (by simp [hzero])
  have hLx : L x ≠ 0 := fun hzero => hx (by simp [hzero])
  have hLcx : L (c * x) ≠ 0 := fun hzero => hcx (by simp [hzero])
  change ((F (c * x) / L (c * x)) * (L (c * x) / L x)) / (F x / L x) = _
  field_simp

/-- Stable attraction of the span-one nonleaf law in the infinite-variance case. -/
theorem boundaryStableStep_compressed_of_infinite {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    (hinf : ¬ FiniteSecondMoment bd.law) {i d : ℕ} (hd : 0 < d)
    (hsupp : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hsupp
    BoundaryStableStep c.law α (boundarySlowFactor c.law α) := by
  intro b c
  have hint := (mean_compressed_nonleaf bd hst.1.2.2.1 hd hsupp).1
  have ha := lukaNonleafMass_pos_of_boundaryStep bd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨⟨hst.1.1, hst.1.2.1, hint, mean_pos_of_boundaryWeight c hint, ⟨?_, ?_⟩⟩, ?_⟩
  · exact slowlyVarying_of_ratio (inv_ne_zero (mul_ne_zero ha.ne'
      (Real.rpow_pos_of_pos hdR _).ne')) hst.1.2.2.2.2.slowlyVarying
      (tendsto_compressed_slowFactor_ratio bd hst hinf hd hsupp)
  · intro s hs
    have h := boundarySlowFactor_eq c.law (α := α) hs.2
    linarith
  · have h := boundarySlowFactor_eq c.law (α := α) (s := 0) zero_lt_one
    simp only [sub_zero, Real.one_rpow, one_div, inv_one, one_mul] at h
    linarith

/-- The infinite-variance norming at the same row length acquires a factor
from both the lattice step and the conditioning on positive offspring. -/
theorem stableNorming_compressed_of_infinite {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    {r : ℕ → ℝ} (hr : StableNorming bd.law α L r)
    (hinf : ¬ FiniteSecondMoment bd.law) {i d : ℕ} (hd : 0 < d)
    (hsupp : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hsupp
    StableNorming c.law α (boundarySlowFactor c.law α)
      (fun n => r n / ((d : ℝ) * lukaNonleafMass bd.law ^ (1 / α))) := by
  intro b c
  let a := lukaNonleafMass bd.law
  let D := (d : ℝ) * a ^ (1 / α)
  let F := boundarySlowFactor c.law α
  have ha : 0 < a := lukaNonleafMass_pos_of_boundaryStep bd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hD : 0 < D := mul_pos hdR (Real.rpow_pos_of_pos ha _)
  have hDpow : D ^ α = a * (d : ℝ) ^ α := by
    have hα : α ≠ 0 := (zero_lt_one.trans hst.1.1).ne'
    unfold D
    rw [Real.mul_rpow hdR.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le,
      one_div, inv_mul_cancel₀ hα, Real.rpow_one, mul_comm]
  have hrt : Tendsto (fun n => r n / D) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm] using hr.1.const_mul_atTop (inv_pos.mpr hD)
  have hci : ¬ FiniteSecondMoment c.law :=
    fun hc => hinf ((finiteSecondMoment_compressed_nonleaf_iff bd hd hsupp).mp hc)
  refine ⟨hrt, ?_⟩
  rw [ite_eq_right (fun h => False.elim (hci h))]
  have hrL := hr.2
  rw [ite_eq_right (fun h => False.elim (hinf h))] at hrL
  have hratio := (tendsto_compressed_slowFactor_ratio bd hst hinf hd hsupp).comp hrt
  have hLs := (hst.1.2.2.2.2.slowlyVarying D⁻¹ (inv_pos.mpr hD)).comp hr.1
  have haux : Tendsto (fun n => F (r n / D) / L (r n)) atTop (𝓝 ((D ^ α)⁻¹)) := by
    rw [hDpow]
    have h := hratio.mul hLs
    rw [mul_one] at h
    refine h.congr' ?_
    have hne : ∀ᶠ x in atTop, L x ≠ 0 := by
      have hh := (hst.1.2.2.2.2.slowlyVarying 2 two_pos).eventually
        (eventually_ne_nhds one_ne_zero)
      filter_upwards [hh] with x hx hzero
      exact hx (by simp [hzero])
    filter_upwards [hrt.eventually hne] with n hn
    change F (r n / D) / L (r n / D) * (L (D⁻¹ * r n) / L (r n)) = _
    rw [← div_eq_inv_mul, div_mul_div_cancel₀ hn]
  have heq : (fun n => F (r n / D)) ~[atTop] (fun n => L (r n) * (D ^ α)⁻¹) := by
    have hne : ∀ᶠ n in atTop, L (r n) ≠ 0 := by
      filter_upwards [haux.eventually (eventually_ne_nhds (inv_ne_zero
        (Real.rpow_pos_of_pos hD α).ne'))] with n hn hz
      exact hn (by simp [hz])
    refine (Asymptotics.isEquivalent_iff_tendsto_one (hne.mono fun _ hn =>
      mul_ne_zero hn (inv_ne_zero (Real.rpow_pos_of_pos hD α).ne'))).mpr ?_
    have h := haux.div_const ((D ^ α)⁻¹)
    rw [div_self (inv_ne_zero (Real.rpow_pos_of_pos hD α).ne')] at h
    change Tendsto (fun n => F (r n / D) / (L (r n) * (D ^ α)⁻¹)) atTop (𝓝 1)
    simpa only [div_div] using h
  have hleft := hrL.mul (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ => (D ^ α)⁻¹))
  have hright := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ))).mul heq.symm
  refine (hleft.trans (hright.congr_left (Eventually.of_forall fun n => by
    dsimp; ring))).congr_left ?_
  filter_upwards [hr.1.eventually_gt_atTop 0] with n hn
  change r n ^ α * (D ^ α)⁻¹ = (r n / D) ^ α
  rw [Real.div_rpow hn.le hD.le, div_eq_mul_inv]

private noncomputable def quadraticQuotient (s : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ∑ h ∈ Finset.range j, s ^ h

private theorem quadraticQuotient_bounds {s : ℝ} (hs : s ∈ Icc 0 1) (k : ℕ) :
    0 ≤ quadraticQuotient s k ∧ quadraticQuotient s k ≤ (k : ℝ) ^ 2 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun h _ => pow_nonneg hs.1 h
  · unfold quadraticQuotient
    calc
      _ ≤ ∑ j ∈ Finset.range k, (k : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          _ ≤ ∑ _h ∈ Finset.range j, (1 : ℝ) :=
            Finset.sum_le_sum fun h _ => pow_le_one₀ hs.1 hs.2
          _ = j := by simp
          _ ≤ k := by exact_mod_cast (Finset.mem_range.mp hj).le
      _ = _ := by simp [pow_two]

private theorem boundarySlowFactor_finite_limit (p : PMF ℕ)
    (hi : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p))
    (hf : FiniteSecondMoment p) :
    Tendsto (boundarySlowFactor p 2) atTop
      (𝓝 (∫ k, quadraticQuotient 1 k ∂p.toMeasure)) := by
  have hint : Integrable (fun k : ℕ => (k : ℝ)) p.toMeasure := by
    rwa [stepIntegerMeasure, integrable_map_measure (by fun_prop)
      (measurable_of_countable _).aemeasurable] at hi
  have hsquare : Integrable (fun k : ℕ => (k : ℝ) ^ 2) p.toMeasure := by
    unfold FiniteSecondMoment stepIntegerMeasure at hf
    rwa [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable] at hf
  have hS : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hs {x : ℝ} (hx : 1 < x) : 1 - x⁻¹ ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr ((inv_le_one₀ (zero_lt_one.trans hx)).2 hx.le),
      sub_le_self _ (inv_nonneg.mpr (zero_lt_one.trans hx).le)⟩
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := p.toMeasure)
    (F := fun x : ℝ => quadraticQuotient (1 - x⁻¹)) (f := quadraticQuotient 1)
    (fun k : ℕ => (k : ℝ) ^ 2)
  have hl := h (Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable)
    ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (quadraticQuotient_bounds (hs hx) k).1]
      exact (quadraticQuotient_bounds (hs hx) k).2) hsquare
    (Eventually.of_forall fun k => by
      exact (show Continuous (fun s => quadraticQuotient s k) by
        unfold quadraticQuotient; fun_prop).continuousAt.tendsto.comp hS)
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hp : Integrable (fun k : ℕ => (1 - x⁻¹) ^ k) p.toMeasure := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hs hx).1 _)]
    exact pow_le_one₀ (hs hx).1 (hs hx).2
  have hQ (k : ℕ) :
      quadraticQuotient (1 - x⁻¹) k =
        x ^ 2 * ((1 - x⁻¹) ^ k - 1 + x⁻¹ * (k : ℝ)) := by
    have hq := pow_remainder_geometric (1 - x⁻¹) k
    rw [sub_sub_cancel] at hq
    unfold quadraticQuotient
    rw [mul_comm x⁻¹ (k : ℝ), hq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0.ne', one_pow,
      one_mul]
  change (∫ k, quadraticQuotient (1 - x⁻¹) k ∂p.toMeasure) = _
  simp_rw [hQ]
  rw [integral_const_mul,
    integral_add (f := fun k : ℕ => (1 - x⁻¹) ^ k - 1) (g := fun k : ℕ => x⁻¹ * (k : ℝ))
      (hp.sub (integrable_const _)) (hint.const_mul _),
    integral_sub hp (integrable_const _), integral_const_mul]
  unfold boundarySlowFactor generatingFunction mean
  rw [stepIntegerMeasure, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  simp only [zpow_natCast, Int.cast_natCast, Real.rpow_two,
    integral_const, probReal_univ, smul_eq_mul, one_mul, mul_comm x⁻¹]

private theorem quadraticQuotient_integral_pos {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep w ρ) (hf : FiniteSecondMoment b.law) :
    0 < ∫ k, quadraticQuotient 1 k ∂b.law.toMeasure := by
  have hs : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hfin : Integrable (fun k : ℕ => (k : ℝ) ^ 2) b.law.toMeasure := by
    unfold FiniteSecondMoment stepIntegerMeasure at hf
    rwa [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable] at hf
  have hq : Integrable (quadraticQuotient 1) b.law.toMeasure := by
    refine hfin.mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (quadraticQuotient_bounds hs k).1]
    exact (quadraticQuotient_bounds hs k).2
  obtain ⟨k, hk, hw⟩ := exists_pos_weight_above_of_boundaryStep b 1
  have hkpos : 0 < quadraticQuotient 1 k := by
    apply Finset.sum_pos' (fun j _ => by positivity)
    exact ⟨1, Finset.mem_range.mpr hk, by simp⟩
  have hm : b.law k ≠ 0 := by
    rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
      BGW.Probability.WeightedBridge.normalizedStepLaw_apply]
    apply ENNReal.div_ne_zero.mpr ⟨?_, b.mass_ne_top⟩
    exact ENNReal.coe_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero one_ne_zero (pow_ne_zero _ b.radius_pos.ne')) hw.ne')
  have hsub : {k} ⊆ Function.support (quadraticQuotient 1) := by
    intro j hj
    obtain rfl := Set.mem_singleton_iff.mp hj
    exact hkpos.ne'
  refine (integral_pos_iff_support_of_nonneg (fun k => (quadraticQuotient_bounds hs k).1)
    hq).mpr (lt_of_lt_of_le ?_ (measure_mono hsub))
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact pos_iff_ne_zero.mpr hm

/-- Stable attraction of the span-one nonleaf law in the finite-variance case. -/
theorem boundaryStableStep_compressed_of_finite {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    (hfin : FiniteSecondMoment bd.law) {i d : ℕ} (hd : 0 < d)
    (hsupp : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hsupp
    BoundaryStableStep c.law α (boundarySlowFactor c.law α) := by
  intro b c
  have : IsProbabilityMeasure (stepIntegerMeasure bd.law) :=
    stepIntegerMeasure_isProbability bd.law
  have he := hst.1.2.2.2.2.eq_two_of_integrable_sq (stepIntegerMeasure_lt_zero bd.law) hfin
  subst α
  have hi := (mean_compressed_nonleaf bd hst.1.2.2.1 hd hsupp).1
  have hc := (finiteSecondMoment_compressed_nonleaf_iff bd hd hsupp).mpr hfin
  refine ⟨⟨by norm_num, le_rfl, hi, mean_pos_of_boundaryWeight c hi, ⟨?_, ?_⟩⟩, ?_⟩
  · intro y hy
    have h := boundarySlowFactor_finite_limit c.law hi hc
    have hpos := quadraticQuotient_integral_pos c hc
    have h' := (h.comp (tendsto_id.const_mul_atTop hy)).div h hpos.ne'
    rw [div_self hpos.ne'] at h'
    change Tendsto (fun x => boundarySlowFactor c.law 2 (y * x) /
      boundarySlowFactor c.law 2 x) atTop (𝓝 1) at h'
    exact h'
  · intro s hs
    have h := boundarySlowFactor_eq c.law (α := 2) hs.2
    linarith
  · have h := boundarySlowFactor_eq c.law (α := 2) (s := 0) zero_lt_one
    simp only [sub_zero, Real.one_rpow, one_div, inv_one, one_mul] at h
    linarith

private theorem variance_pos_of_boundaryWeight {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep w ρ)
    (hi : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure b.law))
    (hf : FiniteSecondMoment b.law) :
    0 < variance (stepIntegerMeasure b.law) := by
  let μ := mean (stepIntegerMeasure b.law)
  obtain ⟨j, hj⟩ := exists_nat_gt μ
  obtain ⟨k, hk, hw⟩ := exists_pos_weight_above_of_boundaryStep b j
  have hμ : μ < (k : ℝ) := hj.trans (by exact_mod_cast hk)
  have hm : b.law k ≠ 0 := by
    rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
      BGW.Probability.WeightedBridge.normalizedStepLaw_apply]
    apply ENNReal.div_ne_zero.mpr ⟨?_, b.mass_ne_top⟩
    exact ENNReal.coe_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero one_ne_zero (pow_ne_zero _ b.radius_pos.ne')) hw.ne')
  have : IsProbabilityMeasure (stepIntegerMeasure b.law) := stepIntegerMeasure_isProbability b.law
  have hI : Integrable (fun z : ℤ => ((z : ℝ) - μ) ^ 2) (stepIntegerMeasure b.law) := by
    have h := (hf.sub (hi.const_mul (2 * μ))).add (integrable_const (μ ^ 2))
    refine h.congr (Eventually.of_forall fun z => ?_)
    dsimp
    ring
  unfold variance
  refine (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hI).mpr ?_
  have hsubset : {(k : ℤ)} ⊆ Function.support (fun z : ℤ => ((z : ℝ) - μ) ^ 2) := by
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact pow_ne_zero _ (sub_pos.mpr (by simpa using hμ)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsubset)
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  rw [show (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} by ext j; simp,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact pos_iff_ne_zero.mpr hm

/-- At finite variance the compressed norming is the square root of the compressed
variance times half the row length. -/
theorem stableNorming_compressed_of_finite {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    (hfin : FiniteSecondMoment bd.law) {i d : ℕ} (hd : 0 < d)
    (hsupp : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hsupp
    StableNorming c.law α (boundarySlowFactor c.law α)
      (fun n => Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure c.law) / 2)) := by
  intro b c
  have hi := (mean_compressed_nonleaf bd hst.1.2.2.1 hd hsupp).1
  have hf := (finiteSecondMoment_compressed_nonleaf_iff bd hd hsupp).mpr hfin
  have hv := variance_pos_of_boundaryWeight c hi hf
  refine ⟨Real.tendsto_sqrt_atTop.comp ?_, ?_⟩
  · have h := tendsto_natCast_atTop_atTop (R := ℝ)
    have h' := (h.const_mul_atTop hv).const_mul_atTop (show (0 : ℝ) < 2⁻¹ by norm_num)
    refine h'.congr' (Eventually.of_forall fun n => ?_)
    dsimp
    ring
  · simp [hf]

/-- Stable attraction and norming of the compressed nonleaf law, in either variance regime. -/
theorem boundaryStableStep_and_norming_compressed {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} (hst : BoundaryStableStep bd.law α L)
    {r : ℕ → ℝ} (hr : StableNorming bd.law α L r)
    {i d : ℕ} (hd : 0 < d)
    (hsupp : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hsupp
    let Lc := boundarySlowFactor c.law α
    let rc := if FiniteSecondMoment bd.law then
      fun n : ℕ => Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure c.law) / 2)
      else fun n : ℕ => r n / ((d : ℝ) * lukaNonleafMass bd.law ^ (1 / α))
    BoundaryStableStep c.law α Lc ∧ StableNorming c.law α Lc rc := by
  intro b c Lc rc
  by_cases hfin : FiniteSecondMoment bd.law
  · exact ⟨boundaryStableStep_compressed_of_finite bd hst hfin hd hsupp,
      by simpa only [rc, hfin, ↓reduceIte] using stableNorming_compressed_of_finite bd hst hfin hd hsupp⟩
  · exact ⟨boundaryStableStep_compressed_of_infinite bd hst hfin hd hsupp,
      by simpa only [rc, hfin, ↓reduceIte] using
        stableNorming_compressed_of_infinite bd hst hr hfin hd hsupp⟩

end BiconditionedTreesMaps.LukaBoundary
