module

public import BiconditionedTreesMaps.Proofs.LukaBoundarySpan
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Boundary tilts under affine lattice compression. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.WeightedBridge BGW.Probability.BridgeConvergence
open Filter
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundaryCompress

private theorem affine_injective {i d : ℕ} (hd : 0 < d) :
    Function.Injective (fun j : ℕ => i + d * j) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)

/-- The boundary normalizing mass splits into the shift factor and the compressed mass. -/
theorem stepTotalMass_compressWeights {w : ℕ → ℝ≥0} {i d : ℕ} (ρ : ℝ≥0)
    (hd : 0 < d) (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j) :
    stepTotalMass (tilt w 1 ρ) =
      (ρ : ℝ≥0∞) ^ i * stepTotalMass (tilt (compressWeights w i d) 1 (ρ ^ d)) := by
  classical
  let f : ℕ → ℕ := fun j => i + d * j
  let a : ℕ → ℝ≥0∞ := fun k => ↑(tilt w 1 ρ k)
  have hsub : Function.support a ⊆ Set.range f := by
    intro k hk
    have hw : w k ≠ 0 := by
      intro hw
      apply hk
      simp [a, tilt, hw]
    obtain ⟨j, hj⟩ := hs k (pos_iff_ne_zero.mpr hw)
    exact ⟨j, hj.symm⟩
  have he := (Equiv.ofInjective f (affine_injective hd)).tsum_eq
    (fun k : Set.range f => a k)
  calc
    _ = ∑' j, a (f j) := by
      change (∑' k, a k) = _
      rw [← tsum_subtype_eq_of_support_subset hsub]
      exact he.symm
    _ = _ := by
      rw [stepTotalMass, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro j
      simp [a, f, tilt, compressWeights, pow_add, pow_mul, mul_assoc]

private theorem norm_weightSeries_apply (w : ℕ → ℝ≥0) (k : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ (fun j => (w j : ℂ)) k‖ = (w k : ℝ) := by
  rw [FormalMultilinearSeries.ofScalars_norm]
  simp

/-- At a positive finite boundary, compression changes the radius from `ρ` to `ρ ^ d`. -/
theorem weightRadius_compressWeights {w : ℕ → ℝ≥0} {ρ : ℝ≥0} {i d : ℕ}
    (bd : BoundaryStep w ρ) (hd : 0 < d)
    (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j) :
    weightRadius (compressWeights w i d) = ((ρ ^ d : ℝ≥0) : ℝ≥0∞) := by
  let v := compressWeights w i d
  have hpos : (0 : ℝ) < ρ := by exact_mod_cast bd.radius_pos
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    let x : ℝ≥0 := ⟨(q : ℝ) ^ (d : ℝ)⁻¹, Real.rpow_nonneg q.coe_nonneg _⟩
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hx : x ^ d = q := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_pow]
      change ((q : ℝ) ^ (d : ℝ)⁻¹) ^ d = q
      rw [← Real.rpow_mul_natCast q.coe_nonneg, inv_mul_cancel₀ hd'.ne', Real.rpow_one]
    have hρx : ρ < x := by
      by_contra! hn
      have hh : ρ ^ d < x ^ d := hx.symm ▸ ENNReal.coe_lt_coe.mp hq
      exact (not_lt_of_ge (pow_le_pow_left' hn d)) hh
    obtain ⟨C, hC, hbound⟩ :=
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (v k : ℂ))).norm_mul_pow_le_of_lt_radius hq'
    have hw : (x : ℝ≥0∞) ≤ weightRadius w := by
      apply (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).le_radius_of_bound
        ((x : ℝ) ^ i * C)
      intro k
      rw [norm_weightSeries_apply]
      by_cases hk : 0 < w k
      · obtain ⟨j, rfl⟩ := hs k hk
        have hj := hbound j
        rw [norm_weightSeries_apply, ← hx, NNReal.coe_pow] at hj
        have := mul_le_mul_of_nonneg_left hj (pow_nonneg x.coe_nonneg i)
        simpa [v, compressWeights, pow_add, pow_mul, mul_left_comm] using this
      · simp [(not_lt.mp hk).antisymm (zero_le), mul_nonneg (pow_nonneg x.coe_nonneg i) hC.le]
    rw [bd.radius_eq] at hw
    exact hρx.not_ge (ENNReal.coe_le_coe.mp hw)
  · have hsum : Summable (fun k => (tilt w 1 ρ k : ℝ)) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp bd.mass_ne_top
    have hsub := hsum.comp_injective (affine_injective (i := i) hd)
    have hnorm : Summable (fun j =>
        ‖FormalMultilinearSeries.ofScalars ℂ (fun k => (v k : ℂ)) j‖ * (↑(ρ ^ d) : ℝ) ^ j) := by
      convert hsub.mul_left ((ρ : ℝ) ^ i)⁻¹ using 1
      funext j
      rw [norm_weightSeries_apply]
      simp only [Function.comp_apply, tilt, one_mul, NNReal.coe_mul, NNReal.coe_pow, pow_add, pow_mul]
      change _ = _ * (_ * (w (i + d * j) : ℝ))
      have hc : (ρ : ℝ) ^ i ≠ 0 := pow_ne_zero _ hpos.ne'
      dsimp [v, compressWeights]
      field_simp
    exact (FormalMultilinearSeries.ofScalars ℂ (fun k => (v k : ℂ))).le_radius_of_summable hnorm

/-- The compressed weights admit a finite boundary tilt at the compressed radius. -/
theorem boundaryStep_compressWeights {w : ℕ → ℝ≥0} {ρ : ℝ≥0} {i d : ℕ}
    (bd : BoundaryStep w ρ) (hd : 0 < d)
    (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j) :
    BoundaryStep (compressWeights w i d) (ρ ^ d) where
  radius_pos := pow_pos bd.radius_pos _
  radius_eq := weightRadius_compressWeights bd hd hs
  mass_ne_zero := by
    intro hz
    exact bd.mass_ne_zero (by rw [stepTotalMass_compressWeights ρ hd hs, hz, mul_zero])
  mass_ne_top := by
    intro hz
    apply bd.mass_ne_top
    rw [stepTotalMass_compressWeights ρ hd hs, hz]
    exact ENNReal.mul_eq_top.mpr (Or.inl ⟨pow_ne_zero _ (by exact_mod_cast bd.radius_pos.ne'), rfl⟩)

/-- The boundary law before compression is the affine image of the span-reduced law. -/
theorem map_boundaryStep_compressWeights {w : ℕ → ℝ≥0} {ρ : ℝ≥0} {i d : ℕ}
    (bd : BoundaryStep w ρ) (hd : 0 < d)
    (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j) :
    (boundaryStep_compressWeights bd hd hs).law.map (fun j => i + d * j) = bd.law := by
  classical
  ext k
  let f : ℕ → ℕ := fun j => i + d * j
  let v := compressWeights w i d
  let bc := boundaryStep_compressWeights bd hd hs
  change (bc.law.map f) k = bd.law k
  rw [PMF.map_apply]
  by_cases hk : k ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hk
    rw [tsum_eq_single j]
    · simp only [↓reduceIte, BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
        normalizedStepLaw_apply]
      rw [stepTotalMass_compressWeights ρ hd hs]
      have hfactor :
          (tilt w 1 ρ (f j) : ℝ≥0∞) =
            (ρ : ℝ≥0∞) ^ i * (tilt v 1 (ρ ^ d) j : ℝ≥0∞) := by
        simp [tilt, f, v, compressWeights, pow_add, pow_mul, mul_assoc]
      rw [hfactor, ENNReal.mul_div_mul_left _ _
        (pow_ne_zero _ (by exact_mod_cast bd.radius_pos.ne')) (by simp)]
    · intro k hkj
      exact ite_eq_right (fun hjk => hkj ((affine_injective hd) hjk).symm)
  · have hw : w k = 0 := by
      apply nonpos_iff_eq_zero.mp
      apply not_lt.mp
      intro hp
      obtain ⟨j, hj⟩ := hs k hp
      exact hk ⟨j, hj.symm⟩
    have hne (j : ℕ) : k ≠ f j := fun hj => hk ⟨j, hj.symm⟩
    simp [hne, BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw, tilt, hw]

private theorem weightedPowers_shift_summable_iff (w : ℕ → ℝ≥0) {q : ℝ} (hq : q ≠ 0) :
    Summable (fun k : ℕ => (w (k + 1) : ℝ) * q ^ k) ↔
      Summable (fun k : ℕ => (w k : ℝ) * q ^ k) := by
  rw [← summable_nat_add_iff (f := fun k : ℕ => (w k : ℝ) * q ^ k) 1]
  simp only [pow_succ, ← mul_assoc, summable_mul_right_iff hq]

/-- Removing the constant coefficient and lowering the remaining degrees preserves the radius. -/
theorem weightRadius_tail (w : ℕ → ℝ≥0) :
    weightRadius (fun k => w (k + 1)) = weightRadius w := by
  let v : ℕ → ℝ≥0 := fun k => w (k + 1)
  apply le_antisymm <;> apply ENNReal.le_of_forall_nnreal_lt <;> intro q hq
  · by_cases h : q = 0
    · simp [h]
    have hv := (FormalMultilinearSeries.ofScalars ℂ (fun k => (v k : ℂ))).summable_norm_mul_pow hq
    have hw := (weightedPowers_shift_summable_iff w (q := (q : ℝ)) (by exact_mod_cast h)).mp (by
      simpa only [norm_weightSeries_apply] using hv)
    exact (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).le_radius_of_summable (by
      simpa only [norm_weightSeries_apply] using hw)
  · by_cases h : q = 0
    · simp [h]
    have hw := (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).summable_norm_mul_pow hq
    have hv := (weightedPowers_shift_summable_iff w (q := (q : ℝ)) (by exact_mod_cast h)).mpr (by
      simpa only [norm_weightSeries_apply] using hw)
    exact (FormalMultilinearSeries.ofScalars ℂ (fun k => (v k : ℂ))).le_radius_of_summable (by
      simpa only [norm_weightSeries_apply] using hv)

/-- A finite radius forces positive weights at arbitrarily large degrees. -/
theorem exists_pos_weight_above_of_boundaryStep {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (i : ℕ) : ∃ k, i < k ∧ 0 < w k := by
  by_contra! h
  have he : ∀ᶠ k in atTop, FormalMultilinearSeries.ofScalars ℂ (fun j => (w j : ℂ)) k = 0 := by
    filter_upwards [eventually_gt_atTop i] with k hk
    have hz : w k = 0 := (h k hk).antisymm zero_le
    apply norm_eq_zero.mp
    rw [norm_weightSeries_apply, hz, NNReal.coe_zero]
  exact ENNReal.coe_ne_top (bd.radius_eq.symm.trans
    ((FormalMultilinearSeries.ofScalars ℂ (fun j => (w j : ℂ))).radius_eq_top_of_eventually_eq_zero he))

/-- The nonnegative component of the Łukasiewicz increment law has the same boundary base. -/
theorem boundaryStep_nonnegativeLukaWeights {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) : BoundaryStep (nonnegativeLukaWeights θ) ρ where
  radius_pos := bd.radius_pos
  radius_eq := (weightRadius_tail θ).trans bd.radius_eq
  mass_ne_zero := by
    obtain ⟨k, hk, hw⟩ := exists_pos_weight_above_of_boundaryStep bd 0
    apply ne_of_gt
    have hpos : 0 < tilt (nonnegativeLukaWeights θ) 1 ρ (k - 1) := by
      simpa only [tilt, one_mul, nonnegativeLukaWeights, Nat.sub_add_cancel hk] using
        mul_pos (pow_pos bd.radius_pos (k - 1)) hw
    unfold stepTotalMass
    exact (ENNReal.coe_pos.mpr hpos).trans_le (ENNReal.le_tsum (f := fun j => (tilt (nonnegativeLukaWeights θ) 1 ρ j : ℝ≥0∞)) (k - 1))
  mass_ne_top := by
    apply ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr
    have hsum := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp bd.mass_ne_top
    have h := (weightedPowers_shift_summable_iff θ (q := (ρ : ℝ))
      (by exact_mod_cast bd.radius_pos.ne')).mpr (by
        simpa [tilt, mul_comm] using hsum)
    simpa [tilt, nonnegativeLukaWeights, mul_comm] using h

/-- The nonnegative component admits an affine compression with span one at its boundary. -/
theorem exists_spanOne_nonnegativeLukaWeights {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) :
    ∃ i d : ℕ, 0 < d ∧ (∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) ∧
      WeightSpanOne (compressWeights (nonnegativeLukaWeights θ) i d) ∧
      BoundaryStep (compressWeights (nonnegativeLukaWeights θ) i d) (ρ ^ d) := by
  let w := nonnegativeLukaWeights θ
  have bw := boundaryStep_nonnegativeLukaWeights bd
  have hex : ∃ k, 0 < w k := by
    obtain ⟨k, _, hk⟩ := exists_pos_weight_above_of_boundaryStep bw 0
    exact ⟨k, hk⟩
  let i := Nat.find hex
  obtain ⟨d, hd, hs, hspan⟩ := exists_compressWeights_spanOne w i (Nat.find_spec hex)
    (fun k hk => Nat.find_min' hex hk) (exists_pos_weight_above_of_boundaryStep bw i)
  exact ⟨i, d, hd, hs, hspan, boundaryStep_compressWeights bw hd hs⟩

end BiconditionedTreesMaps.LukaBoundaryCompress
