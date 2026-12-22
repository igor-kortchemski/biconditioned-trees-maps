module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryNorming

/-! Size divided by the squared stable norming in both variance regimes. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction Filter MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal Topology Asymptotics

namespace BiconditionedTreesMaps.LukaBoundary

/-- At the finite-variance scale, the offspring variance is strictly positive. -/
theorem variance_pos_of_norming {p : PMF ℕ} {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hr : StableNorming p α L r) (hf : FiniteSecondMoment p) :
    0 < variance (stepIntegerMeasure p) := by
  have he := hr.2
  simp only [hf, ↓reduceIte] at he
  obtain ⟨l, hl, hrp⟩ := ((eventually_gt_atTop 0).and
    (hr.1.eventually_gt_atTop 0)).exists
  rw [he l hl, Real.sqrt_pos] at hrp
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (by norm_num)).mp hrp) (Nat.cast_nonneg l)

/-- The square-root scale dominates the size scale exactly in the infinite-variance case. -/
theorem length_div_norming_sq {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ} (hst : BoundaryStableStep bd.law α L)
    (hr : StableNorming bd.law α L r) :
    Tendsto (fun n : ℕ => (n : ℝ) / r n ^ 2) atTop
      (𝓝 (if FiniteSecondMoment bd.law then 2 / variance (stepIntegerMeasure bd.law) else 0)) := by
  by_cases hf : FiniteSecondMoment bd.law
  · have hvar := variance_pos_of_norming hr hf
    have hs := hr.2
    simp only [hf, ↓reduceIte] at hs ⊢
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hs n hn, Real.sq_sqrt (by positivity)]
    field_simp
  · have hs := hr.2
    simp only [hf, ↓reduceIte] at hs ⊢
    have hrp := hr.1.eventually_gt_atTop 0
    have ht := (Asymptotics.isEquivalent_iff_tendsto_one
      (hrp.mono fun _ h => (Real.rpow_pos_of_pos h α).ne')).mp hs.symm
    have hRem : Tendsto (fun s : ℝ => (1 - s) ^ (2 : ℕ) /
        ((1 - s) ^ α * L (1 / (1 - s)))) (𝓝[<] 1) (𝓝 0) := by
      rcases lt_or_eq_of_le hst.1.2.1 with hα | rfl
      · exact tendsto_quadratic_div_remainder_stable bd hst hα
      · exact tendsto_quadratic_div_remainder_gaussian bd hst hf
    have hInv := hr.1.inv_tendsto_atTop
    let x (n : ℕ) := 1 - (r n)⁻¹
    have hx : Tendsto x atTop (𝓝[<] (1 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa [x] using (tendsto_const_nhds (x := (1 : ℝ))).sub hInv, ?_⟩
      exact hrp.mono fun n hn => sub_lt_self _ (inv_pos.mpr hn)
    have hSmall : Tendsto (fun n => r n ^ α / (r n ^ 2 * L (r n))) atTop (𝓝 0) := by
      refine (hRem.comp hx).congr' ?_
      filter_upwards [hrp] with n hn
      dsimp [x]
      rw [sub_sub_cancel, one_div, inv_inv, Real.inv_rpow hn.le, inv_pow]
      by_cases hL : L (r n) = 0
      · simp [hL]
      · field_simp [hL, (Real.rpow_pos_of_pos hn α).ne']
    have hprod := ht.mul hSmall
    simp only [mul_zero, Pi.div_apply] at hprod
    refine hprod.congr' ?_
    filter_upwards [hrp, ht.eventually (lt_mem_nhds zero_lt_one)] with n hn hLpos
    have hL : L (r n) ≠ 0 := by
      intro hz
      simp [hz] at hLpos
    field_simp [(Real.rpow_pos_of_pos hn α).ne']

end BiconditionedTreesMaps.LukaBoundary
