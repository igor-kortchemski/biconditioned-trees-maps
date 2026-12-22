module

public import BiconditionedTreesMaps.Proofs.PropBridgesRounding
public import BiconditionedTreesMaps.Proofs.PropBridgesTightness
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Block convergence from the fixed-time distributions of the linearly centered walk. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.RealWalk BGW.StableTrees
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BiconditionedTreesMaps.PropBridges

private theorem stable_char_continuousAt {α : ℝ} (u : ℝ) :
    ContinuousAt (fun t => charFun (stableLawAt α t : Measure ℝ) u) 1 := by
  have heq : ∀ t : ℝ, charFun (stableLawAt α t : Measure ℝ) u =
      charFun (stableLaw α : Measure ℝ) (t ^ (1 / α) * u) := by
    intro t
    rw [stableLawAt, ProbabilityMeasure.toMeasure_map, charFun_map_mul]
  simp_rw [heq]
  exact (continuous_charFun (μ := (stableLaw α : Measure ℝ))).continuousAt.comp
    ((Real.continuousAt_rpow_const 1 (1 / α) (Or.inl one_ne_zero)).mul continuousAt_const)

private theorem stable_char_ne_zero {α : ℝ} (hα : 1 < α ∧ α ≤ 2) (u t : ℝ) :
    charFun (stableLawAt α t : Measure ℝ) u ≠ 0 := by
  rw [stableLawAt, ProbabilityMeasure.toMeasure_map, charFun_map_mul, charFun_stableLaw hα,
    Scalar.stableCF]
  exact Complex.exp_ne_zero _

private theorem stable_char_add {α : ℝ} (hα : 1 < α ∧ α ≤ 2) (u : ℝ) {t s : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) :
    charFun (stableLawAt α (t + s) : Measure ℝ) u =
      charFun (stableLawAt α t : Measure ℝ) u * charFun (stableLawAt α s : Measure ℝ) u := by
  rcases hs.eq_or_lt with rfl | hs
  · have heq : (stableLawAt α 0 : Measure ℝ) = Measure.dirac 0 := by
      have ha : 0 < 1 / α := by have := hα.1; positivity
      rw [stableLawAt, ProbabilityMeasure.toMeasure_map, Real.zero_rpow ha.ne']
      simp
    rw [add_zero, heq, charFun_dirac, inner_zero_left, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one]
  · rw [← stableLawAt_conv hα ht hs, charFun_conv]

private theorem charFun_map_sub_real (P : ProbabilityMeasure ℝ) (c u : ℝ) :
    charFun (P.map (fun x : ℝ => x - c) : Measure ℝ) u =
      charFun (P : Measure ℝ) u * Complex.exp (-(u * c : ℝ) * Complex.I) := by
  simp only [ProbabilityMeasure.toMeasure_map, sub_eq_add_neg, charFun_map_add_const, Real.inner_apply,
    neg_mul, Complex.ofReal_neg, mul_comm c u]

private theorem rowTransform_charFun (ν : ProbabilityMeasure ℝ) (b : ℝ) (n : ℕ) (u t : ℝ) :
    charFun ((sumLaw ν ⌊(n : ℝ) * t⌋₊).map (fun x : ℝ => x - b * t) : Measure ℝ) u =
      rowTransform (charFun (ν : Measure ℝ) u) (-(-u) * b) n t := by
  rw [charFun_map_sub_real, charFun_sumLaw, rowTransform]
  congr 2
  push_cast
  ring

/-- Fixed-time convergence with linear centering implies that the centering
per step tends to zero and that all moving grid-centered blocks converge. -/
theorem stable_gridBlockLimits (ν : ℕ → ProbabilityMeasure ℝ) (b : ℕ → ℝ)
    {α : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hfix : ∀ t > 0, Tendsto (fun n => (sumLaw (ν n) ⌊(n : ℝ) * t⌋₊).map
      (fun x : ℝ => x - b n * t)) atTop (𝓝 (stableLawAt α t))) :
    Tendsto (fun n => b n / (n : ℝ)) atTop (𝓝 0) ∧
    ∀ {q k : ℕ → ℕ} {t : ℝ}, Tendsto q atTop atTop → 0 ≤ t →
      Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 t) →
      Tendsto (fun n => (sumLaw (ν (q n)) (k n)).map
        (fun x : ℝ => x - b (q n) * ((k n : ℝ) / q n))) atTop (𝓝 (stableLawAt α t)) := by
  have hnorm (u : ℝ) (n : ℕ) : ‖charFun (ν n : Measure ℝ) u‖ ≤ 1 := by
    simpa only [probReal_univ] using norm_charFun_le (μ := (ν n : Measure ℝ)) u
  have hfix' (u t : ℝ) (ht : 0 < t) :
      Tendsto (fun n => rowTransform (charFun (ν n : Measure ℝ) u) (u * b n) n t)
        atTop (𝓝 (charFun (stableLawAt α t : Measure ℝ) u)) := by
    have h := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (hfix t ht) u
    simpa only [rowTransform_charFun, neg_neg] using h
  constructor
  · apply tendsto_center_per_step (z := fun u n => charFun (ν n : Measure ℝ) (-u))
      (F := fun u t => charFun (stableLawAt α t : Measure ℝ) (-u))
      (fun u => hnorm (-u)) (fun u => stable_char_continuousAt (-u))
      (fun u t _ => stable_char_ne_zero hα (-u) t) (fun u => hfix' (-u))
    exact fun u _ _ ht hs => stable_char_add hα (-u) ht hs.le
  · intro q k t hq ht hk
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    have h := tendsto_movingBlock_transform_subseq (hnorm u) (stable_char_continuousAt (α := α) u)
      (stable_char_ne_zero hα u 1) (hfix' u) hq ht hk (fun _ hs => stable_char_add hα u hs ht)
    simp_rw [charFun_map_sub_real, charFun_sumLaw]
    refine h.congr fun n => ?_
    congr 2
    push_cast
    ring

end BiconditionedTreesMaps.PropBridges
