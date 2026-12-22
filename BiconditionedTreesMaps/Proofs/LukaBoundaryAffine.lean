module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryCompressedLaw
public import BiconditionedTreesMaps.Defs.WalksBase
import BGW.StableTrees.LeafConditioning.LeafMass.YLaw

/-! Generating functions and moments under the affine change of bridge increments. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace BiconditionedTreesMaps.LukaBoundaryCompress

/-- Pushing natural increments to integer increments preserves probability mass. -/
theorem stepIntegerMeasure_isProbability (p : PMF ℕ) :
    IsProbabilityMeasure (stepIntegerMeasure p) := by
  unfold stepIntegerMeasure
  infer_instance

/-- An affine map of natural increments gives the same affine map of their integer laws. -/
theorem stepIntegerMeasure_map_affine (p : PMF ℕ) (i d : ℕ) :
    stepIntegerMeasure (p.map (fun k => i + d * k)) =
      (stepIntegerMeasure p).map (fun z => (d : ℤ) * z + (i : ℤ)) := by
  have hm := PMF.toMeasure_map (fun k : ℕ => i + d * k) p (measurable_of_countable _)
  unfold stepIntegerMeasure
  rw [← hm,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext k
  simp [add_comm]

/-- At a positive argument the affine change acts by a power substitution and a monomial. -/
theorem generatingFunction_map_affine (p : PMF ℕ) (i d : ℕ) {s : ℝ} (hs : 0 < s) :
    generatingFunction (stepIntegerMeasure (p.map (fun k => i + d * k))) s =
      s ^ i * generatingFunction (stepIntegerMeasure p) (s ^ d) := by
  rw [stepIntegerMeasure_map_affine, generatingFunction,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    generatingFunction, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [zpow_add₀ hs.ne', zpow_mul, zpow_natCast, zpow_natCast, mul_comm]

/-- Finite first moment is preserved by compression. -/
theorem integrable_map_affine_iff (p : PMF ℕ) (i : ℕ) {d : ℕ} (hd : 0 < d) :
    Integrable (fun z : ℤ => (z : ℝ))
        (stepIntegerMeasure (p.map (fun k => i + d * k))) ↔
      Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p) := by
  have : IsProbabilityMeasure (stepIntegerMeasure p) := stepIntegerMeasure_isProbability p
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [stepIntegerMeasure_map_affine,
    integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
  change Integrable (fun z : ℤ => ((↑d * z + ↑i : ℤ) : ℝ)) _ ↔ _
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  constructor
  · intro h
    convert (h.sub (integrable_const (i : ℝ))).const_mul (d : ℝ)⁻¹ using 1
    ext z
    dsimp
    field_simp
    ring
  · intro h
    exact (h.const_mul (d : ℝ)).add (integrable_const (i : ℝ))

/-- Finiteness of the second moment is preserved by compression. -/
theorem finiteSecondMoment_map_affine_iff (p : PMF ℕ) (i : ℕ) {d : ℕ} (hd : 0 < d) :
    FiniteSecondMoment (p.map (fun k => i + d * k)) ↔ FiniteSecondMoment p := by
  have : IsProbabilityMeasure (stepIntegerMeasure p) := stepIntegerMeasure_isProbability p
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold FiniteSecondMoment
  rw [stepIntegerMeasure_map_affine,
    integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
  change Integrable (fun z : ℤ => (((↑d * z + ↑i : ℤ) : ℝ) ^ 2)) _ ↔ _
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [← memLp_two_iff_integrable_sq (by fun_prop), ← memLp_two_iff_integrable_sq (by fun_prop)]
  constructor
  · intro h
    convert (h.sub (memLp_const (i : ℝ))).const_mul (d : ℝ)⁻¹ using 1
    ext z
    dsimp
    field_simp
    ring
  · intro h
    exact (h.const_mul (d : ℝ)).add (memLp_const (i : ℝ))

/-- The first moment transforms affinely. -/
theorem mean_map_affine (p : PMF ℕ) (i d : ℕ)
    (hp : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    mean (stepIntegerMeasure (p.map (fun k => i + d * k))) =
      (d : ℝ) * mean (stepIntegerMeasure p) + i := by
  have : IsProbabilityMeasure (stepIntegerMeasure p) := stepIntegerMeasure_isProbability p
  rw [stepIntegerMeasure_map_affine, BGW.StableTrees.LeafConditioning.LeafMass.YLaw.mean_map_affine
    _ hp, Int.cast_natCast, Int.cast_natCast]

/-- Translation cancels in the variance, and dilation contributes the squared lattice step. -/
theorem variance_map_affine (p : PMF ℕ) (i d : ℕ)
    (hp : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    BGW.Probability.RandomWalk.variance (stepIntegerMeasure (p.map (fun k => i + d * k))) =
      (d : ℝ) ^ 2 * BGW.Probability.RandomWalk.variance (stepIntegerMeasure p) := by
  unfold BGW.Probability.RandomWalk.variance
  rw [mean_map_affine p i d hp, stepIntegerMeasure_map_affine,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

end BiconditionedTreesMaps.LukaBoundaryCompress
