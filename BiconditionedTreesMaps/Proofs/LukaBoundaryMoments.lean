module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
public import BiconditionedTreesMaps.Proofs.LukaSeparation
public import BiconditionedTreesMaps.Proofs.LukaSmall
public import BiconditionedTreesMaps.Proofs.BoundaryBridges
public import BiconditionedTreesMaps.Proofs.LukaBoundaryTransfer
public import BiconditionedTreesMaps.Proofs.LukaBoundaryAffine

/-! Boundary Łukasiewicz excursions for Theorem 4.4 (i) and (ii). -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction BGW.Skorokhod Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps

namespace LukaBoundary

/-- The nonnegative step weights associated with the positive outdegrees. -/
abbrev boundaryWeights (θ : ℕ → ℝ≥0) : ℕ → ℝ≥0 := nonnegativeLukaWeights θ

/-- Nonleaf mass in terms of the boundary law. -/
lemma lukaNonleafMass_eq_one_sub_apply_zero {p : PMF ℕ} :
    lukaNonleafMass p = 1 - (p 0).toReal := rfl

/-- The boundary complement `d = P(Z > 0) / E[Z]`. -/
lemma lukaComplement_eq {p : PMF ℕ} :
    lukaComplement p = (1 - (p 0).toReal) / mean (stepIntegerMeasure p) := rfl

/-- `A = 1 - d` with `d = lukaComplement p`. -/
lemma one_sub_lukaComplement (p : PMF ℕ) :
    1 - lukaComplement p =
      1 - lukaNonleafMass p / mean (stepIntegerMeasure p) := rfl

/-- `1 + A/d = 1/d` for `d = 1 - A`. -/
lemma one_add_div_one_sub (A : ℝ) (h : 1 - A ≠ 0) :
    1 + A / (1 - A) = 1 / (1 - A) := by
  field_simp [h]
  ring

/-- The leaf deviation is the compressed endpoint deviation, rescaled by `d`. -/
lemma leafDeviation_eq_endpointDeviation {p : PMF ℕ} (n K : ℕ) (hKn : K ≤ n)
    (hm : mean (stepIntegerMeasure p) ≠ 0) (hd : lukaComplement p ≠ 0) :
    lukaComplement p *
        (((K : ℝ) - 1) - ((n - K : ℕ) : ℝ) * ((1 - lukaComplement p) / lukaComplement p)) +
        lukaComplement p =
      lukaLeafDeviation p n K := by
  unfold lukaLeafDeviation lukaComplement at *
  rw [Nat.cast_sub hKn]
  have ha : lukaNonleafMass p ≠ 0 := by
    intro h
    exact hd (by simp [h])
  field_simp [hm, hd, ha]
  ring

/-- Weights supported only on even outdegrees. -/
def evenTheta (k : ℕ) : ℝ≥0 := if k % 2 = 0 then 1 else 0

/-- The nonnegative-step weights of `evenTheta` are supported on odd increments, so they
fail span one (`2 ∣ 1` would be required). -/
theorem not_weightSpanOne_evenTheta :
    ¬ WeightSpanOne (nonnegativeLukaWeights evenTheta) := by
  intro hspan
  have hdiv : ∀ k : ℕ, 0 < nonnegativeLukaWeights evenTheta k → (2 : ℤ) ∣ (k : ℤ) - 1 := by
    intro k hk
    simp only [nonnegativeLukaWeights, evenTheta] at hk
    split_ifs at hk with h
    · have hk1 : (k + 1) % 2 = 0 := h
      omega
    · simp at hk
  have h21 : (2 : ℕ) ∣ 1 := hspan 2 1 hdiv
  norm_num at h21

private theorem real_tiltMass_eq {w : ℕ → ℝ≥0} {ρ : ℝ≥0} :
    (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ)).toReal =
      ∑' k : ℕ, (w k : ℝ) * (ρ : ℝ) ^ k := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq]
  · simp only [WeightedBridge.tilt, ENNReal.coe_toReal, NNReal.coe_mul,
      NNReal.coe_pow, one_mul]
    exact tsum_congr (fun _ => mul_comm _ _)
  · exact fun _ => ENNReal.coe_ne_top

private theorem summable_weightedPowers {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {x : ℝ} (hx : x ∈ Icc 0 (ρ : ℝ)) :
    Summable (fun k : ℕ => (w k : ℝ) * x ^ k) := by
  have hs := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp bd.mass_ne_top
  refine Summable.of_nonneg_of_le (g := fun k : ℕ => (w k : ℝ) * x ^ k)
    (f := fun k : ℕ => (w k : ℝ) * (ρ : ℝ) ^ k) ?_ ?_ ?_
  · intro k
    exact mul_nonneg (w k).coe_nonneg (pow_nonneg hx.1 k)
  · intro k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (w k).coe_nonneg
  · simpa [WeightedBridge.tilt, mul_comm] using hs

private theorem tsum_weightedPowers_split {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {x : ℝ} (hx : x ∈ Icc 0 (ρ : ℝ)) :
    (∑' k : ℕ, (θ k : ℝ) * x ^ k) =
      θ 0 + x * ∑' k : ℕ, (nonnegativeLukaWeights θ k : ℝ) * x ^ k := by
  rw [(summable_weightedPowers bd hx).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, mul_one]
  congr 1
  apply tsum_congr
  intro k
  simp only [nonnegativeLukaWeights, pow_succ]
  ring

/-- The nonnegative bridge has the generating function of the positive offspring law,
conditioned on positivity and shifted by one. -/
theorem generatingFunction_nonnegative_boundary {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
    lukaNonleafMass bd.law * s * generatingFunction (stepIntegerMeasure b.law) s =
      generatingFunction (stepIntegerMeasure bd.law) s - (bd.law 0).toReal := by
  intro b
  let F (x : ℝ) := ∑' k : ℕ, (θ k : ℝ) * x ^ k
  let G (x : ℝ) := ∑' k : ℕ, (nonnegativeLukaWeights θ k : ℝ) * x ^ k
  have hρ : (0 : ℝ) ≤ ρ := ρ.coe_nonneg
  have hF : F ρ ≠ 0 := by
    rw [show F ρ = _ from real_tiltMass_eq.symm]
    exact (ENNReal.toReal_pos bd.mass_ne_zero bd.mass_ne_top).ne'
  have hG : G ρ ≠ 0 := by
    rw [show G ρ = _ from real_tiltMass_eq.symm]
    exact (ENNReal.toReal_pos b.mass_ne_zero b.mass_ne_top).ne'
  have hsplit : F ρ = θ 0 + (ρ : ℝ) * G ρ := tsum_weightedPowers_split bd ⟨hρ, le_rfl⟩
  have hsplit' : F (ρ * s) = θ 0 + (ρ * s) * G (ρ * s) :=
    tsum_weightedPowers_split bd ⟨mul_nonneg hρ hs.1, mul_le_of_le_one_right hρ hs.2⟩
  have hp0 : (bd.law 0).toReal = (θ 0 : ℝ) / F ρ := by
    rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
      WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div, real_tiltMass_eq]
    simp [WeightedBridge.tilt, F]
  have hg (w : ℕ → ℝ≥0) (bw : BoundaryStep w ρ) :
      generatingFunction (stepIntegerMeasure bw.law) s =
        (∑' k : ℕ, (w k : ℝ) * ((ρ : ℝ) * s) ^ k) /
          (∑' k : ℕ, (w k : ℝ) * (ρ : ℝ) ^ k) :=
    generatingFunction_stepIntegerMeasure_tilt w ρ bw.mass_ne_zero bw.mass_ne_top hs
  rw [lukaNonleafMass, hp0, hg θ bd, hg _ b]
  change (1 - (θ 0 : ℝ) / F ρ) * s * (G (ρ * s) / G ρ) =
    F (ρ * s) / F ρ - (θ 0 : ℝ) / F ρ
  field_simp [hF, hG]
  rw [mul_comm s (ρ : ℝ), hsplit, hsplit']
  ring

private theorem real_boundary_atom {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ) (k : ℕ) :
    (bd.law k).toReal = (w k : ℝ) * (ρ : ℝ) ^ k /
      (∑' j : ℕ, (w j : ℝ) * (ρ : ℝ) ^ j) := by
  rw [BoundaryStep.law, normalizedTiltAt, normalizedTiltStepLaw,
    WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div, real_tiltMass_eq]
  simp [WeightedBridge.tilt, mul_comm]

private theorem nonleafMass_eq_mass_ratio {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ) :
    lukaNonleafMass bd.law = (ρ : ℝ) *
      (∑' j : ℕ, (nonnegativeLukaWeights θ j : ℝ) * (ρ : ℝ) ^ j) /
      (∑' j : ℕ, (θ j : ℝ) * (ρ : ℝ) ^ j) := by
  let F := ∑' j : ℕ, (θ j : ℝ) * (ρ : ℝ) ^ j
  let G := ∑' j : ℕ, (nonnegativeLukaWeights θ j : ℝ) * (ρ : ℝ) ^ j
  have hF : F ≠ 0 := by
    rw [show F = _ from real_tiltMass_eq.symm]
    exact (ENNReal.toReal_pos bd.mass_ne_zero bd.mass_ne_top).ne'
  have heq : F = θ 0 + (ρ : ℝ) * G :=
    tsum_weightedPowers_split bd ⟨ρ.coe_nonneg, le_rfl⟩
  rw [lukaNonleafMass, real_boundary_atom]
  simp only [pow_zero, mul_one]
  change 1 - (θ 0 : ℝ) / F = (ρ : ℝ) * G / F
  field_simp [hF]
  rw [heq]
  ring

/-- The nonleaf mass is positive at a positive finite boundary. -/
theorem lukaNonleafMass_pos_of_boundaryStep {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) : 0 < lukaNonleafMass bd.law := by
  let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
  rw [nonleafMass_eq_mass_ratio, ← real_tiltMass_eq, ← real_tiltMass_eq]
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast bd.radius_pos
  exact div_pos (mul_pos hρ (ENNReal.toReal_pos b.mass_ne_zero b.mass_ne_top))
    (ENNReal.toReal_pos bd.mass_ne_zero bd.mass_ne_top)

/-- The positive offspring atoms, shifted by one, are proportional to the
nonnegative-step boundary atoms. -/
theorem nonnegative_boundary_atom {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ) (k : ℕ) :
    let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
    lukaNonleafMass bd.law * (b.law k).toReal = (bd.law (k + 1)).toReal := by
  intro b
  rw [nonleafMass_eq_mass_ratio bd, real_boundary_atom b, real_boundary_atom bd]
  let F := ∑' j : ℕ, (θ j : ℝ) * (ρ : ℝ) ^ j
  let G := ∑' j : ℕ, (nonnegativeLukaWeights θ j : ℝ) * (ρ : ℝ) ^ j
  have hF : F ≠ 0 := by
    rw [show F = _ from real_tiltMass_eq.symm]
    exact (ENNReal.toReal_pos bd.mass_ne_zero bd.mass_ne_top).ne'
  have hG : G ≠ 0 := by
    rw [show G = _ from real_tiltMass_eq.symm]
    exact (ENNReal.toReal_pos b.mass_ne_zero b.mass_ne_top).ne'
  change ((ρ : ℝ) * G / F) * ((θ (k + 1) : ℝ) * (ρ : ℝ) ^ k / G) =
    (θ (k + 1) : ℝ) * (ρ : ℝ) ^ (k + 1) / F
  rw [pow_succ]
  field_simp

private theorem integrable_stepIntegerMeasure_iff {p : PMF ℕ} (f : ℤ → ℝ) :
    Integrable f (stepIntegerMeasure p) ↔ Summable (fun k : ℕ => (p k).toReal * ‖f k‖) := by
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable, ← Measure.sum_smul_dirac p.toMeasure]
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Function.comp_apply, id_eq]
    using (integrable_sum_dirac_iff (f := f ∘ (fun k : ℕ => (k : ℤ)))
      (x := id) (c := fun k : ℕ => p k) p.apply_ne_top)

private theorem mean_eq_tsum_of_integrable {p : PMF ℕ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    mean (stepIntegerMeasure p) = ∑' k : ℕ, (p k).toReal * k := by
  rw [stepIntegerMeasure] at hint
  rw [mean, stepIntegerMeasure]
  rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable] at hint
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  simpa only [Function.comp_apply, Int.cast_natCast, smul_eq_mul] using
    PMF.integral_eq_tsum p _ hint

/-- Conditioning on positive offspring and subtracting one gives mean
`m / P(Z > 0) - 1` for the nonnegative bridge increments. -/
theorem nonnegative_boundary_mean {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law)) :
    let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
    Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure b.law) ∧
    lukaNonleafMass bd.law * (mean (stepIntegerMeasure b.law) + 1) =
      mean (stepIntegerMeasure bd.law) := by
  intro b
  let a := lukaNonleafMass bd.law
  have ha := lukaNonleafMass_pos_of_boundaryStep bd
  have hsum : Summable (fun k : ℕ => (bd.law k).toReal * (k : ℝ)) := by
    simpa only [Int.cast_natCast, Real.norm_natCast] using
      (integrable_stepIntegerMeasure_iff _).mp hint
  have htail := (summable_nat_add_iff 1).mpr hsum
  have htilt : Summable (fun k : ℕ => (b.law k).toReal * ((k : ℝ) + 1)) := by
    apply (htail.mul_left a⁻¹).congr
    intro k
    rw [← nonnegative_boundary_atom bd k, Nat.cast_add, Nat.cast_one, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ ha.ne', one_mul]
  have htilt₁ : Summable (fun k : ℕ => (b.law k).toReal * (k : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun _ => by gcongr; linarith) htilt
  have hq : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure b.law) :=
    (integrable_stepIntegerMeasure_iff _).mpr (by
      simpa only [Int.cast_natCast, Real.norm_natCast] using htilt₁)
  have hpmf : Summable (fun k : ℕ => (b.law k).toReal) := by
    exact ENNReal.summable_toReal (by rw [b.law.tsum_coe]; exact ENNReal.one_ne_top)
  have hall : (∑' k : ℕ, (b.law k).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k => (b.law).apply_ne_top k), b.law.tsum_coe, ENNReal.toReal_one]
  refine ⟨hq, ?_⟩
  rw [mean_eq_tsum_of_integrable hq, ← hall, ← htilt₁.tsum_add hpmf,
    ← tsum_mul_left, mean_eq_tsum_of_integrable hint, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  apply tsum_congr
  intro k
  rw [← nonnegative_boundary_atom bd k]
  push_cast
  ring

/-- The nonnegative boundary law has finite second moment exactly when the offspring law does. -/
theorem finiteSecondMoment_nonnegative_boundary_iff {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) :
    FiniteSecondMoment (LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd).law ↔
      FiniteSecondMoment bd.law := by
  let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
  let a := lukaNonleafMass bd.law
  have ha : 0 < a := lukaNonleafMass_pos_of_boundaryStep bd
  have hsum (p : PMF ℕ) : FiniteSecondMoment p ↔
      Summable (fun k : ℕ => (p k).toReal * (k : ℝ) ^ 2) := by
    unfold FiniteSecondMoment
    rw [integrable_stepIntegerMeasure_iff]
    simp
  rw [hsum, hsum, ← summable_nat_add_iff (f := fun k : ℕ =>
    (bd.law k).toReal * (k : ℝ) ^ 2) 1]
  change Summable (fun k : ℕ => (b.law k).toReal * (k : ℝ) ^ 2) ↔ _
  simp only [← nonnegative_boundary_atom bd, Nat.cast_add, Nat.cast_one, mul_assoc]
  change _ ↔ Summable (fun k : ℕ => a * ((b.law k).toReal * ((k : ℝ) + 1) ^ 2))
  rw [summable_mul_left_iff ha.ne']
  constructor
  · intro h
    have hmass : Summable (fun k : ℕ => (b.law k).toReal) :=
      ENNReal.summable_toReal (by rw [b.law.tsum_coe]; exact ENNReal.one_ne_top)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      ((h.add hmass).mul_left 2)
    intro k
    have hle : ((k : ℝ) + 1) ^ 2 ≤ 2 * ((k : ℝ) ^ 2 + 1) := by
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    calc
      _ ≤ (b.law k).toReal * (2 * ((k : ℝ) ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
      _ = _ := by ring
  · intro h
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h
    gcongr
    linarith

/-- The nonnegative bridge mean is the ratio of the limiting leaf and nonleaf
proportions. Both proportions are strictly positive. -/
theorem nonnegative_boundary_proportions {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law)) :
    let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
    lukaComplement bd.law ∈ Ioo 0 1 ∧
      mean (stepIntegerMeasure b.law) = (1 - lukaComplement bd.law) / lukaComplement bd.law := by
  intro b
  obtain ⟨hbint, hm⟩ := nonnegative_boundary_mean bd hint
  have ha := lukaNonleafMass_pos_of_boundaryStep bd
  obtain ⟨k, hk, hw⟩ := LukaBoundaryCompress.exists_pos_weight_above_of_boundaryStep b 0
  have hmass : 0 < (b.law k).toReal := by
    rw [real_boundary_atom b k, ← real_tiltMass_eq]
    exact div_pos (mul_pos (by exact_mod_cast hw) (pow_pos (by exact_mod_cast bd.radius_pos) _))
      (ENNReal.toReal_pos b.mass_ne_zero b.mass_ne_top)
  have hsum : Summable (fun j : ℕ => (b.law j).toReal * (j : ℝ)) := by
    simpa only [Int.cast_natCast, Real.norm_natCast] using
      (integrable_stepIntegerMeasure_iff _).mp hbint
  have hb : 0 < mean (stepIntegerMeasure b.law) := by
    rw [mean_eq_tsum_of_integrable hbint]
    exact (mul_pos hmass (Nat.cast_pos.mpr hk)).trans_le
      (hsum.le_tsum k (fun j _ => by positivity))
  have hmpos : 0 < mean (stepIntegerMeasure bd.law) := hm ▸ mul_pos ha (by linarith)
  have hlt : lukaNonleafMass bd.law < mean (stepIntegerMeasure bd.law) := by
    rw [← hm]
    nlinarith
  have hd : lukaComplement bd.law ∈ Ioo 0 1 :=
    ⟨div_pos ha hmpos, (div_lt_one hmpos).mpr hlt⟩
  refine ⟨hd, ?_⟩
  have heq : lukaComplement bd.law * (mean (stepIntegerMeasure b.law) + 1) = 1 := by
    rw [lukaComplement, div_mul_eq_mul_div, hm, div_self hmpos.ne']
  apply (eq_div_iff hd.1.ne').mpr
  linarith [mul_comm (mean (stepIntegerMeasure b.law)) (lukaComplement bd.law)]

/-- The nonnegative bridge's exact endpoint deviation on a compatible row. -/
theorem nonnegative_boundary_endpointDeviation {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) :
    let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
    ((K - 1 : ℕ) : ℝ) - ((n - K : ℕ) : ℝ) * mean (stepIntegerMeasure b.law) =
      lukaLeafDeviation bd.law n K / lukaComplement bd.law - 1 := by
  intro b
  obtain ⟨hd, hm⟩ := nonnegative_boundary_proportions bd hint
  have hm0 : mean (stepIntegerMeasure bd.law) ≠ 0 := by
    intro hz
    simpa [lukaComplement, hz] using hd.1
  have heq := leafDeviation_eq_endpointDeviation n K hKn hm0 hd.1.ne'
  rw [Nat.cast_sub hK, Nat.cast_one, hm]
  apply (eq_sub_iff_add_eq.mpr ?_)
  apply (eq_div_iff hd.1.ne').mpr
  linear_combination heq

/-- The nonnegative bridge's centered generating-function remainder is obtained
by subtracting the quadratic term from the offspring remainder. -/
theorem generatingFunction_nonnegative_boundary_remainder {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ}
    (hst : BoundaryStableStep bd.law α L) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
    lukaNonleafMass bd.law * s *
        (generatingFunction (stepIntegerMeasure b.law) s - 1 +
          mean (stepIntegerMeasure b.law) * (1 - s)) =
      (1 - s) ^ α * L (1 / (1 - s)) - (1 - s) ^ (2 : ℕ) * L 1 := by
  intro b
  obtain ⟨_, hm⟩ := nonnegative_boundary_mean bd hst.1.2.2.1
  have ha := generatingFunction_nonnegative_boundary bd (s := s) ⟨hs.1.le, hs.2.le⟩
  have hz : generatingFunction (stepIntegerMeasure bd.law) 0 = (bd.law 0).toReal := by
    change generatingFunction (stepIntegerMeasure
      (normalizedTiltAt θ ρ bd.mass_ne_zero bd.mass_ne_top)) 0 = _
    rw [generatingFunction_stepIntegerMeasure_tilt θ ρ bd.mass_ne_zero bd.mass_ne_top
      (s := 0) ⟨le_rfl, zero_le_one⟩, real_boundary_atom]
    rw [mul_zero, tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  have hL : L 1 = mean (stepIntegerMeasure bd.law) - lukaNonleafMass bd.law := by
    have h := hst.2
    rw [hz] at h
    unfold lukaNonleafMass
    linarith
  rw [hst.1.2.2.2.2.expansion s hs] at ha
  have hp0 : (bd.law 0).toReal = 1 - lukaNonleafMass bd.law := by
    unfold lukaNonleafMass
    ring
  rw [hp0] at ha
  rw [← hm] at ha
  rw [hL, ← hm]
  linear_combination ha

/-- The leaf-rate tilt equation is equivalent to matching the nonnegative
increment mean to the leaf-to-nonleaf ratio. -/
theorem lukaLeafRate_eq_of_tiltMean {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    {q : ℝ} (hq : InteriorTilt θ q) :
    lukaLeafRate θ q = 1 - 1 / (1 + tiltMean (nonnegativeLukaWeights θ) q) := by
  let w := nonnegativeLukaWeights θ
  let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
  have hw : InteriorTilt w q := ⟨hq.1, by rw [b.radius_eq, ← bd.radius_eq]; exact hq.2⟩
  have hqr : q < (ρ : ℝ) := by
    have hr := hq.2
    rwa [bd.radius_eq, ENNReal.ofReal_lt_coe_iff hq.1.le] at hr
  have hθ : ∃ k, 0 < θ k := by
    obtain ⟨k, _, hk⟩ := LukaBoundaryCompress.exists_pos_weight_above_of_boundaryStep bd 0
    exact ⟨k, hk⟩
  have hwpos : ∃ k, 0 < w k := by
    obtain ⟨k, _, hk⟩ := LukaBoundaryCompress.exists_pos_weight_above_of_boundaryStep b 0
    exact ⟨k, hk⟩
  let F := ∑' k : ℕ, (θ k : ℝ) * q ^ k
  let G := ∑' k : ℕ, (w k : ℝ) * q ^ k
  let J := ∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k
  let M := ∑' k : ℕ, (k : ℝ) * (θ k : ℝ) * q ^ k
  have hF : 0 < F := by
    simpa only [F, BulkLLT.weightPGF_re_eq_tsum] using BulkLLT.weightPGF_re_pos θ hq.1 hq.2 hθ
  have hG : 0 < G := by
    simpa only [G, BulkLLT.weightPGF_re_eq_tsum] using BulkLLT.weightPGF_re_pos w hw.1 hw.2 hwpos
  have hJ : 0 ≤ J := tsum_nonneg fun k =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (w k).coe_nonneg) (pow_nonneg hq.1.le k)
  have hsplit : F = θ 0 + q * G := tsum_weightedPowers_split bd ⟨hq.1.le, hqr.le⟩
  have hsθ : Summable (fun k : ℕ => (k : ℝ) * (θ k : ℝ) * q ^ k) := by
    simpa only [pow_one] using BulkLLT.summable_weight_pow_mul_pow θ 1 hq.1 hq.2
  have hsw : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * q ^ k) := by
    simpa only [pow_one] using BulkLLT.summable_weight_pow_mul_pow w 1 hw.1 hw.2
  have hmsplit : M = q * (J + G) := by
    dsimp [M, J, G]
    rw [hsθ.tsum_eq_zero_add, ← hsw.tsum_add (BulkLLT.summable_weight_pow w hw.1 hw.2),
      ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    apply tsum_congr
    intro k
    simp only [w, nonnegativeLukaWeights, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  unfold lukaLeafRate tiltMean
  rw [BulkLLT.weightPGF_re_eq_tsum]
  change 1 - (1 - (θ 0 : ℝ) / F) / (M / F) = 1 - 1 / (1 + J / G)
  have hJG : 0 < J + G := by positivity
  rw [hmsplit, div_div_eq_mul_div]
  field_simp [hF.ne', hG.ne', hq.1.ne', hJG.ne']
  rw [hsplit]
  ring

/-- At the leaf-matched tilt the mean endpoint uses `K`, while the conditioned
nonnegative bridge endpoint is `K - 1`. -/
theorem tiltMean_eq_leafRatio {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    {q : ℝ} (hq : InteriorTilt θ q) {n K : ℕ} (hKn : K < n)
    (hmatch : lukaLeafRate θ q = (K : ℝ) / n) :
    tiltMean (nonnegativeLukaWeights θ) q = (K : ℝ) / (n - K : ℕ) := by
  have hN : (0 : ℝ) < (n - K : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hKn)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hKn)
  have hden : 1 + tiltMean (nonnegativeLukaWeights θ) q ≠ 0 := by
    intro hz
    rw [lukaLeafRate_eq_of_tiltMean bd hq, hz, div_zero, sub_zero] at hmatch
    have hlt : (K : ℝ) / n < 1 := (div_lt_one hn).2 (by exact_mod_cast hKn)
    exact (ne_of_lt hlt) hmatch.symm
  rw [lukaLeafRate_eq_of_tiltMean bd hq] at hmatch
  field_simp [hden, hn.ne'] at hmatch
  apply (eq_div_iff hN.ne').mpr
  rw [Nat.cast_sub hKn.le]
  linarith

/-- The discrete Vervaat transfer along compatible sizes, for any limit at which
the Vervaat map is almost surely continuous. -/
theorem lukaPathLimit_of_bridge (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (B : ℕ → ℝ)
    (hB : ∀ᶠ j in atTop, 0 < B j)
    (hb : ∀ j, 0 < lukaBridgeTotal θ (n j) (K j))
    (Q : ProbabilityMeasure (D 1 ℝ))
    (hlim : Tendsto (fun j => pmfProbability
      ((lukaBridgeLaw θ (n j) (K j) (hb j)).map
        (fun w => stepPath w.val.val (B j)))) atTop (𝓝 Q))
    (hcont : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ContinuousAt vervaatD f) :
    LukaPathLimit θ n K h B (Q.map vervaatD) := by
  refine ⟨hB, (BGW.Probability.tendsto_map_of_ae_continuousAt hlim
    (fun _ => measurable_vervaatD.aemeasurable) hcont).congr' ?_⟩
  filter_upwards [hB] with j hj
  rw [positiveRowScale, ite_eq_left hj]
  exact LukaSmall.map_vervaatD_lukaBridgeLaw θ (n j) (K j) (h j).1 (h j).2.1
    (h j).2.2 (hb j) hj

/-- The square sum of the expanded bridge differs from the compressed square sum
by two deterministic terms. -/
theorem bridgeSquares_expandBridge {n y : ℕ} (a : WeightedBridge.Bridge n y) (i d : ℕ) :
    bridgeSquares (LukaBoundaryCompress.expandBridge a i d) =
      (d : ℝ) ^ 2 * bridgeSquares a + 2 * i * d * y + n * (i : ℝ) ^ 2 := by
  have hy : (∑ j, (a.val j : ℝ)) = y := by exact_mod_cast a.property
  unfold bridgeSquares
  simp only [LukaBoundaryCompress.expandBridge, Nat.cast_add, Nat.cast_mul]
  calc
    _ = ∑ j : Fin n, ((d : ℝ) ^ 2 * (a.val j : ℝ) ^ 2 +
          (2 * i * d) * (a.val j : ℝ) + (i : ℝ) ^ 2) := by
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hy, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem integral_of_stepIntegerMeasure_eq_tsum {p : PMF ℕ} (f : ℤ → ℝ)
    (hf : Integrable f (stepIntegerMeasure p)) :
    (∫ z, f z ∂stepIntegerMeasure p) = ∑' k : ℕ, (p k).toReal * f k := by
  rw [stepIntegerMeasure] at hf ⊢
  rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable] at hf
  rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simpa only [Function.comp_apply, smul_eq_mul] using PMF.integral_eq_tsum p _ hf

private theorem integral_square_eq_variance_add_mean_sq {p : PMF ℕ}
    (hsq : FiniteSecondMoment p) :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepIntegerMeasure p) =
      variance (stepIntegerMeasure p) + mean (stepIntegerMeasure p) ^ 2 := by
  let lukaBoundaryProbability := LukaBoundaryCompress.stepIntegerMeasure_isProbability p
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure p) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  have hv := ProbabilityTheory.variance_eq_sub hmem
  rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable] at hv
  simp only [Pi.pow_apply] at hv
  change _ = (∫ z, ((z : ℝ) - mean (stepIntegerMeasure p)) ^ 2 ∂stepIntegerMeasure p) + _
  simp only [mean]
  rw [hv]
  ring

/-- Raw offspring second moment as a nonleaf shifted second moment. -/
theorem boundary_variance_nonleaf {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    (hf : FiniteSecondMoment bd.law) :
    let b := LukaBoundaryCompress.boundaryStep_nonnegativeLukaWeights bd
    variance (stepIntegerMeasure bd.law) + mean (stepIntegerMeasure bd.law) ^ 2 =
      lukaNonleafMass bd.law * (variance (stepIntegerMeasure b.law) +
        (mean (stepIntegerMeasure b.law) + 1) ^ 2) := by
  intro b
  have hf' : FiniteSecondMoment b.law := (finiteSecondMoment_nonnegative_boundary_iff bd).mpr hf
  have hi := (nonnegative_boundary_mean bd hint).1
  change Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure b.law) at hi
  let lukaBoundaryProbability := LukaBoundaryCompress.stepIntegerMeasure_isProbability b.law
  let a := lukaNonleafMass bd.law
  let s (z : ℤ) := ((z : ℝ) + 1) ^ 2
  have hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure b.law) := hf'
  have hexp : s = fun z : ℤ => (z : ℝ) ^ 2 + 2 * (z : ℝ) + 1 := by
    funext z
    dsimp [s]
    ring
  have hInt : Integrable s (stepIntegerMeasure b.law) := by
    rw [hexp]
    exact (hsq.add (hi.const_mul 2)).add (integrable_const 1)
  have he : (∫ z, s z ∂stepIntegerMeasure b.law) =
      variance (stepIntegerMeasure b.law) + (mean (stepIntegerMeasure b.law) + 1) ^ 2 := by
    have h₁ := integral_add (hsq.add (hi.const_mul 2)) (integrable_const (1 : ℝ))
    have h₂ := integral_add hsq (hi.const_mul 2)
    simp only [Pi.add_apply] at h₁ h₂
    rw [hexp, h₁, h₂, integral_const_mul, integral_square_eq_variance_add_mean_sq hf']
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    change _ + 2 * mean (stepIntegerMeasure b.law) + 1 = _
    ring
  rw [← he, ← integral_square_eq_variance_add_mean_sq hf,
    integral_of_stepIntegerMeasure_eq_tsum _ hInt, integral_of_stepIntegerMeasure_eq_tsum _ hf,
    ← tsum_mul_left]
  have hsum : Summable (fun k : ℕ => (bd.law k).toReal * (k : ℝ) ^ 2) := by
    simpa only [Int.cast_natCast, Real.norm_of_nonneg (sq_nonneg _)] using
      (integrable_stepIntegerMeasure_iff _).mp hf
  simp only [Int.cast_natCast]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
  apply tsum_congr
  intro k
  change (bd.law (k + 1)).toReal * ((k + 1 : ℕ) : ℝ) ^ 2 = a * ((b.law k).toReal * s k)
  rw [← nonnegative_boundary_atom bd k]
  push_cast
  dsimp [a, s]
  simp only [Int.cast_natCast]
  ring

end LukaBoundary

end BiconditionedTreesMaps
