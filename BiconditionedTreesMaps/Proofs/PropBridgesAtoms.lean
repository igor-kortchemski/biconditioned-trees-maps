module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
import BGW.StableTrees.StableDensityAPI
import BGW.StableTrees.Scalar.DensityPositive

/-! Probability atoms for the proportional local limits in Propositions 3.4 and 3.5. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.StableTrees
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.PropBridges

/-- Finite product description of the integer sum law. -/
theorem sumMeasureZ_map (p : PMF ℕ) (j : ℕ) :
    sumMeasureZ p j = Measure.map (fun x : Fin j → ℕ => ∑ i, (x i : ℤ))
      (Measure.pi fun _ : Fin j => p.toMeasure) := by
  have hpi : Measure.map (fun (x : Fin j → ℕ) (i : Fin j) => (x i : ℤ))
      (Measure.pi fun _ : Fin j => p.toMeasure) =
      Measure.pi (fun _ : Fin j => Measure.map (fun k : ℕ => (k : ℤ)) p.toMeasure) :=
    (measurePreserving_pi (fun _ : Fin j => p.toMeasure)
      (fun _ : Fin j => Measure.map (fun k : ℕ => (k : ℤ)) p.toMeasure)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [sumMeasureZ, ← map_sum_pi_eq_intWalk, ← hpi,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private theorem sum_preimage (j k : ℕ) :
    (fun x : Fin j → ℕ => ∑ i, (x i : ℤ)) ⁻¹' {(k : ℤ)} =
      WeightedBridge.sumEvent j k := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, WeightedBridge.sumEvent, mem_ofPred_eq,
    ← Nat.cast_sum, Nat.cast_inj]

/-- A sum of natural-valued steps has zero mass at a negative integer. -/
theorem sumMeasureZ_negative (p : PMF ℕ) (j : ℕ) {k : ℤ} (hk : k < 0) :
    sumMeasureZ p j {k} = 0 := by
  rw [sumMeasureZ_map, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hempty : (fun x : Fin j → ℕ => ∑ i, (x i : ℤ)) ⁻¹' {k} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have heq : (∑ i, (x i : ℤ)) = k := hx
    rw [← heq] at hk
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => Int.natCast_nonneg (x i))) hk
  rw [hempty, measure_empty]

/-- The real generating function at a nonnegative argument is the mass of the raw tilt. -/
theorem tiltMass_eq_weightPGF (w : ℕ → ℝ≥0) (q : ℝ≥0) :
    (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toReal =
      (weightPGF w (q : ℂ)).re := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top)]
  let f : ℕ → ℝ := fun k => WeightedBridge.tilt w 1 q k
  have heq : weightPGF w (q : ℂ) = Complex.ofReal (∑' k, f k) := by
    rw [weightPGF, Complex.ofReal_tsum f]
    apply tsum_congr
    intro k
    simp only [f, WeightedBridge.tilt, one_mul, NNReal.coe_mul, NNReal.coe_pow,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [heq, Complex.ofReal_re]
  rfl

/-- A sum atom after tilting and normalizing agrees with the coefficient in the local limit. -/
theorem sumMeasureZ_normalizedTiltAt (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (h₀ : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (htop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) (j k : ℕ) :
    (sumMeasureZ (normalizedTiltAt w q h₀ htop) j {(k : ℤ)}).toReal =
      (q : ℝ) ^ k * (WeightedBridge.normalizer w j k : ℝ) /
        (weightPGF w (q : ℂ)).re ^ j := by
  rw [sumMeasureZ_map, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    sum_preimage]
  change (WeightedBridge.iidStepMeasure (WeightedBridge.tilt w 1 q) h₀ htop j
    (WeightedBridge.sumEvent j k)).toReal = _
  rw [WeightedBridge.iidStepMeasure_sumEvent, ENNReal.toReal_div, ENNReal.toReal_pow,
    tiltMass_eq_weightPGF, ENNReal.coe_toReal, WeightedBridge.normalizer_tilt]
  simp [NNReal.coe_mul, NNReal.coe_pow]

/-- The local-limit hypothesis at time one identifies the scaled endpoint mass. -/
theorem endpoint_mass_tendsto {w : ℕ → ℝ≥0} {b center v : ℕ → ℝ}
    {d : ℝ → ℝ → ℝ} {x : ℕ → ℕ} {c : ℝ}
    (hLLT : ProportionalWalkLLT w b center v d) (hd : ContinuousAt (d 1) c)
    (hx : Tendsto (fun n => ((x n : ℝ) - center n) / v n) atTop (𝓝 c)) :
    Tendsto (fun n => v n * (b n ^ x n * (WeightedBridge.normalizer w n (x n) : ℝ) /
        (weightPGF w (b n : ℂ)).re ^ n)) atTop (𝓝 (d 1 c)) := by
  have herr : Tendsto (fun n => v n * (b n ^ x n * (WeightedBridge.normalizer w n (x n) : ℝ) /
        (weightPGF w (b n : ℂ)).re ^ n) - d 1 (((x n : ℝ) - center n) / v n)) atTop
      (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hLLT 1 zero_lt_one ε hε] with n hn
    simpa [Real.dist_eq] using hn (x n)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using herr.add (hd.tendsto.comp hx)

/-- The density at the continuum pin is strictly positive. -/
theorem driftedStableDensity_pos {α a drift t : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (ha : 0 < a) (ht : 0 < t) (y : ℝ) :
    0 < driftedStableDensity α a drift t y := by
  exact div_pos (mul_pos (Real.rpow_pos_of_pos ht _) (stableDensity_pos hα _)) ha

/-- The approved local-limit premise written for the normalized row walk. -/
theorem proportionalWalkLLT_normalizedTiltAt {w : ℕ → ℝ≥0} {b center v : ℕ → ℝ}
    {d : ℝ → ℝ → ℝ} (hLLT : ProportionalWalkLLT w b center v d) (q : ℕ → ℝ≥0)
    (hq : ∀ᶠ n in atTop, (q n : ℝ) = b n)
    (h₀ : ∀ n, WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 (q n)) ≠ 0)
    (htop : ∀ n, WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 (q n)) ≠ ∞) :
    ∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |v n * (sumMeasureZ (normalizedTiltAt w (q n) (h₀ n) (htop n))
        ⌊(n : ℝ) * t⌋₊ {(k : ℤ)}).toReal - d t (((k : ℝ) - center n * t) / v n)| < ε := by
  intro t ht ε hε
  filter_upwards [hLLT t ht ε hε, hq] with n hn hqn k
  rw [sumMeasureZ_normalizedTiltAt]
  simpa only [← Complex.ofReal_natCast, ← hqn] using hn k

/-- A positive tilt inside the power-series radius has positive finite mass. -/
theorem interior_tilt_mass {w : ℕ → ℝ≥0} (hsupport : ∃ k, w k ≠ 0)
    {q : ℝ≥0} (hq : 0 < q) (hR : (q : ℝ≥0∞) < weightRadius w) :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0 ∧
      WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞ := by
  constructor
  · obtain ⟨k, hk⟩ := hsupport
    have hpos : 0 < WeightedBridge.tilt w 1 q k := by
      simp only [WeightedBridge.tilt, one_mul]
      positivity
    have hle : (WeightedBridge.tilt w 1 q k : ℝ≥0∞) ≤
        WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) :=
      ENNReal.le_tsum (f := fun l => (WeightedBridge.tilt w 1 q l : ℝ≥0∞)) k
    exact (lt_of_lt_of_le (ENNReal.coe_pos.mpr hpos) hle).ne'
  · have hs := (FormalMultilinearSeries.ofScalars ℂ (fun k => (w k : ℂ))).summable_norm_mul_pow hR
    rw [WeightedBridge.stepTotalMass, ENNReal.tsum_coe_ne_top_iff_summable]
    apply NNReal.summable_coe.mp
    simpa only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_of_nonneg (NNReal.coe_nonneg _), WeightedBridge.tilt, one_mul,
      NNReal.coe_mul, NNReal.coe_pow, mul_comm ((q : ℝ) ^ _)] using hs

/-- The probability measure of a sum of natural-valued steps, on the integer lattice. -/
noncomputable def sumProbabilityZ (p : PMF ℕ) (n : ℕ) : ProbabilityMeasure ℤ :=
  ⟨sumMeasureZ p n, by
    rw [sumMeasureZ_map]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
      inferInstance⟩

/-- The sum law has finite first moment when the one-step law does. -/
theorem sumProbabilityZ_integrable (p : PMF ℕ) (n : ℕ)
    (hp : Integrable (fun k : ℕ => (k : ℝ)) p.toMeasure) :
    Integrable (fun k : ℤ => (k : ℝ)) (sumProbabilityZ p n : Measure ℤ) := by
  change Integrable (fun k : ℤ => (k : ℝ)) (sumMeasureZ p n)
  rw [sumMeasureZ_map, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  have hi (i : Fin n) : Integrable (fun u : Fin n → ℕ => (u i : ℝ))
      (Measure.pi fun _ : Fin n => p.toMeasure) :=
    (measurePreserving_eval (fun _ : Fin n => p.toMeasure) i).integrable_comp_of_integrable hp
  simpa only [Function.comp_def, Int.cast_sum, Int.cast_natCast] using
    (integrable_finsetSum Finset.univ fun i _ => hi i)

/-- The first moment of the sum is the number of steps times the first moment of one step. -/
theorem sumProbabilityZ_mean (p : PMF ℕ) (n : ℕ)
    (hp : Integrable (fun k : ℕ => (k : ℝ)) p.toMeasure) :
    (∫ k : ℤ, (k : ℝ) ∂(sumProbabilityZ p n : Measure ℤ)) =
      (n : ℝ) * (∫ k : ℕ, (k : ℝ) ∂p.toMeasure) := by
  change (∫ k : ℤ, (k : ℝ) ∂sumMeasureZ p n) = _
  rw [sumMeasureZ_map, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sum, Int.cast_natCast]
  have hpres (i : Fin n) := measurePreserving_eval (fun _ : Fin n => p.toMeasure) i
  have he (i : Fin n) : (∫ x : Fin n → ℕ, (x i : ℝ) ∂(Measure.pi fun _ : Fin n => p.toMeasure)) =
      ∫ k : ℕ, (k : ℝ) ∂p.toMeasure := by
    conv_rhs => rw [← (hpres i).map_eq]
    rw [integral_map (hpres i).measurable.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  calc
    (∫ x : Fin n → ℕ, ∑ i, (x i : ℝ) ∂(Measure.pi fun _ : Fin n => p.toMeasure)) =
        ∑ i : Fin n, ∫ x : Fin n → ℕ, (x i : ℝ) ∂(Measure.pi fun _ : Fin n => p.toMeasure) :=
      integral_finsetSum (f := fun (i : Fin n) (x : Fin n → ℕ) => (x i : ℝ)) Finset.univ
        (fun i _ => (hpres i).integrable_comp_of_integrable hp)
    _ = _ := by simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end BiconditionedTreesMaps.PropBridges
