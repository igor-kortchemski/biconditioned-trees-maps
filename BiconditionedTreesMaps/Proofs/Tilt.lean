module

public import BiconditionedTreesMaps.Defs.WalksBase

/-! Proofs of Lemma 3.1 on exponential tilting. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open scoped ENNReal NNReal

namespace BiconditionedTreesMaps

/-- Lemma 3.1 (i): positive exponential tilting preserves a fixed-endpoint bridge law. -/
theorem lemma_3_1_i_proof (w : ℕ → ℝ≥0) (n x : ℕ) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (h : 0 < WeightedBridge.normalizer w n x) :
    WeightedBridge.law (WeightedBridge.tilt w a b) n x
        ((WeightedBridge.normalizer_tilt_pos_iff w ha hb n x).2 h) =
      WeightedBridge.law w n x h := by
  exact WeightedBridge.law_tilt w ha hb n x h

private theorem summable_tilt_of_summable_first (w : ℕ → ℝ≥0) (b : ℝ≥0)
    (hfirst : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * (b : ℝ) ^ k)) :
    Summable (fun k : ℕ => (w k : ℝ) * (b : ℝ) ^ k) := by
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun k => by positivity) ?_
    ((summable_nat_add_iff 1).mpr hfirst)
  intro k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hw : 0 ≤ (w (k + 1) : ℝ) * (b : ℝ) ^ (k + 1) := by positivity
  push_cast
  nlinarith

/-- Lemma 3.1 (ii): the normalized positive tilt has the stated atoms and mean, including at
the radius when the first moment is finite. -/
theorem lemma_3_1_ii_proof (w : ℕ → ℝ≥0) (b : ℝ≥0)
    (_hb : 0 < b) (_hρ : (b : ℝ≥0∞) ≤ weightRadius w)
    (_hsupp : ∃ k : ℕ, 0 < w k)
    (_hfirst : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * (b : ℝ) ^ k)) :
    ∃ p : PMF ℕ,
      (∀ k : ℕ, (p k).toReal = (w k : ℝ) * (b : ℝ) ^ k / (weightPGF w (b : ℂ)).re) ∧
      stepMean p = tiltMean w b := by
  have hs : Summable (fun k : ℕ => (w k : ℝ) * (b : ℝ) ^ k) :=
    summable_tilt_of_summable_first w b _hfirst
  have ht : Summable (WeightedBridge.tilt w 1 b) := by
    apply NNReal.summable_coe.mp
    simpa only [WeightedBridge.tilt, one_mul, NNReal.coe_mul, NNReal.coe_pow,
      mul_comm ((b : ℝ) ^ _)] using hs
  have hb0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 b) ≠ 0 := by
    obtain ⟨k, hk⟩ := _hsupp
    intro hzero
    have hterm := (ENNReal.tsum_eq_zero.mp hzero) k
    have hpos : 0 < WeightedBridge.tilt w 1 b k := by
      simp only [WeightedBridge.tilt, one_mul]
      exact mul_pos (pow_pos _hb k) hk
    have hcoe : (WeightedBridge.tilt w 1 b k : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (ne_of_gt hpos)
    exact hcoe hterm
  have hbtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 b) ≠ ∞ := by
    rw [WeightedBridge.stepTotalMass]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr ht
  have hm : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 b)).toReal =
      ∑' k : ℕ, (w k : ℝ) * (b : ℝ) ^ k := by
    rw [WeightedBridge.stepTotalMass, ← ENNReal.coe_tsum ht,
      ENNReal.coe_toReal, NNReal.coe_tsum]
    apply tsum_congr
    intro k
    simp only [WeightedBridge.tilt, one_mul, NNReal.coe_mul, NNReal.coe_pow]
    exact mul_comm _ _
  have hG : (weightPGF w (b : ℂ)).re =
      ∑' k : ℕ, (w k : ℝ) * (b : ℝ) ^ k := by
    have hGcomplex : weightPGF w (b : ℂ) =
        ((∑' k : ℕ, (w k : ℝ) * (b : ℝ) ^ k : ℝ) : ℂ) := by
      rw [weightPGF, Complex.ofReal_tsum]
      apply tsum_congr
      intro k
      push_cast
      rfl
    rw [hGcomplex]
    rfl
  refine ⟨normalizedTiltAt w b hb0 hbtop, ?_, ?_⟩
  · intro k
    rw [normalizedTiltAt, normalizedTiltStepLaw, WeightedBridge.normalizedStepLaw_apply,
      ENNReal.toReal_div, hm, hG]
    simp only [WeightedBridge.tilt, one_mul, ENNReal.coe_toReal, NNReal.coe_mul,
      NNReal.coe_pow]
    ring
  · exact stepMean_normalizedTiltStepLaw w zero_lt_one hb0 hbtop

end BiconditionedTreesMaps
