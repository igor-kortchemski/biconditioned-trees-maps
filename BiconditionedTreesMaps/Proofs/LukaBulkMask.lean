module

public import BiconditionedTreesMaps.Proofs.LukaBulkBase
public import BiconditionedTreesMaps.Proofs.LukaBulkReindex
public import BiconditionedTreesMaps.Proofs.LukaSmall

/-! The bulk Brownian limit of the binary leaf mask. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

open BulkLLT LukaSmall

private lemma binaryMaskWeights_eq_zero {k : ℕ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    binaryMaskWeights k = 0 := by
  simp [binaryMaskWeights, show ¬ k ≤ 1 by omega]

private lemma binaryMaskWeights_mem_zero_one {k : ℕ} (hk : k ∉ ({0, 1} : Finset ℕ)) :
    binaryMaskWeights k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact binaryMaskWeights_eq_zero hk.1 hk.2

/-- The binary mask has infinite radius. -/
theorem weightRadius_binaryMaskWeights : weightRadius binaryMaskWeights = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  apply summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ))
  intro k hk
  simp only [FormalMultilinearSeries.ofScalars_norm, binaryMaskWeights_mem_zero_one hk,
    NNReal.coe_zero]
  norm_num

/-- Any positive real is an interior mask tilt. -/
theorem interiorTilt_binaryMaskWeights {b : ℝ} (hb : 0 < b) :
    InteriorTilt binaryMaskWeights b := by
  refine ⟨hb, ?_⟩
  rw [weightRadius_binaryMaskWeights]
  exact ENNReal.ofReal_lt_top

/-- The binary weights are aperiodic. -/
theorem weightSpanOne_binaryMaskWeights : WeightSpanOne binaryMaskWeights := by
  intro d a hd
  have h0 := hd 0 (by norm_num [binaryMaskWeights])
  have h1 := hd 1 (by norm_num [binaryMaskWeights])
  have hsub := dvd_sub h1 h0
  have hsub' : (d : ℤ) ∣ 1 := by
    have he : (1 : ℤ) - a - (0 - a) = 1 := by ring
    exact he ▸ hsub
  exact_mod_cast hsub'

/-- The least positive mask degree is zero. -/
theorem leastPositiveDegree_binaryMaskWeights : leastPositiveDegree binaryMaskWeights = 0 := by
  apply le_antisymm
  · apply Nat.sInf_le
    norm_num [binaryMaskWeights]
  · exact Nat.zero_le _

/-- Mean of a positive binary-mask tilt. -/
theorem tiltMean_binaryMaskWeights {b : ℝ} (_hb : 0 < b) :
    tiltMean binaryMaskWeights b = b / (1 + b) := by
  unfold tiltMean
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk => by
      simp [binaryMaskWeights_mem_zero_one hk]),
    tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk => by
      simp [binaryMaskWeights_mem_zero_one hk])]
  simp [binaryMaskWeights]

/-- Raw second moment of a positive binary-mask tilt. -/
theorem tiltedRawSecond_binaryMaskWeights {b : ℝ} (_hb : 0 < b) :
    tiltedRawSecond binaryMaskWeights b = b / (1 + b) := by
  unfold tiltedRawSecond
  rw [weightPGF_re_eq_tsum,
    tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk => by
      simp [binaryMaskWeights_mem_zero_one hk]),
    tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun k hk => by
      simp [binaryMaskWeights_mem_zero_one hk])]
  simp [binaryMaskWeights]

/-- Variance of a positive binary-mask tilt. -/
theorem tiltedVariance_binaryMaskWeights {b : ℝ} (hb : 0 < b) :
    tiltedVariance binaryMaskWeights b = b / (1 + b) ^ 2 := by
  unfold tiltedVariance
  rw [tiltedRawSecond_binaryMaskWeights hb, tiltMean_binaryMaskWeights hb]
  field_simp [show (1 : ℝ) + b ≠ 0 by positivity]
  ring

/-- Theorem 3.2 (i) for the binary mask at an interior proportion. -/
theorem binaryMask_bulkPathLimit (n K : ℕ → ℕ) (τ : ℝ)
    (hn : Tendsto n atTop atTop) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ))
    (hpos : ∀ j, 0 < WeightedBridge.normalizer binaryMaskWeights (n j) (K j)) :
    ∃ b : ℝ, InteriorTilt binaryMaskWeights b ∧ tiltMean binaryMaskWeights b = τ ∧
      tiltedVariance binaryMaskWeights b = τ * (1 - τ) ∧
      (∀ᶠ j in atTop, 0 < (n j : ℝ) * tiltedVariance binaryMaskWeights b) ∧
      Tendsto (fun j => bulkPathAt binaryMaskWeights b (n j) (K j) (hpos j))
        atTop (𝓝 (BrownianD.bridgeD 1)) := by
  have hlower : (leastPositiveDegree binaryMaskWeights : ℝ) < τ := by
    rw [leastPositiveDegree_binaryMaskWeights, Nat.cast_zero]
    exact hτ0
  let γ := τ / (1 - τ)
  let q := γ + 1
  have hγ : 0 < γ := div_pos hτ0 (sub_pos.mpr hτ1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqmean : τ < tiltMean binaryMaskWeights q := by
    rw [tiltMean_binaryMaskWeights hq, lt_div_iff₀ (by positivity)]
    have hrel : γ * (1 - τ) = τ := by
      dsimp [γ]
      field_simp [sub_ne_zero.mpr hτ1.ne']
    dsimp only [q]
    nlinarith
  have hupper : ENNReal.ofReal τ < upperTiltMean binaryMaskWeights := by
    apply lt_iSup_iff.mpr
    have hqpos : 0 < tiltMean binaryMaskWeights q := by
      rw [tiltMean_binaryMaskWeights hq]
      positivity
    exact ⟨⟨q, interiorTilt_binaryMaskWeights hq⟩,
      (ENNReal.ofReal_lt_ofReal_iff hqpos).mpr hqmean⟩
  obtain ⟨b, hb, hbm⟩ := exists_interior_mean weightSpanOne_binaryMaskWeights hlower hupper
  obtain ⟨z, hz, hzrate⟩ := exists_compatible_bulk weightSpanOne_binaryMaskWeights hb hbm hτ0
    (by norm_num [binaryMaskWeights])
  have hrate : Tendsto (fun j => (K j : ℝ) / (max (n j) 1 : ℕ)) atTop (𝓝 τ) := by
    refine hK.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with j hj
    rw [max_eq_left hj]
  obtain ⟨hpScale, hp, _⟩ := bulkLimits_reindex binaryMaskWeights z hz τ b
    weightSpanOne_binaryMaskWeights hb hbm hlower hupper hzrate n K hn hrate hpos
  have hvar : tiltedVariance binaryMaskWeights b = τ * (1 - τ) := by
    rw [tiltedVariance_binaryMaskWeights hb.1]
    have hrel := hbm
    rw [tiltMean_binaryMaskWeights hb.1] at hrel
    rw [← hrel]
    field_simp [show (1 : ℝ) + b ≠ 0 by linarith [hb.1], inv_pow]
    ring
  exact ⟨b, hb, hbm, hvar, hpScale, hp⟩

end BiconditionedTreesMaps.LukaBulk
