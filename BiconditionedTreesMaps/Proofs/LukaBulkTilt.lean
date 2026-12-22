module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
public import BiconditionedTreesMaps.Proofs.BulkBridge

/-! Tilted generating-function identities for the bulk leaf regime. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence
open Filter Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

open BulkLLT

private lemma mass_shift (θ : ℕ → ℝ≥0) {b : ℝ} (hb : InteriorTilt θ b) :
    (∑' k : ℕ, (θ k : ℝ) * b ^ k) = (θ 0 : ℝ) +
      b * ∑' k : ℕ, (θ (k + 1) : ℝ) * b ^ k := by
  have hs := summable_weight_pow θ hb.1 hb.2
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs)]
  simp only [pow_zero, mul_one, pow_succ]
  rw [show (fun k : ℕ => (θ (k + 1) : ℝ) * (b ^ k * b)) =
      (fun k : ℕ => b * ((θ (k + 1) : ℝ) * b ^ k)) from funext fun _ => by ring,
    tsum_mul_left]

private lemma firstMoment_shift (θ : ℕ → ℝ≥0) {b : ℝ} (hb : InteriorTilt θ b) :
    (∑' k : ℕ, (k : ℝ) * (θ k : ℝ) * b ^ k) =
      b * ((∑' k : ℕ, (k : ℝ) * (θ (k + 1) : ℝ) * b ^ k) +
        ∑' k : ℕ, (θ (k + 1) : ℝ) * b ^ k) := by
  have hs : Summable (fun k : ℕ => (k : ℝ) * (θ k : ℝ) * b ^ k) := by
    simpa using summable_weight_pow_mul_pow θ 1 hb.1 hb.2
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs)]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hs0 : Summable (fun k : ℕ => (θ (k + 1) : ℝ) * b ^ k) :=
    summable_weight_pow (nonnegativeLukaWeights θ) hb.1
      ((interiorTilt_shift_iff θ 1 b).mpr hb).2
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (θ (k + 1) : ℝ) * b ^ k) := by
    simpa only [pow_one, nonnegativeLukaWeights] using
      summable_weight_pow_mul_pow (nonnegativeLukaWeights θ) 1 hb.1
      ((interiorTilt_shift_iff θ 1 b).mpr hb).2
  rw [show (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (θ (k + 1) : ℝ) * b ^ (k + 1)) =
      (fun k : ℕ => b * ((k : ℝ) * (θ (k + 1) : ℝ) * b ^ k +
        (θ (k + 1) : ℝ) * b ^ k)) from funext fun k => by push_cast; rw [pow_succ]; ring,
    tsum_mul_left, hs1.tsum_add hs0]

private lemma secondMoment_shift (θ : ℕ → ℝ≥0) {b : ℝ} (hb : InteriorTilt θ b) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * (θ k : ℝ) * b ^ k) =
      b * ((∑' k : ℕ, (k : ℝ) ^ 2 * (θ (k + 1) : ℝ) * b ^ k) +
        2 * (∑' k : ℕ, (k : ℝ) * (θ (k + 1) : ℝ) * b ^ k) +
        ∑' k : ℕ, (θ (k + 1) : ℝ) * b ^ k) := by
  have hs := summable_weight_pow_mul_pow θ 2 hb.1 hb.2
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs)]
  have hz : ((0 : ℕ) : ℝ) ^ 2 * (θ 0 : ℝ) * b ^ 0 = 0 := by norm_num
  rw [hz, zero_add]
  have hs0 : Summable (fun k : ℕ => (θ (k + 1) : ℝ) * b ^ k) :=
    summable_weight_pow (nonnegativeLukaWeights θ) hb.1
      ((interiorTilt_shift_iff θ 1 b).mpr hb).2
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (θ (k + 1) : ℝ) * b ^ k) := by
    simpa only [pow_one, nonnegativeLukaWeights] using
      summable_weight_pow_mul_pow (nonnegativeLukaWeights θ) 1 hb.1
      ((interiorTilt_shift_iff θ 1 b).mpr hb).2
  have hs2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (θ (k + 1) : ℝ) * b ^ k) :=
    summable_weight_pow_mul_pow (nonnegativeLukaWeights θ) 2 hb.1
      ((interiorTilt_shift_iff θ 1 b).mpr hb).2
  rw [show (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * (θ (k + 1) : ℝ) * b ^ (k + 1)) =
      (fun k : ℕ => b * ((k : ℝ) ^ 2 * (θ (k + 1) : ℝ) * b ^ k +
        (2 * ((k : ℝ) * (θ (k + 1) : ℝ) * b ^ k) + (θ (k + 1) : ℝ) * b ^ k))) from
        funext fun k => by push_cast; rw [pow_succ]; ring,
    tsum_mul_left, hs2.tsum_add ((hs1.mul_left 2).add hs0),
    (hs1.mul_left 2).tsum_add hs0, tsum_mul_left]
  ring

/-- The leaf proportion is the mean odds of the shifted offspring weights. -/
theorem lukaLeafRate_eq_mean_odds (θ : ℕ → ℝ≥0) {b : ℝ} (hb : InteriorTilt θ b)
    (h0 : 0 < θ 0) (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k) :
    lukaLeafRate θ b = tiltMean (nonnegativeLukaWeights θ) b /
      (1 + tiltMean (nonnegativeLukaWeights θ) b) := by
  let w := nonnegativeLukaWeights θ
  have hw : InteriorTilt w b := (interiorTilt_shift_iff θ 1 b).mpr hb
  have hsuppθ : ∃ k, 0 < θ k := ⟨0, h0⟩
  have hsuppw : ∃ k, 0 < w k := by
    obtain ⟨k, hk, hθk⟩ := hbranch
    exact ⟨k - 1, by simpa [w, nonnegativeLukaWeights, Nat.sub_add_cancel (by omega : 1 ≤ k)] using hθk⟩
  have hA : 0 < ∑' k : ℕ, (θ k : ℝ) * b ^ k := by
    rw [← weightPGF_re_eq_tsum]
    exact weightPGF_re_pos θ hb.1 hb.2 hsuppθ
  have hH : 0 < ∑' k : ℕ, (w k : ℝ) * b ^ k := by
    rw [← weightPGF_re_eq_tsum]
    exact weightPGF_re_pos w hw.1 hw.2 hsuppw
  have hmass := mass_shift θ hb
  have hfirst := firstMoment_shift θ hb
  have hμ : tiltMean w b = (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * b ^ k) /
      ∑' k : ℕ, (w k : ℝ) * b ^ k := rfl
  dsimp only [w, nonnegativeLukaWeights] at hH hμ ⊢
  rw [lukaLeafRate, weightPGF_re_eq_tsum, tiltMean, hfirst, hmass, hμ]
  let H := ∑' k : ℕ, (θ (k + 1) : ℝ) * b ^ k
  let M := ∑' k : ℕ, (k : ℝ) * (θ (k + 1) : ℝ) * b ^ k
  have hA' : (θ 0 : ℝ) + b * H ≠ 0 := by
    apply ne_of_gt
    dsimp only [H]
    rw [← hmass]
    exact hA
  have hH' : H ≠ 0 := hH.ne'
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact tsum_nonneg fun k => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)) (pow_nonneg hb.1.le _)
  have hHM : H + M ≠ 0 := (add_pos_of_pos_of_nonneg hH hM).ne'
  have hMH : M + H ≠ 0 := (add_pos_of_nonneg_of_pos hM hH).ne'
  change 1 - (1 - (θ 0 : ℝ) / ((θ 0 : ℝ) + b * H)) /
    (b * (M + H) / ((θ 0 : ℝ) + b * H)) = (M / H) / (1 + M / H)
  have hb0 : b ≠ 0 := hb.1.ne'
  field_simp [hA', hH', hHM, hb0]
  ring

/-- The factorial-second-moment ratio in Theorem 4.3 (i). -/
theorem lukaScale_eq_shifted (θ : ℕ → ℝ≥0) {b : ℝ} (hb : InteriorTilt θ b)
    (h0 : 0 < θ 0) (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k) :
    (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b =
      (tiltedRawSecond (nonnegativeLukaWeights θ) b +
        tiltMean (nonnegativeLukaWeights θ) b) /
        (1 + tiltMean (nonnegativeLukaWeights θ) b) := by
  let w := nonnegativeLukaWeights θ
  have hw : InteriorTilt w b := (interiorTilt_shift_iff θ 1 b).mpr hb
  have hsuppθ : ∃ k, 0 < θ k := ⟨0, h0⟩
  have hsuppw : ∃ k, 0 < w k := by
    obtain ⟨k, hk, hθk⟩ := hbranch
    exact ⟨k - 1, by simpa [w, nonnegativeLukaWeights, Nat.sub_add_cancel (by omega : 1 ≤ k)] using hθk⟩
  have hA : 0 < ∑' k : ℕ, (θ k : ℝ) * b ^ k := by
    rw [← weightPGF_re_eq_tsum]
    exact weightPGF_re_pos θ hb.1 hb.2 hsuppθ
  have hH : 0 < ∑' k : ℕ, (w k : ℝ) * b ^ k := by
    rw [← weightPGF_re_eq_tsum]
    exact weightPGF_re_pos w hw.1 hw.2 hsuppw
  have hmass := mass_shift θ hb
  have hfirst := firstMoment_shift θ hb
  have hsecond := secondMoment_shift θ hb
  have hμ : tiltMean w b = (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * b ^ k) /
      ∑' k : ℕ, (w k : ℝ) * b ^ k := rfl
  have hD : tiltedRawSecond w b = (∑' k : ℕ, (k : ℝ) ^ 2 * (w k : ℝ) * b ^ k) /
      ∑' k : ℕ, (w k : ℝ) * b ^ k := by rw [tiltedRawSecond, weightPGF_re_eq_tsum]
  dsimp only [w, nonnegativeLukaWeights] at hH hμ hD ⊢
  rw [tiltedRawSecond, weightPGF_re_eq_tsum, tiltMean, hfirst, hsecond, hmass, hμ, hD]
  let H := ∑' k : ℕ, (θ (k + 1) : ℝ) * b ^ k
  let M := ∑' k : ℕ, (k : ℝ) * (θ (k + 1) : ℝ) * b ^ k
  let D := ∑' k : ℕ, (k : ℝ) ^ 2 * (θ (k + 1) : ℝ) * b ^ k
  have hA' : (θ 0 : ℝ) + b * H ≠ 0 := by
    apply ne_of_gt
    dsimp only [H]
    rw [← hmass]
    exact hA
  have hH' : H ≠ 0 := hH.ne'
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact tsum_nonneg fun k => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)) (pow_nonneg hb.1.le _)
  have hHM : H + M ≠ 0 := (add_pos_of_pos_of_nonneg hH hM).ne'
  have hMH : M + H ≠ 0 := (add_pos_of_nonneg_of_pos hM hH).ne'
  change (b * (D + 2 * M + H) / ((θ 0 : ℝ) + b * H) -
      b * (M + H) / ((θ 0 : ℝ) + b * H)) / (b * (M + H) / ((θ 0 : ℝ) + b * H)) =
    (D / H + M / H) / (1 + M / H)
  have hb0 : b ≠ 0 := hb.1.ne'
  field_simp [hA', hH', hHM, hb0]
  ring

end BiconditionedTreesMaps.LukaBulk
