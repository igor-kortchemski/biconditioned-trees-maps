module

public import BiconditionedTreesMaps.Proofs.LukaBulkTilt

/-! The interior tilt matching a prescribed bulk leaf proportion. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence
open Filter Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

open BulkLLT

/-- A supported positive index makes every positive interior tilted mean positive. -/
theorem tiltMean_pos_of_positive_support {w : ℕ → ℝ≥0} {b : ℝ} (hb : InteriorTilt w b)
    (hs : ∃ k : ℕ, 0 < k ∧ 0 < w k) : 0 < tiltMean w b := by
  obtain ⟨k, hk, hwk⟩ := hs
  have hsum : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * b ^ k) := by
    simpa using summable_weight_pow_mul_pow w 1 hb.1 hb.2
  have hterm : 0 < (k : ℝ) * (w k : ℝ) * b ^ k := by
    have hwk' : (0 : ℝ) < w k := by exact_mod_cast hwk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    exact mul_pos (mul_pos hk' hwk') (pow_pos hb.1 _)
  have hnum : 0 < ∑' k : ℕ, (k : ℝ) * (w k : ℝ) * b ^ k :=
    hterm.trans_le (hsum.le_tsum k fun j _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)) (pow_nonneg hb.1.le _))
  have hden : 0 < ∑' k : ℕ, (w k : ℝ) * b ^ k := by
    rw [← weightPGF_re_eq_tsum]
    exact weightPGF_re_pos w hb.1 hb.2 ⟨k, hwk⟩
  exact div_pos hnum hden

/-- The mean-range existence theorem needs only a supported atom, not span one. -/
theorem exists_interior_mean_of_support {w : ℕ → ℝ≥0} (hw : ∃ k : ℕ, 0 < w k)
    {m : ℝ} (hl : (leastPositiveDegree w : ℝ) < m)
    (hu : ENNReal.ofReal m < upperTiltMean w) :
    ∃ b, InteriorTilt w b ∧ tiltMean w b = m := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp hu
  have hqm : m < tiltMean w q := by
    by_contra! h
    exact hq.not_ge (ENNReal.ofReal_le_ofReal h)
  obtain ⟨r, hqr, hr⟩ := exists_between_lt_weightRadius w q.property.1 q.property.2
  obtain ⟨k, hk⟩ := hw
  obtain ⟨b, hb, hbr, he⟩ := exists_tilt_mean w r ⟨k, hk.ne'⟩ (fun t ht => by
    have htr := (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hr
    exact ⟨summable_weight_pow w ht.1 htr,
      by simpa using summable_weight_pow_mul_pow w 1 ht.1 htr⟩)
    (show (q : ℝ) ∈ Ioo 0 r from ⟨q.property.1, hqr⟩) hl hqm
  exact ⟨b, ⟨hb, (ENNReal.ofReal_le_ofReal hbr.le).trans_lt hr⟩, he⟩

/-- The least shifted degree is one less than the least positive offspring degree. -/
theorem leastPositiveDegree_nonnegativeLukaWeights (θ : ℕ → ℝ≥0)
    (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k) :
    leastPositiveDegree (nonnegativeLukaWeights θ) + 1 = lukaMinPositiveDegree θ := by
  obtain ⟨k, hk, hθk⟩ := hbranch
  have hk0 : lukaMinPositiveDegree θ ∈ {j : ℕ | 0 < j ∧ 0 < θ j} :=
    Nat.sInf_mem ⟨k, by omega, hθk⟩
  have hw : (nonnegativeLukaWeights θ) (k - 1) ≠ 0 := by
    change θ (k - 1 + 1) ≠ 0
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact hθk.ne'
  have hi := Nat.sInf_mem (show {j : ℕ | (nonnegativeLukaWeights θ) j ≠ 0}.Nonempty from
    ⟨k - 1, hw⟩)
  apply le_antisymm
  · have hle : leastPositiveDegree (nonnegativeLukaWeights θ) ≤ lukaMinPositiveDegree θ - 1 := by
      apply Nat.sInf_le
      change θ (lukaMinPositiveDegree θ - 1 + 1) ≠ 0
      rw [Nat.sub_add_cancel hk0.1]
      exact hk0.2.ne'
    have hk0pos := hk0.1
    omega
  · apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    exact pos_iff_ne_zero.mpr hi

/-- The strict leaf-rate range gives `0 < τ < 1`. -/
theorem bulkTau_pos_lt (θ : ℕ → ℝ≥0) (τ : ℝ) (h0 : 0 < θ 0)
    (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k)
    (hτ₀ : 1 - 1 / (lukaMinPositiveDegree θ : ℝ) < τ)
    (hτρ : ENNReal.ofReal τ < lukaLeafRateUpper θ) : 0 < τ ∧ τ < 1 := by
  have hbranch0 := hbranch
  obtain ⟨k, hk, hθk⟩ := hbranch
  have hk0 : lukaMinPositiveDegree θ ∈ {j : ℕ | 0 < j ∧ 0 < θ j} :=
    Nat.sInf_mem ⟨k, by omega, hθk⟩
  have hk0R : (1 : ℝ) ≤ lukaMinPositiveDegree θ := by exact_mod_cast hk0.1
  have hnonneg : 0 ≤ 1 - 1 / (lukaMinPositiveDegree θ : ℝ) := by
    have hi : 1 / (lukaMinPositiveDegree θ : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 hk0R
    linarith
  have hτpos : 0 < τ := hnonneg.trans_lt hτ₀
  refine ⟨hτpos, ?_⟩
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp hτρ
  have hqθ : InteriorTilt θ q := q.property
  have hqpos : 0 < tiltMean (nonnegativeLukaWeights θ) q := by
    apply tiltMean_pos_of_positive_support ((interiorTilt_shift_iff θ 1 q).mpr hqθ)
    exact ⟨k - 1, by omega, by simpa [nonnegativeLukaWeights, Nat.sub_add_cancel (by omega : 1 ≤ k)] using hθk⟩
  have hlt : τ < lukaLeafRate θ q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτpos.le).mp hq
  rw [lukaLeafRate_eq_mean_odds θ hqθ h0 hbranch0] at hlt
  have hden : 0 < 1 + tiltMean (nonnegativeLukaWeights θ) q := by linarith
  rw [lt_div_iff₀ hden] at hlt
  nlinarith

/-- Theorem 4.3 (i): the prescribed interior leaf proportion has a matching tilt. -/
theorem exists_lukaLeafRate_tilt (θ : ℕ → ℝ≥0) (τ : ℝ) (h0 : 0 < θ 0)
    (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k)
    (hτ₀ : 1 - 1 / (lukaMinPositiveDegree θ : ℝ) < τ)
    (hτρ : ENNReal.ofReal τ < lukaLeafRateUpper θ) :
    ∃ b : ℝ, InteriorTilt θ b ∧ lukaLeafRate θ b = τ := by
  have hbranch0 := hbranch
  obtain ⟨hτpos, hτlt⟩ := bulkTau_pos_lt θ τ h0 hbranch hτ₀ hτρ
  obtain ⟨k, hk, hθk⟩ := hbranch
  let w := nonnegativeLukaWeights θ
  let γ := τ / (1 - τ)
  have hγ : 0 < γ := div_pos hτpos (sub_pos.mpr hτlt)
  have hdegree := leastPositiveDegree_nonnegativeLukaWeights θ hbranch0
  have hlower : (leastPositiveDegree w : ℝ) < γ := by
    have hk0 : (0 : ℝ) < lukaMinPositiveDegree θ := by
      have hk0mem : lukaMinPositiveDegree θ ∈ {j : ℕ | 0 < j ∧ 0 < θ j} :=
        Nat.sInf_mem ⟨k, by omega, hθk⟩
      exact_mod_cast hk0mem.1
    dsimp only [γ]
    rw [lt_div_iff₀ (sub_pos.mpr hτlt)]
    have hdi : (leastPositiveDegree w : ℝ) + 1 = lukaMinPositiveDegree θ := by
      exact_mod_cast hdegree
    have hdnonneg : (0 : ℝ) ≤ leastPositiveDegree w := by positivity
    field_simp [hk0.ne'] at hτ₀
    nlinarith
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp hτρ
  have hqθ : InteriorTilt θ q := q.property
  have hqpos : 0 < tiltMean w q := by
    apply tiltMean_pos_of_positive_support ((interiorTilt_shift_iff θ 1 q).mpr hqθ)
    refine ⟨k - 1, by omega, ?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hτq : τ < lukaLeafRate θ q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτpos.le).mp hq
  rw [lukaLeafRate_eq_mean_odds θ hqθ h0 hbranch0] at hτq
  have hqmean : γ < tiltMean w q := by
    dsimp only [γ]
    rw [div_lt_iff₀ (sub_pos.mpr hτlt)]
    rw [lt_div_iff₀ (by linarith : 0 < 1 + tiltMean w q)] at hτq
    dsimp only [w] at hτq ⊢
    nlinarith
  have hupper : ENNReal.ofReal γ < upperTiltMean w := by
    apply lt_iSup_iff.mpr
    exact ⟨⟨q, (interiorTilt_shift_iff θ 1 q).mpr hqθ⟩,
      (ENNReal.ofReal_lt_ofReal_iff hqpos).mpr hqmean⟩
  have hwsupp : ∃ j : ℕ, 0 < w j := by
    exact ⟨k - 1, by simpa [w, nonnegativeLukaWeights,
      Nat.sub_add_cancel (by omega : 1 ≤ k)] using hθk⟩
  obtain ⟨b, hb, hbm⟩ := exists_interior_mean_of_support hwsupp hlower hupper
  have hbθ : InteriorTilt θ b := (interiorTilt_shift_iff θ 1 b).mp hb
  refine ⟨b, hbθ, ?_⟩
  rw [lukaLeafRate_eq_mean_odds θ hbθ h0 hbranch0]
  change tiltMean w b / (1 + tiltMean w b) = τ
  rw [hbm]
  dsimp only [γ]
  field_simp [sub_ne_zero.mpr hτlt.ne']
  ring

end BiconditionedTreesMaps.LukaBulk
