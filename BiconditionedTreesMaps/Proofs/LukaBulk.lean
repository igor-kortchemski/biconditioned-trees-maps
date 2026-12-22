module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
public import BiconditionedTreesMaps.Proofs.LukaBulkSpan
public import BiconditionedTreesMaps.Proofs.LukaBulkPeriodic
public import BiconditionedTreesMaps.Proofs.LukaBulkMask
public import BiconditionedTreesMaps.Proofs.LukaBulkMaskLaw
public import BiconditionedTreesMaps.Proofs.LukaBulkScales
public import BiconditionedTreesMaps.Proofs.LukaBulkSquares
public import BiconditionedTreesMaps.Proofs.LukaBulkCoupling
public import BiconditionedTreesMaps.Proofs.LukaBulkRows

/-! Theorem 4.3 (i): bulk Łukasiewicz paths and square sums. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

open BulkLLT LukaSmall

/-- The shifted mean matched to a prescribed leaf proportion. -/
theorem tiltMean_nonnegativeLukaWeights_of_leafRate (θ : ℕ → ℝ≥0) {b τ : ℝ}
    (hb : InteriorTilt θ b) (h0 : 0 < θ 0) (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k)
    (hleaf : lukaLeafRate θ b = τ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    tiltMean (nonnegativeLukaWeights θ) b = τ / (1 - τ) := by
  have hm := hleaf
  rw [lukaLeafRate_eq_mean_odds θ hb h0 hbranch] at hm
  have hμ : 0 < tiltMean (nonnegativeLukaWeights θ) b := by
    apply tiltMean_pos_of_positive_support ((interiorTilt_shift_iff θ 1 b).mpr hb)
    obtain ⟨k, hk, hθk⟩ := hbranch
    refine ⟨k - 1, by omega, ?_⟩
    have hk1 : 1 ≤ k := by omega
    simpa only [Nat.sub_add_cancel hk1] using hθk
  have hden : 1 + tiltMean (nonnegativeLukaWeights θ) b ≠ 0 := by linarith
  have hm' := (div_eq_iff hden).mp hm
  field_simp [sub_ne_zero.mpr hτ1.ne']
  nlinarith

/-- The two range bounds for the shifted bulk bridge theorem. -/
theorem nonnegativeLukaWeights_range (θ : ℕ → ℝ≥0) (τ : ℝ) (h0 : 0 < θ 0)
    (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k)
    (hτ₀ : 1 - 1 / (lukaMinPositiveDegree θ : ℝ) < τ)
    (hτρ : ENNReal.ofReal τ < lukaLeafRateUpper θ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (leastPositiveDegree (nonnegativeLukaWeights θ) : ℝ) < τ / (1 - τ) ∧
      ENNReal.ofReal (τ / (1 - τ)) < upperTiltMean (nonnegativeLukaWeights θ) := by
  have hbranch0 := hbranch
  obtain ⟨k, hk, hθk⟩ := hbranch
  let w := nonnegativeLukaWeights θ
  have hdegree := leastPositiveDegree_nonnegativeLukaWeights θ hbranch0
  constructor
  · have hk0 : (0 : ℝ) < lukaMinPositiveDegree θ := by
      have hk0mem : lukaMinPositiveDegree θ ∈ {j : ℕ | 0 < j ∧ 0 < θ j} :=
        Nat.sInf_mem ⟨k, by omega, hθk⟩
      exact_mod_cast hk0mem.1
    rw [lt_div_iff₀ (sub_pos.mpr hτ1)]
    have hdi : (leastPositiveDegree w : ℝ) + 1 = lukaMinPositiveDegree θ := by
      exact_mod_cast hdegree
    have hdnonneg : (0 : ℝ) ≤ leastPositiveDegree w := by positivity
    field_simp [hk0.ne'] at hτ₀
    nlinarith
  · obtain ⟨q, hq⟩ := lt_iSup_iff.mp hτρ
    have hqθ : InteriorTilt θ q := q.property
    have hqpos : 0 < tiltMean w q := by
      apply tiltMean_pos_of_positive_support ((interiorTilt_shift_iff θ 1 q).mpr hqθ)
      refine ⟨k - 1, by omega, ?_⟩
      have hk1 : 1 ≤ k := by omega
      simpa only [Nat.sub_add_cancel hk1] using hθk
    have hτq : τ < lukaLeafRate θ q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτ0.le).mp hq
    rw [lukaLeafRate_eq_mean_odds θ hqθ h0 hbranch0] at hτq
    have hqmean : τ / (1 - τ) < tiltMean w q := by
      rw [div_lt_iff₀ (sub_pos.mpr hτ1)]
      rw [lt_div_iff₀ (by linarith : 0 < 1 + tiltMean w q)] at hτq
      dsimp only [w] at hτq ⊢
      nlinarith
    apply lt_iSup_iff.mpr
    exact ⟨⟨q, (interiorTilt_shift_iff θ 1 q).mpr hqθ⟩,
      (ENNReal.ofReal_lt_ofReal_iff hqpos).mpr hqmean⟩

/-- Two supported shifted atoms follow from the strict upper mean range. -/
theorem two_support_nonnegativeLukaWeights (θ : ℕ → ℝ≥0) (τ : ℝ)
    (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k)
    (hlower : (leastPositiveDegree (nonnegativeLukaWeights θ) : ℝ) < τ / (1 - τ))
    (hupper : ENNReal.ofReal (τ / (1 - τ)) < upperTiltMean (nonnegativeLukaWeights θ)) :
    ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧ 0 < (nonnegativeLukaWeights θ) k₁ ∧
      0 < (nonnegativeLukaWeights θ) k₂ := by
  let w := nonnegativeLukaWeights θ
  have hw : ∃ k, 0 < w k := by
    obtain ⟨k, hk, hθk⟩ := hbranch
    exact ⟨k - 1, by simpa [w, nonnegativeLukaWeights,
      Nat.sub_add_cancel (by omega : 1 ≤ k)] using hθk⟩
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp hupper
  have hγ : 0 < τ / (1 - τ) := by
    have hi : (0 : ℝ) ≤ leastPositiveDegree w := by positivity
    exact hi.trans_lt hlower
  have hqmean : τ / (1 - τ) < tiltMean w q := by
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hγ.le).mp hq
  have hi : 0 < w (leastPositiveDegree w) := by
    apply pos_iff_ne_zero.mpr
    exact Nat.sInf_mem (show {j : ℕ | w j ≠ 0}.Nonempty from by
      obtain ⟨k, hk⟩ := hw
      exact ⟨k, hk.ne'⟩)
  obtain ⟨k, hk, hγk⟩ := exists_support_gt_of_tiltMean_gt hw q.property.1 q.property.2 hqmean
  have hik : leastPositiveDegree w < k := by
    have hle : (leastPositiveDegree w : ℝ) < k := hlower.trans hγk
    exact_mod_cast hle
  exact ⟨leastPositiveDegree w, k, hik.ne, hi, pos_iff_ne_zero.mpr hk⟩

end BiconditionedTreesMaps.LukaBulk

namespace BiconditionedTreesMaps

open LukaBulk LukaSmall BulkLLT

/-- Theorem 4.3 (i). -/
theorem theorem_4_3_i_proof (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (τ : ℝ) (_hn : Tendsto n atTop atTop) (_hρ : 0 < weightRadius θ)
    (_h0 : 0 < θ 0) (_hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k)
    (_hτ₀ : 1 - 1 / (lukaMinPositiveDegree θ : ℝ) < τ)
    (_hτρ : ENNReal.ofReal τ < lukaLeafRateUpper θ)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    ∃ b : ℝ, InteriorTilt θ b ∧ lukaLeafRate θ b = τ ∧
      let v := fun j => (n j : ℝ) * (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b
      LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) standardExcursionD ∧
      LukaSquareLimit θ n K h v 1 := by
  obtain ⟨hτ0, hτ1⟩ := bulkTau_pos_lt θ τ _h0 _hbranch _hτ₀ _hτρ
  obtain ⟨b, hb, hleaf⟩ := exists_lukaLeafRate_tilt θ τ _h0 _hbranch _hτ₀ _hτρ
  let w := nonnegativeLukaWeights θ
  let N := fun j => n j - K j
  let x := fun j => K j - 1
  let γ := τ / (1 - τ)
  have hbw : InteriorTilt w b := (interiorTilt_shift_iff θ 1 b).mpr hb
  have hbm : tiltMean w b = γ := tiltMean_nonnegativeLukaWeights_of_leafRate θ hb _h0 _hbranch hleaf hτ0 hτ1
  obtain ⟨hlower, hupper⟩ := nonnegativeLukaWeights_range θ τ _h0 _hbranch _hτ₀ _hτρ hτ0 hτ1
  obtain ⟨hN, hKtop, hend, hNratio, hKN, hNinv⟩ := bulkRowRates θ n K h τ _hn hτ0 hτ1 _hK
  have hnorm : ∀ j, 0 < WeightedBridge.normalizer w (N j) (x j) :=
    nonnegativeLukaNormalizer_pos_sizes θ n K h
  have htwo := two_support_nonnegativeLukaWeights θ τ _hbranch hlower hupper
  let c := existsLatticeCompression w htwo
  obtain ⟨hscaleW, hpathW, hsquareW⟩ := c.bulkLimits_periodic hbw hbm hlower hupper N x hN hend hnorm
  let V := tiltedVariance w b
  let D := tiltedRawSecond w b
  let R := V / (1 + γ) + γ
  have hV : 0 < V := by
    obtain ⟨j, hj⟩ := hscaleW.exists
    have hn : (0 : ℝ) < N j := by
      by_contra! hz
      have hn0 : (N j : ℝ) = 0 := le_antisymm hz (Nat.cast_nonneg _)
      rw [hn0, zero_mul] at hj
      exact hj.false
    exact (mul_pos_iff_of_pos_left hn).mp hj
  have hD : D = V + γ ^ 2 := by
    dsimp only [D, V, γ]
    unfold tiltedVariance
    rw [hbm]
    ring
  obtain ⟨bm, hbmint, hbmm, hbvar, hmaskScale, hmaskPath⟩ :=
    binaryMask_bulkPathLimit n K τ _hn hτ0 hτ1 _hK (binaryMaskNormalizer_pos_sizes θ n K h)
  let B := fun j => Real.sqrt ((n j : ℝ) * R)
  let S := fun j => positiveRowScale (Real.sqrt ((N j : ℝ) * V))
  let L := fun j => positiveRowScale (Real.sqrt ((n j : ℝ) * (τ * (1 - τ))))
  let a := Real.sqrt ((1 - τ) * V / R)
  let d := Real.sqrt (γ / R)
  obtain ⟨had, hA, hDmask, hclock, herr, hB, hS, hL⟩ :=
    bulkSeparatedScaleLimits n K τ V _hn hτ0 hτ1 _hK hN hNratio hKN hNinv hV
  have hA' : Tendsto (fun j => S j / B j) atTop (𝓝 a) := by
    refine hA.congr' ?_
    filter_upwards [hS] with j hj
    dsimp only [S]
    rw [positiveRowScale, ite_eq_left hj]
  have hDmask' : Tendsto (fun j => L j / B j * ((n j : ℝ) / (N j : ℕ))) atTop (𝓝 d) := by
    refine hDmask.congr' ?_
    filter_upwards [hL] with j hj
    dsimp only [L]
    rw [positiveRowScale, ite_eq_left hj]
  have hclock' : Tendsto (fun j => L j / (N j : ℕ)) atTop (𝓝 0) := by
    refine hclock.congr' ?_
    filter_upwards [hL] with j hj
    dsimp only [L]
    rw [positiveRowScale, ite_eq_left hj]
  have hS0 (j : ℕ) : S j ≠ 0 := by
    dsimp only [S, positiveRowScale]
    split_ifs with hj
    · exact hj.ne'
    · exact one_ne_zero
  have hL0 (j : ℕ) : L j ≠ 0 := by
    dsimp only [L, positiveRowScale]
    split_ifs with hj
    · exact hj.ne'
    · exact one_ne_zero
  have hmK : ∀ᶠ j in atTop, K j < n j := by
    filter_upwards [hN.eventually_gt_atTop 0] with j hj
    have hle := (h j).2.1
    omega
  let p := fun j => WeightedBridge.law w (N j) (x j) (hnorm j)
  let q := fun j => binaryMaskLaw (n j) (K j) (binaryMaskNormalizer_pos_sizes θ n K h j)
  have hp : Tendsto (fun j => pmfProbability ((p j).map (fun s =>
      movingWalkPath (x j) (S j) (N j) (extendIncrements s.val)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
    refine hpathW.congr fun j => ?_
    apply Subtype.ext
    let rowSpace : MeasurableSpace (WeightedBridge.Bridge (N j) (x j)) := ⊤
    exact PMF.toMeasure_map _ _ (measurable_of_countable _)
  have hq : Tendsto (fun j => pmfProbability ((q j).map (fun l =>
      movingWalkPath (K j) (L j) (n j) (extendIncrements l.1.val)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
    refine hmaskPath.congr' ?_
    filter_upwards [hL] with j hj
    have hj' : 0 < Real.sqrt ((n j : ℝ) * tiltedVariance binaryMaskWeights bm) := by
      simpa only [hbvar] using hj
    dsimp only [L]
    have hh := binaryMaskLaw_bulkPathAt bm (n j) (K j)
      (binaryMaskNormalizer_pos_sizes θ n K h j) hj'
    rw [hbvar] at hh
    exact hh
  have hbridge : Tendsto (fun j => pmfProbability
      ((lukaBridgeLaw θ (n j) (K j) (lukaBridgeTotal_pos_sizes θ n K h j)).map
        (fun w => stepPath w.val.val (B j)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
    have hc := tendsto_separatedLukaLaw_bulk n K (fun j => (h j).1) hmK p q B S L a d had
      hS0 hL0 hclock' hNinv herr hA' hDmask' hp hq
    refine hc.congr fun j => ?_
    obtain ⟨_, _, heq⟩ := lukaBridgeLaw_map_word_eq_separated θ (n j) (K j)
      (h j).1 (h j).2.1 (lukaBridgeTotal_pos_sizes θ n K h j)
    have hmap := congrArg (fun r : PMF (List ℤ) => r.map (fun z => stepPath z (B j))) heq
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using congrArg pmfProbability hmap
  have hpath : LukaPathLimit θ n K h B standardExcursionD := by
    refine ⟨hB, ?_⟩
    refine (tendsto_lukaExcursionLaw_of_tendsto_bridge_sizes θ n K h B hB
      (lukaBridgeTotal_pos_sizes θ n K h) hbridge).congr' ?_
    filter_upwards [hB] with j hj
    rw [positiveRowScale, ite_eq_left hj]
  have hbridgeSquares : RowConvergesInProbability
      (fun j => WeightedBridge.law w (N j) (x j) (hnorm j))
      (fun j s => bridgeSquares s / positiveRowScale ((N j : ℝ) * V)) (D / V) := by
    intro δ hδ
    have hconst : D / V = 1 + γ ^ 2 / V := by
      rw [hD]
      field_simp [hV.ne']
    rw [hconst]
    simpa only [bulkSquareErrorAt, hbm] using hsquareW δ hδ
  have hsquare : LukaSquareLimit θ n K h (fun j => (n j : ℝ) * R) 1 := by
    have hR : 0 < R := by
      have hγpos : 0 < γ := by dsimp [γ]; positivity
      have hden : 0 < 1 + γ := by linarith
      exact add_pos (div_pos hV hden) hγpos
    refine ⟨?_, squareLimit_lukaExcursion_bulk θ n K h τ V D hτ0 hτ1 hV hD _hn _hK hN hNratio
      hnorm hbridgeSquares⟩
    filter_upwards [_hn.eventually_gt_atTop 0] with j hj
    exact mul_pos (by exact_mod_cast hj) hR
  have hRleaf : (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b = R := by
    rw [lukaScale_eq_shifted θ hb _h0 _hbranch]
    change (D + tiltMean w b) / (1 + tiltMean w b) = R
    rw [hbm, hD]
    have hγpos : 0 < γ := by dsimp [γ]; positivity
    dsimp only [R]
    field_simp [show 1 + γ ≠ 0 by positivity]
    ring
  have hv : (fun j => (n j : ℝ) * (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b) =
      (fun j => (n j : ℝ) * R) := by
    funext j
    calc
      (n j : ℝ) * (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b =
          (n j : ℝ) * ((tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b) := by ring
      _ = (n j : ℝ) * R := by rw [hRleaf]
  refine ⟨b, hb, hleaf, ?_⟩
  dsimp only
  rw [hv]
  have hv' := congrFun hv
  simpa only [LukaPathLimit, LukaSquareLimit, hv'] using And.intro hpath hsquare

end BiconditionedTreesMaps
