module

public import BiconditionedTreesMaps.Defs.TreesCoding
public import BiconditionedTreesMaps.Proofs.LukaSmallRows
public import BiconditionedTreesMaps.Proofs.LukaSmallSquares
public import BiconditionedTreesMaps.Proofs.LukaSmallVervaatLimit
public import BiconditionedTreesMaps.Proofs.LukaSmallCoupling

/-! Small-leaf bridge and excursion limits for Theorem 4.3 (ii). -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaSmall

theorem lukaBridgeTotal_pos (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (h : CompatibleLukaRows θ K)
    (n : ℕ) : 0 < lukaBridgeTotal θ (n + 1) (K n) := by
  rw [lukaBridgeTotal_eq_mul_lukaExcursionTotal]
  exact mul_pos (by positivity) (h n).2.2

theorem nonnegativeLukaNormalizer_pos (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (h : CompatibleLukaRows θ K)
    (n : ℕ) : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n + 1 - K n) (K n - 1) := by
  obtain ⟨hs, _, _⟩ := lukaBridgeLaw_eq_separated θ (n + 1) (K n) (h n).1 (h n).2.1
    (lukaBridgeTotal_pos θ K h n)
  exact hs

theorem binaryMaskNormalizer_pos (K : ℕ → ℕ) (hK : ∀ n, K n ≤ n + 1) (n : ℕ) :
    0 < WeightedBridge.normalizer binaryMaskWeights (n + 1) (K n) :=
  normalizer_pos_of_le _ (by norm_num [binaryMaskWeights]) (by norm_num [binaryMaskWeights]) (hK n)

theorem weightRadius_binaryMaskWeights_pos : 0 < weightRadius binaryMaskWeights := by
  have hrad : (1 : ℝ≥0∞) ≤ weightRadius binaryMaskWeights := by
    refine FormalMultilinearSeries.le_radius_of_bound (r := 1) _ 1 fun n => ?_
    simp only [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm,
      binaryMaskWeights]
    split_ifs <;> simp
  exact zero_lt_one.trans_le hrad

theorem smallLeafRowRates (K : ℕ → ℕ) (hKle : ∀ n, K n ≤ n + 1)
    (hK : Tendsto K atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun n => n + 1 - K n) atTop atTop ∧
      Tendsto (fun n => K n - 1) atTop atTop ∧
      Tendsto (fun n => ((K n - 1 : ℕ) : ℝ) / (max (n + 1 - K n) 1 : ℕ)) atTop (𝓝 0) := by
  have hlen : Tendsto (fun n => n + 1 - K n) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop (2 * N), Metric.tendsto_nhds.1 hrate (1 / 2) (by norm_num)]
      with n hn hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)] at hr
    have hn' : (2 : ℝ) * N ≤ n := by exact_mod_cast hn
    have hk' : (K n : ℝ) ≤ n + 1 := by exact_mod_cast hKle n
    have : (N : ℝ) ≤ ((n + 1 - K n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hKle n), Nat.cast_add, Nat.cast_one]
      linarith
    exact_mod_cast this
  have hend : Tendsto (fun n => K n - 1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [tendsto_atTop.1 hK (N + 1)] with n hn
    omega
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun _ => by linarith) ?_)
    exact tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n => ((K n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine (by simpa using hrate.sub hinv : Tendsto _ atTop (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [tendsto_atTop.1 hK 1] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, one_div]
  have hbot : Tendsto (fun n => (max (n + 1 - K n) 1 : ℕ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    refine (by simpa using hrate.const_sub 1 : Tendsto _ atTop (𝓝 (1 : ℝ))).congr' ?_
    filter_upwards [tendsto_atTop.1 hlen 1] with n hn
    rw [max_eq_left hn, Nat.cast_sub (hKle n), Nat.cast_add, Nat.cast_one, sub_div,
      div_self (by positivity)]
  refine ⟨hlen, hend, ?_⟩
  refine (by simpa using htop.div hbot (show (1 : ℝ) ≠ 0 by norm_num) : Tendsto _ atTop (𝓝 (0 : ℝ))).congr ?_
  intro n
  rw [Nat.cast_max, Nat.cast_one]
  exact div_div_div_cancel_right₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    ((K n - 1 : ℕ) : ℝ) (max ((n + 1 - K n : ℕ) : ℝ) 1)

theorem smallLeaf_nonnegativeBridgeLimits (θ : ℕ → ℝ≥0) (K : ℕ → ℕ)
    (h : CompatibleLukaRows θ K) (hρ : 0 < weightRadius θ) (h1 : 0 < θ 1) (h2 : 0 < θ 2)
    (hK : Tendsto K atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun n => smallEndpointPathAt (nonnegativeLukaWeights θ)
      (n + 1 - K n) (K n - 1) (nonnegativeLukaNormalizer_pos θ K h n)) atTop (𝓝 (BrownianD.bridgeD 1)) ∧
      RowConvergesInProbability
        (fun n => WeightedBridge.law (nonnegativeLukaWeights θ)
          (n + 1 - K n) (K n - 1) (nonnegativeLukaNormalizer_pos θ K h n))
        (fun n s => bridgeSquares s / positiveRowScale ((K n - 1 : ℕ) : ℝ)) 1 := by
  obtain ⟨hm, hx, hr⟩ := smallLeafRowRates K (fun n => (h n).2.1) hK hrate
  exact smallEndpointLimits_reindex _ (weightRadius_nonnegativeLukaWeights_pos hρ) h1 h2
    _ _ hm hx hr (nonnegativeLukaNormalizer_pos θ K h)

theorem smallLeaf_maskBridgeLimit (K : ℕ → ℕ) (hKle : ∀ n, K n ≤ n + 1)
    (hK : Tendsto K atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun n => smallEndpointPathAt binaryMaskWeights (n + 1) (K n)
      (binaryMaskNormalizer_pos K hKle n)) atTop (𝓝 (BrownianD.bridgeD 1)) := by
  have hm : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have hr : Tendsto (fun n => (K n : ℝ) / (max (n + 1) 1 : ℕ)) atTop (𝓝 0) := by
    simpa [show ∀ n : ℕ, max (n + 1) 1 = n + 1 from fun _ => max_eq_left (by omega)] using hrate
  exact (smallEndpointLimits_reindex _ weightRadius_binaryMaskWeights_pos
    (by norm_num [binaryMaskWeights]) (by norm_num [binaryMaskWeights]) _ _ hm hK hr
    (binaryMaskNormalizer_pos K hKle)).1

/-- The square-sum conjunct of Theorem 4.3 (ii). -/
theorem smallLeaf_lukaSquareLimit (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (h : CompatibleLukaRows θ K)
    (hρ : 0 < weightRadius θ) (h1 : 0 < θ 1) (h2 : 0 < θ 2)
    (hK : Tendsto K atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    RowConvergesInProbability (fun n => lukaExcursionLaw θ (n + 1) (K n) (h n).2.2)
      (fun n a => lukaSquares a.val.val.val / positiveRowScale (2 * (K n : ℝ))) 1 :=
  squareLimit_lukaExcursion_of_separated θ K h hK (nonnegativeLukaNormalizer_pos θ K h)
    (smallLeaf_nonnegativeBridgeLimits θ K h hρ h1 h2 hK hrate).2

theorem smallLeaf_bridgeScaleLimits (K : ℕ → ℕ) (hKpos : ∀ n, 1 ≤ K n)
    (hKle : ∀ n, K n ≤ n + 1) (hK : Tendsto K atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    let B (n : ℕ) := Real.sqrt (2 * (K n : ℝ))
    let S (n : ℕ) := positiveRowScale (Real.sqrt ((K n - 1 : ℕ) : ℝ))
    let L (n : ℕ) := positiveRowScale (Real.sqrt (K n : ℝ))
    (∀ᶠ n in atTop, K n < n + 1) ∧
      Tendsto (fun n => ((K n : ℝ) + 1) / (n + 1 - K n : ℕ)) atTop (𝓝 0) ∧
      Tendsto (fun n => ((K n : ℝ) / (n + 1 - K n : ℕ) + 1) / |B n|) atTop (𝓝 0) ∧
      Tendsto (fun n => S n / B n) atTop (𝓝 (Real.sqrt 2)⁻¹) ∧
      Tendsto (fun n => L n / B n * (((n + 1 : ℕ) : ℝ) / (n + 1 - K n : ℕ)))
        atTop (𝓝 (Real.sqrt 2)⁻¹) := by
  let d (n : ℕ) := n + 1 - K n
  let B (n : ℕ) := Real.sqrt (2 * (K n : ℝ))
  have hk (n : ℕ) : (0 : ℝ) < K n := by exact_mod_cast (show 0 < K n by have := hKpos n; omega)
  have hB (n : ℕ) : 0 < B n := Real.sqrt_pos.2 (mul_pos (by norm_num) (hk n))
  have hsub (n : ℕ) : ((K n - 1 : ℕ) : ℝ) = (K n : ℝ) - 1 := by
    rw [Nat.cast_sub (hKpos n), Nat.cast_one]
  obtain ⟨hd, _, hxd⟩ := smallLeafRowRates K hKle hK hrate
  have hdpos : ∀ᶠ n in atTop, K n < n + 1 := by
    filter_upwards [tendsto_atTop.1 hd 1] with n hn
    omega
  have hdi : Tendsto (fun n => ((d n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd)
  have hki : Tendsto (fun n => (K n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hK)
  have hKd : Tendsto (fun n => (K n : ℝ) / (d n : ℕ)) atTop (𝓝 0) := by
    refine (by simpa using hxd.add hdi : Tendsto _ atTop (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [tendsto_atTop.1 hd 1] with n hn
    change 1 ≤ d n at hn
    change ((K n - 1 : ℕ) : ℝ) / max (d n : ℝ) 1 + (d n : ℝ)⁻¹ = _
    rw [max_eq_left (show (1 : ℝ) ≤ d n by exact_mod_cast hn), hsub, sub_div, one_div, sub_add_cancel]
  have hclock : Tendsto (fun n => ((K n : ℝ) + 1) / (d n : ℕ)) atTop (𝓝 0) := by
    simpa only [add_div, one_div] using
      (show Tendsto (fun n => (K n : ℝ) / (d n : ℕ) + (d n : ℝ)⁻¹) atTop (𝓝 0) by
        simpa using hKd.add hdi)
  have hBi : Tendsto (fun n => |B n|⁻¹) atTop (𝓝 0) := by
    simp only [abs_of_pos (hB _)]
    apply tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    exact tendsto_atTop_mono (fun n => show (K n : ℝ) ≤ 2 * K n by linarith [hk n])
      (tendsto_natCast_atTop_atTop.comp hK)
  have herr : Tendsto (fun n => ((K n : ℝ) / (d n : ℕ) + 1) / |B n|) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_add, mul_zero] using (hKd.add_const 1).mul hBi
  have hdiff : Tendsto (fun n => ((K n - 1 : ℕ) : ℝ) / (2 * (K n : ℝ))) atTop (𝓝 (1 / 2)) := by
    refine (by simpa using (hki.const_sub (1 : ℝ)).div_const 2 : Tendsto _ atTop (𝓝 (1 / 2 : ℝ))).congr ?_
    intro n
    rw [hsub]
    field_simp [(hk n).ne']
  have hsqrt : Real.sqrt (1 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div]
  refine ⟨hdpos, hclock, herr, ?_, ?_⟩
  · rw [← hsqrt]
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hdiff).congr' ?_
    filter_upwards [hK.eventually_gt_atTop 1] with n hn
    have hp : (0 : ℝ) < ((K n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K n - 1 by omega)
    simp only [Function.comp_apply, Real.sqrt_div hp.le, positiveRowScale,
      ite_eq_left (Real.sqrt_pos.2 hp)]
  · have hL (n : ℕ) : positiveRowScale (Real.sqrt (K n : ℝ)) / B n = (Real.sqrt 2)⁻¹ := by
      rw [positiveRowScale, ite_eq_left (Real.sqrt_pos.2 (hk n))]
      change Real.sqrt (K n : ℝ) / Real.sqrt (2 * (K n : ℝ)) = _
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [(Real.sqrt_pos.2 (hk n)).ne', (show Real.sqrt 2 ≠ 0 by positivity)]
    have hcoeff : Tendsto (fun n => (((n + 1 : ℕ) : ℝ) / (d n : ℕ))) atTop (𝓝 1) := by
      refine (by simpa using hKd.const_add 1 : Tendsto _ atTop (𝓝 (1 : ℝ))).congr' ?_
      filter_upwards [hdpos] with n hn
      have hd' : ((d n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
      have hsum : d n + K n = n + 1 := Nat.sub_add_cancel (hKle n)
      rw [← hsum, Nat.cast_add, add_div, div_self hd']
    change Tendsto (fun n => positiveRowScale (Real.sqrt (K n : ℝ)) / B n *
      (((n + 1 : ℕ) : ℝ) / (d n : ℕ))) atTop (𝓝 (Real.sqrt 2)⁻¹)
    simp only [hL]
    simpa only [mul_one] using hcoeff.const_mul (Real.sqrt 2)⁻¹

theorem smallLeaf_lukaBridgeLimit (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (h : CompatibleLukaRows θ K)
    (hρ : 0 < weightRadius θ) (h1 : 0 < θ 1) (h2 : 0 < θ 2)
    (hK : Tendsto K atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun n => pmfProbability ((lukaBridgeLaw θ (n + 1) (K n) (lukaBridgeTotal_pos θ K h n)).map
      (fun a => stepPath a.val.val (Real.sqrt (2 * (K n : ℝ)))))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
  let m (n : ℕ) := n + 1
  let B (n : ℕ) := Real.sqrt (2 * (K n : ℝ))
  let S (n : ℕ) := positiveRowScale (Real.sqrt ((K n - 1 : ℕ) : ℝ))
  let L (n : ℕ) := positiveRowScale (Real.sqrt (K n : ℝ))
  let p n := WeightedBridge.law (nonnegativeLukaWeights θ) (m n - K n) (K n - 1)
    (nonnegativeLukaNormalizer_pos θ K h n)
  let q n := binaryMaskLaw (m n) (K n) (binaryMaskNormalizer_pos K (fun n => (h n).2.1) n)
  have hscale (x : ℝ) : positiveRowScale x ≠ 0 := by
    unfold positiveRowScale
    split_ifs with h
    · exact h.ne'
    · exact one_ne_zero
  have hp := (smallLeaf_nonnegativeBridgeLimits θ K h hρ h1 h2 hK hrate).1
  have hq := smallLeaf_maskBridgeLimit K (fun n => (h n).2.1) hK hrate
  obtain ⟨hmK, hclock, herr, hA, hD⟩ := smallLeaf_bridgeScaleLimits K
    (fun n => (h n).1) (fun n => (h n).2.1) hK hrate
  refine (tendsto_separatedLukaLaw m K (fun n => (h n).1) hmK p q B S L
    (fun _ => hscale _) (fun _ => hscale _) hclock herr hA hD ?_ ?_).congr ?_
  · refine hp.congr fun n => ?_
    apply ProbabilityMeasure.toMeasure_injective
    let lukaNonnegativeRowMeasurable : MeasurableSpace
      (WeightedBridge.Bridge (m n - K n) (K n - 1)) := ⊤
    exact PMF.toMeasure_map _ (p n) (measurable_of_countable _)
  · refine hq.congr fun n => ?_
    rw [show (fun l : BinaryBridge (m n) (K n) =>
      movingWalkPath (K n) (L n) (m n) (extendIncrements l.1.val)) =
        (fun l : WeightedBridge.Bridge (m n) (K n) =>
          movingWalkPath (K n) (L n) (m n) (extendIncrements l.val)) ∘ binaryBridgeVal (m n) (K n)
        from rfl, ← PMF.map_comp]
    dsimp only [q]
    rw [binaryMaskLaw_map_val]
    apply ProbabilityMeasure.toMeasure_injective
    let lukaMaskRowMeasurable : MeasurableSpace (WeightedBridge.Bridge (m n) (K n)) := ⊤
    exact PMF.toMeasure_map _ _ (measurable_of_countable _)
  · intro n
    obtain ⟨_, _, heq⟩ := lukaBridgeLaw_map_word_eq_separated θ (m n) (K n)
      (h n).1 (h n).2.1 (lukaBridgeTotal_pos θ K h n)
    have hmap := congrArg (fun r : PMF (List ℤ) => r.map (fun x => stepPath x (B n))) heq
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using congrArg pmfProbability hmap

end BiconditionedTreesMaps.LukaSmall

namespace BiconditionedTreesMaps

open LukaSmall

/-- Theorem 4.3 (ii). -/
theorem theorem_4_3_ii_proof (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (h : CompatibleLukaRows θ K)
    (_hρ : 0 < weightRadius θ) (_h0 : 0 < θ 0)
    (_h1 : 0 < θ 1) (_h2 : 0 < θ 2)
    (_hK : Tendsto K atTop atTop)
    (_hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    BrownianLukaLimits θ K h (fun n => 2 * (K n : ℝ)) := by
  have hpos (n : ℕ) : 0 < 2 * (K n : ℝ) := by
    have hk : (0 : ℝ) < K n := by exact_mod_cast (h n).1
    positivity
  refine ⟨Eventually.of_forall hpos, ?_, smallLeaf_lukaSquareLimit θ K h _hρ _h1 _h2 _hK _hrate⟩
  have hB : ∀ᶠ n in atTop, 0 < Real.sqrt (2 * (K n : ℝ)) :=
    Eventually.of_forall fun n => Real.sqrt_pos.2 (hpos n)
  simpa only [positiveRowScale, ite_eq_left (hpos _)] using
    tendsto_lukaExcursionLaw_of_tendsto_bridge θ K h _ hB (lukaBridgeTotal_pos θ K h)
      (smallLeaf_lukaBridgeLimit θ K h _hρ _h1 _h2 _hK _hrate)

end BiconditionedTreesMaps
