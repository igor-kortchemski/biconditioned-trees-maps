module

public import BiconditionedTreesMaps.Defs.WalksBase
public import BiconditionedTreesMaps.Proofs.LargeLLT
import BiconditionedTreesMaps.Proofs.LargeBridgeRows
import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointBridgeAuxSquares
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal
import BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
import BGW.ContinuumTrees.BridgeConvergence.TriangularAssembly
import Mathlib.Probability.Moments.Variance

/-! Large-endpoint square concentration and convergence of the centered bridge. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

-- Chebyshev and the block decomposition from BGW's large-endpoint bridge proof.
private noncomputable abbrev largeProduct (ν : PMF ℕ) (k : ℕ) : Measure (Fin k → ℕ) :=
  Measure.pi fun _ : Fin k => ν.toMeasure

private noncomputable def largeBlockSum {k : ℕ} (f : ℕ → ℝ) (u : Fin k → ℕ) : ℝ :=
  ∑ i, f (u i)

private theorem largeBlockSum_tail (ν : PMF ℕ) (f : ℕ → ℝ)
    (hf : MemLp f 2 ν.toMeasure) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    largeProduct ν k {u | ε < |largeBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} ≤
      ENNReal.ofReal ((k : ℝ) * (∫ j, (f j) ^ 2 ∂ν.toMeasure) / ε ^ 2) := by
  have hcoord (i : Fin k) :
      MemLp (fun u : Fin k → ℕ => f (u i)) 2 (largeProduct ν k) :=
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hs : MemLp (largeBlockSum (k := k) f) 2 (largeProduct ν k) :=
    memLp_finsetSum _ (fun _ _ => hcoord _)
  have hmean : (∫ u, largeBlockSum f u ∂largeProduct ν k) =
      k * (∫ j, f j ∂ν.toMeasure) := by
    unfold largeBlockSum
    rw [integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    have hi (i : Fin k) : (∫ u, f (u i) ∂largeProduct ν k) = ∫ j, f j ∂ν.toMeasure :=
      calc
        _ = ∫ j, f j ∂((largeProduct ν k).map (fun u => u i)) :=
          (integral_map (measurable_of_countable (fun u : Fin k → ℕ => u i)).aemeasurable
            (measurable_of_countable f).aestronglyMeasurable).symm
        _ = _ := by rw [(measurePreserving_eval (fun _ : Fin k => ν.toMeasure) i).map_eq]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv : variance (largeBlockSum (k := k) f) (largeProduct ν k) ≤
      k * (∫ j, (f j) ^ 2 ∂ν.toMeasure) := by
    rw [show largeBlockSum (k := k) f = ∑ i : Fin k, fun u : Fin k → ℕ => f (u i) by
      funext u
      simp [largeBlockSum, Finset.sum_apply]]
    rw [variance_sum_pi (X := fun _ : Fin k => f) (fun _ => hf)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (variance_le_expectation_sq hf.aestronglyMeasurable) (Nat.cast_nonneg _)
  have hC := meas_ge_le_variance_div_sq hs hε
  rw [hmean] at hC
  have hsub : {u : Fin k → ℕ | ε < |largeBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} ⊆
      {u : Fin k → ℕ | ε ≤ |largeBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} :=
    by
      intro u hu
      change ε < _ at hu
      change ε ≤ _
      exact hu.le
  exact (measure_mono hsub).trans
    (hC.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _))))

private theorem largeBlockSum_append {k r n : ℕ} (hkr : k + r = n)
    (f : ℕ → ℝ) (p : Fin n → ℕ) :
    largeBlockSum f p =
      largeBlockSum f ((fun i : Fin k => p (Fin.cast hkr (Fin.castAdd r i)))) + largeBlockSum f ((fun i : Fin r => p (Fin.cast hkr (Fin.natAdd k i)))) := by
  unfold largeBlockSum
  calc
    _ = ∑ i : Fin (k + r), f (p (Fin.cast hkr i)) :=
      Fintype.sum_equiv (finCongr hkr.symm) _ _ (by intro i; simp)
    _ = _ := by rw [Fin.sum_univ_add]

private theorem floor_mul_le_self {a : ℝ≥0} (ha : (a : ℝ) ≤ 1) (n : ℕ) :
    ⌊(a : ℝ) * n⌋₊ ≤ n := by
  apply Nat.floor_le_of_le
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n, a.coe_nonneg]

/-- The proportion of remaining steps converges to `1-a`. -/
private theorem tendsto_remaining_div {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun n : ℕ => ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 (1 - (a : ℝ))) := by
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha.1
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2.le
  have hfloor :
      Tendsto (fun n : ℕ => (⌊(a : ℝ) * n⌋₊ : ℝ) / n) atTop (𝓝 (a : ℝ)) := by
    have ht := (tendsto_nat_floor_div_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha0)).mul_const (a : ℝ)
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    field_simp [ha0.ne']
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hfloor
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (floor_mul_le_self ha1 n)]
  field_simp

private theorem largeBridgeSquareTransfer (w : ℕ → ℝ≥0) (x : ℕ → ℕ)
    (h : CompatibleBridges w x) (ν : ℕ → PMF ℕ) (B : ℕ → ℝ) (L : ℝ)
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights (ν n)) n (x n))
    (hlaw : ∀ n, WeightedBridge.law (stepWeights (ν n)) n (x n) (hpos n) =
      WeightedBridge.law w n (x n) (h n))
    (hAtom : Tendsto (fun n => B n * (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal)
      atTop (𝓝 (normalDensity 1 0)))
    (hLLT : ∀ (k : ℕ → ℕ) {d : ℝ}, 0 < d →
        Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 d) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
          |B n * (sumMeasureZ (ν n) (k n) {z}).toReal -
            normalDensity d (((z : ℝ) - (k n : ℝ) * stepMean (ν n)) / B n)| < ε)
    (hf : ∀ᶠ n in atTop, MemLp (fun j : ℕ => (j : ℝ) ^ 2 / B n ^ 2) 2 (ν n).toMeasure)
    (hmean : Tendsto (fun n : ℕ => (n : ℝ) * ∫ j, (j : ℝ) ^ 2 / B n ^ 2 ∂(ν n).toMeasure)
      atTop (𝓝 L))
    (hfourth : Tendsto (fun n : ℕ => (n : ℝ) * ∫ j, ((j : ℝ) ^ 2 / B n ^ 2) ^ 2 ∂(ν n).toMeasure)
      atTop (𝓝 0)) :
    BridgeSquareLimit w x h (fun n => B n ^ 2) L := by
  refine ⟨hB.mono fun _ hn => sq_pos_of_pos hn, ?_⟩
  intro ε hε
  let k : ℕ → ℕ := fun n => ⌊(1 / 2 : ℝ) * n⌋₊
  let r : ℕ → ℕ := fun n => n - k n
  have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
  have hk_le (n : ℕ) : k n ≤ n := by
    apply Nat.floor_le_of_le
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hkr (n : ℕ) : k n + r n = n := Nat.add_sub_of_le (hk_le n)
  have hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hh := tendsto_remaining_div ha
    rw [show 1 - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num [NNReal.coe_div]] at hh
    exact hh
  have hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    norm_num at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have he : (k n : ℝ) + (r n : ℝ) = n := by exact_mod_cast hkr n
    field_simp
    linarith
  let D := normalDensity 1 0 / 2
  have hD : 0 < D := half_pos (normalDensity_pos one_pos 0)
  have hδ : ∀ᶠ n in atTop, D < B n * (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal :=
    hAtom.eventually_const_lt (half_lt_self (normalDensity_pos one_pos 0))
  let A := 1 / Real.sqrt (2 * Real.pi * (1 / 2)) + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := A / D
  have hres (l : ℕ → ℕ) (hl : Tendsto (fun n => (l n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ))) :
      ∀ᶠ n in atTop, ∀ z : ℤ, B n * (sumMeasureZ (ν n) (l n) {z}).toReal ≤ A := by
    filter_upwards [hLLT l (by norm_num) hl 1 one_pos] with n hn z
    have he := (abs_lt.mp (hn z)).2
    dsimp [A]
    linarith [normalDensity_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (((z : ℝ) - l n * stepMean (ν n)) / B n)]
  let f := fun (n j : ℕ) => (j : ℝ) ^ 2 / (B n) ^ 2
  let q := ε / 3
  have hq : 0 < q := by dsimp [q]; positivity
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal C *
      ENNReal.ofReal ((n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) / q ^ 2))
      atTop (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hfourth.div_const (q ^ 2)))
        (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hB, hδ, hres k hk, hres r hr, hf,
    (Metric.tendsto_nhds.mp hmean q hq)] with n hBn hdn hkN hrN hfn hmn
  have hnorm (l : ℕ) (hl : ∀ z : ℤ, B n * (sumMeasureZ (ν n) l {z}).toReal ≤ A) :
      ∀ z : ℤ, (sumMeasureZ (ν n) l {z}).toReal /
        (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal ≤ C := by
    intro z
    rw [← mul_div_mul_left _ _ hBn.ne']
    exact div_le_div₀ hA (hl z) hD hdn.le
  let mean := ∫ j, f n j ∂(ν n).toMeasure
  let E (l : ℕ) := {u : Fin l → ℕ | q < |largeBlockSum (f n) u - l * mean|}
  let largeBridgeMeasurableSpace : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  have hm := weightedBridgeLaw_splitBlock_le (ν n) (hkr n) (x n) (hpos n)
    (hnorm _ hkN) (hnorm _ hrN) (E (k n)) (E (r n))
  rw [hlaw n] at hm
  let U := {p : WeightedBridge.Bridge n (x n) |
    (fun i : Fin (k n) => p.val (Fin.cast (hkr n) (Fin.castAdd (r n) i))) ∈ E (k n) ∨
    (fun i : Fin (r n) => p.val (Fin.cast (hkr n) (Fin.natAdd (k n) i))) ∈ E (r n)}
  have hsub : {p : WeightedBridge.Bridge n (x n) |
      ε < |bridgeSquares p / positiveRowScale (B n ^ 2) - L|} ⊆ U := by
    intro p hp
    change ε < |bridgeSquares p / positiveRowScale (B n ^ 2) - L| at hp
    rw [positiveRowScale, ite_eq_left (sq_pos_of_pos hBn), bridgeSquares, Finset.sum_div] at hp
    change ε < |largeBlockSum (f n) p.val - L| at hp
    have hclose : |n * mean - L| < q := by simpa only [Real.dist_eq] using hmn
    have htot := abs_sub_le (largeBlockSum (f n) p.val) (n * mean) L
    have hlarge : 2 * q < |largeBlockSum (f n) p.val - n * mean| := by
      linarith [show ε = 3 * q by dsimp [q]; ring]
    have hn : (n : ℝ) = (k n : ℝ) + (r n : ℝ) := by exact_mod_cast (hkr n).symm
    rw [largeBlockSum_append (hkr n), hn, add_mul, add_sub_add_comm] at hlarge
    contrapose! hlarge
    obtain ⟨hleft, hright⟩ := not_or.mp hlarge
    exact (abs_add_le _ _).trans (by
      have h₁ := le_of_not_gt (show ¬ q < |_ - (k n : ℝ) * mean| from hleft)
      have h₂ := le_of_not_gt (show ¬ q < |_ - (r n : ℝ) * mean| from hright)
      linarith only [h₁, h₂])
  have htail (l : ℕ) := largeBlockSum_tail (ν n) (f n) hfn l hq
  have hcombine : largeProduct (ν n) (k n) (E (k n)) +
      largeProduct (ν n) (r n) (E (r n)) ≤
      ENNReal.ofReal ((n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) / q ^ 2) := by
    refine (add_le_add (htail (k n)) (htail (r n))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hn : (k n : ℝ) + (r n : ℝ) = n := by exact_mod_cast hkr n
    rw [← add_div, ← add_mul, hn]
  have houter := (WeightedBridge.law w n (x n) (h n)).toOuterMeasure.mono hsub
  refine houter.trans ?_
  change (WeightedBridge.law w n (x n) (h n)).toOuterMeasure U ≤ _
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (show MeasurableSet U from trivial)]
  exact hm.trans (mul_le_mul_right hcombine _)

private theorem largeBridgeScaleEq (α : ℝ) (x : ℕ → ℕ) (hα : 0 < α) (n : ℕ) :
    Real.sqrt ((x n : ℝ) ^ 2 / (α * n)) = largeEndpointNorm α x n := by
  unfold largeEndpointNorm
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_mul hα.le,
    Real.sqrt_sq (Nat.cast_nonneg (x n))]

private theorem largeBridgeFullAtom (ν : ℕ → PMF ℕ) (x : ℕ → ℕ) (B : ℕ → ℝ)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / n)
    (hLLT : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
          |B n * (sumMeasureZ (ν n) n {z}).toReal -
            normalDensity 1 (((z : ℝ) - (n : ℝ) * stepMean (ν n)) / B n)| < ε) :
    Tendsto (fun n => B n * (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal)
      atTop (𝓝 (normalDensity 1 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hLLT ε hε, hmatch, eventually_ge_atTop 1] with n hn hm hv
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simpa only [Real.dist_eq, Int.cast_natCast, hm, mul_div_cancel₀ _ hn0, sub_self, zero_div]
    using hn (x n : ℤ)

private theorem largeBridgeScaledMoments (ν : ℕ → PMF ℕ) (B : ℕ → ℝ) (L : ℝ)
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hscale : B ~[atTop] (fun n => Real.sqrt (stepVariance (ν n)) * Real.sqrt (n : ℝ)))
    (hσ : ∀ᶠ n in atTop, 0 < Real.sqrt (stepVariance (ν n)))
    (hm2 : Tendsto (fun n => stepRawMoment (ν n) 2 / stepVariance (ν n)) atTop (𝓝 L))
    (hi : ∀ j : ℕ, ∀ᶠ n in atTop, Integrable (fun k : ℕ => (k : ℝ) ^ j) (ν n).toMeasure)
    (hm4 : ∃ M : ℝ, ∀ᶠ n in atTop, stepRawMoment (ν n) 4 / stepVariance (ν n) ^ 2 ≤ M) :
    let f := fun (n j : ℕ) => (j : ℝ) ^ 2 / B n ^ 2
    (∀ᶠ n in atTop, MemLp (f n) 2 (ν n).toMeasure) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ j, f n j ∂(ν n).toMeasure) atTop (𝓝 L) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) atTop (𝓝 0) := by
  let f := fun (n j : ℕ) => (j : ℝ) ^ 2 / B n ^ 2
  let v := fun n => stepVariance (ν n)
  have hv : ∀ᶠ n in atTop, 0 < v n := hσ.mono fun _ hn => Real.sqrt_pos.mp hn
  have hr := (Asymptotics.isEquivalent_iff_tendsto_one (hB.mono fun _ h => h.ne')).mp hscale.symm
  have hVar : Tendsto (fun n : ℕ => (n : ℝ) * v n / B n ^ 2) atTop (𝓝 1) := by
    refine (show Tendsto (fun n => (Real.sqrt (v n) * Real.sqrt (n : ℝ) / B n) ^ 2)
      atTop (𝓝 1) by simpa only [one_pow, Pi.div_apply, v] using hr.pow 2).congr' ?_
    filter_upwards [hv] with n hn
    rw [div_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  have hf4 (n j : ℕ) : (f n j) ^ 2 = (j : ℝ) ^ 4 / B n ^ 4 := by
    dsimp [f]
    rw [div_pow]
    ring
  have hIntegral (n p : ℕ) (hp : Integrable (fun j : ℕ => (j : ℝ) ^ p) (ν n).toMeasure) :
      (∫ j, (j : ℝ) ^ p ∂(ν n).toMeasure) = stepRawMoment (ν n) p := by
    rw [PMF.integral_eq_tsum _ _ hp]
    simp [stepRawMoment, mul_comm]
  refine ⟨(hi 4).mono ?_, ?_, ?_⟩
  · intro n hn
    apply (memLp_two_iff_integrable_sq (measurable_of_countable (f n)).aestronglyMeasurable).2
    simp_rw [hf4]
    exact hn.div_const _
  · have hh := hm2.mul hVar
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [hi 2, hv] with n hn hnv
    change stepRawMoment (ν n) 2 / v n * ((n : ℝ) * v n / B n ^ 2) =
      n * (∫ j, f n j ∂(ν n).toMeasure)
    simp only [f, integral_div, hIntegral n 2 hn]
    field_simp [hnv.ne']
  · obtain ⟨M, hM⟩ := hm4
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hh := ((hVar.pow 2).const_mul M).mul hinv
    rw [one_pow, mul_one, mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) ?_
    filter_upwards [hi 4, hv, hB, eventually_ge_atTop 1, hM] with n hn hnv hBn hn1 hM'
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    change (n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) ≤
      M * ((n : ℝ) * v n / B n ^ 2) ^ 2 * (n : ℝ)⁻¹
    have he : (n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) =
        stepRawMoment (ν n) 4 / v n ^ 2 * ((n : ℝ) * v n / B n ^ 2) ^ 2 * (n : ℝ)⁻¹ := by
      simp only [hf4, integral_div, hIntegral n 4 hn]
      field_simp [hnv.ne', hBn.ne', hn0]
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM' (sq_nonneg _))
      (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem largeBridgeTiltLaw (μ : PMF ℕ) (θ : ℝ)
    (hs : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (n m : ℕ) (hp : 0 < WeightedBridge.normalizer (stepWeights μ) n m) :
    ∃ hp' : 0 < WeightedBridge.normalizer (stepWeights (tiltedStepLaw μ θ hs)) n m,
      WeightedBridge.law (stepWeights (tiltedStepLaw μ θ hs)) n m hp' =
      WeightedBridge.law (stepWeights μ) n m hp := by
  let q : ℝ≥0 := ⟨Real.exp θ, Real.exp_nonneg θ⟩
  have hq : 0 < q := Real.exp_pos θ
  exact ⟨(normalizer_stepWeights_normalizedTiltStepLaw_pos_iff (stepWeights μ)
    zero_lt_one hq (exponentialWeights_totalMass_ne_zero μ θ hs)
    (exponentialWeights_totalMass_ne_top μ θ hs) n m).2 hp,
    weightedLaw_normalizedTilt (stepWeights μ) zero_lt_one hq
      (exponentialWeights_totalMass_ne_zero μ θ hs)
      (exponentialWeights_totalMass_ne_top μ θ hs) n m hp⟩

private theorem largeBridgeSquareCanonical (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ c α : ℝ)
    (h : CompatibleBridges w x) (hG : LargeEndpointPGF w ρ c α)
    (hx : Tendsto (endpointRate x) atTop atTop) :
    BridgeSquareLimit w x h (fun n => (x n : ℝ) ^ 2 / (α * n)) (α + 1) := by
  obtain ⟨q, hq, hq0, hqtop, R, C, hnorm⟩ := largeBridge_normalize_exists w hG
  let μ := normalizedTiltAt w q hq0 hqtop
  obtain ⟨b, hθ, hm, hLLT, hscale, hσ, h2, _, hi, h4⟩ := largeBridgeRows μ x R C α hnorm hx
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  let B := largeEndpointNorm α x
  have hB : ∀ᶠ n in atTop, 0 < B n := by
    filter_upwards [hx.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hxpos : 0 < (x n : ℝ) := by
      simpa only [endpointRate, max_eq_left hn1, div_pos_iff_of_pos_right hn0] using hn
    change 0 < largeEndpointNorm α x n
    rw [← largeBridgeScaleEq _ _ hG.2.2.1]
    exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hxpos) (mul_pos hG.2.2.1 hn0))
  have hp (n : ℕ) : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one hq hq0 hqtop n (x n)).2 (h n)
  have ht (n : ℕ) := largeBridgeTiltLaw μ (Real.log (b n)) (hθ n) n (x n) (hp n)
  choose hpos hlaw using ht
  have hRatio : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn =>
      (div_self (by positivity : (n : ℝ) ≠ 0)).symm)
  have hAtom := largeBridgeFullAtom ν x B hm (hLLT id one_pos hRatio)
  obtain ⟨hf, hmean, hfourth⟩ := largeBridgeScaledMoments ν B (α + 1) hB hscale hσ h2 hi h4
  have hh := largeBridgeSquareTransfer w x h ν B (α + 1) hB hpos
    (fun n => (hlaw n).trans (weightedLaw_normalizedTilt w zero_lt_one hq hq0 hqtop n (x n) (h n)))
    hAtom hLLT hf hmean hfourth
  convert hh using 1
  funext n
  exact (Real.sq_sqrt (div_nonneg (sq_nonneg _) (mul_nonneg hG.2.2.1.le
    (Nat.cast_nonneg _)))).symm.trans (congrArg (· ^ 2) (largeBridgeScaleEq α x hG.2.2.1 n))

/-- Proposition A.3. -/
theorem proposition_A_3_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ c α : ℝ)
    (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hG : LargeEndpointPGF w ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop) :
    BridgeSquareLimit w x h (fun n => (x n : ℝ) ^ 2 / n) ((α + 1) / α) := by
  obtain ⟨hpos, hlim⟩ := largeBridgeSquareCanonical w x ρ c α h _hG _hx
  have hα := _hG.2.2.1
  have he (n : ℕ) : (x n : ℝ) ^ 2 / n = α * ((x n : ℝ) ^ 2 / (α * n)) := by
    rw [mul_comm α (n : ℝ), div_mul_eq_div_div, mul_div_cancel₀ _ hα.ne']
  refine ⟨hpos.mono fun n hn => ?_, ?_⟩
  · change 0 < (x n : ℝ) ^ 2 / n
    rw [he]
    exact mul_pos hα hn
  intro ε hε
  refine (hlim (α * ε) (mul_pos hα hε)).congr' ?_
  filter_upwards [hpos] with n hn
  have hn' : 0 < (x n : ℝ) ^ 2 / n := by rw [he]; exact mul_pos hα hn
  congr 1
  ext p
  change (α * ε < |bridgeSquares p / positiveRowScale ((x n : ℝ) ^ 2 / (α * n)) - (α + 1)|) ↔
    (ε < |bridgeSquares p / positiveRowScale ((x n : ℝ) ^ 2 / n) - (α + 1) / α|)
  rw [positiveRowScale, ite_eq_left hn, positiveRowScale, ite_eq_left hn', he]
  let S := (x n : ℝ) ^ 2 / (α * n)
  change (α * ε < |bridgeSquares p / S - (α + 1)|) ↔
    (ε < |bridgeSquares p / (α * S) - (α + 1) / α|)
  rw [mul_comm α S, div_mul_eq_div_div, ← sub_div, abs_div, abs_of_pos hα,
    lt_div_iff₀ hα, mul_comm ε]

namespace LargeBridge

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod BGW.Probability.RealWalk BGW.ContinuumTrees.BrownianD BGW.StableTrees

-- The centered-row and terminal-window arguments from BGW's large-endpoint bridge proof.
private theorem integrable_pmf_nat (ν : PMF ℕ) (f : ℕ → ℝ)
    (h : Summable (fun k => (ν k).toReal * ‖f k‖)) : Integrable f ν.toMeasure := by
  have hi := integrable_sum_dirac (x := fun k : ℕ => k) (c := fun k => ν k)
    (fun k => PMF.apply_ne_top ν k) h
  rw [← Measure.sum_smul_dirac ν.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

private theorem summable_pmf_toReal (ν : PMF ℕ) : Summable (fun k => (ν k).toReal) :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private theorem tsum_pmf_toReal (ν : PMF ℕ) : ∑' k, (ν k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun k => PMF.apply_ne_top ν k), PMF.tsum_coe,
    ENNReal.toReal_one]

private theorem natCast_pow_le (k j : ℕ) (hj : j ≤ 3) : (k : ℝ) ^ j ≤ 1 + (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · norm_num
    · simp [zero_pow hj0.ne']
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := pow_le_pow_right₀ hk1 hj
    linarith

private theorem summable_pow_of_summable_cube (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) (j : ℕ) (hj : j ≤ 3) :
    Summable (fun k : ℕ => (k : ℝ) ^ j * (ν k).toReal) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    _ ((summable_pmf_toReal ν).add h3)
  intro k
  have := natCast_pow_le k j hj
  have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
  nlinarith

private theorem integral_centeredRealLaw (ν : PMF ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (h : Summable (fun k : ℕ => (ν k).toReal * ‖g ((k : ℝ) - stepMean ν)‖)) :
    ∫ x, g x ∂(centeredRealLaw ν : Measure ℝ) =
      ∑' k : ℕ, (ν k).toReal * g ((k : ℝ) - stepMean ν) := by
  change ∫ x, g x ∂(ν.toMeasure.map (fun k : ℕ => (k : ℝ) - stepMean ν)) = _
  rw [integral_map (measurable_of_countable _).aemeasurable hg.aestronglyMeasurable,
    ν.integral_eq_tsum _ (integrable_pmf_nat ν _ h)]
  simp only [smul_eq_mul]

private theorem abs_sub_cube_le {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    |x - m| ^ 3 ≤ 4 * (x ^ 3 + m ^ 3) := by
  have h1 : |x - m| ≤ x + m := by
    rw [abs_le]
    constructor <;> linarith
  have h2 : |x - m| ^ 3 ≤ (x + m) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  nlinarith [sq_nonneg (x - m), mul_nonneg (add_nonneg hx hm) (sq_nonneg (x - m))]

/-- Summability of the centered third absolute moment. -/
private theorem summable_centered_cube (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    Summable (fun k : ℕ => (ν k).toReal * ‖|(k : ℝ) - stepMean ν| ^ 3‖) := by
  have hm := stepMean_nonneg ν
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
    _ ((h3.mul_left 4).add ((summable_pmf_toReal ν).mul_left (4 * stepMean ν ^ 3)))
  intro k
  have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
  have hb := abs_sub_cube_le (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

private theorem integral_centeredRealLaw_id (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    ∫ x, x ∂(centeredRealLaw ν : Measure ℝ) = 0 := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pow_of_summable_cube ν h3 1 (by norm_num)
  simp only [pow_one] at h1
  rw [integral_centeredRealLaw ν (g := fun x => x) measurable_id']
  · have hexp : (fun k : ℕ => (ν k).toReal * ((k : ℝ) - stepMean ν)) =
        fun k : ℕ => (k : ℝ) * (ν k).toReal - stepMean ν * (ν k).toReal := by
      funext k; ring
    rw [hexp, Summable.tsum_sub h1 (h0.mul_left _), tsum_mul_left, tsum_pmf_toReal]
    simp only [stepMean]
    ring
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      _ (h1.add (h0.mul_left (stepMean ν)))
    intro k
    have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs]
    have hb : |(k : ℝ) - stepMean ν| ≤ k + stepMean ν := by
      rw [abs_le]; constructor <;> linarith [stepMean_nonneg ν, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    nlinarith

private theorem integral_centeredRealLaw_sq (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    ∫ x, x ^ 2 ∂(centeredRealLaw ν : Measure ℝ) =
      ∑' k : ℕ, (k : ℝ) ^ 2 * (ν k).toReal - stepMean ν ^ 2 := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pow_of_summable_cube ν h3 1 (by norm_num)
  have h2 := summable_pow_of_summable_cube ν h3 2 (by norm_num)
  simp only [pow_one] at h1
  set m := stepMean ν with hm
  rw [integral_centeredRealLaw ν (g := fun x => x ^ 2) (measurable_id'.pow_const 2)]
  · have hexp : (fun k : ℕ => (ν k).toReal * ((k : ℝ) - m) ^ 2) =
        fun k : ℕ => ((k : ℝ) ^ 2 * (ν k).toReal - 2 * m * ((k : ℝ) * (ν k).toReal)) +
          m ^ 2 * (ν k).toReal := by
      funext k; ring
    rw [hexp, Summable.tsum_add (h2.sub (h1.mul_left _)) (h0.mul_left _),
      Summable.tsum_sub h2 (h1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_pmf_toReal]
    rw [show (∑' k : ℕ, (k : ℝ) * (ν k).toReal) = m from rfl]
    ring
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      _ (((h2.add (h1.mul_left (2 * m))).add (h0.mul_left (m ^ 2))))
    intro k
    have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hm0 : 0 ≤ m := stepMean_nonneg ν
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hν (mul_nonneg hk hm0)]

private theorem memLp_centeredRealLaw (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    MemLp id 3 (centeredRealLaw ν : Measure ℝ) := by
  have hint : Integrable (fun x : ℝ => ‖id x‖ ^ ((3 : ℝ≥0∞).toReal))
      (centeredRealLaw ν : Measure ℝ) := by
    change Integrable _ (ν.toMeasure.map (fun k : ℕ => (k : ℝ) - stepMean ν))
    rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    apply integrable_pmf_nat
    simpa [Function.comp_def, Real.norm_eq_abs] using summable_centered_cube ν h3
  exact (integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by norm_num)).1 hint

private theorem partialSum_sub_const (x : ℕ → ℝ) (c : ℝ) (K : ℕ) :
    partialSum (fun i => x i - c) K = partialSum x K - K * c := by
  simp [partialSum, Finset.sum_sub_distrib]

private theorem partialSum_const (c : ℝ) (K : ℕ) :
    partialSum (fun _ => c) K = K * c := by
  simp [partialSum]

private def initialExceed {T : ℝ} (c r : ℝ) : Set (D T ℝ) :=
  {x | ∃ t : Set.Icc (0 : ℝ) T, (t : ℝ) ≤ c ∧ r < |x t|}

/-- Initial window exceedances are measurable, by a countable detecting family of times. -/
private theorem measurableSet_initialExceed {T c r : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    MeasurableSet (initialExceed (T := T) c r) := by
  let J : Set (Set.Icc (0 : ℝ) T) := Iic ⟨c, hc0, hcT⟩
  have hJ : J.OrdConnected := ordConnected_Iic
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  let KT := {q : J // q ∈ K}
  let _ : Countable KT := hKc.to_subtype
  have heq : initialExceed (T := T) c r = ⋃ q : KT, {x | r < |x q.val.val|} := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      have htJ : t ∈ J := ht
      obtain ⟨q, hq, hxq⟩ := hK ℝ x {z | r < |z|}
        (isOpen_lt continuous_const continuous_abs) ⟨t, htJ⟩ hx
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact ⟨q.val.val, q.val.property, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_eval (E := ℝ) q.val.val))

private theorem largeScale_top {α : ℝ} (hα : 0 < α) {x : ℕ → ℕ}
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    Tendsto (largeEndpointNorm α x) atTop atTop := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / Real.sqrt α) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.sqrt_pos.mpr hα)
  refine (hx.atTop_mul_atTop₀ hs).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 := Real.sqrt_pos.mpr hn0
  have hsa := Real.sqrt_pos.mpr hα
  simp only [largeEndpointNorm, Real.sqrt_mul hα.le]
  field_simp [hs0.ne', hsa.ne', hn0.ne']
  rw [Real.sq_sqrt hn0.le]

private theorem largeScale_drift {α : ℝ} (hα : 0 < α) {x : ℕ → ℕ} :
    Tendsto (fun n : ℕ => (x n : ℝ) / (n * largeEndpointNorm α x n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt α / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (Real.sqrt α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by
      dsimp [largeEndpointNorm]
      positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  by_cases hx : x n = 0
  · simpa only [hx, Nat.cast_zero, zero_div] using
      div_nonneg (Real.sqrt_nonneg α) (Real.sqrt_nonneg (n : ℝ))
  · have hs : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have ha : Real.sqrt α ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hx0 : (x n : ℝ) ≠ 0 := by exact_mod_cast hx
    apply le_of_eq
    rw [largeEndpointNorm, Real.sqrt_mul hα.le]
    field_simp [hs, ha, hn0, hx0]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem largeScale_mean {ν : ℕ → PMF ℕ} {α : ℝ} (hα : 0 < α) {x : ℕ → ℕ}
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    Tendsto (fun n => stepMean (ν n) / largeEndpointNorm α x n) atTop (𝓝 0) := by
  refine (largeScale_drift (x := x) hα).congr' ?_
  filter_upwards [hmatch] with n hm
  rw [hm, div_div]

private theorem large_endpoint_center {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    Tendsto (fun n => ((x n : ℝ) - (n : ℝ) * stepMean (ν n)) / largeEndpointNorm α x n)
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmatch, eventually_ge_atTop 1] with n hmn hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [hmn, mul_div_cancel₀ _ hn0, sub_self, zero_div]

private noncomputable def largeRowFactor (α : ℝ) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) / largeEndpointNorm α x n

private theorem exists_large_scaled_rows {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hB : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n)
    (hratio : Tendsto (fun n => largeRowFactor α x n * Real.sqrt (stepVariance (ν n)))
      atTop (𝓝 1))
    {L : ℝ} (hL : 0 < L)
    (hmom : ∀ᶠ n in atTop, (Summable fun k : ℕ => (k : ℝ) ^ 3 * (ν n k).toReal) ∧
      stepThirdCentralMoment (ν n) ≤ L * Real.sqrt (stepVariance (ν n)) ^ 3) :
    ∃ (P : ℕ → ProbabilityMeasure ℝ) (M : ℝ), TriangularThirdMomentBound P M ∧
      TriangularSecondMomentBound P 4 ∧
      Tendsto (fun n => ∫ y, y ^ 2 ∂(P n : Measure ℝ)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, P n =
        (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.and (hmom.and
    (hratio.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))))
  let P : ℕ → ProbabilityMeasure ℝ := fun n => if N ≤ n then
    (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y)
    else ⟨Measure.dirac 0, inferInstance⟩
  have hPeq : ∀ᶠ n in atTop, P n =
      (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y) :=
    (eventually_ge_atTop N).mono fun n hn => ite_eq_left hn
  have hrow (n : ℕ) (hn : N ≤ n) :
      MemLp id 3 (P n : Measure ℝ) ∧ (∫ y, y ∂(P n : Measure ℝ)) = 0 ∧
      (∫ y, y ^ 2 ∂(P n : Measure ℝ)) =
        (largeRowFactor α x n * Real.sqrt (stepVariance (ν n))) ^ 2 ∧
      (∫ y, |y| ^ 3 ∂(P n : Measure ℝ)) ≤ 8 * L := by
    obtain ⟨hBn, ⟨h3, hcentral⟩, hratioN⟩ := hN n hn
    let f := largeRowFactor α x n
    let σ := Real.sqrt (stepVariance (ν n))
    have hf : 0 ≤ f := div_nonneg (Real.sqrt_nonneg _) hBn.le
    have hσ : 0 < σ := pos_of_mul_pos_right hratioN.1 hf
    have hv : stepVariance (ν n) = σ ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.mp hσ).le).symm
    have hF : Measurable (fun y : ℝ => f * y) := by fun_prop
    have hP : P n = (centeredRealLaw (ν n)).map (fun y => f * y) := ite_eq_left hn
    rw [hP, ProbabilityMeasure.toMeasure_map]
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hF.aemeasurable).mpr
      ((memLp_centeredRealLaw _ h3).const_mul f), ?_, ?_, ?_⟩
    · rw [integral_map hF.aemeasurable (f := fun y : ℝ => y) (by fun_prop),
        integral_const_mul, integral_centeredRealLaw_id _ h3, mul_zero]
    · rw [integral_map hF.aemeasurable (by fun_prop)]
      simp only [mul_pow, integral_const_mul, integral_centeredRealLaw_sq _ h3]
      change f ^ 2 * stepVariance (ν n) = f ^ 2 * σ ^ 2
      rw [hv]
    · have hthird : (∫ y, |y| ^ 3 ∂(centeredRealLaw (ν n) : Measure ℝ)) =
          stepThirdCentralMoment (ν n) := by
        unfold stepThirdCentralMoment stepRealMeasure
        change (∫ y, |y| ^ 3 ∂((ν n).toMeasure.map
          (fun j : ℕ => (j : ℝ) - stepMean (ν n)))) = _
        rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
          integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
      rw [integral_map hF.aemeasurable (by fun_prop)]
      simp only [abs_mul, abs_of_nonneg hf, mul_pow, integral_const_mul, hthird]
      calc
        _ ≤ f ^ 3 * (L * σ ^ 3) := mul_le_mul_of_nonneg_left hcentral (by positivity)
        _ = (f * σ) ^ 3 * L := by ring
        _ ≤ 8 * L := by
          have hh := pow_le_pow_left₀ hratioN.1.le hratioN.2.le 3
          norm_num at hh
          exact mul_le_mul_of_nonneg_right hh hL.le
  have hdirac (n : ℕ) (hn : ¬N ≤ n) : (P n : Measure ℝ) = Measure.dirac 0 := by
    simp [P, hn]
  refine ⟨P, 8 * L, ?_, ?_, ?_, hPeq⟩
  · intro n
    by_cases hn : N ≤ n
    · exact ⟨(hrow n hn).1, (hrow n hn).2.1, (hrow n hn).2.2.2⟩
    · rw [hdirac n hn]
      exact ⟨memLp_dirac (by simp : ‖id (0 : ℝ)‖ₑ < ∞), by simp, by simp [hL.le]⟩
  · intro n
    by_cases hn : N ≤ n
    · obtain ⟨hm, hmean, hv, _⟩ := hrow n hn
      refine ⟨hm.mono_exponent (by norm_num), hmean, ?_⟩
      rw [hv]
      have hh := pow_le_pow_left₀ (hN n hn).2.2.1.le (hN n hn).2.2.2.le 2
      norm_num at hh
      exact hh
    · rw [hdirac n hn]
      exact ⟨memLp_dirac (by simp : ‖id (0 : ℝ)‖ₑ < ∞), by simp, by simp⟩
  · simpa only [one_pow] using (hratio.pow 2).congr'
      ((eventually_ge_atTop N).mono fun n hn => (hrow n hn).2.2.1.symm)

private noncomputable def largeStepNorm (n : ℕ) : ℝ := (Real.sqrt 2)⁻¹ * Real.sqrt (n : ℝ)

private theorem large_drift_uniform {ν : ℕ → PMF ℕ} {x : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hpos : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : Set.Icc (0 : ℝ) 1,
      |movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n)) t| ≤ ε := by
  intro ε hε
  have hm := largeScale_mean hα hmatch
  filter_upwards [hm.eventually (Iio_mem_nhds hε), hmatch, hpos,
    eventually_ge_atTop 1] with n hn hmn hsn hn1 t
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn1)
  have heq : (n : ℝ) * stepMean (ν n) = (x n : ℝ) := by rw [hmn, mul_div_cancel₀ _ hn0]
  let u := (n : ℝ) * (t : ℝ)
  have hf₁ : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
  have hf₂ : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hf : |(⌊u⌋₊ : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |partialSum (fun _ => stepMean (ν n)) ⌊u⌋₊ / largeEndpointNorm α x n -
    (x n : ℝ) / largeEndpointNorm α x n * (t : ℝ)| ≤ ε
  rw [partialSum_const, ← heq, show
    (⌊u⌋₊ : ℝ) * stepMean (ν n) / largeEndpointNorm α x n -
    ((n : ℝ) * stepMean (ν n)) / largeEndpointNorm α x n * (t : ℝ) =
      ((⌊u⌋₊ : ℝ) - u) * (stepMean (ν n) / largeEndpointNorm α x n) by dsimp [u]; ring]
  rw [abs_mul, abs_of_nonneg (div_nonneg (stepMean_nonneg _) hsn.le)]
  exact (mul_le_of_le_one_left (div_nonneg (stepMean_nonneg _) hsn.le) hf).trans hn.le

private theorem large_walkLaw_eq_map (ν : ℕ → PMF ℕ) (x : ℕ → ℕ) {α : ℝ}
    {ρ : ProbabilityMeasure ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : 0 < largeEndpointNorm α x n)
    (hρ : ρ = (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y)) :
    movingWalkLaw ν x (largeEndpointNorm α x) n = (stepPathLaw ρ 1 largeStepNorm n).map
      (shiftScale (Real.sqrt 2)⁻¹
        (movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n)))) := by
  let ctr : (ℕ → ℕ) → ℕ → ℝ := fun ω i =>
    largeRowFactor α x n * ((ω i : ℝ) - stepMean (ν n))
  have hctr : Measurable ctr := Measurable.of_eval fun i =>
    (measurable_of_countable
      (fun j : ℕ => largeRowFactor α x n * ((j : ℝ) - stepMean (ν n)))).comp
      (measurable_pi_apply i)
  have hmap : Measure.map ctr (natIidLaw (ν n) : Measure (ℕ → ℕ)) =
      (iidLaw ρ : Measure (ℕ → ℝ)) := by
    have hrow : (ρ : Measure ℝ) = (ν n).toMeasure.map
        (fun j : ℕ => largeRowFactor α x n * ((j : ℝ) - stepMean (ν n))) := by
      rw [hρ, ProbabilityMeasure.toMeasure_map]
      change Measure.map (fun y : ℝ => largeRowFactor α x n * y)
        ((ν n).toMeasure.map (fun j : ℕ => (j : ℝ) - stepMean (ν n))) = _
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      rfl
    change Measure.map ctr _ = Measure.infinitePi (fun _ : ℕ => (ρ : Measure ℝ))
    simp only [hrow]
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => (ν n).toMeasure)
      (f := fun _ (j : ℕ) => largeRowFactor α x n * ((j : ℝ) - stepMean (ν n)))
      (fun _ => measurable_of_countable _)
  have hfun : movingWalkPath (x n) (largeEndpointNorm α x n) n =
      shiftScale (Real.sqrt 2)⁻¹
        (movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n))) ∘
        realStepPath 1 n (largeStepNorm n) ∘ ctr := by
    funext ω
    ext t
    rw [Function.comp_apply, Function.comp_apply, shiftScale_apply]
    let K := ⌊(n : ℝ) * t⌋₊
    change partialSum (fun i => (ω i : ℝ)) K / largeEndpointNorm α x n -
        (x n : ℝ) / largeEndpointNorm α x n * (t : ℝ) =
      (Real.sqrt 2)⁻¹ * (partialSum (ctr ω) K / largeStepNorm n) +
        (partialSum (fun _ => stepMean (ν n)) K / largeEndpointNorm α x n -
          (x n : ℝ) / largeEndpointNorm α x n * (t : ℝ))
    have hK : partialSum (ctr ω) K = largeRowFactor α x n *
        partialSum (fun i => (ω i : ℝ) - stepMean (ν n)) K := by
      simp only [ctr, partialSum, Finset.mul_sum]
    rw [hK, partialSum_sub_const, partialSum_const]
    unfold largeRowFactor largeStepNorm
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    field_simp [hs.ne', hsn, show Real.sqrt 2 ≠ 0 by positivity]
    ring
  apply ProbabilityMeasure.toMeasure_injective
  simp only [movingWalkLaw, ProbabilityMeasure.toMeasure_map]
  rw [hfun, coe_stepPathLaw, ← hmap,
    Measure.map_map (measurable_realStepPath 1 n _) hctr,
    Measure.map_map (measurable_shiftScale _ _) ((measurable_realStepPath 1 n _).comp hctr)]

private theorem large_driftPath_zero_eq : driftPath 0 = id := by
  funext f
  ext t
  simp [driftPath_apply]

private theorem large_walk_tendsto_of_rows {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hα : 0 < α) (hB : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ))
    {ρ : ℕ → ProbabilityMeasure ℝ} {M : ℝ} (h3 : TriangularThirdMomentBound ρ M)
    (h2 : TriangularSecondMomentBound ρ 4)
    (hvar : Tendsto (fun n => ∫ y, y ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 1))
    (hρ : ∀ᶠ n in atTop, ρ n =
      (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y)) :
    Tendsto (fun n => movingWalkLaw ν x (largeEndpointNorm α x) n) atTop
      (𝓝 (wienerD 1 1)) := by
  have hD : Tendsto (fun n => stepPathLaw (ρ n) 1 largeStepNorm n) atTop
      (𝓝 (wienerD (NNReal.sqrt 2) 1)) := by
    change Tendsto (fun n => stepPathLaw (ρ n) 1
      (fun m => (Real.sqrt 2)⁻¹ * Real.sqrt m) n) atTop (𝓝 _)
    simpa only [one_div] using
      tendsto_triangularStepPathLaw (by norm_num : (0 : ℝ) ≤ 4) one_pos h3 h2
        (by simpa only [one_pow] using hvar)
  have hdrift : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t,
      |movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n)) t -
        linearPath (-0) t| ≤ ε := by
    have hz (t : Set.Icc (0 : ℝ) 1) : linearPath (-0) t = (0 : ℝ) := by
      change (-0 : ℝ) * (t : ℝ) = 0
      simp
    simpa only [hz, sub_zero] using large_drift_uniform hα hB hmatch
  have ht := tendsto_map_shiftScale hD (ae_mem_range_ofContinuous_wienerD _ 1)
    (Real.sqrt 2)⁻¹ hdrift
  have hid : (wienerD 1 1).map id = wienerD 1 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  rw [map_shiftScale_wienerD_sqrt_two 0, large_driftPath_zero_eq, hid] at ht
  refine ht.congr' ?_
  filter_upwards [hρ, eventually_ge_atTop 1, hB] with n hnρ hn hs
  exact (large_walkLaw_eq_map _ x hn hs hnρ).symm

private theorem large_initial_window_of_rows {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hα : 0 < α) (hB : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ))
    {ρ : ℕ → ProbabilityMeasure ℝ} (h2 : TriangularSecondMomentBound ρ 4)
    (hρ : ∀ᶠ n in atTop, ρ n =
      (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y))
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (movingWalkLaw ν x (largeEndpointNorm α x) n : Measure (D 1 ℝ))
        (initialExceed c r) ≤ ENNReal.ofReal q := by
  obtain ⟨a, ha, N, hN⟩ := small_block_max (by norm_num : (0 : ℝ) ≤ 4)
    one_pos h2 (half_pos hr) hq
  let c := min a (1 / 2)
  have hc : 0 < c := lt_min ha (by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hρ, hB, eventually_ge_atTop 1, eventually_ge_atTop N,
    large_drift_uniform hα hB hmatch (r / 2) (half_pos hr)] with n hnρ hsn hn hnN hd
  let g := movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n))
  have hns : 0 < Real.sqrt (n : ℝ) := by positivity
  have hE := measurableSet_initialExceed (T := 1) (r := r) hc.le
    ((min_le_right a (1 / 2 : ℝ)).trans (by norm_num))
  rw [large_walkLaw_eq_map _ x hn hsn hnρ, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_shiftScale _ _) hE, coe_stepPathLaw,
    Measure.map_apply (measurable_realStepPath _ _ _) ((measurable_shiftScale _ _) hE)]
  have hsub : realStepPath 1 n (largeStepNorm n) ⁻¹'
      (shiftScale (Real.sqrt 2)⁻¹ g ⁻¹' initialExceed c r) ⊆
        maxExceed ⌊c * n⌋₊ (r / 2 * Real.sqrt (n : ℝ)) := by
    rintro ω ⟨t, ht, hval⟩
    let K := ⌊(n : ℝ) * (t : ℝ)⌋₊
    refine ⟨K, Nat.floor_mono ?_, ?_⟩
    · simpa only [mul_comm c (n : ℝ)] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    · rw [shiftScale_apply] at hval
      change r < |(Real.sqrt 2)⁻¹ * (partialSum ω K / largeStepNorm n) + g t| at hval
      have he : (Real.sqrt 2)⁻¹ * (partialSum ω K / largeStepNorm n) =
          partialSum ω K / Real.sqrt (n : ℝ) := by
        unfold largeStepNorm
        field_simp [hns.ne', show Real.sqrt 2 ≠ 0 by positivity]
      rw [he] at hval
      have ha := abs_add_le (partialSum ω K / Real.sqrt (n : ℝ)) (g t)
      rw [abs_div, abs_of_pos hns] at ha
      apply (lt_div_iff₀ hns).mp
      linarith [hd t]
  have hfloor : (⌊c * n⌋₊ : ℝ) ≤ a * n + 2 := by
    have hf := Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
    have hca : c ≤ a := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg (α := ℝ) n)]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  change maxTail (ρ n) ⌊c * n⌋₊ (r / 2 * Real.sqrt (n : ℝ)) ≤ q
  simpa only [one_mul] using hN n hnN ⌊c * n⌋₊ hfloor

private theorem large_residual_atom_tendsto {ν : ℕ → PMF ℕ} {α : ℝ} {x k : ℕ → ℕ}
    {d w : ℝ} (hd : 0 < d)
    (hLLT : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
      |largeEndpointNorm α x n * (sumMeasureZ (ν n) (k n) {z}).toReal -
        normalDensity d (((z : ℝ) - (k n : ℝ) * stepMean (ν n)) /
          largeEndpointNorm α x n)| < ε)
    {z : ℕ → ℤ}
    (hz : Tendsto (fun n => ((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) /
      largeEndpointNorm α x n) atTop (𝓝 w)) :
    Tendsto (fun n => largeEndpointNorm α x n * (sumMeasureZ (ν n) (k n) {z n}).toReal)
      atTop (𝓝 (normalDensity d w)) := by
  have he : Tendsto (fun n => largeEndpointNorm α x n *
      (sumMeasureZ (ν n) (k n) {z n}).toReal -
        normalDensity d (((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) /
          largeEndpointNorm α x n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    exact (hLLT ε hε).mono fun n hn => by simpa only [Real.dist_eq, sub_zero] using hn (z n)
  simpa only [sub_add_cancel, zero_add] using
    he.add (tendsto_normalDensity hd tendsto_const_nhds hz)

private theorem scaledRows {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hα : 0 < α) (hB : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n)
    (hm : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / n)
    (hscale : largeEndpointNorm α x ~[atTop]
      (fun n => Real.sqrt (stepVariance (ν n)) * Real.sqrt (n : ℝ)))
    (hσ : ∀ᶠ n in atTop, 0 < Real.sqrt (stepVariance (ν n)))
    (h2 : Tendsto (fun n => stepRawMoment (ν n) 2 / stepVariance (ν n)) atTop (𝓝 (α + 1)))
    (h3 : Tendsto (fun n => stepRawMoment (ν n) 3 / Real.sqrt (stepVariance (ν n)) ^ 3)
        atTop (𝓝 ((α + 1) * (α + 2) / Real.sqrt α)))
    (hi : ∀ j : ℕ, ∀ᶠ n in atTop, Integrable (fun k : ℕ => (k : ℝ) ^ j) (ν n).toMeasure) :
    ∃ (P : ℕ → ProbabilityMeasure ℝ) (M : ℝ), TriangularThirdMomentBound P M ∧
      TriangularSecondMomentBound P 4 ∧
      Tendsto (fun n => ∫ y, y ^ 2 ∂(P n : Measure ℝ)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, P n = (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y) := by
  let σ := fun n => Real.sqrt (stepVariance (ν n))
  let B := largeEndpointNorm α x
  have hs : ∀ᶠ n in atTop, σ n * Real.sqrt (n : ℝ) ≠ 0 := by
    filter_upwards [hσ, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact (mul_pos hn (Real.sqrt_pos.mpr hn0)).ne'
  have hb : Tendsto (fun n => B n / (σ n * Real.sqrt (n : ℝ))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hs).mp hscale
  have hratio : Tendsto (fun n => largeRowFactor α x n * σ n) atTop (𝓝 1) := by
    have hh := (Asymptotics.isEquivalent_iff_tendsto_one
      (hB.mono fun _ hn => hn.ne')).mp hscale.symm
    refine hh.congr fun n => ?_
    change σ n * Real.sqrt (n : ℝ) / B n = _
    rw [largeRowFactor, div_mul_eq_mul_div, mul_comm (σ n)]
  have h1 : Tendsto (fun n => stepMean (ν n) / σ n) atTop (𝓝 (Real.sqrt α)) := by
    have hh := hb.mul_const (Real.sqrt α)
    rw [one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hm, hσ, eventually_ge_atTop (1 : ℕ)] with n hn hsn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsn' : 0 < σ n := hsn
    have hxα := Real.sqrt_pos.mpr hα
    have hnn := Real.sqrt_pos.mpr hn0
    change B n / (σ n * Real.sqrt (n : ℝ)) * Real.sqrt α = _
    rw [hn]
    simp only [B, largeEndpointNorm, Real.sqrt_mul hα.le]
    field_simp [hxα.ne', hnn.ne', hn0.ne', hsn'.ne']
    rw [Real.sq_sqrt hn0.le]
  let ℓ := (α + 1) * (α + 2) / Real.sqrt α
  let T := ℓ + 3 * Real.sqrt α * (α + 1) + 4 * Real.sqrt α ^ 3
  have hT : Tendsto (fun n => stepRawMoment (ν n) 3 / σ n ^ 3 +
      3 * (stepMean (ν n) / σ n) * (stepRawMoment (ν n) 2 / stepVariance (ν n)) +
      4 * (stepMean (ν n) / σ n) ^ 3) atTop (𝓝 T) :=
    (h3.add ((h1.const_mul 3).mul h2)).add ((h1.pow 3).const_mul 4)
  let L := max (T + 1) 1
  have hL : 0 < L := one_pos.trans_le (le_max_right _ _)
  apply exists_large_scaled_rows hB hratio hL
  filter_upwards [hi 1, hi 2, hi 3, hσ, hT.eventually_lt_const (lt_add_one T)]
    with n hi1 hi2 hi3 hsn hn
  refine ⟨?_, ?_⟩
  · have hh := hi3
    rw [← Measure.sum_smul_dirac (ν n).toMeasure] at hh
    have hs3 := hh.summable_of_dirac
    apply hs3.congr
    intro k
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) _), mul_comm]
  · have hthird := stepThirdCentralMoment_le (ν n) hi1 hi2 hi3
    rw [stepRawMoment_one] at hthird
    have hsn' : 0 < σ n := hsn
    have hv : stepVariance (ν n) = σ n ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.mp hsn).le).symm
    have key : stepRawMoment (ν n) 3 + 3 * stepMean (ν n) * stepRawMoment (ν n) 2 +
        3 * stepMean (ν n) ^ 2 * stepMean (ν n) + stepMean (ν n) ^ 3 =
        σ n ^ 3 * (stepRawMoment (ν n) 3 / σ n ^ 3 +
        3 * (stepMean (ν n) / σ n) * (stepRawMoment (ν n) 2 / stepVariance (ν n)) +
          4 * (stepMean (ν n) / σ n) ^ 3) := by
      nth_rw 1 [hv]
      field_simp [hsn'.ne']
      ring
    rw [key] at hthird
    exact hthird.trans ((mul_le_mul_of_nonneg_left (hn.le.trans (le_max_left _ _))
      (pow_nonneg hsn'.le 3)).trans_eq (mul_comm _ _))

private theorem largeBridgePathTransfer (μ : PMF ℕ) (x : ℕ → ℕ) (α : ℝ)
    (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (hα : 0 < α) (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n))
    (hmatch : ∀ᶠ n in atTop, stepMean (movingStepLaw μ θ hθ n) = (x n : ℝ) / n)
    (hLLT : ∀ (k : ℕ → ℕ) {d : ℝ}, 0 < d →
        Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 d) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
          |largeEndpointNorm α x n * (sumMeasureZ (movingStepLaw μ θ hθ n) (k n) {z}).toReal -
            normalDensity d (((z : ℝ) - (k n : ℝ) * stepMean (movingStepLaw μ θ hθ n)) /
              largeEndpointNorm α x n)| < ε)
    (hscale : largeEndpointNorm α x ~[atTop]
      (fun n => Real.sqrt (stepVariance (movingStepLaw μ θ hθ n)) * Real.sqrt (n : ℝ)))
    (hσ : ∀ᶠ n in atTop, 0 < Real.sqrt (stepVariance (movingStepLaw μ θ hθ n)))
    (hm2 : Tendsto (fun n => stepRawMoment (movingStepLaw μ θ hθ n) 2 /
      stepVariance (movingStepLaw μ θ hθ n)) atTop (𝓝 (α + 1)))
    (hm3 : Tendsto (fun n => stepRawMoment (movingStepLaw μ θ hθ n) 3 /
      Real.sqrt (stepVariance (movingStepLaw μ θ hθ n)) ^ 3)
        atTop (𝓝 ((α + 1) * (α + 2) / Real.sqrt α)))
    (hi : ∀ j : ℕ, ∀ᶠ n in atTop,
      Integrable (fun k : ℕ => (k : ℝ) ^ j) (movingStepLaw μ θ hθ n).toMeasure) :
    Tendsto (fun n => movingBridgeLaw μ x (largeEndpointNorm α x) n (hpos n)) atTop
      (𝓝 (bridgeD 1)) := by
  let B := largeEndpointNorm α x
  let ν := movingStepLaw μ θ hθ
  have hB := largeScale_top hα hx
  have hs := hB.eventually_gt_atTop 0
  have hRatio : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn =>
      (div_self (by positivity : (n : ℝ) ≠ 0)).symm)
  have hden := largeBridgeFullAtom ν x B hmatch (hLLT id one_pos hRatio)
  have hdp {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y : D (a : ℝ) ℝ,
        0 ≤ movingPrefixDensity ν x B n a y ∧ movingPrefixDensity ν x B n a y ≤ C := by
    let d := 1 - (a : ℝ)
    have hd : 0 < d := sub_pos.mpr (by exact_mod_cast ha.2)
    let k : ℕ → ℕ := fun n => n - ⌊(a : ℝ) * n⌋₊
    refine exists_movingPrefixDensity_bound_of_scaledLLT B B hs
      (normalDensity_pos one_pos 0) hden
      (a := a) ⟨1 / Real.sqrt (2 * Real.pi * d) + 1, by
        filter_upwards [hLLT k hd (tendsto_remaining_div ha) 1 one_pos] with n hn z
        have he := (abs_lt.mp (hn z)).2
        change B n * (sumMeasureZ (ν n) (k n) {z}).toReal ≤ _
        linarith [normalDensity_le hd.le (((z : ℝ) - (k n : ℝ) * stepMean (ν n)) / B n)]⟩
  obtain ⟨P, M, h3, h2, hv, hP⟩ := scaledRows hα hs hmatch hscale hσ hm2 hm3 hi
  have hw := large_walk_tendsto_of_rows hα hs hmatch h3 h2 hv hP
  have hid : (wienerD 1 1).map (driftPath 0) = wienerD 1 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [large_driftPath_zero_eq, ProbabilityMeasure.toMeasure_map, Measure.map_id]
  apply tendsto_of_prefixLaw_tendsto
  · intro a ha
    have hac := driftWiener_ae_continuousAt 0 a ha.2.le
    rw [hid] at hac
    have hkernel := driftWiener_prefix_withDensity (σ := 1) (lambda := 0) ha
    rw [zero_div, hid] at hkernel
    refine tendsto_prefixLaw_of_withDensity
      (fun n => movingWalkLaw ν x B n) (fun n => movingBridgeLaw μ x B n (hpos n))
      (wienerD 1 1) (bridgeD 1) ha
      (fun n => movingPrefixDensity ν x B n a) (gaussianPrefixDensity 1 0 a) hw hac
      (hs.mono fun n hn =>
        movingBridgeLaw_prefix_withDensity_of_ne_zero μ θ x hθ B ha n (hpos n) hn.ne')
      hkernel (fun n => measurable_movingPrefixDensity _ x _ n a)
      (measurable_gaussianPrefixDensity 1 0 a) ?_ (hdp ha)
    intro y z hy
    have ht := tendsto_movingPrefixDensity_of_scaledLLT (σ := 1) (lambda := 0) one_pos
      B hB (largeScale_mean hα hmatch) (large_endpoint_center hmatch) hden
      (normalDensity_pos one_pos 0).ne' (fun {k zs d u} hd hk hz => by
        simpa only [one_pow, one_mul] using large_residual_atom_tendsto hd
          (hLLT k hd hk) (z := zs) hz) ha hy
    simpa only [gaussianPrefixDensity, one_pow, one_mul, zero_div, zero_mul] using ht
  · intro ε η hε hη
    have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨C, hC⟩ := hdp ha
    exact movingBridge_terminalWindow_of_initial_bound μ θ x hθ
      B hs (largeScale_drift hα)
      (fun hr hq => large_initial_window_of_rows hα hs hmatch h2 hP hr hq)
      hpos ha ⟨C, hC.mono fun n hn y => (hn y).2⟩ hε hη
  · intro ε η hε hη
    exact brownianBridge_terminalWindow hε hη

end LargeBridge

/-- Theorem 3.2 (iii). -/
theorem theorem_3_2_iii_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ c α : ℝ)
    (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hG : LargeEndpointPGF w ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop) :
    BridgePathLimit w x h (fun n => Real.sqrt ((x n : ℝ) ^ 2 / (α * n)))
      (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => (x n : ℝ) ^ 2 / (α * n)) (α + 1) := by
  refine ⟨?_, largeBridgeSquareCanonical w x ρ c α h _hG _hx⟩
  obtain ⟨q, hq, hq0, hqtop, R, C, hnorm⟩ := largeBridge_normalize_exists w _hG
  let μ := normalizedTiltAt w q hq0 hqtop
  obtain ⟨b, hθ, hm, hLLT, hscale, hσ, hm2, hm3, hi, _⟩ := largeBridgeRows μ x R C α hnorm _hx
  have hx : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop atTop := by
    refine _hx.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [endpointRate, max_eq_left hn]
  have hpos (n : ℕ) : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one hq hq0 hqtop n (x n)).2 (h n)
  have hα := _hG.2.2.1
  have hp := LargeBridge.largeBridgePathTransfer μ x α (fun n => Real.log (b n)) hθ hα hx
    hpos hm hLLT hscale hσ hm2 hm3 hi
  have hB := (LargeBridge.largeScale_top hα hx).eventually_gt_atTop 0
  refine ⟨hB.mono fun n hn => ?_, hp.congr' ?_⟩
  · change 0 < Real.sqrt ((x n : ℝ) ^ 2 / (α * n))
    rwa [largeBridgeScaleEq α x hα]
  filter_upwards [hB] with n hn
  rw [movingBridgeLaw_normalizedTiltAt w q hq hq0 hqtop x (largeEndpointNorm α x) n (h n)]
  unfold weightedMovingBridgeLaw
  simp only [largeBridgeScaleEq α x hα, positiveRowScale, ite_eq_left hn]
  rfl

end BiconditionedTreesMaps
