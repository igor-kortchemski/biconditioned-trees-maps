module

public import BiconditionedTreesMaps.Proofs.LukaSmallShuffle

/-!
# Squared increments of the separated shuffle

The squared increments of a separated word are the squares of the nonnegative
increments, with one additional unit for each leaf.
-/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability BGW.Skorokhod Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology

namespace BiconditionedTreesMaps

namespace LukaSmall

/-- The nonnegative step index at a zero of the mask. -/
def zeroIndex {n K : ℕ} (l : BinaryBridge n K) :
    {j : Fin n // l.1.val j = 0} → Fin (n - K) :=
  fun j => ⟨j.1.val - WeightedBridge.position l.1 j.1.castSucc, zero_index_lt l j.1 j.2⟩

theorem zeroIndex_strict {n K : ℕ} (l : BinaryBridge n K)
    {i j : {i : Fin n // l.1.val i = 0}} (hij : i.1 < j.1) :
    zeroIndex l i < zeroIndex l j := by
  classical
  change i.1.val - WeightedBridge.position l.1 i.1.castSucc <
    j.1.val - WeightedBridge.position l.1 j.1.castSucc
  rw [zero_prefix_count, zero_prefix_count]
  apply Finset.card_lt_card
  have hsub : (Finset.univ.filter (fun k : Fin n => k.val < i.1.val ∧ l.1.val k = 0)) ⊆
      Finset.univ.filter (fun k : Fin n => k.val < j.1.val ∧ l.1.val k = 0) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.trans hij, hk.2⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro heq
  have hi : i.1 ∈ Finset.univ.filter (fun k : Fin n => k.val < j.1.val ∧ l.1.val k = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, i.2⟩
  rw [← heq] at hi
  exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hi).2.1

/-- Reading the zeros in order enumerates all nonnegative step indices. -/
noncomputable def zeroEquiv {n K : ℕ} (l : BinaryBridge n K) :
    {j : Fin n // l.1.val j = 0} ≃ Fin (n - K) := by
  classical
  refine Equiv.ofBijective (zeroIndex l) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i j h
    apply Subtype.ext
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (ne_of_lt (zeroIndex_strict l hlt) h).elim
    · exact heq
    · exact (ne_of_gt (zeroIndex_strict l hgt) h).elim
  · rw [Fintype.card_subtype, Fintype.card_fin, binaryBridge_zero_count]

/-- Lemma 4.2: squared increments add under separation. -/
theorem lukaSquares_separatedLukaWord {n K : ℕ}
    (s : WeightedBridge.Bridge (n - K) (K - 1)) (l : BinaryBridge n K) :
    lukaSquares (separatedLukaWord s l.1) = (K : ℝ) + bridgeSquares s := by
  classical
  unfold lukaSquares
  rw [bind_pure_comp]
  change ((List.map (fun x : ℝ => x ^ 2)
    (List.map (fun z : ℤ => (z : ℝ)) (separatedLukaWord s l.1))).sum : ℝ) = _
  simp only [separatedLukaWord, List.map_ofFn, List.sum_ofFn]
  let q (j : Fin n) : ℝ :=
    ((separatedLukaPositions s l.1 j.succ - separatedLukaPositions s l.1 j.castSucc : ℤ) : ℝ) ^ 2
  change ∑ j, q j = _
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun j => l.1.val j = 0)]
  have hzero : (∑ j with l.1.val j = 0, q j) = bridgeSquares s := by
    calc
      _ = ∑ j : {j : Fin n // l.1.val j = 0}, q j.1 :=
        Finset.sum_subtype _ (fun j => by simp) q
      _ = ∑ j : {j : Fin n // l.1.val j = 0}, (s.val (zeroEquiv l j) : ℝ) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [q]
        rw [separatedLukaPositions_succ_sub_of_zero s l j.1 j.2]
        rfl
      _ = bridgeSquares s := (zeroEquiv l).sum_comp (fun j => (s.val j : ℝ) ^ 2)
  have hone : (∑ j with ¬ l.1.val j = 0, q j) = K := by
    let d (j : Fin n) : ℝ := l.1.val j
    have hsum : (∑ j, d j) = K := by
      unfold d
      exact_mod_cast l.1.property
    have hzero' : (∑ j with l.1.val j = 0, d j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [d, (Finset.mem_filter.mp hj).2, Nat.cast_zero]
    calc
      _ = ∑ j with ¬ l.1.val j = 0, d j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        have hle := l.2 j
        have hjone : l.1.val j = 1 := by omega
        dsimp only [q]
        rw [separatedLukaPositions_succ_sub_of_one s l j hjone]
        norm_num [d, hjone]
      _ = K := by
        rw [← hsum, ← Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ) (p := fun j => l.1.val j = 0) (f := d), hzero', zero_add]
  rw [hzero, hone, add_comm]

/-- The nonnegative bridge supplies all the variable terms in the excursion square sum. -/
theorem map_lukaExcursionLaw_lukaSquares (θ : ℕ → ℝ≥0) (n K : ℕ)
    (hK : 1 ≤ K) (hKn : K ≤ n) (he : 0 < lukaExcursionTotal θ n K)
    (hs : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1)) :
    (lukaExcursionLaw θ n K he).map (fun e => lukaSquares e.val.val.val) =
      (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).map
        (fun s => (K : ℝ) + bridgeSquares s) := by
  obtain ⟨hb, hv⟩ := map_lukaVervaatRotate_eq_lukaExcursionLaw θ n K hK hKn he
  obtain ⟨_, hl, hh⟩ := lukaBridgeLaw_map_word_eq_separated θ n K hK hKn hb
  calc
    _ = ((lukaBridgeLaw θ n K hb).map (fun w => w.val.val.rotate (vervaatIndex w.val.val))).map
          lukaSquares := by rw [hv, PMF.map_comp]; rfl
    _ = ((lukaBridgeLaw θ n K hb).map (fun w => w.val.val)).map lukaSquares := by
      simp only [PMF.map_comp, Function.comp_def, lukaSquares_rotate]
    _ = (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
          (fun s => (binaryMaskLaw n K hl).map (fun l =>
            lukaSquares (separatedLukaWord s l.1))) := by
      rw [← hh, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
    _ = _ := by
      have hmask (s : WeightedBridge.Bridge (n - K) (K - 1)) :
          (binaryMaskLaw n K hl).map (fun l => lukaSquares (separatedLukaWord s l.1)) =
            PMF.pure ((K : ℝ) + bridgeSquares s) := by
        have hf : (fun l : BinaryBridge n K => lukaSquares (separatedLukaWord s l.1)) =
            Function.const _ ((K : ℝ) + bridgeSquares s) :=
          funext (lukaSquares_separatedLukaWord s)
        rw [hf, PMF.map_const]
      simp_rw [hmask]
      exact PMF.bind_pure_comp _ _

/-- Concentration for the nonnegative bridges transfers to the excursion squares. -/
theorem squareLimit_lukaExcursion_of_separated (θ : ℕ → ℝ≥0) (K : ℕ → ℕ)
    (h : CompatibleLukaRows θ K) (hK : Tendsto K atTop atTop)
    (hs : ∀ n, 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n + 1 - K n) (K n - 1))
    (hlim : RowConvergesInProbability
      (fun n => WeightedBridge.law (nonnegativeLukaWeights θ) (n + 1 - K n) (K n - 1) (hs n))
      (fun n s => bridgeSquares s / positiveRowScale ((K n - 1 : ℕ) : ℝ)) 1) :
    RowConvergesInProbability (fun n => lukaExcursionLaw θ (n + 1) (K n) (h n).2.2)
      (fun n a => lukaSquares a.val.val.val / positiveRowScale (2 * (K n : ℝ))) 1 := by
  intro δ hδ
  have hInv : Tendsto (fun n => (K n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim δ hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hK.eventually_gt_atTop 1, Metric.tendsto_nhds.1 hInv δ hδ] with n hn hi
  have hkp : (0 : ℝ) < K n := by exact_mod_cast (show 0 < K n by omega)
  have hkm : (0 : ℝ) < ((K n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < K n - 1 by omega)
  let A : Set ℝ := {x | δ < |x / positiveRowScale (2 * (K n : ℝ)) - 1|}
  have hp := congrArg (fun p : PMF ℝ => p.toOuterMeasure A)
    (map_lukaExcursionLaw_lukaSquares θ (n + 1) (K n) (h n).1 (h n).2.1 (h n).2.2 (hs n))
  simp only [PMF.toOuterMeasure_map_apply] at hp
  rw [show {a : LukaExcursion (n + 1) (K n) | δ <
      |lukaSquares a.val.val.val / positiveRowScale (2 * (K n : ℝ)) - 1|} =
      (fun a : LukaExcursion (n + 1) (K n) => lukaSquares a.val.val.val) ⁻¹' A from rfl, hp]
  apply MeasureTheory.OuterMeasure.mono
  intro s
  change δ < |((K n : ℝ) + bridgeSquares s) / positiveRowScale (2 * (K n : ℝ)) - 1| →
    δ < |bridgeSquares s / positiveRowScale ((K n - 1 : ℕ) : ℝ) - 1|
  rw [positiveRowScale, ite_eq_left (by positivity), positiveRowScale, ite_eq_left hkm]
  contrapose!
  intro herror
  have hc : ((K n - 1 : ℕ) : ℝ) = (K n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ K n by omega), Nat.cast_one]
  have hid : ((K n : ℝ) + bridgeSquares s) / (2 * K n) - 1 =
      ((K n - 1 : ℕ) : ℝ) / (2 * K n) * (bridgeSquares s / ((K n - 1 : ℕ) : ℝ) - 1) +
        (-(K n : ℝ)⁻¹ / 2) := by
    rw [hc] at hkm ⊢
    field_simp [hkm.ne', hkp.ne']
    ring
  have hhalf : ((K n - 1 : ℕ) : ℝ) / (2 * K n) ≤ 1 / 2 := by
    rw [hc, div_le_iff₀ (by positivity)]
    linarith
  have hinv : (K n : ℝ)⁻¹ < δ := by
    simpa [Real.dist_eq, abs_of_nonneg (inv_nonneg.mpr hkp.le)] using hi
  rw [hid]
  calc
    _ ≤ |((K n - 1 : ℕ) : ℝ) / (2 * K n) * (bridgeSquares s / ((K n - 1 : ℕ) : ℝ) - 1)| +
        |-(K n : ℝ)⁻¹ / 2| := abs_add_le _ _
    _ ≤ (1 / 2) * δ + δ / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_neg, abs_of_nonneg (inv_nonneg.mpr hkp.le),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (mul_le_mul hhalf herror (abs_nonneg _) (by norm_num)) (by linarith)
    _ = δ := by ring

end LukaSmall

end BiconditionedTreesMaps
