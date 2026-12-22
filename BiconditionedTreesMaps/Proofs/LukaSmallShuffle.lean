module

public import BiconditionedTreesMaps.Proofs.LukaSmallVervaat
public import BiconditionedTreesMaps.Proofs.LukaSeparation

/-!
# The separated shuffle law for biconditioned Łukasiewicz bridges

This module derives the bridge-word form of Lemma 4.2 (the bridge law is the shuffle of
an independent nonnegative bridge and a binary mask bridge) and the exact squared-increment
identity `Q^W = K + Q_S` on binary masks.
-/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability BGW.Skorokhod ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BiconditionedTreesMaps

namespace LukaSmall

/-! ## Binary mask bridges -/

/-- A binary bridge of length `n` and endpoint `K`: increments in `{0, 1}` summing to `K`. -/
def BinaryBridge (n K : ℕ) :=
  {l : WeightedBridge.Bridge n K // ∀ j : Fin n, l.val j ≤ 1}

noncomputable instance binaryBridgeFintype (n K : ℕ) : Fintype (BinaryBridge n K) := by
  classical
  exact Subtype.fintype _

/-- Under the binary mask weights a non-binary bridge has zero weight. -/
theorem weight_binaryMaskWeights_eq_zero_of_not_le_one {n K : ℕ}
    {l : WeightedBridge.Bridge n K} (h : ¬ ∀ j : Fin n, l.val j ≤ 1) :
    WeightedBridge.weight binaryMaskWeights l = 0 := by
  simp only [not_forall, not_le] at h
  obtain ⟨j, hj⟩ := h
  unfold WeightedBridge.weight
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (by simp [binaryMaskWeights, not_le.mpr hj])

/-- Under the binary mask weights a binary bridge has weight one. -/
theorem weight_binaryMaskWeights_eq_one_of_le_one {n K : ℕ}
    {l : WeightedBridge.Bridge n K} (h : ∀ j : Fin n, l.val j ≤ 1) :
    WeightedBridge.weight binaryMaskWeights l = 1 := by
  unfold WeightedBridge.weight
  exact Finset.prod_eq_one (fun j _ => by simp [binaryMaskWeights, h j])

/-- The binary mask weights over binary bridges sum to the full normalizer. -/
theorem sum_binaryMaskWeights_eq_normalizer (n K : ℕ) :
    (∑ l : BinaryBridge n K, WeightedBridge.weight binaryMaskWeights l.1) =
      WeightedBridge.normalizer binaryMaskWeights n K := by
  classical
  unfold WeightedBridge.normalizer
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (WeightedBridge.Bridge n K)))
    (p := fun l : WeightedBridge.Bridge n K => ∀ j : Fin n, l.val j ≤ 1)
    (f := fun l : WeightedBridge.Bridge n K => WeightedBridge.weight binaryMaskWeights l)
  have hzero : (∑ l ∈ Finset.univ.filter
      (fun l : WeightedBridge.Bridge n K => ¬ ∀ j : Fin n, l.val j ≤ 1),
      WeightedBridge.weight binaryMaskWeights l) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_filter] at hl
    exact weight_binaryMaskWeights_eq_zero_of_not_le_one hl.2
  rw [hzero, add_zero] at hsplit
  rw [← hsplit]
  exact (Finset.sum_subtype
    (s := Finset.univ.filter (fun l : WeightedBridge.Bridge n K => ∀ j : Fin n, l.val j ≤ 1))
    (fun x => by simp)
    (fun l : WeightedBridge.Bridge n K => WeightedBridge.weight binaryMaskWeights l)).symm

/-- The mass of a point under a normalized finite `ℝ≥0` PMF. -/
theorem weightedFinitePMFNNReal_apply_eq' {X : Type*} [Fintype X] (W : X → ℝ≥0)
    (h : 0 < ∑ x, W x) (x : X) :
    weightedFinitePMFNNReal W h x = ((W x / ∑ y, W y : ℝ≥0) : ℝ≥0∞) := by
  have hsum : (∑ y, (W y : ℝ≥0∞)) = ((∑ y, W y : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofNNReal_finsetSum]
  unfold weightedFinitePMFNNReal
  rw [weightedFinitePMF_apply, hsum, ← ENNReal.coe_div (ne_of_gt h)]

/-- The binary mask law restricted to binary bridges. -/
noncomputable def binaryMaskLaw (n K : ℕ)
    (hl : 0 < WeightedBridge.normalizer binaryMaskWeights n K) : PMF (BinaryBridge n K) :=
  weightedFinitePMFNNReal
    (fun l : BinaryBridge n K => WeightedBridge.weight binaryMaskWeights l.1)
    (by
      rw [sum_binaryMaskWeights_eq_normalizer]
      exact hl)

/-- Explicit mass formula for the binary mask law. -/
theorem binaryMaskLaw_apply (n K : ℕ)
    (hl : 0 < WeightedBridge.normalizer binaryMaskWeights n K) (l : BinaryBridge n K) :
    binaryMaskLaw n K hl l =
      ((1 : ℝ≥0) : ℝ≥0∞) / (WeightedBridge.normalizer binaryMaskWeights n K : ℝ≥0∞) := by
  unfold binaryMaskLaw
  rw [weightedFinitePMFNNReal_apply_eq', sum_binaryMaskWeights_eq_normalizer,
    weight_binaryMaskWeights_eq_one_of_le_one l.2, ENNReal.coe_div (ne_of_gt hl)]

/-- The inclusion of binary bridges into all bridges, named to keep the codomain opaque. -/
def binaryBridgeVal (n K : ℕ) : BinaryBridge n K → WeightedBridge.Bridge n K :=
  fun l => l.1

/-- The full mask law is the binary restriction pushed forward along the subtype inclusion. -/
theorem binaryMaskLaw_map_val (n K : ℕ)
    (hl : 0 < WeightedBridge.normalizer binaryMaskWeights n K) :
    (binaryMaskLaw n K hl).map (binaryBridgeVal n K) =
      WeightedBridge.law binaryMaskWeights n K hl := by
  classical
  apply PMF.ext
  intro l
  rw [PMF.map_apply, tsum_fintype]
  change (∑ l' : BinaryBridge n K, if l = l'.1 then binaryMaskLaw n K hl l' else 0) =
    WeightedBridge.law binaryMaskWeights n K hl l
  by_cases hbin : ∀ j : Fin n, l.val j ≤ 1
  · have hsingle : (∑ l' : BinaryBridge n K, if l = l'.1 then
        binaryMaskLaw n K hl l' else 0) = binaryMaskLaw n K hl ⟨l, hbin⟩ := by
      rw [Finset.sum_eq_single ⟨l, hbin⟩]
      · simp
      · intro l' _ hne
        have hne' : ¬ l = l'.1 := by
          intro heq
          apply hne
          exact Subtype.ext heq.symm
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]
    have h1 := binaryMaskLaw_apply n K hl ⟨l, hbin⟩
    have h2 : (WeightedBridge.law binaryMaskWeights n K hl) l =
        ((1 : ℝ≥0) : ℝ≥0∞) / (WeightedBridge.normalizer binaryMaskWeights n K : ℝ≥0∞) := by
      rw [WeightedBridge.law_apply, weight_binaryMaskWeights_eq_one_of_le_one hbin,
        ENNReal.coe_div (ne_of_gt hl)]
    exact h1.trans h2.symm
  · have hzero : (∑ l' : BinaryBridge n K, if l = l'.1 then
        binaryMaskLaw n K hl l' else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l' _
      split_ifs with heq
      · exact absurd (heq ▸ l'.2) hbin
      · rfl
    rw [hzero, WeightedBridge.law_apply, weight_binaryMaskWeights_eq_zero_of_not_le_one hbin]
    simp

/-! ## Counting zeros and ones in a binary bridge -/

/-- The cardinality of `{i : Fin n | i < k}` is `k`. -/
private theorem card_fin_lt {n : ℕ} (k : Fin (n + 1)) :
    (Finset.univ.filter (fun i : Fin n => i.val < k.val)).card = k.val := by
  have h := Finset.card_bij (s := Finset.univ.filter (fun i : Fin n => i.val < k.val))
    (t := (Finset.univ : Finset (Fin k.val)))
    (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val)) =>
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k.val))
    (by intro i hi; simp)
    (by intro a ha b hb hab; exact Fin.ext (by simpa using congrArg Fin.val hab))
    (by
      intro b hb
      refine ⟨⟨b.val, by omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · exact Fin.ext rfl)
  simpa using h

/-- Cumulative positions of a binary bridge are at most the time index. -/
theorem position_le_val {n K : ℕ} (l : BinaryBridge n K) (k : Fin (n + 1)) :
    WeightedBridge.position l.1 k ≤ k.val := by
  unfold WeightedBridge.position
  calc
    (∑ i : Fin n with i.val < k.val, l.1.val i)
        ≤ ∑ i : Fin n with i.val < k.val, 1 :=
          Finset.sum_le_sum (fun i _ => l.2 i)
    _ = (Finset.univ.filter (fun i : Fin n => i.val < k.val)).card := by
          simp
    _ = k.val := card_fin_lt k

/-- The number of zero increments in a binary bridge is `n - K`. -/
theorem binaryBridge_zero_count {n K : ℕ} (l : BinaryBridge n K) :
    (Finset.univ.filter (fun i : Fin n => l.1.val i = 0)).card = n - K := by
  classical
  have hsum : (∑ i : Fin n, l.1.val i) = K := l.1.property
  have hsum' : (∑ i : Fin n, l.1.val i) =
      ∑ i : Fin n, (if l.1.val i = 1 then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : l.1.val i = 1
    · simp [h]
    · have hle : l.1.val i ≤ 1 := l.2 i
      have hzero : l.1.val i = 0 := by omega
      simp [hzero]
  have hsum'' : (∑ i : Fin n, (if l.1.val i = 1 then (1 : ℕ) else 0)) =
      (Finset.univ.filter (fun i : Fin n => l.1.val i = 1)).card := by
    exact Finset.sum_boole (R := ℕ) (fun i : Fin n => l.1.val i = 1)
      (Finset.univ : Finset (Fin n))
  have hones : (Finset.univ.filter (fun i : Fin n => l.1.val i = 1)).card = K := by
    omega
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => l.1.val i = 1)
  have hcompl' : (Finset.univ.filter (fun i : Fin n => l.1.val i = 1)).card +
      (Finset.univ.filter (fun i : Fin n => ¬ l.1.val i = 1)).card = n := by
    simpa using hcompl
  have hnot_card : (Finset.univ.filter (fun i : Fin n => ¬ l.1.val i = 1)).card =
      (Finset.univ.filter (fun i : Fin n => l.1.val i = 0)).card := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : l.1.val i ≤ 1 := l.2 i
    omega
  omega

/-- The number of zeros before `j` is `j - L_j`. -/
theorem zero_prefix_count {n K : ℕ} (l : BinaryBridge n K) (j : Fin n) :
    j.val - WeightedBridge.position l.1 j.castSucc =
      (Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ l.1.val i = 0)).card := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < j.val)
  have hs_card : s.card = j.val := by
    simpa [s] using card_fin_lt j.castSucc
  have hpos : WeightedBridge.position l.1 j.castSucc =
      (s.filter (fun i => l.1.val i = 1)).card := by
    unfold WeightedBridge.position
    change (∑ i ∈ s, l.1.val i) = (s.filter (fun i => l.1.val i = 1)).card
    have hcongr : (∑ i ∈ s, l.1.val i) =
        ∑ i ∈ s, (if l.1.val i = 1 then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : l.1.val i = 1
      · simp [h]
      · have hle : l.1.val i ≤ 1 := l.2 i
        have hzero : l.1.val i = 0 := by omega
        simp [hzero]
    rw [hcongr]
    exact Finset.sum_boole (R := ℕ) (fun i : Fin n => l.1.val i = 1) s
  have hpartition := Finset.card_filter_add_card_filter_not (s := s)
    (p := fun i : Fin n => l.1.val i = 1)
  have hzeros_card : (s.filter (fun i : Fin n => ¬ l.1.val i = 1)).card =
      (Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ l.1.val i = 0)).card := by
    congr 1
    ext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : l.1.val i ≤ 1 := l.2 i
    omega
  have hle_pos : WeightedBridge.position l.1 j.castSucc ≤ j.val :=
    position_le_val l j.castSucc
  omega

/-- The zero index `j - L_j` of a zero position is strictly below `n - K`. -/
theorem zero_index_lt {n K : ℕ} (l : BinaryBridge n K) (j : Fin n) (hb : l.1.val j = 0) :
    j.val - WeightedBridge.position l.1 j.castSucc < n - K := by
  classical
  rw [zero_prefix_count l j]
  have hzero := binaryBridge_zero_count l
  let A := Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ l.1.val i = 0)
  let B := Finset.univ.filter (fun i : Fin n => l.1.val i = 0)
  have hB_eq : B.card = n - K := by simpa [B] using hzero
  have hsub : A ⊆ B := by
    intro i hi
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  have hjB : j ∈ B := by simp [B, hb]
  have hnotA : j ∉ A := by simp [A]
  have hssub : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by
    intro hAB
    exact hnotA (hAB ▸ hjB)⟩
  have hlt : A.card < B.card := Finset.card_lt_card hssub
  change A.card < n - K
  omega

/-! ## Increment formulas for separated positions -/

/-- Increment of separated positions at a mask one: it is `-1`. -/
theorem separatedLukaPositions_succ_sub_of_one {n K : ℕ}
    (s : WeightedBridge.Bridge (n - K) (K - 1)) (l : BinaryBridge n K)
    (j : Fin n) (hb : l.1.val j = 1) :
    separatedLukaPositions s l.1 j.succ - separatedLukaPositions s l.1 j.castSucc = -1 := by
  have hle : WeightedBridge.position l.1 j.castSucc ≤ j.val := position_le_val l j.castSucc
  have hstep : WeightedBridge.position l.1 j.succ =
      WeightedBridge.position l.1 j.castSucc + 1 := by
    rw [WeightedBridge.position_succ, hb]
  have hsub : j.succ.val - (WeightedBridge.position l.1 j.castSucc + 1) =
      j.castSucc.val - WeightedBridge.position l.1 j.castSucc := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  simp only [separatedLukaPositions]
  rw [hstep, hsub]
  push_cast
  ring

/-- Increment of separated positions at a mask zero: it is the next nonnegative increment. -/
theorem separatedLukaPositions_succ_sub_of_zero {n K : ℕ}
    (s : WeightedBridge.Bridge (n - K) (K - 1)) (l : BinaryBridge n K)
    (j : Fin n) (hb : l.1.val j = 0) :
    separatedLukaPositions s l.1 j.succ - separatedLukaPositions s l.1 j.castSucc =
      (s.val ⟨j.val - WeightedBridge.position l.1 j.castSucc, zero_index_lt l j hb⟩ : ℤ) := by
  have hle : WeightedBridge.position l.1 j.castSucc ≤ j.val := position_le_val l j.castSucc
  have hstep : WeightedBridge.position l.1 j.succ = WeightedBridge.position l.1 j.castSucc := by
    rw [WeightedBridge.position_succ, hb, add_zero]
  let r := j.val - WeightedBridge.position l.1 j.castSucc
  have hr : r < n - K := zero_index_lt l j hb
  have hsub : j.succ.val - WeightedBridge.position l.1 j.castSucc = r + 1 := by
    simp only [Fin.val_succ]
    dsimp [r]
    omega
  have hsub' : j.castSucc.val - WeightedBridge.position l.1 j.castSucc = r := rfl
  have hsplit : (Finset.univ.filter (fun i : Fin (n - K) => i.val < r + 1)) =
      insert (⟨r, hr⟩ : Fin (n - K))
        (Finset.univ.filter (fun i : Fin (n - K) => i.val < r)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      by_cases heq : i.val = r
      · left; exact Fin.ext heq
      · right; omega
    · rintro (rfl | hi)
      · exact Nat.lt_succ_self r
      · omega
  have hnotmem : (⟨r, hr⟩ : Fin (n - K)) ∉
      Finset.univ.filter (fun i : Fin (n - K) => i.val < r) := by
    simp
  have hsum : (∑ i : Fin (n - K) with i.val < r + 1, s.val i) =
      (∑ i : Fin (n - K) with i.val < r, s.val i) + s.val ⟨r, hr⟩ := by
    rw [show (∑ i : Fin (n - K) with i.val < r + 1, s.val i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n - K) => i.val < r + 1), s.val i from rfl,
      show (∑ i : Fin (n - K) with i.val < r, s.val i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n - K) => i.val < r), s.val i from rfl,
      hsplit, Finset.sum_insert hnotmem, add_comm]
  have hsumZ : ((∑ i : Fin (n - K) with i.val < r + 1, s.val i : ℕ) : ℤ) =
      ((∑ i : Fin (n - K) with i.val < r, s.val i : ℕ) : ℤ) + (s.val ⟨r, hr⟩ : ℤ) := by
    exact_mod_cast hsum
  simp only [separatedLukaPositions]
  rw [hstep, hsub, hsub']
  rw [hsumZ]
  ring

/-! ## Separated words -/

/-- The increment word whose prefix sums are `separatedLukaPositions s l`. -/
def separatedLukaWord {n K : ℕ} (s : WeightedBridge.Bridge (n - K) (K - 1))
    (l : WeightedBridge.Bridge n K) : List ℤ :=
  List.ofFn fun j : Fin n =>
    separatedLukaPositions s l j.succ - separatedLukaPositions s l j.castSucc

/-- The prefix sums of `separatedLukaWord` recover `separatedLukaPositions`. -/
theorem separatedLukaWord_prefix {n K : ℕ} (s : WeightedBridge.Bridge (n - K) (K - 1))
    (l : WeightedBridge.Bridge n K) (k : Fin (n + 1)) :
    ((separatedLukaWord s l).take k.val).sum = separatedLukaPositions s l k := by
  induction k using Fin.induction with
  | zero => simp [separatedLukaWord, separatedLukaPositions]
  | succ j ih =>
      have hlen : j.val < (separatedLukaWord s l).length := by
        simp [separatedLukaWord]
      have htake : (separatedLukaWord s l).take j.succ.val =
          (separatedLukaWord s l).take j.val ++ [(separatedLukaWord s l)[j.val]] := by
        rw [show j.succ.val = j.val + 1 from rfl, List.take_add_one]
        simp [hlen]
      simp only [Fin.val_castSucc] at ih
      rw [htake, List.sum_append, ih]
      have hget : (separatedLukaWord s l)[j.val] =
          separatedLukaPositions s l j.succ - separatedLukaPositions s l j.castSucc := by
        simp [separatedLukaWord]
      rw [hget, List.sum_singleton]
      ring

/-- The separated word of a binary mask is a bridge word. -/
theorem separatedLukaWord_mem_bridgeWords {n K : ℕ} (hK : 1 ≤ K)
    (s : WeightedBridge.Bridge (n - K) (K - 1)) (l : BinaryBridge n K) :
    separatedLukaWord s l.1 ∈ bridgeWords n := by
  classical
  refine ⟨by simp [separatedLukaWord], ?_, ?_⟩
  · intro a ha
    rw [separatedLukaWord] at ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hj := l.2 j
    rcases (show l.1.val j = 0 ∨ l.1.val j = 1 by omega) with h0 | h1
    · rw [separatedLukaPositions_succ_sub_of_zero s l j h0]
      have := Nat.zero_le (s.val ⟨j.val - WeightedBridge.position l.1 j.castSucc,
        zero_index_lt l j h0⟩)
      omega
    · rw [separatedLukaPositions_succ_sub_of_one s l j h1]
  · have htake : (separatedLukaWord s l.1).take (Fin.last n).val =
        separatedLukaWord s l.1 :=
      List.take_of_length_le (by simp [separatedLukaWord, Fin.val_last])
    have hsum_word : (separatedLukaWord s l.1).sum =
        ((separatedLukaWord s l.1).take (Fin.last n).val).sum := (congrArg List.sum htake).symm
    rw [hsum_word, separatedLukaWord_prefix]
    unfold separatedLukaPositions
    simp only [WeightedBridge.position_last, Fin.val_last]
    have hs_nat : ((∑ i : Fin (n - K) with i.val < n - K, s.val i : ℕ) : ℤ) = (K : ℤ) - 1 := by
      have h := s.property
      have hsum : (∑ i : Fin (n - K) with i.val < n - K, s.val i) = K - 1 := by
        convert h using 2
        ext i
        simp
      rw [hsum]
      have hK' : (1 : ℤ) ≤ K := by exact_mod_cast hK
      omega
    rw [hs_nat]
    omega

/-- The separated word of a binary mask has exactly `K` leaf steps. -/
theorem separatedLukaWord_wordACount {n K : ℕ}
    (s : WeightedBridge.Bridge (n - K) (K - 1)) (l : BinaryBridge n K) :
    wordACount {0} (separatedLukaWord s l.1) = K := by
  classical
  have hcountP : ∀ (q : ℕ) (f : Fin q → ℤ),
      (List.ofFn f).countP (fun z => decide ((z + 1).toNat ∈ ({0} : Set ℕ))) =
        ∑ j : Fin q, (if decide ((f j + 1).toNat ∈ ({0} : Set ℕ)) then 1 else 0) := by
    intro q
    induction q with
    | zero => intro f; simp
    | succ p ih =>
        intro f
        rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ]
        rw [ih (fun j : Fin p => f j.succ)]
        simp [Nat.add_comm]
  have hcount : wordACount {0} (separatedLukaWord s l.1) =
      ∑ j : Fin n, (if l.1.val j = 1 then 1 else 0) := by
    calc
      wordACount {0} (separatedLukaWord s l.1) =
          List.countP (fun z => decide ((z + 1).toNat ∈ ({0} : Set ℕ)))
            (List.ofFn fun j : Fin n =>
              separatedLukaPositions s l.1 j.succ - separatedLukaPositions s l.1 j.castSucc) := by
            unfold wordACount separatedLukaWord
            apply congrArg (fun p => List.countP p _)
            funext z
            simp
      _ = ∑ j : Fin n, (if decide (((separatedLukaPositions s l.1 j.succ -
              separatedLukaPositions s l.1 j.castSucc) + 1).toNat ∈ ({0} : Set ℕ)) then 1 else 0) :=
            hcountP n _
      _ = ∑ j : Fin n, (if l.1.val j = 1 then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro j _
            have hj := l.2 j
            rcases (show l.1.val j = 0 ∨ l.1.val j = 1 by omega) with h0 | h1
            · rw [separatedLukaPositions_succ_sub_of_zero s l j h0]
              have hne : ¬ (((s.val ⟨j.val - WeightedBridge.position l.1 j.castSucc,
                  zero_index_lt l j h0⟩ : ℤ) + 1).toNat ∈ ({0} : Set ℕ)) := by
                simp only [Set.mem_singleton_iff]
                have hcast : ((s.val ⟨j.val - WeightedBridge.position l.1 j.castSucc,
                    zero_index_lt l j h0⟩ : ℤ) + 1) =
                    ((s.val ⟨j.val - WeightedBridge.position l.1 j.castSucc,
                      zero_index_lt l j h0⟩ + 1 : ℕ) : ℤ) := by push_cast; rfl
                rw [hcast, Int.toNat_natCast]
                omega
              simp [h0]
            · rw [separatedLukaPositions_succ_sub_of_one s l j h1]
              simp [h1]
  rw [hcount]
  have hsum : (∑ j : Fin n, (if l.1.val j = 1 then 1 else 0)) = K := by
    calc
      (∑ j : Fin n, (if l.1.val j = 1 then 1 else 0)) = ∑ j : Fin n, l.1.val j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : l.1.val j = 1
        · simp [h]
        · have hle := l.2 j
          have hzero : l.1.val j = 0 := by omega
          simp [hzero]
      _ = K := l.1.property
  exact hsum

/-- The bridge associated with a binary mask and a nonnegative bridge. -/
noncomputable def separatedLukaBridge {n K : ℕ} (hK : 1 ≤ K)
    (s : WeightedBridge.Bridge (n - K) (K - 1)) (l : BinaryBridge n K) : LukaBridge n K :=
  ⟨⟨separatedLukaWord s l.1, separatedLukaWord_mem_bridgeWords hK s l⟩,
    separatedLukaWord_wordACount s l⟩

/-- The prefix-sum map on biconditioned bridge words. -/
def lukaPrefixFun {n K : ℕ} (w : LukaBridge n K) : Fin (n + 1) → ℤ :=
  fun k => (w.val.val.take k.val).sum

/-- The prefix sums of `separatedLukaBridge` are the separated positions. -/
theorem lukaPrefixFun_separatedLukaBridge {n K : ℕ} (hK : 1 ≤ K)
    (s : WeightedBridge.Bridge (n - K) (K - 1)) (l : BinaryBridge n K) :
    lukaPrefixFun (separatedLukaBridge hK s l) = separatedLukaPositions s l.1 := by
  funext k
  exact separatedLukaWord_prefix s l.1 k

/-- Prefix sums determine a length-`n` bridge word. -/
theorem lukaPrefixFun_injective {n K : ℕ} :
    Function.Injective (lukaPrefixFun (n := n) (K := K)) := by
  intro w w' h
  have hsum : ∀ k ≤ n, (w.val.val.take k).sum = (w'.val.val.take k).sum := by
    intro k hk
    exact congrFun h ⟨k, by omega⟩
  have hlen : w.val.val.length = w'.val.val.length := by
    rw [w.val.property.1, w'.val.property.1]
  have hlist : w.val.val = w'.val.val := by
    apply List.ext_getElem hlen
    intro i h1 h2
    have hsucc := hsum (i + 1) (by rw [w.val.property.1] at h1; omega)
    have hprev := hsum i (by rw [w.val.property.1] at h1; omega)
    rw [List.sum_take_succ _ _ h1, List.sum_take_succ _ _ h2] at hsucc
    omega
  apply Subtype.ext
  apply Subtype.ext
  exact hlist

/-- The PMF map of an injective map on a finite type cancels. -/
theorem pmf_map_injective_cancel {α β : Type*} [Fintype α] {f : α → β}
    (hf : Function.Injective f) {p q : PMF α} (h : p.map f = q.map f) : p = q := by
  classical
  ext x
  have hx := congrArg (fun μ : PMF β => μ (f x)) h
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype] at hx
  have hsum (p : PMF α) : (∑ y : α, if f x = f y then p y else 0) = p x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have : f x ≠ f y := fun hxy => hy (hf hxy).symm
      simp [this]
    · simp
  rw [hsum, hsum] at hx
  exact hx

/-- The shuffle law from Lemma 4.2, with the bridge word in the codomain. -/
theorem lukaBridgeLaw_eq_separated (θ : ℕ → ℝ≥0) (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (h : 0 < lukaBridgeTotal θ n K) :
    ∃ (hs : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1))
      (hl : 0 < WeightedBridge.normalizer binaryMaskWeights n K),
      (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
          (fun s => (binaryMaskLaw n K hl).map (fun l => separatedLukaBridge hK s l)) =
        lukaBridgeLaw θ n K h := by
  classical
  obtain ⟨hs, hl, hlaw⟩ := lemma_4_2_proof θ n K hK hKn h
  refine ⟨hs, hl, ?_⟩
  apply pmf_map_injective_cancel (f := lukaPrefixFun) lukaPrefixFun_injective
  rw [PMF.map_bind]
  have hinner : ∀ s : WeightedBridge.Bridge (n - K) (K - 1),
      ((binaryMaskLaw n K hl).map (fun l => separatedLukaBridge hK s l)).map lukaPrefixFun =
        (WeightedBridge.law binaryMaskWeights n K hl).map (separatedLukaPositions s) := by
    intro s
    rw [PMF.map_comp, ← binaryMaskLaw_map_val n K hl, PMF.map_comp]
    apply congrArg (fun F : BinaryBridge n K → Fin (n + 1) → ℤ => (binaryMaskLaw n K hl).map F)
    funext l
    exact lukaPrefixFun_separatedLukaBridge hK s l
  simp_rw [hinner]
  exact hlaw

/-- The word-level shuffle law from Lemma 4.2. -/
theorem lukaBridgeLaw_map_word_eq_separated (θ : ℕ → ℝ≥0) (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (h : 0 < lukaBridgeTotal θ n K) :
    ∃ (hs : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1))
      (hl : 0 < WeightedBridge.normalizer binaryMaskWeights n K),
      (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
          (fun s => (binaryMaskLaw n K hl).map
            (fun l : BinaryBridge n K => separatedLukaWord s l.1)) =
        (lukaBridgeLaw θ n K h).map (fun w : LukaBridge n K => w.val.val) := by
  obtain ⟨hs, hl, hlaw⟩ := lukaBridgeLaw_eq_separated θ n K hK hKn h
  refine ⟨hs, hl, ?_⟩
  calc
    (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
        (fun s => (binaryMaskLaw n K hl).map (fun l : BinaryBridge n K => separatedLukaWord s l.1))
        = (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
            (fun s => ((binaryMaskLaw n K hl).map
              (fun l => separatedLukaBridge hK s l)).map (fun w : LukaBridge n K => w.val.val)) := by
          apply congrArg (fun G =>
            (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind G)
          funext s
          rw [PMF.map_comp]
          rfl
    _ = ((WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
            (fun s => (binaryMaskLaw n K hl).map (fun l => separatedLukaBridge hK s l))).map
              (fun w : LukaBridge n K => w.val.val) := (PMF.map_bind _ _ _).symm
    _ = (lukaBridgeLaw θ n K h).map (fun w : LukaBridge n K => w.val.val) := by rw [hlaw]

end LukaSmall

end BiconditionedTreesMaps
