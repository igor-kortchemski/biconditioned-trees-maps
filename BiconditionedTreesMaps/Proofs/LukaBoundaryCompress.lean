module

public import BiconditionedTreesMaps.Proofs.LukaSmallTimeChange

/-! Finite lattice compression for weighted bridges. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability BGW.Probability.WeightedBridge BGW.Probability.BridgeConvergence
open BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps

namespace LukaBoundaryCompress

private lemma card_fin_lt' {n : ℕ} (k : Fin (n + 1)) :
    (Finset.univ.filter (fun i : Fin n => i.val < k.val)).card = k.val := by
  have h := Finset.card_bij
    (s := Finset.univ.filter (fun i : Fin n => i.val < k.val))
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

/-- Compress weights supported in the congruence class `i + d ℕ`. -/
def compressWeights (w : ℕ → ℝ≥0) (i d : ℕ) : ℕ → ℝ≥0 := fun j => w (i + d * j)

/-- Expand a bridge by the affine map `j ↦ i + d * j`. -/
def expandBridge {n y : ℕ} (b : WeightedBridge.Bridge n y) (i d : ℕ) :
    WeightedBridge.Bridge n (i * n + d * y) :=
  ⟨fun j => i + d * b.val j, by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum, b.property]
    ring⟩

/-- Compress a bridge whose increments all lie in `i + d ℕ`. -/
def compressBridge {n x : ℕ} (a : WeightedBridge.Bridge n x) (i d : ℕ)
    (h : ∀ j : Fin n, ∃ j' : ℕ, a.val j = i + d * j') (hd : 0 < d) :
    WeightedBridge.Bridge n ((x - i * n) / d) :=
  ⟨fun j => (a.val j - i) / d, by
    have hx : x = i * n + d * ∑ j : Fin n, (a.val j - i) / d := by
      refine a.property.symm.trans ?_
      calc
        ∑ j : Fin n, a.val j = ∑ j : Fin n, (i + d * ((a.val j - i) / d)) := by
          apply Finset.sum_congr rfl
          intro j _
          obtain ⟨j', hj'⟩ := h j
          rw [hj']
          congr 1
          rw [Nat.add_sub_cancel_left, Nat.mul_div_right j' hd]
        _ = i * n + d * ∑ j : Fin n, (a.val j - i) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, ← Finset.mul_sum]
          ring
    have hsub : x - i * n = d * ∑ j : Fin n, (a.val j - i) / d := by omega
    rw [hsub, Nat.mul_div_right _ hd]⟩

/-- Expanding a compressed bridge recovers the original increment function. -/
theorem expandBridge_compressBridge_val {n x : ℕ} (a : WeightedBridge.Bridge n x) (i d : ℕ)
    (h : ∀ j : Fin n, ∃ j' : ℕ, a.val j = i + d * j') (hd : 0 < d) :
    (expandBridge (compressBridge a i d h hd) i d).val = a.val := by
  funext j
  change i + d * ((a.val j - i) / d) = a.val j
  obtain ⟨j', hj'⟩ := h j
  rw [hj']
  simp only [Nat.add_sub_cancel_left]
  rw [Nat.mul_div_right j' hd]

/-- Compressing the expansion of a bridge recovers its increment function. -/
theorem compressBridge_expandBridge_val {n y : ℕ} (b : WeightedBridge.Bridge n y) (i d : ℕ)
    (hd : 0 < d) :
    (compressBridge (expandBridge b i d) i d
        (fun j => ⟨b.val j, by
          change i + d * b.val j = i + d * b.val j
          rfl⟩) hd).val = b.val := by
  funext j
  change (i + d * b.val j - i) / d = b.val j
  rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ hd]

/-- Compression preserves the bridge weight after replacing `w` by `compressWeights w i d`. -/
theorem weight_eq_compressWeights {w : ℕ → ℝ≥0} {n x i d : ℕ}
    (a : WeightedBridge.Bridge n x) (h : ∀ j : Fin n, ∃ j' : ℕ, a.val j = i + d * j')
    (hd : 0 < d) :
    WeightedBridge.weight w a =
      WeightedBridge.weight (compressWeights w i d) (compressBridge a i d h hd) := by
  unfold WeightedBridge.weight compressWeights
  apply Finset.prod_congr rfl
  intro j _
  obtain ⟨j', hj'⟩ := h j
  have hidx : (compressBridge a i d h hd).val j = j' := by
    change (a.val j - i) / d = j'
    rw [hj', Nat.add_sub_cancel_left, Nat.mul_div_right _ hd]
  rw [hidx, hj']

/-- The centered path of an expanded bridge is the compressed path plus a vanishing floor
correction. -/
theorem movingWalkPath_expandBridge {n y : ℕ} (b : WeightedBridge.Bridge n y) (i d : ℕ)
    (S : ℝ) (hS : S ≠ 0) (hd : (d : ℝ) ≠ 0) (t : unitInterval) :
    let a := expandBridge b i d
    movingWalkPath (i * n + d * y) ((d : ℝ) * S) n (extendIncrements a.val) t =
      movingWalkPath y S n (extendIncrements b.val) t +
        (i : ℝ) * ((((LukaSmall.maskGridIndex n t).val : ℕ) : ℝ) - (n : ℝ) * (t : ℝ)) /
          ((d : ℝ) * S) := by
  intro a
  let k := LukaSmall.maskGridIndex n t
  have hk : k.val = ⌊(n : ℝ) * (t : ℝ)⌋₊ := rfl
  rw [LukaSmall.movingWalkPath_bridge_apply a ((d : ℝ) * S) t k hk,
    LukaSmall.movingWalkPath_bridge_apply b S t k hk]
  have hpos : (WeightedBridge.position a k : ℤ) =
      (i : ℤ) * (k.val : ℤ) + (d : ℤ) * (WeightedBridge.position b k : ℤ) := by
    unfold WeightedBridge.position
    push_cast
    let s : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k.val)
    have hs : (∑ j ∈ s, (a.val j : ℤ)) =
        ∑ j ∈ s, ((i : ℤ) + (d : ℤ) * (b.val j : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j _
      change ((i + d * b.val j : ℕ) : ℤ) = (i : ℤ) + (d : ℤ) * (b.val j : ℤ)
      push_cast
      ring
    rw [hs, Finset.sum_add_distrib, Finset.sum_const, card_fin_lt' k, nsmul_eq_mul]
    have hsum : (∑ j ∈ s, (d : ℤ) * (b.val j : ℤ)) =
        (d : ℤ) * (∑ j ∈ s, (b.val j : ℤ)) := by rw [Finset.mul_sum]
    rw [hsum]
    ring
  have hpos' : (WeightedBridge.position a k : ℝ) =
      (i : ℝ) * (k.val : ℝ) + (d : ℝ) * (WeightedBridge.position b k : ℝ) := by
    exact_mod_cast hpos
  rw [hpos']
  have htarget : ((i * n + d * y : ℕ) : ℝ) = (i : ℝ) * (n : ℝ) + (d : ℝ) * (y : ℝ) := by
    push_cast
    ring
  rw [htarget]
  field_simp [hS, hd]
  ring

end LukaBoundaryCompress

end BiconditionedTreesMaps
