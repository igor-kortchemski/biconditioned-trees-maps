module

public import BiconditionedTreesMaps.Proofs.LukaBulkMoments
public import BiconditionedTreesMaps.Proofs.LukaSmallTimeChange

/-! Paths and square sums under affine support compression. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaBulk

open LukaSmall

namespace LatticeCompression

variable {w : ℕ → ℝ≥0} (c : LatticeCompression w)

@[simp] theorem position_expandBridge {N y : ℕ} (a : WeightedBridge.Bridge N y)
    (j : Fin (N + 1)) :
    WeightedBridge.position (c.expandBridge a) j = j.val * c.i + c.h * WeightedBridge.position a j := by
  induction j using Fin.induction with
  | zero => simp [WeightedBridge.position]
  | succ j ih =>
    rw [WeightedBridge.position_succ, WeightedBridge.position_succ, ih, Fin.val_succ,
      Fin.val_castSucc, expandBridge_val]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

/-- Centered moving paths agree up to the bounded affine grid error. -/
theorem movingWalkPath_expandBridge_apply {N y : ℕ} (a : WeightedBridge.Bridge N y) (S : ℝ)
    (t : unitInterval) :
    movingWalkPath (N * c.i + c.h * y) (c.h * S) N (extendIncrements (c.expandBridge a).val) t =
      movingWalkPath y S N (extendIncrements a.val) t +
        (c.i : ℝ) * (((maskGridIndex N t).val : ℝ) - (N : ℝ) * (t : ℝ)) / (c.h * S) := by
  let j := maskGridIndex N t
  rw [movingWalkPath_bridge_apply (c.expandBridge a) (c.h * S) t j rfl,
    movingWalkPath_bridge_apply a S t j rfl, position_expandBridge]
  by_cases hS : S = 0
  · simp [hS]
  · have hh : (c.h : ℝ) ≠ 0 := by exact_mod_cast c.hh.ne'
    push_cast
    field_simp [hh, hS]
    ring

/-- The affine square-sum identity for expanded bridges. -/
theorem bridgeSquares_expandBridge {N y : ℕ} (a : WeightedBridge.Bridge N y) :
    bridgeSquares (c.expandBridge a) = -(N : ℝ) * (c.i : ℝ) ^ 2 +
      2 * c.i * ((N * c.i + c.h * y : ℕ) : ℝ) + (c.h : ℝ) ^ 2 * bridgeSquares a := by
  unfold bridgeSquares
  calc
    (∑ j : Fin N, (((c.expandBridge a).val j : ℕ) : ℝ) ^ 2) =
        ∑ j : Fin N, ((c.i : ℝ) ^ 2 + (2 * c.i * c.h * (a.val j : ℝ) +
          (c.h : ℝ) ^ 2 * (a.val j : ℝ) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [expandBridge_val, Nat.cast_add, Nat.cast_mul]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum : (∑ x : Fin N, (a.val x : ℝ)) = (y : ℝ) := by exact_mod_cast a.property
      rw [← Finset.mul_sum, hsum]
      push_cast
      ring

end LatticeCompression

end BiconditionedTreesMaps.LukaBulk
