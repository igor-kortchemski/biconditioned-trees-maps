module

public import BiconditionedTreesMaps.Proofs.LukaSmallShuffle

/-! The path decomposition of a separated Łukasiewicz bridge. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Skorokhod BGW.Probability BGW.Probability.BridgeConvergence
open scoped BigOperators

namespace BiconditionedTreesMaps.LukaSmall

theorem position_eq_sum_extendIncrements {m x : ℕ} (a : WeightedBridge.Bridge m x)
    (j : Fin (m + 1)) :
    WeightedBridge.position a j = ∑ i ∈ Finset.range j.val, extendIncrements a.val i := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [WeightedBridge.position_succ, ih, Fin.val_succ, Finset.sum_range_succ]
    simp [extendIncrements, j.isLt]

theorem movingWalkPath_bridge_apply {m x : ℕ} (a : WeightedBridge.Bridge m x) (B : ℝ)
    (t : unitInterval) (j : Fin (m + 1)) (hj : j.val = ⌊(m : ℝ) * (t : ℝ)⌋₊) :
    movingWalkPath x B m (extendIncrements a.val) t =
      ((WeightedBridge.position a j : ℝ) - (x : ℝ) * t) / B := by
  simp only [movingWalkPath, driftPath, linearPath, realStepPath_apply,
    RealWalk.partialSum, ofContinuous, coe_mk, ContinuousMap.coe_mk]
  rw [position_eq_sum_extendIncrements, hj, Nat.cast_sum, sub_div, div_mul_eq_mul_div]

theorem movingWalkPath_bridge_injective {m x : ℕ} {B : ℝ} (hB : B ≠ 0) :
    Function.Injective (fun a : WeightedBridge.Bridge m x =>
      movingWalkPath x B m (extendIncrements a.val)) := by
  intro a b hab
  by_cases hm : m = 0
  · subst m
    exact Subtype.ext (funext fun i => i.elim0)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hpos (j : Fin (m + 1)) : WeightedBridge.position a j = WeightedBridge.position b j := by
    let t : unitInterval :=
      ⟨(j.val : ℝ) / m, ⟨by positivity, (div_le_one hm').2 (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩⟩
    have hj : j.val = ⌊(m : ℝ) * (t : ℝ)⌋₊ := by
      change j.val = ⌊(m : ℝ) * ((j.val : ℝ) / m)⌋₊
      rw [mul_div_cancel₀ _ hm'.ne', Nat.floor_natCast]
    have he := congrArg (fun p : D 1 ℝ => p t) hab
    rw [movingWalkPath_bridge_apply a B t j hj, movingWalkPath_bridge_apply b B t j hj] at he
    exact_mod_cast sub_left_inj.mp ((div_left_inj' hB).mp he)
  apply Subtype.ext
  funext j
  have he := hpos j.succ
  rw [WeightedBridge.position_succ, WeightedBridge.position_succ, hpos j.castSucc] at he
  exact Nat.add_left_cancel he

/-- The mask leaves at most the length of the nonnegative bridge in any prefix. -/
theorem unmaskedPrefix_le {m K : ℕ} (l : BinaryBridge m K) (j : Fin (m + 1)) :
    j.val - WeightedBridge.position l.1 j ≤ m - K := by
  have hmono : Monotone (fun k : Fin (m + 1) => k.val - WeightedBridge.position l.1 k) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    rw [WeightedBridge.position_succ, Fin.val_succ, Fin.val_castSucc]
    have h := l.2 k
    omega
  simpa using hmono (Fin.le_last j)

/-- Number of sampled mask coordinates at time t. -/
noncomputable def maskGridIndex (m : ℕ) (t : unitInterval) : Fin (m + 1) :=
  ⟨⌊(m : ℝ) * (t : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg m)))⟩

/-- Elapsed time in the nonnegative bridge at the mask grid point. -/
noncomputable def maskClock {m K : ℕ} (l : BinaryBridge m K) (t : unitInterval) : unitInterval :=
  let j := maskGridIndex m t
  ⟨((j.val - WeightedBridge.position l.1 j : ℕ) : ℝ) / (m - K : ℕ),
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast unmaskedPrefix_le l j) (by positivity)⟩⟩

theorem maskClock_dist_le {m K : ℕ} (hmK : K < m) (l : BinaryBridge m K) (t : unitInterval) :
    dist (maskClock l t) t ≤ ((K : ℝ) + 1) / (m - K : ℕ) := by
  let j := maskGridIndex m t
  let q := maskClock l t
  have hd : (0 : ℝ) < (m - K : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmK)
  have hL : WeightedBridge.position l.1 j ≤ K := by
    simpa using WeightedBridge.position_monotone l.1 (Fin.le_last j)
  have hf : |(j.val : ℝ) - (m : ℝ) * (t : ℝ)| ≤ 1 :=
    Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
  have hq : (q : ℝ) * (m - K : ℕ) = j.val - (WeightedBridge.position l.1 j : ℝ) := by
    dsimp only [q, maskClock, j]
    rw [div_mul_cancel₀ _ hd.ne', Nat.cast_sub (position_le_val l j)]
  have heq : ((q : ℝ) - t) * (m - K : ℕ) =
      ((j.val : ℝ) - m * (t : ℝ)) + ((K : ℝ) * t - WeightedBridge.position l.1 j) := by
    rw [sub_mul, hq, Nat.cast_sub hmK.le]
    ring
  change |(q : ℝ) - t| ≤ _
  rw [le_div_iff₀ hd, ← abs_of_pos hd, ← abs_mul, heq]
  have hbound : |(K : ℝ) * (t : ℝ) - (WeightedBridge.position l.1 j : ℝ)| ≤ K := by
    have hl : (WeightedBridge.position l.1 j : ℝ) ≤ K := by exact_mod_cast hL
    have hkt : (K : ℝ) * (t : ℝ) ≤ K := by
      simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg K)
    have hkt0 : 0 ≤ (K : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg _) t.2.1
    have hl0 : (0 : ℝ) ≤ WeightedBridge.position l.1 j := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (abs_add_le _ _).trans (by linarith)

/-- Exact composition of the two centered bridge paths and the grid correction. -/
theorem stepPath_separatedLukaWord {m K : ℕ} (hK : 1 ≤ K) (hmK : K < m)
    (s : WeightedBridge.Bridge (m - K) (K - 1)) (l : BinaryBridge m K)
    (B S L : ℝ) (hS : S ≠ 0) (hL : L ≠ 0) (t : unitInterval) :
    let j := maskGridIndex m t
    let q := maskClock l t
    stepPath (separatedLukaWord s l.1) B t =
      S / B * movingWalkPath (K - 1) S (m - K) (extendIncrements s.val) q -
      (L / B * ((m : ℝ) / (m - K : ℕ))) * movingWalkPath K L m (extendIncrements l.1.val) t +
      ((K : ℝ) / (m - K : ℕ) * ((j.val : ℝ) - m * (t : ℝ)) - q) / B := by
  dsimp only
  let j := maskGridIndex m t
  let q := maskClock l t
  let r : Fin (m - K + 1) :=
    ⟨j.val - WeightedBridge.position l.1 j, Nat.lt_succ_of_le (unmaskedPrefix_le l j)⟩
  have hd : (0 : ℝ) < (m - K : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmK)
  have hq : (q : ℝ) * (m - K : ℕ) = r.val := by
    change ((r.val : ℝ) / (m - K : ℕ)) * (m - K : ℕ) = r.val
    exact div_mul_cancel₀ _ hd.ne'
  have hgrid : r.val = ⌊((m - K : ℕ) : ℝ) * (q : ℝ)⌋₊ := by
    rw [mul_comm, hq, Nat.floor_natCast]
  change ((List.take ⌊((separatedLukaWord s l.1).length : ℝ) * (t : ℝ)⌋₊
      (separatedLukaWord s l.1)).sum : ℝ) / B = _
  rw [show (separatedLukaWord s l.1).length = m by simp [separatedLukaWord],
    ← show j.val = ⌊(m : ℝ) * (t : ℝ)⌋₊ from rfl, separatedLukaWord_prefix,
    movingWalkPath_bridge_apply s S q r hgrid, movingWalkPath_bridge_apply l.1 L t j rfl]
  change (((WeightedBridge.position s r : ℤ) - (WeightedBridge.position l.1 j : ℤ) : ℤ) : ℝ) / B = _
  push_cast
  have hrl : (r.val : ℝ) = j.val - (WeightedBridge.position l.1 j : ℝ) :=
    Nat.cast_sub (position_le_val l j)
  rw [Nat.cast_sub (Nat.le_of_lt hmK)] at hd hq ⊢
  rw [Nat.cast_sub hK, Nat.cast_one]
  by_cases hB : B = 0
  · simp [hB]
  · field_simp [hd.ne', hS, hL, hB]
    linear_combination (K : ℝ) * (hq + hrl)

end BiconditionedTreesMaps.LukaSmall
