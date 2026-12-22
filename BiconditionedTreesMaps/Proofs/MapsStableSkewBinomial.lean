module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! A central binomial ratio bound for local bridge estimates. -/

public section

set_option autoImplicit false

namespace BiconditionedTreesMaps.MapsStable

/-- A binomial coefficient at distance (h) below the center of the odd row
(2k+1) is at least the central coefficient times
(exp(-4h(h+1)/k)), provided (2hle k). -/
theorem exp_mul_choose_le_choose_sub (k h : ℕ) (hk : 0 < k) (hh : 2 * h ≤ k) :
    Real.exp (-(4 * (h : ℝ) * ((h : ℝ) + 1) / k)) * ((2 * k + 1).choose k : ℝ) ≤
      ((2 * k + 1).choose (k - h) : ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    let n := 2 * k + 1
    let j := k - (h + 1)
    have hj : j + 1 = k - h := by dsimp [j]; omega
    have hnj : n - j = k + h + 2 := by dsimp [n, j]; omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hhR : 2 * ((h : ℝ) + 1) ≤ k := by exact_mod_cast hh
    have hkh : (0 : ℝ) < (k : ℝ) - h := by linarith
    have hs : (0 : ℝ) < (k : ℝ) + h + 2 := by positivity
    have hrec : (n.choose (k - h) : ℝ) * ((k : ℝ) - h) =
        (n.choose j : ℝ) * ((k : ℝ) + h + 2) := by
      have hc := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq n j)
      simp only [Nat.cast_mul, hj, hnj, Nat.cast_sub (show h ≤ k by omega),
        Nat.cast_add, Nat.cast_ofNat] at hc
      exact hc
    let s : ℝ := ((k : ℝ) - h) / (k + h + 2)
    have hspos : 0 < s := div_pos hkh hs
    have hexp : Real.exp (-(8 * ((h : ℝ) + 1) / k)) ≤ s := by
      rw [← Real.exp_log hspos, Real.exp_le_exp]
      have hlog := Real.one_sub_inv_le_log_of_pos hspos
      have hform : 1 - s⁻¹ = -(2 * ((h : ℝ) + 1) / (k - h)) := by
        dsimp [s]
        rw [inv_div]
        field_simp [hkh.ne']
        ring
      have hlow : -(8 * ((h : ℝ) + 1) / k) ≤ 1 - s⁻¹ := by
        rw [hform, neg_le_neg_iff]
        apply (div_le_div_iff₀ hkh hkR).mpr
        have hprod := mul_nonneg (show (0 : ℝ) ≤ (h : ℝ) + 1 by positivity)
          (show (0 : ℝ) ≤ (k : ℝ) - 2 * h by linarith)
        nlinarith
      exact hlow.trans hlog
    have hcoeff : (n.choose (k - h) : ℝ) * s = n.choose j := by
      dsimp [s]
      rw [← mul_div_assoc, hrec, mul_div_cancel_right₀ _ hs.ne']
    have hprev := ih (by omega)
    rw [Nat.cast_succ]
    calc
      _ = (Real.exp (-(4 * (h : ℝ) * ((h : ℝ) + 1) / k)) *
          (n.choose k : ℝ)) * Real.exp (-(8 * ((h : ℝ) + 1) / k)) := by
        have harg : -(4 * ((h : ℝ) + 1) * ((h : ℝ) + 1 + 1) / k) =
            -(4 * (h : ℝ) * ((h : ℝ) + 1) / k) + -(8 * ((h : ℝ) + 1) / k) := by
          ring
        change Real.exp (-(4 * ((h : ℝ) + 1) * ((h : ℝ) + 1 + 1) / k)) *
          (n.choose k : ℝ) = _
        rw [harg, Real.exp_add]
        ac_rfl
      _ ≤ (n.choose (k - h) : ℝ) * s :=
        mul_le_mul hprev hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = _ := hcoeff

end BiconditionedTreesMaps.MapsStable
