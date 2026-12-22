module

public import BiconditionedTreesMaps.Proofs.LukaBulkRates

/-! Spatial scales for the separated bulk Łukasiewicz paths. -/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace BiconditionedTreesMaps.LukaBulk

/-- Coefficients and vanishing errors for the bulk separated shuffle. -/
theorem bulkSeparatedScaleLimits (n K : ℕ → ℕ) (τ V : ℝ)
    (hn : Tendsto n atTop atTop) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ))
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (hNratio : Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 (1 - τ)))
    (hKN : Tendsto (fun j => (K j : ℝ) / (n j - K j : ℕ)) atTop (𝓝 (τ / (1 - τ))))
    (_hNinv : Tendsto (fun j => ((n j - K j : ℕ) : ℝ)⁻¹) atTop (𝓝 0))
    (hV : 0 < V) :
    let N := fun j => n j - K j
    let γ := τ / (1 - τ)
    let R := V / (1 + γ) + γ
    let B := fun j => Real.sqrt ((n j : ℝ) * R)
    let S := fun j => Real.sqrt ((N j : ℝ) * V)
    let L := fun j => Real.sqrt ((n j : ℝ) * (τ * (1 - τ)))
    let a := Real.sqrt ((1 - τ) * V / R)
    let d := Real.sqrt (γ / R)
    a ^ 2 + d ^ 2 = 1 ∧
      Tendsto (fun j => S j / B j) atTop (𝓝 a) ∧
      Tendsto (fun j => L j / B j * ((n j : ℝ) / (N j : ℕ))) atTop (𝓝 d) ∧
      Tendsto (fun j => L j / (N j : ℕ)) atTop (𝓝 0) ∧
      Tendsto (fun j => ((K j : ℝ) / (N j : ℕ) + 1) / |B j|) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, 0 < B j) ∧ (∀ᶠ j in atTop, 0 < S j) ∧ (∀ᶠ j in atTop, 0 < L j) := by
  dsimp only
  let N := fun j => n j - K j
  let γ := τ / (1 - τ)
  let R := V / (1 + γ) + γ
  let B := fun j => Real.sqrt ((n j : ℝ) * R)
  let S := fun j => Real.sqrt ((N j : ℝ) * V)
  let L := fun j => Real.sqrt ((n j : ℝ) * (τ * (1 - τ)))
  let a := Real.sqrt ((1 - τ) * V / R)
  let d := Real.sqrt (γ / R)
  have hγ : 0 < γ := div_pos hτ0 (sub_pos.mpr hτ1)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hrel : 1 + γ = (1 - τ)⁻¹ := by
    dsimp only [γ]
    field_simp [sub_ne_zero.mpr hτ1.ne']
    ring
  have hsum : (1 - τ) * V + γ = R := by
    dsimp only [R]
    rw [hrel, div_eq_mul_inv, inv_inv]
    ring
  have had : a ^ 2 + d ^ 2 = 1 := by
    dsimp only [a, d]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div, hsum,
      div_self hR.ne']
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hnpos : ∀ᶠ j in atTop, 0 < n j := hn.eventually_gt_atTop 0
  have hquot : Tendsto (fun j => ((N j : ℝ) * V) / ((n j : ℝ) * R)) atTop
      (𝓝 ((1 - τ) * V / R)) := by
    convert (hNratio.mul_const V).div_const R using 1
    · funext j
      dsimp only [N]
      ring
  have hA : Tendsto (fun j => S j / B j) atTop (𝓝 a) := by
    refine hquot.sqrt.congr fun j => ?_
    dsimp only [S, B, a]
    rw [Real.sqrt_div (by positivity)]
  have hLratio : Tendsto (fun j => L j / B j) atTop
      (𝓝 (Real.sqrt (τ * (1 - τ) / R))) := by
    have hq : Tendsto (fun j => ((n j : ℝ) * (τ * (1 - τ))) / ((n j : ℝ) * R)) atTop
        (𝓝 (τ * (1 - τ) / R)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hnpos] with j hj
      field_simp [show (n j : ℝ) ≠ 0 by exact_mod_cast hj.ne', hR.ne']
    refine hq.sqrt.congr fun j => ?_
    dsimp only [L, B]
    rw [Real.sqrt_div (by positivity)]
  have hnN : Tendsto (fun j => (n j : ℝ) / (N j : ℕ)) atTop (𝓝 (1 - τ)⁻¹) := by
    convert hNratio.inv₀ (sub_ne_zero.mpr hτ1.ne') using 1
    · funext j
      exact (inv_div _ _).symm
  have hid : Real.sqrt (τ * (1 - τ) / R) * (1 - τ)⁻¹ = d := by
    have hs : τ * (1 - τ) / R / (1 - τ) ^ 2 = γ / R := by
      dsimp only [γ]
      field_simp [hR.ne', sub_ne_zero.mpr hτ1.ne']
    dsimp only [d]
    calc
      Real.sqrt (τ * (1 - τ) / R) * (1 - τ)⁻¹ =
          Real.sqrt (τ * (1 - τ) / R) / Real.sqrt ((1 - τ) ^ 2) := by
        rw [← div_eq_mul_inv, Real.sqrt_sq (sub_pos.mpr hτ1).le]
      _ = Real.sqrt (τ * (1 - τ) / R / (1 - τ) ^ 2) := (Real.sqrt_div (x := τ * (1 - τ) / R) (by positivity) ((1 - τ) ^ 2)).symm
      _ = d := by rw [hs]
  have hD : Tendsto (fun j => L j / B j * ((n j : ℝ) / (N j : ℕ))) atTop (𝓝 d) := by
    convert hLratio.mul hnN using 1
    exact congrArg (fun r : ℝ => 𝓝 r) hid.symm
  have hsqrtInv : Tendsto (fun j => (Real.sqrt (n j : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hnR).inv_tendsto_atTop
  have hsmall : Tendsto (fun j => Real.sqrt (n j : ℝ) / (N j : ℕ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun j => (Real.sqrt (n j : ℝ))⁻¹ * ((n j : ℝ) / (N j : ℕ))) atTop
        (𝓝 (0 * (1 - τ)⁻¹)) := hsqrtInv.mul hnN
    simp only [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hnpos, hN.eventually_gt_atTop 0] with j hj hNj
    have hnR0 : (0 : ℝ) < n j := by exact_mod_cast hj
    have hNR0 : (0 : ℝ) < N j := by exact_mod_cast hNj
    field_simp [hnR0.ne', hNR0.ne']
    rw [Real.sq_sqrt hnR0.le]
  have hBN : Tendsto (fun j => B j / (N j : ℕ)) atTop (𝓝 0) := by
    have hh := hsmall.const_mul (Real.sqrt R)
    simp only [mul_zero] at hh
    refine hh.congr fun j => ?_
    dsimp only [B]
    rw [show (n j : ℝ) * R = R * n j by ring, Real.sqrt_mul (by positivity), mul_div_assoc]
  have hclock : Tendsto (fun j => L j / (N j : ℕ)) atTop (𝓝 0) := by
    have hh := hLratio.mul hBN
    simp only [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hnpos, hN.eventually_gt_atTop 0] with j hBj hNj
    have hB0 : B j ≠ 0 := by
      dsimp only [B]
      exact (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hBj) hR)).ne'
    have hN0 : (N j : ℝ) ≠ 0 := by exact_mod_cast hNj.ne'
    field_simp [hB0, hN0]
  have hBtop : Tendsto B atTop atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    exact hnR.atTop_mul_const hR
  have herror : Tendsto (fun j => ((K j : ℝ) / (N j : ℕ) + 1) / |B j|) atTop (𝓝 0) := by
    have hh := (hKN.add_const 1).mul hBtop.inv_tendsto_atTop
    simp only [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hBtop.eventually_ge_atTop 1] with j hj
    have hBpos : 0 < B j := by linarith
    rw [abs_of_pos hBpos]
    dsimp only [N]
    exact (div_eq_mul_inv _ _).symm
  have hB : ∀ᶠ j in atTop, 0 < B j := by
    filter_upwards [hnpos] with j hj
    dsimp only [B]
    exact Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hj) hR)
  have hS : ∀ᶠ j in atTop, 0 < S j := by
    filter_upwards [hN.eventually_gt_atTop 0] with j hj
    dsimp only [S]
    exact Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hj) hV)
  have hL : ∀ᶠ j in atTop, 0 < L j := by
    filter_upwards [hnpos] with j hj
    dsimp only [L]
    exact Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hj)
      (mul_pos hτ0 (sub_pos.mpr hτ1)))
  exact ⟨had, hA, hD, hclock, herror, hB, hS, hL⟩

end BiconditionedTreesMaps.LukaBulk
