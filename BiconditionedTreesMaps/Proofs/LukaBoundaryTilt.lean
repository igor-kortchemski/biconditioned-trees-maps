module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Stability of the inverse tilt under asymptotically equivalent deficits. -/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace BiconditionedTreesMaps.LukaBoundary

/-- An increasing deficit with positive regular-variation index has asymptotically
equivalent inverse scales whenever the deficits are asymptotically equivalent. -/
theorem tendsto_tilt_ratio_of_deficit_ratio {f : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf : MonotoneOn f (Ioo 0 1)) {u v : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0))
    (hpos : ∀ᶠ j in atTop, 0 < u j ∧ v j ∈ Ioo 0 1 ∧ 0 < f (u j))
    (hregular : ∀ c : ℝ, 0 < c →
      Tendsto (fun j => f (c * u j) / f (u j)) atTop (𝓝 (c ^ β)))
    (hclose : Tendsto (fun j => f (v j) / f (u j)) atTop (𝓝 1)) :
    Tendsto (fun j => v j / u j) atTop (𝓝 1) := by
  have hscale {c : ℝ} (hc : 0 < c) : ∀ᶠ j in atTop, c * u j ∈ Ioo 0 1 := by
    have hc0 : Tendsto (fun j => c * u j) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul c
    filter_upwards [hpos, hc0.eventually (Iio_mem_nhds zero_lt_one)] with j hj hj1
    exact ⟨mul_pos hc hj.1, hj1⟩
  apply tendsto_order.mpr
  constructor
  · intro c hc
    by_cases hc0 : 0 < c
    · have hp := Real.rpow_lt_one hc0.le hc hβ
      obtain ⟨b, hb, hb'⟩ := exists_between hp
      filter_upwards [hpos, hscale hc0, (hregular c hc0).eventually (Iio_mem_nhds hb),
        hclose.eventually (Ioi_mem_nhds hb')] with j hj hjc hjb hjb'
      rw [lt_div_iff₀ hj.1]
      by_contra! hle
      exact (not_lt_of_ge (div_le_div_of_nonneg_right (hf hj.2.1 hjc hle) hj.2.2.le))
        (lt_trans hjb hjb')
    · filter_upwards [hpos] with j hj
      exact (not_lt.mp hc0).trans_lt (div_pos hj.2.1.1 hj.1)
  · intro c hc
    have hc0 : 0 < c := zero_lt_one.trans hc
    have hp := Real.one_lt_rpow hc hβ
    obtain ⟨b, hb, hb'⟩ := exists_between hp
    filter_upwards [hpos, hscale hc0, (hregular c hc0).eventually (Ioi_mem_nhds hb'),
      hclose.eventually (Iio_mem_nhds hb)] with j hj hjc hjb hjb'
    rw [div_lt_iff₀ hj.1]
    by_contra! hle
    exact (not_lt_of_ge (div_le_div_of_nonneg_right (hf hjc hj.2.1 hle) hj.2.2.le))
      (lt_trans hjb' hjb)

/-- The nonnegative component occupies a limiting fraction `d` of the row in
the sublinear regime. -/
theorem tendsto_nonnegativeLength_fraction {p : PMF ℕ} {n K : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hKn : ∀ j, K j ≤ n j)
    (hsub : Tendsto (fun j => lukaLeafDeviation p (n j) (K j) / n j) atTop (𝓝 0)) :
    Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 (lukaComplement p)) := by
  have hl := (tendsto_const_nhds (x := lukaComplement p)).sub hsub
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with j hj
  rw [Nat.cast_sub (hKn j)]
  have hj' : (0 : ℝ) < n j := Nat.cast_pos.mpr hj
  unfold lukaLeafDeviation lukaComplement
  field_simp [hj'.ne']
  ring

/-- The mean deficits from matching the endpoints `K` and `K - 1` are equivalent
when the bridge endpoint deviation tends to minus infinity. -/
theorem tendsto_leafMatched_deficit_ratio {μ : ℝ} {n K : ℕ → ℕ}
    (hK : ∀ j, 1 ≤ K j) (hKn : ∀ᶠ j in atTop, K j < n j)
    (hdev : Tendsto (fun j => ((K j - 1 : ℕ) : ℝ) - (n j - K j : ℕ) * μ) atTop atBot) :
    Tendsto (fun j => (μ - (K j : ℝ) / (n j - K j : ℕ)) /
      (μ - ((K j - 1 : ℕ) : ℝ) / (n j - K j : ℕ))) atTop (𝓝 1) := by
  let Δ (j : ℕ) : ℝ := ((K j - 1 : ℕ) : ℝ) - (n j - K j : ℕ) * μ
  have ht : Tendsto (fun j => (Δ j)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_inv_atBot_zero (𝕜 := ℝ)).comp hdev
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add ht
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hKn, hdev.eventually_lt_atBot 0] with j hj hd
  have hN : (0 : ℝ) < (n j - K j : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj)
  have heq : μ - ((K j - 1 : ℕ) : ℝ) / (n j - K j : ℕ) =
      -(((K j - 1 : ℕ) : ℝ) - (n j - K j : ℕ) * μ) / (n j - K j : ℕ) := by
    field_simp [hN.ne']
    ring
  dsimp only [Δ]
  rw [heq]
  field_simp [hN.ne', hd.ne]
  rw [Nat.cast_sub (hK j), Nat.cast_one]
  ring

end BiconditionedTreesMaps.LukaBoundary
