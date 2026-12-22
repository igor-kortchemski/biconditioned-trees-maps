module

public import BiconditionedTreesMaps.Proofs.LukaBulkRange

/-! Deterministic asymptotics of arbitrary compatible bulk rows. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence
open Filter
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

/-- Length, endpoint, and mask asymptotics in the bulk leaf regime. -/
theorem bulkRowRates (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (τ : ℝ) (hn : Tendsto n atTop atTop) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    Tendsto (fun j => n j - K j) atTop atTop ∧
      Tendsto K atTop atTop ∧
      Tendsto (fun j => ((K j - 1 : ℕ) : ℝ) / (max (n j - K j) 1 : ℕ)) atTop
        (𝓝 (τ / (1 - τ))) ∧
      Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 (1 - τ)) ∧
      Tendsto (fun j => (K j : ℝ) / (n j - K j : ℕ)) atTop (𝓝 (τ / (1 - τ))) ∧
      Tendsto (fun j => ((n j - K j : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
  let N := fun j => n j - K j
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hnpos : ∀ᶠ j in atTop, 0 < n j := hn.eventually_gt_atTop 0
  have hNratio : Tendsto (fun j => (N j : ℝ) / n j) atTop (𝓝 (1 - τ)) := by
    refine (tendsto_const_nhds.sub hK).congr' ?_
    filter_upwards [hnpos] with j hj
    rw [Nat.cast_sub (h j).2.1, sub_div, div_self (by exact_mod_cast hj.ne')]
  have hNreal : Tendsto (fun j => (N j : ℝ)) atTop atTop := by
    have hm := hNratio.pos_mul_atTop (sub_pos.mpr hτ1) hnR
    refine hm.congr' ?_
    filter_upwards [hnpos] with j hj
    exact div_mul_cancel₀ _ (by exact_mod_cast hj.ne')
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_iff.mp hNreal
  have hKreal : Tendsto (fun j => (K j : ℝ)) atTop atTop := by
    have hm := hK.pos_mul_atTop hτ0 hnR
    refine hm.congr' ?_
    filter_upwards [hnpos] with j hj
    exact div_mul_cancel₀ _ (by exact_mod_cast hj.ne')
  have hKtop : Tendsto K atTop atTop := tendsto_natCast_atTop_iff.mp hKreal
  have hKN : Tendsto (fun j => (K j : ℝ) / (N j : ℕ)) atTop (𝓝 (τ / (1 - τ))) := by
    refine (hK.div hNratio (sub_ne_zero.mpr hτ1.ne')).congr' ?_
    filter_upwards [hnpos] with j hj
    exact div_div_div_cancel_right₀ (by exact_mod_cast hj.ne') (K j : ℝ) (N j : ℝ)
  have hNinv : Tendsto (fun j => ((N j : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := hNreal.inv_tendsto_atTop
  have hend : Tendsto (fun j => ((K j - 1 : ℕ) : ℝ) / (max (N j) 1 : ℕ)) atTop
      (𝓝 (τ / (1 - τ))) := by
    have hsub := hKN.sub hNinv
    simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1, hKtop.eventually_ge_atTop 1] with j hNj hKj
    rw [max_eq_left hNj, Nat.cast_sub hKj, Nat.cast_one, sub_div, one_div]
  exact ⟨hN, hKtop, hend, hNratio, hKN, hNinv⟩

end BiconditionedTreesMaps.LukaBulk
