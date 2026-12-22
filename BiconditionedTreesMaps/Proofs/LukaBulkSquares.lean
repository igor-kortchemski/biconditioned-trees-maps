module

public import BiconditionedTreesMaps.Proofs.LukaBulkRows
public import BiconditionedTreesMaps.Proofs.LukaSmallSquares

/-! Square-sum concentration in the bulk Łukasiewicz regime. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability BGW.Skorokhod Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology

namespace BiconditionedTreesMaps.LukaBulk

open LukaSmall

/-- Transfer bulk bridge square concentration through separation and Vervaat rotation. -/
theorem squareLimit_lukaExcursion_bulk (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (τ V D : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) (hD : D = V + (τ / (1 - τ)) ^ 2)
    (hn : Tendsto n atTop atTop)
    (hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ))
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (hNratio : Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 (1 - τ)))
    (hs : ∀ j, 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1))
    (hlim : RowConvergesInProbability
      (fun j => WeightedBridge.law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (hs j))
      (fun j s => bridgeSquares s / positiveRowScale ((n j - K j : ℕ) * V)) (D / V)) :
    let γ := τ / (1 - τ)
    let R := V / (1 + γ) + γ
    RowConvergesInProbability (fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2)
      (fun j a => lukaSquares a.val.val.val / positiveRowScale ((n j : ℝ) * R)) 1 := by
  dsimp only
  let N := fun j => n j - K j
  let γ := τ / (1 - τ)
  let R := V / (1 + γ) + γ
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
  have htau : τ = (1 - τ) * γ := by
    dsimp only [γ]
    field_simp [sub_ne_zero.mpr hτ1.ne']
  have hgamma : (1 - τ) * γ ^ 2 + τ = γ := by
    rw [htau]
    dsimp only [γ]
    field_simp [sub_ne_zero.mpr hτ1.ne']
    ring
  have hsumD : (1 - τ) * D + τ = R := by
    rw [hD]
    calc
      (1 - τ) * (V + γ ^ 2) + τ = (1 - τ) * V + ((1 - τ) * γ ^ 2 + τ) := by ring
      _ = R := by rw [hgamma, hsum]
  let α := fun j => (N j : ℝ) * V / ((n j : ℝ) * R)
  let β := fun j => (N j : ℝ) * D / ((n j : ℝ) * R) + (K j : ℝ) / ((n j : ℝ) * R) - 1
  have hα : Tendsto α atTop (𝓝 ((1 - τ) * V / R)) := by
    convert (hNratio.mul_const V).div_const R using 1
    · funext j
      dsimp only [α, N]
      ring
  have hβ : Tendsto β atTop (𝓝 0) := by
    have hh := ((hNratio.mul_const D).div_const R).add (hK.div_const R) |>.sub_const 1
    convert hh using 1
    · funext j
      dsimp only [β, N]
      ring
    · rw [← add_div, hsumD, div_self hR.ne', sub_self]
  have ha0 : 0 ≤ (1 - τ) * V / R := by positivity
  have ha1 : (1 - τ) * V / R < 1 := by
    rw [div_lt_one hR]
    linarith
  intro δ hδ
  have hNV : ∀ᶠ j in atTop, 0 < (N j : ℝ) * V := by
    filter_upwards [hN.eventually_gt_atTop 0] with j hj
    exact mul_pos (by exact_mod_cast hj) hV
  have hnR : ∀ᶠ j in atTop, 0 < (n j : ℝ) * R := by
    filter_upwards [hn.eventually_gt_atTop 0] with j hj
    exact mul_pos (by exact_mod_cast hj) hR
  have hα2 : ∀ᶠ j in atTop, |α j| < 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hα 1 zero_lt_one] with j hj
    rw [Real.dist_eq] at hj
    have hlow := neg_abs_le (α j - (1 - τ) * V / R)
    have hupp := le_abs_self (α j - (1 - τ) * V / R)
    rw [abs_lt]
    constructor <;> linarith [abs_nonneg (α j)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim (δ / 4) (by positivity))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hNV, hnR, hα2, Metric.tendsto_nhds.mp hβ (δ / 2) (by positivity)] with j hNVj hnRj hαj hβj
  rw [Real.dist_eq, sub_zero] at hβj
  have hp := congrArg (fun p : PMF ℝ => p.toOuterMeasure
    {x : ℝ | δ < |x / positiveRowScale ((n j : ℝ) * R) - 1|})
    (map_lukaExcursionLaw_lukaSquares θ (n j) (K j) (h j).1 (h j).2.1 (h j).2.2 (hs j))
  simp only [PMF.toOuterMeasure_map_apply] at hp
  rw [show {a : LukaExcursion (n j) (K j) | δ <
      |lukaSquares a.val.val.val / positiveRowScale ((n j : ℝ) * R) - 1|} =
      (fun a : LukaExcursion (n j) (K j) => lukaSquares a.val.val.val) ⁻¹'
        {x : ℝ | δ < |x / positiveRowScale ((n j : ℝ) * R) - 1|} from rfl, hp]
  apply MeasureTheory.OuterMeasure.mono
  intro s
  change δ < |((K j : ℝ) + bridgeSquares s) / positiveRowScale ((n j : ℝ) * R) - 1| →
    δ / 4 < |bridgeSquares s / positiveRowScale ((N j : ℕ) * V) - D / V|
  rw [positiveRowScale, ite_eq_left hnRj, positiveRowScale, ite_eq_left hNVj]
  contrapose!
  intro herror
  let U := bridgeSquares s / ((N j : ℕ) * V) - D / V
  have hid : ((K j : ℝ) + bridgeSquares s) / ((n j : ℝ) * R) - 1 = α j * U + β j := by
    dsimp only [α, β, U]
    have hN0 : (N j : ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hNVj
      exact hNVj.false
    have hn0 : (n j : ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hnRj
      exact hnRj.false
    field_simp [hN0, hn0, hNVj.ne', hnRj.ne', hR.ne', hV.ne']
    ring
  rw [hid]
  calc
    |α j * U + β j| ≤ |α j * U| + |β j| := abs_add_le _ _
    _ = |α j| * |U| + |β j| := by rw [abs_mul]
    _ ≤ 2 * (δ / 4) + δ / 2 := by
      have hU : |U| ≤ δ / 4 := herror
      have h1 : |α j| * |U| < 2 * (δ / 4) := by
        calc
          |α j| * |U| ≤ |α j| * (δ / 4) := by gcongr
          _ < 2 * (δ / 4) := by gcongr
      linarith
    _ ≤ δ := by linarith

end BiconditionedTreesMaps.LukaBulk
