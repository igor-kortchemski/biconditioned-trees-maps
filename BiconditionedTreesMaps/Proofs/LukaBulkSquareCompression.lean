module

public import BiconditionedTreesMaps.Proofs.LukaBulkBridgeCompression

/-! Square-error transfer from compressed to original weighted bridges. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaBulk

namespace LatticeCompression

variable {w : ℕ → ℝ≥0} (c : LatticeCompression w)

/-- The compressed square limit lifts with its explicit deterministic correction. -/
theorem bulkSquareErrorAt_expand (c : LatticeCompression w) {b γ : ℝ} (hb : InteriorTilt w b)
    (hbm : tiltMean w b = γ)
    (N x y : ℕ → ℕ) (hxy : ∀ j, x j = N j * c.i + c.h * y j)
    (hN : Tendsto N atTop atTop) (hrate : Tendsto (fun j => (x j : ℝ) / N j) atTop (𝓝 γ))
    (hpos : ∀ j, 0 < WeightedBridge.normalizer w (N j) (x j))
    (hu : ∀ j, 0 < WeightedBridge.normalizer c.u (N j) (y j))
    (hscale : ∀ᶠ j in atTop, 0 < (N j : ℝ) * tiltedVariance c.u (b ^ c.h))
    (hlim : ∀ δ : ℝ, 0 < δ → Tendsto (fun j => bulkSquareErrorAt c.u (b ^ c.h) δ (N j) (y j) (hu j))
      atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun j => bulkSquareErrorAt w b δ (N j) (x j) (hpos j))
      atTop (𝓝 0) := by
  have hmean := c.tiltMean_pow hb
  have hraw := c.tiltedRawSecond_pow hb
  have hvar := c.tiltedVariance_pow hb
  have hhR : (c.h : ℝ) ≠ 0 := by exact_mod_cast c.hh.ne'
  have hVU : 0 < tiltedVariance c.u (b ^ c.h) := by
    obtain ⟨j, hj⟩ := hscale.exists
    have hn : (0 : ℝ) < N j := by
      by_contra! hz
      have hn0 : (N j : ℝ) = 0 := le_antisymm hz (Nat.cast_nonneg _)
      rw [hn0, zero_mul] at hj
      exact hj.false
    exact (mul_pos_iff_of_pos_left hn).mp hj
  have hVW : 0 < tiltedVariance w b := by
    rw [hvar] at hVU
    have hh2 : (0 : ℝ) < (c.h : ℝ) ^ 2 := by exact_mod_cast sq_pos_of_ne_zero c.hh.ne'
    exact (div_pos_iff_of_pos_right hh2).mp hVU
  let β := fun j => (2 * (c.i : ℝ) * (x j : ℝ) - (N j : ℝ) * (c.i : ℝ) ^ 2) /
      ((N j : ℝ) * tiltedVariance w b) +
      tiltedRawSecond c.u (b ^ c.h) / tiltedVariance c.u (b ^ c.h) -
      tiltedRawSecond w b / tiltedVariance w b
  have hβ : Tendsto β atTop (𝓝 0) := by
    have hfirst : Tendsto (fun j => (2 * (c.i : ℝ) * (x j : ℝ) - (N j : ℝ) * (c.i : ℝ) ^ 2) /
        ((N j : ℝ) * tiltedVariance w b)) atTop
        (𝓝 ((2 * (c.i : ℝ) * γ - (c.i : ℝ) ^ 2) / tiltedVariance w b)) := by
      have hh := ((hrate.const_mul (2 * (c.i : ℝ))).sub_const ((c.i : ℝ) ^ 2)).div_const
        (tiltedVariance w b)
      refine hh.congr' ?_
      filter_upwards [hN.eventually_gt_atTop 0] with j hj
      have hn : (0 : ℝ) < N j := by exact_mod_cast hj
      field_simp [hn.ne']
    have hconst : (2 * (c.i : ℝ) * γ - (c.i : ℝ) ^ 2) / tiltedVariance w b +
        tiltedRawSecond c.u (b ^ c.h) / tiltedVariance c.u (b ^ c.h) -
        tiltedRawSecond w b / tiltedVariance w b = 0 := by
      rw [hraw, hvar, hbm]
      field_simp [hhR, hVU.ne', hVW.ne']
      ring
    have hh := hfirst.add_const (tiltedRawSecond c.u (b ^ c.h) / tiltedVariance c.u (b ^ c.h) -
      tiltedRawSecond w b / tiltedVariance w b)
    convert hh using 1
    · ext j
      dsimp only [β]
      ring
    · have hconst' : (2 * (c.i : ℝ) * γ - (c.i : ℝ) ^ 2) / tiltedVariance w b +
          (tiltedRawSecond c.u (b ^ c.h) / tiltedVariance c.u (b ^ c.h) -
            tiltedRawSecond w b / tiltedVariance w b) = 0 := by
        simpa only [add_sub_assoc] using hconst
      exact congrArg (fun r : ℝ => 𝓝 r) hconst'.symm
  have hscaleW : ∀ᶠ j in atTop, 0 < (N j : ℝ) * tiltedVariance w b := by
    filter_upwards [hscale] with j hj
    have heq : (N j : ℝ) * tiltedVariance w b =
        (c.h : ℝ) ^ 2 * ((N j : ℝ) * tiltedVariance c.u (b ^ c.h)) := by
      rw [hvar]
      field_simp [hhR]
    rw [heq]
    positivity
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim (δ / 2) (by positivity))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hscale, hscaleW, Metric.tendsto_nhds.mp hβ (δ / 2) (by positivity)] with j hUj hWj hβj
  rw [Real.dist_eq, sub_zero] at hβj
  have hpos' : 0 < WeightedBridge.normalizer w (N j) (N j * c.i + c.h * y j) := hxy j ▸ hpos j
  have hError : bulkSquareErrorAt w b δ (N j) (x j) (hpos j) =
      bulkSquareErrorAt w b δ (N j) (N j * c.i + c.h * y j) hpos' := by
    refine @Eq.rec ℕ (N j * c.i + c.h * y j) (fun z _ => ∀ hz : 0 < WeightedBridge.normalizer w (N j) z,
      bulkSquareErrorAt w b δ (N j) z hz =
        bulkSquareErrorAt w b δ (N j) (N j * c.i + c.h * y j) hpos')
      (fun _ => rfl) (x j) (hxy j).symm (hpos j)
  rw [hError]
  unfold bulkSquareErrorAt
  rw [← c.map_expandBridge_law hpos' (hu j), PMF.toOuterMeasure_map_apply]
  apply MeasureTheory.OuterMeasure.mono
  intro a
  rw [positiveRowScale, ite_eq_left hWj, positiveRowScale, ite_eq_left hUj]
  change δ < |bridgeSquares (c.expandBridge a) / ((N j : ℝ) * tiltedVariance w b) -
      (1 + tiltMean w b ^ 2 / tiltedVariance w b)| →
    δ / 2 < |bridgeSquares a / ((N j : ℝ) * tiltedVariance c.u (b ^ c.h)) -
      (1 + tiltMean c.u (b ^ c.h) ^ 2 / tiltedVariance c.u (b ^ c.h))|
  have hconst : 1 + tiltMean w b ^ 2 / tiltedVariance w b = tiltedRawSecond w b / tiltedVariance w b := by
    unfold tiltedVariance at hWj ⊢
    have hne : tiltedRawSecond w b - tiltMean w b ^ 2 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hWj
      exact hWj.false
    field_simp [hne]
    ring
  have hconstU : 1 + tiltMean c.u (b ^ c.h) ^ 2 / tiltedVariance c.u (b ^ c.h) =
      tiltedRawSecond c.u (b ^ c.h) / tiltedVariance c.u (b ^ c.h) := by
    unfold tiltedVariance at hUj ⊢
    have hne : tiltedRawSecond c.u (b ^ c.h) - tiltMean c.u (b ^ c.h) ^ 2 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hUj
      exact hUj.false
    field_simp [hne]
    ring
  rw [hconst, hconstU]
  contrapose!
  intro herror
  let U := bridgeSquares a / ((N j : ℝ) * tiltedVariance c.u (b ^ c.h)) -
    tiltedRawSecond c.u (b ^ c.h) / tiltedVariance c.u (b ^ c.h)
  have hid : bridgeSquares (c.expandBridge a) / ((N j : ℝ) * tiltedVariance w b) -
      tiltedRawSecond w b / tiltedVariance w b = U + β j := by
    dsimp only [U, β]
    rw [c.bridgeSquares_expandBridge, hvar]
    simp only [hxy j]
    field_simp [hWj.ne', hUj.ne', hhR]
    ring
  rw [hid]
  have hsum : |U| + |β j| < δ := by linarith [herror]
  exact (abs_add_le U (β j)).trans hsum.le

end LatticeCompression

end BiconditionedTreesMaps.LukaBulk
