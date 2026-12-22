module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryBridgeRows
public import BiconditionedTreesMaps.Proofs.LukaBoundaryNorming
public import BiconditionedTreesMaps.Proofs.LukaBoundaryTilt

/-! Scale and endpoint comparisons for the compressed nonleaf bridges. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.StableTrees.Attraction BGW.Skorokhod
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

open LukaBoundaryCompress LukaBoundaryTransfer LukaSmall

/-- Finite normalized displacement gives the boundary proportions, including
divergence of the nonleaf length. -/
theorem finite_boundary_proportions {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ} {lam : ℝ}
    (hn : Tendsto n atTop atTop) (hst : BoundaryStableStep bd.law α L)
    (hr : StableNorming bd.law α L r)
    (hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let δ := lukaComplement bd.law
    Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / (n j : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 δ) ∧
    Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 (1 - δ)) ∧
    Tendsto (fun j => n j - K j) atTop atTop := by
  intro δ
  obtain ⟨hδ, _⟩ := nonnegative_boundary_proportions bd hst.1.2.2.1
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hsub := hdev.mul ((stableNorming_div_length bd hst hr).comp hn)
  rw [mul_zero] at hsub
  have hsub' : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / (n j : ℝ)) atTop (𝓝 0) := by
    refine hsub.congr' ?_
    filter_upwards [(hr.1.comp hn).eventually_gt_atTop 0] with j hj
    change 0 < r (n j) at hj
    dsimp
    rw [div_mul_div_comm, mul_comm (r (n j)), mul_div_mul_right _ _ hj.ne']
  have hN := tendsto_nonnegativeLength_fraction hn (fun j => (h j).2.1) hsub'
  have hK := (tendsto_const_nhds (x := (1 : ℝ))).sub hN
  have hK' : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 (1 - δ)) := by
    refine hK.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0] with j hj
    rw [Nat.cast_sub (h j).2.1]
    field_simp
    ring
  have hNtop : Tendsto (fun j => n j - K j) atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    have hh : Tendsto (fun j => (lukaComplement bd.law / 2) * (n j : ℝ)) atTop atTop :=
      hnR.const_mul_atTop (half_pos hδ.1)
    refine tendsto_atTop_mono' _ ?_ hh
    filter_upwards [hN.eventually (lt_mem_nhds (half_lt_self hδ.1)),
      hnR.eventually_gt_atTop 0] with j hj hj'
    exact ((lt_div_iff₀ hj').mp hj).le
  exact ⟨hsub', hN, hK', hNtop⟩

/-- Every compatible tree row lifts to an endpoint on the compressed lattice. -/
theorem exists_compressed_luka_rows {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    ∃ y : ℕ → ℕ, (∀ j, K j - 1 = i * (n j - K j) + d * y j) ∧
      ∀ j, 0 < normalizer (compressWeights (nonnegativeLukaWeights θ) i d) (n j - K j) (y j) := by
  have hnrm (j : ℕ) : 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) :=
    (lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1
      (lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2)).1
  choose y hy using fun j => exists_compressed_endpoint hs (hnrm j)
  exact ⟨y, hy, fun j => normalizer_eq_compressWeights hd hs ▸ (hy j ▸ hnrm j)⟩

/-- The nonleaf endpoint deviation is multiplied by the lattice span under expansion. -/
theorem compressed_luka_deviation {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    (y : ℕ → ℕ) (hy : ∀ j, K j - 1 = i * (n j - K j) + d * y j) (j : ℕ) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let c := boundaryStep_compressWeights b hd hs
    (d : ℝ) * ((y j : ℝ) - ((n j - K j : ℕ) : ℝ) * mean (stepIntegerMeasure c.law)) =
      lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law - 1 := by
  intro b c
  have hi := (mean_compressed_nonleaf bd hint hd hs).1
  have hm : mean (stepIntegerMeasure b.law) = (i : ℝ) + d * mean (stepIntegerMeasure c.law) := by
    rw [← map_boundaryStep_compressWeights b hd hs, mean_map_affine _ _ _ hi]
    exact add_comm _ _
  have hdev := nonnegative_boundary_endpointDeviation bd hint (h j).1 (h j).2.1
  change _ - _ * mean (stepIntegerMeasure b.law) = _ at hdev
  rw [hy j] at hdev
  push_cast at hdev
  rw [hm] at hdev
  linear_combination hdev

/-- The compressed scale times its span has a positive ratio to the offspring scale. -/
theorem tendsto_compressed_luka_scale {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r)
    {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    {n N : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hfrac : Tendsto (fun j => (N j : ℝ) / n j) atTop (𝓝 (lukaComplement bd.law))) :
    let c := boundaryStep_compressWeights (boundaryStep_nonnegativeLukaWeights bd) hd hs
    let rc := if FiniteSecondMoment bd.law then
      fun l : ℕ => Real.sqrt ((l : ℝ) * variance (stepIntegerMeasure c.law) / 2)
      else fun l : ℕ => r l / ((d : ℝ) * lukaNonleafMass bd.law ^ (1 / α))
    let s := if FiniteSecondMoment bd.law then (d : ℝ) *
      Real.sqrt (lukaComplement bd.law * variance (stepIntegerMeasure c.law) /
        variance (stepIntegerMeasure bd.law))
      else mean (stepIntegerMeasure bd.law) ^ (-1 / α)
    0 < s ∧ Tendsto (fun j => (d : ℝ) * rc (N j) / r (n j)) atTop (𝓝 s) := by
  intro c rc s
  obtain ⟨hδ, _⟩ := nonnegative_boundary_proportions bd hst.1.2.2.1
  have hm := hst.1.2.2.2.1
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hf : FiniteSecondMoment bd.law
  · have hrc := (boundaryStableStep_and_norming_compressed bd hst hr hd hs).2
    have hrEq := hr.2
    simp only [hf, ↓reduceIte] at hrEq
    have hvar : 0 < variance (stepIntegerMeasure bd.law) := by
      obtain ⟨l, hl, hrp⟩ := ((eventually_gt_atTop 0).and
        (hr.1.eventually_gt_atTop 0)).exists
      rw [hrEq l hl, Real.sqrt_pos] at hrp
      exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (by norm_num)).mp hrp) (Nat.cast_nonneg l)
    have hvarc : 0 < variance (stepIntegerMeasure c.law) := by
      obtain ⟨l, hrl⟩ := (hrc.1.eventually_gt_atTop 0).exists
      change 0 < rc l at hrl
      simp only [rc, hf, ↓reduceIte, Real.sqrt_pos] at hrl
      exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (by norm_num)).mp hrl) (Nat.cast_nonneg l)
    simp only [s, hf, ↓reduceIte]
    refine ⟨mul_pos hdR (Real.sqrt_pos.mpr (div_pos (mul_pos hδ.1 hvarc) hvar)), ?_⟩
    have hh := ((hfrac.mul_const (variance (stepIntegerMeasure c.law))).div_const
      (variance (stepIntegerMeasure bd.law))).sqrt.const_mul (d : ℝ)
    refine hh.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with j hj
    simp only [rc, hf, ↓reduceIte, hrEq _ hj]
    have hj' : (0 : ℝ) < n j := Nat.cast_pos.mpr hj
    have hhval : (N j : ℝ) / n j * variance (stepIntegerMeasure c.law) /
        variance (stepIntegerMeasure bd.law) =
        ((N j : ℝ) * variance (stepIntegerMeasure c.law) / 2) /
          ((n j : ℝ) * variance (stepIntegerMeasure bd.law) / 2) := by
      field_simp
    rw [hhval, Real.sqrt_div (by positivity)]
    ring
  · have hp := Real.rpow_pos_of_pos (lukaNonleafMass_pos_of_boundaryStep bd) (1 / α)
    have hh := (tendsto_infinite_norming_ratio hst hr hf hn hδ.1 hfrac).div_const
      (lukaNonleafMass bd.law ^ (1 / α))
    have hconst : lukaComplement bd.law ^ (1 / α) / lukaNonleafMass bd.law ^ (1 / α) =
        mean (stepIntegerMeasure bd.law) ^ (-1 / α) := by
      unfold lukaComplement
      rw [Real.div_rpow (lukaNonleafMass_pos_of_boundaryStep bd).le hm.le,
        show -1 / α = -(1 / α) by ring, Real.rpow_neg hm.le]
      have hmp := Real.rpow_pos_of_pos hm (1 / α)
      field_simp
    rw [hconst] at hh
    simp only [s, hf, ↓reduceIte]
    refine ⟨Real.rpow_pos_of_pos hm _, hh.congr fun j => ?_⟩
    simp only [rc, hf, ↓reduceIte]
    have he (z : ℝ) : (d : ℝ) * (z / (d * lukaNonleafMass bd.law ^ (1 / α))) =
        z / lukaNonleafMass bd.law ^ (1 / α) := by field_simp
    rw [he, div_div, div_div, mul_comm]

/-- The sealed critical bridge limit for the compressed rows, with the pin
computed from the leaf displacement. -/
theorem compressed_luka_bridge_limits {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    {α : ℝ} {r : ℕ → ℝ} {lam : ℝ} (hn : Tendsto n atTop atTop)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    (hr : Tendsto r atTop atTop)
    (hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop (𝓝 lam))
    {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    (hspan : WeightSpanOne (compressWeights (nonnegativeLukaWeights θ) i d))
    (y : ℕ → ℕ) (hy : ∀ j, K j - 1 = i * (n j - K j) + d * y j)
    (hypos : ∀ j, 0 < normalizer (compressWeights (nonnegativeLukaWeights θ) i d)
      (n j - K j) (y j))
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (rc : ℕ → ℝ) {s : ℝ} (hs0 : 0 < s)
    (hscale : Tendsto (fun j => (d : ℝ) * rc (n j - K j) / r (n j)) atTop (𝓝 s)) :
    let w := compressWeights (nonnegativeLukaWeights θ) i d
    let c := boundaryStep_compressWeights (boundaryStep_nonnegativeLukaWeights bd) hd hs
    let lc := boundarySlowFactor c.law α
    let pin := lam / lukaComplement bd.law / s
    BoundaryStableStep c.law α lc → StableNorming c.law α lc rc →
    Tendsto (fun j => pmfProbability ((law w (n j - K j) (y j) (hypos j)).map
      (fun a => movingWalkPath (y j) (positiveRowScale (rc (n j - K j))) (n j - K j)
        (extendIncrements a.val)))) atTop (𝓝 (centeredStableBridgeLaw α pin)) ∧
    (α ≠ 2 → ∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw α pin : Measure (D 1 ℝ)),
      Summable (fun t : unitInterval => pathJump f t ^ 2)) ∧
    Tendsto (fun j => pmfProbability ((law w (n j - K j) (y j) (hypos j)).map
      (fun a => bridgeSquares a / positiveRowScale (rc (n j - K j) ^ 2)))) atTop
      (𝓝 (if α = 2 then pmfProbability (PMF.pure (2 + 2 * boundarySquareCorrection c.law))
        else (centeredStableBridgeLaw α pin).map jumpSquareSum)) := by
  intro w c lc pin hst hrc
  obtain ⟨hδ, _⟩ := nonnegative_boundary_proportions bd hint
  have hOne := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hr.comp hn)
  have hparam := ((hdev.div_const (lukaComplement bd.law)).sub hOne).div hscale hs0.ne'
  rw [sub_zero] at hparam
  have hparam' : Tendsto (fun j => ((y j : ℝ) - (n j - K j : ℕ) *
      mean (stepIntegerMeasure c.law)) / rc (n j - K j)) atTop (𝓝 pin) := by
    refine hparam.congr' ?_
    filter_upwards [(hr.comp hn).eventually_gt_atTop 0, (hrc.1.comp hN).eventually_gt_atTop 0]
      with j hj hjc
    have hj' : 0 < r (n j) := hj
    have hjc' : 0 < rc (n j - K j) := hjc
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have he := compressed_luka_deviation h bd hint hd hs y hy j
    change (d : ℝ) * ((y j : ℝ) - (n j - K j : ℕ) * mean (stepIntegerMeasure c.law)) = _ at he
    change ((lukaLeafDeviation bd.law (n j) (K j) / r (n j) /
      lukaComplement bd.law - 1 / r (n j)) / (d * rc (n j - K j) / r (n j))) = _
    rw [div_right_comm (lukaLeafDeviation bd.law (n j) (K j)), ← sub_div, ← he]
    field_simp
  obtain ⟨x₀, hx₀, hdev₀⟩ := exists_boundary_baseline c hspan hst hrc pin
  exact boundaryBridgeLimits_along_rows w (fun j => n j - K j) y c hN hypos hspan hst hrc
    hparam' x₀ hx₀ hdev₀

/-- The compressed endpoint per original vertex, as obtained directly from the
leaf count and the lattice relation. -/
theorem tendsto_compressed_endpoint_fraction {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) (hn : Tendsto n atTop atTop)
    {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    {y : ℕ → ℕ} (hy : ∀ j, K j - 1 = i * (n j - K j) + d * y j)
    (hfrac : Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 (lukaComplement bd.law)))
    (hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 (1 - lukaComplement bd.law))) :
    let c := boundaryStep_compressWeights (boundaryStep_nonnegativeLukaWeights bd) hd hs
    Tendsto (fun j => (y j : ℝ) / n j) atTop
      (𝓝 (lukaComplement bd.law * mean (stepIntegerMeasure c.law))) := by
  intro c
  let δ := lukaComplement bd.law
  let b := boundaryStep_nonnegativeLukaWeights bd
  let μ := mean (stepIntegerMeasure c.law)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ⟨hδ, hmean⟩ := nonnegative_boundary_proportions bd hint
  change mean (stepIntegerMeasure b.law) = (1 - δ) / δ at hmean
  have hi := (mean_compressed_nonleaf bd hint hd hs).1
  have hm : (d : ℝ) * μ + i = (1 - δ) / δ := by
    rw [← hmean, ← map_boundaryStep_compressWeights b hd hs, mean_map_affine _ _ _ hi]
  have hconst : (1 - δ - (i : ℝ) * δ) / (d : ℝ) = δ * μ := by
    rw [eq_div_iff hδ.1.ne'] at hm
    apply (div_eq_iff hd'.ne').mpr
    linear_combination -hm
  have ht := ((hK.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hn))).sub (hfrac.const_mul (i : ℝ))).div_const (d : ℝ)
  simp only [sub_zero] at ht
  change Tendsto _ atTop (𝓝 ((1 - δ - (i : ℝ) * δ) / (d : ℝ))) at ht
  rw [hconst] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with j hj
  have hn' : (0 : ℝ) < n j := Nat.cast_pos.mpr hj
  have he := congrArg (fun x : ℕ => (x : ℝ)) (hy j)
  rw [Nat.cast_sub (h j).1, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at he
  dsimp only [Function.comp_apply]
  field_simp [hd'.ne', hn'.ne']
  linear_combination he

end BiconditionedTreesMaps.LukaBoundary
