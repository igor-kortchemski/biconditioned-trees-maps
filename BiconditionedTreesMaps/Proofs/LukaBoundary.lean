module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
public import BiconditionedTreesMaps.Proofs.LukaBoundaryPath
public import BiconditionedTreesMaps.Proofs.LukaBoundaryJumps
public import BiconditionedTreesMaps.Proofs.LukaBoundarySquare
public import BiconditionedTreesMaps.Proofs.LukaBoundarySquareScale

import BGW.StableTrees.BrownianExcursion
import BGW.Skorokhod.VervaatComparison
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxScaling

/-! Boundary Łukasiewicz excursions for Theorem 4.4 (i) and (ii). -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open BGW.ContinuumTrees BGW.ContinuumTrees.BrownianD
open scoped Classical NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

open LukaBoundaryCompress LukaBoundaryTransfer LukaSmall

/-- Brownian bridge scaling, including the scale change back to the standard bridge. -/
theorem map_mulPath_bridgeD (c : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) :
    (bridgeD c).map (mulPath a) = bridgeD (⟨a, ha⟩ * c) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, coe_bridgeD]
  have hm : Measurable (fun g : C(unitInterval, ℝ) => ofContinuous ((c : ℝ) • g)) :=
    BrownianD.measurable_ofContinuous.comp (by fun_prop)
  rw [Measure.map_map (measurable_mulPath _) hm]
  congr 1
  funext g
  apply BGW.Skorokhod.ext
  intro t
  change a * ((c : ℝ) * g t) = (a * c) * g t
  ring

/-- Multiplying a Brownian bridge by a positive constant multiplies its Vervaat excursion. -/
theorem map_vervaatD_bridge_scaled (c : ℝ≥0) (hc : 0 < c) :
    (bridgeD c).map vervaatD = standardExcursionD.map (mulPath (c : ℝ)) := by
  rw [← bridgeD_map_vervaatD]
  have hm (a : ℝ) : Measurable (fun g : C(unitInterval, ℝ) => ofContinuous (a • g)) :=
    BrownianD.measurable_ofContinuous.comp (by fun_prop)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, coe_bridgeD, NNReal.coe_one]
  rw [Measure.map_map measurable_vervaatD (hm c), Measure.map_map measurable_vervaatD (hm 1),
    Measure.map_map (measurable_mulPath _) (measurable_vervaatD.comp (hm 1))]
  apply Measure.map_congr
  filter_upwards [BrownianBridge.ae_endpoints] with g hg
  have hg01 : g 0 = g 1 := hg.1.trans hg.2.symm
  have hcg : ((c : ℝ) • g) 0 = ((c : ℝ) • g) 1 := by
    simp only [ContinuousMap.smul_apply, hg01]
  simp only [Function.comp_apply, one_smul, vervaatD_ofContinuous _ hcg,
    vervaatD_ofContinuous _ hg01]
  have hv := BGW.StableTrees.BrownianIdentification.vervaat_smul
    (show 0 < (c : ℝ) from hc) ⟨g, hg01⟩
  rw [show BGW.ContinuumTrees.Vervaat.vervaat ⟨(c : ℝ) • g, hcg⟩ =
      (c : ℝ) • BGW.ContinuumTrees.Vervaat.vervaat ⟨g, hg01⟩ from hv]
  rfl

/-- The Brownian duration excursion, with the variance factor, is a spatial
multiple of the standard excursion. -/
theorem lukaDurationExcursion_two_scaled {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (lam δ : ℝ) :
    (lukaDurationExcursion 2 m lam δ).map (mulPath (Real.sqrt R)) =
      standardExcursionD.map (mulPath (Real.sqrt (2 * R / m))) := by
  unfold lukaDurationExcursion
  rw [centeredStableBridgeLaw_two]
  let de := Real.sqrt R * m ^ (-1 / 2 : ℝ)
  let c : ℝ≥0 := NNReal.sqrt 2
  have hc : 0 < c := by simp [c]
  have he : Real.sqrt (2 * R / m) = de * (c : ℝ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [de, c, Real.coe_sqrt, NNReal.coe_ofNat, Real.sqrt_eq_rpow]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hm.le]
    ring
  have hmap : ((bridgeD c).map (fun f => mulPath (m ^ (-1 / 2 : ℝ)) (vervaatD f))).map
      (mulPath (Real.sqrt R)) = ((bridgeD c).map vervaatD).map (mulPath de) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    change Measure.map (mulPath (Real.sqrt R))
      (Measure.map (mulPath (m ^ (-1 / 2 : ℝ)) ∘ vervaatD) (bridgeD c : Measure (D 1 ℝ))) = _
    rw [Measure.map_map (measurable_mulPath _) ((measurable_mulPath _).comp measurable_vervaatD),
      Measure.map_map (measurable_mulPath _) measurable_vervaatD]
    congr 1
    funext f
    apply BGW.Skorokhod.ext
    intro t
    change Real.sqrt R * (m ^ (-1 / 2 : ℝ) * vervaatD f t) = de * vervaatD f t
    simp [de, mul_assoc]
  rw [hmap, map_vervaatD_bridge_scaled c hc, he]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_mulPath _) (measurable_mulPath _)]
  congr 1
  funext f
  apply BGW.Skorokhod.ext
  intro t
  change de * (c * f t) = (de * c) * f t
  ring

/-- Both finite-variance constants are determined by the same offspring
second factorial moment. -/
theorem gaussian_scale_constants {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    (hf : FiniteSecondMoment bd.law)
    {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j) :
    let c := boundaryStep_compressWeights (boundaryStep_nonnegativeLukaWeights bd) hd hs
    let δ := lukaComplement bd.law
    let m := mean (stepIntegerMeasure bd.law)
    let V := variance (stepIntegerMeasure bd.law)
    let U := (d : ℝ) ^ 2 * variance (stepIntegerMeasure c.law)
    let μ := mean (stepIntegerMeasure c.law)
    δ * U + (1 - δ) / δ = (V + m ^ 2 - m) / m ∧
    δ * ((d : ℝ) * μ) ^ 2 + (1 - δ) + 2 * i * d * (δ * μ) + δ * (i : ℝ) ^ 2 =
      (1 - δ) / δ := by
  intro c δ m V U μ
  let b := boundaryStep_nonnegativeLukaWeights bd
  obtain ⟨hδ, hmb⟩ := nonnegative_boundary_proportions bd hint
  change mean (stepIntegerMeasure b.law) = (1 - δ) / δ at hmb
  have hi := (mean_compressed_nonleaf bd hint hd hs).1
  have hm : (d : ℝ) * μ + i = (1 - δ) / δ := by
    rw [← hmb, ← map_boundaryStep_compressWeights b hd hs, mean_map_affine _ _ _ hi]
  have hvar : variance (stepIntegerMeasure b.law) = U := by
    rw [← map_boundaryStep_compressWeights b hd hs, variance_map_affine _ _ _ hi]
  have he := boundary_variance_nonleaf bd hint hf
  change V + m ^ 2 = lukaNonleafMass bd.law * (variance (stepIntegerMeasure b.law) +
    (mean (stepIntegerMeasure b.law) + 1) ^ 2) at he
  rw [hvar, hmb] at he
  have hm0 : m ≠ 0 := by
    intro hz
    have hh := hδ.1
    change 0 < lukaNonleafMass bd.law / m at hh
    simp [hz] at hh
  have hp : lukaNonleafMass bd.law = δ * m :=
    (eq_div_iff hm0).mp (rfl : δ = lukaNonleafMass bd.law / m) |>.symm
  have hd0 : δ ≠ 0 := hδ.1.ne'
  have he1 : (1 - δ) / δ + 1 = 1 / δ := by field_simp; ring
  rw [hp, he1] at he
  constructor
  · have hh : V + m ^ 2 = m * (δ * U + 1 / δ) := by
      rw [he]
      field_simp
    calc
      _ = δ * U + 1 / δ - 1 := by field_simp; ring
      _ = _ := by
        apply (eq_div_iff hm0).mpr
        linear_combination -hh
  · have hh := congrArg (fun x : ℝ => δ * x ^ 2) hm
    change δ * ((d : ℝ) * μ + i) ^ 2 = δ * ((1 - δ) / δ) ^ 2 at hh
    have hh' : δ * ((1 - δ) / δ) ^ 2 + (1 - δ) = (1 - δ) / δ := by
      field_simp
      ring
    rw [← hh']
    linear_combination hh

/-- The mask and nonleaf Gaussian fluctuations combine at their total spatial scale. -/
theorem lukaPathLimit_gaussian_components {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) (hn : Tendsto n atTop atTop)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hfrac : Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 δ))
    (hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 (1 - δ)))
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    {R S : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hS : ∀ j, S j ≠ 0)
    {s D : ℝ} (hSR : Tendsto (fun j => S j / R j) atTop (𝓝 s))
    (hD : Tendsto (fun j => (n j : ℝ) / R j ^ 2) atTop (𝓝 D)) (hD0 : 0 ≤ D)
    {C : ℝ} (hC : 0 < C) (hCeq : C ^ 2 = s ^ 2 + D * ((1 - δ) * δ) / δ ^ 2)
    (p : ∀ j, 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1))
    (hp : Tendsto (fun j => pmfProbability
      ((law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (p j)).map
        (fun a => movingWalkPath (K j - 1) (S j) (n j - K j) (extendIncrements a.val))))
      atTop (𝓝 (bridgeD 1))) :
    LukaPathLimit θ n K h R (standardExcursionD.map (mulPath C)) := by
  let L (j : ℕ) := positiveRowScale (Real.sqrt ((n j : ℝ) * ((1 - δ) * (1 - (1 - δ)))))
  let γ := (1 - δ) * δ
  have hγ : 0 < γ := mul_pos (sub_pos.mpr hδ.2) hδ.1
  have hLform (j : ℕ) : L j = Real.sqrt ((n j : ℝ) * γ) := by
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.mpr (by have := (h j).1; have := (h j).2.1; omega)
    simp only [L, sub_sub_cancel]
    exact ite_eq_left (Real.sqrt_pos.mpr (mul_pos hn0 hγ))
  have hL (j : ℕ) : L j ≠ 0 := by
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.mpr (by have := (h j).1; have := (h j).2.1; omega)
    rw [hLform]
    exact (Real.sqrt_pos.mpr (mul_pos hn0 hγ)).ne'
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hLdivR : Tendsto (fun j => L j / R j) atTop (𝓝 (Real.sqrt (D * γ))) := by
    refine (hD.mul_const γ).sqrt.congr' ?_
    filter_upwards [hR.eventually_gt_atTop 0] with j hj
    rw [hLform, div_mul_eq_mul_div, Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hγ.le),
      Real.sqrt_sq hj.le]
  have hLdivN : Tendsto (fun j => L j / (n j - K j : ℕ)) atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := Real.sqrt γ)).div_atTop
      (Real.tendsto_sqrt_atTop.comp hnR)).div hfrac hδ.1.ne'
    simp only [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0, hN.eventually_gt_atTop 0] with j hj hjN
    have hNj : (0 : ℝ) < (n j - K j : ℕ) := Nat.cast_pos.mpr hjN
    rw [hLform, Real.sqrt_mul hj.le]
    change (Real.sqrt γ / Real.sqrt (n j) / ((n j - K j : ℕ) / (n j : ℝ))) = _
    field_simp [Real.sqrt_ne_zero'.mpr hj]
    rw [Real.sq_sqrt hj.le]
  let B (j : ℕ) := C * R j
  have hB := hR.const_mul_atTop hC
  have hBpos := hB.eventually_gt_atTop 0
  have hAbs := hB.congr' (f₂ := fun j => |B j|) (hBpos.mono fun _ h => (abs_of_pos h).symm)
  have herror : Tendsto (fun j => ((K j : ℝ) / (n j - K j : ℕ) + 1) / |B j|) atTop (𝓝 0) := by
    have hh := ((hK.div hfrac hδ.1.ne').add_const 1).div_atTop hAbs
    refine hh.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0] with j hj
    dsimp
    rw [div_div_div_cancel_right₀ hj.ne']
  have hinv := hfrac.inv₀ hδ.1.ne'
  simp only [inv_div] at hinv
  let a := s / C
  let b := Real.sqrt (D * γ) / C / δ
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    rw [div_pow, div_pow, div_pow, Real.sq_sqrt (mul_nonneg hD0 hγ.le)]
    change C ^ 2 = s ^ 2 + D * γ / δ ^ 2 at hCeq
    calc
      _ = (s ^ 2 + D * γ / δ ^ 2) / C ^ 2 := by
        field_simp [hC.ne', hδ.1.ne']
      _ = 1 := by rw [← hCeq, div_self (sq_pos_of_pos hC).ne']
  have ha : Tendsto (fun j => S j / B j) atTop (𝓝 a) :=
    (hSR.div_const C).congr fun j => by simp [B, div_div, mul_comm]
  have hb : Tendsto (fun j => L j / B j * ((n j : ℝ) / (n j - K j : ℕ))) atTop (𝓝 b) := by
    have hh := (hLdivR.div_const C).mul hinv
    rw [← div_eq_mul_inv] at hh
    exact hh.congr fun j => by simp [B, div_div, mul_comm]
  have hq := tendsto_mask_rows hn (fun j => (h j).2.1) (sub_pos.mpr hδ.2)
    (by linarith [hδ.1] : 1 - δ < 1) hK
  have hlim := lukaBridge_limit_of_separated θ n K h B S L
    (hN.eventually_gt_atTop 0 |>.mono fun _ hj => Nat.sub_pos_iff_lt.mp hj)
    hS hL a b hab hN hLdivN herror ha hb hp hq
  let hb' (j : ℕ) := lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2
  have hExc := lukaExcursion_limit_of_bridge θ n K h B hBpos hb' hlim
  have hExc' : LukaPathLimit θ n K h B standardExcursionD := by
    refine ⟨hBpos, hExc.congr' ?_⟩
    filter_upwards [hBpos] with j hj
    change 0 < B j at hj
    simp [positiveRowScale, hj]
  apply lukaPathLimit_rescale h (hR.eventually_gt_atTop 0) hC.ne' _ hExc'
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hR.eventually_gt_atTop 0] with j hj
  simp [B, hj.ne']

end BiconditionedTreesMaps.LukaBoundary

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.StableTrees.Attraction BGW.Skorokhod
open BGW.ContinuumTrees BGW.ContinuumTrees.BrownianD
open Filter MeasureTheory ProbabilityTheory
open scoped Classical NNReal Topology

namespace BiconditionedTreesMaps

open LukaBoundary LukaBoundaryCompress LukaBoundaryTransfer LukaSmall

/-- Theorem 4.4 (i). -/
theorem theorem_4_4_i_proof (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ : ℝ≥0) (bd : BoundaryStep θ ρ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_hn : Tendsto n atTop atTop) (_h0 : 0 < θ 0)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let m := mean (stepIntegerMeasure bd.law)
    let R := lukaBoundaryVarianceFactor bd.law
    let E := lukaDurationExcursion α m lam (lukaComplement bd.law)
    LukaPathLimit θ n K h (fun j => r (n j)) (E.map (mulPath (Real.sqrt R))) ∧
    if α = 2 then
      LukaSquareLawLimit θ n K h (fun j => r (n j) ^ 2)
        (pmfProbability (PMF.pure (2 * R / m)))
    else
      (∀ᵐ f : D 1 ℝ ∂(E : Measure (D 1 ℝ)), Summable (fun t : unitInterval => pathJump f t ^ 2)) ∧
      LukaSquareLawLimit θ n K h (fun j => r (n j) ^ 2) (E.map jumpSquareSum) := by
  intro m R E
  let δ := lukaComplement bd.law
  let N (j : ℕ) := n j - K j
  let T (j : ℕ) := r (n j)
  have hT : Tendsto T atTop atTop := _hr.1.comp _hn
  have hTpos := hT.eventually_gt_atTop 0
  have hα : 1 < α ∧ α ≤ 2 := ⟨_hst.1.1, _hst.1.2.1⟩
  have him := _hst.1.2.2.1
  have hm : 0 < m := _hst.1.2.2.2.1
  have hδ : δ ∈ Set.Ioo 0 1 := (nonnegative_boundary_proportions bd him).1
  obtain ⟨_, hfrac, hK, hN⟩ := finite_boundary_proportions h bd _hn _hst _hr _hdev
  obtain ⟨i, d, hd, hs, hspan, _⟩ := exists_spanOne_nonnegativeLukaWeights bd
  obtain ⟨y, hy, hypos⟩ := exists_compressed_luka_rows h hd hs
  let w := nonnegativeLukaWeights θ
  let c := boundaryStep_compressWeights (boundaryStep_nonnegativeLukaWeights bd) hd hs
  let V := variance (stepIntegerMeasure bd.law)
  let W := variance (stepIntegerMeasure c.law)
  let μ := mean (stepIntegerMeasure c.law)
  let rc := if FiniteSecondMoment bd.law then
    fun l : ℕ => Real.sqrt ((l : ℝ) * W / 2)
    else fun l : ℕ => r l / ((d : ℝ) * lukaNonleafMass bd.law ^ (1 / α))
  let s := if FiniteSecondMoment bd.law then (d : ℝ) * Real.sqrt (δ * W / V)
    else m ^ (-1 / α)
  let pin := lam / δ / s
  let Q := centeredStableBridgeLaw α pin
  have hcf := finiteSecondMoment_compressed_nonleaf_iff bd hd hs
  change FiniteSecondMoment c.law ↔ FiniteSecondMoment bd.law at hcf
  have ⟨hsc, hrc⟩ := boundaryStableStep_and_norming_compressed bd _hst _hr hd hs
  have hrc' : StableNorming c.law α (boundarySlowFactor c.law α) rc := hrc
  have ⟨hs0, hratio⟩ := tendsto_compressed_luka_scale bd _hst _hr hd hs _hn hfrac
  change 0 < s at hs0
  change Tendsto (fun j => (d : ℝ) * rc (N j) / T j) atTop (𝓝 s) at hratio
  obtain ⟨hpath, hjumps, hsq⟩ := compressed_luka_bridge_limits h bd _hn him _hr.1 _hdev hd hs hspan
    y hy hypos hN rc hs0 hratio hsc hrc'
  let p (j : ℕ) : 0 < normalizer w (N j) (K j - 1) :=
    (lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1
      (lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2)).1
  let S (j : ℕ) := (d : ℝ) * positiveRowScale (rc (N j))
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hS (j : ℕ) : 0 < S j := by
    apply mul_pos hdR
    unfold positiveRowScale
    split <;> positivity
  have hrcTop : Tendsto (fun j => rc (N j)) atTop atTop := hrc'.1.comp hN
  have hStop : Tendsto S atTop atTop :=
    (hrcTop.const_mul_atTop hdR).congr' (by
      filter_upwards [hrcTop.eventually_gt_atTop 0] with j hj
      change 0 < rc (N j) at hj
      simp [S, positiveRowScale, hj])
  have hratioS : Tendsto (fun j => S j / T j) atTop (𝓝 s) :=
    hratio.congr' (by
      filter_upwards [hrcTop.eventually_gt_atTop 0] with j hj
      change 0 < rc (N j) at hj
      simp [S, positiveRowScale, hj])
  have hp := tendsto_nonleaf_path_of_compressed hd hs hy hypos p (fun j => rc (N j)) hrcTop hpath
  have hyfrac := tendsto_compressed_endpoint_fraction h _hn bd him hd hs hy hfrac hK
  have hsize : Tendsto (fun j => (n j : ℝ) / T j ^ 2) atTop
      (𝓝 (if FiniteSecondMoment bd.law then 2 / V else 0)) :=
    (length_div_norming_sq bd _hst _hr).comp _hn
  let shift (j : ℕ) := (K j : ℝ) + 2 * i * d * y j + (N j : ℝ) * (i : ℝ) ^ 2
  let shiftLimit := 1 - δ + 2 * i * d * (δ * μ) + δ * (i : ℝ) ^ 2
  have hshift : Tendsto (fun j => shift j / (n j : ℝ)) atTop (𝓝 shiftLimit) := by
    have hh := (hK.add (hyfrac.const_mul (2 * i * (d : ℝ)))).add
      (hfrac.mul_const ((i : ℝ) ^ 2))
    refine hh.congr fun j => ?_
    dsimp [shift, N]
    ring
  have hshiftT (v : ℝ) (hv : Tendsto (fun j => (n j : ℝ) / T j ^ 2) atTop (𝓝 v)) :
      Tendsto (fun j => shift j / T j ^ 2) atTop (𝓝 (shiftLimit * v)) := by
    refine (hshift.mul hv).congr' ?_
    filter_upwards [_hn.eventually_gt_atTop 0] with j hj
    have hj' : (0 : ℝ) < n j := Nat.cast_pos.mpr hj
    rw [div_mul_div_comm, mul_comm (↑(n j) : ℝ), mul_div_mul_right _ _ hj'.ne']
  have hmapPure (x : ℝ) (F : ℝ → ℝ) (hF : Measurable F) :
      (pmfProbability (PMF.pure x)).map F = pmfProbability (PMF.pure (F x)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map F (PMF.pure x).toMeasure = (PMF.pure (F x)).toMeasure
    rw [PMF.toMeasure_map _ _ hF, PMF.pure_map]
  by_cases hf : FiniteSecondMoment bd.law
  · let lukaBoundaryProbability : IsProbabilityMeasure (stepIntegerMeasure bd.law) :=
      stepIntegerMeasure_isProbability bd.law
    have hαeq : α = 2 :=
       _hst.1.2.2.2.2.eq_two_of_integrable_sq
        (stepIntegerMeasure_natural bd.law) hf
    have hα2 : α = 2 := hαeq
    have hV : 0 < V := variance_pos_of_norming _hr hf
    have hW : 0 < W := variance_pos_of_norming hrc' (hcf.mpr hf)
    have hsize' : Tendsto (fun j => (n j : ℝ) / T j ^ 2) atTop (𝓝 (2 / V)) := by
      simpa only [hf, ↓reduceIte] using hsize
    have ⟨hGauss, hShift⟩ := gaussian_scale_constants bd him hf hd hs
    change δ * ((d : ℝ) ^ 2 * W) + (1 - δ) / δ = (V + m ^ 2 - m) / m at hGauss
    change δ * ((d : ℝ) * μ) ^ 2 + (1 - δ) + 2 * i * d * (δ * μ) + δ * (i : ℝ) ^ 2 =
      (1 - δ) / δ at hShift
    have hsSq : s ^ 2 = (d : ℝ) ^ 2 * (δ * W / V) := by
      simp only [s, hf, ↓reduceIte, mul_pow]
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg hδ.1.le hW.le) hV.le)]
    have hR : R = (V + m ^ 2 - m) / V := by
      simp only [R, lukaBoundaryVarianceFactor, hf, ↓reduceIte]
      change 1 + (m ^ 2 - m) / V = _
      field_simp
      ring
    let C := Real.sqrt (2 * R / m)
    have hCeq : 2 * R / m = (Real.sqrt 2 * s) ^ 2 + (2 / V) * ((1 - δ) * δ) / δ ^ 2 := by
      rw [hR, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsSq]
      calc
        _ = (2 / V) * ((V + m ^ 2 - m) / m) := by ring
        _ = _ := by rw [← hGauss]; field_simp [hV.ne', hδ.1.ne']
    have hCpos : 0 < C := Real.sqrt_pos.mpr (by
      rw [hCeq]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hs0))
        (div_nonneg (mul_nonneg (div_nonneg (by norm_num) hV.le)
          (mul_nonneg (sub_nonneg.mpr hδ.2.le) hδ.1.le)) (sq_nonneg _)))
    have hRnn : 0 ≤ R := by
      have hh := Real.sqrt_pos.mp hCpos
      by_contra! hneg
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)) hh
    let S₂ (j : ℕ) := Real.sqrt 2 * S j
    have hS₂ (j : ℕ) : 0 < S₂ j := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hS j)
    have hratio₂ : Tendsto (fun j => S₂ j / T j) atTop (𝓝 (Real.sqrt 2 * s)) :=
      hratioS.const_mul _ |>.congr fun j => (mul_div_assoc _ _ _).symm
    have hpin : Q = bridgeD (NNReal.sqrt 2) := by simp [Q, hα2, centeredStableBridgeLaw_two]
    have hscaled : (Q.map (mulPath (Real.sqrt 2)⁻¹)) = bridgeD 1 := by
      let z : ℝ≥0 := ⟨(Real.sqrt 2)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg 2)⟩
      have hz : z * NNReal.sqrt 2 = 1 := by
        apply NNReal.coe_injective
        rw [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_ofNat, NNReal.coe_one]
        exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      rw [hpin, map_mulPath_bridgeD _ _ (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
      exact congrArg bridgeD hz
    have hp₂ := tendsto_luka_map_mulPath hp (b := fun _ => (Real.sqrt 2)⁻¹)
      (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne') tendsto_const_nhds
    rw [hscaled] at hp₂
    have hp₂' : Tendsto (fun j => pmfProbability ((law w (N j) (K j - 1) (p j)).map
        (fun a => movingWalkPath (K j - 1) (S₂ j) (N j) (extendIncrements a.val))))
        atTop (𝓝 (bridgeD 1)) := by
      refine hp₂.congr fun j => ?_
      let lukaBoundaryNonleafMeasurable : MeasurableSpace (Bridge (N j) (K j - 1)) := ⊤
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map _ (PMF.toMeasure _) = _
      rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
        Measure.map_map (measurable_mulPath _) (measurable_of_countable _),
        PMF.toMeasure_map _ _ (measurable_of_countable _)]
      congr 2
      funext a
      rw [movingWalkPath_eq_mulPath (K j - 1) (S₂ j) (hS j).ne']
      have hscale : S j / S₂ j = (Real.sqrt 2)⁻¹ := by
        dsimp [S₂]
        field_simp [(hS j).ne']
      rw [hscale]
      rfl
    have hPath := lukaPathLimit_gaussian_components h _hn hδ hfrac hK hN hT
      (fun j => (hS₂ j).ne') hratio₂ hsize' (div_nonneg (by norm_num) hV.le)
      hCpos ((Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hRnn) hm.le)).trans hCeq) p hp₂'
    have hE : E.map (mulPath (Real.sqrt R)) = standardExcursionD.map (mulPath C) := by
      simpa only [E, hα2] using lukaDurationExcursion_two_scaled hm hRnn lam δ
    refine ⟨hE.symm ▸ hPath, ?_⟩
    simp only [hα2, ↓reduceIte]
    have hsq' := hsq
    simp only [hα2, ↓reduceIte, boundarySquareCorrection, hcf.mpr hf] at hsq'
    have hSquare := lukaSquareLawLimit_of_compressed h hd hs hy hypos hTpos
      (hrcTop.eventually_gt_atTop 0) (hratio.pow 2) (hshiftT (2 / V) hsize') hsq'
    have hConst : s ^ 2 * (2 + 2 * (μ ^ 2 / W)) + shiftLimit * (2 / V) = 2 * R / m := by
      rw [hsSq, hR]
      have hGauss' : δ * ((d : ℝ) ^ 2 * W) + (1 - δ) / δ = (V + m ^ 2 - m) / m := hGauss
      have hShift' : δ * (d : ℝ) ^ 2 * μ ^ 2 + shiftLimit = (1 - δ) / δ := by
        convert hShift using 1
        simp only [shiftLimit]
        ring
      have he : δ * ((d : ℝ) ^ 2 * W) + (δ * (d : ℝ) ^ 2 * μ ^ 2 + shiftLimit) =
          (V + m ^ 2 - m) / m := by rw [hShift', hGauss']
      calc
        _ = (2 / V) * (δ * ((d : ℝ) ^ 2 * W) + (δ * (d : ℝ) ^ 2 * μ ^ 2 + shiftLimit)) := by
          field_simp [hV.ne', hW.ne']
          ring
        _ = _ := by rw [he]; ring
    rw [hmapPure _ _ (by fun_prop), hConst] at hSquare
    exact hSquare
  · have hR : R = 1 := by simp [R, lukaBoundaryVarianceFactor, hf]
    have hspin : s = m ^ (-1 / α) := by simp [s, hf]
    have hpin : pin = m ^ (1 / α) * lam / δ := by
      rw [show pin = lam / δ / s from rfl, hspin, show -1 / α = -(1 / α) by ring, Real.rpow_neg hm.le]
      rw [div_inv_eq_mul, mul_div_assoc]
      ring
    have hE : E = Q.map (fun f => mulPath s (vervaatD f)) := by
      simp only [E, lukaDurationExcursion, Q, hpin, hspin, δ]
    have hE' : E.map (mulPath (Real.sqrt R)) = E := by
      rw [hR, Real.sqrt_one]
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (mulPath 1) (E : Measure (D 1 ℝ)) = _
      rw [show mulPath (T := 1) (1 : ℝ) = id by
        funext f
        apply BGW.Skorokhod.ext
        intro t
        exact one_mul _, Measure.map_id]
    have hsize' : Tendsto (fun j => (n j : ℝ) / T j ^ 2) atTop (𝓝 0) := by
      simpa only [hf, ↓reduceIte] using hsize
    have hsmall : Tendsto (fun j => (n j : ℝ) / S j ^ 2) atTop (𝓝 0) := by
      have hh := hsize'.div (hratioS.pow 2) (sq_pos_of_pos hs0).ne'
      rw [zero_div] at hh
      refine hh.congr' ?_
      filter_upwards [hTpos] with j hj
      change ((n j : ℝ) / T j ^ 2) / ((S j / T j) ^ 2) = _
      field_simp [(hS j).ne', hj.ne']
    have hPath := lukaPathLimit_of_negligible_mask h _hn hδ hfrac hK hN S hS hStop hsmall
      hα p hp
    have hScaled := lukaPathLimit_rescale h hTpos hs0.ne' hratioS hPath
    have hcomp : (Q.map vervaatD).map (mulPath s) = E := by
      rw [hE]
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map (measurable_mulPath _) measurable_vervaatD
    refine ⟨by rwa [hE', ← hcomp], ?_⟩
    have hsh := hshiftT 0 hsize'
    rw [mul_zero] at hsh
    have hSquare := lukaSquareLawLimit_of_compressed h hd hs hy hypos hTpos
      (hrcTop.eventually_gt_atTop 0) (hratio.pow 2) hsh hsq
    by_cases htwo : α = 2
    · simp only [htwo, ↓reduceIte]
      simp only [htwo, ↓reduceIte, boundarySquareCorrection, (not_congr hcf).mpr hf, mul_zero,
        add_zero] at hSquare
      rw [hmapPure _ _ (by fun_prop)] at hSquare
      have hval : s ^ 2 * 2 = 2 * R / m := by
        rw [hR, hspin, htwo, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hm.le,
          ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hm.le]
        ring
      rwa [hval] at hSquare
    · simp only [htwo, ↓reduceIte] at hSquare ⊢
      obtain ⟨hsum, hmaps⟩ := scaled_vervaat_squaredJumps_law s (hjumps htwo)
      rw [← hE] at hsum hmaps
      have he : (Q.map jumpSquareSum).map (fun x => s ^ 2 * x + 0) = E.map jumpSquareSum := by
        simpa only [add_zero] using hmaps.symm
      exact ⟨hsum, he ▸ hSquare⟩

end BiconditionedTreesMaps
