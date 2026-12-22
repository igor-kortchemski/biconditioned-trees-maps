module

public import BiconditionedTreesMaps.Defs.MapsIIBoundary
public import BiconditionedTreesMaps.Proofs.MapsTransfer
public import BiconditionedTreesMaps.Proofs.LukaNegative
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxScaling

/-! Gaussian boundary normalization and its map transfer. -/

public section

set_option autoImplicit false

open BGW.MetricMeasure BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.ContinuumTrees.BrownianD
open Filter MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal Topology

namespace BiconditionedTreesMaps.MapsStable

open MapsTransfer LukaBoundary

/-- Convert a Gaussian excursion and square-sum limit at a common reference scale to
the normalization used by the Brownian map transfer. -/
theorem brownianData_of_gaussian {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    {C : ℝ} (hC : 0 < C)
    (hp : LukaPathLimit θ n K h (fun j => Real.sqrt (u j))
      (standardExcursionD.map (mulPath (Real.sqrt C))))
    (hq : LukaSquareLimit θ n K h u C) :
    BrownianData (fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2)
      (fun _ x => wordProfile x.val.val.val) (fun j => C * positiveRowScale (u j)) := by
  let w (j : ℕ) := C * positiveRowScale (u j)
  have hwEq : ∀ᶠ j in atTop, w j = C * u j := by
    filter_upwards [hu.eventually_gt_atTop 0] with j hj
    simp [w, positiveRowScale, hj]
  have hw : Tendsto w atTop atTop := (hu.const_mul_atTop hC).congr' (hwEq.mono fun _ h => h.symm)
  have hpos := hw.eventually_gt_atTop 0
  have hratio : Tendsto (fun j => Real.sqrt (u j) / Real.sqrt (w j)) atTop
      (𝓝 (Real.sqrt C)⁻¹) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hwEq, hu.eventually_gt_atTop 0] with j he hj
    rw [he, Real.sqrt_mul hC.le, div_mul_eq_div_div_swap,
      div_self (Real.sqrt_pos.2 hj).ne', one_div]
  have hCs := Real.sqrt_pos.2 hC
  have hpath := lukaPathLimit_rescale h (hpos.mono fun _ hj => Real.sqrt_pos.2 hj)
    (inv_ne_zero hCs.ne') hratio hp
  have he : (standardExcursionD.map (mulPath (Real.sqrt C))).map
      (mulPath (Real.sqrt C)⁻¹) = standardExcursionD := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_mulPath _) (measurable_mulPath _)]
    have hid : mulPath (T := 1) (Real.sqrt C)⁻¹ ∘ mulPath (Real.sqrt C) = id := by
      funext f
      apply BGW.Skorokhod.ext
      intro t
      change (Real.sqrt C)⁻¹ * (Real.sqrt C * f t) = f t
      rw [← mul_assoc, inv_mul_cancel₀ hCs.ne', one_mul]
    rw [hid, Measure.map_id]
  rw [he] at hpath
  refine brownianData_of_lukaLimits h hw hpath ⟨hpos, ?_⟩
  intro δ hδ
  refine (hq.2 (δ * C) (mul_pos hδ hC)).congr' ?_
  filter_upwards [hwEq, hu.eventually_gt_atTop 0, hpos] with j hj huj hwj
  congr 1
  ext x
  change (δ * C < |lukaSquares x.val.val.val / positiveRowScale (u j) - C|) ↔
    δ < |lukaSquares x.val.val.val / positiveRowScale (w j) - 1|
  rw [positiveRowScale, ite_eq_left huj, positiveRowScale, ite_eq_left hwj, hj,
    mul_comm C (u j), ← div_div]
  have hdiv : lukaSquares x.val.val.val / u j / C - 1 =
      (lukaSquares x.val.val.val / u j - C) / C := by
    rw [sub_div, div_self hC.ne']
  rw [hdiv, abs_div, abs_of_pos hC, lt_div_iff₀ hC]

/-- The factorial moment of a finite-variance boundary offspring law. -/
theorem boundary_factorialMoment {p : PMF ℕ} (hf : FiniteSecondMoment p)
    (hi : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure p)) :
    (∫ z : ℤ, (z : ℝ) * ((z : ℝ) - 1) ∂stepIntegerMeasure p) =
      variance (stepIntegerMeasure p) + mean (stepIntegerMeasure p) ^ 2 -
        mean (stepIntegerMeasure p) := by
  let mapsStableIntegerProbability := LukaBoundaryCompress.stepIntegerMeasure_isProbability p
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure p) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hf
  have hv := ProbabilityTheory.variance_eq_sub hmem
  rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable] at hv
  simp only [Pi.pow_apply] at hv
  have he : (fun z : ℤ => (z : ℝ) * ((z : ℝ) - 1)) =
      (fun z : ℤ => (z : ℝ) ^ 2) - (fun z : ℤ => (z : ℝ)) := by
    funext z
    simp only [Pi.sub_apply]
    ring
  rw [he]
  change (∫ z : ℤ, (z : ℝ) ^ 2 - (z : ℝ) ∂stepIntegerMeasure p) = _
  rw [integral_sub hf hi]
  change _ = (∫ z : ℤ, ((z : ℝ) - mean (stepIntegerMeasure p)) ^ 2 ∂stepIntegerMeasure p) +
    mean (stepIntegerMeasure p) ^ 2 - mean (stepIntegerMeasure p)
  unfold mean
  rw [hv]
  ring

/-- The Gaussian square-limit constant in Theorem 4.4 (i) is positive. -/
theorem boundaryGaussianConstant_pos {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (b : BoundaryStep θ ρ)
    {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hs : BoundaryStableStep b.law α L) (hr : StableNorming b.law α L r) :
    0 < 2 * lukaBoundaryVarianceFactor b.law / mean (stepIntegerMeasure b.law) := by
  have hm := hs.1.2.2.2.1
  by_cases hf : FiniteSecondMoment b.law
  · have hV := variance_pos_of_norming hr hf
    obtain ⟨i, d, hd, hn, _, _⟩ := LukaBoundaryCompress.exists_spanOne_nonnegativeLukaWeights b
    have he := (gaussian_scale_constants b hs.1.2.2.1 hf hd hn).1
    have hδ := (nonnegative_boundary_proportions b hs.1.2.2.1).1
    rw [lukaBoundaryVarianceFactor, ite_eq_left hf]
    have hratio : 0 < (variance (stepIntegerMeasure b.law) + mean (stepIntegerMeasure b.law) ^ 2 -
        mean (stepIntegerMeasure b.law)) / mean (stepIntegerMeasure b.law) := by
      rw [← he]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hδ.1.le (mul_nonneg (sq_nonneg _) (by
        unfold BGW.Probability.RandomWalk.variance
        exact integral_nonneg fun _ => sq_nonneg _)))
        (div_pos (sub_pos.mpr hδ.2) hδ.1)
    have hpos := (div_pos_iff_of_pos_right hm).mp hratio
    apply div_pos _ hm
    apply mul_pos (by norm_num)
    have heq : 1 + (mean (stepIntegerMeasure b.law) ^ 2 - mean (stepIntegerMeasure b.law)) /
        variance (stepIntegerMeasure b.law) =
        (variance (stepIntegerMeasure b.law) + mean (stepIntegerMeasure b.law) ^ 2 -
          mean (stepIntegerMeasure b.law)) / variance (stepIntegerMeasure b.law) := by
      field_simp [hV.ne']
      ring
    rw [heq]
    exact div_pos hpos hV
  · rw [lukaBoundaryVarianceFactor, ite_eq_right hf]
    positivity

/-- An asymptotically equivalent positive fourth-power scale preserves the map limit. -/
theorem tendsto_boltzmannMapLaw_rpow_of_ratio {B : MapLaw}
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (hZ : ∀ᶠ j in atTop, 0 < mapPartition q (n j) (K j))
    {v w : ℕ → ℝ} (hv : ∀ᶠ j in atTop, 0 < v j) (hw : ∀ᶠ j in atTop, 0 < w j)
    (hr : Tendsto (fun j => w j / v j) atTop (𝓝 1))
    (h : Tendsto (fun j => boltzmannMapLaw q (n j) (K j) (v j ^ (-(1 : ℝ) / 4)))
      atTop (𝓝 B)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j) (w j ^ (-(1 : ℝ) / 4)))
      atTop (𝓝 B) := by
  let e : ℝ := -(1 : ℝ) / 4
  let s (j : ℕ) : Set.Ioi (0 : ℝ) :=
    ⟨positiveRowScale ((w j / v j) ^ e), by
      change 0 < positiveRowScale ((w j / v j) ^ e)
      unfold positiveRowScale
      split
      · assumption
      · exact zero_lt_one⟩
  have hs : Tendsto (fun j => (s j : ℝ)) atTop (𝓝 1) := by
    have hh := hr.rpow_const (p := e) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hh
    refine hh.congr' ?_
    filter_upwards [hv, hw] with j hj hj'
    exact (ite_eq_left (Real.rpow_pos_of_pos (div_pos hj' hj) e)).symm
  refine (tendsto_scale_laws h s hs).congr' ?_
  filter_upwards [hZ, hv, hw] with j hz hj hj'
  have hvp : 0 < v j ^ e := Real.rpow_pos_of_pos hj _
  have hwp : 0 < w j ^ e := Real.rpow_pos_of_pos hj' _
  have he : (s j : ℝ) * v j ^ e = w j ^ e := by
    change positiveRowScale ((w j / v j) ^ e) * v j ^ e = _
    rw [positiveRowScale, ite_eq_left (Real.rpow_pos_of_pos (div_pos hj' hj) e),
      Real.div_rpow hj'.le hj.le, div_mul_cancel₀ _ hvp.ne']
  rw [boltzmannMapLaw_eq_scaledSamplingLaw q _ _ hz hvp,
    boltzmannMapLaw_eq_scaledSamplingLaw q _ _ hz hwp]
  let p := boltzmannMapPMF q (n j) (K j) hz
  let g (M : MapsRootedCell (n j) (K j)) :=
    MeasuredGHSpace.scale (v j ^ e) hvp (mapSpace M.val)
  let k := MeasuredGHSpace.scale (s j).val (s j).property
  have heq : (p.map g).map k =
      p.map (fun M => MeasuredGHSpace.scale (w j ^ e) hwp (mapSpace M.val)) := by
    rw [PMF.map_comp]
    congr 1
    funext M
    refine (scale_mul _ _ (s j).property hvp _).trans ?_
    have hcongr {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a = b) :
        MeasuredGHSpace.scale a ha (mapSpace M.val) = MeasuredGHSpace.scale b hb (mapSpace M.val) := by
      subst b
      rfl
    exact hcongr _ _ he
  exact ProbabilityMeasure.toMeasure_injective
    ((PMF.toMeasure_map k (p.map g) (MeasuredGHSpace.measurable_scale _ _)).trans
      (congrArg PMF.toMeasure heq))

end BiconditionedTreesMaps.MapsStable
