module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryTilt
import Mathlib.Analysis.Convex.Deriv

/-! Monotone density at zero for differentiable generating-function remainders. -/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace BiconditionedTreesMaps.LukaBoundary

private theorem power_secant_tendsto (α : ℝ) :
    Tendsto (fun c : ℝ => (c ^ α - 1) / (c - 1)) (𝓝[≠] 1) (𝓝 α) := by
  have h := Real.hasDerivAt_rpow_const (x := 1) (p := α) (Or.inl one_ne_zero)
  have hh := hasDerivAt_iff_tendsto_slope.mp h
  simp only [Real.one_rpow, mul_one] at hh
  exact hh.congr fun c => by simp [slope_def_field]

private theorem scale_tendsto_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ => c * u) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Continuous (fun u : ℝ => c * u) := by fun_prop
    simpa only [mul_zero] using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  · have hmem : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
    exact hmem.mono fun _ hu => mul_pos hc hu

/-- A positive, differentiable convex remainder that varies regularly at zero has
logarithmic derivative asymptotic to its index. -/
theorem tendsto_mul_derivative_div_remainder {R D : ℝ → ℝ} {a α : ℝ} (ha : 0 < a)
    (hconv : ConvexOn ℝ (Ioo 0 a) R)
    (hderiv : ∀ u ∈ Ioo 0 a, HasDerivAt R (D u) u)
    (hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < R u)
    (hreg : ∀ c : ℝ, 0 < c →
      Tendsto (fun u => R (c * u) / R u) (𝓝[>] 0) (𝓝 (c ^ α))) :
    Tendsto (fun u => u * D u / R u) (𝓝[>] 0) (𝓝 α) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    have hc : ∀ᶠ c in 𝓝[<] (1 : ℝ), c ∈ Ioo 0 1 ∧ l < (c ^ α - 1) / (c - 1) :=
      (show ∀ᶠ c in 𝓝[<] (1 : ℝ), c ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).and
        (((power_secant_tendsto α).mono_left (nhdsWithin_mono _ fun _ h => ne_of_lt h)).eventually
          (lt_mem_nhds hl))
    obtain ⟨c, hc, hcl⟩ := hc.exists
    have hlim := ((hreg c hc.1).sub_const 1).div_const (c - 1)
    have hsc : ∀ᶠ u : ℝ in 𝓝[>] 0, c * u ∈ Ioo 0 a :=
      (scale_tendsto_nhdsGT hc.1).eventually (Ioo_mem_nhdsGT ha)
    filter_upwards [Ioo_mem_nhdsGT ha, hsc, hpos, hlim.eventually (lt_mem_nhds hcl)]
      with u hu hcu hRu hlu
    have hlt : c * u < u := mul_lt_of_lt_one_left hu.1 hc.2
    have hs := hconv.slope_le_of_hasDerivAt hcu hu hlt (hderiv u hu)
    rw [slope_def_field] at hs
    have he : (R (c * u) / R u - 1) / (c - 1) =
        u * ((R u - R (c * u)) / (u - c * u)) / R u := by
      rw [show u - c * u = u * (1 - c) by ring]
      field_simp [hRu.ne', sub_ne_zero.mpr hc.2.ne, (sub_pos.mpr hc.2).ne', hu.1.ne']
      ring
    exact hlu.trans_le (he ▸ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hu.1.le) hRu.le)
  · intro b hb
    have hc : ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c ∧ (c ^ α - 1) / (c - 1) < b :=
      (show ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c from self_mem_nhdsWithin).and
        (((power_secant_tendsto α).mono_left (nhdsWithin_mono _ fun _ h => ne_of_gt h)).eventually
          (gt_mem_nhds hb))
    obtain ⟨c, hc, hcb⟩ := hc.exists
    have hc0 : 0 < c := zero_lt_one.trans hc
    have hlim := ((hreg c hc0).sub_const 1).div_const (c - 1)
    have hsc : ∀ᶠ u : ℝ in 𝓝[>] 0, c * u ∈ Ioo 0 a :=
      (scale_tendsto_nhdsGT hc0).eventually (Ioo_mem_nhdsGT ha)
    filter_upwards [Ioo_mem_nhdsGT ha, hsc, hpos, hlim.eventually (gt_mem_nhds hcb)]
      with u hu hcu hRu huv
    have hlt : u < c * u := lt_mul_of_one_lt_left hu.1 hc
    have hs := hconv.le_slope_of_hasDerivAt hu hcu hlt (hderiv u hu)
    rw [slope_def_field] at hs
    have he : (R (c * u) / R u - 1) / (c - 1) =
        u * ((R (c * u) - R u) / (c * u - u)) / R u := by
      rw [show c * u - u = u * (c - 1) by ring]
      field_simp [hRu.ne', (sub_pos.mpr hc).ne', hu.1.ne']
    exact (he.symm ▸ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hu.1.le) hRu.le).trans_lt huv

/-- Regular variation of the derivative of a convex remainder at zero. -/
theorem tendsto_derivative_ratio {R D : ℝ → ℝ} {a α : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hconv : ConvexOn ℝ (Ioo 0 a) R)
    (hderiv : ∀ u ∈ Ioo 0 a, HasDerivAt R (D u) u)
    (hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < R u)
    (hreg : ∀ c : ℝ, 0 < c →
      Tendsto (fun u => R (c * u) / R u) (𝓝[>] 0) (𝓝 (c ^ α)))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u => D (c * u) / D u) (𝓝[>] 0) (𝓝 (c ^ (α - 1))) := by
  have hA := tendsto_mul_derivative_div_remainder ha hconv hderiv hpos hreg
  have hAc := hA.comp (scale_tendsto_nhdsGT hc)
  have ht := ((hAc.div hA hα.ne').mul (hreg c hc)).div_const c
  rw [div_self hα.ne', one_mul, ← Real.rpow_sub_one hc.ne'] at ht
  have hD : ∀ᶠ u in 𝓝[>] (0 : ℝ), D u ≠ 0 := by
    filter_upwards [hA.eventually (eventually_ne_nhds hα.ne')] with u hu hzero
    exact hu (by simp [hzero])
  refine ht.congr' ?_
  filter_upwards [hpos, (scale_tendsto_nhdsGT hc).eventually hpos, hD, self_mem_nhdsWithin]
    with u hR hRc hDu (hu : 0 < u)
  change (((c * u * D (c * u) / R (c * u)) / (u * D u / R u)) *
    (R (c * u) / R u)) / c = _
  field_simp [hR.ne', hRc.ne', hDu, hc.ne', hu.ne']

end BiconditionedTreesMaps.LukaBoundary
