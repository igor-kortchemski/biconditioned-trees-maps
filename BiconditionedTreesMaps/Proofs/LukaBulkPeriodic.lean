module

public import BiconditionedTreesMaps.Proofs.LukaBulkTransfer
public import BiconditionedTreesMaps.Proofs.LukaBulkSquareCompression

/-! The bulk bridge theorem for arbitrary support lattices. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaBulk

open BulkLLT

namespace LatticeCompression

variable {w : ℕ → ℝ≥0} (c : LatticeCompression w)

/-- Theorem 3.2 (i) and Proposition A.1 after maximal-span compression. -/
theorem bulkLimits_periodic (c : LatticeCompression w) {b γ : ℝ} (hb : InteriorTilt w b)
    (hbm : tiltMean w b = γ) (hlower : (leastPositiveDegree w : ℝ) < γ)
    (hupper : ENNReal.ofReal γ < upperTiltMean w)
    (N x : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hrate : Tendsto (fun j => (x j : ℝ) / (max (N j) 1 : ℕ)) atTop (𝓝 γ))
    (hpos : ∀ j, 0 < WeightedBridge.normalizer w (N j) (x j)) :
    (∀ᶠ j in atTop, 0 < (N j : ℝ) * tiltedVariance w b) ∧
      Tendsto (fun j => bulkPathAt w b (N j) (x j) (hpos j)) atTop (𝓝 (BrownianD.bridgeD 1)) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun j => bulkSquareErrorAt w b δ (N j) (x j) (hpos j))
        atTop (𝓝 0) := by
  classical
  let y (j : ℕ) := (c.exists_compressed_endpoint (hpos j)).choose
  have hxy (j : ℕ) : x j = N j * c.i + c.h * y j :=
    (c.exists_compressed_endpoint (hpos j)).choose_spec.1
  have hu (j : ℕ) : 0 < WeightedBridge.normalizer c.u (N j) (y j) :=
    (c.exists_compressed_endpoint (hpos j)).choose_spec.2
  have hγ : 0 < γ := by
    have hi : (0 : ℝ) ≤ leastPositiveDegree w := by positivity
    linarith
  let γu := (γ - c.i) / c.h
  have hi : (c.i : ℝ) < γ := by rwa [← c.hi]
  have hhR : (0 : ℝ) < c.h := by exact_mod_cast c.hh
  have hγu : 0 < γu := div_pos (sub_pos.mpr hi) hhR
  have hw : ∃ k, 0 < w k := by
    obtain ⟨k, hk⟩ := exists_pos_weight_of_weightSpanOne c.hspan
    exact ⟨c.i + c.h * k, by simpa [c.hu] using hk⟩
  have hiS : c.i ∈ {k : ℕ | w k ≠ 0} := by
    rw [← c.hi]
    exact Nat.sInf_mem (by obtain ⟨k, hk⟩ := hw; exact ⟨k, hk.ne'⟩)
  have hu0 : 0 < c.u 0 := by simpa only [c.hu, Nat.add_zero, Nat.mul_zero] using pos_iff_ne_zero.mpr hiS
  have hleast : leastPositiveDegree c.u = 0 := by
    apply le_antisymm
    · exact Nat.sInf_le hu0.ne'
    · exact Nat.zero_le _
  have hlowerU : (leastPositiveDegree c.u : ℝ) < γu := by
    rw [hleast, Nat.cast_zero]
    exact hγu
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp hupper
  have hqmean : γ < tiltMean w q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hγ.le).mp hq
  have hqU : γu < tiltMean c.u (q ^ c.h) := by
    rw [c.tiltMean_pow q.property]
    exact (div_lt_div_iff_of_pos_right hhR).mpr (sub_lt_sub_right hqmean c.i)
  have hupperU : ENNReal.ofReal γu < upperTiltMean c.u := by
    apply lt_iSup_iff.mpr
    have hqUpos : 0 < tiltMean c.u (q ^ c.h) := hγu.trans hqU
    exact ⟨⟨q ^ c.h, c.interiorTilt_pow q.property⟩,
      (ENNReal.ofReal_lt_ofReal_iff hqUpos).mpr hqU⟩
  have hbmU : tiltMean c.u (b ^ c.h) = γu := by
    rw [c.tiltMean_pow hb, hbm]
  obtain ⟨z, hz, hzrate⟩ := exists_compatible_bulk c.hspan (c.interiorTilt_pow hb)
    hbmU hγu hu0
  have hyrate : Tendsto (fun j => (y j : ℝ) / (max (N j) 1 : ℕ)) atTop (𝓝 γu) := by
    have hh := (hrate.sub_const c.i).div_const c.h
    refine hh.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    rw [max_eq_left hj, hxy j]
    push_cast
    field_simp [hhR.ne']
    ring
  obtain ⟨hscale, hpath, hsquare⟩ := bulkLimits_reindex c.u z hz γu (b ^ c.h) c.hspan
    (c.interiorTilt_pow hb) hbmU hlowerU hupperU hzrate N y hN hyrate hu
  have hscaleW : ∀ᶠ j in atTop, 0 < (N j : ℝ) * tiltedVariance w b := by
    filter_upwards [hscale] with j hj
    have heq : (N j : ℝ) * tiltedVariance w b =
        (c.h : ℝ) ^ 2 * ((N j : ℝ) * tiltedVariance c.u (b ^ c.h)) := by
      rw [c.tiltedVariance_pow hb]
      field_simp [hhR.ne']
    rw [heq]
    positivity
  refine ⟨hscaleW, c.bulkPathAt_expand hb N x y hxy hN hpos hu hscale hpath, ?_⟩
  intro δ hδ
  have hxrate : Tendsto (fun j => (x j : ℝ) / N j) atTop (𝓝 γ) := by
    refine hrate.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    rw [max_eq_left hj]
  exact c.bulkSquareErrorAt_expand hb hbm N x y hxy hN hxrate hpos hu hscale hsquare δ hδ

end LatticeCompression

end BiconditionedTreesMaps.LukaBulk
