module

public import BiconditionedTreesMaps.Defs.TreesCoding
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The large-endpoint generating-function hypothesis after removing leaves. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

namespace LukaLarge

private lemma summable_weightPGF_of_lt_weightRadius (w : ℕ → ℝ≥0) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < weightRadius w) :
    Summable (fun k : ℕ => (w k : ℝ) * (r : ℝ) ^ k) := by
  have h := (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => (w k : ℂ))).summable_norm_mul_pow hr
  refine h.congr fun k => ?_
  simp only [FormalMultilinearSeries.ofScalars_norm]
  rw [Complex.norm_real, Real.norm_of_nonneg (w k).coe_nonneg]


/-- Absolute convergence of the generating series at any complex point inside the radius. -/
theorem summable_weightPGF_of_norm_lt_radius (w : ℕ → ℝ≥0) {ρ : ℝ}
    (hρ : 0 < ρ) (hrad : weightRadius w = ENNReal.ofReal ρ) {z : ℂ} (hz : ‖z‖ < ρ) :
    Summable (fun k : ℕ => (w k : ℂ) * z ^ k) := by
  apply Summable.of_norm
  let r : ℝ≥0 := ⟨‖z‖, norm_nonneg z⟩
  have hr : (r : ℝ≥0∞) < weightRadius w := by
    rw [hrad, ← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ‖z‖ < ENNReal.ofReal ρ
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hz
  have h := (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => (w k : ℂ))).summable_norm_mul_pow hr
  refine h.congr fun k => ?_
  simp only [FormalMultilinearSeries.ofScalars_norm]
  rw [norm_mul, norm_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- Shifting the degree index by one does not change the radius of convergence. -/
theorem weightRadius_nonnegativeLukaWeights_eq (θ : ℕ → ℝ≥0) :
    weightRadius (nonnegativeLukaWeights θ) = weightRadius θ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => (θ k : ℂ))
  let q := FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => (nonnegativeLukaWeights θ k : ℂ))
  have hq_norm : ∀ k : ℕ, ‖q k‖ = ‖p (k + 1)‖ := by
    intro k
    simp [p, q, nonnegativeLukaWeights]
  change q.radius = p.radius
  apply le_antisymm
  · by_contra h
    have hlt : p.radius < q.radius := lt_of_not_ge h
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    by_cases hr0 : (r : ℝ) = 0
    · have hr0' : r = 0 := by exact_mod_cast hr0
      subst hr0'
      simp at hr1
    · have hsum_q : Summable (fun k : ℕ => ‖q k‖ * (r : ℝ) ^ k) := q.summable_norm_mul_pow hr2
      have hsum_q' : Summable (fun k : ℕ => ‖q k‖ * (r : ℝ) ^ (k + 1)) := by
        refine (hsum_q.mul_left (r : ℝ)).congr fun k => ?_
        ring
      have hsum_p' : Summable (fun k : ℕ => ‖p (k + 1)‖ * (r : ℝ) ^ (k + 1)) := by
        refine hsum_q'.congr fun k => ?_
        rw [hq_norm k]
      have hsum_p : Summable (fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) :=
        (summable_nat_add_iff (f := fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) 1).mp hsum_p'
      exact (not_le_of_gt hr1) (p.le_radius_of_summable hsum_p)
  · by_contra h
    have hlt : q.radius < p.radius := lt_of_not_ge h
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    by_cases hr0 : (r : ℝ) = 0
    · have hr0' : r = 0 := by exact_mod_cast hr0
      subst hr0'
      simp at hr1
    · have hsum_p : Summable (fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) := p.summable_norm_mul_pow hr2
      have hsum_p' : Summable (fun k : ℕ => ‖p (k + 1)‖ * (r : ℝ) ^ (k + 1)) :=
        (summable_nat_add_iff (f := fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) 1).2 hsum_p
      have hsum_q' : Summable (fun k : ℕ => ‖q k‖ * (r : ℝ) ^ (k + 1)) := by
        refine hsum_p'.congr fun k => ?_
        rw [hq_norm k]
      have hsum_q : Summable (fun k : ℕ => ‖q k‖ * (r : ℝ) ^ k) := by
        have hinv := hsum_q'.mul_left ((r : ℝ)⁻¹)
        refine hinv.congr fun k => ?_
        field_simp [hr0]
        ring
      exact (not_le_of_gt hr1) (q.le_radius_of_summable hsum_q)

/-- A finite positive radius of convergence gives arbitrarily large indices with positive weight. -/
theorem exists_weight_pos_ge_of_weightRadius_eq_ofReal (w : ℕ → ℝ≥0) {ρ : ℝ}
    (hrad : weightRadius w = ENNReal.ofReal ρ) :
    ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ w k ≠ 0 := by
  intro j
  by_contra h
  push Not at h
  have hev : ∀ᶠ k in atTop,
      (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => (w k : ℂ))) k = 0 := by
    filter_upwards [eventually_ge_atTop j] with k hk
    have hwk : (w k : ℂ) = 0 := by exact_mod_cast h k hk
    exact FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℂ hwk
  have htop : weightRadius w = ⊤ := by
    change (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => (w k : ℂ))).radius = ⊤
    exact (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => (w k : ℂ))).radius_eq_top_of_eventually_eq_zero hev
  rw [hrad] at htop
  exact ENNReal.ofReal_ne_top htop

/-- Shifting the weight sequence by one preserves the large-endpoint generating-function
hypothesis, with leading constant divided by the radius. -/
theorem largeEndpointPGF_nonnegativeLukaWeights (θ : ℕ → ℝ≥0) {ρ c α : ℝ}
    (hG : LargeEndpointPGF θ ρ c α) :
    LargeEndpointPGF (nonnegativeLukaWeights θ) ρ (c / ρ) α := by
  obtain ⟨hρ, hc, hα, hrad, hbound, hasymp⟩ := hG
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hrad' : weightRadius (nonnegativeLukaWeights θ) = ENNReal.ofReal ρ := by
    rw [weightRadius_nonnegativeLukaWeights_eq, hrad]
  have hshift : ∀ u : ℂ, ‖u‖ < ρ →
      weightPGF θ u = (θ 0 : ℂ) + u * weightPGF (nonnegativeLukaWeights θ) u := by
    intro u hu
    have hsumθ : Summable (fun k : ℕ => (θ k : ℂ) * u ^ k) :=
      summable_weightPGF_of_norm_lt_radius θ hρ hrad hu
    calc
      weightPGF θ u = ∑' k : ℕ, (θ k : ℂ) * u ^ k := rfl
      _ = (θ 0 : ℂ) * u ^ 0 + ∑' k : ℕ, (θ (k + 1) : ℂ) * u ^ (k + 1) := by
          rw [hsumθ.tsum_eq_zero_add]
      _ = (θ 0 : ℂ) + u * ∑' k : ℕ, (nonnegativeLukaWeights θ k : ℂ) * u ^ k := by
          simp only [pow_zero, mul_one, nonnegativeLukaWeights]
          have htsum : ∑' k : ℕ, (θ (k + 1) : ℂ) * u ^ (k + 1) =
              ∑' k : ℕ, u * ((θ (k + 1) : ℂ) * u ^ k) := by
            apply tsum_congr
            intro k
            rw [pow_succ]
            ring
          rw [htsum, tsum_mul_left]
      _ = (θ 0 : ℂ) + u * weightPGF (nonnegativeLukaWeights θ) u := rfl
  refine ⟨hρ, div_pos hc hρ, hα, hrad', ?_, ?_⟩
  · intro K hK hsub
    let r : ℝ≥0 := ⟨ρ / 2, by linarith⟩
    have hr : (r : ℝ≥0∞) < weightRadius (nonnegativeLukaWeights θ) := by
      rw [hrad', ← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal (ρ / 2) < ENNReal.ofReal ρ
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith)
    have hsumr : Summable (fun k : ℕ => (nonnegativeLukaWeights θ k : ℝ) * (r : ℝ) ^ k) :=
      summable_weightPGF_of_lt_weightRadius _ hr
    let B₁ : ℝ := ∑' k : ℕ, (nonnegativeLukaWeights θ k : ℝ) * (r : ℝ) ^ k
    let K₂ : Set ℂ := K ∩ {z : ℂ | ρ / 2 ≤ ‖z‖}
    have hcl : IsClosed {z : ℂ | ρ / 2 ≤ ‖z‖} :=
      isClosed_le (f := fun _ : ℂ => ρ / 2) (g := fun z : ℂ => ‖z‖)
        continuous_const continuous_norm
    have hK₂ : IsCompact K₂ := hK.inter_right hcl
    have hK₂sub : K₂ ⊆ {z : ℂ | ‖z‖ ≤ ρ ∧ z ≠ (ρ : ℂ)} := fun z hz => hsub hz.1
    obtain ⟨Bθ, hBθ⟩ := hbound K₂ hK₂ hK₂sub
    let Bθ' : ℝ := max Bθ 0
    have hBθ' (z : ℂ) (hzK₂ : z ∈ K₂) (hzlt : ‖z‖ < ρ) : ‖weightPGF θ z‖ ≤ Bθ' :=
      (hBθ z hzK₂ hzlt).trans (le_max_left _ _)
    have hBθ'0 : 0 ≤ Bθ' := le_max_right _ _
    let B₂ : ℝ := (Bθ' + (θ 0 : ℝ)) * (2 / ρ)
    refine ⟨max B₁ B₂, ?_⟩
    intro z hzK hzlt
    by_cases hzsmall : ‖z‖ ≤ (r : ℝ)
    · have hbound_series : Summable (fun k : ℕ => ‖(nonnegativeLukaWeights θ k : ℂ) * z ^ k‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsumr
        rw [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (nonnegativeLukaWeights θ k).coe_nonneg]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzsmall k)
          (nonnegativeLukaWeights θ k).coe_nonneg
      calc
        ‖weightPGF (nonnegativeLukaWeights θ) z‖ =
            ‖∑' k : ℕ, (nonnegativeLukaWeights θ k : ℂ) * z ^ k‖ := rfl
        _ ≤ ∑' k : ℕ, ‖(nonnegativeLukaWeights θ k : ℂ) * z ^ k‖ :=
            norm_tsum_le_tsum_norm hbound_series
        _ ≤ ∑' k : ℕ, (nonnegativeLukaWeights θ k : ℝ) * (r : ℝ) ^ k := by
            refine hbound_series.tsum_le_tsum (fun k => ?_) hsumr
            rw [norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (nonnegativeLukaWeights θ k).coe_nonneg]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzsmall k)
              (nonnegativeLukaWeights θ k).coe_nonneg
        _ = B₁ := rfl
        _ ≤ max B₁ B₂ := le_max_left _ _
    · have hzK₂ : z ∈ K₂ := ⟨hzK, le_of_lt (not_le.mp hzsmall)⟩
      have hzpos : 0 < ‖z‖ := by
        have := (show ρ / 2 ≤ ‖z‖ from le_of_lt (not_le.mp hzsmall))
        linarith
      have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
      have hshiftz := hshift z hzlt
      have hquot : weightPGF (nonnegativeLukaWeights θ) z = (weightPGF θ z - (θ 0 : ℂ)) / z := by
        rw [hshiftz, add_sub_cancel_left, mul_div_cancel_left₀ _ hz0]
      have hBz : ‖weightPGF θ z‖ ≤ Bθ' := hBθ' z hzK₂ hzlt
      have h2ρ : ‖z‖⁻¹ ≤ 2 / ρ := by
        have hz2 : ρ / 2 ≤ ‖z‖ := (show ρ / 2 ≤ ‖z‖ from le_of_lt (not_le.mp hzsmall))
        rw [inv_eq_one_div, div_le_div_iff₀ hzpos hρ]
        linarith
      calc
        ‖weightPGF (nonnegativeLukaWeights θ) z‖ = ‖weightPGF θ z - (θ 0 : ℂ)‖ / ‖z‖ := by
          rw [hquot, norm_div]
        _ ≤ (‖weightPGF θ z‖ + ‖(θ 0 : ℂ)‖) * ‖z‖⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (inv_nonneg.mpr (norm_nonneg z))
        _ ≤ (Bθ' + (θ 0 : ℝ)) * (2 / ρ) := by
          simp only [Complex.norm_real, Real.norm_of_nonneg (θ 0).coe_nonneg]
          refine mul_le_mul ?_ h2ρ (inv_nonneg.mpr (norm_nonneg z)) (by positivity)
          linarith [hBz]
        _ = B₂ := rfl
        _ ≤ max B₁ B₂ := le_max_right _ _
  · let S : Set ℂ := {z : ℂ | ‖(ρ : ℂ) - z‖ < ρ}
    have h0not : (0 : ℂ) ∉ S := by
      simp [S, Complex.norm_real, abs_of_pos hρ]
    have hbase : ∀ᶠ z in 𝓝[S] (0 : ℂ), (ρ : ℂ) - z ≠ 0 := by
      have hcont : ContinuousAt (fun z : ℂ => (ρ : ℂ) - z) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hcont.eventually_ne (by simpa using hρC))
    have hnorm_top : Tendsto (fun z : ℂ => ‖z ^ (-(α : ℂ))‖) (𝓝[S] (0 : ℂ)) atTop := by
      have hnorm0 : Tendsto (fun z : ℂ => ‖z‖) (𝓝[S] (0 : ℂ)) (𝓝[>] (0 : ℝ)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_, ?_⟩
        · simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left
            (nhdsWithin_le_nhds (s := S))
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact norm_pos_iff.mpr (fun h => h0not (h ▸ hz))
      have hrpow : Tendsto (fun x : ℝ => x ^ (-α)) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_rpow_neg_nhdsGT_zero (by linarith)
      refine (hrpow.comp hnorm0).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      change ‖z‖ ^ (-α) = ‖z ^ (-(α : ℂ))‖
      rw [show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
    have hinv_zero : Tendsto (fun z : ℂ => (z ^ (-(α : ℂ)))⁻¹) (𝓝[S] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (hnorm_top.inv_tendsto_atTop).congr fun z => ?_
      simp [norm_inv]
    have hasympS : Tendsto (fun z : ℂ => weightPGF θ ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ))))
        (𝓝[S] (0 : ℂ)) (𝓝 1) := hasymp.mono_left (by simp [S])
    have heq : ∀ z : ℂ, ‖(ρ : ℂ) - z‖ < ρ → (ρ : ℂ) - z ≠ 0 → z ≠ 0 →
        weightPGF (nonnegativeLukaWeights θ) ((ρ : ℂ) - z) / (((c / ρ : ℝ) : ℂ) * z ^ (-(α : ℂ))) =
          (weightPGF θ ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))) / (((ρ : ℂ) - z) / (ρ : ℂ)) -
            ((ρ : ℂ) * (θ 0 : ℂ) / (c : ℂ)) * (((ρ : ℂ) - z)⁻¹ * (z ^ (-(α : ℂ)))⁻¹) := by
      intro z hzS hzbase hz
      have hwne : z ^ (-(α : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
      have hshiftz := hshift ((ρ : ℂ) - z) hzS
      have hcw : (c : ℂ) * z ^ (-(α : ℂ)) ≠ 0 := mul_ne_zero hcC hwne
      have hreal : (((c / ρ : ℝ) : ℂ)) = (c : ℂ) / (ρ : ℂ) := by push_cast; ring
      rw [hshiftz, hreal]
      field_simp [hcC, hρC, hzbase, hwne]
      ring
    have hlim1 : Tendsto (fun z : ℂ =>
        (weightPGF θ ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))) / (((ρ : ℂ) - z) / (ρ : ℂ)))
        (𝓝[S] (0 : ℂ)) (𝓝 1) := by
      have hden : Tendsto (fun z : ℂ => ((ρ : ℂ) - z) / (ρ : ℂ)) (𝓝[S] (0 : ℂ)) (𝓝 1) := by
        have hcont : ContinuousAt (fun z : ℂ => ((ρ : ℂ) - z) / (ρ : ℂ)) 0 := by fun_prop
        have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := S))
        simpa [hρC] using h
      have hdiv := hasympS.div hden (by norm_num : (1 : ℂ) ≠ 0)
      rw [div_one] at hdiv
      exact hdiv.congr fun z => Pi.div_apply _ _ z
    have hlim2 : Tendsto (fun z : ℂ =>
        ((ρ : ℂ) * (θ 0 : ℂ) / (c : ℂ)) * (((ρ : ℂ) - z)⁻¹ * (z ^ (-(α : ℂ)))⁻¹))
        (𝓝[S] (0 : ℂ)) (𝓝 0) := by
      have hbase_inv : Tendsto (fun z : ℂ => ((ρ : ℂ) - z)⁻¹) (𝓝[S] (0 : ℂ)) (𝓝 ((ρ : ℂ)⁻¹)) := by
        have hcont : ContinuousAt (fun z : ℂ => ((ρ : ℂ) - z)⁻¹) 0 := by
          have hne : ((ρ : ℂ) - 0) ≠ 0 := by simpa using hρC
          fun_prop
        have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := S))
        simpa using h
      have hprod := (hbase_inv.mul hinv_zero).const_mul ((ρ : ℂ) * (θ 0 : ℂ) / (c : ℂ))
      simpa [mul_zero] using hprod
    have hfinal' : Tendsto (fun z : ℂ =>
        (weightPGF θ ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))) / (((ρ : ℂ) - z) / (ρ : ℂ)) -
          ((ρ : ℂ) * (θ 0 : ℂ) / (c : ℂ)) * (((ρ : ℂ) - z)⁻¹ * (z ^ (-(α : ℂ)))⁻¹))
        (𝓝[S] (0 : ℂ)) (𝓝 1) := by
      simpa using hlim1.sub hlim2
    refine hfinal'.congr' ?_
    filter_upwards [hbase, self_mem_nhdsWithin] with z hzbase hzS
    have hz0 : z ≠ 0 := fun h => h0not (h ▸ hzS)
    exact (heq z hzS hzbase hz0).symm

end LukaLarge

end BiconditionedTreesMaps
