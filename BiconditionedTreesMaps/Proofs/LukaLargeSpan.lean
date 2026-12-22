module

public import BiconditionedTreesMaps.Proofs.LukaLargePGF
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The boundedness part of the large-endpoint condition forces span one. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

namespace LukaLarge

private lemma weightPGF_symmetry (w : ℕ → ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius w = ENNReal.ofReal ρ)
    (d : ℕ) (a : ℤ) (ζ : ℂ) (hζd : ζ ^ d = 1) (hζne : ζ ≠ 0)
    (hdiv : ∀ k : ℕ, 0 < w k → (d : ℤ) ∣ (k : ℤ) - a) {z : ℂ} (hz : ‖z‖ < ρ)
    (hζnorm : ‖ζ‖ = 1) :
    weightPGF w (ζ * z) = ζ ^ a * weightPGF w z := by
  have hsumz : Summable (fun k : ℕ => (w k : ℂ) * z ^ k) :=
    summable_weightPGF_of_norm_lt_radius w hρ hrad hz
  have hsumζz : Summable (fun k : ℕ => (w k : ℂ) * (ζ * z) ^ k) := by
    refine summable_weightPGF_of_norm_lt_radius w hρ hrad ?_
    rw [norm_mul, hζnorm, one_mul]
    exact hz
  have hζk : ∀ k : ℕ, 0 < w k → ζ ^ (k : ℤ) = ζ ^ a := by
    intro k hk
    have h := hdiv k hk
    obtain ⟨m, hm⟩ := h
    have hζdz : ζ ^ (d : ℤ) = 1 := by rw [zpow_natCast, hζd]
    have hpow : ζ ^ ((k : ℤ) - a) = 1 := by
      rw [hm, zpow_mul, hζdz, one_zpow]
    have hsub := zpow_sub₀ hζne (k : ℤ) a
    rw [hsub, div_eq_one_iff_eq (zpow_ne_zero a hζne)] at hpow
    exact hpow
  rw [weightPGF, weightPGF]
  have hterm : ∀ k : ℕ, (w k : ℂ) * (ζ * z) ^ k = ζ ^ a * ((w k : ℂ) * z ^ k) := by
    intro k
    by_cases hk : w k = 0
    · simp [hk]
    · have hkpos : 0 < w k := pos_iff_ne_zero.mpr hk
      rw [mul_pow, ← zpow_natCast, hζk k hkpos]
      ring
  calc
    ∑' k : ℕ, (w k : ℂ) * (ζ * z) ^ k = ∑' k : ℕ, ζ ^ a * ((w k : ℂ) * z ^ k) :=
      tsum_congr hterm
    _ = ζ ^ a * ∑' k : ℕ, (w k : ℂ) * z ^ k := tsum_mul_left

/-- The large-endpoint PGF condition implies that the weight sequence is aperiodic. -/
theorem weightSpanOne_of_largeEndpointPGF (w : ℕ → ℝ≥0) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) : WeightSpanOne w := by
  obtain ⟨hρ, hc, hα, hrad, hbound, hasymp⟩ := hG
  intro d a hdiv
  by_cases hd1 : d = 1
  · simp [hd1]
  by_cases hd0 : d = 0
  · exfalso
    -- A weight supported at a single index cannot have finite radius.
    have hsing : ∀ k : ℕ, 0 < w k → (k : ℤ) = a := by
      intro k hk
      have h := hdiv k hk
      rw [hd0] at h
      change (0 : ℤ) ∣ (k : ℤ) - a at h
      rw [Int.zero_dvd] at h
      exact sub_eq_zero.mp h
    have hzero : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ 0 < w k := by
      intro j
      obtain ⟨k, hk, hne⟩ := exists_weight_pos_ge_of_weightRadius_eq_ofReal w hrad j
      exact ⟨k, hk, pos_iff_ne_zero.mpr hne⟩
    by_cases ha : a < 0
    · obtain ⟨k, _, hkpos⟩ := hzero 0
      have hk := hsing k hkpos
      have : (k : ℤ) < 0 := by rw [hk]; exact ha
      omega
    · push Not at ha
      obtain ⟨k, hk, hkpos⟩ := hzero (a.toNat + 1)
      have hk' := hsing k hkpos
      have ha' : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg ha).symm
      rw [ha'] at hk'
      have : (k : ℤ) ≥ (a.toNat : ℤ) + 1 := by exact_mod_cast hk
      omega
  · have hd2 : 2 ≤ d := by omega
    exfalso
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    have hζd : ζ ^ d = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I / d) = 2 * Real.pi * Complex.I := by
        field_simp [hdne]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hζne1 : ζ ≠ 1 := by
      intro hζ1
      have hdvd : d ∣ 1 := by
        have h := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := d)
          (by omega)).mp ?_
        · exact h
        · simpa [ζ, mul_assoc] using hζ1
      have : d = 1 := Nat.dvd_one.mp hdvd
      omega
    have hζnorm : ‖ζ‖ = 1 := by
      dsimp [ζ]
      have harg : 2 * Real.pi * Complex.I / d = ((2 * Real.pi / d : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hζ0 : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hζnorm
      norm_num at hζnorm
    -- Unboundedness along the real ray approaching ρ from inside.
    let S : Set ℂ := {z : ℂ | ‖(ρ : ℂ) - z‖ < ρ}
    have hcomp : Tendsto (fun t : ℝ => weightPGF w ((ρ : ℂ) - t) /
        ((c : ℂ) * (t : ℂ) ^ (-(α : ℂ)))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have htS : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[S] (0 : ℂ)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_, ?_⟩
        · have hcont : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
          simpa using (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        · filter_upwards [self_mem_nhdsWithin,
            (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ))] with t htpos htlt
          change 0 < t at htpos
          change t < ρ at htlt
          have hnorm : ‖(ρ : ℂ) - (t : ℂ)‖ = ρ - t := by
            rw [show (ρ : ℂ) - (t : ℂ) = ((ρ - t : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr htlt)]
          change ‖(ρ : ℂ) - (t : ℂ)‖ < ρ
          rw [hnorm]
          linarith
      simpa [Function.comp_def, S] using hasymp.comp htS
    have hden_top : Tendsto (fun t : ℝ => ‖(c : ℂ) * (t : ℂ) ^ (-(α : ℂ))‖)
        (𝓝[>] (0 : ℝ)) atTop := by
      have hrpow : Tendsto (fun t : ℝ => t ^ (-α)) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_rpow_neg_nhdsGT_zero (by linarith)
      have hmul : Tendsto (fun t : ℝ => c * t ^ (-α)) (𝓝[>] (0 : ℝ)) atTop :=
        hrpow.const_mul_atTop hc
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t htpos
      have ht0 : 0 < t := htpos
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
        show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have hunb : Tendsto (fun t : ℝ => ‖weightPGF w ((ρ : ℂ) - t)‖) (𝓝[>] (0 : ℝ)) atTop := by
      refine tendsto_atTop.2 fun M => ?_
      have h1 := Metric.tendsto_nhds.1 hcomp (1 / 2) (by norm_num)
      have h2 := hden_top.eventually_ge_atTop (2 * max M 0)
      filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht1 ht2 htpos
      have ht0 : 0 < t := htpos
      have hden_ne : (c : ℂ) * (t : ℂ) ^ (-(α : ℂ)) ≠ 0 := by
        apply mul_ne_zero (by exact_mod_cast hc.ne')
        exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast ht0.ne'))
      have hre : weightPGF w ((ρ : ℂ) - t) =
          (weightPGF w ((ρ : ℂ) - t) / ((c : ℂ) * (t : ℂ) ^ (-(α : ℂ)))) *
            ((c : ℂ) * (t : ℂ) ^ (-(α : ℂ))) := by
        exact (div_mul_cancel₀ _ hden_ne).symm
      rw [hre, norm_mul]
      have ha : (1 / 2 : ℝ) ≤ ‖weightPGF w ((ρ : ℂ) - t) /
          ((c : ℂ) * (t : ℂ) ^ (-(α : ℂ)))‖ := by
        have hdist' : ‖weightPGF w ((ρ : ℂ) - t) /
            ((c : ℂ) * (t : ℂ) ^ (-(α : ℂ))) - 1‖ < 1 / 2 := by
          simpa [dist_eq_norm] using ht1
        have htri := norm_sub_norm_le (1 : ℂ)
          (weightPGF w ((ρ : ℂ) - t) / ((c : ℂ) * (t : ℂ) ^ (-(α : ℂ))))
        rw [norm_one, norm_sub_rev] at htri
        linarith
      calc
        M ≤ max M 0 := le_max_left _ _
        _ = (1 / 2) * (2 * max M 0) := by ring
        _ ≤ ‖weightPGF w ((ρ : ℂ) - t) / ((c : ℂ) * (t : ℂ) ^ (-(α : ℂ)))‖ *
              ‖(c : ℂ) * (t : ℂ) ^ (-(α : ℂ))‖ :=
            mul_le_mul ha ht2 (by linarith [le_max_right M 0]) (norm_nonneg _)
    -- Compact piece of the ray rotated by ζ.
    let K : Set ℂ := (fun t : ℝ => ζ * ((ρ : ℂ) - t)) '' Set.Icc 0 (ρ / 2)
    have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
    have hKsub : K ⊆ {z : ℂ | ‖z‖ ≤ ρ ∧ z ≠ (ρ : ℂ)} := by
      rintro z ⟨t, ht, rfl⟩
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ ρ / 2 := ht.2
      have hnorm : ‖ζ * ((ρ : ℂ) - t)‖ = ρ - t := by
        rw [norm_mul, hζnorm, one_mul,
          show (ρ : ℂ) - (t : ℂ) = ((ρ - t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      refine ⟨?_, ?_⟩
      · rw [hnorm]
        linarith
      · intro hzρ
        change ζ * ((ρ : ℂ) - t) = (ρ : ℂ) at hzρ
        have hnorm' : ρ - t = ρ := by rw [← hnorm, hzρ, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hρ]
        have ht_eq : t = 0 := by linarith
        subst ht_eq
        have : ζ * (ρ : ℂ) = (ρ : ℂ) := by simpa using hzρ
        have hζeq : ζ = 1 := by
          have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
          exact mul_right_cancel₀ hρC (by simpa using this)
        exact hζne1 hζeq
    obtain ⟨B, hB⟩ := hbound K hK hKsub
    -- Choose a small t on the real ray with large PGF value.
    have hev : (Set.Ioo (0 : ℝ) (ρ / 2) ∩ {t : ℝ | B < ‖weightPGF w ((ρ : ℂ) - t)‖}) ∈
        𝓝[>] (0 : ℝ) := by
      apply Filter.inter_mem
      · exact Ioo_mem_nhdsGT (by linarith)
      · exact hunb.eventually_ge_atTop (B + 1) |>.mono fun t ht => by linarith
    obtain ⟨t, htmem⟩ := Filter.nonempty_of_mem hev
    have htpos : 0 < t := htmem.1.1
    have htlt : t < ρ / 2 := htmem.1.2
    have htB : B < ‖weightPGF w ((ρ : ℂ) - t)‖ := htmem.2
    have htIcc : t ∈ Set.Icc 0 (ρ / 2) := ⟨le_of_lt htpos, le_of_lt htlt⟩
    have hzK : ζ * ((ρ : ℂ) - t) ∈ K := ⟨t, htIcc, rfl⟩
    have hzlt : ‖ζ * ((ρ : ℂ) - t)‖ < ρ := by
      rw [norm_mul, hζnorm, one_mul,
        show (ρ : ℂ) - (t : ℂ) = ((ρ - t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hboundz : ‖weightPGF w (ζ * ((ρ : ℂ) - t))‖ ≤ B := hB _ hzK hzlt
    have hsym := weightPGF_symmetry w hρ hrad d a ζ hζd hζ0 hdiv (z := (ρ : ℂ) - t) (by
      rw [show (ρ : ℂ) - (t : ℂ) = ((ρ - t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith) hζnorm
    have hnormz : ‖weightPGF w (ζ * ((ρ : ℂ) - t))‖ =
        ‖weightPGF w ((ρ : ℂ) - t)‖ := by
      rw [hsym, norm_mul, norm_zpow, hζnorm]
      simp
    rw [hnormz] at hboundz
    linarith

end LukaLarge

end BiconditionedTreesMaps
