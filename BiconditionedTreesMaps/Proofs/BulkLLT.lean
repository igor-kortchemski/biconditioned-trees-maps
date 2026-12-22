module

public import BiconditionedTreesMaps.Defs.WalksBase
import BGW.Probability.BridgeConvergence.TriangularGaussianLLT
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.Uniform

/-! The bulk Gaussian local limit theorem and square-sum concentration for weighted bridges. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal BigOperators
open BGW.Probability.RandomWalk
open BGW.Probability.BridgeConvergence

namespace BiconditionedTreesMaps.BulkLLT

/-- A.e. statements for the integer pushforward of a PMF on `ℕ`. -/
lemma ae_stepIntegerMeasure_iff (μ : PMF ℕ) (P : ℤ → Prop) :
    (∀ᵐ z ∂(stepIntegerMeasure μ), P z) ↔ ∀ k : ℕ, μ k ≠ 0 → P (k : ℤ) := by
  rw [stepIntegerMeasure, ae_map_iff (measurable_of_countable _).aemeasurable
    (MeasurableSet.of_discrete), ae_iff_of_countable]
  constructor
  · intro h k hk
    apply h k
    rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  · intro h k hk
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)] at hk
    exact h k hk

/-- A criterion for a PMF on `ℕ` to have span one, in terms of its support. -/
lemma weightSpanOne_iff_hasSpan (μ : PMF ℕ) :
    HasSpan (stepIntegerMeasure μ) 1 ↔
      ∀ (d : ℕ) (a : ℤ), (∀ k : ℕ, μ k ≠ 0 → (d : ℤ) ∣ (k : ℤ) - a) → d ∣ 1 := by
  constructor
  · intro h d a hd
    apply h.2.2 d
    refine ⟨a, ?_⟩
    rw [ae_stepIntegerMeasure_iff]
    exact hd
  · intro h
    refine ⟨by norm_num, ⟨0, ?_⟩, ?_⟩
    · rw [ae_stepIntegerMeasure_iff]
      intro k _
      simp
    · intro d hd
      obtain ⟨a, ha⟩ := hd
      exact h d a ((ae_stepIntegerMeasure_iff μ _).mp ha)

/-- At span one, the characteristic function has modulus strictly below one away from multiples
of `2π`. -/
theorem norm_stepCharFun_lt_one_spanOne (μ : PMF ℕ)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    ‖stepCharFun μ t‖ < 1 := by
  have hle : ∀ᵐ j : ℕ ∂μ.toMeasure,
      ‖Complex.exp (t * (j : ℝ) * Complex.I)‖ ≤ (1 : ℝ) := by
    filter_upwards with j
    simp [Complex.norm_exp, Complex.mul_re]
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const hle with h | h
  · exfalso
    obtain ⟨k₀, hk₀⟩ : ∃ k : ℕ, μ k ≠ 0 := by
      by_contra hne
      push Not at hne
      have hone := μ.tsum_coe
      simp [hne] at hone
    have hk₀nz : μ.toMeasure {k₀} ≠ 0 := by
      rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k₀)]
    have h0 := ae_iff_of_countable.mp h k₀ hk₀nz
    simp only [Function.const_apply] at h0
    set τ : ℝ := t / (2 * Real.pi) with hτ
    have hrel : ∀ k : ℕ, μ k ≠ 0 → ∃ n : ℤ, (((k : ℤ) - k₀ : ℤ) : ℝ) * τ = n := by
      intro k hk
      have hknz : μ.toMeasure {k} ≠ 0 := by
        rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
      have hk_eq := ae_iff_of_countable.mp h k hknz
      simp only [Function.const_apply] at hk_eq
      have heq : Complex.exp (t * ((k : ℝ) - (k₀ : ℝ)) * Complex.I) = 1 := by
        have hsub : t * (k : ℝ) * Complex.I - t * (k₀ : ℝ) * Complex.I =
            t * ((k : ℝ) - (k₀ : ℝ)) * Complex.I := by ring
        have hint_ne : (⨍ (x : ℕ), Complex.exp (↑t * ((x : ℝ) : ℂ) * Complex.I) ∂μ.toMeasure) ≠ 0 := by
          rw [← h0]
          exact Complex.exp_ne_zero _
        rw [← hsub, Complex.exp_sub, hk_eq, h0, div_self hint_ne]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
      refine ⟨n, ?_⟩
      have hreal : t * (((k : ℤ) - k₀ : ℤ) : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.intCast_re,
          Complex.intCast_im] at him
        norm_num at him
        push_cast
        linarith
      rw [hτ]
      field_simp
      linarith
    let H : AddSubgroup ℤ :=
      { carrier := {d | ∃ n : ℤ, (d : ℝ) * τ = n}
        add_mem' := by
          rintro a c ⟨n1, h1⟩ ⟨n2, h2⟩
          exact ⟨n1 + n2, by push_cast; rw [add_mul, h1, h2]⟩
        zero_mem' := ⟨0, by simp⟩
        neg_mem' := by
          rintro a ⟨n, hn⟩
          exact ⟨-n, by push_cast; rw [neg_mul, hn]⟩ }
    have : IsAddCyclic H := H.isAddCyclic
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := H)
    have hdiv : ∀ k : ℕ, μ k ≠ 0 → (g : ℤ) ∣ (k : ℤ) - k₀ := by
      intro k hk
      obtain ⟨n, hn⟩ := hrel k hk
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨(k : ℤ) - k₀, n, hn⟩)
      have hv := congrArg Subtype.val hm
      simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul, Int.cast_id] at hv
      exact ⟨m, by rw [← hv]; ring⟩
    have hspan' := (weightSpanOne_iff_hasSpan μ).mp hspan (g : ℤ).natAbs (k₀ : ℤ) (fun k hk =>
      Int.natAbs_dvd.mpr (hdiv k hk))
    have hg1 : (g : ℤ).natAbs = 1 := Nat.dvd_one.mp hspan'
    have h1mem : (1 : ℤ) ∈ H := by
      rcases Int.natAbs_eq (g : ℤ) with hg' | hg'
      · rw [hg1] at hg'
        have hgv : (g : ℤ) = 1 := by simpa using hg'
        rw [← hgv]
        exact g.2
      · rw [hg1] at hg'
        have hgv : (g : ℤ) = -1 := by simpa using hg'
        have hneg := H.neg_mem g.2
        rw [hgv, neg_neg] at hneg
        exact hneg
    obtain ⟨n, hn⟩ := h1mem
    push_cast at hn
    rw [one_mul] at hn
    have hτ0 : τ ≠ 0 := by
      rw [hτ]
      exact div_ne_zero ht0 (by positivity)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hτ0 (by simpa using hn)
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h2 : |τ| < 1 := by
      rw [hτ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        div_lt_iff₀ (by positivity)]
      simpa using ht
    rw [hn] at h2
    linarith
  · rw [stepCharFun_apply_pmf]
    simpa using h



/-- A uniform characteristic-function gap away from the origin, at span one, for tilts tending
to zero. -/
theorem exists_eventual_stepCharFun_radius_spanOne (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ n in atTop, ∀ t : ℝ,
      a ≤ |t| → |t| ≤ Real.pi →
        ‖stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t‖ ≤ r := by
  let K : Set ℝ := Set.Icc (-Real.pi) (-a) ∪ Set.Icc a Real.pi
  have hK : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hKne : K.Nonempty := by
    refine ⟨a, Or.inr ?_⟩
    exact ⟨le_rfl, haπ.le⟩
  have hcont : Continuous (fun t => ‖stepCharFun μ t‖) := by
    have : IsProbabilityMeasure (stepIntegerMeasure μ) := by
      unfold stepIntegerMeasure
      infer_instance
    unfold stepCharFun integerCharFun
    fun_prop
  obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  let q : ℝ := ‖stepCharFun μ x‖
  have hxmem : a ≤ |x| ∧ |x| ≤ Real.pi := by
    rcases hxK with hx | hx
    · have hx0 : x ≤ 0 := hx.2.trans (neg_nonpos.mpr ha.le)
      rw [abs_of_nonpos hx0]
      exact ⟨by simpa using neg_le_neg hx.2, by simpa using neg_le_neg hx.1⟩
    · have hx0 : 0 ≤ x := ha.le.trans hx.1
      rw [abs_of_nonneg hx0]
      exact ⟨hx.1, hx.2⟩
  have hq : q < 1 := by
    apply norm_stepCharFun_lt_one_spanOne μ hspan
    · intro hx0
      have := hxmem.1
      rw [hx0, abs_zero] at this
      linarith
    · exact hxmem.2.trans_lt (by nlinarith [Real.pi_pos])
  let r : ℝ := (q + 1) / 2
  have hqr : q < r := by dsimp [r]; linarith
  have hr : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by
    have hq0 : 0 ≤ q := norm_nonneg _
    dsimp [r]
    linarith
  have hu := eventually_stepCharFun_tilted_uniformOn_compact μ hμ0 hη hμ θ hθ hθsum
    hK (show 0 < 1 - r by linarith)
  refine ⟨r, hr0, hr, ?_⟩
  filter_upwards [hu] with n hn t hta htπ
  have htK : t ∈ K := by
    by_cases ht0 : 0 ≤ t
    · exact Or.inr ⟨by simpa only [abs_of_nonneg ht0] using hta,
      by simpa only [abs_of_nonneg ht0] using htπ⟩
    · have htneg : t ≤ 0 := le_of_not_ge ht0
      have htπ' := htπ
      have hta' := hta
      rw [abs_of_nonpos htneg] at htπ' hta'
      exact Or.inl ⟨by linarith, by linarith⟩
  have hbase : ‖stepCharFun μ t‖ ≤ q := isMaxOn_iff.mp hxmax t htK
  have hdiff := hn t htK
  apply le_of_lt
  calc
    ‖stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t‖ ≤
        ‖stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t - stepCharFun μ t‖ +
          ‖stepCharFun μ t‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (stepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) t - stepCharFun μ t)
        (stepCharFun μ t)
    _ < (1 - r) + q := add_lt_add_of_lt_of_le hdiff hbase
    _ = r := by dsimp [r]; ring

/-- The uniform triangular Gaussian local limit theorem at span one. -/
theorem triangularGaussianLLT_spanOne (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hμ0 : μ 0 ≠ 0) (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2) :
    UniformTriangularGaussianLLT (movingStepLaw μ θ hθsum) σ := by
  rcases hμexp with ⟨η, hη, hμ⟩
  let ν : ℕ → PMF ℕ := movingStepLaw μ θ hθsum
  have hvlim : Tendsto (fun n => stepCentralVariance (ν n)) atTop (𝓝 (σ ^ 2)) := by
    have h := tendsto_stepCentralVariance_tilted μ hμ0 hη hμ θ hθ hθsum
    rw [hvar] at h
    exact h
  have hDlim : Tendsto (fun n => |stepCentralVariance (ν n) - σ ^ 2|) atTop (𝓝 0) := by
    convert (hvlim.sub_const (σ ^ 2)).norm using 1; simp
  obtain ⟨a0, c, ha0, hc, hlocal0⟩ := exists_local_centeredStepCharFun_bound μ hμ0 hη hμ
    θ hθ hθsum (sq_pos_of_pos hσ) hvlim
  let a : ℝ := min a0 (Real.pi / 2)
  have ha : 0 < a := lt_min ha0 (by positivity)
  have haa0 : a ≤ a0 := min_le_left _ _
  have hapi : a < Real.pi := by
    exact (min_le_right _ _).trans_lt (by nlinarith [Real.pi_pos])
  obtain ⟨r, hr0, hr1, hrfar⟩ := exists_eventual_stepCharFun_radius_spanOne μ hμ0 hspan hη hμ θ hθ
    hθsum ha hapi
  let R : ℝ := max r (1 / 2)
  have hrR : r ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
  have hR1 : R < 1 := max_lt hr1 (by norm_num)
  intro δ T hδ hδT ε hε
  let e : ℝ := 2 * Real.pi * ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  have hExpLim : Tendsto (fun A : ℝ => 4 * Real.exp (-A)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h4 := h.const_mul 4
    simpa only [Function.comp_apply, mul_zero] using h4
  have hExpSmall : ∀ᶠ A : ℝ in atTop, 4 * Real.exp (-A) < e :=
    hExpLim.eventually (gt_mem_nhds he)
  let A0 : ℝ := max 1 (max ((c * δ)⁻¹) ((σ ^ 2 * δ / 2)⁻¹))
  obtain ⟨A, hAmax, hAe⟩ := ((eventually_ge_atTop A0).and hExpSmall).exists
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hAmax
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hcA0 : (c * δ)⁻¹ ≤ A :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hAmax
  have hqA0 : (σ ^ 2 * δ / 2)⁻¹ ≤ A :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hAmax
  have hcA : 1 ≤ (c * δ) * A := by
    calc
      1 = (c * δ) * (c * δ)⁻¹ := (mul_inv_cancel₀ (mul_pos hc hδ).ne').symm
      _ ≤ (c * δ) * A := mul_le_mul_of_nonneg_left hcA0 (mul_pos hc hδ).le
  obtain ⟨C, hC0, hcentral⟩ := eventually_scaled_centered_pow_bound μ hμ0 hη hμ θ hθ
    hθsum (sq_pos_of_pos hσ) hvlim hA0 (hδ.le.trans hδT)
  have hAb : ∀ᶠ n : ℕ in atTop, A ≤ a * Real.sqrt (n : ℝ) := by
    have htop := Tendsto.const_mul_atTop ha
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact htop.eventually (eventually_ge_atTop A)
  have hsqrtInv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hNatInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ +
      |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [add_assoc, zero_add] using hsqrtInv.add (hDlim.add hNatInv)
  have hCentralSmall : ∀ᶠ n : ℕ in atTop,
      2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ + |stepCentralVariance (ν n) - σ ^ 2| +
        (n : ℝ)⁻¹)) < e := by
    have h := hE.const_mul (2 * A * C)
    have h' : Tendsto (fun n : ℕ => 2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ +
        |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹))) atTop (𝓝 0) := by
      convert h using 1
      · funext n
        ring
      · simp
    exact h'.eventually (gt_mem_nhds he)
  have hFarSmall : ∀ᶠ n : ℕ in atTop, 2 * Real.pi * Real.sqrt (n : ℝ) *
      R ^ (Nat.floor (δ * (n : ℝ))) < e := by
    have h := (tendsto_sqrt_nat_mul_pow_floor δ R hδ hR0 hR1).const_mul (2 * Real.pi)
    have h' : Tendsto (fun n : ℕ => 2 * Real.pi * Real.sqrt (n : ℝ) *
        R ^ (Nat.floor (δ * (n : ℝ)))) atTop (𝓝 0) := by
      convert h using 1
      · funext n
        ring
      · simp
    exact h'.eventually (gt_mem_nhds he)
  filter_upwards [hlocal0, hrfar, hcentral, hAb, hCentralSmall, hFarSmall,
    eventually_ge_atTop 1] with n hloc hfar hcen hAn hCsmall hFsmall hn1 k hkδ hkT z
  have hn : 0 < n := hn1
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkpos : 0 < (k : ℝ) := (mul_pos hδ hN).trans_le hkδ
  let q : ℝ := σ ^ 2 * (k : ℝ) / (n : ℝ)
  let Y : ℝ := ((z : ℝ) - (k : ℝ) * stepMean (ν n)) / Real.sqrt n
  have hq : 0 < q := by dsimp [q]; positivity
  have hkδn : δ ≤ (k : ℝ) / (n : ℝ) := (le_div_iff₀ hN).mpr hkδ
  have hqA : 1 ≤ (q / 2) * A := by
    have hq0 : σ ^ 2 * δ / 2 ≤ q / 2 := by
      dsimp [q]
      have hmul := mul_le_mul_of_nonneg_left hkδn (sq_nonneg σ)
      exact div_le_div_of_nonneg_right (by convert hmul using 1; ring) (by norm_num)
    calc
      1 = (σ ^ 2 * δ / 2) * (σ ^ 2 * δ / 2)⁻¹ :=
        (mul_inv_cancel₀ (by positivity : σ ^ 2 * δ / 2 ≠ 0)).symm
      _ ≤ (σ ^ 2 * δ / 2) * A := mul_le_mul_of_nonneg_left hqA0 (by positivity)
      _ ≤ (q / 2) * A := by gcongr
  have hscaled0 := scaled_sumMeasureZ_atom (ν n) hn k z
  have hscaled : ((Real.sqrt (n : ℝ) * (sumMeasureZ (ν n) k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in -(Real.sqrt n * Real.pi)..(Real.sqrt n * Real.pi),
          Complex.exp (-Y * t * Complex.I) *
            centeredStepCharFun (ν n) (t / Real.sqrt n) ^ k := by
    convert hscaled0 using 1
    congr 1
    apply intervalIntegral.integral_congr
    intro t _ht
    dsimp [Y]
    push_cast
    ring
  have hbound := abs_scaled_sub_normalDensity_le (ν n) z Y q A a c δ R
    (C * ((Real.sqrt (n : ℝ))⁻¹ + |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹))
    hn hq hδ hkδ ha hapi hc hR0.le hR1 hA0 hA1 hcA hqA hAn
    (fun u hu => hloc u (hu.trans haa0))
    (fun u hau huπ => (hfar u hau huπ).trans hrR)
    (fun t ht => by
      have hexp : Complex.exp (-q * t ^ 2 / 2) =
          Complex.exp (-((σ ^ 2 : ℝ) : ℂ) * ((k : ℝ) : ℂ) / ((n : ℝ) : ℂ) * t ^ 2 / 2) := by
        dsimp [q]
        congr 1
        push_cast
        ring
      rw [hexp]
      simpa only [ν, movingStepLaw] using hcen k hkT t ht) hscaled
  change |triangularLLTError ν σ n k z| ≤ (2 * Real.pi)⁻¹ *
    (2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ + |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹)) +
      4 * Real.exp (-A) + 2 * Real.pi * Real.sqrt n * R ^ k) at hbound
  have hfloor : Nat.floor (δ * (n : ℝ)) ≤ k := by
    have hfloor' : (Nat.floor (δ * (n : ℝ)) : ℝ) ≤ (k : ℝ) :=
      (Nat.floor_le (mul_nonneg hδ.le (Nat.cast_nonneg n))).trans hkδ
    exact_mod_cast hfloor'
  have hRpow : R ^ k ≤ R ^ (Nat.floor (δ * (n : ℝ))) :=
    pow_le_pow_of_le_one hR0.le hR1.le hfloor
  have hF : 2 * Real.pi * Real.sqrt n * R ^ k < e := by
    apply lt_of_le_of_lt _ hFsmall
    exact mul_le_mul_of_nonneg_left hRpow (by positivity)
  apply hbound.trans_lt
  have hsum : 2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ + |stepCentralVariance (ν n) - σ ^ 2| +
      (n : ℝ)⁻¹)) + 4 * Real.exp (-A) + 2 * Real.pi * Real.sqrt n * R ^ k < 3 * e := by
    linarith
  calc
    (2 * Real.pi)⁻¹ * (2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ +
        |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹)) + 4 * Real.exp (-A) +
        2 * Real.pi * Real.sqrt n * R ^ k) < (2 * Real.pi)⁻¹ * (3 * e) :=
      mul_lt_mul_of_pos_left hsum (by positivity)
    _ = ε := by
      dsimp [e]
      field_simp [Real.pi_ne_zero]



/-! ### Weight series, tilts and shifts -/

lemma exists_between_lt_weightRadius (w : ℕ → ℝ≥0) {q : ℝ} (hq : 0 < q)
    (hqρ : ENNReal.ofReal q < weightRadius w) :
    ∃ q' : ℝ, q < q' ∧ ENNReal.ofReal q' < weightRadius w := by
  by_cases htop : weightRadius w = ⊤
  · refine ⟨q + 1, by linarith, ?_⟩
    simp [htop]
  · let ρ : ℝ := (weightRadius w).toReal
    have hfin : weightRadius w = ENNReal.ofReal ρ := by
      dsimp [ρ]
      exact (ENNReal.ofReal_toReal htop).symm
    have hqρ' : ENNReal.ofReal q < ENNReal.ofReal ρ := by
      rw [hfin] at hqρ
      exact hqρ
    have hρpos : 0 < ρ := by
      by_contra hle
      push Not at hle
      have h0 : ENNReal.ofReal ρ = 0 := ENNReal.ofReal_eq_zero.mpr hle
      rw [h0] at hqρ'
      exact not_lt_of_ge (by positivity) hqρ'
    have hqlt : q < ρ := (ENNReal.ofReal_lt_ofReal_iff hρpos).mp hqρ'
    refine ⟨(q + ρ) / 2, by linarith, ?_⟩
    rw [hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hρpos).mpr (by linarith)

lemma summable_weight_pow (w : ℕ → ℝ≥0) {q : ℝ} (hq : 0 < q)
    (hqρ : ENNReal.ofReal q < weightRadius w) :
    Summable (fun k : ℕ => (w k : ℝ) * q ^ k) := by
  let r : ℝ≥0 := ⟨q, hq.le⟩
  have hrq : (r : ℝ) = q := rfl
  have hr : (r : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)).radius := by
    rw [← ENNReal.ofReal_coe_nnreal, hrq]
    exact hqρ
  have hs := FormalMultilinearSeries.summable_norm_mul_pow
    (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)) hr
  have hnorm : ∀ n : ℕ, ‖(FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)) n‖ =
      (w n : ℝ) := by
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp
  have hs' : Summable (fun n : ℕ => (w n : ℝ) * (r : ℝ) ^ n) := by
    simpa [hnorm] using hs
  simpa [hrq] using hs'

lemma summable_weight_pow_mul_pow (w : ℕ → ℝ≥0) (p : ℕ) {q : ℝ} (hq : 0 < q)
    (hqρ : ENNReal.ofReal q < weightRadius w) :
    Summable (fun k : ℕ => (k : ℝ) ^ p * (w k : ℝ) * q ^ k) := by
  obtain ⟨q', hqq', hq'ρ⟩ := exists_between_lt_weightRadius w hq hqρ
  have hq' : 0 < q' := hq.trans hqq'
  have hs1 := summable_weight_pow w hq' hq'ρ
  have hqratio : ‖q / q'‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hq hq'), div_lt_one hq']
    exact hqq'
  have hs2 := summable_pow_mul_geometric_of_norm_lt_one p hqratio
  let C : ℝ := ∑' n : ℕ, (n : ℝ) ^ p * (q / q') ^ n
  have hC : ∀ k : ℕ, (k : ℝ) ^ p * (q / q') ^ k ≤ C :=
    fun k => hs2.le_tsum k (fun n _ => by positivity)
  have hsumC : Summable (fun k : ℕ => ((w k : ℝ) * q' ^ k) * C) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hs1.mul_left C
  refine hsumC.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
  have hqk : q ^ k = q' ^ k * (q / q') ^ k := by
    rw [div_pow]
    field_simp [hq'.ne']
  rw [hqk]
  calc
    (k : ℝ) ^ p * (w k : ℝ) * (q' ^ k * (q / q') ^ k) =
        ((w k : ℝ) * q' ^ k) * ((k : ℝ) ^ p * (q / q') ^ k) := by ring
    _ ≤ ((w k : ℝ) * q' ^ k) * C := by
      exact mul_le_mul_of_nonneg_left (hC k) (by positivity)

lemma weightPGF_ofReal_eq (w : ℕ → ℝ≥0) (q : ℝ) :
    weightPGF w (q : ℂ) = ((∑' k : ℕ, (w k : ℝ) * q ^ k : ℝ) : ℂ) := by
  rw [weightPGF, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  push_cast
  ring

lemma weightPGF_re_eq_tsum (w : ℕ → ℝ≥0) (q : ℝ) :
    (weightPGF w (q : ℂ)).re = ∑' k : ℕ, (w k : ℝ) * q ^ k := by
  rw [weightPGF_ofReal_eq, Complex.ofReal_re]

lemma weightPGF_re_pos (w : ℕ → ℝ≥0) {q : ℝ} (hq : 0 < q)
    (hqρ : ENNReal.ofReal q < weightRadius w) (hw : ∃ k : ℕ, 0 < w k) :
    0 < (weightPGF w (q : ℂ)).re := by
  rw [weightPGF_re_eq_tsum]
  obtain ⟨k₀, hk₀⟩ := hw
  have hs := summable_weight_pow w hq hqρ
  calc
    0 < (w k₀ : ℝ) * q ^ k₀ := by positivity
    _ ≤ ∑' k : ℕ, (w k : ℝ) * q ^ k :=
      hs.le_tsum k₀ (fun k _ => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hq.le k))

lemma exists_pos_weight_of_weightSpanOne {w : ℕ → ℝ≥0} (hspan : WeightSpanOne w) :
    ∃ k : ℕ, 0 < w k := by
  by_contra h
  push Not at h
  have hd := hspan 2 0 (by
    intro k hk
    have hk0 : w k = 0 := le_antisymm (h k) bot_le
    simp [hk0] at hk)
  norm_num at hd

lemma exists_two_support_of_weightSpanOne {w : ℕ → ℝ≥0} (hspan : WeightSpanOne w) :
    ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧ 0 < w k₁ ∧ 0 < w k₂ := by
  obtain ⟨k₁, hk₁⟩ := exists_pos_weight_of_weightSpanOne hspan
  by_contra h
  push Not at h
  have hall : ∀ k : ℕ, 0 < w k → k = k₁ := by
    intro k hk
    by_contra hne
    exact (not_lt_of_ge (h k₁ k (Ne.symm hne) hk₁)) hk
  have hd := hspan 2 (k₁ : ℤ) (by
    intro k hk
    rw [hall k hk]
    simp)
  norm_num at hd

lemma not_isLatticeLaw_of_hasSpan_one {ν : Measure ℤ} (hspan : HasSpan ν 1) :
    ¬ IsLatticeLaw ν := by
  rintro ⟨b, d, hd, hbd⟩
  have hone : d ∣ 1 := hspan.2.2 d ⟨b, hbd⟩
  exact (not_le_of_gt hd) (Nat.le_of_dvd (by omega) hone)

lemma variance_pos_of_span_one {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) (hspan : HasSpan ν 1) :
    0 < variance ν := by
  by_contra hvar
  have hvn : 0 ≤ variance ν := integral_nonneg fun z => sq_nonneg _
  have hz : variance ν = 0 := le_antisymm (le_of_not_gt hvar) hvn
  have hm : MemLp (fun z : ℤ => (z : ℝ)) 2 ν :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  have hvar' : Var[(fun z : ℤ => (z : ℝ)); ν] = 0 := by
    rw [variance_eq_integral hm.aemeasurable]
    exact hz
  have hae := ae_eq_integral_of_variance_eq_zero hm hvar'
  obtain ⟨z₀, hz₀⟩ := hae.exists
  apply not_isLatticeLaw_of_hasSpan_one hspan
  refine ⟨z₀, 2, by norm_num, ?_⟩
  filter_upwards [hae] with z hz
  have hzz : z = z₀ := by
    have hz₀' : (z₀ : ℝ) = mean ν := hz₀
    exact_mod_cast hz.trans hz₀'.symm
  subst z
  simp

lemma weightRadius_shift (w : ℕ → ℝ≥0) (i : ℕ) :
    weightRadius (fun k => w (k + i)) = weightRadius w := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_lt ?_
    intro r hr
    have hr' : (r : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ
        fun k => (w (k + i) : ℂ)).radius := hr
    have hs := FormalMultilinearSeries.summable_norm_mul_pow
      (FormalMultilinearSeries.ofScalars ℂ fun k => (w (k + i) : ℂ)) hr'
    have hnorm : ∀ n : ℕ, ‖(FormalMultilinearSeries.ofScalars ℂ
        fun k => (w (k + i) : ℂ)) n‖ = (w (n + i) : ℝ) := by
      intro n
      rw [FormalMultilinearSeries.ofScalars_norm]
      simp
    have hs' : Summable (fun n : ℕ => (w (n + i) : ℝ) * (r : ℝ) ^ n) := by
      simpa [hnorm] using hs
    have hs_tail : Summable (fun n : ℕ => (w (n + i) : ℝ) * (r : ℝ) ^ (n + i)) := by
      have h := hs'.mul_left ((r : ℝ) ^ i)
      simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using h
    have hs_w : Summable (fun n : ℕ => (w n : ℝ) * (r : ℝ) ^ n) :=
      (summable_nat_add_iff i).mp hs_tail
    have hs_w' : Summable (fun n : ℕ => ‖(FormalMultilinearSeries.ofScalars ℂ
        fun k => (w k : ℂ)) n‖ * (r : ℝ) ^ n) := by
      have hnorm2 : ∀ n : ℕ, ‖(FormalMultilinearSeries.ofScalars ℂ
          fun k => (w k : ℂ)) n‖ = (w n : ℝ) := by
        intro n
        rw [FormalMultilinearSeries.ofScalars_norm]
        simp
      simpa [hnorm2] using hs_w
    have hle := FormalMultilinearSeries.le_radius_of_summable
      (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)) hs_w'
    simpa [weightRadius] using hle
  · refine ENNReal.le_of_forall_nnreal_lt ?_
    intro r hr
    have hr' : (r : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ
        fun k => (w k : ℂ)).radius := hr
    have hs := FormalMultilinearSeries.summable_norm_mul_pow
      (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)) hr'
    have hnorm : ∀ n : ℕ, ‖(FormalMultilinearSeries.ofScalars ℂ
        fun k => (w k : ℂ)) n‖ = (w n : ℝ) := by
      intro n
      rw [FormalMultilinearSeries.ofScalars_norm]
      simp
    have hs' : Summable (fun n : ℕ => (w n : ℝ) * (r : ℝ) ^ n) := by
      simpa [hnorm] using hs
    have hs_tail : Summable (fun n : ℕ => (w (n + i) : ℝ) * (r : ℝ) ^ (n + i)) :=
      (summable_nat_add_iff i).mpr hs'
    by_cases hr0 : (r : ℝ) = 0
    · have hrzero : r = 0 := NNReal.coe_eq_zero.mp hr0
      rw [hrzero]
      exact bot_le
    · have hrpos : (0 : ℝ) < r := lt_of_le_of_ne (NNReal.coe_nonneg r) (Ne.symm hr0)
      have hrpow : (r : ℝ) ^ i ≠ 0 := pow_ne_zero i hrpos.ne'
      have hdiv := hs_tail.div_const ((r : ℝ) ^ i)
      have hs'' : Summable (fun n : ℕ => (w (n + i) : ℝ) * (r : ℝ) ^ n) := by
        convert hdiv using 1
        funext n
        field_simp [hrpow]
        rw [pow_add]
        ring
      have hs''norm : Summable (fun n : ℕ => ‖(FormalMultilinearSeries.ofScalars ℂ
          fun k => (w (k + i) : ℂ)) n‖ * (r : ℝ) ^ n) := by
        have hnorm2 : ∀ n : ℕ, ‖(FormalMultilinearSeries.ofScalars ℂ
            fun k => (w (k + i) : ℂ)) n‖ = (w (n + i) : ℝ) := by
          intro n
          rw [FormalMultilinearSeries.ofScalars_norm]
          simp
        simpa [hnorm2] using hs''
      have hle := FormalMultilinearSeries.le_radius_of_summable
        (FormalMultilinearSeries.ofScalars ℂ fun k => (w (k + i) : ℂ)) hs''norm
      simpa [weightRadius] using hle

lemma interiorTilt_shift_iff (w : ℕ → ℝ≥0) (i : ℕ) (b : ℝ) :
    InteriorTilt (fun k => w (k + i)) b ↔ InteriorTilt w b := by
  simp [InteriorTilt, weightRadius_shift]

lemma tiltMass_pos_of_pmf (p : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (p k).toReal)) :
    0 < tiltMass p θ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p k ≠ 0 := by
    by_contra h
    push Not at h
    have hone := p.tsum_coe
    simp [h] at hone
  have hterm : 0 < Real.exp (θ * (k : ℝ)) * (p k).toReal :=
    mul_pos (Real.exp_pos _) (ENNReal.toReal_pos hk (PMF.apply_ne_top p k))
  calc
    0 < Real.exp (θ * (k : ℝ)) * (p k).toReal := hterm
    _ ≤ ∑' j : ℕ, Real.exp (θ * (j : ℝ)) * (p j).toReal :=
      hθ.le_tsum k (fun j _ => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
    _ = tiltMass p θ := rfl

lemma tiltMass_eq_weightPGF_re (p : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hsum : Summable (fun k : ℕ => (stepWeights p k : ℝ) * b ^ k)) :
    tiltMass p (Real.log b) = (weightPGF (stepWeights p) (b : ℂ)).re := by
  have hsumC : Summable (fun k : ℕ => (stepWeights p k : ℂ) * (b : ℂ) ^ k) := by
    have hs' : Summable (fun k : ℕ => (((stepWeights p k : ℝ) * b ^ k : ℝ) : ℂ)) :=
      Complex.summable_ofReal.mpr hsum
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hs'
  rw [tiltMass, weightPGF, Complex.re_tsum hsumC]
  apply tsum_congr
  intro k
  have h1 : ((stepWeights p k : ℂ) * (b : ℂ) ^ k).re = (stepWeights p k : ℝ) * b ^ k := by
    rw [show (b : ℂ) ^ k = ((b ^ k : ℝ) : ℂ) by push_cast; ring, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [h1]
  have hw : (stepWeights p k : ℝ) = (p k).toReal := by
    rw [stepWeights, ENNReal.coe_toNNReal_eq_toReal]
  rw [hw]
  calc
    Real.exp (Real.log b * (k : ℝ)) * (p k).toReal =
        (Real.exp (Real.log b)) ^ k * (p k).toReal := by
      rw [mul_comm (Real.log b) (k : ℝ), Real.exp_nat_mul]
    _ = b ^ k * (p k).toReal := by rw [Real.exp_log hb]
    _ = (p k).toReal * b ^ k := by rw [mul_comm]

lemma summable_exp_log_mul_iff (p : PMF ℕ) {b : ℝ} (hb : 0 < b) :
    Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (p k).toReal) ↔
      Summable (fun k : ℕ => (stepWeights p k : ℝ) * b ^ k) := by
  have hfun : (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (p k).toReal) =
      fun k : ℕ => (stepWeights p k : ℝ) * b ^ k := by
    funext k
    have hw : (stepWeights p k : ℝ) = (p k).toReal := by
      rw [stepWeights, ENNReal.coe_toNNReal_eq_toReal]
    rw [hw]
    calc
      Real.exp (Real.log b * (k : ℝ)) * (p k).toReal =
          Real.exp ((k : ℝ) * Real.log b) * (p k).toReal := by
        rw [mul_comm (Real.log b) (k : ℝ)]
      _ = (Real.exp (Real.log b)) ^ k * (p k).toReal := by rw [Real.exp_nat_mul]
      _ = b ^ k * (p k).toReal := by rw [Real.exp_log hb]
      _ = (p k).toReal * b ^ k := by rw [mul_comm]
  rw [hfun]

lemma stepRawMoment_tiltedStepLaw_log (p : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hsum : Summable (fun k : ℕ => (stepWeights p k : ℝ) * b ^ k))
    (r : ℕ) :
    stepRawMoment (tiltedStepLaw p (Real.log b)
      ((summable_exp_log_mul_iff p hb).mpr hsum)) r =
      (∑' k : ℕ, (k : ℝ) ^ r * (stepWeights p k : ℝ) * b ^ k) /
        (weightPGF (stepWeights p) (b : ℂ)).re := by
  rw [stepRawMoment_tiltedStepLaw]
  rw [tiltMass_eq_weightPGF_re p hb hsum]
  congr 1
  apply tsum_congr
  intro k
  have hw : (stepWeights p k : ℝ) = (p k).toReal := by
    rw [stepWeights, ENNReal.coe_toNNReal_eq_toReal]
  rw [hw]
  have hexp : Real.exp (Real.log b * (k : ℝ)) = b ^ k := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hb]
  rw [hexp]
  ring

lemma stepMean_tiltedStepLaw (p : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hsum : Summable (fun k : ℕ => (stepWeights p k : ℝ) * b ^ k)) :
    stepMean (tiltedStepLaw p (Real.log b) ((summable_exp_log_mul_iff p hb).mpr hsum)) =
      tiltMean (stepWeights p) b := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw_log p hb hsum 1]
  simp only [pow_one]
  unfold tiltMean
  rw [weightPGF_re_eq_tsum]

lemma stepVariance_tiltedStepLaw (p : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hsum : Summable (fun k : ℕ => (stepWeights p k : ℝ) * b ^ k)) :
    stepVariance (tiltedStepLaw p (Real.log b) ((summable_exp_log_mul_iff p hb).mpr hsum)) =
      tiltedVariance (stepWeights p) b := by
  let ν := tiltedStepLaw p (Real.log b) ((summable_exp_log_mul_iff p hb).mpr hsum)
  have hmean := stepMean_tiltedStepLaw p hb hsum
  have hsecond : stepSecondMoment ν = tiltedRawSecond (stepWeights p) b := by
    change stepRawMoment ν 2 = _
    rw [stepRawMoment_tiltedStepLaw_log p hb hsum 2]
    unfold tiltedRawSecond
    rw [weightPGF_re_eq_tsum]
  unfold stepVariance tiltedVariance
  rw [hmean, hsecond]

lemma tiltedStepLaw_apply_pos_iff (p : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (p k).toReal)) (k : ℕ) :
    0 < (tiltedStepLaw p θ hθ k).toReal ↔ 0 < (p k).toReal := by
  rw [tiltedStepLaw_apply_toReal p θ hθ k]
  have hZ : 0 < tiltMass p θ := tiltMass_pos_of_pmf p θ hθ
  have hexp : 0 < Real.exp (θ * (k : ℝ)) := Real.exp_pos _
  rw [div_pos_iff_of_pos_right hZ, mul_pos_iff_of_pos_left hexp]

lemma tiltedStepLaw_ne_zero_iff (p : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (p k).toReal)) (k : ℕ) :
    tiltedStepLaw p θ hθ k ≠ 0 ↔ p k ≠ 0 := by
  have h1 := tiltedStepLaw_apply_pos_iff p θ hθ k
  have hp : p k ≠ 0 ↔ 0 < (p k).toReal := by
    constructor
    · intro hk
      exact ENNReal.toReal_pos hk (PMF.apply_ne_top p k)
    · intro h h0
      rw [h0] at h
      simp at h
  have ht : tiltedStepLaw p θ hθ k ≠ 0 ↔ 0 < (tiltedStepLaw p θ hθ k).toReal := by
    constructor
    · intro hk
      exact ENNReal.toReal_pos hk (PMF.apply_ne_top _ k)
    · intro h h0
      rw [h0] at h
      simp at h
  rw [ht, hp, h1]

lemma hasSpan_tiltedStepLaw {p : PMF ℕ} (hspan : HasSpan (stepIntegerMeasure p) 1)
    (θ : ℝ) (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (p k).toReal)) :
    HasSpan (stepIntegerMeasure (tiltedStepLaw p θ hθ)) 1 := by
  rw [weightSpanOne_iff_hasSpan] at hspan ⊢
  intro d a hd
  apply hspan d a
  intro k hk
  exact hd k ((tiltedStepLaw_ne_zero_iff p θ hθ k).mpr hk)

set_option maxHeartbeats 600000 in
lemma hasExponentialMomentNeighborhood_tiltedStepLaw (p : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hbρ : ENNReal.ofReal b < weightRadius (stepWeights p))
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (p k).toReal)) :
    ∃ η : ℝ, HasExponentialMomentNeighborhood (tiltedStepLaw p (Real.log b) hθ) η := by
  obtain ⟨b', hbb', hb'ρ⟩ := exists_between_lt_weightRadius (stepWeights p) hb hbρ
  have hb' : 0 < b' := hb.trans hbb'
  let η : ℝ := Real.log (b' / b)
  have hηpos : 0 < η := Real.log_pos (by rw [lt_div_iff₀ hb, one_mul]; exact hbb')
  refine ⟨η, hηpos, ?_⟩
  intro θ hθmem
  have hθle : θ ≤ η := hθmem.2
  have hbound : b * Real.exp θ ≤ b' := by
    calc
      b * Real.exp θ ≤ b * Real.exp η := by gcongr
      _ = b * (b' / b) := by
        dsimp [η]
        rw [Real.exp_log (by positivity)]
      _ = b' := by field_simp [hb.ne']
  have hpos : 0 < b * Real.exp θ := mul_pos hb (Real.exp_pos _)
  have hsum' := summable_weight_pow (stepWeights p) hpos (by
    refine lt_of_le_of_lt ?_ hb'ρ
    exact ENNReal.ofReal_le_ofReal hbound)
  have hZ := tiltMass_pos_of_pmf p (Real.log b) hθ
  have hfun : (fun k : ℕ => Real.exp (θ * (k : ℝ)) *
      (tiltedStepLaw p (Real.log b) hθ k).toReal) =
      fun k : ℕ => ((b * Real.exp θ) ^ k * (stepWeights p k : ℝ)) / tiltMass p (Real.log b) := by
    funext k
    rw [tiltedStepLaw_apply_toReal p (Real.log b) hθ k]
    have hw : (stepWeights p k : ℝ) = (p k).toReal := by
      rw [stepWeights, ENNReal.coe_toNNReal_eq_toReal]
    have hexp : Real.exp (θ * (k : ℝ)) * Real.exp (Real.log b * (k : ℝ)) =
        (b * Real.exp θ) ^ k := by
      have h1 : θ * (k : ℝ) + Real.log b * (k : ℝ) = (k : ℝ) * (θ + Real.log b) := by ring
      rw [← Real.exp_add, h1, Real.exp_nat_mul, Real.exp_add, Real.exp_log hb, mul_comm]
    calc
      Real.exp (θ * (k : ℝ)) * (Real.exp (Real.log b * (k : ℝ)) * (p k).toReal /
          tiltMass p (Real.log b)) =
          (Real.exp (θ * (k : ℝ)) * Real.exp (Real.log b * (k : ℝ))) *
            (p k).toReal / tiltMass p (Real.log b) := by ring
      _ = (b * Real.exp θ) ^ k * (p k).toReal / tiltMass p (Real.log b) := by rw [hexp]
      _ = (b * Real.exp θ) ^ k * (stepWeights p k : ℝ) / tiltMass p (Real.log b) := by rw [hw]
  rw [hfun]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hsum'.div_const (tiltMass p (Real.log b))

lemma tiltedStepLaw_tiltedStepLaw (p : PMF ℕ) (θ₁ θ₂ : ℝ)
    (h₁ : Summable (fun k : ℕ => Real.exp (θ₁ * (k : ℝ)) * (p k).toReal))
    (h₂ : Summable (fun k : ℕ => Real.exp (θ₂ * (k : ℝ)) *
      (tiltedStepLaw p θ₁ h₁ k).toReal))
    (h₁₂ : Summable (fun k : ℕ => Real.exp ((θ₁ + θ₂) * (k : ℝ)) * (p k).toReal)) :
    tiltedStepLaw (tiltedStepLaw p θ₁ h₁) θ₂ h₂ = tiltedStepLaw p (θ₁ + θ₂) h₁₂ := by
  apply PMF.ext
  intro k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ k) (PMF.apply_ne_top _ k)).mp
  have hZ₁ : tiltMass p θ₁ ≠ 0 := (tiltMass_pos_of_pmf p θ₁ h₁).ne'
  have hZ₂ : tiltMass (tiltedStepLaw p θ₁ h₁) θ₂ ≠ 0 :=
    (tiltMass_pos_of_pmf _ θ₂ h₂).ne'
  have hZ₁₂ : tiltMass p (θ₁ + θ₂) ≠ 0 := (tiltMass_pos_of_pmf p (θ₁ + θ₂) h₁₂).ne'
  have hmass : tiltMass (tiltedStepLaw p θ₁ h₁) θ₂ = tiltMass p (θ₁ + θ₂) / tiltMass p θ₁ := by
    unfold tiltMass
    simp_rw [tiltedStepLaw_apply_toReal p θ₁ h₁]
    have hfun : (fun j : ℕ => Real.exp (θ₂ * (j : ℝ)) *
        (Real.exp (θ₁ * (j : ℝ)) * (p j).toReal / tiltMass p θ₁)) =
        fun j : ℕ => (Real.exp ((θ₁ + θ₂) * (j : ℝ)) * (p j).toReal) / tiltMass p θ₁ := by
      funext j
      calc
        Real.exp (θ₂ * (j : ℝ)) * (Real.exp (θ₁ * (j : ℝ)) * (p j).toReal / tiltMass p θ₁) =
            (Real.exp (θ₂ * (j : ℝ)) * Real.exp (θ₁ * (j : ℝ)) * (p j).toReal) /
              tiltMass p θ₁ := by ring
        _ = (Real.exp ((θ₁ + θ₂) * (j : ℝ)) * (p j).toReal) / tiltMass p θ₁ := by
          rw [← Real.exp_add]
          congr 2
          ring
    rw [hfun, tsum_div_const]
    rfl
  rw [tiltedStepLaw_apply_toReal (tiltedStepLaw p θ₁ h₁) θ₂ h₂ k,
    tiltedStepLaw_apply_toReal p (θ₁ + θ₂) h₁₂ k,
    tiltedStepLaw_apply_toReal p θ₁ h₁ k, hmass]
  have hexp : Real.exp (θ₂ * (k : ℝ)) * Real.exp ((k : ℝ) * θ₁) =
      Real.exp ((k : ℝ) * (θ₁ + θ₂)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [hZ₁, hZ₁₂]
  rw [hexp]
  ring



lemma exists_support_gt_of_tiltMean_gt {w : ℕ → ℝ≥0} (hw : ∃ k : ℕ, 0 < w k) {γ b : ℝ}
    (hb : 0 < b) (hbρ : ENNReal.ofReal b < weightRadius w)
    (hgt : γ < tiltMean w b) :
    ∃ k : ℕ, w k ≠ 0 ∧ γ < (k : ℝ) := by
  by_contra h
  push Not at h
  have hA : Summable (fun k : ℕ => (w k : ℝ) * b ^ k) := summable_weight_pow w hb hbρ
  have hB : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * b ^ k) := by
    simpa using summable_weight_pow_mul_pow w 1 hb hbρ
  have hApos : 0 < ∑' k : ℕ, (w k : ℝ) * b ^ k := by
    have := weightPGF_re_pos w hb hbρ hw
    rwa [weightPGF_re_eq_tsum] at this
  have hle : (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * b ^ k) ≤
      γ * (∑' k : ℕ, (w k : ℝ) * b ^ k) := by
    rw [← tsum_mul_left]
    apply Summable.tsum_le_tsum ?_ hB (hA.mul_left γ)
    intro k
    by_cases hk : w k = 0
    · simp [hk]
    · have hk' : (k : ℝ) ≤ γ := h k hk
      have hw0 : (0 : ℝ) ≤ (w k : ℝ) := NNReal.coe_nonneg _
      calc
        (k : ℝ) * (w k : ℝ) * b ^ k = ((k : ℝ) * (w k : ℝ)) * b ^ k := by ring
        _ ≤ (γ * (w k : ℝ)) * b ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hw0) (pow_nonneg hb.le k)
        _ = γ * ((w k : ℝ) * b ^ k) := by ring
  have : tiltMean w b ≤ γ := by
    unfold tiltMean
    rw [div_le_iff₀ hApos]
    simpa [mul_comm] using hle
  exact not_lt_of_ge this hgt

lemma summable_P_N (w : ℕ → ℝ≥0) (γ : ℝ) {x xs : ℝ} (hx : 0 < x) (hs : 0 < xs)
    (hxs : x ≤ xs) (hxsρ : ENNReal.ofReal xs < weightRadius w) :
    Summable (fun k : ℕ => max ((k : ℝ) - γ) 0 * (w k : ℝ) * x ^ k) ∧
      Summable (fun k : ℕ => max (γ - (k : ℝ)) 0 * (w k : ℝ) * x ^ k) := by
  have hA : Summable (fun k : ℕ => (w k : ℝ) * xs ^ k) := summable_weight_pow w hs hxsρ
  have hB : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * xs ^ k) := by
    simpa using summable_weight_pow_mul_pow w 1 hs hxsρ
  have hdom : Summable (fun k : ℕ => ((k : ℝ) + |γ|) * (w k : ℝ) * xs ^ k) := by
    have h1 := hB.add (hA.mul_left |γ|)
    refine h1.congr (fun k => ?_)
    ring
  have hle_x : ∀ k : ℕ, x ^ k ≤ xs ^ k := fun k => pow_le_pow_left₀ hx.le hxs k
  constructor
  · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
    have hmax : max ((k : ℝ) - γ) 0 ≤ (k : ℝ) + |γ| := by
      have h1 : (k : ℝ) - γ ≤ |(k : ℝ) - γ| := le_abs_self _
      have h2 : |(k : ℝ) - γ| ≤ (k : ℝ) + |γ| := by
        simpa [abs_of_nonneg (show 0 ≤ (k : ℝ) from Nat.cast_nonneg k)] using abs_sub (k : ℝ) γ
      exact max_le (le_trans h1 h2) (by positivity)
    calc
      max ((k : ℝ) - γ) 0 * (w k : ℝ) * x ^ k ≤
          ((k : ℝ) + |γ|) * (w k : ℝ) * xs ^ k := by
        gcongr
      _ = ((k : ℝ) + |γ|) * (w k : ℝ) * xs ^ k := rfl
  · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
    have hmax : max (γ - (k : ℝ)) 0 ≤ (k : ℝ) + |γ| := by
      have h1 : γ - (k : ℝ) = -((k : ℝ) - γ) := by ring
      have h2 : γ - (k : ℝ) ≤ |γ - (k : ℝ)| := le_abs_self _
      have h3 : |γ - (k : ℝ)| = |(k : ℝ) - γ| := abs_sub_comm _ _
      have h4 : |(k : ℝ) - γ| ≤ (k : ℝ) + |γ| := by
        simpa [abs_of_nonneg (show 0 ≤ (k : ℝ) from Nat.cast_nonneg k)] using abs_sub (k : ℝ) γ
      exact max_le (by linarith) (by positivity)
    gcongr

lemma tiltMean_sub_eq_div_PN {w : ℕ → ℝ≥0} (hw : ∃ k : ℕ, 0 < w k) {γ x : ℝ} (hx : 0 < x)
    (hxρ : ENNReal.ofReal x < weightRadius w) :
    tiltMean w x - γ =
      ((∑' k : ℕ, max ((k : ℝ) - γ) 0 * (w k : ℝ) * x ^ k) -
        (∑' k : ℕ, max (γ - (k : ℝ)) 0 * (w k : ℝ) * x ^ k)) /
        (∑' k : ℕ, (w k : ℝ) * x ^ k) := by
  have hA : Summable (fun k : ℕ => (w k : ℝ) * x ^ k) := summable_weight_pow w hx hxρ
  have hB : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * x ^ k) := by
    simpa using summable_weight_pow_mul_pow w 1 hx hxρ
  have hP : Summable (fun k : ℕ => max ((k : ℝ) - γ) 0 * (w k : ℝ) * x ^ k) :=
    (summable_P_N w γ hx hx le_rfl hxρ).1
  have hN : Summable (fun k : ℕ => max (γ - (k : ℝ)) 0 * (w k : ℝ) * x ^ k) :=
    (summable_P_N w γ hx hx le_rfl hxρ).2
  have hPN : (∑' k : ℕ, max ((k : ℝ) - γ) 0 * (w k : ℝ) * x ^ k) -
      (∑' k : ℕ, max (γ - (k : ℝ)) 0 * (w k : ℝ) * x ^ k) =
      (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * x ^ k) -
        γ * (∑' k : ℕ, (w k : ℝ) * x ^ k) := by
    rw [← hP.tsum_sub hN, ← tsum_mul_left, ← hB.tsum_sub (hA.mul_left γ)]
    apply tsum_congr
    intro k
    rcases le_total (k : ℝ) γ with hk | hk
    · have h1 : max ((k : ℝ) - γ) 0 = 0 := max_eq_right (by linarith)
      have h2 : max (γ - (k : ℝ)) 0 = γ - (k : ℝ) := max_eq_left (by linarith)
      rw [h1, h2]
      ring
    · have h1 : max ((k : ℝ) - γ) 0 = (k : ℝ) - γ := max_eq_left (by linarith)
      have h2 : max (γ - (k : ℝ)) 0 = 0 := max_eq_right (by linarith)
      rw [h1, h2]
      ring
  have hApos : 0 < ∑' k : ℕ, (w k : ℝ) * x ^ k := by
    have := weightPGF_re_pos w hx hxρ hw
    rwa [weightPGF_re_eq_tsum] at this
  unfold tiltMean
  have hEq : (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * x ^ k) /
        (∑' k : ℕ, (w k : ℝ) * x ^ k) - γ =
      ((∑' k : ℕ, (k : ℝ) * (w k : ℝ) * x ^ k) -
        γ * (∑' k : ℕ, (w k : ℝ) * x ^ k)) / (∑' k : ℕ, (w k : ℝ) * x ^ k) := by
    field_simp [hApos.ne']
  rw [hEq, ← hPN]



noncomputable def tiltP (w : ℕ → ℝ≥0) (γ x : ℝ) : ℝ :=
  ∑' k : ℕ, max ((k : ℝ) - γ) 0 * (w k : ℝ) * x ^ k

noncomputable def tiltN (w : ℕ → ℝ≥0) (γ x : ℝ) : ℝ :=
  ∑' k : ℕ, max (γ - (k : ℝ)) 0 * (w k : ℝ) * x ^ k

lemma tiltP_div_le {w : ℕ → ℝ≥0} {γ : ℝ} {m : ℕ} {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hle : b₁ ≤ b₂)
    (hb₂ρ : ENNReal.ofReal b₂ < weightRadius w)
    (hm_le : ∀ k : ℕ, w k ≠ 0 → γ < (k : ℝ) → m ≤ k) :
    tiltP w γ b₁ / b₁ ^ m ≤ tiltP w γ b₂ / b₂ ^ m := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hle
  have hP₁ : Summable (fun k : ℕ => max ((k : ℝ) - γ) 0 * (w k : ℝ) * b₁ ^ k) :=
    (summable_P_N w γ hb₁ hb₂ hle hb₂ρ).1
  have hP₂ : Summable (fun k : ℕ => max ((k : ℝ) - γ) 0 * (w k : ℝ) * b₂ ^ k) :=
    (summable_P_N w γ hb₂ hb₂ le_rfl hb₂ρ).1
  have hpt : ∀ k : ℕ, max ((k : ℝ) - γ) 0 * (w k : ℝ) * b₁ ^ k / b₁ ^ m ≤
      max ((k : ℝ) - γ) 0 * (w k : ℝ) * b₂ ^ k / b₂ ^ m := by
    intro k
    by_cases hmax : max ((k : ℝ) - γ) 0 = 0
    · simp [hmax]
    · have hγk : γ < (k : ℝ) := by
        by_contra hge
        push Not at hge
        exact hmax (max_eq_right (by linarith))
      by_cases hwk : w k = 0
      · simp [hwk]
      · have hmk : m ≤ k := hm_le k hwk hγk
        have hb1pow : b₁ ^ k / b₁ ^ m = b₁ ^ (k - m) := by
          rw [pow_sub₀ b₁ hb₁.ne' hmk, div_eq_mul_inv]
        have hb2pow : b₂ ^ k / b₂ ^ m = b₂ ^ (k - m) := by
          rw [pow_sub₀ b₂ hb₂.ne' hmk, div_eq_mul_inv]
        rw [mul_div_assoc, mul_div_assoc, hb1pow, hb2pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₁.le hle (k - m)) (by positivity)
  have hsum := Summable.tsum_le_tsum hpt (hP₁.div_const (b₁ ^ m)) (hP₂.div_const (b₂ ^ m))
  simpa [tiltP, tsum_div_const] using hsum

lemma tiltN_div_lt {w : ℕ → ℝ≥0} {γ : ℝ} {m i : ℕ} {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hlt : b₁ < b₂)
    (hb₂ρ : ENNReal.ofReal b₂ < weightRadius w)
    (hm_γ : γ < (m : ℝ)) (hi_lt : i < m) (hi_γ : (i : ℝ) < γ) (hwi : 0 < w i)
    (hm_below : ∀ k : ℕ, w k ≠ 0 → k < m → (k : ℝ) ≤ γ) :
    tiltN w γ b₂ / b₂ ^ m < tiltN w γ b₁ / b₁ ^ m := by
  have hb₂ : 0 < b₂ := hb₁.trans hlt
  have hN₁ : Summable (fun k : ℕ => max (γ - (k : ℝ)) 0 * (w k : ℝ) * b₁ ^ k) :=
    (summable_P_N w γ hb₁ hb₂ hlt.le hb₂ρ).2
  have hN₂ : Summable (fun k : ℕ => max (γ - (k : ℝ)) 0 * (w k : ℝ) * b₂ ^ k) :=
    (summable_P_N w γ hb₂ hb₂ le_rfl hb₂ρ).2
  have hle : ∀ k : ℕ, max (γ - (k : ℝ)) 0 * (w k : ℝ) * b₂ ^ k / b₂ ^ m ≤
      max (γ - (k : ℝ)) 0 * (w k : ℝ) * b₁ ^ k / b₁ ^ m := by
    intro k
    by_cases hkm : m ≤ k
    · have h0 : max (γ - (k : ℝ)) 0 = 0 := max_eq_right (by
        have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkm
        linarith)
      simp [h0]
    · have hklt : k < m := Nat.lt_of_not_ge hkm
      by_cases hwk : w k = 0
      · simp [hwk]
      · have hkγ : (k : ℝ) ≤ γ := hm_below k hwk hklt
        have hkpow : b₂ ^ k / b₂ ^ m = 1 / b₂ ^ (m - k) := by
          have hmk : k ≤ m := hklt.le
          rw [pow_sub₀ b₂ hb₂.ne' hmk]
          field_simp [pow_ne_zero k hb₂.ne', pow_ne_zero m hb₂.ne']
        have hkpow1 : b₁ ^ k / b₁ ^ m = 1 / b₁ ^ (m - k) := by
          have hmk : k ≤ m := hklt.le
          rw [pow_sub₀ b₁ hb₁.ne' hmk]
          field_simp [pow_ne_zero k hb₁.ne', pow_ne_zero m hb₁.ne']
        rw [mul_div_assoc, mul_div_assoc, hkpow, hkpow1]
        have hmax : max (γ - (k : ℝ)) 0 = γ - (k : ℝ) := max_eq_left (by linarith)
        rw [hmax]
        have hnonneg : 0 ≤ (γ - (k : ℝ)) * (w k : ℝ) :=
          mul_nonneg (by linarith) (NNReal.coe_nonneg _)
        have hpowle : 1 / b₂ ^ (m - k) ≤ 1 / b₁ ^ (m - k) := by
          apply one_div_le_one_div_of_le
          · positivity
          · exact pow_le_pow_left₀ hb₁.le hlt.le (m - k)
        exact mul_le_mul_of_nonneg_left hpowle hnonneg
  have hstrict : max (γ - (i : ℝ)) 0 * (w i : ℝ) * b₂ ^ i / b₂ ^ m <
      max (γ - (i : ℝ)) 0 * (w i : ℝ) * b₁ ^ i / b₁ ^ m := by
    have hmax : max (γ - (i : ℝ)) 0 = γ - (i : ℝ) := max_eq_left (by linarith)
    have hwi' : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hwi
    have hcoef : 0 < (γ - (i : ℝ)) * (w i : ℝ) := mul_pos (by linarith) hwi'
    have hpowlt : 1 / b₂ ^ (m - i) < 1 / b₁ ^ (m - i) := by
      apply one_div_lt_one_div_of_lt
      · positivity
      · exact pow_lt_pow_left₀ hlt hb₁.le (Nat.sub_pos_of_lt hi_lt).ne'
    have hkpow : b₂ ^ i / b₂ ^ m = 1 / b₂ ^ (m - i) := by
      rw [pow_sub₀ b₂ hb₂.ne' hi_lt.le]
      field_simp [pow_ne_zero i hb₂.ne', pow_ne_zero m hb₂.ne']
    have hkpow1 : b₁ ^ i / b₁ ^ m = 1 / b₁ ^ (m - i) := by
      rw [pow_sub₀ b₁ hb₁.ne' hi_lt.le]
      field_simp [pow_ne_zero i hb₁.ne', pow_ne_zero m hb₁.ne']
    rw [mul_div_assoc, mul_div_assoc, hkpow, hkpow1, hmax]
    exact mul_lt_mul_of_pos_left hpowlt hcoef
  have hsum := Summable.tsum_lt_tsum hle hstrict (hN₂.div_const (b₂ ^ m)) (hN₁.div_const (b₁ ^ m))
  simpa [tiltN, tsum_div_const] using hsum



lemma exists_support_gt_of_eq_tiltMean {w : ℕ → ℝ≥0} (hspan : WeightSpanOne w) {x : ℝ}
    (hx : 0 < x) (hxρ : ENNReal.ofReal x < weightRadius w) :
    ∃ k : ℕ, w k ≠ 0 ∧ tiltMean w x < (k : ℝ) := by
  by_contra h
  push Not at h
  obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := exists_two_support_of_weightSpanOne hspan
  have hA : Summable (fun k : ℕ => (w k : ℝ) * x ^ k) := summable_weight_pow w hx hxρ
  have hB : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * x ^ k) := by
    simpa using summable_weight_pow_mul_pow w 1 hx hxρ
  have hApos : 0 < ∑' k : ℕ, (w k : ℝ) * x ^ k := by
    have := weightPGF_re_pos w hx hxρ (exists_pos_weight_of_weightSpanOne hspan)
    rwa [weightPGF_re_eq_tsum] at this
  let γ := tiltMean w x
  have hle : ∀ k : ℕ, (k : ℝ) * (w k : ℝ) * x ^ k ≤ γ * ((w k : ℝ) * x ^ k) := by
    intro k
    by_cases hk : w k = 0
    · simp [hk]
    · have hk' : (k : ℝ) ≤ γ := by simpa [γ] using h k hk
      have hw0 : (0 : ℝ) ≤ (w k : ℝ) * x ^ k := by positivity
      calc
        (k : ℝ) * (w k : ℝ) * x ^ k = (k : ℝ) * ((w k : ℝ) * x ^ k) := by ring
        _ ≤ γ * ((w k : ℝ) * x ^ k) := mul_le_mul_of_nonneg_right hk' hw0
  have hEq : γ * (∑' k : ℕ, (w k : ℝ) * x ^ k) =
      ∑' k : ℕ, (k : ℝ) * (w k : ℝ) * x ^ k := by
    dsimp [γ]
    unfold tiltMean
    field_simp [hApos.ne']
  have hstr : ∃ k : ℕ, (k : ℝ) * (w k : ℝ) * x ^ k < γ * ((w k : ℝ) * x ^ k) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨k₁, ?_⟩
      have hk1' : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hlt
      have hk2le : (k₂ : ℝ) ≤ γ := by simpa [γ] using h k₂ (pos_iff_ne_zero.mp hk₂)
      have hk1lt : (k₁ : ℝ) < γ := lt_of_lt_of_le hk1' hk2le
      have hw : 0 < (w k₁ : ℝ) * x ^ k₁ := by
        have : (0 : ℝ) < (w k₁ : ℝ) := by exact_mod_cast hk₁
        positivity
      calc
        (k₁ : ℝ) * (w k₁ : ℝ) * x ^ k₁ = (k₁ : ℝ) * ((w k₁ : ℝ) * x ^ k₁) := by ring
        _ < γ * ((w k₁ : ℝ) * x ^ k₁) := mul_lt_mul_of_pos_right hk1lt hw
    · refine ⟨k₂, ?_⟩
      have hk2' : (k₂ : ℝ) < (k₁ : ℝ) := by exact_mod_cast hgt
      have hk1le : (k₁ : ℝ) ≤ γ := by simpa [γ] using h k₁ (pos_iff_ne_zero.mp hk₁)
      have hk2lt : (k₂ : ℝ) < γ := lt_of_lt_of_le hk2' hk1le
      have hw : 0 < (w k₂ : ℝ) * x ^ k₂ := by
        have : (0 : ℝ) < (w k₂ : ℝ) := by exact_mod_cast hk₂
        positivity
      calc
        (k₂ : ℝ) * (w k₂ : ℝ) * x ^ k₂ = (k₂ : ℝ) * ((w k₂ : ℝ) * x ^ k₂) := by ring
        _ < γ * ((w k₂ : ℝ) * x ^ k₂) := mul_lt_mul_of_pos_right hk2lt hw
  obtain ⟨k, hk⟩ := hstr
  have hlt_sum : (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * x ^ k) <
      γ * (∑' k : ℕ, (w k : ℝ) * x ^ k) := by
    simpa [tsum_mul_left] using Summable.tsum_lt_tsum hle hk hB (hA.mul_left γ)
  rw [hEq] at hlt_sum
  exact lt_irrefl _ hlt_sum



lemma leastPositiveDegree_lt_tiltMean {w : ℕ → ℝ≥0} (hspan : WeightSpanOne w) {x : ℝ}
    (hx : 0 < x) (hxρ : ENNReal.ofReal x < weightRadius w) :
    (leastPositiveDegree w : ℝ) < tiltMean w x := by
  let i := leastPositiveDegree w
  have hw : ∃ k : ℕ, 0 < w k := exists_pos_weight_of_weightSpanOne hspan
  have hwi : 0 < w i := by
    change 0 < w (leastPositiveDegree w)
    exact pos_iff_ne_zero.mpr (Nat.sInf_mem (show ∃ k : ℕ, w k ≠ 0 from by
      obtain ⟨k, hk⟩ := hw; exact ⟨k, ne_of_gt hk⟩))
  obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := exists_two_support_of_weightSpanOne hspan
  have hA : Summable (fun k : ℕ => (w k : ℝ) * x ^ k) := summable_weight_pow w hx hxρ
  have hB : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * x ^ k) := by
    simpa using summable_weight_pow_mul_pow w 1 hx hxρ
  have hApos : 0 < ∑' k : ℕ, (w k : ℝ) * x ^ k := by
    have := weightPGF_re_pos w hx hxρ hw
    rwa [weightPGF_re_eq_tsum] at this
  have hle : ∀ k : ℕ, (i : ℝ) * ((w k : ℝ) * x ^ k) ≤ (k : ℝ) * (w k : ℝ) * x ^ k := by
    intro k
    by_cases hk : w k = 0
    · simp [hk]
    · have hik : i ≤ k := Nat.sInf_le (show k ∈ {j : ℕ | w j ≠ 0} from hk)
      have hik' : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
      have hw0 : (0 : ℝ) ≤ (w k : ℝ) * x ^ k := by positivity
      calc
        (i : ℝ) * ((w k : ℝ) * x ^ k) ≤ (k : ℝ) * ((w k : ℝ) * x ^ k) :=
          mul_le_mul_of_nonneg_right hik' hw0
        _ = (k : ℝ) * (w k : ℝ) * x ^ k := by ring
  have hstr : ∃ k : ℕ, (i : ℝ) * ((w k : ℝ) * x ^ k) < (k : ℝ) * (w k : ℝ) * x ^ k := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨k₂, ?_⟩
      have hik : i < k₂ := Nat.lt_of_le_of_lt (Nat.sInf_le (show k₁ ∈ {j : ℕ | w j ≠ 0} from pos_iff_ne_zero.mp hk₁)) hlt
      have hik' : (i : ℝ) < (k₂ : ℝ) := by exact_mod_cast hik
      have hw0 : 0 < (w k₂ : ℝ) * x ^ k₂ := by
        have : (0 : ℝ) < (w k₂ : ℝ) := by exact_mod_cast hk₂
        positivity
      calc
        (i : ℝ) * ((w k₂ : ℝ) * x ^ k₂) < (k₂ : ℝ) * ((w k₂ : ℝ) * x ^ k₂) :=
          mul_lt_mul_of_pos_right hik' hw0
        _ = (k₂ : ℝ) * (w k₂ : ℝ) * x ^ k₂ := by ring
    · refine ⟨k₁, ?_⟩
      have hik : i < k₁ := Nat.lt_of_le_of_lt (Nat.sInf_le (show k₂ ∈ {j : ℕ | w j ≠ 0} from pos_iff_ne_zero.mp hk₂)) hgt
      have hik' : (i : ℝ) < (k₁ : ℝ) := by exact_mod_cast hik
      have hw0 : 0 < (w k₁ : ℝ) * x ^ k₁ := by
        have : (0 : ℝ) < (w k₁ : ℝ) := by exact_mod_cast hk₁
        positivity
      calc
        (i : ℝ) * ((w k₁ : ℝ) * x ^ k₁) < (k₁ : ℝ) * ((w k₁ : ℝ) * x ^ k₁) :=
          mul_lt_mul_of_pos_right hik' hw0
        _ = (k₁ : ℝ) * (w k₁ : ℝ) * x ^ k₁ := by ring
  obtain ⟨k, hk⟩ := hstr
  have hlt_sum : (i : ℝ) * (∑' k : ℕ, (w k : ℝ) * x ^ k) <
      ∑' k : ℕ, (k : ℝ) * (w k : ℝ) * x ^ k := by
    simpa [tsum_mul_left] using Summable.tsum_lt_tsum hle hk (hA.mul_left (i : ℝ)) hB
  unfold tiltMean
  rw [lt_div_iff₀ hApos]
  simpa [mul_comm] using hlt_sum

lemma tiltMean_lt_of_lt_eq {w : ℕ → ℝ≥0} (hspan : WeightSpanOne w) {γ b b' : ℝ}
    (hb : InteriorTilt w b) (hmean : tiltMean w b = γ)
    (hb' : InteriorTilt w b') (hlt : b' < b)
    (hb'ρ : ENNReal.ofReal b' < weightRadius w) :
    tiltMean w b' < γ := by
  have hw : ∃ k : ℕ, 0 < w k := exists_pos_weight_of_weightSpanOne hspan
  have hwgt : ∃ k : ℕ, w k ≠ 0 ∧ γ < (k : ℝ) := by
    rw [← hmean]
    exact exists_support_gt_of_eq_tiltMean hspan hb.1 hb.2
  have hlower : (leastPositiveDegree w : ℝ) < γ := by
    rw [← hmean]
    exact leastPositiveDegree_lt_tiltMean hspan hb.1 hb.2
  let m : ℕ := sInf {k : ℕ | w k ≠ 0 ∧ γ < (k : ℝ)}
  have hmem : w m ≠ 0 ∧ γ < (m : ℝ) := Nat.sInf_mem hwgt
  have hm_le : ∀ k : ℕ, w k ≠ 0 → γ < (k : ℝ) → m ≤ k := by
    intro k hk hγk
    exact Nat.sInf_le ⟨hk, hγk⟩
  have hm_below : ∀ k : ℕ, w k ≠ 0 → k < m → (k : ℝ) ≤ γ := by
    intro k hk hklt
    by_contra h
    push Not at h
    exact not_lt_of_ge (hm_le k hk h) hklt
  let i := leastPositiveDegree w
  have hi_lt : i < m := by
    have h1 : (i : ℝ) < γ := hlower
    have h2 : γ < (m : ℝ) := hmem.2
    exact_mod_cast (lt_trans h1 h2)
  have hi_γ : (i : ℝ) < γ := hlower
  have hi_w : 0 < w i := by
    change 0 < w (leastPositiveDegree w)
    exact pos_iff_ne_zero.mpr (Nat.sInf_mem (show ∃ k : ℕ, w k ≠ 0 from by
      obtain ⟨k, hk⟩ := hw; exact ⟨k, ne_of_gt hk⟩))
  have hP := tiltP_div_le hb'.1 hlt.le hb.2 hm_le
  have hN := tiltN_div_lt hb'.1 hlt hb.2 hmem.2 hi_lt hi_γ hi_w hm_below
  have hA_b : 0 < ∑' k : ℕ, (w k : ℝ) * b ^ k := by
    have := weightPGF_re_pos w hb.1 hb.2 hw
    rwa [weightPGF_re_eq_tsum] at this
  have hA_b' : 0 < ∑' k : ℕ, (w k : ℝ) * (b' ^ k) := by
    have := weightPGF_re_pos w hb'.1 hb'ρ hw
    rwa [weightPGF_re_eq_tsum] at this
  have hPNb : tiltP w γ b - tiltN w γ b = 0 := by
    have h := tiltMean_sub_eq_div_PN (γ := γ) hw hb.1 hb.2
    rw [hmean, sub_self] at h
    have h0 : (tiltP w γ b - tiltN w γ b) /
        (∑' k : ℕ, (w k : ℝ) * b ^ k) = 0 := h.symm
    exact (div_eq_zero_iff.mp h0).resolve_right hA_b.ne'
  have hPb_eq_Nb : tiltP w γ b / b ^ m = tiltN w γ b / b ^ m := by
    have hEq : tiltP w γ b = tiltN w γ b := sub_eq_zero.mp hPNb
    rw [hEq]
  have hlt_div : tiltP w γ b' / b' ^ m < tiltN w γ b' / b' ^ m := by
    calc
      tiltP w γ b' / b' ^ m ≤ tiltP w γ b / b ^ m := hP
      _ = tiltN w γ b / b ^ m := hPb_eq_Nb
      _ < tiltN w γ b' / b' ^ m := hN
  have hPNb' : tiltP w γ b' - tiltN w γ b' < 0 := by
    have h := (div_lt_div_iff₀ (pow_pos hb'.1 m) (pow_pos hb'.1 m)).mp hlt_div
    have hpow := pow_pos hb'.1 m
    nlinarith
  have hEqb' := tiltMean_sub_eq_div_PN (γ := γ) hw hb'.1 hb'ρ
  have hdivneg : (tiltP w γ b' - tiltN w γ b') /
      (∑' k : ℕ, (w k : ℝ) * b' ^ k) < 0 :=
    div_neg_of_neg_of_pos hPNb' hA_b'
  have hEqb'' : tiltMean w b' - γ =
      (tiltP w γ b' - tiltN w γ b') / (∑' k : ℕ, (w k : ℝ) * b' ^ k) := by
    simpa [tiltP, tiltN] using hEqb'
  linarith



lemma tiltMean_gt_of_gt_eq {w : ℕ → ℝ≥0} (hspan : WeightSpanOne w) {γ b b' : ℝ}
    (hb : InteriorTilt w b) (hmean : tiltMean w b = γ)
    (hb' : InteriorTilt w b') (hgt : b < b')
    (hb'ρ : ENNReal.ofReal b' < weightRadius w) :
    γ < tiltMean w b' := by
  have hw : ∃ k : ℕ, 0 < w k := exists_pos_weight_of_weightSpanOne hspan
  have hwgt : ∃ k : ℕ, w k ≠ 0 ∧ γ < (k : ℝ) := by
    rw [← hmean]
    exact exists_support_gt_of_eq_tiltMean hspan hb.1 hb.2
  have hlower : (leastPositiveDegree w : ℝ) < γ := by
    rw [← hmean]
    exact leastPositiveDegree_lt_tiltMean hspan hb.1 hb.2
  let m : ℕ := sInf {k : ℕ | w k ≠ 0 ∧ γ < (k : ℝ)}
  have hmem : w m ≠ 0 ∧ γ < (m : ℝ) := Nat.sInf_mem hwgt
  have hm_le : ∀ k : ℕ, w k ≠ 0 → γ < (k : ℝ) → m ≤ k := by
    intro k hk hγk
    exact Nat.sInf_le ⟨hk, hγk⟩
  have hm_below : ∀ k : ℕ, w k ≠ 0 → k < m → (k : ℝ) ≤ γ := by
    intro k hk hklt
    by_contra h
    push Not at h
    exact not_lt_of_ge (hm_le k hk h) hklt
  let i := leastPositiveDegree w
  have hi_lt : i < m := by
    have h1 : (i : ℝ) < γ := hlower
    have h2 : γ < (m : ℝ) := hmem.2
    exact_mod_cast (lt_trans h1 h2)
  have hi_γ : (i : ℝ) < γ := hlower
  have hi_w : 0 < w i := by
    change 0 < w (leastPositiveDegree w)
    exact pos_iff_ne_zero.mpr (Nat.sInf_mem (show ∃ k : ℕ, w k ≠ 0 from by
      obtain ⟨k, hk⟩ := hw; exact ⟨k, ne_of_gt hk⟩))
  have hP := tiltP_div_le hb.1 hgt.le hb'.2 hm_le
  have hN := tiltN_div_lt hb.1 hgt hb'.2 hmem.2 hi_lt hi_γ hi_w hm_below
  have hA_b : 0 < ∑' k : ℕ, (w k : ℝ) * b ^ k := by
    have := weightPGF_re_pos w hb.1 hb.2 hw
    rwa [weightPGF_re_eq_tsum] at this
  have hA_b' : 0 < ∑' k : ℕ, (w k : ℝ) * b' ^ k := by
    have := weightPGF_re_pos w hb'.1 hb'ρ hw
    rwa [weightPGF_re_eq_tsum] at this
  have hPNb : tiltP w γ b - tiltN w γ b = 0 := by
    have h := tiltMean_sub_eq_div_PN (γ := γ) hw hb.1 hb.2
    rw [hmean, sub_self] at h
    have h0 : (tiltP w γ b - tiltN w γ b) / (∑' k : ℕ, (w k : ℝ) * b ^ k) = 0 := h.symm
    exact (div_eq_zero_iff.mp h0).resolve_right hA_b.ne'
  have hPb_eq_Nb : tiltP w γ b / b ^ m = tiltN w γ b / b ^ m := by
    have hEq : tiltP w γ b = tiltN w γ b := sub_eq_zero.mp hPNb
    rw [hEq]
  have hgt_div : tiltN w γ b' / b' ^ m < tiltP w γ b' / b' ^ m := by
    calc
      tiltN w γ b' / b' ^ m < tiltN w γ b / b ^ m := hN
      _ = tiltP w γ b / b ^ m := hPb_eq_Nb.symm
      _ ≤ tiltP w γ b' / b' ^ m := hP
  have hPNb' : 0 < tiltP w γ b' - tiltN w γ b' := by
    have h := (div_lt_div_iff₀ (pow_pos hb'.1 m) (pow_pos hb'.1 m)).mp hgt_div
    have hpow := pow_pos hb'.1 m
    nlinarith
  have hEqb' := tiltMean_sub_eq_div_PN (γ := γ) hw hb'.1 hb'ρ
  have hdivpos : 0 < (tiltP w γ b' - tiltN w γ b') /
      (∑' k : ℕ, (w k : ℝ) * b' ^ k) :=
    div_pos hPNb' hA_b'
  have hEqb'' : tiltMean w b' - γ =
      (tiltP w γ b' - tiltN w γ b') / (∑' k : ℕ, (w k : ℝ) * b' ^ k) := by
    simpa [tiltP, tiltN] using hEqb'
  linarith

lemma tiltMean_strictMono {w : ℕ → ℝ≥0} (hspan : WeightSpanOne w) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hlt : x₁ < x₂)
    (hx₂ρ : ENNReal.ofReal x₂ < weightRadius w) :
    tiltMean w x₁ < tiltMean w x₂ := by
  have hx₁ρ : ENNReal.ofReal x₁ < weightRadius w := by
    refine lt_trans ?_ hx₂ρ
    exact (ENNReal.ofReal_lt_ofReal_iff hx₂).mpr hlt
  have hmean : tiltMean w x₁ = tiltMean w x₁ := rfl
  exact tiltMean_gt_of_gt_eq hspan ⟨hx₁, hx₁ρ⟩ hmean ⟨hx₂, hx₂ρ⟩ hlt hx₂ρ

end BiconditionedTreesMaps.BulkLLT

namespace BiconditionedTreesMaps.BulkLLT

lemma exists_interior_mean {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {m : ℝ}
    (hl : (leastPositiveDegree w : ℝ) < m) (hu : ENNReal.ofReal m < upperTiltMean w) :
    ∃ b, InteriorTilt w b ∧ tiltMean w b = m := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp hu
  have hqm : m < tiltMean w q := by
    by_contra! h
    exact hq.not_ge (ENNReal.ofReal_le_ofReal h)
  obtain ⟨r, hqr, hr⟩ := exists_between_lt_weightRadius w q.property.1 q.property.2
  obtain ⟨k, hk⟩ := exists_pos_weight_of_weightSpanOne hs
  obtain ⟨b, hb, hbr, he⟩ := exists_tilt_mean w r ⟨k, hk.ne'⟩ (fun t ht => by
    have htr := (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hr
    exact ⟨summable_weight_pow w ht.1 htr,
      by simpa using summable_weight_pow_mul_pow w 1 ht.1 htr⟩)
    (show (q : ℝ) ∈ Ioo 0 r from ⟨q.property.1, hqr⟩) hl hqm
  exact ⟨b, ⟨hb, (ENNReal.ofReal_le_ofReal hbr.le).trans_lt hr⟩, he⟩

lemma exists_matching_tilts {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {x : ℕ → ℕ} {m : ℝ}
    (hl : (leastPositiveDegree w : ℝ) < m) (hu : ENNReal.ofReal m < upperTiltMean w)
    (hx : Tendsto (endpointRate x) atTop (𝓝 m)) :
    ∃ b, InteriorTilt w b ∧ tiltMean w b = m ∧
      ∃ B : ℕ → ℝ, (∀ n, InteriorTilt w (B n)) ∧ MatchesEndpoint w x B ∧
        Tendsto B atTop (𝓝 b) := by
  classical
  obtain ⟨b, hb, hbm⟩ := exists_interior_mean hs hl hu
  have hrow : ∀ᶠ n in atTop, ∃ t, InteriorTilt w t ∧ tiltMean w t = endpointRate x n := by
    have hc : Tendsto (fun n => ENNReal.ofReal (endpointRate x n)) atTop
        (𝓝 (ENNReal.ofReal m)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
    filter_upwards [hx.eventually (lt_mem_nhds hl), hc.eventually (gt_mem_nhds hu)] with n hln hun
    exact exists_interior_mean hs hln hun
  let B (n : ℕ) := if h : ∃ t, InteriorTilt w t ∧ tiltMean w t = endpointRate x n
    then h.choose else b
  have hB (n : ℕ) : InteriorTilt w (B n) := by
    unfold B
    split
    · rename_i h
      exact h.choose_spec.1
    · exact hb
  have hmatch : MatchesEndpoint w x B := by
    filter_upwards [hrow] with n hn
    exact ⟨hB n, by simpa only [B, dite_eq_left hn] using hn.choose_spec.2⟩
  refine ⟨b, hb, hbm, B, hB, hmatch, Metric.tendsto_nhds.2 ?_⟩
  intro ε hε
  obtain ⟨r, hbr, hr⟩ := exists_between_lt_weightRadius w hb.1 hb.2
  let l := max (b / 2) (b - ε / 2)
  let u := min r (b + ε / 2)
  have hlb : l < b := max_lt (by linarith [hb.1]) (by linarith)
  have hbu : b < u := lt_min hbr (by linarith)
  have hiL : InteriorTilt w l :=
    ⟨(by dsimp [l]; exact lt_of_lt_of_le (half_pos hb.1) (le_max_left _ _)),
      (ENNReal.ofReal_le_ofReal hlb.le).trans_lt hb.2⟩
  have hiU : InteriorTilt w u :=
    ⟨hb.1.trans hbu, (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hr⟩
  have hmL := tiltMean_lt_of_lt_eq hs hb hbm hiL hlb hiL.2
  have hmU := tiltMean_gt_of_gt_eq hs hb hbm hiU hbu hiU.2
  filter_upwards [hmatch, hx.eventually (Ioo_mem_nhds hmL hmU)] with n hn he
  have hL : l < B n := by
    by_contra! h
    rcases h.lt_or_eq with h | h
    · have := tiltMean_strictMono hs hn.1.1 hiL.1 h hiL.2
      rw [hn.2] at this
      exact he.1.not_gt this
    · exact he.1.ne (by rw [← hn.2, h])
  have hU : B n < u := by
    by_contra! h
    rcases h.lt_or_eq with h | h
    · have := tiltMean_strictMono hs hiU.1 hn.1.1 h hn.1.2
      rw [hn.2] at this
      exact he.2.not_gt this
    · exact he.2.ne (by rw [← hn.2, h])
  rw [Real.dist_eq, abs_lt]
  have h₁ := (le_max_right (b / 2) (b - ε / 2)).trans_lt hL
  have h₂ := hU.trans_le (min_le_right r (b + ε / 2))
  constructor <;> linarith

end BiconditionedTreesMaps.BulkLLT

namespace BiconditionedTreesMaps.BulkLLT

private theorem tsum_eq_shift {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    {f : ℕ → A} (i : ℕ) (hz : ∀ k < i, f k = 0) : ∑' k, f k = ∑' k, f (k + i) := by
  symm
  apply Function.Injective.tsum_eq (g := fun k : ℕ => k + i) (by
    intro k l h
    exact Nat.add_right_cancel h)
  intro k hk
  have hi : i ≤ k := by
    by_contra! h
    exact hk (hz k h)
  exact ⟨k - i, Nat.sub_add_cancel hi⟩

private noncomputable def dropSteps (p : PMF ℕ) (i : ℕ) (hz : ∀ k < i, p k = 0) : PMF ℕ :=
  ⟨fun k => p (k + i), by
    have he := (tsum_eq_shift i hz).symm.trans p.tsum_coe
    exact he ▸ ENNReal.summable.hasSum⟩

private theorem map_add_dropSteps (p : PMF ℕ) (i : ℕ) (hz : ∀ k < i, p k = 0) :
    (dropSteps p i hz).map (fun k => k + i) = p := by
  ext k
  rw [PMF.map_apply]
  by_cases hk : i ≤ k
  · rw [tsum_eq_single (k - i)]
    · rw [ite_eq_left (Nat.sub_add_cancel hk).symm]
      change p (k - i + i) = p k
      rw [Nat.sub_add_cancel hk]
    · intro a ha
      rw [ite_eq_right (by omega)]
  · rw [hz k (by omega)]
    trans ∑' _ : ℕ, (0 : ℝ≥0∞)
    · exact tsum_congr fun a => ite_eq_right (by omega)
    · exact tsum_zero

private theorem stepIntegerMeasure_map_add (p q : PMF ℕ) (i : ℕ)
    (hp : q.map (fun k => k + i) = p) :
    (stepIntegerMeasure q).map (fun z => z + (i : ℤ)) = stepIntegerMeasure p := by
  unfold stepIntegerMeasure
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    ← hp, ← PMF.toMeasure_map _ q (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1

private theorem sumMeasureZ_map (p q : PMF ℕ) (i n : ℕ)
    (hp : q.map (fun k => k + i) = p) :
    sumMeasureZ p n = (sumMeasureZ q n).map (fun z => z + (n : ℤ) * i) := by
  have bulkP : IsProbabilityMeasure (stepIntegerMeasure p) := by
    unfold stepIntegerMeasure
    infer_instance
  have bulkQ : IsProbabilityMeasure (stepIntegerMeasure q) := by
    unfold stepIntegerMeasure
    infer_instance
  change intWalk (stepIntegerMeasure p) n = (intWalk (stepIntegerMeasure q) n).map _
  rw [← map_sum_pi_eq_intWalk, ← map_sum_pi_eq_intWalk, ← stepIntegerMeasure_map_add p q i hp,
    ← Measure.pi_map_pi (fun _ : Fin n => (measurable_of_countable _).aemeasurable),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext z
  simp [Finset.sum_add_distrib]

private theorem sumMeasureZ_map_atom (p q : PMF ℕ) (i n : ℕ) (z : ℤ)
    (hp : q.map (fun k => k + i) = p) :
    sumMeasureZ p n {z} = sumMeasureZ q n {z - (n : ℤ) * i} := by
  rw [sumMeasureZ_map p q i n hp, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  congr 1
  ext a
  simp only [mem_preimage, mem_singleton_iff]
  omega

private theorem exp_dropSteps {p : PMF ℕ} {i : ℕ} {hz : ∀ k < i, p k = 0} (t : ℝ)
    (hs : Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (p k).toReal)) :
    Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (dropSteps p i hz k).toReal) := by
  have h := ((summable_nat_add_iff i).2 hs).mul_left (Real.exp (-(t * i)))
  convert h using 1
  funext k
  change _ = Real.exp (-(t * i)) * (Real.exp (t * ((k + i : ℕ) : ℝ)) * (p (k + i)).toReal)
  rw [← mul_assoc, ← Real.exp_add]
  push_cast
  ring_nf
  rfl

private theorem tilt_zero_below (p : PMF ℕ) (i : ℕ) (hz : ∀ k < i, p k = 0)
    (t : ℝ) (hs : Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (p k).toReal)) :
    ∀ k < i, tiltedStepLaw p t hs k = 0 := by
  intro k hk
  by_contra hn
  exact (tiltedStepLaw_ne_zero_iff p t hs k).mp hn (hz k hk)

private theorem tilt_dropSteps (p : PMF ℕ) (i : ℕ) (hz : ∀ k < i, p k = 0) (t : ℝ)
    (hs : Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (p k).toReal)) :
    tiltedStepLaw (dropSteps p i hz) t (exp_dropSteps t hs) =
      dropSteps (tiltedStepLaw p t hs) i (tilt_zero_below p i hz t hs) := by
  let q := dropSteps p i hz
  have hmass : tiltMass p t = Real.exp (t * i) * tiltMass q t := by
    unfold tiltMass
    rw [tsum_eq_shift (f := fun k : ℕ => Real.exp (t * (k : ℝ)) * (p k).toReal) i (fun k hk => by simp [hz k hk]), ← tsum_mul_left]
    apply tsum_congr
    intro k
    change Real.exp (t * ((k + i : ℕ) : ℝ)) * (p (k + i)).toReal =
      Real.exp (t * i) * (Real.exp (t * k) * (p (k + i)).toReal)
    push_cast
    rw [mul_add, Real.exp_add]
    ring
  apply PMF.ext
  intro k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  change (tiltedStepLaw q t (exp_dropSteps t hs) k).toReal =
    (tiltedStepLaw p t hs (k + i)).toReal
  rw [tiltedStepLaw_apply_toReal, tiltedStepLaw_apply_toReal, hmass]
  change Real.exp (t * (k : ℝ)) * (p (k + i)).toReal / tiltMass q t =
    Real.exp (t * ((k + i : ℕ) : ℝ)) * (p (k + i)).toReal /
      (Real.exp (t * i) * tiltMass q t)
  push_cast
  rw [mul_add, Real.exp_add]
  field_simp [(tiltMass_pos_of_pmf q t (exp_dropSteps t hs)).ne', (Real.exp_pos _).ne']

private theorem expNeighborhood_dropSteps {p : PMF ℕ} {i : ℕ} {hz : ∀ k < i, p k = 0}
    {η : ℝ} (he : HasExponentialMomentNeighborhood p η) :
    HasExponentialMomentNeighborhood (dropSteps p i hz) η :=
  ⟨he.1, fun t ht => exp_dropSteps t (he.2 t ht)⟩

private theorem summable_rawMoment (p : PMF ℕ) {η : ℝ}
    (he : HasExponentialMomentNeighborhood p η) (r : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ r * (p k).toReal) := by
  apply ((he.2 η ⟨by linarith [he.1], le_rfl⟩).mul_left
    (polynomialExpFactor r η)).of_nonneg_of_le
  · intro k
    positivity
  · intro k
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (polynomial_mul_exp_le r he.1 k) ENNReal.toReal_nonneg

private theorem integrable_integer_sq (p : PMF ℕ) {η : ℝ}
    (he : HasExponentialMomentNeighborhood p η) :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure p) := by
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  have hs := summable_rawMoment p he 2
  rw [← Measure.sum_smul_dirac p.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  apply integrable_sum_dirac (fun k => PMF.apply_ne_top p k)
  simpa only [Function.comp_def, Int.cast_natCast, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)), mul_comm] using hs

private theorem mean_map_add (p q : PMF ℕ) (i : ℕ) (hp : q.map (fun k => k + i) = p)
    (hpe : ∃ η, HasExponentialMomentNeighborhood p η)
    (hqe : ∃ η, HasExponentialMomentNeighborhood q η) :
    stepMean p = stepMean q + i := by
  have bulkQ : IsProbabilityMeasure (stepIntegerMeasure q) := by
    unfold stepIntegerMeasure
    infer_instance
  have hqi : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure q) := by
    obtain ⟨η, he⟩ := hqe
    exact ((memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).2 (integrable_integer_sq q he)).integrable
      (by norm_num)
  rw [stepMean_eq_randomWalkMean p hpe, stepMean_eq_randomWalkMean q hqe]
  change mean (stepIntegerMeasure p) = mean (stepIntegerMeasure q) + _
  rw [← stepIntegerMeasure_map_add p q i hp]
  unfold mean
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_add, Int.cast_natCast]
  rw [integral_add hqi (integrable_const _)]
  simp

private theorem variance_map_add (p q : PMF ℕ) (i : ℕ) (hp : q.map (fun k => k + i) = p)
    (hpe : ∃ η, HasExponentialMomentNeighborhood p η)
    (hqe : ∃ η, HasExponentialMomentNeighborhood q η) :
    stepVariance p = stepVariance q := by
  rw [stepVariance_eq_randomWalkVariance p hpe, stepVariance_eq_randomWalkVariance q hqe]
  change BGW.Probability.RandomWalk.variance (stepIntegerMeasure p) = BGW.Probability.RandomWalk.variance (stepIntegerMeasure q)
  have he := mean_map_add p q i hp hpe hqe
  rw [stepMean_eq_randomWalkMean p hpe, stepMean_eq_randomWalkMean q hqe] at he
  change mean (stepIntegerMeasure p) = mean (stepIntegerMeasure q) + _ at he
  unfold BGW.Probability.RandomWalk.variance
  rw [he, ← stepIntegerMeasure_map_add p q i hp,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  push_cast
  ring

end BiconditionedTreesMaps.BulkLLT

namespace BiconditionedTreesMaps.BulkLLT

/-- Translate by the least support point to apply the Fourier estimates with an atom at zero.
Translating the atom and the row mean by the same amount preserves the centered error on all of
`ℤ`. -/
private theorem triangular_of_spanOne (p : PMF ℕ) (t : ℕ → ℝ)
    (hspan : HasSpan (stepIntegerMeasure p) 1)
    (he : ∃ η, HasExponentialMomentNeighborhood p η)
    (ht : Tendsto t atTop (𝓝 0))
    (hs : ∀ n, Summable (fun k : ℕ => Real.exp (t n * (k : ℝ)) * (p k).toReal))
    (heRow : ∀ n, ∃ η, HasExponentialMomentNeighborhood (tiltedStepLaw p (t n) (hs n)) η)
    {σ : ℝ} (hσ : 0 < σ) (hv : stepVariance p = σ ^ 2) :
    UniformTriangularGaussianLLT (movingStepLaw p t hs) σ := by
  let i := sInf {k : ℕ | p k ≠ 0}
  have hw : {k : ℕ | p k ≠ 0}.Nonempty := by
    by_contra h
    have hz (k : ℕ) : p k = 0 := by
      by_contra hk
      exact h ⟨k, hk⟩
    simpa [hz] using p.tsum_coe
  have hi : p i ≠ 0 := Nat.sInf_mem hw
  have hz : ∀ k < i, p k = 0 := by
    intro k hk
    by_contra h
    exact hk.not_ge (Nat.sInf_le (show k ∈ {k : ℕ | p k ≠ 0} from h))
  let q := dropSteps p i hz
  have hq0 : q 0 ≠ 0 := by
    change p (0 + i) ≠ 0
    simpa using hi
  have hqspan : HasSpan (stepIntegerMeasure q) 1 := by
    rw [weightSpanOne_iff_hasSpan] at hspan ⊢
    intro d a hd
    apply hspan d (a + i)
    intro k hk
    have hik : i ≤ k := Nat.sInf_le (show k ∈ {k : ℕ | p k ≠ 0} from hk)
    have hqk : q (k - i) ≠ 0 := by
      change p (k - i + i) ≠ 0
      rwa [Nat.sub_add_cancel hik]
    convert hd (k - i) hqk using 1
    rw [Nat.cast_sub hik]
    ring
  have hqe : ∃ η, HasExponentialMomentNeighborhood q η := by
    obtain ⟨η, hη⟩ := he
    exact ⟨η, expNeighborhood_dropSteps hη⟩
  have hqv := (variance_map_add p q i (map_add_dropSteps p i hz) he hqe).symm.trans hv
  have hl : UniformTriangularGaussianLLT (movingStepLaw q t
      (fun n => exp_dropSteps (t n) (hs n))) σ :=
    triangularGaussianLLT_spanOne q t hq0 hqspan hqe ht
    (fun n => exp_dropSteps (t n) (hs n)) hσ hqv
  intro δ T hδ hT ε hε
  filter_upwards [hl hδ hT ε hε] with n hn k hk hkn z
  let pn := tiltedStepLaw p (t n) (hs n)
  let qn := tiltedStepLaw q (t n) (exp_dropSteps (t n) (hs n))
  have hqn : qn = dropSteps pn i (tilt_zero_below p i hz (t n) (hs n)) :=
    tilt_dropSteps p i hz _ _
  have hmap : qn.map (fun k => k + i) = pn := by
    rw [hqn, map_add_dropSteps]
  have hqne : ∃ η, HasExponentialMomentNeighborhood qn η := by
    obtain ⟨η, hη⟩ := heRow n
    exact ⟨η, hqn ▸ expNeighborhood_dropSteps hη⟩
  have hmn := mean_map_add pn qn i hmap (heRow n) hqne
  have ha := hn k hk hkn (z - (k : ℤ) * i)
  unfold triangularLLTError at ha ⊢
  change |Real.sqrt (n : ℝ) * (sumMeasureZ pn k {z}).toReal -
    normalDensity _ (((z : ℝ) - (k : ℝ) * stepMean pn) / Real.sqrt n)| < ε
  rw [sumMeasureZ_map_atom pn qn i k z hmap, hmn]
  have hc : (z : ℝ) - (k : ℝ) * (stepMean qn + i) =
      ((z - (k : ℤ) * i : ℤ) : ℝ) - (k : ℝ) * stepMean qn := by
    push_cast
    ring
  rw [hc]
  exact ha

private theorem logTilt_exponential (p : PMF ℕ) {b : ℝ} (hb : InteriorTilt (stepWeights p) b) :
    Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (p k).toReal) :=
  (summable_exp_log_mul_iff p hb.1).2 (summable_weight_pow _ hb.1 hb.2)

private theorem moving_logTilt (p : PMF ℕ) {b : ℝ} (hb : InteriorTilt (stepWeights p) b)
    (B : ℕ → ℝ) (hB : ∀ n, InteriorTilt (stepWeights p) (B n)) :
    let μ := tiltedStepLaw p (Real.log b) (logTilt_exponential p hb)
    ∃ hs : ∀ n, Summable (fun k : ℕ => Real.exp ((Real.log (B n) - Real.log b) * (k : ℝ)) *
      (μ k).toReal),
      ∀ n, tiltedStepLaw μ (Real.log (B n) - Real.log b) (hs n) =
        tiltedStepLaw p (Real.log (B n)) (logTilt_exponential p (hB n)) := by
  dsimp only
  let μ := tiltedStepLaw p (Real.log b) (logTilt_exponential p hb)
  have he (n : ℕ) : Real.log b + (Real.log (B n) - Real.log b) = Real.log (B n) := by ring
  have hs (n : ℕ) : Summable (fun k : ℕ => Real.exp
      ((Real.log (B n) - Real.log b) * (k : ℝ)) * (μ k).toReal) := by
    convert (logTilt_exponential p (hB n)).div_const (tiltMass p (Real.log b)) using 1
    funext k
    simp only [μ, tiltedStepLaw_apply_toReal]
    rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
    congr 3
    ring
  refine ⟨hs, fun n => ?_⟩
  have hsum : Summable (fun k : ℕ => Real.exp
      ((Real.log b + (Real.log (B n) - Real.log b)) * (k : ℝ)) * (p k).toReal) := by
    rw [he n]
    exact logTilt_exponential p (hB n)
  have heq := tiltedStepLaw_tiltedStepLaw p _ _ (logTilt_exponential p hb) (hs n) hsum
  convert heq using 2
  exact (he n).symm

private theorem weightSpanOne_stepWeights {p : PMF ℕ}
    (hs : HasSpan (stepIntegerMeasure p) 1) : WeightSpanOne (stepWeights p) := by
  intro d a hd
  apply (weightSpanOne_iff_hasSpan p).mp hs d a
  intro k hk
  apply hd k
  exact pos_iff_ne_zero.mpr (by
    rwa [stepWeights, ne_eq, ENNReal.toNNReal_eq_zero_iff, not_or, and_iff_left
      (PMF.apply_ne_top p k)])

private theorem interior_row_limits (p : PMF ℕ) (hspan : HasSpan (stepIntegerMeasure p) 1)
    {b : ℝ} (hb : InteriorTilt (stepWeights p) b)
    {B : ℕ → ℝ} (hB : ∀ n, InteriorTilt (stepWeights p) (B n))
    (hlim : Tendsto B atTop (𝓝 b)) :
    let ν := movingStepLaw p (fun n => Real.log (B n)) (fun n => logTilt_exponential p (hB n))
    0 < tiltedVariance (stepWeights p) b ∧
    UniformTriangularGaussianLLT ν (Real.sqrt (tiltedVariance (stepWeights p) b)) ∧
    (∀ r : ℕ, Tendsto (fun n => stepRawMoment (ν n) r) atTop
      (𝓝 (stepRawMoment (tiltedStepLaw p (Real.log b) (logTilt_exponential p hb)) r))) ∧
    Tendsto (fun n => tiltedVariance (stepWeights p) (B n)) atTop
      (𝓝 (tiltedVariance (stepWeights p) b)) := by
  dsimp only
  let μ := tiltedStepLaw p (Real.log b) (logTilt_exponential p hb)
  let ν := movingStepLaw p (fun n => Real.log (B n)) (fun n => logTilt_exponential p (hB n))
  let t (n : ℕ) := Real.log (B n) - Real.log b
  obtain ⟨η, hη, hexp⟩ := hasExponentialMomentNeighborhood_tiltedStepLaw p hb.1 hb.2
    (logTilt_exponential p hb)
  have hμspan := hasSpan_tiltedStepLaw hspan (Real.log b) (logTilt_exponential p hb)
  have bulkMu : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hv : stepVariance μ = tiltedVariance (stepWeights p) b :=
    stepVariance_tiltedStepLaw p hb.1 (summable_weight_pow _ hb.1 hb.2)
  have hvpos : 0 < tiltedVariance (stepWeights p) b := by
    rw [← hv, stepVariance_eq_randomWalkVariance μ ⟨η, hη, hexp⟩]
    exact variance_pos_of_span_one (integrable_integer_sq μ ⟨hη, hexp⟩) hμspan
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (hlim.log hb.1.ne').sub_const (Real.log b)
  obtain ⟨hs, hr⟩ := moving_logTilt p hb B hB
  have hN (n : ℕ) : movingStepLaw μ t hs n = ν n := hr n
  have hrow (n : ℕ) : ∃ η, HasExponentialMomentNeighborhood (tiltedStepLaw μ (t n) (hs n)) η := by
    change ∃ η, HasExponentialMomentNeighborhood (movingStepLaw μ t hs n) η
    rw [hN]
    exact hasExponentialMomentNeighborhood_tiltedStepLaw p (hB n).1 (hB n).2
      (logTilt_exponential p (hB n))
  have hl : UniformTriangularGaussianLLT (movingStepLaw μ t hs)
      (Real.sqrt (tiltedVariance (stepWeights p) b)) :=
    triangular_of_spanOne μ t hμspan ⟨η, hη, hexp⟩ ht hs hrow
    (Real.sqrt_pos.mpr hvpos) (hv.trans (Real.sq_sqrt hvpos.le).symm)
  have hmoment (r : ℕ) : Tendsto (fun n => stepRawMoment (ν n) r) atTop
      (𝓝 (stepRawMoment μ r)) :=
    (tendsto_stepRawMoment_tilted μ hη hexp t ht hs r).congr (fun n =>
      congrArg (fun q => stepRawMoment q r) (hN n))
  refine ⟨hvpos, ?_, hmoment, ?_⟩
  · rwa [funext hN] at hl
  · rw [← hv]
    have h := (hmoment 2).sub ((hmoment 1).pow 2)
    simp only [stepRawMoment_one, stepRawMoment_two] at h
    exact h.congr (fun n => stepVariance_tiltedStepLaw p (hB n).1
      (summable_weight_pow _ (hB n).1 (hB n).2))

end BiconditionedTreesMaps.BulkLLT

namespace BiconditionedTreesMaps.BulkLLT

private theorem normalDensity_uniform {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ d > 0, ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, |v - w| < d → ∀ x : ℝ,
      |normalDensity v x - normalDensity w x| < ε := by
  have hb : 0 < b := ha.trans_le hab
  let s := Real.sqrt (2 * Real.pi * a)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have ht : Tendsto (fun R : ℝ => Real.exp (-R / (8 * b))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have h : Tendsto (fun R : ℝ => R / (8 * b)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    rw [show (fun R : ℝ => -R / (8 * b)) = (fun R : ℝ => -(R / (8 * b))) by
      funext R
      rw [neg_div]]
    exact tendsto_neg_atTop_atBot.comp h
  obtain ⟨R, hR, htail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 2 * s)))).exists
  let Q := Icc a b ×ˢ Icc (-R) R
  have hcont : ContinuousOn (fun p : ℝ × ℝ => normalDensity p.1 p.2) Q := by
    intro p hp
    have hv : 0 < p.1 := ha.trans_le hp.1.1
    have he := ((continuousAt_snd.pow 2).neg.div
      (continuousAt_const.mul continuousAt_fst) (by positivity : 2 * p.1 ≠ 0)).rexp
    exact (he.div ((continuousAt_const.mul continuousAt_fst).sqrt)
      (by positivity [Real.pi_pos] : Real.sqrt (2 * Real.pi * p.1) ≠ 0)).continuousWithinAt
  obtain ⟨d, hd, hc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨d, hd, fun v hv w hw hdist x => ?_⟩
  by_cases hx : |x| ≤ R
  · apply hc (v, x) ⟨hv, abs_le.mp hx⟩ (w, x) ⟨hw, abs_le.mp hx⟩
    simpa [Prod.dist_eq, Real.dist_eq] using hdist
  · have hsmall (u : ℝ) (hu : u ∈ Icc a b) : |normalDensity u x| < ε / 2 := by
      have hu₀ := ha.trans_le hu.1
      have hs₁ : s ≤ Real.sqrt (2 * Real.pi * u) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu.1 (by positivity [Real.pi_pos]))
      have hx' : R ≤ x ^ 2 := by
        have hx₁ : 1 ≤ |x| := hR.trans (le_of_lt (lt_of_not_ge hx))
        nlinarith [abs_nonneg x, sq_abs x]
      have he : -x ^ 2 / (2 * u) ≤ -R / (8 * b) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hu.2),
          mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hab)]
      rw [normalDensity, abs_of_nonneg (by positivity)]
      apply (div_lt_iff₀ (by positivity)).2
      exact ((Real.exp_le_exp.mpr he).trans_lt htail).trans_le
        (mul_le_mul_of_nonneg_left hs₁ (half_pos hε).le)
    calc
      _ ≤ |normalDensity v x| + |normalDensity w x| := abs_sub _ _
      _ < ε := by linarith [hsmall v hv, hsmall w hw]

private theorem matchedGaussianLLT {ν : ℕ → PMF ℕ} {σ : ℝ} (hσ : 0 < σ)
    (hllt : UniformTriangularGaussianLLT ν σ) {V : ℕ → ℝ}
    (hV : Tendsto V atTop (𝓝 (σ ^ 2))) (x : ℕ → ℕ)
    (hm : ∀ᶠ n : ℕ in atTop, (n : ℝ) * stepMean (ν n) = x n) :
    UniformGaussianLLT ν (fun n => Real.sqrt ((n : ℝ) * V n)) x := by
  intro ε hε
  let a := σ ^ 2 / 2
  let b := σ ^ 2 + 1
  let C := Real.sqrt b
  have ha : 0 < a := half_pos (sq_pos_of_pos hσ)
  have hab : a < b := by dsimp [a, b]; linarith [sq_nonneg σ]
  have hC : 0 < C := Real.sqrt_pos.mpr (ha.trans hab)
  let e := ε / (2 * C)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨d, hd, hu⟩ := normalDensity_uniform ha hab.le he
  have hσab : σ ^ 2 ∈ Ioo a b := by
    constructor <;> dsimp [a, b] <;> linarith [sq_pos_of_pos hσ]
  have hdist : ∀ᶠ n in atTop, |V n - σ ^ 2| < d := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hV d hd
  filter_upwards [hllt (δ := 1) (T := 1) zero_lt_one le_rfl e he, hm,
    hV.eventually (Ioo_mem_nhds hσab.1 hσab.2), hdist, eventually_gt_atTop (0 : ℕ)]
    with n hn hmn hVn hdn hnp z
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnp
  have hpos : 0 < V n := ha.trans hVn.1
  have hs : 0 < Real.sqrt (V n) := Real.sqrt_pos.mpr hpos
  have hS : Real.sqrt (V n) ≤ C := Real.sqrt_le_sqrt hVn.2.le
  let m : ℤ := (x n : ℤ) + z
  let y := (z : ℝ) / Real.sqrt (n : ℝ)
  have ht := hn n (by rw [one_mul]) (by rw [one_mul]) m
  have hcenter : (m : ℝ) - (n : ℝ) * stepMean (ν n) = z := by
    rw [hmn]
    dsimp [m]
    push_cast
    ring
  unfold triangularLLTError at ht
  rw [hcenter, mul_div_cancel_right₀ _ hnR.ne'] at ht
  have hdist' := hu _ ⟨hσab.1.le, hσab.2.le⟩ _ ⟨hVn.1.le, hVn.2.le⟩
    (by simpa only [abs_sub_comm] using hdn) y
  have hdiff : |Real.sqrt (n : ℝ) * (sumMeasureZ (ν n) n {m}).toReal -
      normalDensity (V n) y| < 2 * e := by
    calc
      _ ≤ |Real.sqrt (n : ℝ) * (sumMeasureZ (ν n) n {m}).toReal -
          normalDensity (σ ^ 2) y| + |normalDensity (σ ^ 2) y - normalDensity (V n) y| :=
        abs_sub_le _ _ _
      _ < _ := by linarith
  have hscale : Real.sqrt (V n) * normalDensity (V n) y =
      normalDensity 1 ((z : ℝ) / Real.sqrt ((n : ℝ) * V n)) := by
    have h := normalDensity_mul_sq hs 1 ((z : ℝ) / Real.sqrt ((n : ℝ) * V n))
    rw [mul_one, Real.sq_sqrt hpos.le,
      Real.sqrt_mul hnR.le,
      show Real.sqrt (V n) * ((z : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (V n))) = y by
        dsimp [y]
        field_simp [hs.ne', (Real.sqrt_pos.mpr hnR).ne']] at h
    rw [h, mul_div_cancel₀ _ hs.ne', Real.sqrt_mul hnR.le]
  change |Real.sqrt ((n : ℝ) * V n) * (sumMeasureZ (ν n) n {m}).toReal -
    normalDensity 1 ((z : ℝ) / Real.sqrt ((n : ℝ) * V n))| < ε
  rw [← hscale, show Real.sqrt ((n : ℝ) * V n) =
    Real.sqrt (V n) * Real.sqrt (n : ℝ) by rw [Real.sqrt_mul hnR.le, mul_comm],
    mul_assoc, ← mul_sub, abs_mul, abs_of_pos hs]
  calc
    _ < Real.sqrt (V n) * (2 * e) := mul_lt_mul_of_pos_left hdiff hs
    _ ≤ C * (2 * e) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = ε := by dsimp [e]; field_simp [hC.ne']

end BiconditionedTreesMaps.BulkLLT

namespace BiconditionedTreesMaps

open BulkLLT

/-- Theorem 1.1 (i). The matched interior tilts satisfy the uniform Gaussian local limit. -/
theorem theorem_1_1_i_proof (p : PMF ℕ) (x : ℕ → ℕ) (γ : ℝ)
    (_hspan : HasSpan (stepIntegerMeasure p) 1)
    (_hlower : (leastPositiveDegree (stepWeights p) : ℝ) < γ)
    (_hupper : ENNReal.ofReal γ < upperTiltMean (stepWeights p))
    (_hx : Tendsto (endpointRate x) atTop (𝓝 γ)) :
    ∃ b : ℕ → ℝ, MatchesEndpoint (stepWeights p) x b ∧
      WalkGaussianLLT p x b
        (fun n => Real.sqrt ((n : ℝ) * tiltedVariance (stepWeights p) (b n))) := by
  obtain ⟨b, hb, -, B, hB, hmatch, hlim⟩ :=
    exists_matching_tilts (weightSpanOne_stepWeights _hspan) _hlower _hupper _hx
  obtain ⟨hpos, hllt, -, hvar⟩ := interior_row_limits p _hspan hb hB hlim
  let V (n : ℕ) := tiltedVariance (stepWeights p) (B n)
  let s (n : ℕ) := Real.sqrt ((n : ℝ) * V n)
  let ν := movingStepLaw p (fun n => Real.log (B n)) (fun n => logTilt_exponential p (hB n))
  have hm : ∀ᶠ n : ℕ in atTop, (n : ℝ) * stepMean (ν n) = x n := by
    filter_upwards [hmatch, eventually_gt_atTop (0 : ℕ)] with n hn hnp
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hnp
    change (n : ℝ) * stepMean (tiltedStepLaw p _ _) = x n
    rw [stepMean_tiltedStepLaw p (hB n).1 (summable_weight_pow _ (hB n).1 (hB n).2),
      hn.2, endpointRate, max_eq_left (by omega : 1 ≤ n)]
    field_simp [hnR.ne']
  have hv : Tendsto V atTop (𝓝 (Real.sqrt (tiltedVariance (stepWeights p) b) ^ 2)) := by
    rwa [Real.sq_sqrt hpos.le]
  have hu := matchedGaussianLLT (Real.sqrt_pos.mpr hpos) hllt hv x hm
  have ht := uniformGaussianLLT_untilt p (fun n => Real.log (B n))
    (fun n => logTilt_exponential p (hB n)) s x hu
  refine ⟨B, hmatch, ?_, ?_⟩
  · filter_upwards [hvar.eventually (lt_mem_nhds hpos), eventually_gt_atTop (0 : ℕ)] with n hn hp
    exact Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hp) hn)
  · intro δ hδ
    filter_upwards [ht δ hδ] with n hn k hk
    have he : Real.exp (Real.log (B n) * ((x n : ℝ) + (k : ℝ))) =
        B n ^ ((x n : ℤ) + k) := by
      have hz := Real.expMonoidHom.map_zpow (Multiplicative.ofAdd (Real.log (B n)))
        ((x n : ℤ) + k)
      simpa [zsmul_eq_mul, mul_comm, Int.cast_add, Real.exp_log (hB n).1] using hz
    specialize hn k hk
    rw [he, tiltMass_eq_weightPGF_re p (hB n).1 (summable_weight_pow _ (hB n).1 (hB n).2)] at hn
    simpa only [s, V, normalDensity, mul_one, Measure.real] using hn

end BiconditionedTreesMaps

namespace BiconditionedTreesMaps.BulkLLT

open BGW.Probability

private noncomputable def interiorWeights (w : ℕ → ℝ≥0) (b : ℝ) (hb : 0 < b) : ℕ → ℝ≥0 :=
  WeightedBridge.tilt w 1 ⟨b, hb.le⟩

private theorem interiorWeights_real (w : ℕ → ℝ≥0) (b : ℝ) (hb : 0 < b) (k : ℕ) :
    (interiorWeights w b hb k : ℝ) = (w k : ℝ) * b ^ k := by
  let q : ℝ≥0 := ⟨b, hb.le⟩
  change ((1 * q ^ k * w k : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_pow, one_mul]
  exact mul_comm _ _

private theorem interiorWeights_mass_ne_top {w : ℕ → ℝ≥0} {b : ℝ} (hb : InteriorTilt w b) :
    WeightedBridge.stepTotalMass (interiorWeights w b hb.1) ≠ ⊤ := by
  apply ENNReal.tsum_coe_ne_top_iff_summable.mpr
  apply NNReal.summable_coe.mp
  simpa only [interiorWeights_real] using summable_weight_pow w hb.1 hb.2

private theorem interiorWeights_mass_ne_zero {w : ℕ → ℝ≥0} (hs : WeightSpanOne w)
    {b : ℝ} (hb : InteriorTilt w b) :
    WeightedBridge.stepTotalMass (interiorWeights w b hb.1) ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_pos_weight_of_weightSpanOne hs
  intro h
  have he : interiorWeights w b hb.1 k = 0 :=
    ENNReal.coe_eq_zero.mp (ENNReal.tsum_eq_zero.mp h k)
  have heR : (interiorWeights w b hb.1 k : ℝ) = 0 := by rw [he, NNReal.coe_zero]
  rw [interiorWeights_real] at heR
  exact (mul_pos (NNReal.coe_pos.mpr hk) (pow_pos hb.1 _)).ne' heR

private noncomputable def interiorLaw (w : ℕ → ℝ≥0) (hs : WeightSpanOne w) (b : ℝ)
    (hb : InteriorTilt w b) : PMF ℕ :=
  WeightedBridge.normalizedStepLaw (interiorWeights w b hb.1)
    (interiorWeights_mass_ne_zero hs hb) (interiorWeights_mass_ne_top hb)

private theorem interiorLaw_real {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) (k : ℕ) :
    (interiorLaw w hs b hb k).toReal = (w k : ℝ) * b ^ k / (weightPGF w b).re := by
  rw [interiorLaw, WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div, weightPGF_re_eq_tsum]
  unfold WeightedBridge.stepTotalMass
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top)]
  simp only [ENNReal.coe_toReal, interiorWeights_real]

private theorem interiorLaw_span {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) : HasSpan (stepIntegerMeasure (interiorLaw w hs b hb)) 1 := by
  apply (weightSpanOne_iff_hasSpan _).2
  intro d a hd
  apply hs d a
  intro k hk
  apply hd k
  have hp : 0 < (weightPGF w b).re := weightPGF_re_pos w hb.1 hb.2
    (exists_pos_weight_of_weightSpanOne hs)
  intro h
  have hz := interiorLaw_real hs hb k
  rw [h, ENNReal.toReal_zero] at hz
  exact (div_pos (mul_pos (NNReal.coe_pos.mpr hk) (pow_pos hb.1 _)) hp).ne' hz.symm

private theorem interiorLaw_rawMoment {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) (r : ℕ) :
    stepRawMoment (interiorLaw w hs b hb) r =
      (∑' k : ℕ, (k : ℝ) ^ r * (w k : ℝ) * b ^ k) / (weightPGF w b).re := by
  unfold stepRawMoment
  simp_rw [interiorLaw_real hs hb, ← mul_div_assoc]
  rw [tsum_div_const]
  exact congrArg (fun x : ℝ => x / (weightPGF w b).re) (tsum_congr fun k => by ring)

private theorem interiorLaw_mean {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) :
    stepMean (interiorLaw w hs b hb) = tiltMean w b := by
  rw [← stepRawMoment_one, interiorLaw_rawMoment hs hb 1, tiltMean, weightPGF_re_eq_tsum]
  simp only [pow_one]

private theorem interiorLaw_exp_apply {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) (t : ℝ) (k : ℕ) :
    Real.exp (t * (k : ℝ)) * (interiorLaw w hs b hb k).toReal =
      (w k : ℝ) * (b * Real.exp t) ^ k / (weightPGF w b).re := by
  rw [interiorLaw_real hs hb, mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]
  ring

private theorem interiorLaw_exp {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) :
    ∃ η, HasExponentialMomentNeighborhood (interiorLaw w hs b hb) η := by
  obtain ⟨r, hr, hrρ⟩ := exists_between_lt_weightRadius w hb.1 hb.2
  let η := Real.log (r / b)
  have hη : 0 < η := Real.log_pos (by rwa [lt_div_iff₀ hb.1, one_mul])
  refine ⟨η, hη, fun t ht => ?_⟩
  have hle : b * Real.exp t ≤ r := by
    have hex := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hb.1.le
    rwa [Real.exp_log (div_pos (hb.1.trans hr) hb.1), mul_div_cancel₀ _ hb.1.ne'] at hex
  simp_rw [interiorLaw_exp_apply hs hb]
  exact (summable_weight_pow w (mul_pos hb.1 (Real.exp_pos _))
    ((ENNReal.ofReal_le_ofReal hle).trans_lt hrρ)).div_const _

private theorem interiorLaw_tilt {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b B : ℝ}
    (hb : InteriorTilt w b) (hB : InteriorTilt w B) :
    let t := Real.log B - Real.log b
    ∃ ht : Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (interiorLaw w hs b hb k).toReal),
      tiltedStepLaw (interiorLaw w hs b hb) t ht = interiorLaw w hs B hB := by
  dsimp only
  let t := Real.log B - Real.log b
  have htB : b * Real.exp t = B := by
    dsimp [t]
    rw [Real.exp_sub, Real.exp_log hB.1, Real.exp_log hb.1, mul_div_cancel₀ _ hb.1.ne']
  have he (k : ℕ) : Real.exp (t * (k : ℝ)) * (interiorLaw w hs b hb k).toReal =
      (w k : ℝ) * B ^ k / (weightPGF w b).re := by
    rw [interiorLaw_exp_apply hs hb, htB]
  have hsum : Summable
      (fun k : ℕ => Real.exp (t * (k : ℝ)) * (interiorLaw w hs b hb k).toReal) := by
    simp_rw [he]
    exact (summable_weight_pow w hB.1 hB.2).div_const _
  refine ⟨hsum, ?_⟩
  apply PMF.ext
  intro k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [tiltedStepLaw_apply_toReal, interiorLaw_real hs hB, he]
  have hmass : tiltMass (interiorLaw w hs b hb) t =
      (weightPGF w B).re / (weightPGF w b).re := by
    unfold tiltMass
    simp_rw [he]
    rw [tsum_div_const, weightPGF_re_eq_tsum w B]
  rw [hmass, div_div_div_cancel_right₀]
  exact (weightPGF_re_pos w hb.1 hb.2 (exists_pos_weight_of_weightSpanOne hs)).ne'

end BiconditionedTreesMaps.BulkLLT

namespace BiconditionedTreesMaps.BulkLLT

open BGW.Probability
open scoped ProbabilityTheory

private noncomputable abbrev iidBlock (ν : PMF ℕ) (k : ℕ) : Measure (Fin k → ℕ) :=
  Measure.pi fun _ => ν.toMeasure

private theorem iidSquare_tail (ν : PMF ℕ)
    (hν : Integrable (fun j : ℕ => (j : ℝ) ^ 4) ν.toMeasure)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    iidBlock ν k {u | r < |squaredIncrementSum u - k * stepRawMoment ν 2|} ≤
      ENNReal.ofReal ((k : ℝ) * stepRawMoment ν 4 / r ^ 2) := by
  let f (j : ℕ) : ℝ := (j : ℝ) ^ 2
  have hf₄ : Integrable (fun j => (f j) ^ 2) ν.toMeasure := by
    simpa only [f, ← pow_mul] using hν
  have hf : MemLp f 2 ν.toMeasure :=
    (memLp_two_iff_integrable_sq (measurable_of_countable f).aestronglyMeasurable).2 hf₄
  have hcoord (i : Fin k) : MemLp (fun u : Fin k → ℕ => f (u i)) 2 (iidBlock ν k) :=
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have heq : squaredIncrementSum (n := k) = ∑ i : Fin k, fun u : Fin k → ℕ => f (u i) := by
    funext u
    simp [squaredIncrementSum, f, Finset.sum_apply]
  have hs : MemLp (squaredIncrementSum (n := k)) 2 (iidBlock ν k) := by
    have hsum : squaredIncrementSum (n := k) = fun u => ∑ i : Fin k, f (u i) := by
      rw [heq]
      funext u
      rw [Finset.sum_apply]
    rw [hsum]
    exact memLp_finsetSum Finset.univ (fun i _ => hcoord i)
  have h₂ : (∫ j, f j ∂ν.toMeasure) = stepRawMoment ν 2 := by
    rw [PMF.integral_eq_tsum _ _ (hf.integrable (by norm_num))]
    simp only [stepRawMoment, f, smul_eq_mul, mul_comm]
  have h₄ : (∫ j, (f j) ^ 2 ∂ν.toMeasure) = stepRawMoment ν 4 := by
    rw [PMF.integral_eq_tsum _ _ hf₄]
    simp only [stepRawMoment, f, ← pow_mul, smul_eq_mul, mul_comm]

  have hmean : (∫ u, squaredIncrementSum u ∂iidBlock ν k) = k * stepRawMoment ν 2 := by
    rw [heq]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    have hi (i : Fin k) : (∫ u, f (u i) ∂iidBlock ν k) = stepRawMoment ν 2 :=
      calc
        _ = ∫ j, f j ∂((iidBlock ν k).map (fun u => u i)) :=
          (integral_map (measurable_of_countable (fun u : Fin k → ℕ => u i)).aemeasurable
            (measurable_of_countable f).aestronglyMeasurable).symm
        _ = _ := by
          rw [(measurePreserving_eval (fun _ : Fin k => ν.toMeasure) i).map_eq, h₂]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv : ProbabilityTheory.variance (squaredIncrementSum (n := k)) (iidBlock ν k) ≤
      k * stepRawMoment ν 4 := by
    rw [heq, variance_sum_pi (X := fun _ : Fin k => f) (fun _ => hf)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (h₄ ▸ variance_le_expectation_sq hf.aestronglyMeasurable) (Nat.cast_nonneg _)
  have hC := meas_ge_le_variance_div_sq hs hr
  rw [hmean] at hC
  exact (measure_mono (fun _ hu => (show r < _ from hu).le)).trans
    (hC.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _))))

private theorem iidBlock_sumEvent (ν : PMF ℕ) (n m : ℕ) :
    iidBlock ν n (WeightedBridge.sumEvent n m) = sumMeasureZ ν n {(m : ℤ)} := by
  have hp : IsProbabilityMeasure (stepIntegerMeasure ν) := by unfold stepIntegerMeasure; infer_instance
  change _ = intWalk (stepIntegerMeasure ν) n {(m : ℤ)}
  rw [← map_sum_pi_eq_intWalk]
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ)) (iidBlock ν n) =
      Measure.pi (fun _ : Fin n => stepIntegerMeasure ν) :=
    Measure.pi_map_pi (fun _ => (measurable_of_countable _).aemeasurable)
  rw [← hpi, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext u
  simp only [WeightedBridge.sumEvent, mem_ofPred_eq, mem_preimage, Function.comp_apply,
    mem_singleton_iff, ← Nat.cast_sum, Nat.cast_inj]

private theorem integrable_interiorLaw_pow {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) (r : ℕ) :
    Integrable (fun k : ℕ => (k : ℝ) ^ r) (interiorLaw w hs b hb).toMeasure := by
  let p := interiorLaw w hs b hb
  obtain ⟨η, hη⟩ := interiorLaw_exp hs hb
  have hm := summable_rawMoment p hη r
  change Integrable _ p.toMeasure
  rw [← Measure.sum_smul_dirac p.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  apply integrable_sum_dirac (fun k => PMF.apply_ne_top p k)
  simpa only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)),
    mul_comm] using hm

/-- Conditioning on the endpoint increases the probability of a row event by at most the
reciprocal endpoint probability. -/
private theorem bridge_error_le (w : ℕ → ℝ≥0) (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) (n m : ℕ) (h : 0 < WeightedBridge.normalizer w n m)
    (E : Set (Fin n → ℕ)) :
    (WeightedBridge.law w n m h).toOuterMeasure {a | a.val ∈ E} ≤
      iidBlock (interiorLaw w hs b hb) n E /
        sumMeasureZ (interiorLaw w hs b hb) n {(m : ℤ)} := by
  classical
  let bulkBridgeSpace : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
  have hE : MeasurableSet E := Set.to_countable E |>.measurableSet
  have hv := WeightedBridge.map_val_law_toMeasure_eq_conditionedIidMeasure_tilt w
    (a := 1) (b := ⟨b, hb.1.le⟩) zero_lt_one hb.1
    (interiorWeights_mass_ne_zero hs hb) (interiorWeights_mass_ne_top hb) n m h
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
    show {a : WeightedBridge.Bridge n m | a.val ∈ E} =
      (fun a : WeightedBridge.Bridge n m => a.val) ⁻¹' E from rfl,
    ← PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) hE, hv]
  change ((iidBlock (interiorLaw w hs b hb) n)[|WeightedBridge.sumEvent n m]) E ≤ _
  rw [cond_apply' hE, ← iidBlock_sumEvent, div_eq_mul_inv, mul_comm]
  gcongr
  exact inter_subset_right

end BiconditionedTreesMaps.BulkLLT

namespace BiconditionedTreesMaps

open BGW.Probability BulkLLT

/-- Proposition A.1. The square sum per step converges to the raw second moment of
the limiting interior tilt. -/
theorem proposition_A_1_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (γ : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hlower : (leastPositiveDegree w : ℝ) < γ)
    (_hupper : ENNReal.ofReal γ < upperTiltMean w)
    (_hx : Tendsto (endpointRate x) atTop (𝓝 γ)) :
    ∃ b : ℝ, InteriorTilt w b ∧ tiltMean w b = γ ∧
      BridgeSquareLimit w x h (fun n => n) (tiltedRawSecond w b) := by
  classical
  obtain ⟨b, hb, hbm, B, hB, hmatch, hlim⟩ := exists_matching_tilts _hspan _hlower _hupper _hx
  let μ := interiorLaw w _hspan b hb
  let ν (n : ℕ) := interiorLaw w _hspan (B n) (hB n)
  let t (n : ℕ) := Real.log (B n) - Real.log b
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (hlim.log hb.1.ne').sub_const (Real.log b)
  have he (n : ℕ) := interiorLaw_tilt _hspan hb (hB n)
  choose hsum htilt using he
  have hN (n : ℕ) : movingStepLaw μ t hsum n = ν n := htilt n
  obtain ⟨η, hη⟩ := interiorLaw_exp _hspan hb
  have hspan := interiorLaw_span _hspan hb
  have bulkMu : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have hvar : 0 < stepVariance μ := by
    rw [stepVariance_eq_randomWalkVariance μ ⟨η, hη⟩]
    exact variance_pos_of_span_one (integrable_integer_sq μ hη) hspan
  let σ := Real.sqrt (stepVariance μ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvar
  have heRow (n : ℕ) : ∃ η, HasExponentialMomentNeighborhood (tiltedStepLaw μ (t n) (hsum n)) η := by
    change ∃ η, HasExponentialMomentNeighborhood (movingStepLaw μ t hsum n) η
    rw [hN]
    exact interiorLaw_exp _hspan (hB n)
  have hllt : UniformTriangularGaussianLLT (movingStepLaw μ t hsum) σ :=
    triangular_of_spanOne μ t hspan ⟨η, hη⟩ ht hsum heRow hσ (Real.sq_sqrt hvar.le).symm
  have hLLT : UniformTriangularGaussianLLT ν σ := by
    rw [← funext hN]
    exact hllt
  have hmoment (r : ℕ) :
      Tendsto (fun n => stepRawMoment (ν n) r) atTop (𝓝 (stepRawMoment μ r)) :=
    (tendsto_stepRawMoment_tilted μ hη.1 hη.2 t ht hsum r).congr
      (fun n => congrArg (fun p => stepRawMoment p r) (hN n))
  have hmass := tendsto_sqrt_mul_sumMeasureZ hσ hLLT (c := 1) (w := 0) (by norm_num)
    (k := id) (z := fun n => x n) ?_ ?_
  · rw [mul_one] at hmass
    let c := normalDensity (σ ^ 2) 0 / 2
    have hc : 0 < c := by dsimp [c, normalDensity]; positivity
    have hd : ∀ᶠ n : ℕ in atTop,
        c < Real.sqrt (n : ℝ) * (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal := by
      exact hmass.eventually (lt_mem_nhds (by dsimp [c] at *; linarith))
    refine ⟨b, hb, hbm, ?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact_mod_cast hn
    · intro δ hδ
      let C := stepRawMoment μ 4 + 1
      have hC : 0 < C := by
        have hμ : 0 ≤ stepRawMoment μ 4 := tsum_nonneg fun k => by positivity
        dsimp [C]
        linarith
      let r := δ / 2
      have hr : 0 < r := half_pos hδ
      have hraw : stepRawMoment μ 2 = tiltedRawSecond w b := interiorLaw_rawMoment _hspan hb 2
      -- The iid error is of order `1/n` and the endpoint atom is of order `1/√n`.
      let K := C / (c * r ^ 2)
      have hK : 0 < K := by dsimp [K]; positivity
      have hscale : Tendsto (fun n : ℕ => K * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul K
      have hfinite (n : ℕ) : (WeightedBridge.law w n (x n) (h n)).toOuterMeasure
          {a | δ < |bridgeSquares a / positiveRowScale (n : ℝ) - tiltedRawSecond w b|} ≠ ⊤ := by
        let bulkBridgeSpace : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
        exact ne_top_of_le_ne_top (measure_ne_top _ _)
          ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure_apply_le_toMeasure_apply _)
      rw [← ENNReal.tendsto_toReal_zero_iff hfinite]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale
      · exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg
      · filter_upwards [hd, (hmoment 4).eventually (gt_mem_nhds (show stepRawMoment μ 4 < C by
          dsimp [C]; linarith)), (Metric.tendsto_nhds.mp (hmoment 2) r hr),
          eventually_gt_atTop (0 : ℕ)] with n hdn h4 h2 hn
        have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
        have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
        have h2' : |stepRawMoment (ν n) 2 - tiltedRawSecond w b| < r := by
          simpa only [Real.dist_eq, hraw] using h2
        let E := {a : Fin n → ℕ | r * (n : ℝ) <
          |squaredIncrementSum a - (n : ℝ) * stepRawMoment (ν n) 2|}
        have hsub : {a : WeightedBridge.Bridge n (x n) |
            δ < |bridgeSquares a / positiveRowScale (n : ℝ) - tiltedRawSecond w b|} ⊆
            {a | a.val ∈ E} := by
          intro a ha
          change δ < |bridgeSquares a / positiveRowScale (n : ℝ) - tiltedRawSecond w b| at ha
          rw [positiveRowScale, ite_eq_left hnR] at ha
          have hδu := ha.trans_le (abs_sub_le (bridgeSquares a / (n : ℝ))
            (stepRawMoment (ν n) 2) (tiltedRawSecond w b))
          have hr' : r < |bridgeSquares a / (n : ℝ) - stepRawMoment (ν n) 2| := by
            dsimp [r] at *
            linarith
          change r * (n : ℝ) < |squaredIncrementSum a.val - (n : ℝ) * stepRawMoment (ν n) 2|
          rw [show squaredIncrementSum a.val - (n : ℝ) * stepRawMoment (ν n) 2 =
            (bridgeSquares a / (n : ℝ) - stepRawMoment (ν n) 2) * (n : ℝ) by
              change bridgeSquares a - _ = _
              field_simp [hnR.ne'], abs_mul, abs_of_pos hnR]
          exact mul_lt_mul_of_pos_right hr' hnR
        let A := sumMeasureZ (ν n) n {(x n : ℤ)}
        have hA : 0 < A.toReal := by
          change c < Real.sqrt (n : ℝ) * A.toReal at hdn
          exact (mul_pos_iff_of_pos_left hsqrt).mp (hc.trans hdn)
        have he := ((WeightedBridge.law w n (x n) (h n)).toOuterMeasure.mono hsub).trans
          (bridge_error_le w _hspan (hB n) n (x n) (h n) E)
        have htail := iidSquare_tail (ν n) (integrable_interiorLaw_pow _hspan (hB n) 4)
          n (mul_pos hr hnR)
        change iidBlock (ν n) n E ≤ _ at htail
        have hle := he.trans (ENNReal.div_le_div_right htail A)
        have htop : ENNReal.ofReal ((n : ℝ) * stepRawMoment (ν n) 4 / (r * (n : ℝ)) ^ 2) / A ≠ ⊤ :=
          ENNReal.div_ne_top ENNReal.ofReal_ne_top ((ENNReal.toReal_pos_iff.mp hA).1.ne')
        have hreal := (ENNReal.toReal_le_toReal (hfinite n) htop).2 hle
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by
          apply div_nonneg
          exacts [mul_nonneg hnR.le (tsum_nonneg fun k => by positivity), sq_nonneg _])] at hreal
        apply hreal.trans
        have hdA : c / Real.sqrt (n : ℝ) ≤ A.toReal := by
          rw [div_le_iff₀ hsqrt, mul_comm]
          exact hdn.le
        calc
          _ ≤ ((n : ℝ) * C / (r * (n : ℝ)) ^ 2) / (c / Real.sqrt (n : ℝ)) := by
            gcongr
          _ = K * (Real.sqrt (n : ℝ))⁻¹ := by
            dsimp [K]
            field_simp [hc.ne', hr.ne', hnR.ne', hsqrt.ne']
            nlinarith [Real.sq_sqrt hnR.le]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [hmatch, eventually_gt_atTop (0 : ℕ)] with n hm hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [show stepMean (ν n) = endpointRate x n from (interiorLaw_mean _hspan (hB n)).trans hm.2,
      endpointRate, max_eq_left (by omega : 1 ≤ n)]
    simp only [id_eq, Int.cast_natCast, mul_div_cancel₀ _ hnR, sub_self, zero_div]

end BiconditionedTreesMaps
