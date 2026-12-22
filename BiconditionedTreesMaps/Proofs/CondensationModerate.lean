module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
public import BGW.Probability.OneLargeJump.LocalBigJump
import BiconditionedTreesMaps.Proofs.CondensationTilt
import BiconditionedTreesMaps.Proofs.CondensationWindows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Small-maximum estimate above the finite-variance threshold

The tilt depends on the endpoint. Its quadratic term is controlled at the
smallest eligible endpoint, where the strict margin in the threshold is used.
-/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.OneLargeJump BGW.Probability.RandomWalk
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.Condensation

noncomputable section

/-- The lower endpoint for the finite-variance local big-jump estimate. -/
def lowerEndpoint (c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (c * n * Real.log n)

private def tiltExponent (c B q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  B * Real.log n + q * Real.log (x / lowerEndpoint c n)

theorem eventually_lowerEndpoint_ge_sqrt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) ≤ lowerEndpoint c n := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / c)]
    with n hn
  apply Real.sqrt_le_sqrt
  change 1 / c ≤ Real.log (n : ℝ) at hn
  have h := (div_le_iff₀ hc).mp hn
  nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

theorem lowerEndpoint_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (lowerEndpoint c) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_lowerEndpoint_ge_sqrt hc)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private theorem log_div_pow_tendsto_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ d) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

/-- Control the quadratic cost of the tilt at every endpoint above the threshold. -/
private theorem tilt_exponent_bounds {c B q : ℝ} (hc : 0 < c) (hB : 0 < B) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, lowerEndpoint c n ≤ x → x ≤ n →
      let R := tiltExponent c B q n x
      0 ≤ R ∧ R ≤ (B + q) * Real.log n ∧
        (n : ℝ) * R ≤ (B / c) * x ^ 2 := by
  have hBlog : Tendsto (fun n : ℕ => B * Real.log (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hB
  filter_upwards [eventually_lowerEndpoint_ge_sqrt hc, eventually_ge_atTop (2 : ℕ),
    hBlog.eventually_ge_atTop (q / 2)] with n hb hn hBlarge
  intro x hx hxn
  let b := lowerEndpoint c n
  let R := tiltExponent c B q n x
  let u := x / b
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos hnR
  have hb₁ : 1 ≤ b := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith) |>.trans hb
  have hbp : 0 < b := zero_lt_one.trans_le hb₁
  have hxp : 0 < x := hbp.trans_le hx
  have hu : 1 ≤ u := (le_div_iff₀ hbp).mpr (by simpa using hx)
  have hup : 0 < u := zero_lt_one.trans_le hu
  have hun : u ≤ n := (div_le_iff₀ hbp).mpr
    (hxn.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb₁ (Nat.cast_nonneg n)))
  change 0 ≤ R ∧ R ≤ (B + q) * Real.log n ∧ (n : ℝ) * R ≤ B / c * x ^ 2
  refine ⟨add_nonneg (mul_nonneg hB.le hlog.le) (mul_nonneg hq.le (Real.log_nonneg hu)), ?_, ?_⟩
  · have hl := Real.log_le_log hup hun
    dsimp [R, tiltExponent]
    linarith only [mul_le_mul_of_nonneg_left hl hq.le]
  · have hlogu : Real.log u ≤ (u ^ 2 - 1) / 2 := by
      have hh := Real.log_le_sub_one_of_pos (sq_pos_of_pos hup)
      rw [Real.log_pow] at hh
      push_cast at hh
      linarith
    have hu₂ : 0 ≤ u ^ 2 - 1 := by nlinarith
    have hR : R ≤ (B * Real.log n) * u ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_left hlogu hq.le
      have h₂ := mul_le_mul_of_nonneg_right hBlarge hu₂
      dsimp [R, tiltExponent]
      change B * Real.log n + q * Real.log u ≤ _
      linarith only [h₁, h₂]
    have hb₂ : b ^ 2 = c * n * Real.log n :=
      Real.sq_sqrt (by positivity)
    calc
      _ ≤ (n : ℝ) * ((B * Real.log n) * u ^ 2) :=
        mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
      _ = _ := by
        dsimp [u]
        rw [div_pow, hb₂]
        field_simp [hc.ne', hlog.ne', (zero_lt_one.trans hnR).ne']

private theorem tilt_exponential_factor {c B q : ℝ} (hc : 0 < c)
    (hB : (q - 3) / 2 < B) :
    Tendsto (fun n : ℕ =>
      (lowerEndpoint c n) ^ q / (n : ℝ) ^ (B + 3 / 2)) atTop (𝓝 0) := by
  let d := B + 3 / 2 - q / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hlim := ((isLittleO_log_rpow_rpow_atTop (q / 2) hd).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (c ^ (q / 2))
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 := zero_lt_one.trans hnR
  have hlog := Real.log_pos hnR
  simp only [Function.comp_apply, lowerEndpoint]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ c * n * Real.log n),
    Real.mul_rpow (by positivity : 0 ≤ c * n) hlog.le,
    Real.mul_rpow hc.le hn0.le, show 1 / 2 * q = q / 2 by ring]
  rw [show B + 3 / 2 = q / 2 + d by dsimp [d]; ring, Real.rpow_add hn0]
  have h₁ := (Real.rpow_pos_of_pos hn0 (q / 2)).ne'
  have h₂ := (Real.rpow_pos_of_pos hn0 d).ne'
  field_simp

private theorem small_max_window_eq_int (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) (m x b : ℝ) :
    (Measure.pi fun _ : Fin n => ν.map (fun k : ℤ => (k : ℝ) + (-m))).real
        {y | (∑ i, y i) ∈ Ioc x (x + 1) ∧ ∀ i, y i ≤ b} =
      (Measure.pi fun _ : Fin n => ν).real
        {z : Fin n → ℤ | (∑ i, z i) = (⌊x + n * m⌋ + 1 : ℤ) ∧ ∀ i, (z i : ℝ) - m ≤ b} := by
  rw [← Measure.pi_map_pi (μ := fun _ : Fin n => ν)
    (f := fun _ : Fin n => fun k : ℤ => (k : ℝ) + (-m))
    (fun _ => (measurable_of_countable _).aemeasurable)]
  have hs : MeasurableSet {y : Fin n → ℝ | (∑ i, y i) ∈ Ioc x (x + 1) ∧ ∀ i, y i ≤ b} :=
    (measurableSet_Ioc.preimage (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)).inter
      ((MeasurableSet.iInter fun i : Fin n =>
        measurableSet_le (measurable_pi_apply i) (measurable_const (a := b))).congr
        (by ext y; simp only [Set.mem_iInter]; rfl))
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) hs, measureReal_def]
  congr 2
  ext z
  change ((∑ i, ((z i : ℝ) + (-m))) ∈ Ioc x (x + 1) ∧ ∀ i, (z i : ℝ) + (-m) ≤ b) ↔ _
  simp only [← sub_eq_add_neg, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Int.cast_sum, Set.mem_ofPred_eq, Set.mem_Ioc]
  let k := ∑ i, z i
  suffices hh : (x < (k : ℝ) - n * m ∧ (k : ℝ) - n * m ≤ x + 1) ↔
      k = ⌊x + n * m⌋ + 1 by exact and_congr hh Iff.rfl
  constructor
  · rintro ⟨hl, hu⟩
    have hf : ⌊x + n * m⌋ = k - 1 := Int.floor_eq_iff.mpr (by
      push_cast
      constructor <;> linarith)
    omega
  · intro hk
    have hlo := Int.lt_floor_add_one (x + n * m)
    have hhi := Int.floor_le (x + n * m)
    rw [hk]
    push_cast
    constructor <;> linarith


private theorem sq_centered_integrable (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (h₁ : Integrable (fun k : ℤ => (k : ℝ)) ν)
    (h₂ : Integrable (fun k : ℤ => (k : ℝ) ^ 2) ν) :
    Integrable (fun k : ℤ => ((k : ℝ) - mean ν) ^ 2) ν := by
  convert (h₂.sub (h₁.const_mul (2 * mean ν))).add
    (integrable_const ((mean ν) ^ 2)) using 1
  funext k
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem adjacent_pos {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hν : IsLocalRegVaryStepLaw ν θ L) :
    ∃ j : ℤ, 0 < ν.real {j} ∧ 0 < ν.real {j + 1} := by
  have hh : ∀ᶠ k : ℕ in atTop, 0 < ν.real {(k : ℤ)} := by
    filter_upwards [hν.local_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop (0 : ℕ)] with k hk hn
    exact (div_pos_iff_of_pos_right (div_pos (hν.pos k (Nat.cast_pos.mpr hn))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _))).mp hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  exact ⟨(N : ℤ), hN N le_rfl, by simpa using hN (N + 1) (Nat.le_succ _)⟩

private theorem exp_tilt_tail_error {B q s p δ : ℝ}
    (hpow : 2 * δ * (B + q) < s * p - 1) (hδ : 0 < δ) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, R ≤ (B + q) * Real.log n →
      (n : ℝ) * (Real.exp (2 * δ * R) * (D / ((n : ℝ) ^ s) ^ p)) ≤ 1 := by
  let d : ℝ := s * p - 1 - 2 * δ * (B + q)
  have hd : 0 < d := by dsimp [d]; linarith
  have hlim := ((tendsto_rpow_neg_atTop hd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul D
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const zero_lt_one, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  intro R hR
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hexp : Real.exp (2 * δ * R) ≤ (n : ℝ) ^ (2 * δ * (B + q)) := by
    rw [Real.rpow_def_of_pos hnp]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (2 * δ) * ((B + q) * Real.log n) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (n : ℝ) * ((n : ℝ) ^ (2 * δ * (B + q)) * (D / ((n : ℝ) ^ s) ^ p)) := by gcongr
    _ = D * (n : ℝ) ^ (-d) := by
      rw [← Real.rpow_mul hnp.le]
      calc
        _ = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 * δ * (B + q)) / (n : ℝ) ^ (s * p)) * D := by
          rw [Real.rpow_one]
          ring
        _ = _ := by
          rw [← Real.rpow_add hnp, ← Real.rpow_sub hnp, mul_comm D]
          congr 2
          dsimp [d]
          ring
    _ ≤ 1 := hn

/-- Above the corrected logarithmic threshold, the contribution of rows whose
maximum is at most a fixed small fraction of the endpoint is negligible. -/
theorem finiteVariance_small_max_window (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ : ℝ} {L : ℝ → ℝ} (hν : IsLocalRegVaryStepLaw ν θ L) (hθ : 2 < θ)
    (hm : 0 ≤ mean ν) (hvar : 0 < variance ν)
    (h₂ : Integrable (fun k : ℤ => (k : ℝ) ^ 2) ν)
    {c : ℝ} (hc : (θ - 2) * variance ν < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, lowerEndpoint c n ≤ x → x ≤ n →
        (Measure.pi fun _ : Fin n => ν.map (fun k : ℤ => (k : ℝ) + (-mean ν))).real
          {y | (∑ i, y i) ∈ Ioc x (x + 1) ∧ ∀ i, y i ≤ δ * x} ≤
            ε * ((n : ℝ) * (ν.map (fun k : ℤ => (k : ℝ) + (-mean ν))).real (Ioc x (x + 1))) := by
  let m := mean ν
  let σ₂ := variance ν
  have hc0 : 0 < c := (mul_pos (sub_pos.mpr hθ) hvar).trans hc
  obtain ⟨B, hBl, hBu⟩ := exists_between (show (θ - 2) / 2 < c / (2 * σ₂) by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * σ₂)).mpr
    convert hc using 1
    ring)
  have hB : 0 < B := (by linarith : 0 < (θ - 2) / 2).trans hBl
  obtain ⟨q, hq, hqB⟩ := exists_between (show 1 + θ < 2 * B + 3 by linarith)
  have hq0 : 0 < q := by linarith
  obtain ⟨η, hη, hηu⟩ := exists_between (show (0 : ℝ) < c / (4 * σ₂ * B) - 1 / 2 by
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * σ₂)).mp hBu
    linarith only [hh])
  have hcoef : 4 * (1 / 2 + η) * σ₂ * B ≤ c := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * σ₂ * B)).mp
      (show 1 / 2 + η < c / (4 * σ₂ * B) by linarith)
    linarith only [hh]
  obtain ⟨p, hp, hpθ⟩ := exists_between hθ
  obtain ⟨s, hslo, hs⟩ := exists_between (show 1 / p < 1 / 2 by
    apply (div_lt_iff₀ (by linarith : 0 < p)).mpr
    linarith)
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := (by positivity : 0 < 1 / p).trans hslo
  have hsp : 1 < s * p := (div_lt_iff₀ hp0).mp hslo
  obtain ⟨δ, hδ, hδu⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (div_pos (sub_pos.mpr hsp) (by positivity : 0 < 2 * (B + q))))
  have hδhalf := (hδu.trans_le (min_le_left _ _)).le
  have hδpow : 2 * δ * (B + q) < s * p - 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (B + q))).mp
      (hδu.trans_le (min_le_right _ _))
    linarith only [h]
  refine ⟨δ, hδ, hδhalf, ?_⟩
  -- Below this cutoff the tilt has a sharp quadratic bound. Above it the moment controls the mass.
  let H : ℕ → ℝ := fun n => (n : ℝ) ^ s
  let g : ℕ → ℝ := fun n => 2 * (B + q) * (Real.log n / (n : ℝ) ^ (1 / 2 - s))
  let D := ∫ k : ℤ, (max (k : ℝ) 0) ^ p ∂ν
  have hD : 0 ≤ D := integral_nonneg fun k => Real.rpow_nonneg (le_max_right (k : ℝ) 0) _
  have hpm := nonnegative_moment_of_local hν hp0 hpθ
  have h₁ := hν.integrable
  have hcenter := sq_centered_integrable ν h₁ h₂
  let ρ := ν.map (fun k : ℤ => (k : ℝ) + (-m))
  obtain ⟨j, hj, hj'⟩ := adjacent_pos hν
  let π₀ := min (ν.real {j}) (ν.real {j + 1}) / 4
  have hπ₀ : 0 < π₀ := by dsimp [π₀]; positivity
  let U := 1 + |(j : ℝ) - m| + |((j + 1 : ℤ) : ℝ) - m|
  have hU : 0 < U := by dsimp [U]; positivity
  let K := (Real.sqrt Real.pi / (2 * π₀)) * Real.exp 1
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (log_div_pow_tendsto_zero (sub_pos.mpr hs)).const_mul (2 * (B + q))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgsmall := hg.eventually_le_const (lt_min (lt_min zero_lt_one hη)
    (div_pos hlog2 hU))
  have hcut : ∀ᶠ n : ℕ in atTop, U ≤ δ * lowerEndpoint c n :=
    ((lowerEndpoint_tendsto_atTop hc0).const_mul_atTop hδ).eventually_ge_atTop U
  have hmassBound : ∀ᶠ n : ℕ in atTop, ((B + q) * Real.log n + 1) / (n : ℝ) ≤ Real.log 2 := by
    have hlogs := ((log_div_pow_tendsto_zero (show (0 : ℝ) < 1 by norm_num)).const_mul (B + q))
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    have hlim : Tendsto (fun n : ℕ => ((B + q) * Real.log n + 1) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [add_div, ← mul_div_assoc, Real.rpow_one, one_div, mul_zero, zero_add]
        using hlogs.add hi
    exact hlim.eventually_le_const hlog2
  have hwindow := (lowerEndpoint_tendsto_atTop hc0).eventually_forall_ge_atTop
    (window_power_lower (-m) hν.one_lt hν.pos hν.measurable hν.slowlyVarying hν.local_asymp
      (translatedStepLaw_real_Ioc ν (-m)) hq 1)
  have hrate := (tilt_exponential_factor hc0 (by linarith : (q - 3) / 2 < B)).const_mul K
  rw [mul_zero] at hrate
  intro ε hε
  filter_upwards [tilt_exponent_bounds hc0 hB hq0, eventually_lowerEndpoint_ge_sqrt hc0,
    eventually_ge_atTop (2 : ℕ), hgsmall, hcut, hmassBound, hwindow,
    exp_tilt_tail_error hδpow hδ D hD, hrate.eventually_le_const hε]
    with n hn hb hn2 hgn hcutn hmass hnwin herr hrateN
  intro x hx hxn
  let R := tiltExponent c B q n x
  let t := 2 * R / x
  let b := δ * x
  let M := ∫ k, truncTiltWeight m t b k ∂ν
  obtain ⟨hR, hRu, hquad⟩ := hn x hx hxn
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 := zero_lt_one.trans hnR
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hxp : 0 < x := hsqrt.trans_le (hb.trans hx)
  have ht : 0 ≤ t := div_nonneg (by positivity) hxp.le
  have hH : 0 < H n := Real.rpow_pos_of_pos hn0 _
  have hH₁ : 1 ≤ H n := Real.one_le_rpow hnR.le hs0.le
  have htg : t * H n ≤ g n := by
    calc
      _ = (2 * R) * (H n / x) := by dsimp [t]; ring
      _ ≤ (2 * ((B + q) * Real.log n)) * (H n / Real.sqrt (n : ℝ)) := by
        gcongr
        exact hb.trans hx
      _ = _ := by
        dsimp [H, g]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0, show s - 1 / 2 = -(1 / 2 - s) by ring,
          Real.rpow_neg hn0.le, div_eq_mul_inv]
        ring
  have htη : t * H n ≤ η := htg.trans (hgn.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ht1 : t * H n ≤ 1 := htg.trans (hgn.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htU : t * U ≤ Real.log 2 := by
    have hth : t ≤ t * H n := by simpa using mul_le_mul_of_nonneg_left hH₁ ht
    have htt := hth.trans htg
    exact (mul_le_mul_of_nonneg_right (htt.trans (hgn.trans (min_le_right _ _))) hU.le).trans_eq
      (div_mul_cancel₀ _ hU.ne')
  have htail : ν.real {k : ℤ | H n < (k : ℝ) - m} ≤ D / (H n) ^ p := by
    simpa only [translatedStepLaw_real_Ioi, sub_neg_eq_add, lt_sub_iff_add_lt] using
      translated_tail_le_of_moment hm hp0.le hpm hH
  have htb : t * b = 2 * δ * R := by dsimp [t, b]; field_simp
  have hMoment := truncTiltMass_le ν h₁ hcenter (b := b) ht hH ht1 htη
  have hquad' : (n : ℝ) * ((1 / 2 + η) * t ^ 2 * σ₂) ≤ R := by
    have hc' : (4 * (1 / 2 + η) * σ₂) * (B / c) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hc0, one_mul]
      exact hcoef
    have hmul := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 4 * (1 / 2 + η) * σ₂ by positivity)
    have hmul' := mul_le_mul_of_nonneg_right hc' (sq_nonneg x)
    have hbound : 4 * (1 / 2 + η) * σ₂ * ((n : ℝ) * R) ≤ x ^ 2 := by
      linarith only [hmul, hmul']
    have hh := mul_le_mul_of_nonneg_right hbound hR
    have heq : (n : ℝ) * ((1 / 2 + η) * t ^ 2 * σ₂) =
      (4 * (1 / 2 + η) * σ₂ * ((n : ℝ) * R) * R) / x ^ 2 := by
      dsimp [t]
      field_simp
      ring
    rw [heq, div_le_iff₀ (sq_pos_of_pos hxp)]
    linarith only [hh]
  have htail' : (n : ℝ) * (Real.exp (t * b) * ν.real {k : ℤ | H n < (k : ℝ) - m}) ≤ 1 := by
    rw [htb]
    exact (by gcongr : (n : ℝ) * (Real.exp (2 * δ * R) *
      ν.real {k : ℤ | H n < (k : ℝ) - m}) ≤
      (n : ℝ) * (Real.exp (2 * δ * R) * (D / (H n) ^ p))).trans (herr R hRu)
  have hMle : M ≤ Real.exp ((R + 1) / n) := by
    apply hMoment.trans
    have h := (le_div_iff₀ hn0).mpr (show
        ((1 / 2 + η) * t ^ 2 * σ₂ + Real.exp (t * b) *
          ν.real {k : ℤ | H n < (k : ℝ) - m}) * (n : ℝ) ≤ R + 1 by
      linarith only [hquad', htail'])
    linarith only [h, Real.add_one_le_exp ((R + 1) / n)]
  have hM₂ : M ≤ 2 := by
    have h := (div_le_div_of_nonneg_right (add_le_add hRu (le_refl (1 : ℝ))) hn0.le).trans hmass
    exact hMle.trans (by simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      Real.exp_le_exp.mpr h)
  have hfixed (l : ℤ) (hl : |(l : ℝ) - m| ≤ U) :
      1 / 2 ≤ truncTiltWeight m t b l := by
    have hcut' : U ≤ b := hcutn.trans (mul_le_mul_of_nonneg_left hx hδ.le)
    have hyl : (l : ℝ) - m ≤ b := (le_abs_self _).trans (hl.trans hcut')
    rw [truncTiltWeight, ite_eq_left hyl]
    have h₀ : -U ≤ (l : ℝ) - m := by linarith [neg_abs_le ((l : ℝ) - m)]
    have htl : -(Real.log 2) ≤ t * ((l : ℝ) - m) := by
      have hh := mul_le_mul_of_nonneg_left h₀ ht
      linarith only [htU, hh]
    have hexp := Real.exp_le_exp.mpr htl
    simpa only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div] using hexp
  have hjw := hfixed j (by dsimp [U]; linarith [abs_nonneg (((j + 1 : ℤ) : ℝ) - m)])
  have hjw' := hfixed (j + 1) (by dsimp [U]; linarith [abs_nonneg ((j : ℝ) - m)])
  have hM0 : 0 < M := by
    have hl := setIntegral_le_integral (s := ({j} : Set ℤ))
      (truncTiltWeight_integrable ν ht)
      (ae_of_all _ (truncTiltWeight_nonneg m t b))
    rw [integral_singleton, smul_eq_mul] at hl
    exact (mul_pos hj (by linarith : 0 < truncTiltWeight m t b j)).trans_le hl
  have hAtom (l : ℤ) (hl : 1 / 2 ≤ truncTiltWeight m t b l) (hνl : 4 * π₀ ≤ ν.real {l}) :
      π₀ ≤ truncTiltWeight m t b l / M * ν.real {l} := by
    have h₀ : (1 / 4 : ℝ) ≤ truncTiltWeight m t b l / M := by
      apply (le_div_iff₀ hM0).mpr
      linarith
    calc
      π₀ = (1 / 4 : ℝ) * (4 * π₀) := by ring
      _ ≤ _ := mul_le_mul h₀ hνl (by positivity) (h₀.trans' (by norm_num))
  have hJ : 4 * π₀ ≤ ν.real {j} := by
    dsimp [π₀]
    linarith only [min_le_left (ν.real {j}) (ν.real {j + 1})]
  have hJ' : 4 * π₀ ≤ ν.real {j + 1} := by
    dsimp [π₀]
    linarith only [min_le_right (ν.real {j}) (ν.real {j + 1})]
  let k := (⌊x + n * m⌋ + 1 : ℤ)
  have hk : x ≤ (k : ℝ) - n * m := by
    dsimp [k]
    push_cast
    linarith [Int.lt_floor_add_one (x + n * m)]
  have htx : t * x = 2 * R := by dsimp [t]; field_simp
  have hkexp : Real.exp (-t * ((k : ℝ) - n * m)) ≤ Real.exp (-(2 * R)) := by
    apply Real.exp_le_exp.mpr
    linarith only [htx, mul_le_mul_of_nonneg_left hk ht]
  have hMpow : M ^ n ≤ Real.exp (R + 1) := by
    calc
      _ ≤ (Real.exp ((R + 1) / n)) ^ n := pow_le_pow_left₀ hM0.le hMle n
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hwin : 1 ≤ x ^ q * ρ.real (Ioc x (x + 1)) := hnwin x hx
  have hRexp : Real.exp (-R) = (n : ℝ) ^ (-B) * (lowerEndpoint c n / x) ^ q := by
    have hb0 : 0 < lowerEndpoint c n := hsqrt.trans_le hb
    dsimp [R, tiltExponent]
    rw [neg_add, Real.exp_add, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos (div_pos hb0 hxp),
      Real.log_div hb0.ne' hxp.ne', Real.log_div hxp.ne' hb0.ne']
    congr 1 <;> (congr 1; ring)
  have hratio : K / Real.sqrt (n : ℝ) * Real.exp (-R) ≤
      ε * ((n : ℝ) * ρ.real (Ioc x (x + 1))) := by
    have hxn' : 0 < x ^ q := Real.rpow_pos_of_pos hxp q
    apply le_of_mul_le_mul_right _ (mul_pos hn0 hxn')
    calc
      _ = K * ((lowerEndpoint c n) ^ q / (n : ℝ) ^ (B + 3 / 2)) * (n : ℝ) ^ 2 := by
        rw [hRexp, Real.div_rpow (hsqrt.le.trans hb) hxp.le, Real.rpow_neg hn0.le, Real.sqrt_eq_rpow,
          Real.rpow_add hn0, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          Real.rpow_add hn0, Real.rpow_one]
        field_simp [hn0.ne', hxn'.ne', (Real.rpow_pos_of_pos hn0 B).ne',
          (Real.rpow_pos_of_pos hn0 (1 / 2)).ne']
      _ ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hrateN (sq_nonneg _)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left hwin (show 0 ≤ ε * (n : ℝ) ^ 2 by positivity)]
  rw [small_max_window_eq_int]
  apply (truncTilt_local_le ν hπ₀ j hM0 (hAtom j hjw hJ) (hAtom (j + 1) hjw' hJ')
    n (by omega) k).trans
  calc
    _ ≤ (Real.sqrt Real.pi / (2 * π₀) / Real.sqrt (n : ℝ)) *
        Real.exp (R + 1) * Real.exp (-(2 * R)) := by gcongr
    _ = K / Real.sqrt (n : ℝ) * Real.exp (-R) := by
      dsimp [K]
      rw [mul_assoc, ← Real.exp_add, show R + 1 + -(2 * R) = 1 + -R by ring, Real.exp_add]
      ring
    _ ≤ _ := hratio

end

end BiconditionedTreesMaps.Condensation
