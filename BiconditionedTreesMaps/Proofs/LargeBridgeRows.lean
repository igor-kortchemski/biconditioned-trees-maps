module

public import BiconditionedTreesMaps.Defs.WalksBase
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! Interior moment estimates and proportional-count local limits for large bridges.
The disk estimates follow the proof of Theorem 1.1 (iii). -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

open BGW.Probability

private lemma cpow_mul_pos {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    ((h : ℂ) ^ (a : ℂ)) * z ^ (a : ℂ) = ((h : ℂ) * z) ^ (a : ℂ) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hhz : (h : ℂ) * z ≠ 0 := mul_ne_zero hh' hz
  rw [Complex.cpow_def_of_ne_zero hh', Complex.cpow_def_of_ne_zero hz,
    Complex.cpow_def_of_ne_zero hhz, ← Complex.exp_add]
  rw [Complex.log_ofReal_mul hh hz]
  congr 1
  rw [← Complex.ofReal_log hh.le]
  ring

private lemma weightPGF_hasSum (w : ℕ → NNReal) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius w = ENNReal.ofReal ρ) :
    ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun k : ℕ => (w k : ℂ) * z ^ k) (weightPGF w z) := by
  intro z hz
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => (w k : ℂ))
  have hzr : z ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    have h2 : ENNReal.ofReal ‖z‖ < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hz
    dsimp [p, weightRadius] at hrad
    rw [hrad]
    exact h2
  have hs := p.hasSum hzr
  have hsum : p.sum z = weightPGF w z := by
    rw [weightPGF]
    dsimp [p]
    apply tsum_congr
    intro n
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp [mul_comm]
  rw [← hsum]
  convert hs using 1
  funext n
  dsimp [p]
  rw [FormalMultilinearSeries.ofScalars_apply_eq]
  simp [mul_comm]

private lemma iteratedDeriv_one_sub_cpow_zero (α : ℝ) (p : ℕ) :
    iteratedDeriv p (fun w : ℂ => (1 - w) ^ (-(α : ℂ))) 0 =
      (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) := by
  have h : ∀ u : ℂ, ‖u‖ < 1 →
      iteratedDeriv p (fun w : ℂ => (1 - w) ^ (-(α : ℂ))) u =
        (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) * (1 - u) ^ (-(α : ℂ) - (p : ℂ)) := by
    intro u
    induction p generalizing u with
    | zero => intro _; simp
    | succ p ih =>
      intro hu
      rw [iteratedDeriv_succ]
      have hopen : Metric.ball (0 : ℂ) 1 ∈ 𝓝 u :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hu)
      have heq : iteratedDeriv p (fun w : ℂ => (1 - w) ^ (-(α : ℂ))) =ᶠ[𝓝 u]
          fun w => (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) *
            (1 - w) ^ (-(α : ℂ) - (p : ℂ)) := by
        filter_upwards [hopen] with w hw
        exact ih (u := w) (by simpa [Metric.mem_ball, dist_zero_right] using hw)
      rw [Filter.EventuallyEq.deriv_eq heq]
      have hre : 0 < (1 - u).re := by
        simp only [Complex.sub_re, Complex.one_re]
        have := Complex.re_le_norm u
        linarith [norm_nonneg u, hu]
      have hlin : HasDerivAt (fun w : ℂ => 1 - w) (-1) u := by
        simpa using (hasDerivAt_id' u).const_sub (1 : ℂ)
      have hbase : HasDerivAt (fun w : ℂ => (1 - w) ^ (-(α : ℂ) - (p : ℂ)))
          ((-(α : ℂ) - (p : ℂ)) * (1 - u) ^ (-(α : ℂ) - (p : ℂ) - 1) * (-1)) u :=
        hlin.cpow_const (Or.inl hre)
      have hd := hbase.const_mul ((((ascPochhammer ℝ p).eval α : ℝ) : ℂ))
      rw [hd.deriv]
      rw [ascPochhammer_succ_eval p α]
      push_cast
      ring_nf
  rw [h 0 (by simp)]
  simp

private lemma weightPGF_analyticOnNhd (w : ℕ → NNReal) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius w = ENNReal.ofReal ρ) :
    AnalyticOnNhd ℂ (weightPGF w) (Metric.ball (0 : ℂ) ρ) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => (w k : ℂ))
  have hp : 0 < p.radius := by
    rw [show p.radius = ENNReal.ofReal ρ by simpa [p, weightRadius] using hrad]
    exact ENNReal.ofReal_pos.mpr hρ
  have hfps := p.hasFPowerSeriesOnBall hp
  have hsum : p.sum = weightPGF w := by
    funext z
    rw [weightPGF]
    dsimp [p]
    apply tsum_congr
    intro n
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp [mul_comm]
  have hsum' : weightPGF w = p.sum := hsum.symm
  have hball : (Metric.eball (0 : ℂ) p.radius) = Metric.ball (0 : ℂ) ρ := by
    rw [show p.radius = ENNReal.ofReal ρ by simpa [p, weightRadius] using hrad]
    ext z
    rw [Metric.mem_eball, Metric.mem_ball, edist_dist, dist_zero_right,
      ENNReal.ofReal_lt_ofReal_iff hρ]
  rw [← hsum, ← hball]
  exact hfps.analyticOnNhd

private lemma norm_rho_sub_mul_one_sub_lt {ρ h : ℝ} (hρ : 0 < ρ) (hh0 : 0 < h) (hhρ : h < ρ / 4)
    {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : ‖(ρ : ℂ) - (h : ℂ) * (1 - u)‖ < ρ := by
  have hre_le : u.re ≤ 1 / 2 := (Complex.re_le_norm u).trans hu
  have hre_ge : -(1 / 2) ≤ u.re := by
    have := (Complex.abs_re_le_norm u).trans hu
    exact (abs_le.mp this).1
  have huim : |u.im| ≤ 1 / 2 := (Complex.abs_im_le_norm u).trans hu
  have him2 : u.im ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg u.im) huim 2
    rw [sq_abs] at h
    norm_num at h ⊢
    exact h
  have hsq : ‖(ρ : ℂ) - (h : ℂ) * (1 - u)‖ ^ 2 = (ρ - h * (1 - u.re)) ^ 2 + (h * u.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h1re : 1 - u.re ≤ 3 / 2 := by linarith
  have hdiff : 0 ≤ ρ - h * (1 - u.re) := by
    nlinarith [mul_le_mul_of_nonneg_left h1re hh0.le, hhρ]
  have hle : ρ - h * (1 - u.re) ≤ ρ - h / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - u.re by linarith) hh0.le]
  have hsq_lt : (ρ - h * (1 - u.re)) ^ 2 + (h * u.im) ^ 2 < ρ ^ 2 := by
    have ha : (ρ - h * (1 - u.re)) ^ 2 ≤ (ρ - h / 2) ^ 2 := pow_le_pow_left₀ hdiff hle 2
    have hb : (h * u.im) ^ 2 ≤ h ^ 2 / 4 := by
      rw [mul_pow]
      nlinarith [sq_nonneg h]
    have hc : (ρ - h / 2) ^ 2 + h ^ 2 / 4 < ρ ^ 2 := by nlinarith [hhρ]
    linarith
  nlinarith [hsq_lt, norm_nonneg ((ρ : ℂ) - (h : ℂ) * (1 - u)), hρ]

private lemma largeEndpoint_deriv_asymptotic (w : ℕ → NNReal) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) (p : ℕ) :
    Tendsto (fun h : ℝ => ((((h : ℝ) ^ α * (h : ℝ) ^ p : ℝ) : ℂ) *
      iteratedDeriv p (weightPGF w) ((ρ : ℂ) - (h : ℂ))))
      (𝓝[>] 0) (𝓝 (((c * (ascPochhammer ℝ p).eval α : ℝ) : ℂ))) := by
  rcases hG with ⟨hρ, hc, hα, hrad, hbound, hasymp⟩
  let G := weightPGF w
  let f0 : ℂ → ℂ := fun u => (1 - u) ^ (-(α : ℂ))
  let fh : ℝ → ℂ → ℂ := fun h u => ((((h : ℝ) ^ α : ℝ) : ℂ) / (c : ℂ)) *
    G ((ρ : ℂ) - (h : ℂ) * (1 - u))
  -- Uniform convergence of fh h to f0 on the sphere of radius 1/2.
  have hunif : TendstoUniformlyOn (fun h : ℝ => fh h) f0 (𝓝[>] 0) (Metric.sphere (0 : ℂ) (1 / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hpowpos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have hε' : 0 < ε / (2 : ℝ) ^ α := div_pos hε hpowpos
    obtain ⟨δ, hδpos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hasymp) (ε / (2 : ℝ) ^ α) hε'
    -- restrict to small h
    have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧ h < min (ρ / 4) (min (1 / 4) (δ / 2)) := by
      have hmin : 0 < min (ρ / 4) (min (1 / 4) (δ / 2)) := by positivity
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds hmin)] with h hh0 hhlt
      exact ⟨hh0, hhlt⟩
    filter_upwards [hev] with h hh u hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hhpos : 0 < h := hh.1
    have hhsmall : h < min (ρ / 4) (min (1 / 4) (δ / 2)) := hh.2
    have hhρ : h < ρ / 4 := hhsmall.trans_le (min_le_left _ _)
    have hhδ : h < δ / 2 := (hhsmall.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hhu : ‖u‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    let z : ℂ := (h : ℂ) * (1 - u)
    have hznorm : ‖z‖ ≤ 3 * h / 2 := by
      calc
        ‖z‖ = h * ‖1 - u‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hhpos.le]
        _ ≤ h * (1 + ‖u‖) := by
          gcongr
          simpa using norm_sub_le (1 : ℂ) u
        _ = 3 * h / 2 := by rw [hhu]; ring
    have hzsmall : dist z 0 < δ := by
      rw [dist_zero_right]
      nlinarith
    have hzmem : z ∈ {z : ℂ | ‖(ρ : ℂ) - z‖ < ρ} := by
      simp only [Set.mem_ofPred_eq]
      exact norm_rho_sub_mul_one_sub_lt hρ hhpos hhρ (by linarith)
    have hratio := hδ (x := z) hzmem hzsmall
    rw [dist_eq_norm] at hratio
    have hz0 : z ≠ 0 := by
      intro hzero
      have h1 : 1 - u = 0 := by
        have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hhpos.ne'
        exact (mul_eq_zero.mp hzero).resolve_left hh'
      have : u = 1 := by
        exact (sub_eq_zero.mp h1).symm
      rw [this] at hhu
      norm_num at hhu
    have h1u : 1 - u ≠ 0 := by
      intro h0
      have : u = 1 := by
        exact (sub_eq_zero.mp h0).symm
      rw [this] at hhu
      norm_num at hhu
    have hf_eq : fh h u = f0 u * (G ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))) := by
      dsimp [fh, f0, z]
      have hzpow : ((h : ℂ) * (1 - u)) ^ (α : ℂ) = (h : ℂ) ^ (α : ℂ) * (1 - u) ^ (α : ℂ) := by
        rw [cpow_mul_pos hhpos h1u α]
      have hcancel : (1 - u) ^ (-(α : ℂ)) * (1 - u) ^ (α : ℂ) = 1 := by
        rw [← Complex.cpow_add _ _ h1u]
        simp
      have hz0c : (h : ℂ) * (1 - u) ≠ 0 := mul_ne_zero (by exact_mod_cast hhpos.ne') h1u
      have hzpowinv : (((h : ℂ) * (1 - u)) ^ (-(α : ℂ)))⁻¹ = ((h : ℂ) * (1 - u)) ^ (α : ℂ) := by
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [← Complex.cpow_add _ _ hz0c]
        simp
      have hzneg : ((h : ℂ) * (1 - u)) ^ (-(α : ℂ)) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hz0c]
        exact Complex.exp_ne_zero _
      have hcpos : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      calc
        ((h ^ α : ℝ) : ℂ) / (c : ℂ) * G ((ρ : ℂ) - (h : ℂ) * (1 - u))
            = (((h : ℂ) ^ (α : ℂ)) * G ((ρ : ℂ) - (h : ℂ) * (1 - u))) / (c : ℂ) := by
              rw [Complex.ofReal_cpow hhpos.le]
              ring
        _ = ((1 - u) ^ (-(α : ℂ)) * G ((ρ : ℂ) - (h : ℂ) * (1 - u)) *
              ((h : ℂ) ^ (α : ℂ) * (1 - u) ^ (α : ℂ))) / (c : ℂ) := by
              congr 1
              rw [show (1 - u) ^ (-(α : ℂ)) * G ((ρ : ℂ) - (h : ℂ) * (1 - u)) *
                  ((h : ℂ) ^ (α : ℂ) * (1 - u) ^ (α : ℂ)) =
                  ((h : ℂ) ^ (α : ℂ) * G ((ρ : ℂ) - (h : ℂ) * (1 - u))) *
                  ((1 - u) ^ (-(α : ℂ)) * (1 - u) ^ (α : ℂ)) by ring, hcancel, mul_one]
        _ = ((1 - u) ^ (-(α : ℂ)) * G ((ρ : ℂ) - (h : ℂ) * (1 - u)) *
              ((h : ℂ) * (1 - u)) ^ (α : ℂ)) / (c : ℂ) := by rw [hzpow]
        _ = ((1 - u) ^ (-(α : ℂ)) * G ((ρ : ℂ) - (h : ℂ) * (1 - u))) / (c : ℂ) *
              (((h : ℂ) * (1 - u)) ^ (-(α : ℂ)))⁻¹ := by
              rw [hzpowinv]
              ring
        _ = (1 - u) ^ (-(α : ℂ)) * (G ((ρ : ℂ) - (h : ℂ) * (1 - u)) /
              ((c : ℂ) * ((h : ℂ) * (1 - u)) ^ (-(α : ℂ)))) := by
              field_simp [hcpos, hzneg]
    rw [dist_eq_norm, hf_eq]
    have hsub : f0 u - f0 u * (G ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))) =
        f0 u * (1 - G ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))) := by ring
    rw [hsub, norm_mul, norm_sub_rev]
    have hf0norm : ‖f0 u‖ ≤ (2 : ℝ) ^ α := by
      dsimp [f0]
      rw [show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
      have h1u : (1 : ℝ) / 2 ≤ ‖1 - u‖ := by
        have h := norm_sub_norm_le (1 : ℂ) u
        rw [norm_one, hhu] at h
        norm_num at h
        exact h
      have hhalf : ((1 : ℝ) / 2) ^ (-α) = (2 : ℝ) ^ α := by
        rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num,
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
      calc
        ‖1 - u‖ ^ (-α) ≤ ((1 : ℝ) / 2) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h1u (by linarith)
        _ = (2 : ℝ) ^ α := hhalf
    have hratio' : ‖G ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ))) - 1‖ < ε / (2 : ℝ) ^ α := hratio
    calc
      ‖f0 u‖ * ‖G ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ))) - 1‖
          ≤ (2 : ℝ) ^ α * ‖G ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ))) - 1‖ :=
            mul_le_mul_of_nonneg_right hf0norm (norm_nonneg _)
      _ < (2 : ℝ) ^ α * (ε / (2 : ℝ) ^ α) :=
            mul_lt_mul_of_pos_left hratio' (by positivity)
      _ = ε := by field_simp
  -- Cauchy part
  have hGan : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ) := weightPGF_analyticOnNhd w hρ hrad
  have hGdiff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) ρ) := hGan.differentiableOn
  have hGcont : ContDiffOn ℂ p G (Metric.ball (0 : ℂ) ρ) := hGan.contDiffOn_of_completeSpace
  -- fh differentiable on the closed ball
  have hfh_diff : ∀ h : ℝ, 0 < h → h < ρ / 4 →
      DifferentiableOn ℂ (fh h) (Metric.closedBall (0 : ℂ) (1 / 2)) := by
    intro h hhpos hhρ
    have hmaps : MapsTo (fun u : ℂ => (ρ : ℂ) - (h : ℂ) * (1 - u))
        (Metric.closedBall (0 : ℂ) (1 / 2)) (Metric.ball (0 : ℂ) ρ) := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]
      exact norm_rho_sub_mul_one_sub_lt hρ hhpos hhρ hu
    have hinner : DifferentiableOn ℂ (fun u : ℂ => (ρ : ℂ) - (h : ℂ) * (1 - u))
        (Metric.closedBall (0 : ℂ) (1 / 2)) := by fun_prop
    exact (hGdiff.comp hinner hmaps).const_mul ((((h : ℝ) ^ α : ℝ) : ℂ) / (c : ℂ))
  -- derivative formula
  have hderiv : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h → h < min (ρ / 4) (1 / 4) →
      iteratedDeriv p (fh h) 0 =
        ((((h : ℝ) ^ α : ℝ) : ℂ) / (c : ℂ)) * ((h ^ p : ℝ) : ℂ) *
          iteratedDeriv p G ((ρ : ℂ) - (h : ℂ)) := by
    filter_upwards with h hhpos hhsmall
    have hhρ2 : h < ρ / 2 := (hhsmall.trans_le (min_le_left _ _)).trans (by linarith)
    have hh1 : h ≤ 1 := by
      have := (hhsmall.trans_le (min_le_right _ _))
      linarith
    let g : ℂ → ℂ := fun v => G ((ρ : ℂ) - (h : ℂ) + v)
    have hgdef : fh h = fun u => ((((h : ℝ) ^ α : ℝ) : ℂ) / (c : ℂ)) * g ((h : ℂ) * u) := by
      funext u
      dsimp [fh, g]
      congr 1
      ring
    rw [hgdef, iteratedDeriv_const_mul_field]
    have hmaps1 : MapsTo (fun v : ℂ => (ρ : ℂ) - (h : ℂ) + v)
        (Metric.ball (0 : ℂ) (h / 2)) (Metric.ball (0 : ℂ) ρ) := by
      intro v hv
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      have htri : ‖(ρ : ℂ) - (h : ℂ) + v‖ ≤ |ρ - h| + ‖v‖ := by
        calc
          ‖(ρ : ℂ) - (h : ℂ) + v‖ = ‖((ρ - h : ℝ) : ℂ) + v‖ := by
            congr 1
            push_cast
            ring
          _ ≤ ‖((ρ - h : ℝ) : ℂ)‖ + ‖v‖ := norm_add_le _ _
          _ = |ρ - h| + ‖v‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      have habs : |ρ - h| = ρ - h := abs_of_nonneg (by linarith)
      linarith
    have hgCont : ContDiffOn ℂ p g (Metric.ball (0 : ℂ) (h / 2)) :=
      hGcont.comp (by fun_prop) hmaps1
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (h / 2) := by
      rw [Metric.mem_ball, dist_self]
      positivity
    have hcomp := iteratedDerivWithin_comp_const_smul (s := Metric.ball (0 : ℂ) (h / 2)) (f := g)
      (n := p) (x := (0 : ℂ)) (c := (h : ℂ)) h0mem Metric.isOpen_ball.uniqueDiffOn
      hgCont (by
        intro u hu
        rw [Metric.mem_ball, dist_zero_right] at hu ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hhpos.le]
        nlinarith)
    simp only [mul_zero] at hcomp
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0mem,
      iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0mem] at hcomp
    rw [hcomp]
    have hshift : iteratedDeriv p g 0 = iteratedDeriv p G ((ρ : ℂ) - (h : ℂ)) := by
      have := congrFun (iteratedDeriv_comp_const_add p G ((ρ : ℂ) - (h : ℂ))) 0
      simpa [g] using this
    rw [hshift, smul_eq_mul, ← Complex.ofReal_pow]
    ring
  -- Cauchy formula at every small positive h
  have hcauchy : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      iteratedDeriv p (fh h) 0 =
        (2 * (Real.pi : ℂ) * Complex.I / (p.factorial : ℂ))⁻¹ •
          ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), (1 / z ^ (p + 1)) • fh h z := by
    have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧ h < min (ρ / 4) (1 / 4) := by
      have hmin : 0 < min (ρ / 4) (1 / 4) := by positivity
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds hmin)] with h hh0 hhlt
      exact ⟨hh0, hhlt⟩
    filter_upwards [hev] with h hh
    have hhρ4 : h < ρ / 4 := hh.2.trans_le (min_le_left _ _)
    have hcirc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
      (R := (1 / 2 : ℝ)) (c := (0 : ℂ)) (f := fh h) (by norm_num) p
      (hfh_diff h hh.1 hhρ4)
    simp only [sub_zero] at hcirc
    have hK : (2 * (Real.pi : ℂ) * Complex.I / (p.factorial : ℂ)) ≠ 0 := by
      apply div_ne_zero
      · simp [Complex.I_ne_zero, Real.pi_ne_zero]
      · exact_mod_cast Nat.factorial_ne_zero p
    rw [hcirc]
    exact (inv_smul_smul₀ hK _).symm
  -- continuity on the circle
  have hcont_circle : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ContinuousOn (fun z : ℂ => (1 / z ^ (p + 1)) • fh h z) (Metric.sphere (0 : ℂ) (1 / 2)) := by
    have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧ h < min (ρ / 4) (1 / 4) := by
      have hmin : 0 < min (ρ / 4) (1 / 4) := by positivity
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds hmin)] with h hh0 hhlt
      exact ⟨hh0, hhlt⟩
    filter_upwards [hev] with h hh
    have hhρ4 : h < ρ / 4 := hh.2.trans_le (min_le_left _ _)
    have hdiff := hfh_diff h hh.1 hhρ4
    have hcont_fh : ContinuousOn (fh h) (Metric.sphere (0 : ℂ) (1 / 2)) :=
      hdiff.continuousOn.mono (Metric.sphere_subset_closedBall)
    have hcont_inv : ContinuousOn (fun z : ℂ => (1 : ℂ) / z ^ (p + 1))
        (Metric.sphere (0 : ℂ) (1 / 2)) := by
      apply ContinuousOn.div continuousOn_const (continuousOn_id.pow _)
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0] at hz
        norm_num at hz
      simpa using pow_ne_zero (p + 1) hz0
    have hmain : ContinuousOn ((fun z : ℂ => (1 : ℂ) / z ^ (p + 1)) * fh h)
        (Metric.sphere (0 : ℂ) (1 / 2)) := hcont_inv.mul hcont_fh
    have hfun : (fun z : ℂ => (1 / z ^ (p + 1)) • fh h z) =
        ((fun z : ℂ => (1 : ℂ) / z ^ (p + 1)) * fh h) := by
      funext z
      simp [Pi.mul_apply, smul_eq_mul]
    rw [hfun]
    exact hmain
  -- uniform convergence on the sphere
  have hunif' : TendstoUniformlyOn
      (fun h : ℝ => fun z : ℂ => (1 / z ^ (p + 1)) • fh h z)
      (fun z : ℂ => (1 / z ^ (p + 1)) • f0 z) (𝓝[>] 0) (Metric.sphere (0 : ℂ) (1 / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    have h2p : 0 < (2 : ℝ) ^ (p + 1) := by positivity
    filter_upwards [hunif (ε / (2 : ℝ) ^ (p + 1)) (div_pos hε h2p)] with h hh z hz
    have hz' : z ∈ Metric.sphere (0 : ℂ) (1 / 2) := hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [dist_eq_norm, ← smul_sub, norm_smul]
    have hnorm : ‖(1 : ℂ) / z ^ (p + 1)‖ ≤ (2 : ℝ) ^ (p + 1) := by
      rw [norm_div, norm_one]
      have hzpow : ‖z ^ (p + 1)‖ = (1 / 2 : ℝ) ^ (p + 1) := by
        rw [norm_pow, hz]
      rw [hzpow]
      have hinv : (((1 : ℝ) / 2) ^ (p + 1))⁻¹ = (2 : ℝ) ^ (p + 1) := by
        rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_inv]
      rw [one_div, hinv]
    have hh' : ‖f0 z - fh h z‖ < ε / (2 : ℝ) ^ (p + 1) := by
      simpa [dist_eq_norm] using hh z hz'
    calc
      ‖(1 : ℂ) / z ^ (p + 1)‖ * ‖f0 z - fh h z‖
          ≤ (2 : ℝ) ^ (p + 1) * ‖f0 z - fh h z‖ :=
            mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ < (2 : ℝ) ^ (p + 1) * (ε / (2 : ℝ) ^ (p + 1)) :=
            mul_lt_mul_of_pos_left hh' (by positivity)
      _ = ε := by field_simp
  -- circle integral limit
  have hlim_int : Tendsto (fun h : ℝ => ∮ z in C((0 : ℂ), (1 / 2 : ℝ)),
      (1 / z ^ (p + 1)) • fh h z) (𝓝[>] (0 : ℝ))
      (𝓝 (∮ z in C((0 : ℂ), (1 / 2 : ℝ)), (1 / z ^ (p + 1)) • f0 z)) :=
    TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn (by norm_num) hcont_circle hunif'
  -- evaluate the limit circle integral
  have hdiff0 : DifferentiableOn ℂ f0 (Metric.closedBall (0 : ℂ) (1 / 2)) := by
    apply DifferentiableOn.mono _ (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hre : 0 < (1 - u).re := by
      simp only [Complex.sub_re, Complex.one_re]
      have := Complex.re_le_norm u
      linarith
    exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const
      (Or.inl hre)).differentiableWithinAt
  have hint0 : (∮ z in C((0 : ℂ), (1 / 2 : ℝ)), (1 / z ^ (p + 1)) • f0 z) =
      (2 * (Real.pi : ℂ) * Complex.I / (p.factorial : ℂ)) •
        (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) := by
    have hcirc0 := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
      (R := (1 / 2 : ℝ)) (c := (0 : ℂ)) (f := f0) (by norm_num) p hdiff0
    simp only [sub_zero] at hcirc0
    rw [hcirc0, iteratedDeriv_one_sub_cpow_zero]
  -- combine
  have hK : (2 * (Real.pi : ℂ) * Complex.I / (p.factorial : ℂ)) ≠ 0 := by
    apply div_ne_zero
    · simp [Complex.I_ne_zero, Real.pi_ne_zero]
    · exact_mod_cast Nat.factorial_ne_zero p
  have hlimD : Tendsto (fun h : ℝ => iteratedDeriv p (fh h) 0) (𝓝[>] (0 : ℝ))
      (𝓝 (((ascPochhammer ℝ p).eval α : ℝ) : ℂ)) := by
    have hlim : Tendsto (fun h : ℝ => (2 * (Real.pi : ℂ) * Complex.I / (p.factorial : ℂ))⁻¹ •
        ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), (1 / z ^ (p + 1)) • fh h z)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 * (Real.pi : ℂ) * Complex.I / (p.factorial : ℂ))⁻¹ •
          ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), (1 / z ^ (p + 1)) • f0 z)) :=
      hlim_int.const_smul _
    rw [hint0] at hlim
    have hval : (2 * (Real.pi : ℂ) * Complex.I / (p.factorial : ℂ))⁻¹ •
        ((2 * (Real.pi : ℂ) * Complex.I / (p.factorial : ℂ)) •
          (((ascPochhammer ℝ p).eval α : ℝ) : ℂ)) = (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) := by
      exact inv_smul_smul₀ hK _
    rw [hval] at hlim
    exact hlim.congr' (hcauchy.mono fun h hh => hh.symm)
  -- relate target to hlimD
  have htarget : Tendsto (fun h : ℝ => ((((h : ℝ) ^ α * (h : ℝ) ^ p : ℝ) : ℂ) *
      iteratedDeriv p (weightPGF w) ((ρ : ℂ) - (h : ℂ)))) (𝓝[>] (0 : ℝ))
      (𝓝 ((c : ℂ) * (((ascPochhammer ℝ p).eval α : ℝ) : ℂ))) := by
    have hlim := hlimD.const_mul (c : ℂ)
    refine hlim.congr' ?_
    have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧ h < min (ρ / 4) (1 / 4) := by
      have hmin : 0 < min (ρ / 4) (1 / 4) := by positivity
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds hmin)] with h hh0 hhlt
      exact ⟨hh0, hhlt⟩
    filter_upwards [hev, hderiv] with h hh hd
    have hd' := hd hh.1 hh.2
    rw [hd']
    dsimp [fh, G]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hh.1.le, Complex.ofReal_pow]
    field_simp [hc.ne']
  simpa [G] using htarget

private lemma weightPGF_hasSum_real (w : ℕ → NNReal) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius w = ENNReal.ofReal ρ) :
    ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun j : ℕ => ((w j : ℝ) : ℂ) * z ^ j) (weightPGF w z) := by
  intro z hz
  have h := weightPGF_hasSum w hρ hrad z hz
  have hfun : (fun j : ℕ => ((w j : ℝ) : ℂ) * z ^ j) = (fun j : ℕ => (w j : ℂ) * z ^ j) := by
    funext j
    rfl
  rw [hfun]
  exact h

private lemma fallingFactorial_tsum_eq (w : ℕ → NNReal) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius w = ENNReal.ofReal ρ) {b : ℝ} (hb : 0 < b) (hbρ : b < ρ) (p : ℕ) :
    ∑' k : ℕ, (k.descFactorial p : ℝ) * (w k : ℝ) * b ^ k =
      ((b : ℂ) ^ p * iteratedDeriv p (weightPGF w) (b : ℂ)).re := by
  have h := hasSum_descFactorial_real_of_hasSum_ball (fun j : ℕ => (w j : ℝ)) (weightPGF w)
    hρ (weightPGF_hasSum_real w hρ hrad) hb hbρ p
  exact h.tsum_eq

private lemma weightPGF_re_eq_tsum (w : ℕ → NNReal) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius w = ENNReal.ofReal ρ) {b : ℝ} (hb : 0 < b) (hbρ : b < ρ) :
    (weightPGF w (b : ℂ)).re = ∑' k : ℕ, (w k : ℝ) * b ^ k := by
  have h := fallingFactorial_tsum_eq w hρ hrad hb hbρ 0
  simpa using h.symm

private lemma exists_weight_pos {w : ℕ → NNReal} {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) : ∃ k, w k ≠ 0 := by
  by_contra h
  push Not at h
  rcases hG with ⟨hρ, hc, hα, hrad, hbound, hasymp⟩
  have hGzero : weightPGF w = fun _ => 0 := by
    funext z
    simp [weightPGF, h]
  -- sequence z_n = ρ / (n + 2) in the half-disk, tending to 0
  let z : ℕ → ℂ := fun n => ((ρ / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hzlim : Tendsto z atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ρ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hden.const_div_atTop ρ
    exact (Complex.continuous_ofReal.tendsto 0).comp h1
  have hmem : ∀ᶠ n : ℕ in atTop, ‖(ρ : ℂ) - z n‖ < ρ := by
    filter_upwards with n
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hzre : 0 < ρ / ((n : ℝ) + 2) := div_pos hρ hn2
    have hzle : ρ / ((n : ℝ) + 2) ≤ ρ / 2 := by
      apply div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h1 : ‖(ρ : ℂ) - z n‖ = ρ - ρ / ((n : ℝ) + 2) := by
      have hEq : (ρ : ℂ) - z n = ((ρ - ρ / ((n : ℝ) + 2) : ℝ) : ℂ) := by
        dsimp [z]
        push_cast
        ring
      rw [hEq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [h1]
    linarith
  have hseq : Tendsto z atTop (𝓝[{z : ℂ | ‖(ρ : ℂ) - z‖ < ρ}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzlim, hmem⟩
  have hlim := hasymp.comp hseq
  rw [hGzero] at hlim
  have hne : ∀ᶠ n : ℕ in atTop,
      (0 : ℂ) / ((c : ℂ) * z n ^ (-(α : ℂ))) ≠ 0 := hlim.eventually_ne (by norm_num)
  -- but the ratio is identically 0
  have hzero : (fun n : ℕ => (0 : ℂ) / ((c : ℂ) * z n ^ (-(α : ℂ)))) = fun _ => 0 := by
    funext n; simp
  obtain ⟨n, hn⟩ := hne.exists
  exact hn (by simp)

private lemma weightPGF_re_pos_of_exists {w : ℕ → NNReal} {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius w = ENNReal.ofReal ρ) (hw : ∃ k, w k ≠ 0)
    {b : ℝ} (hb : 0 < b) (hbρ : b < ρ) :
    0 < (weightPGF w (b : ℂ)).re := by
  rw [weightPGF_re_eq_tsum w hρ hrad hb hbρ]
  obtain ⟨k, hk⟩ := hw
  have hsum : Summable (fun k : ℕ => (w k : ℝ) * b ^ k) := by
    apply Complex.summable_ofReal.mp
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using
      (weightPGF_hasSum_real w hρ hrad (b : ℂ)
        (by simpa [Complex.norm_real, Real.norm_of_nonneg hb.le] using hbρ)).summable
  exact hsum.tsum_pos (fun i => by positivity) k
    (mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk)) (pow_pos hb k))

private lemma largeEndpoint_deriv_asymptotic_re (w : ℕ → NNReal) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) (p : ℕ) :
    Tendsto (fun h : ℝ => ((h : ℝ) ^ α * (h : ℝ) ^ p) *
      (iteratedDeriv p (weightPGF w) ((ρ : ℂ) - (h : ℂ))).re)
      (𝓝[>] 0) (𝓝 (c * (ascPochhammer ℝ p).eval α)) := by
  have hfun : (fun h : ℝ => (((h ^ α * h ^ p : ℝ) : ℂ) *
        iteratedDeriv p (weightPGF w) ((ρ : ℂ) - (h : ℂ)))) =
      fun h : ℝ => (((h ^ α : ℝ) : ℂ) *
        (((h ^ p : ℝ) : ℂ) * iteratedDeriv p (weightPGF w) ((ρ : ℂ) - (h : ℂ)))) := by
    funext h
    rw [Complex.ofReal_mul]
    ring
  have h := largeEndpoint_deriv_asymptotic w hG p
  rw [hfun] at h
  have hre := Complex.continuous_re.tendsto _ |>.comp h
  simpa only [Function.comp_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_assoc] using hre

private lemma fallingFactorial_moment_asymptotic (w : ℕ → NNReal) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) (p : ℕ) :
    Tendsto (fun h : ℝ =>
      ((∑' k : ℕ, (k.descFactorial p : ℝ) * (w k : ℝ) * (ρ - h) ^ k) /
        (∑' k : ℕ, (w k : ℝ) * (ρ - h) ^ k)) * (h / ρ) ^ p)
      (𝓝[>] 0) (𝓝 ((ascPochhammer ℝ p).eval α)) := by
  rcases hG with ⟨hρ, hc, hα, hrad, hbound, hasymp⟩
  have hw := exists_weight_pos ⟨hρ, hc, hα, hrad, hbound, hasymp⟩
  have hG' : LargeEndpointPGF w ρ c α := ⟨hρ, hc, hα, hrad, hbound, hasymp⟩
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < ρ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hρ)]
      with h hh0 hhlt
    exact ⟨hh0, hhlt⟩
  have hnum := largeEndpoint_deriv_asymptotic_re w hG' p
  have hden := largeEndpoint_deriv_asymptotic_re w hG' 0
  have hden' : Tendsto (fun h : ℝ => (h ^ α) * (weightPGF w ((ρ : ℂ) - (h : ℂ))).re)
      (𝓝[>] 0) (𝓝 c) := by
    simpa [iteratedDeriv_zero, one_mul] using hden
  have hquot : Tendsto (fun h : ℝ =>
      ((h ^ α) * (h ^ p) * (iteratedDeriv p (weightPGF w) ((ρ : ℂ) - (h : ℂ))).re) /
        ((h ^ α) * (weightPGF w ((ρ : ℂ) - (h : ℂ))).re))
      (𝓝[>] 0) (𝓝 ((ascPochhammer ℝ p).eval α)) := by
    have hdiv := hnum.div hden' hc.ne'
    rwa [mul_div_cancel_left₀ _ hc.ne'] at hdiv
  have heq : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (((∑' k : ℕ, (k.descFactorial p : ℝ) * (w k : ℝ) * (ρ - h) ^ k) /
        (∑' k : ℕ, (w k : ℝ) * (ρ - h) ^ k)) * (h / ρ) ^ p)
      = (((h ^ α) * (h ^ p) * (iteratedDeriv p (weightPGF w) ((ρ : ℂ) - (h : ℂ))).re) /
        ((h ^ α) * (weightPGF w ((ρ : ℂ) - (h : ℂ))).re)) * ((ρ - h) / ρ) ^ p := by
    filter_upwards [hev] with h hh
    have hb : 0 < ρ - h := by linarith [hh.2]
    have hbρ : ρ - h < ρ := by linarith [hh.1]
    have hD : (weightPGF w ((ρ - h : ℝ) : ℂ)).re = ∑' k : ℕ, (w k : ℝ) * (ρ - h) ^ k :=
      weightPGF_re_eq_tsum w hρ hrad hb hbρ
    have hN : ∑' k : ℕ, (k.descFactorial p : ℝ) * (w k : ℝ) * (ρ - h) ^ k =
        (ρ - h) ^ p * (iteratedDeriv p (weightPGF w) ((ρ - h : ℝ) : ℂ)).re := by
      rw [fallingFactorial_tsum_eq w hρ hrad hb hbρ p]
      have hpow : (((ρ - h : ℝ) : ℂ) ^ p).re = (ρ - h) ^ p := by
        rw [← Complex.ofReal_pow]
        exact Complex.ofReal_re _
      have hpowim : (((ρ - h : ℝ) : ℂ) ^ p).im = 0 := by
        rw [← Complex.ofReal_pow]
        exact Complex.ofReal_im _
      rw [Complex.mul_re, hpow, hpowim, zero_mul, sub_zero]
    have hcast : (ρ : ℂ) - (h : ℂ) = ((ρ - h : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, hD, hN]
    set Gp := (iteratedDeriv p (weightPGF w) ((ρ - h : ℝ) : ℂ)).re
    set D := ∑' k : ℕ, (w k : ℝ) * (ρ - h) ^ k
    have hDpos : 0 < D := by
      rw [← hD] at *
      exact weightPGF_re_pos_of_exists hρ hrad hw hb hbρ
    have hhα : h ^ α ≠ 0 := (Real.rpow_pos_of_pos hh.1 α).ne'
    calc
      ((ρ - h) ^ p * Gp / D) * (h / ρ) ^ p
          = (Gp / D) * ((ρ - h) ^ p * (h / ρ) ^ p) := by ring
      _ = (Gp / D) * (((ρ - h) * (h / ρ)) ^ p) := by rw [← mul_pow]
      _ = (Gp / D) * (((ρ - h) * h / ρ) ^ p) := by congr 1; ring
      _ = (Gp / D) * (((h * (ρ - h)) / ρ) ^ p) := by congr 1; ring
      _ = (Gp / D) * ((h ^ p) * ((ρ - h) / ρ) ^ p) := by
            rw [mul_div_assoc, mul_pow]
      _ = (h ^ p * Gp / D) * ((ρ - h) / ρ) ^ p := by ring
      _ = (h ^ α * h ^ p * Gp / (h ^ α * D)) * ((ρ - h) / ρ) ^ p := by
            congr 1
            field_simp [hhα]
  have hfac : Tendsto (fun h : ℝ => ((ρ - h) / ρ) ^ p) (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto (fun h : ℝ => (ρ - h) / ρ) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun h : ℝ => (ρ - h) / ρ) (𝓝 0) (𝓝 ((ρ - 0) / ρ)) :=
        ((tendsto_const_nhds (x := ρ)).sub (tendsto_id (α := ℝ))).div_const ρ
      have h2 : Tendsto (fun h : ℝ => (ρ - h) / ρ) (𝓝[>] (0 : ℝ)) (𝓝 ((ρ - 0) / ρ)) :=
        h1.mono_left nhdsWithin_le_nhds
      simpa [hρ.ne'] using h2
    simpa using hlim.pow p
  have hprod := hquot.mul hfac
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [heq] with h hh
  exact hh.symm

private theorem norm_centeredStepCharFun_sub_variance (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure) (t : ℝ) :
    ‖centeredStepCharFun ν t - (1 - stepVariance ν * t ^ 2 / 2 : ℝ)‖ ≤
      |t| ^ 3 * stepThirdCentralMoment ν := by
  have : IsProbabilityMeasure (stepRealMeasure ν) := by
    unfold stepRealMeasure
    infer_instance
  have hi1 := integrable_stepReal_pow _ 1 h1
  have hi2 := integrable_stepReal_pow _ 2 h2
  have hc1 : Integrable (fun x : ℝ => x - stepMean ν) (stepRealMeasure ν) := by
    convert hi1.sub (integrable_const (stepMean ν)) using 1
    ext x
    simp
  have hc2 : Integrable (fun x : ℝ => (x - stepMean ν) ^ 2) (stepRealMeasure ν) := by
    convert (hi2.sub (hi1.const_mul (2 * stepMean ν))).add
      (integrable_const (stepMean ν ^ 2)) using 1
    ext x
    simp
    ring
  have ht := norm_centeredStepCharFun_sub ν (by simpa using hi1)
    (by simpa only [pow_one, stepRawMoment_one] using integral_stepReal_pow _ 1 h1)
    hc1 hc2 (integrable_central_third _ h1 h2 h3) t
  rw [stepCentralVariance_eq _ h1 h2] at ht
  unfold stepVariance
  rw [← stepRawMoment_two, ← stepRawMoment_one]
  push_cast
  rw [stepRawMoment_one]
  push_cast at ht ⊢
  exact ht

private theorem scaled_atom_real (ν : PMF ℕ) {B : ℝ} (hB : 0 < B) (k : ℕ) (z : ℤ) :
    ((B * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in -(B * Real.pi)..(B * Real.pi),
          Complex.exp (-(((z : ℝ) - k * stepMean ν) / B) * t * Complex.I) *
            centeredStepCharFun ν (t / B) ^ k := by
  let m : ℝ := stepMean ν
  let Y : ℝ := ((z : ℝ) - k * m) / B
  have hs : B ≠ 0 := hB.ne'
  have h := sumMeasureZ_atom_eq_integral ν k z
  have hcenter (t : ℝ) :
      Complex.exp (-(z : ℝ) * t * Complex.I) * stepCharFun ν t ^ k =
        Complex.exp (-((z : ℝ) - k * m) * t * Complex.I) *
          centeredStepCharFun ν t ^ k := by
    rw [centeredStepCharFun_eq, mul_pow, ← Complex.exp_nat_mul]
    rw [show Complex.exp (-((z : ℝ) - k * m) * t * Complex.I) *
        (Complex.exp (k * (-t * stepMean ν * Complex.I)) * stepCharFun ν t ^ k) =
        (Complex.exp (-((z : ℝ) - k * m) * t * Complex.I) *
          Complex.exp (k * (-t * stepMean ν * Complex.I))) * stepCharFun ν t ^ k by ring]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hcenter] at h
  let F : ℝ → ℂ := fun t => Complex.exp (-Y * t * Complex.I) *
    centeredStepCharFun ν (t / B) ^ k
  have hscale : (∫ t in -Real.pi..Real.pi,
      Complex.exp (-((z : ℝ) - k * m) * t * Complex.I) * centeredStepCharFun ν t ^ k) =
      (B⁻¹ : ℂ) * ∫ t in -(B * Real.pi)..(B * Real.pi), F t := by
    have hi := intervalIntegral.integral_comp_mul_left (a := -Real.pi) (b := Real.pi)
      (c := B) F hs
    convert hi using 1
    · apply intervalIntegral.integral_congr
      intro t _ht
      dsimp [F, Y, m]
      have ht : B * t / B = t := by field_simp
      rw [ht]
      have hs0c : (B : ℂ) ≠ 0 := by exact_mod_cast hs
      congr 2
      push_cast
      field_simp [hs0c]
    · rw [RCLike.real_smul_eq_coe_mul]
      push_cast
      congr 1
      ring_nf
  rw [hscale] at h
  have hs0c : (B : ℂ) ≠ 0 := by exact_mod_cast hs
  let I : ℂ := ∫ t in -(B * Real.pi)..(B * Real.pi),
    Complex.exp (-↑(((z : ℝ) - k * stepMean ν) / B) * t * Complex.I) *
      centeredStepCharFun ν (t / B) ^ k
  change ((2 * Real.pi : ℝ) : ℂ) * ((sumMeasureZ ν k {z}).toReal : ℂ) =
    (B : ℂ)⁻¹ * I at h
  have hI : (∫ t in -(B * Real.pi)..(B * Real.pi),
      Complex.exp (-(((z : ℝ) - k * stepMean ν) / B) * t * Complex.I) *
        centeredStepCharFun ν (t / B) ^ k) = I := by
    dsimp only [I]
    apply intervalIntegral.integral_congr
    intro t _ht
    push_cast
    field_simp [hs0c]
  rw [hI]
  calc
    _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (B : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ) * ((sumMeasureZ ν k {z}).toReal : ℂ)) := by
      push_cast
      field_simp [Real.pi_ne_zero]
    _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (B : ℂ) * ((B : ℂ)⁻¹ * I) := by
      rw [h]
    _ = _ := by
      field_simp [hs0c]

private theorem norm_integral_sides_le (F : ℝ → ℂ) (hF : Continuous F) (H : ℝ → ℝ)
    {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hH : IntervalIntegrable H volume X Y)
    (hb : ∀ u : ℝ, X ≤ |u| → |u| ≤ Y → ‖F u‖ ≤ H |u|) :
    ‖∫ u in X..Y, F u‖ + ‖∫ u in -Y..-X, F u‖ ≤ 2 * ∫ u in X..Y, H u := by
  have h1 : ‖∫ u in X..Y, F u‖ ≤ ∫ u in X..Y, H u := by
    refine (intervalIntegral.norm_integral_le_integral_norm hXY).trans ?_
    apply intervalIntegral.integral_mono_on hXY (hF.norm.intervalIntegrable _ _) hH
    intro u hu
    have hu0 : 0 ≤ u := hX.trans hu.1
    have h := hb u (by rw [abs_of_nonneg hu0]; exact hu.1) (by rw [abs_of_nonneg hu0]; exact hu.2)
    rwa [abs_of_nonneg hu0] at h
  have h2 : ‖∫ u in -Y..-X, F u‖ ≤ ∫ u in X..Y, H u := by
    rw [← intervalIntegral.integral_comp_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm hXY).trans ?_
    apply intervalIntegral.integral_mono_on hXY
      ((hF.comp continuous_neg).norm.intervalIntegrable _ _) hH
    intro u hu
    have hu0 : 0 ≤ u := hX.trans hu.1
    have h := hb (-u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu.1)
      (by rw [abs_neg, abs_of_nonneg hu0]; exact hu.2)
    rwa [abs_neg, abs_of_nonneg hu0] at h
  linarith

private theorem abs_scaled_sub_normalDensity_le_pieces (ν : PMF ℕ) {k : ℕ} (z : ℤ)
    (Y B A X1 X2 E q D : ℝ) (hA : 8 ≤ A) (hAX1 : A ≤ X1) (hX12 : X1 ≤ X2)
    (hX2B : X2 ≤ B * Real.pi) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hcentral : ∀ u : ℝ, |u| ≤ A →
      ‖centeredStepCharFun ν (u / B) ^ k - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤ E)
    (hgauss : ∀ u : ℝ, A ≤ |u| → |u| ≤ X1 →
      ‖centeredStepCharFun ν (u / B)‖ ^ k ≤ Real.exp (-(1 / 8) * |u| ^ 2))
    (hann : ∀ u : ℝ, X1 ≤ |u| → |u| ≤ X2 → ‖centeredStepCharFun ν (u / B)‖ ^ k ≤ q)
    (hpow : ∀ u : ℝ, X2 ≤ |u| → |u| ≤ B * Real.pi →
      ‖centeredStepCharFun ν (u / B)‖ ^ k ≤ D * |u| ^ (-2 : ℤ))
    (hscaled : ((B * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -(B * Real.pi)..(B * Real.pi),
        Complex.exp (-Y * u * Complex.I) * centeredStepCharFun ν (u / B) ^ k) :
    |B * (sumMeasureZ ν k {z}).toReal - normalDensity 1 Y| ≤
      (2 * Real.pi)⁻¹ * (2 * A * E + 4 * Real.exp (-A) + 2 * (q * X2) + 2 * (D / X2)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = B * Real.pi := ⟨_, rfl⟩
  rw [← hP] at hX2B hscaled hpow
  let F : ℝ → ℂ := fun u => Complex.exp (-Y * u * Complex.I) *
    centeredStepCharFun ν (u / B) ^ k
  let G : ℝ → ℂ := fun u => Complex.exp (-Y * u * Complex.I - ((1 : ℝ) : ℂ) * u ^ 2 / 2)
  have hFcont : Continuous F := by
    apply Continuous.mul (by fun_prop)
    exact ((continuous_centeredStepCharFun ν).comp (by fun_prop)).pow k
  have hFint (x y : ℝ) : IntervalIntegrable F volume x y := hFcont.intervalIntegrable _ _
  have hG : Integrable G := integrable_centeredGaussianCharFun one_pos Y
  have hnormF (u : ℝ) : ‖F u‖ = ‖centeredStepCharFun ν (u / B)‖ ^ k := by
    rw [show F u = Complex.exp (-Y * u * Complex.I) * centeredStepCharFun ν (u / B) ^ k
      from rfl, norm_mul, norm_pow]
    have he : ‖Complex.exp (-Y * u * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    rw [he, one_mul]
  have hA0 : 0 ≤ A := by linarith
  have hX1 : 0 ≤ X1 := by linarith
  have hX2 : 0 < X2 := by linarith
  have hP1 : ‖∫ u in A..X1, F u‖ + ‖∫ u in -X1..-A, F u‖ ≤ 2 * Real.exp (-A) := by
    have h := norm_integral_sides_le F hFcont (fun x => Real.exp (-(1 / 8) * x ^ 2)) hA0 hAX1
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(1 / 8) * x ^ 2)).intervalIntegrable
        _ _)
      (fun u h1 h2 => by rw [hnormF]; exact hgauss u h1 h2)
    refine h.trans ?_
    have hI : ∫ u in A..X1, Real.exp (-(1 / 8) * u ^ 2) ≤ Real.exp (-A) := by
      rw [intervalIntegral.integral_of_le hAX1]
      refine (setIntegral_mono_set
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).integrableOn
        (Filter.Eventually.of_forall (fun t => Real.exp_nonneg _))
        (Filter.Eventually.of_forall (fun t ht => ht.1))).trans ?_
      exact integral_Ioi_exp_neg_sq_le (1 / 8) A (by norm_num) (by linarith) (by linarith)
    linarith
  have hP2 : ‖∫ u in X1..X2, F u‖ + ‖∫ u in -X2..-X1, F u‖ ≤ 2 * (q * X2) := by
    have h := norm_integral_sides_le F hFcont (fun _ => q) hX1 hX12 intervalIntegrable_const
      (fun u h1 h2 => by rw [hnormF]; exact hann u h1 h2)
    refine h.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith
  have hP3 : ‖∫ u in X2..P, F u‖ + ‖∫ u in -P..-X2, F u‖ ≤ 2 * (D / X2) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc X2 P := by
      rw [Set.uIcc_of_le hX2B]
      intro h
      linarith [h.1]
    have h := norm_integral_sides_le F hFcont (fun x => D * x ^ (-2 : ℤ)) hX2.le hX2B
      ((intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul D)
      (fun u h1 h2 => by rw [hnormF]; exact hpow u h1 h2)
    refine h.trans ?_
    have hint : ∫ x in X2..P, x ^ (-2 : ℤ) = X2⁻¹ - P⁻¹ := by
      rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
      norm_num
      ring
    rw [intervalIntegral.integral_const_mul, hint]
    have hPpos : 0 < P := lt_of_lt_of_le hX2 hX2B
    have hPinv : 0 ≤ P⁻¹ := inv_nonneg.mpr hPpos.le
    have hle : D * (X2⁻¹ - P⁻¹) ≤ D * X2⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hD
    rw [div_eq_mul_inv]
    linarith
  have hC : ‖∫ u in -A..A, (F u - G u)‖ ≤ 2 * A * E := by
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -A) (b := A) (f := fun u => F u - G u) (C := E) (by
        intro u hu
        rw [Set.uIoc_of_le (by linarith : -A ≤ A)] at hu
        rw [show F u - G u = Complex.exp (-Y * u * Complex.I) *
            (centeredStepCharFun ν (u / B) ^ k - Complex.exp (-(u : ℂ) ^ 2 / 2)) by
          simp only [F, G]
          rw [mul_sub]
          congr 1
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring]
        rw [norm_mul]
        have he : ‖Complex.exp (-Y * u * Complex.I)‖ = 1 := by
          simp [Complex.norm_exp, Complex.mul_re]
        rw [he, one_mul]
        exact hcentral u (abs_le.mpr ⟨hu.1.le, hu.2⟩))
    have hlen : |A - (-A)| = 2 * A := by
      rw [show A - (-A) = 2 * A by ring, abs_of_nonneg (by linarith)]
    rw [hlen] at hconst
    exact hconst.trans_eq (by ring)
  have hGout : ‖∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u‖ ≤ 2 * Real.exp (-A) :=
    norm_gaussian_complement_le Y 1 A one_pos hA0 (by linarith) (by linarith)
  have hIntGcentral : (∫ u in -A..A, G u) = ∫ u in Set.Ioc (-A) A, G u := by
    rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
  have hGadd : (∫ u in Set.Ioc (-A) A, G u) + ∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u =
      ∫ u : ℝ, G u := integral_add_compl measurableSet_Ioc hG
  have hD7 : (∫ u in -P..P, F u) =
      (∫ u in -P..-X2, F u) + (∫ u in -X2..-X1, F u) + (∫ u in -X1..-A, F u) +
        (∫ u in -A..A, F u) + (∫ u in A..X1, F u) + (∫ u in X1..X2, F u) +
          (∫ u in X2..P, F u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) X2) (hFint X2 P),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) X1) (hFint X1 X2),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) A) (hFint A X1),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) (-A)) (hFint (-A) A),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) (-X1)) (hFint (-X1) (-A)),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) (-X2))
        (hFint (-X2) (-X1))]
  have hCInt : (∫ u in -A..A, (F u - G u)) =
      (∫ u in -A..A, F u) - ∫ u in Set.Ioc (-A) A, G u := by
    rw [intervalIntegral.integral_sub (hFint _ _) hG.intervalIntegrable, hIntGcentral]
  have hreal : B * (sumMeasureZ ν k {z}).toReal - normalDensity 1 Y =
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((∫ u in -P..P, F u) - ∫ u : ℝ, G u)).re := by
    change ((B * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -P..P, F u at hscaled
    have hsre : B * (sumMeasureZ ν k {z}).toReal =
        (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -P..P, F u).re := by
      simpa using congrArg Complex.re hscaled
    rw [normalDensity_eq_integral one_pos Y, hsre]
    simp only [← Complex.ofReal_inv, Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [hreal]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  have hnorm : ‖(((2 * Real.pi : ℝ)⁻¹ : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsplit : (∫ u in -P..P, F u) - ∫ u : ℝ, G u =
      ((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u)) +
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u)) +
          ((∫ u in -X1..-A, F u) + (∫ u in A..X1, F u)) +
            (∫ u in -A..A, (F u - G u)) - ∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u := by
    rw [hCInt, hD7]
    linear_combination hGadd
  rw [hsplit]
  have t1 := norm_add_le (∫ u in -P..-X2, F u) (∫ u in X2..P, F u)
  have t2 := norm_add_le (∫ u in -X2..-X1, F u) (∫ u in X1..X2, F u)
  have t3 := norm_add_le (∫ u in -X1..-A, F u) (∫ u in A..X1, F u)
  have t4 := norm_sub_le (((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u)) +
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u)) +
          ((∫ u in -X1..-A, F u) + (∫ u in A..X1, F u)) +
            (∫ u in -A..A, (F u - G u))) (∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u)
  have t5 := norm_add_le (((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u)) +
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u)) +
          ((∫ u in -X1..-A, F u) + (∫ u in A..X1, F u))) (∫ u in -A..A, (F u - G u))
  have t6 := norm_add_le (((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u)) +
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u)))
          ((∫ u in -X1..-A, F u) + (∫ u in A..X1, F u))
  have t7 := norm_add_le ((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u))
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u))
  linarith

private theorem central_row_bound (ν : PMF ℕ) {n : ℕ} {σ B L A u : ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hB : 0 < B) (hv : stepVariance ν = σ ^ 2)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hL : stepThirdCentralMoment ν ≤ L * σ ^ 3) (hL0 : 0 ≤ L)
    (hκ : σ * Real.sqrt n ≤ 2 * B) (hA : 0 ≤ A) (hu : |u| ≤ A)
    (hn1 : 2 * A ^ 2 ≤ (n : ℝ)) (hn2 : |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 ≤ 2) :
    ‖centeredStepCharFun ν (u / B) ^ n - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤
      8 * L * A ^ 3 * (Real.sqrt n)⁻¹ + 4 * A ^ 4 * ((n : ℝ))⁻¹ +
        |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
  rw [← hsdef] at hκ ⊢
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hN
  have hs2 : s ^ 2 = n := by rw [hsdef]; exact Real.sq_sqrt hN.le
  have hw : |u / B| ≤ A / B := by
    rw [abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right hu hB.le
  have hw2 : (u / B) ^ 2 ≤ (A / B) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hσB : σ / B ≤ 2 / s := by
    rw [div_le_div_iff₀ hB hs]
    linarith
  have hσB0 : 0 ≤ σ / B := by positivity
  set M := stepThirdCentralMoment ν with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef, stepThirdCentralMoment]
    exact integral_nonneg fun x => by positivity
  have hid : σ ^ 2 - B ^ 2 / n = B ^ 2 / n * (σ ^ 2 * n / B ^ 2 - 1) := by
    field_simp
  have hb3 : (n : ℝ) * (|stepVariance ν - B ^ 2 / n| * (u / B) ^ 2) ≤
      |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 := by
    rw [hv, hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < B ^ 2 / n)]
    calc
      (n : ℝ) * (B ^ 2 / n * |σ ^ 2 * n / B ^ 2 - 1| * (u / B) ^ 2) ≤
          n * (B ^ 2 / n * |σ ^ 2 * n / B ^ 2 - 1| * (A / B) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        exact mul_le_mul_of_nonneg_left hw2 (by positivity)
      _ = |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 := by
        field_simp
  have hb2 : (n : ℝ) * (stepVariance ν * (u / B) ^ 2 / 2) ^ 2 ≤ 4 * A ^ 4 * ((n : ℝ))⁻¹ := by
    rw [hv]
    have hσ4 : (σ / B) ^ 4 ≤ (2 / s) ^ 4 := pow_le_pow_left₀ hσB0 hσB 4
    have hbase : σ ^ 2 * (u / B) ^ 2 / 2 ≤ σ ^ 2 * (A / B) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 (sq_nonneg σ)) (by norm_num)
    calc
      (n : ℝ) * (σ ^ 2 * (u / B) ^ 2 / 2) ^ 2 ≤ n * (σ ^ 2 * (A / B) ^ 2 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 2) hN.le
      _ = n * (A ^ 4 * (σ / B) ^ 4 / 4) := by ring
      _ ≤ n * (A ^ 4 * (2 / s) ^ 4 / 4) := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hσ4 (by positivity)) (by norm_num)
      _ = 4 * A ^ 4 * ((n : ℝ))⁻¹ := by
        rw [← hs2]
        field_simp
        ring
  have hb1 : (n : ℝ) * (M * |u / B| ^ 3) ≤ 8 * L * A ^ 3 * s⁻¹ := by
    have hM : M * |u / B| ^ 3 ≤ L * σ ^ 3 * (A / B) ^ 3 :=
      mul_le_mul hL (pow_le_pow_left₀ (abs_nonneg _) hw 3) (by positivity) (by positivity)
    have hσ3 : (σ / B) ^ 3 ≤ (2 / s) ^ 3 := pow_le_pow_left₀ hσB0 hσB 3
    calc
      (n : ℝ) * (M * |u / B| ^ 3) ≤ n * (L * σ ^ 3 * (A / B) ^ 3) :=
        mul_le_mul_of_nonneg_left hM hN.le
      _ = n * (L * A ^ 3 * (σ / B) ^ 3) := by ring
      _ ≤ n * (L * A ^ 3 * (2 / s) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        exact mul_le_mul_of_nonneg_left hσ3 (by positivity)
      _ = 8 * L * A ^ 3 * s⁻¹ := by
        rw [← hs2]
        field_simp
        ring
  have hvu : stepVariance ν * (u / B) ^ 2 / 2 ≤ 1 := by
    rw [hv]
    have hσ2 : (σ / B) ^ 2 ≤ (2 / s) ^ 2 := pow_le_pow_left₀ hσB0 hσB 2
    have e1 : σ ^ 2 * (A / B) ^ 2 = A ^ 2 * (σ / B) ^ 2 := by ring
    have e2 : A ^ 2 * (2 / s) ^ 2 = 4 * A ^ 2 / n := by
      rw [← hs2]
      field_simp
      ring
    have h4 : 4 * A ^ 2 / n ≤ 2 := by
      rw [div_le_iff₀ hN]
      linarith
    have h5 : σ ^ 2 * (u / B) ^ 2 ≤ σ ^ 2 * (A / B) ^ 2 :=
      mul_le_mul_of_nonneg_left hw2 (sq_nonneg σ)
    have h6 : A ^ 2 * (σ / B) ^ 2 ≤ A ^ 2 * (2 / s) ^ 2 :=
      mul_le_mul_of_nonneg_left hσ2 (sq_nonneg A)
    linarith
  have hd : |stepVariance ν - B ^ 2 / n| * (u / B) ^ 2 / 2 ≤ 1 := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h7 : |stepVariance ν - B ^ 2 / n| * (u / B) ^ 2 ≤ 2 := by
      by_contra hcon
      have hcon' := not_le.mp hcon
      have : (n : ℝ) * 2 < n * (|stepVariance ν - B ^ 2 / n| * (u / B) ^ 2) :=
        mul_lt_mul_of_pos_left hcon' hN
      linarith
    linarith
  have htay := norm_centeredStepCharFun_sub_variance ν h1 h2 h3 (u / B)
  rw [← hMdef] at htay
  have hpow := norm_centered_pow_sub_gaussian_pow (centeredStepCharFun ν (u / B)) (u / B)
    (stepVariance ν) (B ^ 2 / n) M n (norm_centeredStepCharFun_le ν _)
    (by rw [hv]; positivity) (by positivity) hvu hd htay
  have hexp : (Complex.exp (-((B ^ 2 / n : ℝ) : ℂ) * ((u / B : ℝ) : ℂ) ^ 2 / 2)) ^ n =
      Complex.exp (-(u : ℂ) ^ 2 / 2) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  rw [hexp] at hpow
  refine hpow.trans ?_
  have hsplit : (n : ℝ) * (M * |u / B| ^ 3 + (stepVariance ν * (u / B) ^ 2 / 2) ^ 2 +
      |stepVariance ν - B ^ 2 / n| * (u / B) ^ 2) =
      n * (M * |u / B| ^ 3) + n * (stepVariance ν * (u / B) ^ 2 / 2) ^ 2 +
        n * (|stepVariance ν - B ^ 2 / n| * (u / B) ^ 2) := by ring
  rw [hsplit]
  linarith

private theorem gauss_row_bound (ν : PMF ℕ) {n : ℕ} {σ B L a u : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hv : stepVariance ν = σ ^ 2)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hL : stepThirdCentralMoment ν ≤ L * σ ^ 3) (hL0 : 0 ≤ L)
    (ha1 : a ≤ 1) (haL : L * a ≤ 1 / 4)
    (hκ : B ^ 2 ≤ 2 * σ ^ 2 * n) (hu : |u| ≤ a * (B / σ)) :
    ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ Real.exp (-(1 / 8) * |u| ^ 2) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = σ * (u / B) := ⟨_, rfl⟩
  have hyabs : |y| ≤ a := by
    rw [hy, abs_mul, abs_of_pos hσ, abs_div, abs_of_pos hB]
    calc
      σ * (|u| / B) ≤ σ * (a * (B / σ) / B) := by gcongr
      _ = a := by field_simp
  have hy2 : y ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) (hyabs.trans ha1) 2
    rwa [sq_abs, one_pow] at h
  have htay := norm_centeredStepCharFun_sub_variance ν h1 h2 h3 (u / B)
  have hvw : stepVariance ν * (u / B) ^ 2 = y ^ 2 := by
    rw [hv, hy]
    ring
  rw [hvw] at htay
  have hM : |u / B| ^ 3 * stepThirdCentralMoment ν ≤ L * |y| ^ 3 := by
    calc
      |u / B| ^ 3 * stepThirdCentralMoment ν ≤ |u / B| ^ 3 * (L * σ ^ 3) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = L * |y| ^ 3 := by
        rw [hy, abs_mul, abs_of_pos hσ]
        ring
  have hnorm1 : ‖(((1 - y ^ 2 / 2 : ℝ)) : ℂ)‖ = 1 - y ^ 2 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hcube : L * |y| ^ 3 ≤ y ^ 2 / 4 := by
    have hy3 : |y| ^ 3 = |y| * y ^ 2 := by
      rw [← sq_abs y]
      ring
    rw [hy3]
    have hLy : L * |y| ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hyabs hL0).trans haL
    nlinarith [sq_nonneg y]
  have hψ : ‖centeredStepCharFun ν (u / B)‖ ≤ Real.exp (-(y ^ 2 / 4)) := by
    have hsub := norm_sub_norm_le (centeredStepCharFun ν (u / B))
      (((1 - y ^ 2 / 2 : ℝ)) : ℂ)
    have hexp := Real.add_one_le_exp (-(y ^ 2 / 4))
    rw [hnorm1] at hsub
    linarith
  have hfin : (n : ℝ) * (-(y ^ 2 / 4)) ≤ -(1 / 8) * |u| ^ 2 := by
    have hyu : y ^ 2 = σ ^ 2 * u ^ 2 / B ^ 2 := by
      rw [hy]
      field_simp
    rw [hyu, sq_abs]
    have hkey : (1 / 8) * u ^ 2 ≤ n * (σ ^ 2 * u ^ 2 / B ^ 2 / 4) := by
      rw [show (n : ℝ) * (σ ^ 2 * u ^ 2 / B ^ 2 / 4) = u ^ 2 * (σ ^ 2 * n) / (4 * B ^ 2) by
        ring]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg u]
    linarith
  calc
    ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ Real.exp (-(y ^ 2 / 4)) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) hψ n
    _ = Real.exp ((n : ℝ) * (-(y ^ 2 / 4))) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-(1 / 8) * |u| ^ 2) := Real.exp_le_exp.mpr hfin

private theorem pow_row_bound {φ : ℝ} {n : ℕ} {σ B C A' α u : ℝ} (hσ : 0 < σ) (hB : 0 < B)
    (hA' : 1 ≤ A') (hCA : C * A' ^ (-α) ≤ 1 / 2) (hαn : 2 ≤ α * n)
    (hy : A' ≤ |σ * (u / B)|) (hφ : φ ≤ C * |σ * (u / B)| ^ (-α)) (hφ0 : 0 ≤ φ) :
    φ ^ n ≤ (1 / 2) ^ n * A' ^ 2 * (B / σ) ^ 2 * |u| ^ (-2 : ℤ) := by
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = |σ * (u / B)| := ⟨_, rfl⟩
  rw [← hYdef] at hy hφ
  have hA'0 : 0 < A' := by linarith
  have hY : 0 < Y := lt_of_lt_of_le hA'0 hy
  have hYA : 1 ≤ Y / A' := (one_le_div hA'0).mpr hy
  have hsplit : Y ^ (-α) = A' ^ (-α) * (Y / A') ^ (-α) := by
    rw [Real.div_rpow hY.le hA'0.le]
    have : A' ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hA'0 _).ne'
    field_simp
  have h1 : φ ≤ 1 / 2 * (Y / A') ^ (-α) := by
    calc
      φ ≤ C * Y ^ (-α) := hφ
      _ = C * A' ^ (-α) * (Y / A') ^ (-α) := by rw [hsplit]; ring
      _ ≤ 1 / 2 * (Y / A') ^ (-α) :=
        mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (by positivity) _)
  have h2 : φ ^ n ≤ (1 / 2) ^ n * (Y / A') ^ (-α * n) := by
    calc
      φ ^ n ≤ (1 / 2 * (Y / A') ^ (-α)) ^ n := pow_le_pow_left₀ hφ0 h1 n
      _ = (1 / 2) ^ n * (Y / A') ^ (-α * n) := by
        rw [mul_pow, ← Real.rpow_natCast ((Y / A') ^ (-α)) n,
          ← Real.rpow_mul (by positivity)]
  have h3 : (Y / A') ^ (-α * n) ≤ (Y / A') ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hYA (by linarith)
  have hu0 : u ≠ 0 := by
    intro h
    rw [hYdef, h] at hY
    simp at hY
  have h4 : (Y / A') ^ (-2 : ℝ) = A' ^ 2 * (B / σ) ^ 2 * |u| ^ (-2 : ℤ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, hYdef, zpow_neg, abs_mul,
      abs_of_pos hσ, abs_div, abs_of_pos hB]
    have hu' : |u| ≠ 0 := abs_ne_zero.mpr hu0
    simp only [zpow_ofNat]
    field_simp
  calc
    φ ^ n ≤ (1 / 2) ^ n * (Y / A') ^ (-α * n) := h2
    _ ≤ (1 / 2) ^ n * (Y / A') ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 / 2) ^ n * A' ^ 2 * (B / σ) ^ 2 * |u| ^ (-2 : ℤ) := by
      rw [h4]
      ring

private theorem tendsto_sqrt_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => Real.sqrt n * q ^ n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by rwa [abs_of_nonneg hq0])
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt n ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr h1)
  simpa using mul_le_mul_of_nonneg_right hs (pow_nonneg hq0 n)

private theorem residual_row_error_lt (ν : PMF ℕ) {n : ℕ} (z : ℤ)
    {σ Bn L a A' Cp q0 A ε α : ℝ}
    (hα : 0 < α) (hn1 : 1 ≤ n) (hσn : 0 < σ) (hσdef : σ = Real.sqrt (stepVariance ν))
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3' : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hLn : stepThirdCentralMoment ν ≤ L * σ ^ 3) (hL0 : 0 < L)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (haL : L * a ≤ 1 / 4)
    (hA'1 : 1 ≤ A') (hCA : Cp * A' ^ (-α) ≤ 1 / 2) (hq00 : 0 ≤ q0) (hA8 : 8 ≤ A)
    (hannn : ∀ s : ℝ, a ≤ |s| → |s| ≤ A' → ‖stepCharFun ν (s / σ)‖ ≤ q0)
    (hptn : ∀ s : ℝ, 1 ≤ |s| → |s| ≤ Real.pi * σ →
      ‖stepCharFun ν (s / σ)‖ ≤ Cp * |s| ^ (-α))
    (hrn : Bn / (σ * Real.sqrt n) ∈ Set.Ioo (1 / 2 : ℝ) 2)
    (hκn : 1 / 2 < σ ^ 2 * n / Bn ^ 2)
    (hd2n : |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2 < 2)
    (hEn : (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ +
      4 * A ^ 4 * ((n : ℝ))⁻¹ + |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2)) < ε / 4)
    (hQn : (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * q0 ^ n) < ε / 4)
    (hHn : (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * (1 / 2) ^ n) < ε / 4)
    (hAε : (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) < ε / 4)
    (hσA : A' / Real.pi ≤ σ) (hsqA : 2 * A / a ≤ Real.sqrt n)
    (hnbig : ⌈2 * A ^ 2 + 2 / α⌉₊ ≤ n) :
    |Bn * (sumMeasureZ ν n {z}).toReal -
      normalDensity 1 (((z : ℝ) - (n : ℝ) * stepMean ν) / Bn)| < ε := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hN
  have hσsq : 0 < σ * Real.sqrt (n : ℝ) := mul_pos hσn hsq
  have hBpos : 0 < Bn := by
    have h' : 0 < Bn / (σ * Real.sqrt (n : ℝ)) := by linarith only [hrn.1]
    exact (div_pos_iff_of_pos_right hσsq).mp h'
  have hv0 : 0 < stepVariance ν := by
    rw [hσdef] at hσn
    exact Real.sqrt_pos.mp hσn
  have hv : stepVariance ν = σ ^ 2 := by
    rw [hσdef]
    exact (Real.sq_sqrt hv0.le).symm
  have hA'0 : 0 < A' := by linarith only [hA'1]
  have hκle : σ * Real.sqrt n ≤ 2 * Bn := by
    have h := hrn.1
    rw [lt_div_iff₀ hσsq] at h
    linarith only [h]
  have hBle : Bn ^ 2 ≤ 2 * σ ^ 2 * n := by
    have h := hκn
    rw [lt_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hBσ : Bn / σ ≤ 2 * Real.sqrt n := by
    have h := hrn.2
    rw [div_lt_iff₀ hσsq] at h
    rw [div_le_iff₀ hσn]
    linarith only [h]
  have hBσ' : Real.sqrt n / 2 ≤ Bn / σ := by
    rw [div_le_div_iff₀ (by norm_num) hσn]
    linarith only [hκle]
  have hnbig' : 2 * A ^ 2 + 2 / α ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnbig)
  have hαpos : 0 ≤ 2 / α := by positivity
  have hnA : 2 * A ^ 2 ≤ (n : ℝ) := by linarith only [hnbig', hαpos]
  have hαn : 2 ≤ α * n := by
    have h : 2 / α ≤ n := by linarith only [hnbig', sq_nonneg A]
    rw [div_le_iff₀ hα] at h
    linarith only [h]
  have hA'σ : A' ≤ σ * Real.pi := (div_le_iff₀ Real.pi_pos).mp hσA
  have hAX1 : A ≤ a * (Bn / σ) := by
    have h := (div_le_iff₀ ha0).mp hsqA
    calc
      A ≤ a * (Real.sqrt n / 2) := by linarith only [h]
      _ ≤ a * (Bn / σ) := mul_le_mul_of_nonneg_left hBσ' ha0.le
  have hX12 : a * (Bn / σ) ≤ A' * (Bn / σ) :=
    mul_le_mul_of_nonneg_right (ha1.trans hA'1) (by positivity)
  have hX2B : A' * (Bn / σ) ≤ Bn * Real.pi := by
    calc
      A' * (Bn / σ) ≤ (σ * Real.pi) * (Bn / σ) :=
        mul_le_mul_of_nonneg_right hA'σ (by positivity)
      _ = Bn * Real.pi := by field_simp
  let y := ((z : ℝ) - (n : ℝ) * stepMean ν) / Bn
  have hbound := abs_scaled_sub_normalDensity_le_pieces ν (k := n) z
    y Bn A (a * (Bn / σ)) (A' * (Bn / σ))
    (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ + 4 * A ^ 4 * ((n : ℝ))⁻¹ +
      |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2) (q0 ^ n) ((1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2)
    hA8 hAX1 hX12 hX2B (pow_nonneg hq00 n) (by positivity)
    (fun u hu => central_row_bound ν hn1 hσn hBpos hv h1 h2 h3' hLn hL0.le hκle
      (by linarith only [hA8]) hu hnA (le_of_lt hd2n))
    (fun u _ hu2 => gauss_row_bound ν hσn hBpos hv h1 h2 h3' hLn hL0.le ha1 haL hBle hu2)
    (fun u hu1 hu2 => by
      have hy1 : a ≤ |σ * (u / Bn)| := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          a = σ * (a * (Bn / σ) / Bn) := by field_simp
          _ ≤ σ * (|u| / Bn) := by gcongr
      have hy2 : |σ * (u / Bn)| ≤ A' := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          σ * (|u| / Bn) ≤ σ * (A' * (Bn / σ) / Bn) := by gcongr
          _ = A' := by field_simp
      have heq : u / Bn = σ * (u / Bn) / σ := by field_simp
      have h := hannn _ hy1 hy2
      rw [← heq] at h
      rw [norm_centeredStepCharFun]
      exact pow_le_pow_left₀ (norm_nonneg _) h n)
    (fun u hu1 hu2 => by
      have hy1 : A' ≤ |σ * (u / Bn)| := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          A' = σ * (A' * (Bn / σ) / Bn) := by field_simp
          _ ≤ σ * (|u| / Bn) := by gcongr
      have hy2 : |σ * (u / Bn)| ≤ Real.pi * σ := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          σ * (|u| / Bn) ≤ σ * (Bn * Real.pi / Bn) := by gcongr
          _ = Real.pi * σ := by field_simp
      have heq : u / Bn = σ * (u / Bn) / σ := by field_simp
      have h := hptn _ (hA'1.trans hy1) hy2
      rw [← heq, ← norm_centeredStepCharFun] at h
      exact pow_row_bound hσn hBpos hA'1 hCA hαn hy1 h (norm_nonneg _))
    (by simpa only [y, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using scaled_atom_real ν hBpos n z)
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hBσ0 : 0 < Bn / σ := by positivity
  have hS3 : (2 * Real.pi)⁻¹ * (2 * (q0 ^ n * (A' * (Bn / σ)))) ≤
      (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * q0 ^ n) := by
    have hq : 0 ≤ q0 ^ n := pow_nonneg hq00 n
    have h : 2 * (q0 ^ n * (A' * (Bn / σ))) ≤ 4 * A' * (Real.sqrt n * q0 ^ n) := by
      have h' := mul_le_mul_of_nonneg_left hBσ (mul_nonneg hq hA'0.le)
      linarith only [h']
    calc
      _ ≤ (2 * Real.pi)⁻¹ * (4 * A' * (Real.sqrt n * q0 ^ n)) :=
        mul_le_mul_of_nonneg_left h hpi.le
      _ = _ := by ring
  have hS4 : (2 * Real.pi)⁻¹ *
      (2 * ((1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2 / (A' * (Bn / σ)))) ≤
      (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * (1 / 2) ^ n) := by
    have heq : (1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2 / (A' * (Bn / σ)) =
        (1 / 2) ^ n * A' * (Bn / σ) := by
      field_simp
    rw [heq]
    have hh : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have h : 2 * ((1 / 2) ^ n * A' * (Bn / σ)) ≤ 4 * A' * (Real.sqrt n * (1 / 2) ^ n) := by
      have h' := mul_le_mul_of_nonneg_left hBσ (mul_nonneg hh hA'0.le)
      linarith only [h']
    calc
      _ ≤ (2 * Real.pi)⁻¹ * (4 * A' * (Real.sqrt n * (1 / 2) ^ n)) :=
        mul_le_mul_of_nonneg_left h hpi.le
      _ = _ := by ring
  calc
    _ ≤ _ := hbound
    _ = (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ +
          4 * A ^ 4 * ((n : ℝ))⁻¹ + |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2)) +
        (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) +
        (2 * Real.pi)⁻¹ * (2 * (q0 ^ n * (A' * (Bn / σ)))) +
        (2 * Real.pi)⁻¹ * (2 * ((1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2 / (A' * (Bn / σ)))) := by
      ring
    _ < ε := by linarith only [hEn, hAε, hS3, hS4, hQn, hHn]

private lemma weightPGF_stepWeights_hasSum (μ : PMF ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius (stepWeights μ) = ENNReal.ofReal ρ) :
    ∀ z : ℂ, ‖z‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * z ^ j) (weightPGF (stepWeights μ) z) := by
  intro z hz
  have h := weightPGF_hasSum_real (stepWeights μ) hρ hrad z hz
  have hcoeff (j : ℕ) : ((stepWeights μ j : NNReal) : ℂ) = ((μ j).toReal : ℂ) := by
    rw [Complex.ofReal_inj]
    simp only [stepWeights]
    rw [← ENNReal.coe_toReal (μ j).toNNReal]
    congr 1
    exact ENNReal.coe_toNNReal (PMF.apply_ne_top μ j)
  have hfun : (fun j : ℕ => ((μ j).toReal : ℂ) * z ^ j) =
      (fun j : ℕ => ((stepWeights μ j : NNReal) : ℂ) * z ^ j) := by
    funext j
    rw [hcoeff]
  rw [hfun]
  exact h

private lemma largeEndpoint_asymp_bounds {w : ℕ → NNReal} {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z : ℂ, 0 < z.re → ‖z‖ < r → ‖(ρ : ℂ) - z‖ < ρ →
      (1 - ε) * (c * ‖z‖ ^ (-α)) ≤ ‖weightPGF w ((ρ : ℂ) - z)‖ ∧
      ‖weightPGF w ((ρ : ℂ) - z)‖ ≤ (1 + ε) * (c * ‖z‖ ^ (-α)) := by
  rcases hG with ⟨hρ, hc, hα, hrad, hbound, hasymp⟩
  obtain ⟨δ, hδ0, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hasymp) ε hε
  refine ⟨δ, hδ0, fun z hzre hzr hzmem => ?_⟩
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hzre
    simp at hzre
  have hdist : dist (weightPGF w ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))) 1 < ε :=
    hδ hzmem (by simpa [dist_zero_right] using hzr)
  rw [dist_eq_norm] at hdist
  have hnorm : ‖((c : ℂ) * z ^ (-(α : ℂ)))‖ = c * ‖z‖ ^ (-α) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  have hzcp : z ^ (-(α : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hz0]
    exact Complex.exp_ne_zero _
  have hden : 0 < c * ‖z‖ ^ (-α) :=
    mul_pos hc (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _)
  set ratio := weightPGF w ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))
  have hup_ratio : ‖ratio‖ ≤ 1 + ε := by
    have h := norm_sub_norm_le ratio 1
    rw [norm_one] at h
    have hdist' : ‖ratio - 1‖ < ε := hdist
    linarith
  have hlow_ratio : 1 - ε ≤ ‖ratio‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ratio
    rw [norm_one, norm_sub_rev] at h
    have hdist' : ‖ratio - 1‖ < ε := hdist
    linarith
  have hG_norm : ‖weightPGF w ((ρ : ℂ) - z)‖ =
      ‖weightPGF w ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))‖ * (c * ‖z‖ ^ (-α)) := by
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hdenC : (c : ℂ) * z ^ (-(α : ℂ)) ≠ 0 := mul_ne_zero hc0 hzcp
    have heq : weightPGF w ((ρ : ℂ) - z) =
        (weightPGF w ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ)))) * ((c : ℂ) * z ^ (-(α : ℂ))) := by
      rw [div_mul_cancel₀ _ hdenC]
    conv_lhs => rw [heq]
    rw [norm_mul, hnorm]
  rw [hG_norm]
  constructor <;> nlinarith

private theorem exp_log_mul_natCast {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Real.exp (Real.log b * (j : ℝ)) = b ^ j := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hb]

private theorem tiltMass_eq_tsum_natPower (μ : PMF ℕ) {b : ℝ} (hb : 0 < b) :
    tiltMass μ (Real.log b) = ∑' j : ℕ, (μ j).toReal * b ^ j := by
  unfold tiltMass
  apply tsum_congr
  intro j
  rw [exp_log_mul_natCast hb]
  ring

private theorem stepMean_tilt_eq_natPower (μ : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepMean (tiltedStepLaw μ (Real.log b) hθ) =
      (∑' j : ℕ, (j : ℝ) * (μ j).toReal * b ^ j) /
        (∑' j : ℕ, (μ j).toReal * b ^ j) := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw, tiltMass_eq_tsum_natPower μ hb]
  congr 2
  funext j
  rw [exp_log_mul_natCast hb]
  ring

private theorem summable_firstMoment_natPower (μ : PMF ℕ) (G : ℂ → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    {b : ℝ} (hb : 0 < b) (hbρ : b < ρ) :
    Summable (fun j : ℕ => (j : ℝ) * (μ j).toReal * b ^ j) := by
  have h := hasSum_descFactorial_real_of_hasSum_ball
    (fun j => (μ j).toReal) G hρ hF hb hbρ 1
  have hs := h.summable
  simpa using hs

private theorem exists_stepMean_bound_of_lt_radius (μ : PMF ℕ) (G : ℂ → ℂ) {ρ q : ℝ}
    (hρ : 0 < ρ) (hq : 0 ≤ q) (hqρ : q < ρ)
    (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w)) :
    ∃ M : ℝ, ∀ b : ℝ, 0 < b → b ≤ q →
      ∀ hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal),
        stepMean (tiltedStepLaw μ (Real.log b) hθ) ≤ M := by
  let r : ℝ := (q + ρ) / 2
  have hqr : q < r := by dsimp [r]; linarith
  have hrρ : r < ρ := by dsimp [r]; linarith
  have hr : 0 < r := hq.trans_lt hqr
  have hex : ∃ k, μ k ≠ 0 := by
    by_contra h
    push Not at h
    have hm := μ.tsum_coe
    simp [h] at hm
  let k₀ : ℕ := Nat.find hex
  have hk₀ : μ k₀ ≠ 0 := Nat.find_spec hex
  have hm : ∀ j < k₀, μ j = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
  have hk₀r : 0 < (μ k₀).toReal := ENNReal.toReal_pos hk₀ (PMF.apply_ne_top μ k₀)
  let M : ℝ := ∑' j : ℕ, (j : ℝ) * (μ j).toReal * r ^ j / (r ^ k₀ * (μ k₀).toReal)
  have hNr : Summable (fun j : ℕ => (j : ℝ) * (μ j).toReal * r ^ j) :=
    summable_firstMoment_natPower μ G hρ hF hr hrρ
  have hM : Summable (fun j : ℕ =>
      (j : ℝ) * (μ j).toReal * r ^ j / (r ^ k₀ * (μ k₀).toReal)) := hNr.div_const _
  refine ⟨M, fun b hb hbq hθ => ?_⟩
  let Z : ℝ := ∑' j : ℕ, (μ j).toReal * b ^ j
  let N : ℝ := ∑' j : ℕ, (j : ℝ) * (μ j).toReal * b ^ j
  have hNb : Summable (fun j : ℕ => (j : ℝ) * (μ j).toReal * b ^ j) :=
    summable_firstMoment_natPower μ G hρ hF hb (hbq.trans_lt hqρ)
  have hbρ : b < ρ := hbq.trans_lt hqρ
  have hsC : Summable (fun j : ℕ => ((μ j).toReal : ℂ) * (b : ℂ) ^ j) :=
    (hF (b : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg hb.le] using hbρ)).summable
  have hsR : Summable (fun j : ℕ => (μ j).toReal * b ^ j) :=
    Complex.summable_ofReal.mp (by simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hsC)
  have hlower : b ^ k₀ * (μ k₀).toReal ≤ Z := by
    have hle := hsR.le_tsum k₀
      (fun j _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hb.le j))
    simpa [Z, mul_comm] using hle
  have hZ : 0 < Z := (mul_pos (pow_pos hb k₀) hk₀r).trans_le hlower
  rw [stepMean_tilt_eq_natPower μ hb hθ]
  change N / Z ≤ M
  rw [show N / Z = ∑' j : ℕ, ((j : ℝ) * (μ j).toReal * b ^ j) / Z by
    exact tsum_div_const.symm]
  calc
    (∑' j : ℕ, ((j : ℝ) * (μ j).toReal * b ^ j) / Z) ≤
        ∑' j : ℕ, (j : ℝ) * (μ j).toReal * r ^ j / (r ^ k₀ * (μ k₀).toReal) := by
      apply (hNb.div_const Z).tsum_le_tsum _ hM
      intro j
      by_cases hjk : j < k₀
      · rw [hm j hjk]
        simp only [ENNReal.toReal_zero, mul_zero, zero_mul, zero_div, le_refl]
      · have hkj : k₀ ≤ j := Nat.le_of_not_gt hjk
        calc
          ((j : ℝ) * (μ j).toReal * b ^ j) / Z ≤
              ((j : ℝ) * (μ j).toReal * b ^ j) / (b ^ k₀ * (μ k₀).toReal) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlower
          _ = (j : ℝ) * (μ j).toReal * b ^ (j - k₀) / (μ k₀).toReal := by
            have hbj : b ^ j = b ^ (j - k₀) * b ^ k₀ := by
              rw [← pow_add]
              congr 1
              omega
            rw [hbj]
            field_simp [hk₀r.ne', pow_ne_zero k₀ hb.ne']
          _ ≤ (j : ℝ) * (μ j).toReal * r ^ (j - k₀) / (μ k₀).toReal := by
            gcongr
            exact hbq.trans hqr.le
          _ = (j : ℝ) * (μ j).toReal * r ^ j / (r ^ k₀ * (μ k₀).toReal) := by
            have hrj : r ^ j = r ^ (j - k₀) * r ^ k₀ := by
              rw [← pow_add]
              congr 1
              omega
            rw [hrj]
            field_simp [hk₀r.ne', pow_ne_zero k₀ hr.ne']
    _ = M := rfl

private theorem tendsto_tilt_toRadius_of_tendsto_mean_atTop (μ : PMF ℕ) (G : ℂ → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (b : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hm : Tendsto (fun n => stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n))
      atTop atTop) : Tendsto b atTop (𝓝[Set.Iio ρ] ρ) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, hb.mp (Eventually.of_forall fun n hn => hn.2)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q : ℝ := max 0 (ρ - ε / 2)
  have hqρ : q < ρ := max_lt hρ (by linarith)
  obtain ⟨M, hM⟩ := exists_stepMean_bound_of_lt_radius μ G hρ (le_max_left _ _) hqρ hF
  filter_upwards [hb, hm.eventually (eventually_gt_atTop M)] with n hn hmn
  have hqb : q < b n := by
    by_contra hnot
    have hbq : b n ≤ q := le_of_not_gt hnot
    exact (not_lt_of_ge (hM (b n) hn.1 hbq (hθ n))) hmn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hn.2, hqb, le_max_right 0 (ρ - ε / 2)], by linarith [hn.2]⟩

private noncomputable abbrev tiltRow (μ : PMF ℕ) (b : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (n : ℕ) : PMF ℕ :=
  tiltedStepLaw μ (Real.log (b n)) (hθ n)

private noncomputable abbrev tiltSigma (μ : PMF ℕ) (b : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (n : ℕ) : ℝ :=
  Real.sqrt (stepVariance (tiltRow μ b hθ n))

private theorem ofReal_eq_tiltMass (μ : PMF ℕ) (G : ℂ → ℂ) {ρ b : ℝ}
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : 0 < b) (hbρ : b < ρ) :
    G (b : ℂ) = (tiltMass μ (Real.log b) : ℂ) := by
  have hw : ‖(b : ℂ)‖ < ρ := by rwa [Complex.norm_real, Real.norm_of_nonneg hb.le]
  rw [tiltMass_eq_tsum_natPower μ hb, Complex.ofReal_tsum, ← (hF _ hw).tsum_eq]
  apply tsum_congr
  intro j
  push_cast
  ring

private theorem stepCharFun_tilt_eq (μ : PMF ℕ) (G : ℂ → ℂ) {ρ b : ℝ}
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : 0 < b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) (t : ℝ) :
    stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t =
      G ((b : ℂ) * Complex.exp (t * Complex.I)) / G (b : ℂ) := by
  have hw : ‖(b : ℂ) * Complex.exp (t * Complex.I)‖ < ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hb.le]
    exact hbρ
  rw [stepCharFun_apply_tsum, ofReal_eq_tiltMass μ G hF hb hbρ, ← (hF _ hw).tsum_eq,
    div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro j
  rw [tiltedStepLaw_apply_toReal, exp_log_mul_natCast hb, mul_pow, ← Complex.exp_nat_mul]
  have he : (j : ℂ) * ((t : ℂ) * Complex.I) = (t : ℂ) * ((j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  push_cast
  ring
private theorem norm_sq_radius_sub_exp (ρ b t : ℝ) :
    ‖(ρ : ℂ) - (b : ℂ) * Complex.exp (t * Complex.I)‖ ^ 2 =
      (ρ - b) ^ 2 + 2 * ρ * b * (1 - Real.cos t) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_sub]
  linear_combination (b ^ 2) * Real.sin_sq_add_cos_sq t

private theorem two_mul_sq_div_pi_sq_le (ρ b t : ℝ) (hρ : 0 < ρ) (hb : ρ / 2 ≤ b)
    (ht : |t| ≤ Real.pi) :
    2 * ρ ^ 2 * t ^ 2 / Real.pi ^ 2 ≤ 2 * ρ * b * (1 - Real.cos t) := by
  have hcos : 2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
    linarith [Real.cos_le_one_sub_mul_cos_sq ht]
  have hρb : ρ * ρ ≤ 2 * ρ * b := by nlinarith
  calc
    2 * ρ ^ 2 * t ^ 2 / Real.pi ^ 2 = ρ * ρ * (2 / Real.pi ^ 2 * t ^ 2) := by ring
    _ ≤ 2 * ρ * b * (2 / Real.pi ^ 2 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hρb (by positivity)
    _ ≤ 2 * ρ * b * (1 - Real.cos t) :=
      mul_le_mul_of_nonneg_left hcos (by nlinarith)

private theorem tendsto_delta_nhdsGT {b : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ)) :
    Tendsto (fun n => 1 - b n / ρ) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.div_const ρ)
    simpa [div_self hρ.ne'] using h
  · filter_upwards [hb] with n hn
    have : b n / ρ < 1 := (div_lt_one hρ).mpr hn.2
    exact Set.mem_Ioi.mpr (by linarith)

private theorem tendsto_sigma_mul_delta {σ δ : ℕ → ℝ} {α : ℝ}
    (hσ : σ ~[atTop] (fun n => Real.sqrt α / δ n)) (hδ : ∀ᶠ n in atTop, δ n ≠ 0) :
    Tendsto (fun n => σ n * δ n) atTop (𝓝 (Real.sqrt α)) := by
  have h := hσ.mul (Asymptotics.IsEquivalent.refl (u := δ) (l := atTop))
  have h' : (σ * δ) ~[atTop] (fun _ => Real.sqrt α) := by
    apply h.congr_right
    filter_upwards [hδ] with n hn
    simp only [Pi.mul_apply]
    field_simp
  exact h'.tendsto_const

private theorem tendsto_sigma_atTop {σ δ : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hσ : σ ~[atTop] (fun n => Real.sqrt α / δ n)) (hδ : Tendsto δ atTop (𝓝[>] 0)) :
    Tendsto σ atTop atTop := by
  apply hσ.symm.tendsto_atTop
  have h := (tendsto_inv_nhdsGT_zero.comp hδ).const_mul_atTop (Real.sqrt_pos.mpr hα)
  simpa [div_eq_mul_inv, Function.comp_def] using h

private theorem integrable_tilt_pow (μ : PMF ℕ) (G : ℂ → ℂ) {ρ b : ℝ}
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : 0 < b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) (p : ℕ) :
    Integrable (fun j : ℕ => (j : ℝ) ^ p) (tiltedStepLaw μ (Real.log b) hθ).toMeasure := by
  rw [integrable_pmf_iff]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (b + ρ) / 2 := ⟨_, rfl⟩
  have hbr : b < r := by rw [hr]; linarith
  have hrρ : r < ρ := by rw [hr]; linarith
  have hr0 : 0 < r := hb.trans hbr
  have hγ : 0 < Real.log (r / b) := Real.log_pos ((one_lt_div hb).mpr hbr)
  have hsr : Summable (fun j : ℕ => (μ j).toReal * r ^ j) := by
    have hsC := (hF (r : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg hr0.le])).summable
    exact Complex.summable_ofReal.mp
      (by simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hsC)
  have hZ : 0 ≤ tiltMass μ (Real.log b) :=
    tsum_nonneg (fun j => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
  apply Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((hsr.mul_left (polynomialExpFactor p (Real.log (r / b)))).div_const
      (tiltMass μ (Real.log b)))
  rw [tiltedStepLaw_apply_toReal, exp_log_mul_natCast hb,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ p), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hZ
  have hpoly := polynomial_mul_exp_le p hγ j
  have hexp : Real.exp (Real.log (r / b) * (j : ℝ)) = (r / b) ^ j := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (div_pos hr0 hb)]
  rw [hexp] at hpoly
  calc
    b ^ j * (μ j).toReal * (j : ℝ) ^ p ≤
        b ^ j * (μ j).toReal * (polynomialExpFactor p (Real.log (r / b)) * (r / b) ^ j) := by
      gcongr
    _ = polynomialExpFactor p (Real.log (r / b)) * ((μ j).toReal * r ^ j) := by
      rw [div_pow]
      field_simp

private theorem exists_third_bound (μ : PMF ℕ) (G : ℂ → ℂ) {ρ α ℓ : ℝ} {b : ℕ → ℝ}
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hσpos : ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n)
    (hm1 : Tendsto (fun n => stepMean (tiltRow μ b hθ n) / tiltSigma μ b hθ n) atTop
      (𝓝 (Real.sqrt α)))
    (hm2 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 2 /
      stepVariance (tiltRow μ b hθ n)) atTop (𝓝 (α + 1)))
    (hm3 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 3 /
      tiltSigma μ b hθ n ^ 3) atTop (𝓝 ℓ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop,
      stepThirdCentralMoment (tiltRow μ b hθ n) ≤ L * tiltSigma μ b hθ n ^ 3 := by
  have hT := (hm3.add ((hm1.const_mul 3).mul hm2)).add ((hm1.pow 3).const_mul 4)
  refine ⟨max (ℓ + 3 * Real.sqrt α * (α + 1) + 4 * Real.sqrt α ^ 3 + 1) 1,
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  filter_upwards [hb, hσpos, hT.eventually_lt_const (lt_add_one _)] with n hbn hσ hTn
  set ν := tiltRow μ b hθ n with hνdef
  set σ := tiltSigma μ b hθ n with hσdef
  have hv0 : 0 < stepVariance ν := by
    have : 0 < Real.sqrt (stepVariance ν) := hσ
    exact Real.sqrt_pos.mp this
  have hv : stepVariance ν = σ ^ 2 := by
    rw [hσdef]
    exact (Real.sq_sqrt hv0.le).symm
  have h1 := integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 1
  have h2 := integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 2
  have h3 := integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 3
  have hthird := stepThirdCentralMoment_le ν h1 h2 h3
  rw [stepRawMoment_one] at hthird
  have key : stepRawMoment ν 3 + 3 * stepMean ν * stepRawMoment ν 2 +
      3 * stepMean ν ^ 2 * stepMean ν + stepMean ν ^ 3 =
      σ ^ 3 * (stepRawMoment ν 3 / σ ^ 3 +
        3 * (stepMean ν / σ) * (stepRawMoment ν 2 / stepVariance ν) +
          4 * (stepMean ν / σ) ^ 3) := by
    rw [hv]
    field_simp
    ring
  rw [key] at hthird
  have hTle := hTn.le.trans (le_max_left _ (1 : ℝ))
  exact hthird.trans ((mul_le_mul_of_nonneg_left hTle (by positivity)).trans_eq (mul_comm _ _))


private theorem norm_stepCharFun_tilt_le (μ : PMF ℕ) {ρ c α ε r b t : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε < 1) (hr0 : 0 < r)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j)
      (weightPGF (stepWeights μ) w))
    (hr : ∀ z : ℂ, 0 < z.re → ‖z‖ < r → ‖(ρ : ℂ) - z‖ < ρ →
      (1 - ε) * (c * ‖z‖ ^ (-α)) ≤ ‖weightPGF (stepWeights μ) ((ρ : ℂ) - z)‖ ∧
        ‖weightPGF (stepWeights μ) ((ρ : ℂ) - z)‖ ≤ (1 + ε) * (c * ‖z‖ ^ (-α)))
    (hb : ρ / 2 ≤ b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal))
    (ht : |t| ≤ Real.pi) (hsmall : (ρ - b) ^ 2 + ρ ^ 2 * t ^ 2 < r ^ 2) :
    ‖stepCharFun (tiltedStepLaw μ (Real.log b) hθ) t‖ ≤
      (1 + ε) / (1 - ε) *
        (1 + 2 * ρ ^ 2 * t ^ 2 / (Real.pi ^ 2 * (ρ - b) ^ 2)) ^ (-α / 2) := by
  have hρ : 0 < ρ := by linarith
  have hb0 : 0 < b := by linarith
  have hδ : 0 < ρ - b := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (ρ : ℂ) - (b : ℂ) * Complex.exp (t * Complex.I) := ⟨_, rfl⟩
  have hzre : 0 < z.re := by
    rw [hz]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
    nlinarith [Real.cos_le_one t]
  have hzsq : ‖z‖ ^ 2 = (ρ - b) ^ 2 + 2 * ρ * b * (1 - Real.cos t) := by
    rw [hz]
    exact norm_sq_radius_sub_exp ρ b t
  have hcos1 : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hzr : ‖z‖ < r := by
    have hlt : ‖z‖ ^ 2 < r ^ 2 := by
      rw [hzsq]
      have hρbt : 2 * ρ * b * (1 - Real.cos t) ≤ ρ ^ 2 * t ^ 2 := by
        have h2 : 2 * ρ * b * (1 - Real.cos t) ≤ 2 * ρ * b * (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hcos1 (by positivity)
        have h3 : 2 * ρ * b * (t ^ 2 / 2) ≤ ρ ^ 2 * t ^ 2 := by
          have : ρ * b ≤ ρ * ρ := mul_le_mul_of_nonneg_left hbρ.le hρ.le
          nlinarith [sq_nonneg t]
        linarith
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hr0.le hlt
  have hz0r : ρ - b < r := by
    have hlt : (ρ - b) ^ 2 < r ^ 2 := by nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg t)]
    exact lt_of_pow_lt_pow_left₀ 2 hr0.le hlt
  have hz0norm : ‖((ρ - b : ℝ) : ℂ)‖ = ρ - b := by
    rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hz0mem : ‖(ρ : ℂ) - ((ρ - b : ℝ) : ℂ)‖ < ρ := by
    have heq : (ρ : ℂ) - ((ρ - b : ℝ) : ℂ) = (b : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hb0.le]
    exact hbρ
  have hzmem : ‖(ρ : ℂ) - z‖ < ρ := by
    rw [hz, sub_sub_cancel, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hb0.le]
    exact hbρ
  obtain ⟨hlow0, -⟩ := hr ((ρ - b : ℝ) : ℂ) (by simpa using hδ) (by rw [hz0norm]; exact hz0r) hz0mem
  obtain ⟨-, hupz⟩ := hr z hzre hzr hzmem
  have hGb : weightPGF (stepWeights μ) ((ρ : ℂ) - ((ρ - b : ℝ) : ℂ)) =
      weightPGF (stepWeights μ) (b : ℂ) := by
    congr 1
    push_cast
    ring
  have hGw : weightPGF (stepWeights μ) ((ρ : ℂ) - z) =
      weightPGF (stepWeights μ) ((b : ℂ) * Complex.exp (t * Complex.I)) := by
    rw [hz, sub_sub_cancel]
  rw [hGb, hz0norm] at hlow0
  rw [hGw] at hupz
  rw [stepCharFun_tilt_eq μ (weightPGF (stepWeights μ)) hF hb0 hbρ hθ t, norm_div]
  have hpos0 : 0 < (1 - ε) * (c * (ρ - b) ^ (-α)) :=
    mul_pos h1ε (mul_pos hc (Real.rpow_pos_of_pos hδ _))
  have hGbpos : 0 < ‖weightPGF (stepWeights μ) (b : ℂ)‖ := hpos0.trans_le hlow0
  rw [div_le_iff₀ hGbpos]
  set X : ℝ := 1 + 2 * ρ ^ 2 * t ^ 2 / (Real.pi ^ 2 * (ρ - b) ^ 2) with hXdef
  have hX : 0 < X := by positivity
  have hD2 : 0 < (ρ - b) ^ 2 := pow_pos hδ 2
  have hQ : X ≤ ‖z‖ ^ 2 / (ρ - b) ^ 2 := by
    rw [hXdef, hzsq, add_div, div_self hD2.ne', ← div_div]
    exact (add_le_add_iff_left 1).mpr (div_le_div_of_nonneg_right
      (two_mul_sq_div_pi_sq_le ρ b t hρ hb ht) hD2.le)
  have hsplit : ‖z‖ ^ 2 = (ρ - b) ^ 2 * (‖z‖ ^ 2 / (ρ - b) ^ 2) := by
    field_simp
  have hzpow : ‖z‖ ^ (-α) = (ρ - b) ^ (-α) * (‖z‖ ^ 2 / (ρ - b) ^ 2) ^ (-α / 2) := by
    have e1 : ‖z‖ ^ (-α) = (‖z‖ ^ 2) ^ (-α / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast
      ring
    have e2 : (ρ - b) ^ (-α) = ((ρ - b) ^ 2) ^ (-α / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      congr 1
      push_cast
      ring
    rw [e1, e2, ← Real.mul_rpow (by positivity) (by positivity), ← hsplit]
  have hpowle : (‖z‖ ^ 2 / (ρ - b) ^ 2) ^ (-α / 2) ≤ X ^ (-α / 2) :=
    Real.rpow_le_rpow_of_nonpos hX hQ (by linarith)
  calc
    ‖weightPGF (stepWeights μ) ((b : ℂ) * Complex.exp (t * Complex.I))‖ ≤
        (1 + ε) * (c * ‖z‖ ^ (-α)) := hupz
    _ = (1 + ε) * (c * ((ρ - b) ^ (-α) * (‖z‖ ^ 2 / (ρ - b) ^ 2) ^ (-α / 2))) := by
      rw [hzpow]
    _ ≤ (1 + ε) * (c * ((ρ - b) ^ (-α) * X ^ (-α / 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact mul_le_mul_of_nonneg_left hpowle (Real.rpow_nonneg hδ.le _)
    _ = (1 + ε) / (1 - ε) * X ^ (-α / 2) * ((1 - ε) * (c * (ρ - b) ^ (-α))) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h1ε.ne']
      ring
    _ ≤ (1 + ε) / (1 - ε) * X ^ (-α / 2) * ‖weightPGF (stepWeights μ) (b : ℂ)‖ := by
      apply mul_le_mul_of_nonneg_left hlow0
      exact mul_nonneg (div_nonneg (by linarith) h1ε.le) (Real.rpow_nonneg hX.le _)

private theorem eventually_kernel (μ : PMF ℕ) {ρ c α : ℝ} {b : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α) (hρ : 0 < ρ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hG : LargeEndpointPGF (stepWeights μ) ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j)
      (weightPGF (stepWeights μ) w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ))
    (hσδ : Tendsto (fun n => tiltSigma μ b hθ n * (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n ∧
      ∀ s : ℝ, |s| ≤ η * tiltSigma μ b hθ n →
        ‖stepCharFun (tiltRow μ b hθ n) (s / tiltSigma μ b hθ n)‖ ≤
          (1 + ε) / (1 - ε) * (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) := by
  obtain ⟨r, hr0, hr⟩ := largeEndpoint_asymp_bounds hG hε
  refine ⟨min (r / (2 * ρ)) 1, lt_min (by positivity) one_pos, ?_⟩
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  filter_upwards [hb, hlim.eventually_const_lt (by linarith : ρ / 2 < ρ),
    hlim.eventually_const_lt (by linarith : ρ - r / 2 < ρ),
    hσδ.eventually_lt_const (by linarith : Real.sqrt α < 2 * Real.sqrt α),
    hσδ.eventually_const_lt (by linarith : Real.sqrt α / 2 < Real.sqrt α)]
    with n hbn hhalf hnear hup hlow
  set σ := tiltSigma μ b hθ n with hσdef
  set δ := 1 - b n / ρ with hδdef
  have hδ : 0 < δ := by
    have : b n / ρ < 1 := (div_lt_one hρ).mpr hbn.2
    rw [hδdef]
    linarith
  have hσ : 0 < σ := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  refine ⟨hσ, fun s hs => ?_⟩
  have ht : |s / σ| ≤ min (r / (2 * ρ)) 1 := by
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
    exact hs
  have htr : |s / σ| ≤ r / (2 * ρ) := ht.trans (min_le_left _ _)
  have htpi : |s / σ| ≤ Real.pi :=
    (ht.trans (min_le_right _ _)).trans (by linarith [Real.two_le_pi])
  have hsmall : (ρ - b n) ^ 2 + ρ ^ 2 * (s / σ) ^ 2 < r ^ 2 := by
    have h1 : ρ - b n < r / 2 := by linarith
    have h2 : ρ * |s / σ| ≤ r / 2 := by
      calc
        ρ * |s / σ| ≤ ρ * (r / (2 * ρ)) := mul_le_mul_of_nonneg_left htr hρ.le
        _ = r / 2 := by field_simp
    have h3 : 0 < ρ - b n := by linarith [hbn.2]
    have h4 : ρ ^ 2 * (s / σ) ^ 2 = (ρ * |s / σ|) ^ 2 := by rw [mul_pow, sq_abs]
    rw [h4]
    have h5 : 0 ≤ ρ * |s / σ| := by positivity
    nlinarith [mul_lt_mul'' h1 h1 h3.le h3.le, mul_le_mul h2 h2 h5 (by linarith)]
  have hmain := norm_stepCharFun_tilt_le μ hc hα hε hε1 hr0 hF hr hhalf.le hbn.2 (hθ n)
    htpi hsmall
  refine hmain.trans ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  apply (add_le_add_iff_left 1).mpr
  have hρb : ρ - b n = ρ * δ := by
    rw [hδdef]
    field_simp
  have heq : 2 * ρ ^ 2 * (s / σ) ^ 2 / (Real.pi ^ 2 * (ρ - b n) ^ 2) =
      2 * s ^ 2 / (Real.pi ^ 2 * (σ * δ) ^ 2) := by
    rw [hρb]
    field_simp
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsd : (σ * δ) ^ 2 ≤ 4 * α := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ σ * δ) hup.le 2
    have h2 : (2 * Real.sqrt α) ^ 2 = 4 * α := by
      rw [mul_pow, Real.sq_sqrt hα.le]
      norm_num
    rw [h2] at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_left hsd (by positivity : 0 ≤ s ^ 2 * Real.pi ^ 2)]

private theorem eventually_far (μ : PMF ℕ) {ρ c α : ℝ} {b : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hG : LargeEndpointPGF (stepWeights μ) ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j)
      (weightPGF (stepWeights μ) w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ))
    (hσδ : Tendsto (fun n => tiltSigma μ b hθ n * (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α)))
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s : ℝ, η * tiltSigma μ b hθ n ≤ |s| →
      |s| ≤ Real.pi * tiltSigma μ b hθ n →
      ‖stepCharFun (tiltRow μ b hθ n) (s / tiltSigma μ b hθ n)‖ ≤
        C * tiltSigma μ b hθ n ^ (-α) := by
  rcases hG with ⟨hρ, hc, hα, hrad, hbound, hasymp⟩
  have hG' : LargeEndpointPGF (stepWeights μ) ρ c α := ⟨hρ, hc, hα, hrad, hbound, hasymp⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = ρ * η / Real.pi := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hd_def]; positivity
  let K : Set ℂ := {w : ℂ | ‖w‖ ≤ ρ ∧ d ≤ ‖w - (ρ : ℂ)‖}
  have hKc : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset
    · exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    · intro w hw
      simpa [Metric.mem_closedBall, dist_zero_right] using hw.1
  have hKsub : K ⊆ {w : ℂ | ‖w‖ ≤ ρ ∧ w ≠ (ρ : ℂ)} := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    intro heq
    have h2 := hw.2
    rw [heq, sub_self, norm_zero] at h2
    linarith
  obtain ⟨M, hM⟩ := hbound K hKc hKsub
  obtain ⟨r, hr0, hr⟩ := largeEndpoint_asymp_bounds hG' (by norm_num : (0 : ℝ) < 1 / 2)
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hM' : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * max M 1 / c * (2 * ρ * Real.sqrt α) ^ α, by positivity, ?_⟩
  filter_upwards [hb, hlim.eventually_const_lt (by linarith : ρ / 2 < ρ),
    hlim.eventually_const_lt (by linarith : ρ - r < ρ),
    hσδ.eventually_lt_const (by linarith : Real.sqrt α < 2 * Real.sqrt α),
    hσδ.eventually_const_lt (by linarith : Real.sqrt α / 2 < Real.sqrt α)]
    with n hbn hhalf hnear hup hlow s hs1 hs2
  set σ := tiltSigma μ b hθ n with hσdef
  have hδ0 : 0 < 1 - b n / ρ := by
    have : b n / ρ < 1 := (div_lt_one hρ).mpr hbn.2
    linarith
  have hσ : 0 < σ := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have hδ : 0 < ρ - b n := by linarith [hbn.2]
  have hb0 : 0 < b n := hbn.1
  have ht1 : η ≤ |s / σ| := by
    rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
    exact hs1
  have ht2 : |s / σ| ≤ Real.pi := by
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
    linarith
  have hwK : (b n : ℂ) * Complex.exp ((s / σ : ℝ) * Complex.I) ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hb0.le]
      exact hbn.2.le
    · have hsq := norm_sq_radius_sub_exp ρ (b n) (s / σ)
      have hlow2 := two_mul_sq_div_pi_sq_le ρ (b n) (s / σ) hρ hhalf.le ht2
      have hη2 : η ^ 2 ≤ (s / σ) ^ 2 := by
        have h := pow_le_pow_left₀ hη.le ht1 2
        rwa [sq_abs] at h
      have hd2 : d ^ 2 ≤ ‖(b n : ℂ) * Complex.exp ((s / σ : ℝ) * Complex.I) - (ρ : ℂ)‖ ^ 2 := by
        rw [norm_sub_rev, hsq]
        have hdd : d ^ 2 = ρ ^ 2 * η ^ 2 / Real.pi ^ 2 := by
          rw [hd_def]
          ring
        rw [hdd]
        have h6 : ρ ^ 2 * η ^ 2 / Real.pi ^ 2 ≤ 2 * ρ ^ 2 * (s / σ) ^ 2 / Real.pi ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg ρ]
        nlinarith [sq_nonneg (ρ - b n)]
      exact (pow_le_pow_iff_left₀ hd.le (norm_nonneg _) two_ne_zero).mp hd2
  have hz0norm : ‖((ρ - b n : ℝ) : ℂ)‖ = ρ - b n := by
    rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hz0mem : ‖(ρ : ℂ) - ((ρ - b n : ℝ) : ℂ)‖ < ρ := by
    have heq : (ρ : ℂ) - ((ρ - b n : ℝ) : ℂ) = (b n : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hb0.le]
    exact hbn.2
  obtain ⟨hlow0, -⟩ := hr ((ρ - b n : ℝ) : ℂ) (by simpa using hδ)
    (by rw [hz0norm]; linarith) hz0mem
  have hGb : weightPGF (stepWeights μ) ((ρ : ℂ) - ((ρ - b n : ℝ) : ℂ)) =
      weightPGF (stepWeights μ) (b n : ℂ) := by
    congr 1
    push_cast
    ring
  rw [hGb, hz0norm] at hlow0
  rw [show tiltRow μ b hθ n = tiltedStepLaw μ (Real.log (b n)) (hθ n) from rfl,
    stepCharFun_tilt_eq μ (weightPGF (stepWeights μ)) hF hb0 hbn.2 (hθ n), norm_div]
  have hPpos : 0 < (ρ - b n) ^ α := Real.rpow_pos_of_pos hδ α
  have hpos0 : 0 < (1 - 1 / 2) * (c * (ρ - b n) ^ (-α)) :=
    mul_pos (by norm_num) (mul_pos hc (Real.rpow_pos_of_pos hδ _))
  have hGbpos : 0 < ‖weightPGF (stepWeights μ) (b n : ℂ)‖ := hpos0.trans_le hlow0
  rw [div_le_iff₀ hGbpos]
  have hρb_le : ρ - b n ≤ 2 * ρ * Real.sqrt α / σ := by
    rw [le_div_iff₀ hσ]
    have hdiv : ρ * (b n / ρ) = b n := by field_simp
    have e : (ρ - b n) * σ = ρ * (σ * (1 - b n / ρ)) := by
      linear_combination σ * hdiv
    rw [e]
    nlinarith
  have hpow_le : (ρ - b n) ^ α ≤ (2 * ρ * Real.sqrt α) ^ α * σ ^ (-α) := by
    calc
      (ρ - b n) ^ α ≤ (2 * ρ * Real.sqrt α / σ) ^ α := Real.rpow_le_rpow hδ.le hρb_le hα.le
      _ = _ := by
        rw [Real.div_rpow (by positivity) hσ.le, Real.rpow_neg hσ.le, div_eq_mul_inv]
  have hwb : ‖(b n : ℂ) * Complex.exp ((s / σ : ℝ) * Complex.I)‖ = b n := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hb0.le]
  have hGw : ‖weightPGF (stepWeights μ)
      ((b n : ℂ) * Complex.exp ((s / σ : ℝ) * Complex.I))‖ ≤ max M 1 := by
    have h := hM _ hwK (by rw [hwb]; exact hbn.2)
    exact h.trans (le_max_left _ _)
  calc
    ‖weightPGF (stepWeights μ) ((b n : ℂ) * Complex.exp ((s / σ : ℝ) * Complex.I))‖ ≤ max M 1 := hGw
    _ = 2 * max M 1 / c * (ρ - b n) ^ α * ((1 - 1 / 2) * (c * (ρ - b n) ^ (-α))) := by
      rw [Real.rpow_neg hδ.le]
      field_simp
      norm_num
    _ ≤ 2 * max M 1 / c * ((2 * ρ * Real.sqrt α) ^ α * σ ^ (-α)) *
          ‖weightPGF (stepWeights μ) (b n : ℂ)‖ := by
      apply mul_le_mul _ hlow0 hpos0.le (by positivity)
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = 2 * max M 1 / c * (2 * ρ * Real.sqrt α) ^ α * σ ^ (-α) *
          ‖weightPGF (stepWeights μ) (b n : ℂ)‖ := by
      ring

private theorem eventually_powerTail (μ : PMF ℕ) {ρ c α : ℝ} {b : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hG : LargeEndpointPGF (stepWeights μ) ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j)
      (weightPGF (stepWeights μ) w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ))
    (hσδ : Tendsto (fun n => tiltSigma μ b hθ n * (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s : ℝ, 1 ≤ |s| →
      |s| ≤ Real.pi * tiltSigma μ b hθ n →
      ‖stepCharFun (tiltRow μ b hθ n) (s / tiltSigma μ b hθ n)‖ ≤ C * |s| ^ (-α) := by
  obtain ⟨η, hη, hker⟩ := eventually_kernel μ hc hα hG.1 hθ hG hF hb hlim hσδ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨Cf, hCf, hfar⟩ := eventually_far μ hc hα hθ hG hF hb hlim hσδ hη
  have hK : 0 < 2 * Real.pi ^ 2 * α := by positivity
  refine ⟨(1 + 1 / 2) / (1 - 1 / 2) * (2 * Real.pi ^ 2 * α) ^ (α / 2) +
    Cf * Real.pi ^ α, by positivity, ?_⟩
  filter_upwards [hker, hfar] with n hkn hfn s hs1 hs2
  obtain ⟨hσ, hk⟩ := hkn
  have hs0 : 0 < |s| := by linarith
  have hsα : 0 ≤ |s| ^ (-α) := Real.rpow_nonneg (abs_nonneg s) _
  have hA : 0 ≤ (1 + 1 / 2) / (1 - 1 / 2) * (2 * Real.pi ^ 2 * α) ^ (α / 2) := by
    positivity
  have hB : 0 ≤ Cf * Real.pi ^ α := by positivity
  rcases le_or_gt |s| (η * tiltSigma μ b hθ n) with hle | hgt
  · have h1 := hk s hle
    have hsK : 0 < s ^ 2 / (2 * Real.pi ^ 2 * α) := by
      have : 0 < s ^ 2 := by
        rw [← sq_abs]
        positivity
      positivity
    have e1 : (s ^ 2) ^ (-α / 2) = |s| ^ (-α) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg s)]
      congr 1
      push_cast
      ring
    have e2 : (2 * Real.pi ^ 2 * α) ^ (-α / 2) = ((2 * Real.pi ^ 2 * α) ^ (α / 2))⁻¹ := by
      rw [← Real.rpow_neg hK.le]
      congr 1
      ring
    have h2 : (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) ≤
        (2 * Real.pi ^ 2 * α) ^ (α / 2) * |s| ^ (-α) := by
      calc
        (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) ≤
            (s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) :=
          Real.rpow_le_rpow_of_nonpos hsK (by linarith) (by linarith)
        _ = (2 * Real.pi ^ 2 * α) ^ (α / 2) * |s| ^ (-α) := by
          rw [Real.div_rpow (sq_nonneg s) hK.le, e1, e2, div_inv_eq_mul, mul_comm]
    calc
      _ ≤ (1 + 1 / 2) / (1 - 1 / 2) * (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) := h1
      _ ≤ (1 + 1 / 2) / (1 - 1 / 2) * ((2 * Real.pi ^ 2 * α) ^ (α / 2) * |s| ^ (-α)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ _ := by nlinarith
  · have h1 := hfn s hgt.le hs2
    have hsπ : |s| / Real.pi ≤ tiltSigma μ b hθ n := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    have h2 : tiltSigma μ b hθ n ^ (-α) ≤ Real.pi ^ α * |s| ^ (-α) := by
      calc
        tiltSigma μ b hθ n ^ (-α) ≤ (|s| / Real.pi) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsπ (by linarith)
        _ = Real.pi ^ α * |s| ^ (-α) := by
          rw [Real.div_rpow (abs_nonneg s) Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le,
            div_inv_eq_mul, mul_comm]
    calc
      _ ≤ Cf * tiltSigma μ b hθ n ^ (-α) := h1
      _ ≤ Cf * (Real.pi ^ α * |s| ^ (-α)) := mul_le_mul_of_nonneg_left h2 hCf.le
      _ ≤ _ := by nlinarith

private theorem eventually_annulus (μ : PMF ℕ) {ρ c α : ℝ} {b : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α) (hρ : 0 < ρ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hG : LargeEndpointPGF (stepWeights μ) ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j)
      (weightPGF (stepWeights μ) w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ) (hlim : Tendsto b atTop (𝓝 ρ))
    (hσδ : Tendsto (fun n => tiltSigma μ b hθ n * (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α)))
    (hσtop : Tendsto (tiltSigma μ b hθ) atTop atTop) {a A : ℝ} (ha : 0 < a) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ n in atTop, ∀ s : ℝ, a ≤ |s| → |s| ≤ A →
      ‖stepCharFun (tiltRow μ b hθ n) (s / tiltSigma μ b hθ n)‖ ≤ q := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 + a ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) := ⟨_, rfl⟩
  have hκ1 : κ < 1 := by
    rw [hκ]
    apply Real.rpow_lt_one_of_one_lt_of_neg _ (by linarith)
    have : 0 < a ^ 2 / (2 * Real.pi ^ 2 * α) := by positivity
    linarith
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact Real.rpow_nonneg (by positivity) _
  have hε : 0 < (1 - κ) / 4 := by linarith
  have hε1 : (1 - κ) / 4 < 1 := by linarith
  obtain ⟨η, hη, hker⟩ := eventually_kernel μ hc hα hρ hθ hG hF hb hlim hσδ hε hε1
  refine ⟨(1 + (1 - κ) / 4) / (1 - (1 - κ) / 4) * κ,
    mul_nonneg (div_nonneg (by linarith) (by linarith)) hκ0, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
    nlinarith [mul_pos (sub_pos.mpr hκ1) (by linarith : (0 : ℝ) < 3 - κ)]
  · filter_upwards [hker, hσtop.eventually_ge_atTop (A / η)] with n hkn hσn s hs1 hs2
    obtain ⟨hσ, hk⟩ := hkn
    have hsle : |s| ≤ η * tiltSigma μ b hθ n := by
      calc
        |s| ≤ A := hs2
        _ = η * (A / η) := by field_simp
        _ ≤ η * tiltSigma μ b hθ n := mul_le_mul_of_nonneg_left hσn hη.le
    refine (hk s hsle).trans ?_
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
    rw [hκ]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have has : a ^ 2 ≤ s ^ 2 := by
      have h := pow_le_pow_left₀ ha.le hs1 2
      rwa [sq_abs] at h
    gcongr

private theorem uniform_llt_of (μ : PMF ℕ) (ρ c α : ℝ) (b : ℕ → ℝ)
    (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ)
    (hG : LargeEndpointPGF (stepWeights μ) ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j)
      (weightPGF (stepWeights μ) w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hδ : (fun n => 1 - b n / ρ) ~[atTop] (fun n : ℕ => α * (n : ℝ) / (x n : ℝ)))
    (hσ : (tiltSigma μ b hθ) ~[atTop] (fun n => Real.sqrt α / (1 - b n / ρ)))
    {ℓ : ℝ}
    (hm2 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 2 /
      stepVariance (tiltRow μ b hθ n)) atTop (𝓝 (α + 1)))
    (hm3 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 3 /
      tiltSigma μ b hθ n ^ 3) atTop (𝓝 ℓ))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (B : ℕ → ℝ) (hB : B ~[atTop] (fun n => tiltSigma μ b hθ n * Real.sqrt (k n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
      |B n * (sumMeasureZ (tiltRow μ b hθ n) (k n) {z}).toReal -
        normalDensity 1 (((z : ℝ) - (k n : ℝ) * stepMean (tiltRow μ b hθ n)) / B n)| < ε := by
  intro ε hε
  have hρ : 0 < ρ := hG.1
  have hm : Tendsto (fun n => stepMean (tiltRow μ b hθ n)) atTop atTop :=
    hx.congr' (hmatch.mono fun n hn => hn.symm)
  have hlim : Tendsto b atTop (𝓝 ρ) :=
    (tendsto_tilt_toRadius_of_tendsto_mean_atTop μ (weightPGF (stepWeights μ)) hρ hF b hθ hb hm).mono_right
      nhdsWithin_le_nhds
  have hδ0 := tendsto_delta_nhdsGT hρ hb hlim
  have hδne : ∀ᶠ n in atTop, (1 - b n / ρ) ≠ 0 :=
    (hδ0.eventually self_mem_nhdsWithin).mono fun n hn => ne_of_gt hn
  have hσδ := tendsto_sigma_mul_delta hσ hδne
  have hσtop := tendsto_sigma_atTop hα hσ hδ0
  have hσpos : ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n := hσtop.eventually_gt_atTop 0
  have hmδ : Tendsto (fun n => stepMean (tiltRow μ b hθ n) * (1 - b n / ρ)) atTop (𝓝 α) := by
    have h := (Asymptotics.IsEquivalent.refl (u := fun n => (x n : ℝ) / (n : ℝ))
      (l := atTop)).mul hδ
    have h' : ((fun n => (x n : ℝ) / (n : ℝ)) * fun n => 1 - b n / ρ) ~[atTop]
        (fun _ => α) := by
      apply h.congr_right
      filter_upwards [hx.eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hn
        exact lt_irrefl _ hn
      have hx0 : (x n : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hn
        exact lt_irrefl _ hn
      simp only [Pi.mul_apply]
      field_simp
    apply h'.tendsto_const.congr'
    filter_upwards [hmatch] with n hn
    simp only [Pi.mul_apply, hn]
  have hm1 : Tendsto (fun n => stepMean (tiltRow μ b hθ n) / tiltSigma μ b hθ n) atTop
      (𝓝 (Real.sqrt α)) := by
    have h := hmδ.div hσδ (Real.sqrt_pos.mpr hα).ne'
    rw [Real.div_sqrt] at h
    apply h.congr'
    filter_upwards [hδne] with n hn
    exact mul_div_mul_right _ _ hn
  obtain ⟨L, hL0, hL⟩ := exists_third_bound μ (weightPGF (stepWeights μ)) hθ hF hb hσpos hm1 hm2 hm3
  obtain ⟨Cp, hCp, hpt⟩ := eventually_powerTail μ hc hα hθ hG hF hb hlim hσδ
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = min 1 (1 / (4 * L)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha_def]; exact lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := by rw [ha_def]; exact min_le_left _ _
  have haL : L * a ≤ 1 / 4 := by
    calc
      L * a ≤ L * (1 / (4 * L)) := by
        rw [ha_def]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hL0.le
      _ = 1 / 4 := by field_simp
  obtain ⟨A', hA'_def⟩ : ∃ A' : ℝ, A' = max 1 ((2 * Cp) ^ α⁻¹) := ⟨_, rfl⟩
  have hA'1 : 1 ≤ A' := by rw [hA'_def]; exact le_max_left _ _
  have hA'0 : 0 < A' := by linarith
  have hCA : Cp * A' ^ (-α) ≤ 1 / 2 := by
    have h1 : 2 * Cp ≤ A' ^ α := by
      calc
        2 * Cp = ((2 * Cp) ^ α⁻¹) ^ α := (Real.rpow_inv_rpow (by positivity) hα.ne').symm
        _ ≤ A' ^ α := by
          apply Real.rpow_le_rpow (by positivity) _ hα.le
          rw [hA'_def]
          exact le_max_right _ _
    rw [Real.rpow_neg hA'0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hA'0 α)]
    linarith
  obtain ⟨q0, hq00, hq01, hann⟩ := eventually_annulus μ hc hα hρ hθ hG hF hb hlim hσδ hσtop
    (a := a) (A := A') ha0
  have hexpA : Tendsto (fun A : ℝ => (2 * Real.pi)⁻¹ * (4 * Real.exp (-A))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((2 * Real.pi)⁻¹ * 4)
    simpa [mul_assoc] using h
  obtain ⟨A, hA8, hAε⟩ := ((eventually_ge_atTop (8 : ℝ)).and
    (hexpA.eventually_lt_const (by positivity : (0 : ℝ) < ε / 4))).exists
  have hσs : ∀ᶠ n in atTop, tiltSigma μ b hθ n * Real.sqrt (k n : ℝ) ≠ 0 := by
    filter_upwards [hσpos, hk.eventually_ge_atTop 1] with n hn hn1
    have : 0 < Real.sqrt (k n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1 : (0 : ℝ) < k n)
    positivity
  have hr : Tendsto (fun n => B n / (tiltSigma μ b hθ n * Real.sqrt (k n : ℝ))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hσs).mp hB
  have hκ2 : Tendsto (fun n => tiltSigma μ b hθ n ^ 2 * (k n : ℝ) / B n ^ 2) atTop (𝓝 1) := by
    have h := (hr.pow 2).inv₀ (by norm_num)
    simp only [one_pow, inv_one] at h
    apply h.congr'
    filter_upwards with n
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (k n)), inv_div]
  have hsqrtInv : Tendsto (fun n : ℕ => (Real.sqrt (k n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk))
  have hnInv : Tendsto (fun n : ℕ => ((k n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
  have h3 : Tendsto (fun n => |tiltSigma μ b hθ n ^ 2 * k n / B n ^ 2 - 1| * A ^ 2) atTop
      (𝓝 0) := by
    simpa using ((hκ2.sub_const 1).abs).mul_const (A ^ 2)
  have hE : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 *
      (Real.sqrt (k n : ℝ))⁻¹ + 4 * A ^ 4 * ((k n : ℝ))⁻¹ +
        |tiltSigma μ b hθ n ^ 2 * k n / B n ^ 2 - 1| * A ^ 2))) atTop (𝓝 0) := by
    have h := (((hsqrtInv.const_mul (8 * L * A ^ 3)).add (hnInv.const_mul (4 * A ^ 4))).add
      h3).const_mul (2 * A) |>.const_mul (2 * Real.pi)⁻¹
    simpa using h
  have hQ : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt (k n) * q0 ^ k n)) atTop
      (𝓝 0) := by
    simpa using ((tendsto_sqrt_mul_pow hq00 hq01).comp hk).const_mul ((2 * Real.pi)⁻¹ * (4 * A'))
  have hH : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt (k n) * (1 / 2) ^ k n))
      atTop (𝓝 0) := by
    simpa using ((tendsto_sqrt_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp hk).const_mul ((2 * Real.pi)⁻¹ * (4 * A'))
  have hpos4 : (0 : ℝ) < ε / 4 := by positivity
  filter_upwards [hb, hσpos, hL, hpt, hann, hk.eventually_ge_atTop 1,
    hr.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2)),
    hκ2.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1),
    h3.eventually_lt_const (by norm_num : (0 : ℝ) < 2),
    hE.eventually_lt_const hpos4, hQ.eventually_lt_const hpos4,
    hH.eventually_lt_const hpos4, hσtop.eventually_ge_atTop (A' / Real.pi),
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)).eventually_ge_atTop (2 * A / a),
    hk.eventually_ge_atTop ⌈2 * A ^ 2 + 2 / α⌉₊]
    with n hbn hσn hLn hptn hannn hn1 hrn hκn hd2n hEn hQn hHn hσA hsqA hnbig z
  exact residual_row_error_lt (tiltRow μ b hθ n) z hα hn1 hσn rfl
    (integrable_tilt_pow μ (weightPGF (stepWeights μ)) hF hbn.1 hbn.2 (hθ n) 1)
    (integrable_tilt_pow μ (weightPGF (stepWeights μ)) hF hbn.1 hbn.2 (hθ n) 2)
    (integrable_tilt_pow μ (weightPGF (stepWeights μ)) hF hbn.1 hbn.2 (hθ n) 3) hLn hL0 ha0 ha1 haL hA'1 hCA hq00 hA8
    hannn hptn hrn hκn hd2n hEn hQn hHn hAε hσA hsqA hnbig

private lemma tiltMean_tendsto_atTop (w : ℕ → NNReal) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) :
    Tendsto (fun h : ℝ => tiltMean w (ρ - h)) (𝓝[>] 0) atTop := by
  have hα : 0 < α := hG.2.2.1
  have hρ : 0 < ρ := hG.1
  have hasymp := fallingFactorial_moment_asymptotic w hG 1
  simp only [ascPochhammer_one, Polynomial.eval_X, pow_one] at hasymp
  have hratio : Tendsto (fun h : ℝ => h / ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun h : ℝ => h / ρ) (𝓝 0) (𝓝 (0 / ρ)) := tendsto_id.div_const ρ
      have h2 : Tendsto (fun h : ℝ => h / ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [hρ.ne'] using h1.mono_left nhdsWithin_le_nhds
      exact h2
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Set.mem_Ioi.mpr (div_pos hh hρ)
  have heq : ∀ᶠ h : ℝ in 𝓝[>] 0,
      tiltMean w (ρ - h) =
        (((∑' k : ℕ, (k.descFactorial 1 : ℝ) * (w k : ℝ) * (ρ - h) ^ k) /
          (∑' k : ℕ, (w k : ℝ) * (ρ - h) ^ k)) * (h / ρ)) / (h / ρ) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hhne : h / ρ ≠ 0 := (div_pos hh hρ).ne'
    dsimp [tiltMean]
    rw [mul_div_cancel_right₀ _ hhne]
    simp
  rw [tendsto_atTop]
  intro M
  have hM1 : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hnum : ∀ᶠ h : ℝ in 𝓝[>] 0,
      α / 2 < (∑' k : ℕ, (k.descFactorial 1 : ℝ) * (w k : ℝ) * (ρ - h) ^ k) /
        (∑' k : ℕ, (w k : ℝ) * (ρ - h) ^ k) * (h / ρ) := by
    filter_upwards [hasymp.eventually (lt_mem_nhds (by linarith : α / 2 < α))] with h hh
    exact hh
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h / ρ < α / (2 * max M 1) := by
    have hδ : 0 < α / (2 * max M 1) := by positivity
    have hratio0 : Tendsto (fun h : ℝ => h / ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hratio.mono_right nhdsWithin_le_nhds
    filter_upwards [hratio0.eventually (eventually_lt_nhds hδ)] with h hh
    exact hh
  filter_upwards [heq, hnum, hsmall, self_mem_nhdsWithin] with h hheq hhn hhs hhpos
  rw [hheq]
  have hhp : 0 < h / ρ := div_pos hhpos hρ
  have hhlt : h / ρ < α / (2 * max M 1) := hhs
  have h1 : max M 1 <
      (((∑' k : ℕ, (k.descFactorial 1 : ℝ) * (w k : ℝ) * (ρ - h) ^ k) /
        (∑' k : ℕ, (w k : ℝ) * (ρ - h) ^ k)) * (h / ρ)) / (h / ρ) := by
    rw [lt_div_iff₀ hhp]
    calc
      max M 1 * (h / ρ) ≤ max M 1 * (α / (2 * max M 1)) := by
        exact mul_le_mul_of_nonneg_left hhlt.le (by positivity)
      _ = α / 2 := by field_simp
      _ < _ := hhn
  exact (le_max_left M 1).trans h1.le

private lemma exists_tilt_of_gt (w : ℕ → NNReal) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) {m : ℝ} (hm : (leastPositiveDegree w : ℝ) < m) :
    ∃ q : ℝ, 0 < q ∧ q < ρ ∧ tiltMean w q = m := by
  have hw := exists_weight_pos hG
  have hρ : 0 < ρ := hG.1
  have hrad : weightRadius w = ENNReal.ofReal ρ := hG.2.2.2.1
  have hF := weightPGF_hasSum_real w hρ hrad
  have hsum : ∀ q ∈ Set.Ioo (0 : ℝ) ρ,
      Summable (fun k : ℕ => (w k : ℝ) * q ^ k) ∧
        Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * q ^ k) := by
    intro q hq
    constructor
    · apply Complex.summable_ofReal.mp
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using
        (hF (q : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg hq.1.le] using hq.2)).summable
    · have h := hasSum_descFactorial_real_of_hasSum_ball (fun j : ℕ => (w j : ℝ))
        (weightPGF w) hρ hF hq.1 hq.2 1
      simpa using h.summable
  have htop := tiltMean_tendsto_atTop w hG
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < ρ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hρ)]
      with h hh0 hhlt
    exact ⟨hh0, hhlt⟩
  obtain ⟨h, hmh, hhpos, hhρ⟩ :=
    ((htop.eventually (eventually_gt_atTop m)).and hpos).exists
  have hq : ρ - h ∈ Set.Ioo (0 : ℝ) ρ := ⟨by linarith, by linarith⟩
  exact exists_tilt_mean w ρ hw hsum hq hm hmh

private lemma stepWeights_coe_eq_toReal (μ : PMF ℕ) (j : ℕ) :
    (stepWeights μ j : ℝ) = (μ j).toReal := by
  simp only [stepWeights]
  rw [← ENNReal.coe_toReal (μ j).toNNReal]
  congr 1
  exact ENNReal.coe_toNNReal (PMF.apply_ne_top μ j)

private lemma fallingFactorial_moment_limit (w : ℕ → NNReal) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hδlim : Tendsto (fun n => 1 - b n / ρ) atTop (𝓝[>] 0)) (p : ℕ) :
    Tendsto (fun n : ℕ =>
      ((∑' k : ℕ, (k.descFactorial p : ℝ) * (w k : ℝ) * b n ^ k) /
        (∑' k : ℕ, (w k : ℝ) * b n ^ k)) * (1 - b n / ρ) ^ p)
      atTop (𝓝 ((ascPochhammer ℝ p).eval α)) := by
  have h := fallingFactorial_moment_asymptotic w hG p
  have hρ : 0 < ρ := hG.1
  have hcomp : Tendsto (fun n : ℕ => ρ * (1 - b n / ρ)) atTop (𝓝[>] 0) := by
    have h1 : Tendsto (fun n : ℕ => ρ * (1 - b n / ρ)) atTop (𝓝 0) := by
      have := hδlim.mono_right nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := ρ)).mul this
    have h2 : ∀ᶠ n in atTop, 0 < ρ * (1 - b n / ρ) := by
      filter_upwards [hδlim.eventually self_mem_nhdsWithin] with n hn
      exact mul_pos hρ hn
    exact tendsto_nhdsWithin_iff.mpr ⟨h1, h2⟩
  have hc := h.comp hcomp
  refine hc.congr' ?_
  filter_upwards [hb] with n hn
  have h1 : ρ - ρ * (1 - b n / ρ) = b n := by field_simp; ring
  have h2 : (ρ * (1 - b n / ρ)) / ρ = 1 - b n / ρ := by field_simp
  simp only [Function.comp_def, h1, h2]

private lemma stepRawMoment_two_eq_falling (μ : PMF ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius (stepWeights μ) = ENNReal.ofReal ρ)
    {b : ℝ} (hb : 0 < b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepRawMoment (tiltedStepLaw μ (Real.log b) hθ) 2 =
      ((∑' j : ℕ, (j.descFactorial 2 : ℝ) * (stepWeights μ j : ℝ) * b ^ j) +
        (∑' j : ℕ, (j : ℝ) * (stepWeights μ j : ℝ) * b ^ j)) /
      (∑' j : ℕ, (stepWeights μ j : ℝ) * b ^ j) := by
  have hF := weightPGF_hasSum_real (stepWeights μ) hρ hrad
  have hsum_fall (p : ℕ) :
      Summable (fun j : ℕ => (j.descFactorial p : ℝ) * (stepWeights μ j : ℝ) * b ^ j) := by
    have h := hasSum_descFactorial_real_of_hasSum_ball (fun j : ℕ => (stepWeights μ j : ℝ))
      (weightPGF (stepWeights μ)) hρ hF hb hbρ p
    exact h.summable
  have hsum2 := hsum_fall 2
  have hsum1 : Summable (fun j : ℕ => (j : ℝ) * (stepWeights μ j : ℝ) * b ^ j) := by
    simpa [Nat.descFactorial_one] using hsum_fall 1
  rw [stepRawMoment_tiltedStepLaw, tiltMass_eq_tsum_natPower μ hb]
  have hnum : (∑' j : ℕ, (j : ℝ) ^ 2 * Real.exp (Real.log b * (j : ℝ)) * (μ j).toReal) =
      (∑' j : ℕ, (j.descFactorial 2 : ℝ) * (stepWeights μ j : ℝ) * b ^ j) +
        (∑' j : ℕ, (j : ℝ) * (stepWeights μ j : ℝ) * b ^ j) := by
    rw [← hsum2.tsum_add hsum1]
    apply tsum_congr
    intro j
    rw [exp_log_mul_natCast hb j, ← stepWeights_coe_eq_toReal]
    have hk : (j : ℝ) ^ 2 = (j.descFactorial 2 : ℝ) + (j : ℝ) := by
      cases j with
      | zero => simp
      | succ n =>
        have hdesc : (n + 1).descFactorial 2 = (n + 1) * n := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_one]
          simp
          ring
        rw [hdesc]
        push_cast
        ring
    rw [hk]
    ring
  have hden : (∑' j : ℕ, (μ j).toReal * b ^ j) =
      ∑' j : ℕ, (stepWeights μ j : ℝ) * b ^ j := by
    apply tsum_congr
    intro j
    rw [← stepWeights_coe_eq_toReal]
  rw [hnum, hden]

private lemma stepRawMoment_three_eq_falling (μ : PMF ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius (stepWeights μ) = ENNReal.ofReal ρ)
    {b : ℝ} (hb : 0 < b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepRawMoment (tiltedStepLaw μ (Real.log b) hθ) 3 =
      ((∑' j : ℕ, (j.descFactorial 3 : ℝ) * (stepWeights μ j : ℝ) * b ^ j) +
        3 * (∑' j : ℕ, (j.descFactorial 2 : ℝ) * (stepWeights μ j : ℝ) * b ^ j) +
        (∑' j : ℕ, (j : ℝ) * (stepWeights μ j : ℝ) * b ^ j)) /
      (∑' j : ℕ, (stepWeights μ j : ℝ) * b ^ j) := by
  have hF := weightPGF_hasSum_real (stepWeights μ) hρ hrad
  have hsum_fall (p : ℕ) :
      Summable (fun j : ℕ => (j.descFactorial p : ℝ) * (stepWeights μ j : ℝ) * b ^ j) := by
    have h := hasSum_descFactorial_real_of_hasSum_ball (fun j : ℕ => (stepWeights μ j : ℝ))
      (weightPGF (stepWeights μ)) hρ hF hb hbρ p
    exact h.summable
  have hsum3 := hsum_fall 3
  have hsum2 := hsum_fall 2
  have hsum1 : Summable (fun j : ℕ => (j : ℝ) * (stepWeights μ j : ℝ) * b ^ j) := by
    simpa [Nat.descFactorial_one] using hsum_fall 1
  rw [stepRawMoment_tiltedStepLaw, tiltMass_eq_tsum_natPower μ hb]
  have hnum : (∑' j : ℕ, (j : ℝ) ^ 3 * Real.exp (Real.log b * (j : ℝ)) * (μ j).toReal) =
      (∑' j : ℕ, (j.descFactorial 3 : ℝ) * (stepWeights μ j : ℝ) * b ^ j) +
        3 * (∑' j : ℕ, (j.descFactorial 2 : ℝ) * (stepWeights μ j : ℝ) * b ^ j) +
        (∑' j : ℕ, (j : ℝ) * (stepWeights μ j : ℝ) * b ^ j) := by
    have h32 := hsum3.add (hsum2.mul_left 3)
    rw [← tsum_mul_left, ← hsum3.tsum_add (hsum2.mul_left 3), ← h32.tsum_add hsum1]
    apply tsum_congr
    intro j
    rw [exp_log_mul_natCast hb j, ← stepWeights_coe_eq_toReal]
    have hk : (j : ℝ) ^ 3 = (j.descFactorial 3 : ℝ) + 3 * (j.descFactorial 2 : ℝ) + (j : ℝ) := by
      cases j with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ m =>
          have hdesc3 : (m + 1 + 1).descFactorial 3 = (m + 1 + 1) * (m + 1) * m := by
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
            simp
            ring
          have hdesc2 : (m + 1 + 1).descFactorial 2 = (m + 1 + 1) * (m + 1) := by
            rw [Nat.descFactorial_succ, Nat.descFactorial_one]
            simp
            ring
          rw [hdesc3, hdesc2]
          push_cast
          ring
    rw [hk]
    ring
  have hden : (∑' j : ℕ, (μ j).toReal * b ^ j) =
      ∑' j : ℕ, (stepWeights μ j : ℝ) * b ^ j := by
    apply tsum_congr
    intro j
    rw [← stepWeights_coe_eq_toReal]
  rw [hnum, hden]

private noncomputable def fallingMoment (μ : PMF ℕ) (b : ℕ → ℝ) (p n : ℕ) : ℝ :=
  (∑' k : ℕ, (k.descFactorial p : ℝ) * (stepWeights μ k : ℝ) * b n ^ k) /
    (∑' k : ℕ, (stepWeights μ k : ℝ) * b n ^ k)

private lemma fallingMoment_limit (μ : PMF ℕ) {ρ c α : ℝ}
    (hG : LargeEndpointPGF (stepWeights μ) ρ c α) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hδlim : Tendsto (fun n => 1 - b n / ρ) atTop (𝓝[>] 0)) (p : ℕ) :
    Tendsto (fun n : ℕ => fallingMoment μ b p n * (1 - b n / ρ) ^ p)
      atTop (𝓝 ((ascPochhammer ℝ p).eval α)) := by
  simpa [fallingMoment] using
    fallingFactorial_moment_limit (stepWeights μ) hG hb hδlim p

private lemma stepMean_eq_fallingMoment (μ : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepMean (tiltedStepLaw μ (Real.log b) hθ) =
      (∑' k : ℕ, (k.descFactorial 1 : ℝ) * (stepWeights μ k : ℝ) * b ^ k) /
        (∑' k : ℕ, (stepWeights μ k : ℝ) * b ^ k) := by
  rw [stepMean_tilt_eq_natPower μ hb hθ]
  simp [stepWeights_coe_eq_toReal]

private lemma stepRawMoment_two_eq_fallingMoment (μ : PMF ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius (stepWeights μ) = ENNReal.ofReal ρ)
    {b : ℝ} (hb : 0 < b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepRawMoment (tiltedStepLaw μ (Real.log b) hθ) 2 =
      (∑' k : ℕ, (k.descFactorial 2 : ℝ) * (stepWeights μ k : ℝ) * b ^ k) /
          (∑' k : ℕ, (stepWeights μ k : ℝ) * b ^ k) +
        (∑' k : ℕ, (k.descFactorial 1 : ℝ) * (stepWeights μ k : ℝ) * b ^ k) /
          (∑' k : ℕ, (stepWeights μ k : ℝ) * b ^ k) := by
  rw [stepRawMoment_two_eq_falling μ hρ hrad hb hbρ hθ]
  simp only [Nat.descFactorial_one]
  rw [add_div]

private lemma stepRawMoment_three_eq_fallingMoment (μ : PMF ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius (stepWeights μ) = ENNReal.ofReal ρ)
    {b : ℝ} (hb : 0 < b) (hbρ : b < ρ)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepRawMoment (tiltedStepLaw μ (Real.log b) hθ) 3 =
      (∑' k : ℕ, (k.descFactorial 3 : ℝ) * (stepWeights μ k : ℝ) * b ^ k) /
          (∑' k : ℕ, (stepWeights μ k : ℝ) * b ^ k) +
        3 * ((∑' k : ℕ, (k.descFactorial 2 : ℝ) * (stepWeights μ k : ℝ) * b ^ k) /
          (∑' k : ℕ, (stepWeights μ k : ℝ) * b ^ k)) +
        (∑' k : ℕ, (k.descFactorial 1 : ℝ) * (stepWeights μ k : ℝ) * b ^ k) /
          (∑' k : ℕ, (stepWeights μ k : ℝ) * b ^ k) := by
  rw [stepRawMoment_three_eq_falling μ hρ hrad hb hbρ hθ]
  simp only [Nat.descFactorial_one]
  set D := ∑' j : ℕ, (stepWeights μ j : ℝ) * b ^ j
  set A := ∑' j : ℕ, (j.descFactorial 3 : ℝ) * (stepWeights μ j : ℝ) * b ^ j
  set B := ∑' j : ℕ, (j.descFactorial 2 : ℝ) * (stepWeights μ j : ℝ) * b ^ j
  set C := ∑' j : ℕ, (j : ℝ) * (stepWeights μ j : ℝ) * b ^ j
  ring

private theorem moment_limits_part1 (μ : PMF ℕ) {ρ c α : ℝ}
    (hG : LargeEndpointPGF (stepWeights μ) ρ c α) {b : ℕ → ℝ} {x : ℕ → ℕ}
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hδlim : Tendsto (fun n => 1 - b n / ρ) atTop (𝓝[>] 0))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    let ε : ℕ → ℝ := fun n => 1 - b n / ρ;
    (ε ~[atTop] (fun n : ℕ => α * (n : ℝ) / (x n : ℝ))) ∧
    (Tendsto (fun n => tiltSigma μ b hθ n * ε n) atTop (𝓝 (Real.sqrt α))) ∧
    (∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n) ∧
    (Tendsto (fun n => stepVariance (tiltRow μ b hθ n) * ε n ^ 2) atTop (𝓝 α)) := by
  intro ε
  have hρ : 0 < ρ := hG.1
  have hα : 0 < α := hG.2.2.1
  have hrad : weightRadius (stepWeights μ) = ENNReal.ofReal ρ := hG.2.2.2.1
  have hεpos : ∀ᶠ n in atTop, 0 < ε n := hδlim.eventually self_mem_nhdsWithin
  have hε0 : Tendsto ε atTop (𝓝 0) := hδlim.mono_right nhdsWithin_le_nhds
  have hp1 : (ascPochhammer ℝ 1).eval α = α := by simp
  have hp2 : (ascPochhammer ℝ 2).eval α = α * (α + 1) := by
    simp [ascPochhammer_succ_eval]
  have hp3 : (ascPochhammer ℝ 3).eval α = α * (α + 1) * (α + 2) := by
    simp [ascPochhammer_succ_eval]
  have hA1 : Tendsto (fun n => fallingMoment μ b 1 n * ε n) atTop (𝓝 α) := by
    simpa [ε, hp1] using fallingMoment_limit μ hG hb hδlim 1
  have hA2 : Tendsto (fun n => fallingMoment μ b 2 n * ε n ^ 2) atTop (𝓝 (α * (α + 1))) := by
    simpa [ε, hp2] using fallingMoment_limit μ hG hb hδlim 2
  have hA3 : Tendsto (fun n => fallingMoment μ b 3 n * ε n ^ 3) atTop
      (𝓝 (α * (α + 1) * (α + 2))) := by
    simpa [ε, hp3] using fallingMoment_limit μ hG hb hδlim 3
  have hmean1 : ∀ᶠ n in atTop, fallingMoment μ b 1 n = stepMean (tiltRow μ b hθ n) := by
    filter_upwards [hb] with n hn
    have h := stepMean_eq_fallingMoment μ hn.1 (hθ n)
    simpa [tiltRow, fallingMoment] using h.symm
  have hmean_eq_x : ∀ᶠ n in atTop, fallingMoment μ b 1 n = (x n : ℝ) / (n : ℝ) := by
    filter_upwards [hmean1, hmatch] with n hn hm
    rw [hn, hm]
  have hraw1 : ∀ᶠ n in atTop, stepRawMoment (tiltRow μ b hθ n) 1 = fallingMoment μ b 1 n := by
    filter_upwards [hmean1] with n hn
    rw [stepRawMoment_one, ← hn]
  have hraw2 : ∀ᶠ n in atTop, stepRawMoment (tiltRow μ b hθ n) 2 =
      fallingMoment μ b 2 n + fallingMoment μ b 1 n := by
    filter_upwards [hb] with n hn
    have h := stepRawMoment_two_eq_fallingMoment μ hρ hrad hn.1 hn.2 (hθ n)
    simpa [tiltRow, fallingMoment, add_div] using h
  have hvar_eq : ∀ ν : PMF ℕ, stepVariance ν =
      stepRawMoment ν 2 - (stepRawMoment ν 1) ^ 2 := by
    intro ν
    rw [stepVariance, ← stepRawMoment_one]
    rfl
  have hxn_pos : ∀ᶠ n in atTop, 0 < (x n : ℝ) / (n : ℝ) := hx.eventually_gt_atTop 0
  have hn_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    refine hxn_pos.mono ?_
    intro n hn
    by_contra h
    have hle : (n : ℝ) ≤ 0 := le_of_not_gt h
    have : (x n : ℝ) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
    linarith
  -- hδ
  have hδ_den_ne : ∀ᶠ n : ℕ in atTop, α * (n : ℝ) / (x n : ℝ) ≠ 0 := by
    filter_upwards [hxn_pos, hn_pos] with n hxpos hnpos
    exact div_ne_zero (mul_ne_zero hα.ne' hnpos.ne') (by
      intro h0
      rw [h0, zero_div] at hxpos
      exact lt_irrefl _ hxpos)
  have hδ : ε ~[atTop] (fun n : ℕ => α * (n : ℝ) / (x n : ℝ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hδ_den_ne]
    have hratio : (fun n => ε n / (α * (n : ℝ) / (x n : ℝ))) =ᶠ[atTop]
        fun n => fallingMoment μ b 1 n * ε n / α := by
      filter_upwards [hmean_eq_x, hxn_pos, hn_pos] with n hA hxpos hnpos
      rw [hA]
      have hx0 : (x n : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hxpos
        exact lt_irrefl _ hxpos
      field_simp [hx0, hnpos.ne', hα.ne']
    have htmp : Tendsto (fun n => fallingMoment μ b 1 n * ε n / α) atTop (𝓝 1) := by
      have := hA1.div_const α
      rwa [div_self hα.ne'] at this
    exact htmp.congr' hratio.symm
  -- (A1 * eps^2) -> 0
  have hA1ε2 : Tendsto (fun n => fallingMoment μ b 1 n * ε n ^ 2) atTop (𝓝 0) := by
    have h := hA1.mul hε0
    simpa [pow_two, mul_assoc] using h
  have hA2ε3 : Tendsto (fun n => fallingMoment μ b 2 n * ε n ^ 3) atTop (𝓝 0) := by
    have h := hA2.mul hε0
    simpa [pow_succ, mul_assoc] using h
  have hA1ε3 : Tendsto (fun n => fallingMoment μ b 1 n * ε n ^ 3) atTop (𝓝 0) := by
    have h := hA1ε2.mul hε0
    simpa [pow_succ, mul_assoc] using h
  have hA1sq : Tendsto (fun n => (fallingMoment μ b 1 n * ε n) ^ 2) atTop (𝓝 (α ^ 2)) := by
    simpa using hA1.pow 2
  -- variance limit
  have hvsq : Tendsto (fun n => stepVariance (tiltRow μ b hθ n) * ε n ^ 2) atTop (𝓝 α) := by
    have heq : (fun n : ℕ => stepVariance (tiltRow μ b hθ n) * ε n ^ 2) =ᶠ[atTop]
        fun n : ℕ => fallingMoment μ b 2 n * ε n ^ 2 + fallingMoment μ b 1 n * ε n ^ 2 -
          (fallingMoment μ b 1 n * ε n) ^ 2 := by
      filter_upwards [hraw2, hraw1] with n hr2 hr1
      rw [hvar_eq, hr2, hr1]
      ring
    have hlim := (hA2.add hA1ε2).sub hA1sq
    have hval : α * (α + 1) + 0 - α ^ 2 = α := by ring
    rw [hval] at hlim
    exact hlim.congr' heq.symm
  -- variance eventually positive
  have hvpos : ∀ᶠ n in atTop, 0 < stepVariance (tiltRow μ b hθ n) := by
    have hpos : ∀ᶠ n in atTop, 0 < stepVariance (tiltRow μ b hθ n) * ε n ^ 2 := by
      filter_upwards [hvsq.eventually (lt_mem_nhds hα)] with n hn
      exact hn
    filter_upwards [hpos, hεpos] with n hn hεn
    by_contra h
    have hle : stepVariance (tiltRow μ b hθ n) ≤ 0 := le_of_not_gt h
    have hsq : 0 ≤ ε n ^ 2 := sq_nonneg _
    have : stepVariance (tiltRow μ b hθ n) * ε n ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hsq
    linarith
  -- sigma * eps -> sqrt alpha
  have hσsq : Tendsto (fun n => (tiltSigma μ b hθ n * ε n) ^ 2) atTop (𝓝 α) := by
    refine hvsq.congr' ?_
    filter_upwards [hvpos] with n hv
    rw [mul_pow, show tiltSigma μ b hθ n ^ 2 = stepVariance (tiltRow μ b hθ n) by
      exact Real.sq_sqrt hv.le]
  have hσε : Tendsto (fun n => tiltSigma μ b hθ n * ε n) atTop (𝓝 (Real.sqrt α)) := by
    have hsqrt : Tendsto (fun n => Real.sqrt ((tiltSigma μ b hθ n * ε n) ^ 2)) atTop
        (𝓝 (Real.sqrt α)) := (Real.continuous_sqrt.tendsto α).comp hσsq
    have hnonneg : ∀ᶠ n in atTop, 0 ≤ tiltSigma μ b hθ n * ε n := by
      filter_upwards [hεpos] with n hn
      exact mul_nonneg (Real.sqrt_nonneg _) hn.le
    refine hsqrt.congr' ?_
    filter_upwards [hnonneg] with n hn
    rw [Real.sqrt_sq hn]
  have hσpos : ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n := by
    have hpos : ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n * ε n := by
      filter_upwards [hσε.eventually (lt_mem_nhds (Real.sqrt_pos.mpr hα))] with n hn
      exact hn
    filter_upwards [hpos, hεpos] with n hn hεn
    by_contra h
    have hle : tiltSigma μ b hθ n ≤ 0 := le_of_not_gt h
    have : tiltSigma μ b hθ n * ε n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hεn.le
    linarith
  exact ⟨hδ, hσε, hσpos, hvsq⟩

private theorem moment_limits_part2 (μ : PMF ℕ) {ρ c α : ℝ}
    (hG : LargeEndpointPGF (stepWeights μ) ρ c α) {b : ℕ → ℝ} {x : ℕ → ℕ}
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hδlim : Tendsto (fun n => 1 - b n / ρ) atTop (𝓝[>] 0))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    let ε : ℕ → ℝ := fun n => 1 - b n / ρ;
    ((fun n => tiltSigma μ b hθ n) ~[atTop] (fun n : ℕ => Real.sqrt α / ε n)) ∧
    (Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 2 / stepVariance (tiltRow μ b hθ n))
      atTop (𝓝 (α + 1))) ∧
    (Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 3 / tiltSigma μ b hθ n ^ 3)
      atTop (𝓝 ((α + 1) * (α + 2) / Real.sqrt α))) ∧
    (largeEndpointNorm α x ~[atTop] (fun n => tiltSigma μ b hθ n * Real.sqrt (n : ℝ))) := by
  intro ε
  have hρ : 0 < ρ := hG.1
  have hα : 0 < α := hG.2.2.1
  have hrad : weightRadius (stepWeights μ) = ENNReal.ofReal ρ := hG.2.2.2.1
  have hbase := moment_limits_part1 μ hG hθ hb hmatch hδlim hx
  obtain ⟨hδ, hσε, hσpos, hvsq⟩ := hbase
  have hεpos : ∀ᶠ n in atTop, 0 < ε n := hδlim.eventually self_mem_nhdsWithin
  have hε0 : Tendsto ε atTop (𝓝 0) := hδlim.mono_right nhdsWithin_le_nhds
  have hp1 : (ascPochhammer ℝ 1).eval α = α := by simp
  have hp2 : (ascPochhammer ℝ 2).eval α = α * (α + 1) := by
    simp [ascPochhammer_succ_eval]
  have hp3 : (ascPochhammer ℝ 3).eval α = α * (α + 1) * (α + 2) := by
    simp [ascPochhammer_succ_eval]
  have hA1 : Tendsto (fun n => fallingMoment μ b 1 n * ε n) atTop (𝓝 α) := by
    simpa [ε, hp1] using fallingMoment_limit μ hG hb hδlim 1
  have hA2 : Tendsto (fun n => fallingMoment μ b 2 n * ε n ^ 2) atTop (𝓝 (α * (α + 1))) := by
    simpa [ε, hp2] using fallingMoment_limit μ hG hb hδlim 2
  have hA3 : Tendsto (fun n => fallingMoment μ b 3 n * ε n ^ 3) atTop
      (𝓝 (α * (α + 1) * (α + 2))) := by
    simpa [ε, hp3] using fallingMoment_limit μ hG hb hδlim 3
  have hA1ε2 : Tendsto (fun n => fallingMoment μ b 1 n * ε n ^ 2) atTop (𝓝 0) := by
    have h := hA1.mul hε0
    simpa [pow_two, mul_assoc] using h
  have hA2ε3 : Tendsto (fun n => fallingMoment μ b 2 n * ε n ^ 3) atTop (𝓝 0) := by
    have h := hA2.mul hε0
    simpa [pow_succ, mul_assoc] using h
  have hA1ε3 : Tendsto (fun n => fallingMoment μ b 1 n * ε n ^ 3) atTop (𝓝 0) := by
    have h := hA1ε2.mul hε0
    simpa [pow_succ, mul_assoc] using h
  have hmean1 : ∀ᶠ n in atTop, fallingMoment μ b 1 n = stepMean (tiltRow μ b hθ n) := by
    filter_upwards [hb] with n hn
    have h := stepMean_eq_fallingMoment μ hn.1 (hθ n)
    simpa [tiltRow, fallingMoment] using h.symm
  have hmean_eq_x : ∀ᶠ n in atTop, fallingMoment μ b 1 n = (x n : ℝ) / (n : ℝ) := by
    filter_upwards [hmean1, hmatch] with n hn hm
    rw [hn, hm]
  have hraw1 : ∀ᶠ n in atTop, stepRawMoment (tiltRow μ b hθ n) 1 = fallingMoment μ b 1 n := by
    filter_upwards [hmean1] with n hn
    rw [stepRawMoment_one, ← hn]
  have hraw2 : ∀ᶠ n in atTop, stepRawMoment (tiltRow μ b hθ n) 2 =
      fallingMoment μ b 2 n + fallingMoment μ b 1 n := by
    filter_upwards [hb] with n hn
    have h := stepRawMoment_two_eq_fallingMoment μ hρ hrad hn.1 hn.2 (hθ n)
    simpa [tiltRow, fallingMoment, add_div] using h
  have hraw3 : ∀ᶠ n in atTop, stepRawMoment (tiltRow μ b hθ n) 3 =
      fallingMoment μ b 3 n + 3 * fallingMoment μ b 2 n + fallingMoment μ b 1 n := by
    filter_upwards [hb] with n hn
    have h := stepRawMoment_three_eq_fallingMoment μ hρ hrad hn.1 hn.2 (hθ n)
    simpa [tiltRow, fallingMoment] using h
  have hvar_eq : ∀ ν : PMF ℕ, stepVariance ν =
      stepRawMoment ν 2 - (stepRawMoment ν 1) ^ 2 := by
    intro ν
    rw [stepVariance, ← stepRawMoment_one]
    rfl
  have hxn_pos : ∀ᶠ n in atTop, 0 < (x n : ℝ) / (n : ℝ) := hx.eventually_gt_atTop 0
  have hn_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    refine hxn_pos.mono ?_
    intro n hn
    by_contra h
    have hle : (n : ℝ) ≤ 0 := le_of_not_gt h
    have : (x n : ℝ) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
    linarith
  have hvpos : ∀ᶠ n in atTop, 0 < stepVariance (tiltRow μ b hθ n) := by
    have hpos : ∀ᶠ n in atTop, 0 < stepVariance (tiltRow μ b hθ n) * ε n ^ 2 := by
      filter_upwards [hvsq.eventually (lt_mem_nhds hα)] with n hn
      exact hn
    filter_upwards [hpos, hεpos] with n hn hεn
    by_contra h
    have hle : stepVariance (tiltRow μ b hθ n) ≤ 0 := le_of_not_gt h
    have hsq : 0 ≤ ε n ^ 2 := sq_nonneg _
    have : stepVariance (tiltRow μ b hθ n) * ε n ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hsq
    linarith
  -- hσ equivalence
  have hσ_den_ne : ∀ᶠ n : ℕ in atTop, Real.sqrt α / ε n ≠ 0 := by
    filter_upwards [hεpos] with n hn
    exact div_ne_zero (Real.sqrt_pos.mpr hα).ne' hn.ne'
  have hσ_equiv : (fun n => tiltSigma μ b hθ n) ~[atTop]
      (fun n : ℕ => Real.sqrt α / ε n) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hσ_den_ne]
    have hratio : (fun n => tiltSigma μ b hθ n / (Real.sqrt α / ε n)) =ᶠ[atTop]
        fun n => tiltSigma μ b hθ n * ε n / Real.sqrt α := by
      filter_upwards [hεpos] with n hn
      field_simp [hn.ne']
    have htmp : Tendsto (fun n => tiltSigma μ b hθ n * ε n / Real.sqrt α) atTop (𝓝 1) := by
      have := hσε.div_const (Real.sqrt α)
      rwa [div_self (Real.sqrt_pos.mpr hα).ne'] at this
    exact htmp.congr' hratio.symm
  -- hm2
  have hm2 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 2 /
      stepVariance (tiltRow μ b hθ n)) atTop (𝓝 (α + 1)) := by
    have hnum : Tendsto (fun n => fallingMoment μ b 2 n * ε n ^ 2 +
        fallingMoment μ b 1 n * ε n ^ 2) atTop (𝓝 (α * (α + 1) + 0)) := hA2.add hA1ε2
    have hdiv := hnum.div hvsq hα.ne'
    have hval : (α * (α + 1) + 0) / α = α + 1 := by
      field_simp [hα.ne']
      ring
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hraw2, hraw1, hεpos, hvpos] with n hr2 hr1 hεn hv
    simp only [Pi.div_apply]
    rw [hvar_eq, hr2, hr1]
    rw [← add_mul, mul_div_mul_right _ _ (pow_ne_zero 2 hεn.ne')]
  -- hm3
  have hm3 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 3 /
      tiltSigma μ b hθ n ^ 3) atTop (𝓝 ((α + 1) * (α + 2) / Real.sqrt α)) := by
    have hnum : Tendsto (fun n => fallingMoment μ b 3 n * ε n ^ 3 +
        3 * (fallingMoment μ b 2 n * ε n ^ 3) + fallingMoment μ b 1 n * ε n ^ 3)
        atTop (𝓝 (α * (α + 1) * (α + 2) + 3 * 0 + 0)) := by
      have h := (hA3.add ((hA2ε3.const_mul 3))).add hA1ε3
      simpa [add_assoc] using h
    have hden : Tendsto (fun n => (tiltSigma μ b hθ n * ε n) ^ 3) atTop
        (𝓝 ((Real.sqrt α) ^ 3)) := hσε.pow 3
    have hden_ne : (Real.sqrt α) ^ 3 ≠ 0 := by positivity
    have hdiv := hnum.div hden hden_ne
    have hval : (α * (α + 1) * (α + 2) + 3 * 0 + 0) / (Real.sqrt α) ^ 3 =
        (α + 1) * (α + 2) / Real.sqrt α := by
      have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα.le
      have hsqα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      have hpow : (Real.sqrt α) ^ 3 = α * Real.sqrt α := by
        rw [pow_succ, hsq]
      rw [hpow]
      field_simp [hα.ne', hsqα]
      ring
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hraw3, hεpos, hσpos] with n hr3 hεn hσn
    simp only [Pi.div_apply]
    rw [hr3, mul_pow]
    have hσ3 : tiltSigma μ b hθ n ^ 3 ≠ 0 := pow_ne_zero 3 hσn.ne'
    have he3 : ε n ^ 3 ≠ 0 := pow_ne_zero 3 hεn.ne'
    rw [show fallingMoment μ b 3 n * ε n ^ 3 +
        3 * (fallingMoment μ b 2 n * ε n ^ 3) + fallingMoment μ b 1 n * ε n ^ 3 =
        (fallingMoment μ b 3 n + 3 * fallingMoment μ b 2 n +
          fallingMoment μ b 1 n) * ε n ^ 3 by ring]
    rw [mul_div_mul_right _ _ he3]
  -- hB
  have hB : largeEndpointNorm α x ~[atTop]
      (fun n => tiltSigma μ b hθ n * Real.sqrt (n : ℝ)) := by
    have hden_ne : ∀ᶠ n : ℕ in atTop,
        tiltSigma μ b hθ n * Real.sqrt (n : ℝ) ≠ 0 := by
      filter_upwards [hσpos, eventually_ge_atTop 1] with n hσn hn1
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
      positivity
    rw [Asymptotics.isEquivalent_iff_tendsto_one hden_ne]
    have hratio : (fun n : ℕ => largeEndpointNorm α x n /
        (tiltSigma μ b hθ n * Real.sqrt (n : ℝ))) =ᶠ[atTop]
        fun n => fallingMoment μ b 1 n * ε n /
          (Real.sqrt α * (tiltSigma μ b hθ n * ε n)) := by
      filter_upwards [hmean_eq_x, hn_pos, hεpos, hσpos] with n hA hnpos hεn hσn
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
      have hsqα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
      unfold largeEndpointNorm
      have hx_eq : (x n : ℝ) = fallingMoment μ b 1 n * (n : ℝ) := by
        rw [hA]
        field_simp [hnpos.ne']
      rw [hx_eq]
      rw [Real.sqrt_mul hα.le]
      have hs2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hnpos.le
      field_simp [hs.ne', hsqα.ne', hεn.ne', hσn.ne']
      rw [Real.sq_sqrt hnpos.le]
    have hlim : Tendsto (fun n => fallingMoment μ b 1 n * ε n /
        (Real.sqrt α * (tiltSigma μ b hθ n * ε n))) atTop (𝓝 1) := by
      have hdenlim : Tendsto (fun n => Real.sqrt α * (tiltSigma μ b hθ n * ε n)) atTop
          (𝓝 (Real.sqrt α * Real.sqrt α)) := hσε.const_mul (Real.sqrt α)
      have hden_ne : Real.sqrt α * Real.sqrt α ≠ 0 := by positivity
      have h := hA1.div hdenlim hden_ne
      have hval : α / (Real.sqrt α * Real.sqrt α) = 1 := by
        rw [Real.mul_self_sqrt hα.le, div_self hα.ne']
      rwa [hval] at h
    exact hlim.congr' hratio.symm
  exact ⟨hσ_equiv, hm2, hm3, hB⟩

private theorem largeEndpoint_residual
    (μ : PMF ℕ) (ρ c α : ℝ) (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (Real.log (b n) * (j : ℝ)) * (μ j).toReal))
    (x : ℕ → ℕ)
    (hG : LargeEndpointPGF (stepWeights μ) ρ c α)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j)
      (weightPGF (stepWeights μ) w))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hσpos : ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n)
    (hδ : (fun n => 1 - b n / ρ) ~[atTop] (fun n : ℕ => α * (n : ℝ) / (x n : ℝ)))
    (hσ : tiltSigma μ b hθ ~[atTop] (fun n => Real.sqrt α / (1 - b n / ρ)))
    (hm2 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 2 /
      stepVariance (tiltRow μ b hθ n)) atTop (𝓝 (α + 1)))
    {ℓ : ℝ}
    (hm3 : Tendsto (fun n => stepRawMoment (tiltRow μ b hθ n) 3 /
      tiltSigma μ b hθ n ^ 3) atTop (𝓝 ℓ))
    (hB0 : largeEndpointNorm α x ~[atTop] (fun n => tiltSigma μ b hθ n * Real.sqrt (n : ℝ)))
    (k : ℕ → ℕ) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 d)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
      |largeEndpointNorm α x n * (sumMeasureZ (tiltRow μ b hθ n) (k n) {z}).toReal -
        normalDensity d (((z : ℝ) - k n * stepMean (tiltRow μ b hθ n)) /
          largeEndpointNorm α x n)| < ε := by
  let σ := tiltSigma μ b hθ
  let B := largeEndpointNorm α x
  have hs := Real.sqrt_pos.mpr hd
  have hkn : Tendsto (fun n => (k n : ℝ)) atTop atTop := by
    refine (hk.pos_mul_atTop hd tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hn0
  have hktop : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp hkn
  have hne : ∀ᶠ n in atTop, σ n * Real.sqrt (n : ℝ) ≠ 0 := by
    filter_upwards [hσpos, eventually_ge_atTop 1] with n hn hN
    positivity
  have hB := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp
    hB0
  -- The residual sum has variance asymptotic to d B².
  have hratio : Tendsto (fun n => (B n * Real.sqrt d) / (σ n * Real.sqrt (k n : ℝ)))
      atTop (𝓝 1) := by
    have hh := (hB.mul (tendsto_const_nhds (x := Real.sqrt d))).div hk.sqrt hs.ne'
    rw [one_mul, div_self hs.ne'] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hktop.eventually (eventually_ge_atTop 1),
      hσpos] with n hn hnk hsn
    change (B n / (σ n * Real.sqrt (n : ℝ))) * Real.sqrt d /
      Real.sqrt ((k n : ℝ) / n) = _
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    have hN : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hK : Real.sqrt (k n : ℝ) ≠ 0 := by positivity
    field_simp [hN, hK, hsn.ne']
  intro ε hε
  have he := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [hσpos, hktop.eventually_ge_atTop 1] with n hn hk
    have : 0 < (k n : ℝ) := by exact_mod_cast hk
    positivity)).mpr hratio
  have h := uniform_llt_of μ ρ c α b hc hα hθ x hG hF hb hmatch hx hδ hσ hm2 hm3
    k hktop (fun n => B n * Real.sqrt d) he (ε * Real.sqrt d) (mul_pos hε hs)
  filter_upwards [h] with n hn z
  let v := (z : ℝ) - k n * stepMean (tiltRow μ b hθ n)
  have hGaussian : normalDensity 1 (v / (B n * Real.sqrt d)) =
      Real.sqrt d * normalDensity d (v / B n) := by
    have hscale := normalDensity_mul_sq hs 1 (v / (B n * Real.sqrt d))
    rw [Real.sq_sqrt hd.le, mul_one] at hscale
    have he : Real.sqrt d * (v / (B n * Real.sqrt d)) = v / B n := by
      rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']
    rw [he] at hscale
    exact ((div_eq_iff hs.ne').mp hscale.symm).trans (mul_comm _ _)
  have hzn := hn z
  change |B n * Real.sqrt d * (sumMeasureZ (tiltRow μ b hθ n) (k n) {z}).toReal -
    normalDensity 1 (v / (B n * Real.sqrt d))| < _ at hzn
  rw [hGaussian, mul_right_comm, mul_comm (Real.sqrt d) (normalDensity d _),
    ← sub_mul, abs_mul, abs_of_pos hs] at hzn
  exact lt_of_mul_lt_mul_right hzn hs.le

/-- Interior tilts matched to the endpoints, with proportional-count Gaussian estimates
and the moments required for bridge convergence. -/
theorem largeBridgeRows (p : PMF ℕ) (x : ℕ → ℕ) (ρ c α : ℝ)
    (_hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop) :
    ∃ (b : ℕ → ℝ) (hθ : ∀ n, Summable (fun k : ℕ =>
        Real.exp (Real.log (b n) * (k : ℝ)) * (p k).toReal)),
      let ν := movingStepLaw p (fun n => Real.log (b n)) hθ
      let B := largeEndpointNorm α x
      (∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / n) ∧
      (∀ (k : ℕ → ℕ) {d : ℝ}, 0 < d →
        Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 d) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ,
          |B n * (sumMeasureZ (ν n) (k n) {z}).toReal -
            normalDensity d (((z : ℝ) - (k n : ℝ) * stepMean (ν n)) / B n)| < ε) ∧
      (B ~[atTop] (fun n => Real.sqrt (stepVariance (ν n)) * Real.sqrt (n : ℝ))) ∧
      (∀ᶠ n in atTop, 0 < Real.sqrt (stepVariance (ν n))) ∧
      Tendsto (fun n => stepRawMoment (ν n) 2 / stepVariance (ν n)) atTop (𝓝 (α + 1)) ∧
      Tendsto (fun n => stepRawMoment (ν n) 3 / Real.sqrt (stepVariance (ν n)) ^ 3)
        atTop (𝓝 ((α + 1) * (α + 2) / Real.sqrt α)) ∧
      (∀ j : ℕ, ∀ᶠ n in atTop, Integrable (fun k : ℕ => (k : ℝ) ^ j) (ν n).toMeasure) ∧
      (∃ L : ℝ, ∀ᶠ n in atTop,
        stepRawMoment (ν n) 4 / stepVariance (ν n) ^ 2 ≤ L) := by
  let w := stepWeights p
  have hρ : 0 < ρ := _hG.1
  have hc : 0 < c := _hG.2.1
  have hα : 0 < α := _hG.2.2.1
  have hrad : weightRadius w = ENNReal.ofReal ρ := _hG.2.2.2.1
  have hF : ∀ z : ℂ, ‖z‖ < ρ →
      HasSum (fun j : ℕ => ((p j).toReal : ℂ) * z ^ j) (weightPGF w z) :=
    weightPGF_stepWeights_hasSum p hρ hrad
  -- define b by choice on the good set
  let b : ℕ → ℝ := fun n =>
    if h : (leastPositiveDegree w : ℝ) < endpointRate x n then
      Classical.choose (exists_tilt_of_gt w _hG h)
    else ρ / 2
  have hb_all : ∀ n, 0 < b n ∧ b n < ρ := by
    intro n
    dsimp [b]
    split_ifs with hn
    · have hs := Classical.choose_spec (exists_tilt_of_gt w _hG hn)
      exact ⟨hs.1, hs.2.1⟩
    · exact ⟨by linarith [hρ], by linarith [hρ]⟩
  have hP_ev : ∀ᶠ n in atTop, (leastPositiveDegree w : ℝ) < endpointRate x n :=
    _hx.eventually (eventually_gt_atTop (leastPositiveDegree w : ℝ))
  have hb_tilt : ∀ᶠ n in atTop, tiltMean w (b n) = endpointRate x n := by
    filter_upwards [hP_ev] with n hn
    dsimp [b]
    rw [dite_eq_left hn]
    exact (Classical.choose_spec (exists_tilt_of_gt w _hG hn)).2.2
  -- summability of exponential tilts
  have hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (p k).toReal) := by
    intro n
    have hbn := hb_all n
    have hs := hF (b n : ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hbn.1.le] using hbn.2)
    have hs' : Summable (fun k : ℕ => (p k).toReal * (b n) ^ k) := by
      apply Complex.summable_ofReal.mp
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hs.summable
    convert hs' using 1
    funext k
    rw [exp_log_mul_natCast hbn.1 k]
    ring
  -- identify stepMean of the tilted law
  have hme (n : ℕ) : stepMean (tiltRow p b hθ n) = tiltMean w (b n) := by
    rw [show tiltRow p b hθ n = tiltedStepLaw p (Real.log (b n)) (hθ n) from rfl,
      stepMean_tilt_eq_natPower p (hb_all n).1 (hθ n)]
    dsimp [tiltMean]
    congr 1
  have hmatch : ∀ᶠ n in atTop, stepMean (tiltRow p b hθ n) = (x n : ℝ) / (n : ℝ) := by
    filter_upwards [hb_tilt, eventually_ge_atTop (1 : ℕ)] with n hbt hn1
    rw [hme n, hbt, endpointRate, max_eq_left hn1]
  have hx_div : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop atTop := by
    have heq : endpointRate x =ᶠ[atTop] fun n : ℕ => (x n : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      rw [endpointRate, max_eq_left hn1]
    exact _hx.congr' heq
  have hlim : Tendsto b atTop (𝓝 ρ) := by
    have hm : Tendsto (fun n => stepMean (tiltRow p b hθ n)) atTop atTop :=
      hx_div.congr' (hmatch.mono fun n hn => hn.symm)
    exact (tendsto_tilt_toRadius_of_tendsto_mean_atTop p (weightPGF w) hρ hF b hθ
      (Eventually.of_forall hb_all) hm).mono_right nhdsWithin_le_nhds
  have hδlim : Tendsto (fun n => 1 - b n / ρ) atTop (𝓝[>] 0) :=
    tendsto_delta_nhdsGT hρ (Eventually.of_forall hb_all) hlim
  -- moment limits
  have hpart1 := moment_limits_part1 p _hG hθ (Eventually.of_forall hb_all) hmatch hδlim hx_div
  have hpart2 := moment_limits_part2 p _hG hθ (Eventually.of_forall hb_all) hmatch hδlim hx_div
  obtain ⟨hδ_eq, _, hσpos, hvsq⟩ := hpart1
  obtain ⟨hσ_eq, hm2, hm3, hB⟩ := hpart2
  refine ⟨b, hθ, hmatch, ?_, hB, hσpos, hm2, hm3, ?_, ?_⟩
  · exact largeEndpoint_residual p ρ c α b hc hα hθ x _hG hF
      (Eventually.of_forall hb_all) hmatch hx_div hσpos hδ_eq hσ_eq hm2 hm3 hB
  · intro j
    exact Eventually.of_forall fun n =>
      integrable_tilt_pow p (weightPGF w) hF (hb_all n).1 (hb_all n).2 (hθ n) j
  · let δ := fun n => 1 - b n / ρ
    let A := (ascPochhammer ℝ 4).eval α
    let L := (81 * (A + 1) + 81) / (α / 2) ^ 2
    have hfall := fallingMoment_limit p _hG (Eventually.of_forall hb_all) hδlim 4
    have hδle : ∀ᶠ n in atTop, δ n ^ 4 ≤ 1 := by
      have hh := (hδlim.mono_right nhdsWithin_le_nhds).pow 4
      simp only [zero_pow (by decide : (4 : ℕ) ≠ 0)] at hh
      exact (hh.eventually_lt_const one_pos).mono fun n hn => hn.le
    refine ⟨L, ?_⟩
    filter_upwards [hfall.eventually_lt_const (show A < A + 1 by linarith),
      hvsq.eventually_const_lt (half_lt_self hα), hδle] with n hnfall hnvar hnδ
    let ν := tiltRow p b hθ n
    have hD : 0 < δ n := sub_pos.mpr ((div_lt_one hρ).mpr (hb_all n).2)
    have hpoint (j : ℕ) : (j : ℝ) ^ 4 ≤ 81 * (j.descFactorial 4 : ℝ) + 81 := by
      by_cases hj : 4 ≤ j
      · have hj1 : 1 ≤ j := by omega
        have hj2 : 2 ≤ j := by omega
        have hj3 : 3 ≤ j := by omega
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
        push_cast [Nat.cast_sub hj1, Nat.cast_sub hj2, Nat.cast_sub hj3]
        have hjR : (4 : ℝ) ≤ j := by exact_mod_cast hj
        have h1 : (j : ℝ) ≤ 3 * ((j : ℝ) - 1) := by linarith
        have h2 : (j : ℝ) ≤ 3 * ((j : ℝ) - 2) := by linarith
        have h3 : (j : ℝ) ≤ 4 * ((j : ℝ) - 3) := by linarith
        have h₁ : 0 ≤ (j : ℝ) - 1 := by linarith
        have h₂ : 0 ≤ (j : ℝ) - 2 := by linarith
        have h₃ : 0 ≤ (j : ℝ) - 3 := by linarith
        calc
          _ ≤ (j : ℝ) * (3 * ((j : ℝ) - 1)) * (3 * ((j : ℝ) - 2)) *
                (4 * ((j : ℝ) - 3)) := by rw [pow_succ, pow_succ, pow_succ, pow_one]; gcongr
          _ ≤ _ := by
            have hh : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) * ((j : ℝ) - 3) := by
              positivity
            nlinarith only [hh]
      · have hjR : (j : ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
        calc
          _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hjR 4
          _ = 81 := by norm_num
          _ ≤ _ := by linarith [show 0 ≤ (j.descFactorial 4 : ℝ) by positivity]
    have hFreal := weightPGF_hasSum_real w hρ hrad
    have hs := (hasSum_descFactorial_real_of_hasSum_ball (fun k : ℕ => (w k : ℝ))
      (weightPGF w) hρ hFreal (hb_all n).1 (hb_all n).2 4).summable
    have hz : Summable (fun j : ℕ => (w j : ℝ) * b n ^ j) :=
      (Complex.hasSum_re (hFreal (b n : ℂ) (by
        simpa [Complex.norm_real, abs_of_pos (hb_all n).1] using (hb_all n).2))).summable.congr
          (fun j => by simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re])
    have hmass : 0 < ∑' j : ℕ, (w j : ℝ) * b n ^ j := by
      obtain ⟨j, hj⟩ := exists_weight_pos _hG
      have hj' : 0 < (w j : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hj)
      exact lt_of_lt_of_le (mul_pos hj' (pow_pos (hb_all n).1 j))
        (hz.le_tsum j fun k _ => mul_nonneg (w k).coe_nonneg (pow_nonneg (hb_all n).1.le _))
    have hraw : stepRawMoment ν 4 ≤ 81 * fallingMoment p b 4 n + 81 := by
      rw [show ν = tiltedStepLaw p (Real.log (b n)) (hθ n) from rfl,
        stepRawMoment_tiltedStepLaw, tiltMass_eq_tsum_natPower p (hb_all n).1]
      simp_rw [exp_log_mul_natCast (hb_all n).1, ← stepWeights_coe_eq_toReal]
      unfold fallingMoment
      let S := ∑' j : ℕ, (w j : ℝ) * b n ^ j
      let F := ∑' j : ℕ, (j.descFactorial 4 : ℝ) * (w j : ℝ) * b n ^ j
      change _ / S ≤ 81 * (F / S) + 81
      rw [show 81 * (F / S) + 81 = (81 * F + 81 * S) / S by have hS : S ≠ 0 := hmass.ne'; field_simp [hS]]
      dsimp only [F, S]
      apply (div_le_div_iff_of_pos_right hmass).mpr
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hs.mul_left 81).tsum_add (hz.mul_left 81)]
      apply Summable.tsum_le_tsum
      · intro j
        have ht := mul_le_mul_of_nonneg_right (hpoint j)
          (mul_nonneg (w j).coe_nonneg (pow_nonneg (hb_all n).1.le j))
        convert ht using 1 <;> dsimp [w] <;> ring
      · exact Summable.of_nonneg_of_le (fun j => mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (hb_all n).1.le _)) (w j).coe_nonneg) (fun j => by
          have ht := mul_le_mul_of_nonneg_right (hpoint j)
            (mul_nonneg (w j).coe_nonneg (pow_nonneg (hb_all n).1.le j))
          convert ht using 1 <;> dsimp [w] <;> ring) ((hs.mul_left 81).add (hz.mul_left 81))
      · exact (hs.mul_left 81).add (hz.mul_left 81)
    change stepRawMoment ν 4 / stepVariance ν ^ 2 ≤ L
    change α / 2 < stepVariance ν * δ n ^ 2 at hnvar
    have hv : 0 < stepVariance ν * δ n ^ 2 := (half_pos hα).trans hnvar
    have ht := mul_le_mul_of_nonneg_right hraw (pow_nonneg hD.le 4)
    have hnum : stepRawMoment ν 4 * δ n ^ 4 ≤ 81 * (A + 1) + 81 := by
      change fallingMoment p b 4 n * δ n ^ 4 < A + 1 at hnfall
      nlinarith only [ht, hnfall, hnδ]
    rw [← mul_div_mul_right _ _ (pow_ne_zero 4 hD.ne')]
    rw [show stepVariance ν ^ 2 * δ n ^ 4 = (stepVariance ν * δ n ^ 2) ^ 2 by ring]
    exact div_le_div₀ (hnum.trans' (mul_nonneg (tsum_nonneg fun _ => by positivity) (pow_nonneg hD.le 4))) hnum (by positivity)
      (pow_le_pow_left₀ (half_pos hα).le hnvar.le 2)

private theorem largeBridge_normalizedDisk (w : ℕ → ℝ≥0) {ρ c α : ℝ} (hG : LargeEndpointPGF w ρ c α)
    (q : ℝ≥0) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (weightPGF w (q : ℂ)).re)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) :
    LargeEndpointPGF (stepWeights (normalizedTiltAt w q hq0 hqtop))
      (ρ / q) (c * (q : ℝ) ^ (-α) / (weightPGF w (q : ℂ)).re) α := by
  let G := weightPGF w
  let μ := normalizedTiltAt w q hq0 hqtop
  let R := ρ / (q : ℝ)
  let C := c * (q : ℝ) ^ (-α) / (G (q : ℂ)).re
  have hqR : (0 : ℝ) < q := hq
  have hR : 0 < R := div_pos hG.1 hqR
  have hC : 0 < C := div_pos (mul_pos hG.2.1 (Real.rpow_pos_of_pos hqR _)) hqG
  have hcoeff (j : ℕ) : (stepWeights μ j : ℝ) = (w j : ℝ) * (q : ℝ) ^ j / (G (q : ℂ)).re := by
    change ((μ j).toNNReal : ℝ) = _
    rw [ENNReal.coe_toNNReal_eq_toReal]
    exact normalizedTiltAt_apply w G ρ q hq hqρ hqG hq0 hqtop (fun _ _ => rfl) j
  have hrad : weightRadius (stepWeights μ) = ENNReal.ofReal R := by
    have hs (r : ℝ≥0) :
        Summable (fun j : ℕ => (stepWeights μ j : ℝ) * (r : ℝ) ^ j) ↔
          Summable (fun j : ℕ => (w j : ℝ) * ((q * r : ℝ≥0) : ℝ) ^ j) := by
      simp_rw [hcoeff, NNReal.coe_mul, mul_pow, div_mul_eq_mul_div, mul_assoc]
      exact summable_div_const_iff hqG.ne'
    have hbelow (u : ℕ → ℝ≥0) (r : ℝ≥0) (hr : (r : ℝ≥0∞) < weightRadius u) :
        Summable (fun j : ℕ => (u j : ℝ) * (r : ℝ) ^ j) := by
      simpa only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        Real.norm_of_nonneg (u _).coe_nonneg] using
        (FormalMultilinearSeries.ofScalars ℂ fun j => (u j : ℂ)).summable_norm_mul_pow hr
    have habove (u : ℕ → ℝ≥0) (r : ℝ≥0)
        (hr : Summable (fun j : ℕ => (u j : ℝ) * (r : ℝ) ^ j)) :
        (r : ℝ≥0∞) ≤ weightRadius u := by
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        Real.norm_of_nonneg (u _).coe_nonneg] using hr
    apply le_antisymm
    · by_contra! hbad
      obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbad
      have hrs := habove w (q * r) ((hs r).1 (hbelow _ r hr'))
      rw [hG.2.2.2.1] at hrs
      have hv : (q : ℝ) * r ≤ ρ := by
        rw [← ENNReal.ofReal_coe_nnreal] at hrs
        exact (ENNReal.ofReal_le_ofReal_iff hG.1.le).mp hrs
      have hrR : R < (r : ℝ) := by
        have hr0 : (0 : ℝ≥0) < r := by
          exact_mod_cast (lt_of_le_of_lt (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal R) hr)
        rw [← ENNReal.ofReal_coe_nnreal] at hr
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr0)).mp hr
      have := (div_lt_iff₀ hqR).mp hrR
      linarith
    · by_contra! hbad
      obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbad
      have hrR : (r : ℝ) < R := by
        rw [← ENNReal.ofReal_coe_nnreal] at hr'
        exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hr'
      have hqr : (q : ℝ) * r < ρ := by
        linarith [(lt_div_iff₀ hqR).mp hrR]
      have hqr' : (↑(q * r) : ℝ≥0∞) < weightRadius w := by
        rw [hG.2.2.2.1]
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hG.1).mpr hqr
      exact (not_le_of_gt hr) (habove _ r ((hs r).2 (hbelow w _ hqr')))
  have hPGF (z : ℂ) (hz : ‖z‖ < R) :
      weightPGF (stepWeights μ) z = normalizedComplexPGF G q z :=
    ((normalizedComplexPGF_complexStepPGF w G ρ q hq hqρ hqG hq0 hqtop
      (fun _ _ => rfl) z hz).trans (complexStepPGF_eq_weightPGF_stepWeights μ z)).symm
  have hnorm (z : ℂ) : ‖(q : ℂ) * z‖ = (q : ℝ) * ‖z‖ := by
    simp [Complex.norm_real]
  have hρeq : (q : ℂ) * (R : ℂ) = (ρ : ℂ) := by
    dsimp [R]
    push_cast
    field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne']
  refine ⟨hR, hC, hG.2.2.1, hrad, ?_, ?_⟩
  · intro K hK hsub
    have hK' : IsCompact ((fun z : ℂ => (q : ℂ) * z) '' K) := hK.image (by fun_prop)
    have hsub' : (fun z : ℂ => (q : ℂ) * z) '' K ⊆
        {z : ℂ | ‖z‖ ≤ ρ ∧ z ≠ (ρ : ℂ)} := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' := hsub hz
      change ‖z‖ ≤ R ∧ z ≠ (R : ℂ) at hz'
      refine ⟨?_, ?_⟩
      · rw [hnorm]
        linarith [(le_div_iff₀ hqR).mp hz'.1]
      · rw [← hρeq]
        exact fun e => hz'.2 (mul_left_cancel₀ (by exact_mod_cast hq.ne') e)
    obtain ⟨M, hM⟩ := hG.2.2.2.2.1 _ hK' hsub'
    refine ⟨M / ‖G (q : ℂ)‖, ?_⟩
    intro z hz hzi
    have hzi' : ‖(q : ℂ) * z‖ < ρ := by
      rw [hnorm]
      linarith [(lt_div_iff₀ hqR).mp hzi]
    rw [hPGF z hzi, normalizedComplexPGF, norm_div]
    exact div_le_div_of_nonneg_right (hM _ ⟨z, hz, rfl⟩ hzi') (norm_nonneg _)
  · let U := {z : ℂ | ‖(R : ℂ) - z‖ < R}
    let V := {z : ℂ | ‖(ρ : ℂ) - z‖ < ρ}
    have hU (z : ℂ) (hz : z ∈ U) : (q : ℂ) * z ∈ V := by
      change ‖(ρ : ℂ) - (q : ℂ) * z‖ < ρ
      rw [← hρeq, ← mul_sub, hnorm]
      exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hqR).mp hz)
    have hmap : Tendsto (fun z : ℂ => (q : ℂ) * z) (𝓝[U] 0) (𝓝[V] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      have hUev : ∀ᶠ z in 𝓝[U] 0, z ∈ U := self_mem_nhdsWithin
      have hcont : Continuous fun z : ℂ => (q : ℂ) * z := by fun_prop
      refine ⟨?_, hUev.mono hU⟩
      simpa only [mul_zero] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := U))
    have hg : G (q : ℂ) = (((G (q : ℂ)).re : ℝ) : ℂ) := by
      have he : G (q : ℂ) = ((∑' j : ℕ, (w j : ℝ) * (q : ℝ) ^ j : ℝ) : ℂ) := by
        simp only [G, weightPGF, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [he, Complex.ofReal_re]
    refine (hG.2.2.2.2.2.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change G ((ρ : ℂ) - (q : ℂ) * z) / ((c : ℂ) * ((q : ℂ) * z) ^ (-(α : ℂ))) =
      weightPGF (stepWeights μ) ((R : ℂ) - z) / ((C : ℂ) * z ^ (-(α : ℂ)))
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp [U, Complex.norm_real, abs_of_pos hR] at hz
    rw [hPGF _ hz, normalizedComplexPGF, mul_sub, hρeq, hg,
      ← Complex.ofReal_neg, ← cpow_mul_pos hqR hz0 (-α)]
    push_cast [C]
    have he : ((q : ℂ) ^ (-(α : ℂ))) = (((q : ℝ) ^ (-α) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hqR.le, Complex.ofReal_neg]
    rw [he]
    field_simp [show (c : ℂ) ≠ 0 by exact_mod_cast hG.2.1.ne',
      show (((G (q : ℂ)).re : ℝ) : ℂ) ≠ 0 by exact_mod_cast hqG.ne',
      show ((((q : ℝ) ^ (-α)) : ℝ) : ℂ) ≠ 0 by exact_mod_cast (Real.rpow_pos_of_pos hqR _).ne',
      Complex.cpow_ne_zero_iff.mpr (Or.inl hz0)]

/-- The published disk condition survives a fixed positive interior normalization. -/
theorem largeBridge_normalize_exists (w : ℕ → ℝ≥0) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) :
    ∃ (q : ℝ≥0) (_hq : 0 < q)
      (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
      (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
      (R C : ℝ), LargeEndpointPGF (stepWeights (normalizedTiltAt w q hq0 hqtop)) R C α := by
  let q : ℝ≥0 := ⟨ρ / 2, by linarith [hG.1]⟩
  have hqr : (0 : ℝ) < q := half_pos hG.1
  have hq : 0 < q := hqr
  have hqρ : (q : ℝ) < ρ := half_lt_self hG.1
  have hqG := weightPGF_re_pos_of_exists hG.1 hG.2.2.2.1 (exists_weight_pos hG) hqr hqρ
  have h0 := stepTotalMass_tilt_ne_zero_of_pgf w (weightPGF w) ρ q hq hqρ hqG (fun _ _ => rfl)
  have ht := stepTotalMass_tilt_ne_top_of_pgf w (weightPGF w) ρ q hq hqρ hqG (fun _ _ => rfl)
  exact ⟨q, hq, h0, ht, _, _, largeBridge_normalizedDisk w hG q hq hqρ hqG h0 ht⟩

end BiconditionedTreesMaps
