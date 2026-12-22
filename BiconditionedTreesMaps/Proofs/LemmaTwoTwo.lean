module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Proofs of Lemma 2.2 (i) and (ii) (characteristic function bounds, large endpoint). -/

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
      ring_nf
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



private lemma tiltedCharacteristic_eq_stepCharFun (p : PMF ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : weightRadius (stepWeights p) = ENNReal.ofReal ρ)
    (b' : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b' n) * (k : ℝ)) * (p k).toReal))
    (hb : ∀ n, 0 < b' n ∧ b' n < ρ) (n : ℕ) (t : ℝ) :
    tiltedCharacteristic (stepWeights p) (b' n) t =
      stepCharFun (tiltRow p b' hθ n) t := by
  have hF : ∀ z : ℂ, ‖z‖ < ρ →
      HasSum (fun j : ℕ => ((p j).toReal : ℂ) * z ^ j) (weightPGF (stepWeights p) z) :=
    weightPGF_stepWeights_hasSum p hρ hrad
  rw [show tiltRow p b' hθ n = tiltedStepLaw p (Real.log (b' n)) (hθ n) from rfl,
    stepCharFun_tilt_eq p (weightPGF (stepWeights p)) hF (hb n).1 (hb n).2 (hθ n) t]
  unfold tiltedCharacteristic
  rw [mul_comm Complex.I (t : ℂ)]

private lemma lemmaTwoTwo_setup (p : PMF ℕ) (x : ℕ → ℕ) (b : ℕ → ℝ) (ρ c α : ℝ)
    (hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (hx : Tendsto (endpointRate x) atTop atTop)
    (hb : MatchesEndpoint (stepWeights p) x b) :
    ∃ (b' : ℕ → ℝ)
      (hθ : ∀ n, Summable (fun k : ℕ =>
        Real.exp (Real.log (b' n) * (k : ℝ)) * (p k).toReal)),
      b' =ᶠ[atTop] b ∧
      (∀ n, 0 < b' n ∧ b' n < ρ) ∧
      (∀ n, stepMean (tiltRow p b' hθ n) = tiltMean (stepWeights p) (b' n)) ∧
      (∀ᶠ n in atTop, stepMean (tiltRow p b' hθ n) = (x n : ℝ) / (n : ℝ)) ∧
      Tendsto b' atTop (𝓝 ρ) ∧
      Tendsto (fun n => 1 - b' n / ρ) atTop (𝓝[>] 0) ∧
      (∀ᶠ n in atTop, tiltSigma p b' hθ n =
        Real.sqrt (tiltedVariance (stepWeights p) (b n))) ∧
      Tendsto (fun n => tiltSigma p b' hθ n * (1 - b' n / ρ)) atTop (𝓝 (Real.sqrt α)) ∧
      Tendsto (fun n => Real.sqrt (tiltedVariance (stepWeights p) (b n)) *
        (1 - b n / ρ)) atTop (𝓝 (Real.sqrt α)) ∧
      (∀ᶠ n in atTop, 0 < Real.sqrt (tiltedVariance (stepWeights p) (b n))) ∧
      Tendsto (fun n => Real.sqrt (tiltedVariance (stepWeights p) (b n))) atTop atTop := by
  let w := stepWeights p
  have hρ : 0 < ρ := hG.1
  have hα : 0 < α := hG.2.2.1
  have hrad : weightRadius w = ENNReal.ofReal ρ := hG.2.2.2.1
  have hF : ∀ z : ℂ, ‖z‖ < ρ →
      HasSum (fun j : ℕ => ((p j).toReal : ℂ) * z ^ j) (weightPGF w z) :=
    weightPGF_stepWeights_hasSum p hρ hrad
  have hb_int : ∀ᶠ n in atTop, InteriorTilt w (b n) := hb.mono fun n hn => hn.1
  have hb_mean : ∀ᶠ n in atTop, tiltMean w (b n) = endpointRate x n := hb.mono fun n hn => hn.2
  have hb_poslt : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ := by
    filter_upwards [hb_int] with n hn
    refine ⟨hn.1, ?_⟩
    have hlt := hn.2
    rw [hrad] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mp hlt
  let b' : ℕ → ℝ := fun n => if h : 0 < b n ∧ b n < ρ then b n else ρ / 2
  have hb'_eq : b' =ᶠ[atTop] b := by
    filter_upwards [hb_poslt] with n hn
    simp [b', hn]
  have hb'_poslt : ∀ n, 0 < b' n ∧ b' n < ρ := by
    intro n
    dsimp [b']
    split_ifs with hn
    · exact hn
    · exact ⟨by linarith, by linarith⟩
  have hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b' n) * (k : ℝ)) * (p k).toReal) := by
    intro n
    have hbn := hb'_poslt n
    have hs := hF (b' n : ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hbn.1.le] using hbn.2)
    have hs' : Summable (fun k : ℕ => (p k).toReal * (b' n) ^ k) := by
      apply Complex.summable_ofReal.mp
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hs.summable
    convert hs' using 1
    funext k
    rw [exp_log_mul_natCast hbn.1 k]
    ring
  have hme (n : ℕ) : stepMean (tiltRow p b' hθ n) = tiltMean w (b' n) := by
    rw [show tiltRow p b' hθ n = tiltedStepLaw p (Real.log (b' n)) (hθ n) from rfl,
      stepMean_tilt_eq_natPower p (hb'_poslt n).1 (hθ n)]
    unfold tiltMean
    rfl
  have hx_div : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop atTop := by
    have heq : endpointRate x =ᶠ[atTop] fun n : ℕ => (x n : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      rw [endpointRate, max_eq_left hn1]
    exact hx.congr' heq
  have hmatch : ∀ᶠ n in atTop, stepMean (tiltRow p b' hθ n) = (x n : ℝ) / (n : ℝ) := by
    filter_upwards [hb'_eq, hb_mean, eventually_ge_atTop (1 : ℕ)] with n hbn hbm hn1
    rw [hme n, hbn, hbm, endpointRate, max_eq_left hn1]
  have hlim : Tendsto b' atTop (𝓝 ρ) := by
    have hm : Tendsto (fun n => stepMean (tiltRow p b' hθ n)) atTop atTop :=
      hx_div.congr' (hmatch.mono fun n hn => hn.symm)
    exact (tendsto_tilt_toRadius_of_tendsto_mean_atTop p (weightPGF w) hρ hF b' hθ
      (Eventually.of_forall hb'_poslt) hm).mono_right nhdsWithin_le_nhds
  have hδlim : Tendsto (fun n => 1 - b' n / ρ) atTop (𝓝[>] 0) :=
    tendsto_delta_nhdsGT hρ (Eventually.of_forall hb'_poslt) hlim
  have hpart1 := moment_limits_part1 p hG hθ (Eventually.of_forall hb'_poslt) hmatch hδlim hx_div
  obtain ⟨-, hσε, hσpos, -⟩ := hpart1
  have hvar (n : ℕ) : stepVariance (tiltRow p b' hθ n) = tiltedVariance w (b' n) := by
    have hbn := hb'_poslt n
    have hsecond : stepSecondMoment (tiltRow p b' hθ n) = tiltedRawSecond w (b' n) := by
      change stepRawMoment (tiltRow p b' hθ n) 2 = tiltedRawSecond w (b' n)
      rw [show tiltRow p b' hθ n = tiltedStepLaw p (Real.log (b' n)) (hθ n) from rfl,
        stepRawMoment_tiltedStepLaw, tiltMass_eq_tsum_natPower p hbn.1]
      unfold tiltedRawSecond
      congr 1
      · apply tsum_congr
        intro j
        rw [exp_log_mul_natCast hbn.1 j, stepWeights_coe_eq_toReal]
        ring
      · rw [weightPGF_re_eq_tsum w hρ hrad hbn.1 hbn.2]
        apply tsum_congr
        intro j
        rw [stepWeights_coe_eq_toReal]
    unfold stepVariance tiltedVariance
    rw [hsecond, hme n]
  have hσ_eq : (fun n => tiltSigma p b' hθ n) =ᶠ[atTop]
      fun n => Real.sqrt (tiltedVariance w (b n)) := by
    filter_upwards [hb'_eq] with n hbn
    change Real.sqrt (stepVariance (tiltRow p b' hθ n)) =
      Real.sqrt (tiltedVariance w (b n))
    rw [hvar n, hbn]
  have hσpos' : ∀ᶠ n in atTop, 0 < Real.sqrt (tiltedVariance w (b n)) := by
    filter_upwards [hσpos, hσ_eq] with n hpos heq
    rwa [← heq]
  have hσδ : Tendsto (fun n => Real.sqrt (tiltedVariance w (b n)) * (1 - b n / ρ))
      atTop (𝓝 (Real.sqrt α)) := by
    refine hσε.congr' ?_
    filter_upwards [hσ_eq, hb'_eq] with n heq hbn
    rw [heq, hbn]
  have hδlim_b : Tendsto (fun n => 1 - b n / ρ) atTop (𝓝[>] 0) := by
    refine hδlim.congr' ?_
    filter_upwards [hb'_eq] with n hbn
    rw [hbn]
  have hδpos : ∀ᶠ n in atTop, 0 < 1 - b n / ρ := hδlim_b.eventually self_mem_nhdsWithin
  have hσ_equiv : (fun n => Real.sqrt (tiltedVariance w (b n))) ~[atTop]
      (fun n => Real.sqrt α / (1 - b n / ρ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [hδpos] with n hn
      exact div_ne_zero (Real.sqrt_pos.mpr hα).ne' hn.ne')]
    have hratio : (fun n => Real.sqrt (tiltedVariance w (b n)) /
        (Real.sqrt α / (1 - b n / ρ))) =ᶠ[atTop]
        fun n => Real.sqrt (tiltedVariance w (b n)) * (1 - b n / ρ) / Real.sqrt α := by
      filter_upwards [hδpos] with n hn
      field_simp [hn.ne']
    have hlim' := hσδ.div_const (Real.sqrt α)
    rw [div_self (Real.sqrt_pos.mpr hα).ne'] at hlim'
    exact hlim'.congr' hratio.symm
  have hσtop : Tendsto (fun n => Real.sqrt (tiltedVariance w (b n))) atTop atTop :=
    tendsto_sigma_atTop hα hσ_equiv hδlim_b
  exact ⟨b', hθ, hb'_eq, hb'_poslt, hme, hmatch, hlim, hδlim, hσ_eq, hσε, hσδ, hσpos', hσtop⟩

/-- Lemma 2.2 (i). -/
theorem lemma_2_2_i_proof (p : PMF ℕ) (x : ℕ → ℕ) (b : ℕ → ℝ) (ρ c α : ℝ)
    (_hspan : WeightSpanOne (stepWeights p))
    (_hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop)
    (_hb : MatchesEndpoint (stepWeights p) x b) :
    let σ := fun n => Real.sqrt (tiltedVariance (stepWeights p) (b n))
    (∀ᶠ n in atTop, 0 < σ n) ∧
    ∀ η' : ℝ, 0 < η' → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in atTop, ∀ s : ℝ, η' * σ n ≤ |s| → |s| ≤ Real.pi * σ n →
        ‖tiltedCharacteristic (stepWeights p) (b n) (s / σ n)‖ ≤ C * σ n ^ (-α) := by
  intro σ
  obtain ⟨b', hθ, hb'_eq, hb'_poslt, hme, hmatch, hlim, hδlim, hσ_eq, hσε, hσδ, hσpos, hσtop⟩ :=
    lemmaTwoTwo_setup p x b ρ c α _hG _hx _hb
  have hρ : 0 < ρ := _hG.1
  have hc : 0 < c := _hG.2.1
  have hα : 0 < α := _hG.2.2.1
  have hrad : weightRadius (stepWeights p) = ENNReal.ofReal ρ := _hG.2.2.2.1
  have hF : ∀ z : ℂ, ‖z‖ < ρ →
      HasSum (fun j : ℕ => ((p j).toReal : ℂ) * z ^ j) (weightPGF (stepWeights p) z) :=
    weightPGF_stepWeights_hasSum p hρ hrad
  refine ⟨hσpos, fun η' hη' => ?_⟩
  obtain ⟨C, hC, hfar⟩ := eventually_far p hc hα hθ _hG hF
    (Eventually.of_forall hb'_poslt) hlim hσε hη'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfar, hσ_eq, hb'_eq] with n hfn hσn hbn s hs1 hs2
  have hσn' : tiltSigma p b' hθ n = σ n := hσn
  rw [← hσn'] at hs1 hs2 ⊢
  rw [← hbn, tiltedCharacteristic_eq_stepCharFun p hρ hrad b' hθ hb'_poslt n
    (s / tiltSigma p b' hθ n)]
  exact hfn s hs1 hs2

/-- Lemma 2.2 (ii). -/
theorem lemma_2_2_ii_proof (p : PMF ℕ) (x : ℕ → ℕ) (b : ℕ → ℝ) (ρ c α : ℝ)
    (_hspan : WeightSpanOne (stepWeights p))
    (_hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop)
    (_hb : MatchesEndpoint (stepWeights p) x b) :
    let σ := fun n => Real.sqrt (tiltedVariance (stepWeights p) (b n))
    (∀ᶠ n in atTop, 0 < σ n) ∧
    ∃ η' C : ℝ, 0 < η' ∧ 0 < C ∧
      ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 < q ∧ q < 1 ∧
        ∀ᶠ n in atTop, ∀ s : ℝ, η ≤ |s| → |s| ≤ η' * σ n →
          ‖tiltedCharacteristic (stepWeights p) (b n) (s / σ n)‖ ≤ min q (C * |s| ^ (-α)) := by
  intro σ
  obtain ⟨b', hθ, hb'_eq, hb'_poslt, hme, hmatch, hlim, hδlim, hσ_eq, hσε, hσδ, hσpos, hσtop⟩ :=
    lemmaTwoTwo_setup p x b ρ c α _hG _hx _hb
  have hρ : 0 < ρ := _hG.1
  have hc : 0 < c := _hG.2.1
  have hα : 0 < α := _hG.2.2.1
  have hrad : weightRadius (stepWeights p) = ENNReal.ofReal ρ := _hG.2.2.2.1
  have hF : ∀ z : ℂ, ‖z‖ < ρ →
      HasSum (fun j : ℕ => ((p j).toReal : ℂ) * z ^ j) (weightPGF (stepWeights p) z) :=
    weightPGF_stepWeights_hasSum p hρ hrad
  refine ⟨hσpos, ?_⟩
  obtain ⟨η₀, hη₀_pos, hker₀⟩ := eventually_kernel p hc hα hρ hθ _hG hF
    (Eventually.of_forall hb'_poslt) hlim hσε
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨C_pt, hC_pt_pos, hpt⟩ := eventually_powerTail p hc hα hθ _hG hF
    (Eventually.of_forall hb'_poslt) hlim hσε
  set η' : ℝ := min η₀ 1 with hη'def
  set C : ℝ := 3 * max C_pt 1 with hCdef
  refine ⟨η', C, by rw [hη'def]; exact lt_min hη₀_pos one_pos,
    by rw [hCdef]; positivity, ?_⟩
  intro η hη
  let κ : ℝ := (1 + η ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2)
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hκ_lt : κ < 1 := by
    dsimp [κ]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · have : 0 < η ^ 2 / (2 * Real.pi ^ 2 * α) := by positivity
      linarith
    · linarith
  let ε : ℝ := (1 - κ) / (2 * (1 + κ))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    apply div_pos
    · linarith
    · positivity
  have hε_lt1 : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one (by positivity : (0 : ℝ) < 2 * (1 + κ))]
    linarith
  let q : ℝ := ((1 + ε) / (1 - ε)) * κ
  have hq_pos : 0 < q := by
    dsimp [q]
    apply mul_pos
    · apply div_pos
      · linarith
      · linarith
    · exact hκ_pos
  have hq_lt : q < 1 := by
    have h1 : (1 : ℝ) + κ ≠ 0 := by positivity
    have h3 : (1 : ℝ) + 3 * κ ≠ 0 := by positivity
    have hnum : 1 + ε = (3 + κ) / (2 * (1 + κ)) := by
      dsimp [ε]
      field_simp [h1]
      ring
    have hden : 1 - ε = (1 + 3 * κ) / (2 * (1 + κ)) := by
      dsimp [ε]
      field_simp [h1]
      ring
    have hratio : (1 + ε) / (1 - ε) = (3 + κ) / (1 + 3 * κ) := by
      rw [hnum, hden]
      field_simp [h3, h1]
    have hdenpos : 0 < 1 + 3 * κ := by positivity
    have hκ2 : κ ^ 2 < 1 := by nlinarith
    dsimp [q]
    rw [hratio, div_mul_eq_mul_div, div_lt_one hdenpos]
    nlinarith
  refine ⟨q, hq_pos, hq_lt, ?_⟩
  obtain ⟨η_ε, hη_ε_pos, hker_ε⟩ := eventually_kernel p hc hα hρ hθ _hG hF
    (Eventually.of_forall hb'_poslt) hlim hσε hε_pos hε_lt1
  obtain ⟨C_far, hC_far_pos, hfar⟩ := eventually_far p hc hα hθ _hG hF
    (Eventually.of_forall hb'_poslt) hlim hσε hη_ε_pos
  have hσ_large : ∀ᶠ n in atTop, 1 ≤ σ n ∧ C_far * σ n ^ (-α) ≤ q := by
    have h0 : Tendsto (fun n => C_far * σ n ^ (-α)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n => σ n ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα).comp hσtop
      simpa using hpow.const_mul C_far
    filter_upwards [hσtop.eventually_ge_atTop 1, h0.eventually_lt_const hq_pos] with n hn1 hn2
    exact ⟨hn1, hn2.le⟩
  filter_upwards [hker₀, hker_ε, hpt, hfar, hσ_eq, hσpos, hb'_eq, hσ_large] with n
    hk0 hkε hptn hfarn hσn hσposn hbn hlarge s hs1 hs2
  have hσn' : tiltSigma p b' hθ n = σ n := hσn
  rw [← hσn'] at hs2 hlarge ⊢
  rw [← hbn, tiltedCharacteristic_eq_stepCharFun p hρ hrad b' hθ hb'_poslt n
    (s / tiltSigma p b' hθ n)]
  have hCbound : ‖stepCharFun (tiltRow p b' hθ n)
      (s / tiltSigma p b' hθ n)‖ ≤ C * |s| ^ (-α) := by
    rcases lt_or_ge |s| 1 with hs_lt | hs_ge
    · have hs_le : |s| ≤ η₀ * tiltSigma p b' hθ n :=
        le_trans hs2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hk0.1))
      have hk := hk0.2 s hs_le
      have hbase_ge : 1 ≤ 1 + s ^ 2 / (2 * Real.pi ^ 2 * α) := by
        have : 0 ≤ s ^ 2 / (2 * Real.pi ^ 2 * α) := by positivity
        linarith
      have hpow_le : (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hbase_ge (by linarith)
      have hnorm_le : ‖stepCharFun (tiltRow p b' hθ n)
          (s / tiltSigma p b' hθ n)‖ ≤ 3 := by
        refine hk.trans ?_
        calc
          (1 + (1 : ℝ) / 2) / (1 - (1 : ℝ) / 2) *
              (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2)
              ≤ (1 + (1 : ℝ) / 2) / (1 - (1 : ℝ) / 2) * 1 :=
                mul_le_mul_of_nonneg_left hpow_le (by norm_num)
          _ ≤ 3 := by norm_num
      have hs_pos : 0 < |s| := lt_of_lt_of_le hη hs1
      have hs_inv_ge : 1 ≤ |s| ^ (-α) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs_pos hs_lt.le (by linarith)
      have hCge3 : (3 : ℝ) ≤ C := by
        rw [hCdef]
        have : (1 : ℝ) ≤ max C_pt 1 := le_max_right _ _
        nlinarith
      calc
        ‖stepCharFun (tiltRow p b' hθ n) (s / tiltSigma p b' hθ n)‖ ≤ 3 := hnorm_le
        _ ≤ C := hCge3
        _ = C * 1 := by ring
        _ ≤ C * |s| ^ (-α) :=
          mul_le_mul_of_nonneg_left hs_inv_ge (by
            rw [hCdef]
            positivity)
    · have hs_pi : |s| ≤ Real.pi * tiltSigma p b' hθ n := by
        calc
          |s| ≤ η' * tiltSigma p b' hθ n := hs2
          _ ≤ 1 * tiltSigma p b' hθ n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hk0.1)
          _ = tiltSigma p b' hθ n := one_mul _
          _ ≤ Real.pi * tiltSigma p b' hθ n :=
            le_mul_of_one_le_left (le_of_lt hk0.1) (by linarith [Real.two_le_pi])
      have hk := hptn s hs_ge hs_pi
      have hCge : C_pt ≤ C := by
        rw [hCdef]
        have : C_pt ≤ max C_pt 1 := le_max_left _ _
        nlinarith
      exact hk.trans (mul_le_mul_of_nonneg_right hCge (Real.rpow_nonneg (abs_nonneg s) _))
  have hqbound : ‖stepCharFun (tiltRow p b' hθ n)
      (s / tiltSigma p b' hθ n)‖ ≤ q := by
    by_cases hs_ker : |s| ≤ η_ε * tiltSigma p b' hθ n
    · have hk := hkε.2 s hs_ker
      have hs_sq : η ^ 2 ≤ s ^ 2 := by
        have h := pow_le_pow_left₀ hη.le hs1 2
        rwa [sq_abs] at h
      have hbase_le : 1 + η ^ 2 / (2 * Real.pi ^ 2 * α) ≤
          1 + s ^ 2 / (2 * Real.pi ^ 2 * α) := by
        have : 0 < 2 * Real.pi ^ 2 * α := by positivity
        gcongr
      have hpow_le : (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) ≤ κ := by
        dsimp [κ]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
      calc
        ‖stepCharFun (tiltRow p b' hθ n) (s / tiltSigma p b' hθ n)‖
            ≤ ((1 + ε) / (1 - ε)) *
                (1 + s ^ 2 / (2 * Real.pi ^ 2 * α)) ^ (-α / 2) := hk
        _ ≤ ((1 + ε) / (1 - ε)) * κ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = q := rfl
    · push Not at hs_ker
      have hs_pi : |s| ≤ Real.pi * tiltSigma p b' hθ n := by
        calc
          |s| ≤ η' * tiltSigma p b' hθ n := hs2
          _ ≤ 1 * tiltSigma p b' hθ n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hk0.1)
          _ = tiltSigma p b' hθ n := one_mul _
          _ ≤ Real.pi * tiltSigma p b' hθ n :=
            le_mul_of_one_le_left (le_of_lt hk0.1) (by linarith [Real.two_le_pi])
      have hk := hfarn s hs_ker.le hs_pi
      exact hk.trans hlarge.2
  exact le_min hqbound hCbound

end BiconditionedTreesMaps
