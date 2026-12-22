module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
import BiconditionedTreesMaps.Proofs.CondensationStable
import BGW.Probability.OneLargeJump.FukNagaev
import BGW.Probability.RandomWalk.LatticeConcentration
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Local concentration under truncation and exponential tilting

The characteristic-function symmetrization adapts BGW's lattice concentration
proof (Copyright Igor Kortchemski, Apache-2.0).
-/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.RandomWalk MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology ComplexConjugate

namespace BiconditionedTreesMaps.Condensation

private theorem integer_defect_nonneg (k : ℤ) (t : ℝ) :
    0 ≤ 1 - (Complex.exp (t * (k : ℝ) * Complex.I)).re := by
  simpa [Complex.exp_re] using Real.cos_le_one (t * (k : ℝ))

private theorem integrable_integer_defect {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν]
    (f : α → ℤ) (t : ℝ) :
    Integrable (fun a => 1 - (Complex.exp (t * (f a : ℝ) * Complex.I)).re) ν := by
  refine (integrable_const (2 : ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ ?_)
  intro a
  rw [Real.norm_eq_abs]
  calc
    |1 - (Complex.exp (t * (f a : ℝ) * Complex.I)).re| ≤
        |(1 : ℝ)| + |(Complex.exp (t * (f a : ℝ) * Complex.I)).re| := abs_sub _ _
    _ ≤ 1 + ‖Complex.exp (t * (f a : ℝ) * Complex.I)‖ := by
      simpa only [abs_one] using add_le_add (le_refl (1 : ℝ))
        (Complex.abs_re_le_norm (Complex.exp (t * (f a : ℝ) * Complex.I)))
    _ = 2 := by norm_num [Complex.norm_exp, Complex.mul_re]

private theorem integerCharacter_sub (a b : ℤ) (t : ℝ) :
    Complex.exp (t * ((a - b : ℤ) : ℝ) * Complex.I) =
      Complex.exp (t * (a : ℝ) * Complex.I) *
        conj (Complex.exp (t * (b : ℝ) * Complex.I)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp [Complex.conj_I]
  ring

private theorem integerCharFun_symmetrization (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (t : ℝ) :
    1 - ‖integerCharFun ν t‖ ^ 2 =
      ∫ p : ℤ × ℤ, 1 - (Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)).re
        ∂ν.prod ν := by
  have hfg : Integrable (fun p : ℤ × ℤ =>
      Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)) (ν.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable ?_
    exact ae_of_all _ (fun p => by simp [Complex.norm_exp, Complex.mul_re])
  have hid : (∫ p : ℤ × ℤ, Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)
      ∂ν.prod ν) = integerCharFun ν t * conj (integerCharFun ν t) := by
    simp_rw [integerCharacter_sub]
    rw [integerCharFun_apply]
    exact (integral_prod_mul (μ := ν) (ν := ν)
      (fun k : ℤ => Complex.exp (t * (k : ℝ) * Complex.I))
      (fun k : ℤ => conj (Complex.exp (t * (k : ℝ) * Complex.I)))).trans
      (by rw [integral_conj])
  change 1 - ‖integerCharFun ν t‖ ^ 2 =
    ∫ p : ℤ × ℤ, 1 - RCLike.re (Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I))
      ∂ν.prod ν
  rw [integral_sub (integrable_const _) hfg.re, integral_const, integral_re hfg, hid,
    Complex.mul_conj']
  simp [← Complex.ofReal_pow]

private theorem integer_defect_atom_pair_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a b : ℤ) (t : ℝ) :
    ν.real {a} * ν.real {b} *
        (1 - (Complex.exp (t * ((a - b : ℤ) : ℝ) * Complex.I)).re) ≤
      1 - ‖integerCharFun ν t‖ ^ 2 := by
  have hh := setIntegral_le_integral (s := {(a, b)})
    (integrable_integer_defect (ν.prod ν) (fun p : ℤ × ℤ => p.1 - p.2) t)
    (ae_of_all _ (fun p => integer_defect_nonneg (p.1 - p.2) t))
  rw [integral_singleton] at hh
  have hm : (ν.prod ν).real {(a, b)} = ν.real {a} * ν.real {b} := by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  rw [hm] at hh
  simpa only [smul_eq_mul, integerCharFun_symmetrization] using hh


/-- For an integer law with two adjacent atoms of mass at least `p`, the maximum
convolution atom has a bound depending only on `p` and the walk length. -/
theorem intWalkProb_le_of_adjacent_atoms (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 0 < p) (j : ℤ)
    (hj : p ≤ ν.real {j}) (hj' : p ≤ ν.real {j + 1}) (n : ℕ) (hn : 0 < n) (k : ℤ) :
    intWalkProb ν n k ≤ (Real.sqrt Real.pi / (2 * p)) / Real.sqrt (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : 0 < (p / Real.pi) ^ 2 := sq_pos_of_pos (div_pos hp Real.pi_pos)
  have hφ (t : ℝ) (ht : t ∈ Icc (-Real.pi) Real.pi) :
      ‖integerCharFun ν t‖ ≤ Real.exp (-((p / Real.pi) ^ 2) * t ^ 2) := by
    have habs : |t| ≤ Real.pi := abs_le.mpr ht
    have hprod := mul_le_mul hj' hj hp.le (hj'.trans' hp.le)
    have hdef := integer_defect_atom_pair_le ν (j + 1) j t
    rw [add_sub_cancel_left] at hdef
    simp only [Int.cast_one, mul_one, Complex.exp_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, add_zero, one_mul, Real.exp_zero] at hdef
    have hcos := Real.cos_le_one_sub_mul_cos_sq habs
    have hbound : 2 * (p / Real.pi) ^ 2 * t ^ 2 ≤ 1 - ‖integerCharFun ν t‖ ^ 2 := by
      calc
        2 * (p / Real.pi) ^ 2 * t ^ 2 = p * p * (2 / Real.pi ^ 2 * t ^ 2) := by ring
        _ ≤ ν.real {j + 1} * ν.real {j} * (2 / Real.pi ^ 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
        _ ≤ ν.real {j + 1} * ν.real {j} * (1 - Real.cos t) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := hdef
    have he := Real.add_one_le_exp (-(2 * (p / Real.pi) ^ 2 * t ^ 2))
    have hsq : ‖integerCharFun ν t‖ ^ 2 ≤ (Real.exp (-((p / Real.pi) ^ 2) * t ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      push_cast
      convert (show ‖integerCharFun ν t‖ ^ 2 ≤
        Real.exp (-(2 * (p / Real.pi) ^ 2 * t ^ 2)) by linarith) using 2
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
  have hcont : Continuous (integerCharFun ν) := by
    unfold integerCharFun
    exact continuous_charFun
  have hins : IntervalIntegrable (fun t => ‖integerCharFun ν t‖ ^ n)
      volume (-Real.pi) Real.pi :=
    (hcont.norm.pow n).intervalIntegrable _ _
  let b := (n : ℝ) * (p / Real.pi) ^ 2
  have hb : 0 < b := mul_pos hnR hc
  have hgauss := integrable_exp_neg_mul_sq hb
  have hint : (∫ t in -Real.pi..Real.pi, ‖integerCharFun ν t‖ ^ n) ≤
      Real.sqrt (Real.pi / b) := by
    calc
      _ ≤ ∫ t in -Real.pi..Real.pi, Real.exp (-b * t ^ 2) := by
        apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          hins hgauss.intervalIntegrable
        intro t ht
        calc
          _ ≤ (Real.exp (-((p / Real.pi) ^ 2) * t ^ 2)) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) (hφ t ht) n
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [b]; ring
      _ ≤ ∫ t, Real.exp (-b * t ^ 2) := by
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        exact setIntegral_le_integral hgauss (ae_of_all _ fun _ => (Real.exp_pos _).le)
      _ = _ := integral_gaussian b
  have hconst : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / b) =
      (Real.sqrt Real.pi / (2 * p)) / Real.sqrt (n : ℝ) := by
    dsimp [b]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul hnR.le,
      Real.sqrt_sq (div_nonneg hp.le Real.pi_pos.le)]
    field_simp [Real.pi_pos.ne', hp.ne', (Real.sqrt_pos.2 hnR).ne']
  have hbound := (intWalk_atom_le_integral_norm_integerCharFun ν n k).trans
    (mul_le_mul_of_nonneg_left hint (by positivity))
  rw [hconst] at hbound
  exact hbound

open BGW.Probability.OneLargeJump

private theorem exp_le_one_add_quadratic_of_small_tilt {t H y η : ℝ}
    (ht : 0 ≤ t) (hH : 0 < H) (hy : y ≤ H) (htH : t * H ≤ 1) (hη : t * H ≤ η) :
    Real.exp (t * y) ≤ 1 + t * y + (1 / 2 + η) * t ^ 2 * y ^ 2 := by
  have he := Real.exp_bound' (mul_nonneg ht hH.le) htH (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at he
  have hres : Real.exp (t * H) - 1 - t * H ≤ (1 / 2 + η) * (t * H) ^ 2 := by
    have hc := mul_le_mul_of_nonneg_right hη (sq_nonneg (t * H))
    have hpos := pow_nonneg (mul_nonneg ht hH.le) 3
    linarith only [he, hc, hpos]
  have hben := exp_le_bennett ht hH hy
  have hcoeff : (Real.exp (t * H) - 1 - t * H) / H ^ 2 ≤ (1 / 2 + η) * t ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hH)).mpr
    convert hres using 1
    ring
  exact hben.trans (by nlinarith only [mul_le_mul_of_nonneg_left hcoeff (sq_nonneg y)])

/-- Exponential weighting restricted to centered steps below the given cutoff. -/
noncomputable def truncTiltWeight (m t b : ℝ) (k : ℤ) : ℝ :=
  if (k : ℝ) - m ≤ b then Real.exp (t * ((k : ℝ) - m)) else 0

theorem truncTiltWeight_nonneg (m t b : ℝ) (k : ℤ) :
    0 ≤ truncTiltWeight m t b k := by
  unfold truncTiltWeight
  split <;> positivity

private theorem truncTiltWeight_le {m t b : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    truncTiltWeight m t b k ≤ Real.exp (t * b) := by
  unfold truncTiltWeight
  split
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ‹_› ht)
  · positivity

theorem truncTiltWeight_integrable (ν : Measure ℤ) [IsFiniteMeasure ν]
    {m t b : ℝ} (ht : 0 ≤ t) : Integrable (truncTiltWeight m t b) ν :=
  (integrable_const (Real.exp (t * b))).mono'
    (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (truncTiltWeight_nonneg _ _ _ _)]
      exact truncTiltWeight_le ht k)

/-- Split the truncated exponential moment at a second cutoff. The quadratic estimate
below that cutoff keeps the variance coefficient arbitrarily close to one half. -/
theorem truncTiltMass_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (h₁ : Integrable (fun k : ℤ => (k : ℝ)) ν)
    (h₂ : Integrable (fun k : ℤ => ((k : ℝ) - mean ν) ^ 2) ν)
    {t b H η : ℝ} (ht : 0 ≤ t) (hH : 0 < H) (htH : t * H ≤ 1)
    (hη : t * H ≤ η) :
    (∫ k, truncTiltWeight (mean ν) t b k ∂ν) ≤
      1 + (1 / 2 + η) * t ^ 2 * variance ν +
        Real.exp (t * b) * ν.real {k : ℤ | H < (k : ℝ) - mean ν} := by
  let m := mean ν
  let E : Set ℤ := {k : ℤ | H < (k : ℝ) - m}
  let C := (1 / 2 + η) * t ^ 2
  have hη0 : 0 ≤ η := (mul_nonneg ht hH.le).trans hη
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlin := (h₁.sub (integrable_const m)).const_mul t
  have hquad := h₂.const_mul C
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hind := (integrable_const (Real.exp (t * b))).indicator hE (μ := ν)
  have he : ∫ k : ℤ, t * ((k : ℝ) - m) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub h₁ (integrable_const m), integral_const,
      probReal_univ, one_smul]
    change t * (m - m) = 0
    ring
  calc
    _ ≤ ∫ k : ℤ, 1 + t * ((k : ℝ) - m) + C * ((k : ℝ) - m) ^ 2 +
          E.indicator (fun _ => Real.exp (t * b)) k ∂ν := by
      apply integral_mono (truncTiltWeight_integrable ν ht)
        (((integrable_const (1 : ℝ)).add hlin).add hquad |>.add hind)
      intro k
      let y : ℝ := (k : ℝ) - m
      change truncTiltWeight m t b k ≤ 1 + t * y + C * y ^ 2 + _
      by_cases hy : y ≤ H
      · rw [indicator_of_notMem (show k ∉ E from not_lt.mpr hy), add_zero]
        have hexp := exp_le_one_add_quadratic_of_small_tilt ht hH hy htH hη
        have hle : truncTiltWeight m t b k ≤ Real.exp (t * y) := by
          unfold truncTiltWeight
          split
          · rfl
          · positivity
        exact hle.trans hexp
      · rw [indicator_of_mem (show k ∈ E from lt_of_not_ge hy)]
        have hy0 : 0 ≤ y := hH.le.trans (le_of_not_ge hy)
        exact (truncTiltWeight_le ht k).trans (le_add_of_nonneg_left (by positivity))
    _ = _ := by
      change Integrable (fun k : ℤ => t * ((k : ℝ) - m)) ν at hlin
      change Integrable (fun k : ℤ => C * ((k : ℝ) - m) ^ 2) ν at hquad
      have hsum : Integrable (fun k : ℤ => 1 + t * ((k : ℝ) - m)) ν :=
        (integrable_const (1 : ℝ)).add hlin
      have hsum' : Integrable (fun k : ℤ => 1 + t * ((k : ℝ) - m) + C * ((k : ℝ) - m) ^ 2) ν :=
        hsum.add hquad
      rw [integral_add hsum' hind, integral_add hsum hquad,
        integral_add (integrable_const (1 : ℝ)) hlin, integral_const, probReal_univ,
        one_smul, he, add_zero, integral_const_mul, integral_indicator_const _ hE, smul_eq_mul]
      change 1 + C * variance ν + ν.real E * _ = _
      rw [mul_comm (ν.real E)]

private noncomputable def truncTiltLaw (ν : Measure ℤ) (m t b : ℝ) : Measure ℤ :=
  ν.withDensity (fun k => ENNReal.ofReal
    (truncTiltWeight m t b k / ∫ j, truncTiltWeight m t b j ∂ν))

private theorem truncTiltLaw_probability (ν : Measure ℤ) [IsFiniteMeasure ν]
    {m t b : ℝ} (hpos : 0 < ∫ j, truncTiltWeight m t b j ∂ν) :
    IsProbabilityMeasure (truncTiltLaw ν m t b) := by
  let M := ∫ j, truncTiltWeight m t b j ∂ν
  have hn : ∀ k, 0 ≤ truncTiltWeight m t b k / M :=
    fun k => div_nonneg (truncTiltWeight_nonneg _ _ _ k) hpos.le
  rw [isProbabilityMeasure_iff_real, truncTiltLaw,
    withDensity_real_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
      (measurable_of_countable _).aestronglyMeasurable,
    integral_div, div_self hpos.ne']

private theorem truncTiltLaw_atom (ν : Measure ℤ) {m t b : ℝ} (hM : 0 < ∫ j, truncTiltWeight m t b j ∂ν)
    (k : ℤ) :
    (truncTiltLaw ν m t b).real {k} =
      truncTiltWeight m t b k / (∫ j, truncTiltWeight m t b j ∂ν) * ν.real {k} := by
  rw [truncTiltLaw, withDensity_real_apply _ (measurableSet_singleton _),
    lintegral_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (div_nonneg (truncTiltWeight_nonneg _ _ _ _) hM.le), measureReal_def]

/-- At a fixed integer endpoint, undo the truncated exponential tilt. -/
theorem truncTilt_local_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {m t b p : ℝ} (hp : 0 < p) (j : ℤ)
    (hM : 0 < ∫ k, truncTiltWeight m t b k ∂ν)
    (hj : p ≤ truncTiltWeight m t b j / (∫ k, truncTiltWeight m t b k ∂ν) * ν.real {j})
    (hj' : p ≤ truncTiltWeight m t b (j + 1) / (∫ k, truncTiltWeight m t b k ∂ν) *
      ν.real {j + 1})
    (n : ℕ) (hn : 0 < n) (k : ℤ) :
    (Measure.pi fun _ : Fin n => ν).real
      {z : Fin n → ℤ | (∑ i, z i) = k ∧ ∀ i, (z i : ℝ) - m ≤ b} ≤
      ((Real.sqrt Real.pi / (2 * p)) / Real.sqrt (n : ℝ)) *
        (∫ l, truncTiltWeight m t b l ∂ν) ^ n * Real.exp (-t * ((k : ℝ) - n * m)) := by
  let Q := truncTiltLaw ν m t b
  let M := ∫ l, truncTiltWeight m t b l ∂ν
  let E : Set (Fin n → ℤ) := {z | ∑ i, z i = k}
  let D : Set (Fin n → ℤ) := {z | ∀ i, (z i : ℝ) - m ≤ b}
  let P := Measure.pi fun _ : Fin n => ν
  let R := Measure.pi fun _ : Fin n => Q
  let W := Real.exp (-t * ((k : ℝ) - n * m)) * M ^ n
  let : IsProbabilityMeasure Q := truncTiltLaw_probability ν hM
  have hW : 0 < W := mul_pos (Real.exp_pos _) (pow_pos hM _)
  have heq : P.restrict (E ∩ D) = ENNReal.ofReal W • R.restrict E := by
    apply Measure.ext_of_singleton
    intro z
    rw [Measure.restrict_apply (measurableSet_singleton _), Measure.smul_apply,
      Measure.restrict_apply (measurableSet_singleton _)]
    by_cases hz : z ∈ E
    · have hEz : ({z} : Set (Fin n → ℤ)) ∩ E = {z} := by
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hz)
      rw [hEz]
      have hR : R.real {z} = ∏ i, (truncTiltWeight m t b (z i) / M * ν.real {z i}) := by
        simp only [R, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
        apply Finset.prod_congr rfl
        intro i _
        exact truncTiltLaw_atom ν hM (z i)
      have hP : P.real {z} = ∏ i, ν.real {z i} := by
        simp only [P, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      by_cases hDz : z ∈ D
      · rw [show ({z} : Set (Fin n → ℤ)) ∩ (E ∩ D) = {z} from
          inter_eq_left.mpr (singleton_subset_iff.mpr ⟨hz, hDz⟩)]
        apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R _)) |>.mp
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hW.le]
        change P.real {z} = W * R.real {z}
        rw [hR, hP, Finset.prod_mul_distrib, Finset.prod_div_distrib]
        have hprod : ∏ i, truncTiltWeight m t b (z i) =
            Real.exp (t * ((k : ℝ) - n * m)) := by
          simp only [truncTiltWeight, ite_eq_left (hDz _)]
          rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_cast
          rw [show ∑ i, z i = k from hz]
        rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp [W]
        rw [neg_mul, Real.exp_neg]
        field_simp [hM.ne', (Real.exp_pos (t * ((k : ℝ) - n * m))).ne']
        rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hM.ne')]
      · rw [show ({z} : Set (Fin n → ℤ)) ∩ (E ∩ D) = ∅ from
          Disjoint.inter_eq (disjoint_singleton_left.mpr (fun hm => hDz hm.2)), measure_empty]
        obtain ⟨i, hi⟩ := not_forall.mp hDz
        have hRzero : R.real {z} = 0 := by
          rw [hR]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [truncTiltWeight, hi]
        have hzR : R {z} = 0 := (ENNReal.toReal_eq_zero_iff (R {z})).mp hRzero |>.resolve_right
          (measure_ne_top _ _)
        simp [hzR]
    · have hEz : ({z} : Set (Fin n → ℤ)) ∩ E = ∅ :=
        Disjoint.inter_eq (disjoint_singleton_left.mpr hz)
      simp only [← inter_assoc, hEz, empty_inter, measure_empty, smul_zero]
  have hEqR := congrArg (fun μ : Measure (Fin n → ℤ) => μ.real univ) heq
  rw [measureReal_def, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hW.le,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] at hEqR
  change P.real (E ∩ D) = W * R.real E at hEqR
  change P.real (E ∩ D) ≤ _
  rw [hEqR, show R.real E = intWalkProb Q n k from pi_real_sum_eq_intWalkProb Q n k]
  have hjQ : p ≤ Q.real {j} := (truncTiltLaw_atom ν hM j).symm ▸ hj
  have hjQ' : p ≤ Q.real {j + 1} := (truncTiltLaw_atom ν hM (j + 1)).symm ▸ hj'
  have hb := intWalkProb_le_of_adjacent_atoms Q hp j hjQ hjQ' n hn k
  convert mul_le_mul_of_nonneg_left hb hW.le using 1
  dsimp [W]
  ring

end BiconditionedTreesMaps.Condensation
