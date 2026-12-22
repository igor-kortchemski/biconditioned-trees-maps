module

public import BiconditionedTreesMaps.Proofs.CondensationPath
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Residual quadratic energy for condensation paths -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction BGW.StableTrees.Attraction.GaussianBranch
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace BiconditionedTreesMaps.CondensationPath

private noncomputable def cappedSquare (c x : ℝ) : ℝ :=
  if |x| ≤ c then x ^ 2 else 0

private lemma cappedSquare_nonneg (c x : ℝ) : 0 ≤ cappedSquare c x := by
  unfold cappedSquare
  split_ifs <;> positivity

private lemma measurable_cappedSquare (c : ℝ) : Measurable (cappedSquare c) := by
  unfold cappedSquare
  apply Measurable.ite (measurableSet_le (by fun_prop : Measurable fun x : ℝ => |x|)
    measurable_const)
  · exact measurable_id.pow_const 2
  · exact measurable_const

private lemma abs_cappedSquare_le (c x : ℝ) : |cappedSquare c x| ≤ c ^ 2 := by
  by_cases h : |x| ≤ c
  · rw [cappedSquare, ite_eq_left h, abs_of_nonneg (sq_nonneg x)]
    calc
      x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h 2
  · simp only [cappedSquare, h, ↓reduceIte, abs_zero]
    positivity

private lemma integral_cappedSquare (ν : Measure ℤ) (c : ℝ) :
    (∫ z : ℤ, cappedSquare c (z : ℝ) ∂ν) = truncSecondMoment ν c := by
  rw [truncSecondMoment, ← integral_indicator MeasurableSet.of_discrete]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases h : |(z : ℝ)| ≤ c
  · simp [cappedSquare, h]
  · simp [cappedSquare, h]

private lemma integral_pi_cappedSquare (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (m : ℝ) (k : ℕ) (c : ℝ) :
    (∫ y : Fin k → ℝ, ∑ i, cappedSquare c (y i + m)
      ∂(Measure.pi fun _ : Fin k => ν.map (fun z : ℤ => (z : ℝ) + (-m)))) =
      (k : ℝ) * truncSecondMoment ν c := by
  let ρ : Measure ℝ := ν.map (fun z : ℤ => (z : ℝ) + (-m))
  let _ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (ν.map _))
  have hmeas (i : Fin k) : Measurable (fun y : Fin k → ℝ => cappedSquare c (y i + m)) := by
    have hcoord : Measurable (fun y : Fin k → ℝ => y i + m) :=
      (measurable_pi_apply i).add measurable_const
    exact (measurable_cappedSquare c).comp hcoord
  have hint (i : Fin k) : Integrable (fun y : Fin k → ℝ => cappedSquare c (y i + m))
      (Measure.pi fun _ : Fin k => ρ) := by
    apply Integrable.of_bound (hmeas i).aestronglyMeasurable (c ^ 2)
    filter_upwards [] with y
    exact abs_cappedSquare_le c (y i + m)
  change (∫ y : Fin k → ℝ, ∑ i, cappedSquare c (y i + m)
    ∂(Measure.pi fun _ : Fin k => ρ)) = _
  rw [integral_finsetSum _ (fun i _ => hint i)]
  rw [show (k : ℝ) * truncSecondMoment ν c = ∑ _i : Fin k, truncSecondMoment ν c by simp]
  apply Finset.sum_congr rfl
  intro i _
  have heval := measurePreserving_eval (fun _ : Fin k => ρ) i
  have heq := integral_comp_eval (μ := fun _ : Fin k => ρ) (i := i)
    (f := fun x : ℝ => cappedSquare c (x + m))
    ((measurable_cappedSquare c).comp (measurable_id.add measurable_const)).aestronglyMeasurable
  rw [heq]
  dsimp [ρ]
  rw [integral_map (f := fun x : ℝ => cappedSquare c (x + m))
    (measurable_of_countable _).aemeasurable
    ((measurable_cappedSquare c).comp (measurable_id.add measurable_const)).aestronglyMeasurable]
  have heq : (fun x : ℤ => cappedSquare c ((x : ℝ) + -m + m)) =
      (fun x : ℤ => cappedSquare c (x : ℝ)) := by
    funext x
    congr 1
    ring
  rw [heq]
  exact integral_cappedSquare ν c

private lemma measureReal_le_integral_div {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g)
    (hg0 : ∀ ω, 0 ≤ g ω) (hgi : Integrable g P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < g ω} ≤ (∫ ω, g ω ∂P) / ε := by
  have hsub : {ω | ε < g ω} ⊆ {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (g ω)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal hω.le
  apply (measureReal_mono hsub).trans
  have hmark := meas_ge_le_lintegral_div (μ := P)
    hg.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0),
    ← ENNReal.ofReal_div_of_pos hε] at hmark
  change (P {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (g ω)}).toReal ≤ _
  have hnon : 0 ≤ (∫ ω, g ω ∂P) / ε := div_nonneg (integral_nonneg hg0) hε.le
  simpa only [ENNReal.toReal_ofReal hnon] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark

private lemma pi_exists_abs_large_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (m : ℝ) (k : ℕ) (c : ℝ) :
    (Measure.pi fun _ : Fin k => ν.map (fun z : ℤ => (z : ℝ) + (-m))).real
      {y | ∃ i, c < |y i + m|} ≤ (k : ℝ) * ν.real {z : ℤ | c < |(z : ℝ)|} := by
  let ρ : Measure ℝ := ν.map (fun z : ℤ => (z : ℝ) + (-m))
  let _ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (ν.map _))
  change (Measure.pi fun _ : Fin k => ρ).real {y | ∃ i, c < |y i + m|} ≤ _
  rw [show {y : Fin k → ℝ | ∃ i, c < |y i + m|} =
    ⋃ i, {y : Fin k → ℝ | c < |y i + m|} by ext y; simp]
  apply (measureReal_iUnion_fintype_le _).trans
  rw [show (k : ℝ) * ν.real {z : ℤ | c < |(z : ℝ)|} =
    ∑ _i : Fin k, ν.real {z : ℤ | c < |(z : ℝ)|} by simp]
  apply Finset.sum_le_sum
  intro i _
  have heval := measurePreserving_eval (fun _ : Fin k => ρ) i
  have hset : MeasurableSet {x : ℝ | c < |x + m|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_id.add measurable_const))
  change (Measure.pi fun _ : Fin k => ρ).real
    (Function.eval i ⁻¹' {x : ℝ | c < |x + m|}) ≤ _
  apply le_of_eq
  calc
    (Measure.pi fun _ : Fin k => ρ).real (Function.eval i ⁻¹' {x : ℝ | c < |x + m|}) =
        ((Measure.pi fun _ : Fin k => ρ).map (Function.eval i)).real {x : ℝ | c < |x + m|} :=
      (map_measureReal_apply heval.measurable hset).symm
    _ = ρ.real {x : ℝ | c < |x + m|} := by rw [heval.map_eq]
    _ = ν.real {z : ℤ | c < |(z : ℝ)|} := by
      dsimp [ρ]
      rw [map_measureReal_apply (measurable_of_countable _) hset]
      congr 1
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      ring_nf

/-- The raw square sum of independent recentered steps is negligible at scale `e²`
when both the capped second moments and the coordinate tails are negligible. -/
theorem tendsto_pi_rawSquares_div_sq
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {e : ℕ → ℝ}
    (he : ∀ᶠ n : ℕ in atTop, 0 < e n)
    (hmoment : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => (n : ℝ) * truncSecondMoment ν (δ * e n) / e n ^ 2)
      atTop (𝓝 0))
    (htail : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | δ * e n < |(z : ℝ)|}) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      (Measure.pi fun _ : Fin (n - 1) => ν.map (fun z : ℤ => (z : ℝ) + (-mean ν))).real
        {y | η * e n ^ 2 < ∑ i, (y i + mean ν) ^ 2}) atTop (𝓝 0) := by
  let δ : ℝ := 1
  have hδ : 0 < δ := by norm_num [δ]
  have hRHS := ((hmoment δ hδ).div_const η).add (htail δ hδ)
  rw [zero_div, zero_add] at hRHS
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hRHS
  filter_upwards [he] with n hen
  let m := mean ν
  let k := n - 1
  let P : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => ν.map (fun z : ℤ => (z : ℝ) + (-m))
  let cap : (Fin k → ℝ) → ℝ := fun y => ∑ i, cappedSquare (δ * e n) (y i + m)
  let raw : (Fin k → ℝ) → ℝ := fun y => ∑ i, (y i + m) ^ 2
  let large : Set (Fin k → ℝ) := {y | ∃ i, δ * e n < |y i + m|}
  have hP : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hcapmeas : Measurable cap := by
    dsimp [cap]
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_cappedSquare _).comp ((measurable_pi_apply i).add measurable_const)
  have hcap0 : ∀ y, 0 ≤ cap y := by
    intro y
    exact Finset.sum_nonneg fun _ _ => cappedSquare_nonneg _ _
  have hcapi : Integrable cap P := by
    apply Integrable.of_bound hcapmeas.aestronglyMeasurable ((k : ℝ) * (δ * e n) ^ 2)
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (hcap0 y)]
    calc
      cap y ≤ ∑ _i : Fin k, (δ * e n) ^ 2 :=
        Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_cappedSquare_le _ _)
      _ = (k : ℝ) * (δ * e n) ^ 2 := by simp
  have hsubset : {y : Fin k → ℝ | η * e n ^ 2 < raw y} ⊆
      {y | η * e n ^ 2 < cap y} ∪ large := by
    intro y hy
    by_cases hl : y ∈ large
    · exact Or.inr hl
    · left
      change η * e n ^ 2 < raw y at hy
      change η * e n ^ 2 < cap y
      apply lt_of_lt_of_le hy
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      have hi : |y i + m| ≤ δ * e n := by
        by_contra hnot
        exact hl ⟨i, lt_of_not_ge hnot⟩
      simp [cappedSquare, hi]
  change P.real {y | η * e n ^ 2 < raw y} ≤ _
  apply (measureReal_mono hsubset).trans
  apply (measureReal_union_le _ _).trans
  have hmark : P.real {y | η * e n ^ 2 < cap y} ≤
      ((k : ℝ) * truncSecondMoment ν (δ * e n)) / (η * e n ^ 2) := by
    have hmarkov := measureReal_le_integral_div P hcapmeas hcap0 hcapi
      (mul_pos hη (sq_pos_of_pos hen))
    rw [show (∫ y, cap y ∂P) = (k : ℝ) * truncSecondMoment ν (δ * e n) by
      exact integral_pi_cappedSquare ν m k (δ * e n)] at hmarkov
    exact hmarkov
  have htail' : P.real large ≤ (k : ℝ) * ν.real {z : ℤ | δ * e n < |(z : ℝ)|} := by
    exact pi_exists_abs_large_le ν m k (δ * e n)
  have hk : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hfirst : ((k : ℝ) * truncSecondMoment ν (δ * e n)) / (η * e n ^ 2) ≤
      ((n : ℝ) * truncSecondMoment ν (δ * e n) / e n ^ 2) / η := by
    have heq : ((k : ℝ) * truncSecondMoment ν (δ * e n)) / (η * e n ^ 2) =
        ((k : ℝ) * truncSecondMoment ν (δ * e n) / e n ^ 2) / η := by
      field_simp [hη.ne', hen.ne']
    rw [heq]
    apply div_le_div_of_nonneg_right _ hη.le
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hk (truncSecondMoment_nonneg' _)
  have hsecond : (k : ℝ) * ν.real {z : ℤ | δ * e n < |(z : ℝ)|} ≤
      (n : ℝ) * ν.real {z : ℤ | δ * e n < |(z : ℝ)|} :=
    mul_le_mul_of_nonneg_right hk measureReal_nonneg
  exact add_le_add (hmark.trans hfirst) (htail'.trans hsecond)

/-- Finite second moments give the normalized capped-moment limit whenever `n/e² → 0`. -/
theorem tendsto_nat_mul_truncSecondMoment_div_sq_of_finite
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hfin : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν)
    {e : ℕ → ℝ} (he : Tendsto (fun n : ℕ => (n : ℝ) / e n ^ 2) atTop (𝓝 0))
    (δ : ℝ) (_hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment ν (δ * e n) / e n ^ 2)
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ => (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) * ((n : ℝ) / e n ^ 2))
      atTop (𝓝 0) := by simpa using he.const_mul (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Eventually.of_forall fun n => div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (truncSecondMoment_nonneg' _)) (sq_nonneg _)
  · filter_upwards [] with n
    have hK : truncSecondMoment ν (δ * e n) ≤ ∫ z : ℤ, (z : ℝ) ^ 2 ∂ν :=
      setIntegral_le_integral hfin (Eventually.of_forall fun z => sq_nonneg (z : ℝ))
    calc
      (n : ℝ) * truncSecondMoment ν (δ * e n) / e n ^ 2 ≤
          (n : ℝ) * (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) / e n ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _))
          (sq_nonneg _)
      _ = (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) * ((n : ℝ) / e n ^ 2) := by ring

/-- Finite second moments also give the normalized coordinate-tail limit. -/
theorem tendsto_nat_mul_absTail_of_finite
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hfin : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν)
    {e : ℕ → ℝ} (he : Tendsto (fun n : ℕ => (n : ℝ) / e n ^ 2) atTop (𝓝 0))
    (hepos : ∀ᶠ n : ℕ in atTop, 0 < e n)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | δ * e n < |(z : ℝ)|})
      atTop (𝓝 0) := by
  have hδepos : ∀ᶠ n : ℕ in atTop, 0 < δ * e n := by
    filter_upwards [hepos] with n hn
    exact mul_pos hδ hn
  have hbound : Tendsto (fun n : ℕ =>
      (n : ℝ) * ((∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) / (δ * e n) ^ 2)) atTop (𝓝 0) := by
    have hh := he.const_mul ((∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) / δ ^ 2)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hδepos] with n hn
    field_simp [hδ.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  · filter_upwards [hδepos] with n hn
    have hsub : {z : ℤ | δ * e n < |(z : ℝ)|} ⊆
        {z : ℤ | (δ * e n) ^ 2 < (z : ℝ) ^ 2} := by
      intro z hz
      change δ * e n < |(z : ℝ)| at hz
      change (δ * e n) ^ 2 < (z : ℝ) ^ 2
      nlinarith [sq_abs (z : ℝ), sq_nonneg (|(z : ℝ)| - δ * e n)]
    have hm := measureReal_le_integral_div ν (by fun_prop)
      (fun z : ℤ => sq_nonneg (z : ℝ)) hfin (sq_pos_of_pos hn)
    calc
      (n : ℝ) * ν.real {z : ℤ | δ * e n < |(z : ℝ)|} ≤
          (n : ℝ) * ν.real {z : ℤ | (δ * e n) ^ 2 < (z : ℝ) ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) * ((∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) / (δ * e n) ^ 2) :=
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

end BiconditionedTreesMaps.CondensationPath
