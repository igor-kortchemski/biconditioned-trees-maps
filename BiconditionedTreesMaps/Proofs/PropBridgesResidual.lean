module

public import BiconditionedTreesMaps.Proofs.PropBridgesAtoms
import BGW.StableTrees.Scalar.StableDensityBounds

/-! Local limits for the complementary prefix length. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.StableTrees
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.PropBridges

private theorem sumAtom_succ (p : PMF ℕ) (j : ℕ) (k : ℤ) :
    (sumMeasureZ p (j + 1)).real {k} =
      ∫ l : ℕ, (sumMeasureZ p j).real {k - (l : ℤ)} ∂p.toMeasure := by
  let μ := sumMeasureZ p j
  let _ : IsProbabilityMeasure μ :=
    (sumProbabilityZ p j).property
  let ν := Measure.map (fun k : ℕ => (k : ℤ)) p.toMeasure
  have heq : sumMeasureZ p (j + 1) = (μ.prod ν).map (fun z : ℤ × ℤ => z.1 + z.2) := rfl
  rw [Measure.real, heq, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.prod_apply_symm ((measurable_of_countable _) (measurableSet_singleton _))]
  have hpre (l : ℤ) :
      (fun z : ℤ => (z, l)) ⁻¹' ((fun z : ℤ × ℤ => z.1 + z.2) ⁻¹' {k}) = {k - l} := by
    ext z
    simp [eq_sub_iff_add_eq]
  simp_rw [hpre]
  rw [← integral_toReal (measurable_of_countable _).aemeasurable
    (Eventually.of_forall fun l => measure_lt_top μ _)]
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  rfl

/-- A uniform local limit survives adding one step if the density is Lipschitz
and the normalized mean step tends to zero. -/
theorem sumAtom_succ_localLimit (p : ℕ → PMF ℕ) (s c : ℕ → ℝ) (j : ℕ → ℕ)
    (hs : ∀ᶠ n in atTop, 0 < s n) {d : ℝ → ℝ} {D : ℝ≥0}
    (hd : LipschitzWith D d) (hint : ∀ n, Integrable (fun k : ℕ => (k : ℝ)) (p n).toMeasure)
    (hm : Tendsto (fun n => (∫ k : ℕ, (k : ℝ) ∂(p n).toMeasure) / s n) atTop (𝓝 0))
    (hLLT : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |s n * (sumMeasureZ (p n) (j n)).real {k} - d (((k : ℝ) - c n) / s n)| < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |s n * (sumMeasureZ (p n) (j n + 1)).real {k} - d (((k : ℝ) - c n) / s n)| < ε := by
  intro ε hε
  have hm' := hm.const_mul (D : ℝ)
  rw [mul_zero] at hm'
  filter_upwards [hLLT (ε / 2) (half_pos hε), hs, hm'.eventually (gt_mem_nhds (half_pos hε))]
    with n hn hsₙ hmₙ k
  let f := fun l : ℕ => s n * (sumMeasureZ (p n) (j n)).real {k - (l : ℤ)} -
    d (((k : ℝ) - c n) / s n)
  have hf (l : ℕ) : ‖f l‖ ≤ ε / 2 + (D : ℝ) / s n * (l : ℝ) := by
    let x := (((k - (l : ℤ) : ℤ) : ℝ) - c n) / s n
    let y := ((k : ℝ) - c n) / s n
    have hxy : dist x y = (l : ℝ) / s n := by
      rw [Real.dist_eq]
      have heq : x - y = -((l : ℝ) / s n) := by dsimp [x, y]; push_cast; ring
      rw [heq, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hsₙ.le)]
    rw [Real.norm_eq_abs]
    have hb := hd.dist_le_mul x y
    rw [hxy, Real.dist_eq] at hb
    have htri := abs_sub_le (s n * (sumMeasureZ (p n) (j n)).real {k - (l : ℤ)}) (d x) (d y)
    exact htri.trans (add_le_add (hn (k - (l : ℤ))).le (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hb))
  have hg : Integrable (fun l : ℕ => ε / 2 + (D : ℝ) / s n * (l : ℝ)) (p n).toMeasure :=
    (integrable_const _).add ((hint n).const_mul _)
  have hfi : Integrable f (p n).toMeasure := hg.mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall hf)
  have hi := (norm_integral_le_integral_norm f).trans (integral_mono hfi.norm hg hf)
  rw [integral_add (integrable_const _) ((hint n).const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul] at hi
  have hfinal : ‖∫ l, f l ∂(p n).toMeasure‖ < ε :=
    hi.trans_lt (by linarith [show (D : ℝ) / s n * (∫ l : ℕ, (l : ℝ) ∂(p n).toMeasure) =
      (D : ℝ) * ((∫ l : ℕ, (l : ℝ) ∂(p n).toMeasure) / s n) by ring])
  rw [sumAtom_succ, ← integral_const_mul, ← Real.norm_eq_abs]
  convert hfinal using 2
  change _ - _ = ∫ l, _ - _ ∂(p n).toMeasure
  rw [integral_sub _ (integrable_const _), integral_const, probReal_univ, one_smul]
  exact ((hfi.add (integrable_const (d (((k : ℝ) - c n) / s n)))).congr
    (Eventually.of_forall fun l => sub_add_cancel _ _))

private theorem complementary_floor (n : ℕ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    n - ⌊a * n⌋₊ = ⌊(n : ℝ) * (1 - a)⌋₊ ∨
      n - ⌊a * n⌋₊ = ⌊(n : ℝ) * (1 - a)⌋₊ + 1 := by
  let j := ⌊a * n⌋₊
  let r := ⌊(n : ℝ) * (1 - a)⌋₊
  have hj : (j : ℝ) ≤ a * n := Nat.floor_le (mul_nonneg ha.1 (Nat.cast_nonneg _))
  have hr : (r : ℝ) ≤ n * (1 - a) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha.2))
  have hj' : a * (n : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr' : (n : ℝ) * (1 - a) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₀ : j + r ≤ n := by exact_mod_cast (show (j : ℝ) + r ≤ n by linarith)
  have h₁ : n < j + r + 2 := by exact_mod_cast (show (n : ℝ) < j + r + 2 by linarith)
  change n - j = r ∨ n - j = r + 1
  omega

/-- A fixed complementary proportion satisfies the same local limit as the
floor-length sum. The two counts can differ by one. -/
theorem sumAtom_complement_localLimit (p : ℕ → PMF ℕ) (s c : ℕ → ℝ)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hs : ∀ᶠ n in atTop, 0 < s n) {d : ℝ → ℝ} {D : ℝ≥0}
    (hd : LipschitzWith D d) (hint : ∀ n, Integrable (fun k : ℕ => (k : ℝ)) (p n).toMeasure)
    (hm : Tendsto (fun n => (∫ k : ℕ, (k : ℝ) ∂(p n).toMeasure) / s n) atTop (𝓝 0))
    (hLLT : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |s n * (sumMeasureZ (p n) ⌊(n : ℝ) * (1 - a)⌋₊).real {k} -
        d (((k : ℝ) - c n) / s n)| < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |s n * (sumMeasureZ (p n) (n - ⌊a * n⌋₊)).real {k} -
        d (((k : ℝ) - c n) / s n)| < ε := by
  intro ε hε
  filter_upwards [hLLT ε hε, sumAtom_succ_localLimit p s c _ hs hd hint hm hLLT ε hε]
    with n hn hn' k
  rcases complementary_floor n ha with h | h
  · rw [h]
    exact hn k
  · rw [h]
    exact hn' k

/-- Negative integer atoms vanish, and their centered coordinates tend uniformly
to the left tail when the lower support bound recedes. -/
theorem sumAtom_int_localLimit (p : ℕ → PMF ℕ) (s c : ℕ → ℝ) (j : ℕ → ℕ)
    (hs : ∀ᶠ n in atTop, 0 < s n)
    (hcenter : Tendsto (fun n => c n / s n) atTop atTop)
    {d : ℝ → ℝ} (hd : Tendsto d atBot (𝓝 0))
    (hLLT : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |s n * (sumMeasureZ (p n) (j n)).real {(k : ℤ)} - d (((k : ℝ) - c n) / s n)| < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |s n * (sumMeasureZ (p n) (j n)).real {k} - d (((k : ℝ) - c n) / s n)| < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp hd) ε hε)
  filter_upwards [hLLT ε hε, hs, hcenter.eventually_ge_atTop (-R)] with n hn hsₙ hcₙ k
  by_cases hk : k < 0
  · have harg : ((k : ℝ) - c n) / s n ≤ R := by
      have hkR : (k : ℝ) < 0 := by exact_mod_cast hk
      rw [div_le_iff₀ hsₙ]
      have h := (le_div_iff₀ hsₙ).mp hcₙ
      linarith
    simpa [Measure.real, sumMeasureZ_negative (p n) (j n) hk, Real.dist_eq] using hR _ harg
  · have hh := hn k.toNat
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (le_of_not_gt hk)] at hh
    exact hh

end BiconditionedTreesMaps.PropBridges
