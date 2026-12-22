module

public import BiconditionedTreesMaps.Defs.TreesCoding
import BGW.ContinuumTrees.BrownianD
import BGW.Skorokhod.MeasurableLaws
public import BGW.Skorokhod.ScalingMultiplication
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! Convex combinations of two independent standard Brownian bridges. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.ContinuumTrees
open MeasureTheory ProbabilityTheory

namespace BiconditionedTreesMaps

namespace LukaLarge

theorem map_linearCombination_gaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : μ[id] = 0) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (μ.prod μ).map (fun p : E × E => a • p.1 + b • p.2) = μ := by
  let F : E × E →L[ℝ] E :=
    a • (ContinuousLinearMap.fst ℝ E E) + b • (ContinuousLinearMap.snd ℝ E E)
  change (μ.prod μ).map F = μ
  apply Measure.ext_of_charFunDual
  funext L
  have hleft : (L.comp F).comp (ContinuousLinearMap.inl ℝ E E) = a • L := by
    ext x
    simp [F]
  have hright : (L.comp F).comp (ContinuousLinearMap.inr ℝ E E) = b • L := by
    ext x
    simp [F]
  rw [charFunDual_map, charFunDual_prod, hleft, hright]
  simp only [IsGaussian.charFunDual_eq', hμ, map_zero, Complex.ofReal_zero, zero_mul,
    zero_sub, map_smul, smul_apply, smul_eq_mul, ← Complex.exp_add]
  congr 1
  push_cast
  have hab' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  linear_combination (-((covarianceBilinDual μ L L : ℂ) / 2)) * hab'

/-- The spatial combination `t ↦ a p₁(t) + b p₂(t)` of two càdlàg paths. -/
noncomputable def bridgeCombination (a b : ℝ) (p : D 1 ℝ × D 1 ℝ) : D 1 ℝ :=
  ⟨fun t => a * p.1 t + b * p.2 t,
    ((isCadlag p.1).continuous_comp (continuous_const.mul continuous_id)).add
      ((isCadlag p.2).continuous_comp (continuous_const.mul continuous_id))⟩

theorem measurable_bridgeCombination (a b : ℝ) : Measurable (bridgeCombination a b) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (bridgeCombination a b)
    (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (S := Set.univ) dense_univ zero_le_one (Set.mem_univ _),
    MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp, Function.comp_def]
  intro t _
  exact (((measurable_eval t).comp measurable_fst |>.const_mul a).add
    ((measurable_eval t).comp measurable_snd |>.const_mul b)).comap_le

theorem map_bridgeCombination (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((BrownianD.bridgeD 1 : Measure (D 1 ℝ)).prod (BrownianD.bridgeD 1 : Measure (D 1 ℝ))).map
      (bridgeCombination a b) = BrownianD.bridgeD 1 := by
  let ν := (BrownianD.bridgeD 1 : Measure (D 1 ℝ)).prod (BrownianD.bridgeD 1 : Measure (D 1 ℝ))
  let P : ProbabilityMeasure (D 1 ℝ) :=
    ⟨ν.map (bridgeCombination a b), inferInstance⟩
  suffices h : P = BrownianD.bridgeD 1 from congrArg ProbabilityMeasure.toMeasure h
  apply ext_of_finiteDimensional (S := Set.univ) dense_univ zero_le_one (Set.mem_univ _)
  intro J _
  let ev (f : D 1 ℝ) (t : J) := f t.val
  let μ := (BrownianD.bridgeD 1 : Measure (D 1 ℝ)).map ev
  have hev : Measurable ev := Measurable.of_eval fun t => measurable_eval t.val
  have : IsGaussian μ := ((BrownianD.isGaussianProcess_eval_bridgeD 1).hasGaussianLaw J).isGaussian_map
  have hμ : μ[id] = 0 := by
    funext t
    let L : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj t
    change L μ[id] = 0
    rw [← L.integral_comp_id_comm' IsGaussian.integrable_id, integral_map hev.aemeasurable (by fun_prop)]
    exact BrownianD.integral_eval_bridgeD 1 t.val
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map ev (Measure.map (bridgeCombination a b) _) = μ
  rw [Measure.map_map hev (measurable_bridgeCombination a b)]
  have heq : ev ∘ bridgeCombination a b = (fun p : (J → ℝ) × (J → ℝ) =>
      a • p.1 + b • p.2) ∘ Prod.map ev ev := by
    funext p
    funext t
    simp [ev, bridgeCombination]
  rw [heq, ← Measure.map_map (by fun_prop) (hev.prodMap hev), ← Measure.map_prod_map _ _ hev hev]
  exact map_linearCombination_gaussian μ hμ a b hab

end LukaLarge

end BiconditionedTreesMaps
