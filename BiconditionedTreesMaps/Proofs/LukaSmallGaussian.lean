module

public import BiconditionedTreesMaps.Defs.TreesCoding
import BGW.ContinuumTrees.BrownianD
import BGW.Skorokhod.MeasurableLaws
public import BGW.Skorokhod.ScalingMultiplication
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! The difference of two independent standard bridges, rescaled to unit variance. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.ContinuumTrees
open MeasureTheory ProbabilityTheory

namespace BiconditionedTreesMaps.LukaSmall

theorem map_normalizedDifference_gaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : μ[id] = 0) :
    (μ.prod μ).map (fun p : E × E => (Real.sqrt 2)⁻¹ • (p.1 - p.2)) = μ := by
  let c := (Real.sqrt 2)⁻¹
  let F : E × E →L[ℝ] E :=
    c • (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
  change (μ.prod μ).map F = μ
  apply Measure.ext_of_charFunDual
  funext L
  have hleft : (L.comp F).comp (ContinuousLinearMap.inl ℝ E E) = c • L := by
    ext x
    simp [F]
  have hright : (L.comp F).comp (ContinuousLinearMap.inr ℝ E E) = -c • L := by
    ext x
    simp [F]
  have hc : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [charFunDual_map, charFunDual_prod, hleft, hright]
  simp only [IsGaussian.charFunDual_eq', hμ, map_zero, Complex.ofReal_zero, zero_mul,
    zero_sub, map_smul, smul_apply, smul_eq_mul, ← Complex.exp_add]
  congr 1
  push_cast
  have hc' : (c : ℂ) ^ 2 = 1 / 2 := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using congrArg Complex.ofReal hc
  linear_combination -(covarianceBilinDual μ L L : ℂ) * hc'

noncomputable def normalizedBridgeDifference (p : D 1 ℝ × D 1 ℝ) : D 1 ℝ :=
  mulPath (Real.sqrt 2)⁻¹ ⟨_, (isCadlag p.1).sub (isCadlag p.2)⟩

theorem measurable_normalizedBridgeDifference : Measurable normalizedBridgeDifference := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap normalizedBridgeDifference
    (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (S := Set.univ) dense_univ zero_le_one (Set.mem_univ _),
    MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp, Function.comp_def]
  intro t _
  exact (((measurable_eval t).comp measurable_fst |>.sub
    ((measurable_eval t).comp measurable_snd)).const_mul (Real.sqrt 2)⁻¹).comap_le

theorem map_normalizedBridgeDifference :
    ((BrownianD.bridgeD 1 : Measure (D 1 ℝ)).prod (BrownianD.bridgeD 1 : Measure (D 1 ℝ))).map
      normalizedBridgeDifference = BrownianD.bridgeD 1 := by
  let ν := (BrownianD.bridgeD 1 : Measure (D 1 ℝ)).prod (BrownianD.bridgeD 1 : Measure (D 1 ℝ))
  let P : ProbabilityMeasure (D 1 ℝ) :=
    ⟨ν.map normalizedBridgeDifference, inferInstance⟩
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
  change Measure.map ev (Measure.map normalizedBridgeDifference _) = μ
  rw [Measure.map_map hev measurable_normalizedBridgeDifference]
  have heq : ev ∘ normalizedBridgeDifference = (fun p : (J → ℝ) × (J → ℝ) =>
      (Real.sqrt 2)⁻¹ • (p.1 - p.2)) ∘ Prod.map ev ev := rfl
  rw [heq, ← Measure.map_map (by fun_prop) (hev.prodMap hev), ← Measure.map_prod_map _ _ hev hev]
  exact map_normalizedDifference_gaussian μ hμ

end BiconditionedTreesMaps.LukaSmall
