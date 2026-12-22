module

public import BGW.ContinuumTrees.BrownianBridge
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.MeasureTheory.Constructions.Projective

public section

open MeasureTheory ProbabilityTheory BGW.ContinuumTrees.BrownianBridge
open scoped ProbabilityTheory

/-- The Brownian bridge is determined by its Gaussian evaluations, mean and covariance. -/
theorem BiconditionedTreesMaps.SolutionShared.brownianBridgeLawEqIff
    (μ : ProbabilityMeasure C(unitInterval, ℝ)) :
    μ = BGW.ContinuumTrees.BrownianBridge.law ↔
      IsGaussianProcess (fun t (f : C(unitInterval, ℝ)) => f t) (μ : Measure C(unitInterval, ℝ)) ∧
      (∀ t : unitInterval, ∫ f : C(unitInterval, ℝ), f t ∂(μ : Measure C(unitInterval, ℝ)) = 0) ∧
      (∀ s t : unitInterval,
        cov[fun f : C(unitInterval, ℝ) => f s, fun f : C(unitInterval, ℝ) => f t;
          (μ : Measure C(unitInterval, ℝ))] = min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)) := by
  constructor
  · rintro rfl
    exact ⟨isGaussianProcess_eval, integral_eval, covariance_eval⟩
  rintro ⟨hGaussian, hMean, hCov⟩
  apply ProbabilityMeasure.toMeasure_injective
  let solutionSharedProbability : IsProbabilityMeasure (μ : Measure C(unitInterval, ℝ)) := hGaussian.isProbabilityMeasure
  have hfin (I : Finset unitInterval) :
      (μ : Measure C(unitInterval, ℝ)).map (fun (f : C(unitInterval, ℝ)) (i : I) => f i) =
      (law : Measure C(unitInterval, ℝ)).map (fun (f : C(unitInterval, ℝ)) (i : I) => f i) := by
    classical
    let evals : C(unitInterval, ℝ) → I → ℝ := fun f i => f i
    have hX : HasGaussianLaw evals (μ : Measure C(unitInterval, ℝ)) := hGaussian.hasGaussianLaw I
    have hY : HasGaussianLaw evals (law : Measure C(unitInterval, ℝ)) :=
      isGaussianProcess_eval.hasGaussianLaw I
    change (μ : Measure C(unitInterval, ℝ)).map evals = (law : Measure C(unitInterval, ℝ)).map evals
    apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
    rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
    let solutionSharedGaussianX := hX.isGaussian_map
    let solutionSharedGaussianY := hY.isGaussian_map
    apply IsGaussian.ext
    · rw [integral_map, integral_map, integral_map, integral_map]
      · simp only [id_eq]
        rw [ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.integral_comp_comm]
        congr 1
        ext i
        rw [eval_integral, eval_integral]
        · exact (hMean i).trans (integral_eval i).symm
        · exact fun i => (isGaussianProcess_eval.hasGaussianLaw_eval i).integrable
        · exact fun i => (hGaussian.hasGaussianLaw_eval i).integrable
      all_goals fun_prop
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
        isPosSemidef_covarianceBilin.isSymm fun x => ?_
      simp only [ContinuousLinearMap.toBilinForm_apply]
      rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
      · congrm ∑ i, ∑ j, _ * ?_
        rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
            (measurable_pi_apply j).aestronglyMeasurable hX.aemeasurable,
          covariance_map (measurable_pi_apply i).aestronglyMeasurable
            (measurable_pi_apply j).aestronglyMeasurable hY.aemeasurable]
        exact (hCov i j).trans (covariance_eval i j).symm
      · intro i
        exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
          hY.aemeasurable).mpr (isGaussianProcess_eval.hasGaussianLaw_eval i).memLp_two
      · intro i
        exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
          hX.aemeasurable).mpr (hGaussian.hasGaussianLaw_eval i).memLp_two
  let values : C(unitInterval, ℝ) → (unitInterval → ℝ) := fun f => f
  let cylinders := {s : Set C(unitInterval, ℝ) |
    ∃ t ∈ measurableCylinders (fun _ : unitInterval => ℝ), values ⁻¹' t = s}
  have hgen : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
      MeasurableSpace.generateFrom cylinders := by
    rw [show (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
      MeasurableSpace.comap values MeasurableSpace.pi by
        rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
        simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        rfl]
    rw [generateFrom_measurableCylinders.symm, MeasurableSpace.comap_generateFrom]
    rfl
  apply ext_of_generate_finite cylinders hgen
    (IsPiSystem.comap isPiSystem_measurableCylinders values)
  · rintro s ⟨t, ht, rfl⟩
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
    have heval : Measurable (fun (f : C(unitInterval, ℝ)) (i : I) => f i) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval (i : unitInterval)
    change (μ : Measure C(unitInterval, ℝ)) ((fun (f : C(unitInterval, ℝ)) (i : I) => f i) ⁻¹' S) =
      (law : Measure C(unitInterval, ℝ)) ((fun (f : C(unitInterval, ℝ)) (i : I) => f i) ⁻¹' S)
    simpa only [Measure.map_apply heval hS] using
      congrArg (fun ν : Measure (I → ℝ) => ν S) (hfin I)
  · simp
