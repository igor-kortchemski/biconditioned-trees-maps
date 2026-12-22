module

public import BiconditionedTreesMaps.Defs.MapsFinite
public import BGW.ContinuumTrees.StandardBrownianExcursion
import BGW.ContinuumTrees.BrownianBridgeUniqueMinimum
import BGW.ContinuumTrees.CodingScaling
import BGW.MetricMeasure.GHPUnderlyingProjection
import BGW.Combinatorics.Dissection.MomentConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open scoped Topology
open MeasureTheory BGW.MetricMeasure BGW.ContinuumTrees

namespace BiconditionedTreesMaps

noncomputable section

/-- The measured isometry class coded by a continuous path after forgetting the root. -/
def crtCoding (g : C(unitInterval, ℝ)) : MeasuredGHSpace.{0} :=
  (Coding.rootedMeasuredGHSpace g).forgetRoot

/-- The coding map represents the metric quotient of the path with Lebesgue pushforward mass. -/
theorem crtCoding_eq (g : C(unitInterval, ℝ)) :
    crtCoding g = toMeasuredGHSpace (Coding.compactMeasuredSpace g) :=
  RootedMeasuredGHSpace.forgetRoot_toRootedMeasuredGHSpace (Coding.rootedCompactMeasuredSpace g)

/-- The path-to-space map used for the CRT law is measurable. -/
theorem measurable_crtCoding : Measurable crtCoding :=
  RootedMeasuredGHSpace.measurable_forgetRoot.comp Coding.measurable_rootedMeasuredGHSpace

/-- The law of the unrooted CRT coded by one standard excursion. -/
def crtLaw : MapLaw := StandardBrownianExcursion.law.map crtCoding

/-- In the carrier of the coded CRT, the distance between times is their two heights
minus twice the minimum on the interval between them. -/
theorem crtCoding_dist (g : C(unitInterval, ℝ)) (s t : unitInterval) :
    dist (Coding.projection g s) (Coding.projection g t) =
      g s + g t - 2 * Coding.intervalMin g s t := Coding.dist_projection g s t

private def mapsDiameter (x : MeasuredGHSpace.{0}) : ℝ :=
  BGW.Combinatorics.Dissection.ghDiam x.underlyingGH

private theorem mapsDiameter_continuous : Continuous mapsDiameter :=
  BGW.Combinatorics.Dissection.lipschitzWith_ghDiam.continuous.comp
    MeasuredGHSpace.continuous_underlyingGH

private theorem mapsDiameter_coding (g : C(unitInterval, ℝ)) :
    mapsDiameter (crtCoding g) = Metric.diam (Set.univ : Set (Coding.Space g)) := by
  rw [mapsDiameter, crtCoding_eq, MeasuredGHSpace.underlyingGH_toMeasuredGHSpace,
    BGW.Combinatorics.Dissection.ghDiam_toGHSpace]
  rfl

private theorem mapsDiameter_double (g : C(unitInterval, ℝ)) :
    mapsDiameter (crtCoding ((2 : ℝ) • g)) = 2 * mapsDiameter (crtCoding g) := by
  rw [mapsDiameter_coding, mapsDiameter_coding]
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x _ y _
    obtain ⟨s, rfl⟩ := Coding.projection_surjective _ x
    obtain ⟨t, rfl⟩ := Coding.projection_surjective _ y
    rw [Coding.dist_projection, Coding.codingDist_smul _ _ (by norm_num),
      ← Coding.dist_projection]
    exact mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))
      (by norm_num)
  · have hb : Metric.diam (Set.univ : Set (Coding.Space g)) ≤
        Metric.diam (Set.univ : Set (Coding.Space ((2 : ℝ) • g))) / 2 := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro x _ y _
      obtain ⟨s, rfl⟩ := Coding.projection_surjective _ x
      obtain ⟨t, rfl⟩ := Coding.projection_surjective _ y
      have h := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (Set.mem_univ (Coding.projection ((2 : ℝ) • g) s))
        (Set.mem_univ (Coding.projection ((2 : ℝ) • g) t))
      rw [Coding.dist_projection, Coding.codingDist_smul _ _ (by norm_num),
        ← Coding.dist_projection] at h
      linarith
    linarith

private theorem mapsDiameter_ae_pos :
    ∀ᵐ g ∂(StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)),
      0 < mapsDiameter (crtCoding g) := by
  have hp := VervaatBridge.ae_law_pos
  rw [← StandardBrownianExcursion.law_eq_vervaatBridge] at hp
  filter_upwards [hp, StandardBrownianExcursion.ae_endpoints_nonneg] with g hpos he
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have ht := hpos t (by norm_num [t]) (by norm_num [t])
  rw [mapsDiameter_coding]
  exact ht.trans_le ((Coding.dist_root_projection g he.2.2 he.1 t).symm.trans_le
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)))

/-- The law in the prescribed-degree limit differs from the library's doubled-excursion
tree law even after the library law is pushed forward by forgetting the root. -/
theorem crtLaw_ne_forgetRoot_treeLaw :
    crtLaw ≠ StandardBrownianExcursion.treeLaw.map RootedMeasuredGHSpace.forgetRoot := by
  intro h
  let μ : Measure C(unitInterval, ℝ) := StandardBrownianExcursion.law
  let f (x : MeasuredGHSpace.{0}) : ℝ := Real.exp (-mapsDiameter x)
  have hf : Continuous f := mapsDiameter_continuous.neg.rexp
  let double (g : C(unitInterval, ℝ)) := (2 : ℝ) • g
  have hd : Continuous double := continuous_id.const_smul (2 : ℝ)
  have hmap := congrArg ProbabilityMeasure.toMeasure h
  simp only [crtLaw, StandardBrownianExcursion.treeLaw, ProbabilityMeasure.toMeasure_map] at hmap
  change Measure.map crtCoding μ = Measure.map RootedMeasuredGHSpace.forgetRoot
    (Measure.map (Coding.rootedMeasuredGHSpace ∘ double) μ) at hmap
  rw [Measure.map_map RootedMeasuredGHSpace.measurable_forgetRoot
    (Coding.measurable_rootedMeasuredGHSpace.comp hd.measurable)] at hmap
  change Measure.map crtCoding μ = Measure.map (crtCoding ∘ double) μ at hmap
  have hInt : (∫ g, f (crtCoding (double g)) ∂μ) = ∫ g, f (crtCoding g) ∂μ := by
    calc
      _ = ∫ x, f x ∂(Measure.map (crtCoding ∘ double) μ) :=
        (integral_map (measurable_crtCoding.comp hd.measurable).aemeasurable
          hf.aestronglyMeasurable).symm
      _ = ∫ x, f x ∂(Measure.map crtCoding μ) := by rw [← hmap]
      _ = _ := integral_map measurable_crtCoding.aemeasurable hf.aestronglyMeasurable
  have hIntegrable (a : C(unitInterval, ℝ) → C(unitInterval, ℝ)) (ha : Measurable a) :
      Integrable (fun g => f (crtCoding (a g))) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (hf.measurable.comp (measurable_crtCoding.comp ha)).aestronglyMeasurable
    exact ae_of_all _ fun g => by
      dsimp only [f, Function.comp_apply]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
        neg_nonpos, mapsDiameter_coding]
      exact Metric.diam_nonneg
  have hae : ∀ᵐ g ∂μ, f (crtCoding (double g)) < f (crtCoding g) := by
    filter_upwards [mapsDiameter_ae_pos] with g hg
    dsimp only [f, double]
    rw [mapsDiameter_double, Real.exp_lt_exp]
    linarith
  have heq := (integral_eq_iff_of_ae_le (hIntegrable double hd.measurable)
    (hIntegrable id measurable_id) (hae.mono fun _ hx => hx.le)).mp hInt
  have hfalse : ∀ᵐ _ ∂μ, False := by
    filter_upwards [heq, hae] with g he hl
    exact hl.ne he
  exact (MeasureTheory.IsProbabilityMeasure.ne_zero (μ := μ)) (by simpa using hfalse)

end
end BiconditionedTreesMaps
