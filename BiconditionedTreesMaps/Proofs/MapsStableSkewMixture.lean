module

public import BiconditionedTreesMaps.Proofs.MapsStableProfile
import BGW.MetricMeasure.GHPCompleteness
import BGW.MetricMeasure.GHPSeparability
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences

/-! Compact containment for mixtures of prescribed-profile map laws. -/

public section

set_option autoImplicit false

open BGW.MetricMeasure MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.MapsStable

/-- Eventual uniform compact containment implies tightness of a sequence of
probability laws on measured Gromov–Hausdorff–Prokhorov space. -/
theorem tight_range_of_eventually_compact (μ : ℕ → MapLaw)
    (hμ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set MeasuredGHSpace.{0}, IsCompact K ∧
      ∀ᶠ j in atTop, (μ j : Measure _) Kᶜ ≤ ε) :
    IsTightMeasureSet (Set.range fun j => (μ j : Measure MeasuredGHSpace.{0})) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, htail⟩ := hμ ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp htail
  have hearly : ∀ i : Fin J, ∃ S : Set MeasuredGHSpace.{0}, IsCompact S ∧
      (μ i.val : Measure _) Sᶜ ≤ ε := by
    intro i
    have ht : IsTightMeasureSet ({(μ i.val : Measure MeasuredGHSpace.{0})} : Set _) :=
      isTightMeasureSet_singleton
    obtain ⟨S, hS, hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
    exact ⟨S, hS, hb _ (by simp)⟩
  choose S hS hb using hearly
  refine ⟨K ∪ ⋃ i, S i, hK.union (isCompact_iUnion hS), ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : J ≤ j
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hJ j hj)
  · let i : Fin J := ⟨j, lt_of_not_ge hj⟩
    exact (measure_mono (compl_subset_compl.mpr
      ((subset_iUnion S i).trans subset_union_right))).trans (hb i)

/-- A finite mixture is tight if all but a small mass of its components belong to
a uniformly tight family. The good component sets may depend on the error tolerance. -/
theorem tight_of_pmf_mixture {A : ℕ → Type} (p : (j : ℕ) → PMF (A j))
    (ν : (j : ℕ) → A j → PMF MeasuredGHSpace.{0})
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ good : (j : ℕ) → Set (A j),
      (∀ᶠ j in atTop, (p j).toOuterMeasure (good j)ᶜ ≤ ε) ∧
      IsTightMeasureSet {μ | ∃ j a, a ∈ good j ∧ (ν j a).toMeasure = μ}) :
    IsTightMeasureSet (Set.range fun j => ((p j).bind (ν j)).toMeasure) := by
  apply tight_range_of_eventually_compact (fun j => pmfLaw ((p j).bind (ν j)))
  intro ε hε
  have hh : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨G, hbad, hgood⟩ := h (ε / 2) hh
  obtain ⟨K, hK, hmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hgood (ε / 2) hh
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbad] with j hj
  change ((p j).bind (ν j)).toMeasure Kᶜ ≤ ε
  rw [PMF.toMeasure_bind_apply _ _ _ hK.isClosed.measurableSet.compl]
  classical
  calc
    _ ≤ ∑' a, (p j a * (ε / 2) + (G j)ᶜ.indicator (p j) a) := by
      apply ENNReal.tsum_le_tsum
      intro a
      by_cases ha : a ∈ G j
      · exact (mul_le_mul_right (hmass _ ⟨j, a, ha, rfl⟩) _).trans le_self_add
      · have hb : (ν j a).toMeasure Kᶜ ≤ 1 := by
          calc
            _ ≤ (ν j a).toMeasure univ := measure_mono (subset_univ _)
            _ = 1 := measure_univ
        rw [Set.indicator_of_mem (show a ∈ (G j)ᶜ from ha)]
        exact (mul_le_mul_right hb _).trans (by simp)
    _ = ε / 2 + (p j).toOuterMeasure (G j)ᶜ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, (p j).tsum_coe, one_mul,
        PMF.toOuterMeasure_apply]
    _ ≤ ε / 2 + ε / 2 := add_le_add_right hj _
    _ = ε := ENNReal.add_halves _

/-- The union of finite rows of laws is relatively compact if any sequence
with diverging row indices has a convergent subsequence. -/
theorem isCompact_closure_of_finite_rows (S : ℕ → Set MapLaw)
    (hfin : ∀ j, (S j).Finite)
    (hsub : ∀ (u : ℕ → ℕ) (μ : ℕ → MapLaw), Tendsto u atTop atTop →
      (∀ j, μ j ∈ S (u j)) →
      ∃ (L : MapLaw) (v : ℕ → ℕ), StrictMono v ∧ Tendsto (μ ∘ v) atTop (𝓝 L)) :
    IsCompact (closure (⋃ j, S j)) := by
  let mapsStableLawMetric : MetricSpace MapLaw := TopologicalSpace.metrizableSpaceMetric _
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have happ (j : ℕ) : ∃ y ∈ ⋃ i, S i, dist (x j) y < (1 : ℝ) / (j + 1) :=
    Metric.mem_closure_iff.mp (hx j) _ (by positivity)
  choose y hy hd using happ
  have hrow (j : ℕ) : ∃ i, y j ∈ S i := mem_iUnion.mp (hy j)
  choose u hu using hrow
  have hconv : ∃ (L : MapLaw) (v : ℕ → ℕ), StrictMono v ∧
      Tendsto (y ∘ v) atTop (𝓝 L) := by
    by_cases h : Tendsto u atTop atTop
    · exact hsub u y h hu
    · rw [tendsto_atTop] at h
      push Not at h
      obtain ⟨N, hN⟩ := h
      let F := ⋃ i : Fin N, S i.val
      have hF : F.Finite := Set.finite_iUnion fun i => hfin i.val
      have hfreq : ∃ᶠ j in atTop, y j ∈ F :=
        hN.mono fun j hj => mem_iUnion.mpr ⟨⟨u j, hj⟩, hu j⟩
      obtain ⟨L, _, v, hv, hlim⟩ := hF.isCompact.isSeqCompact.subseq_of_frequently_in hfreq
      exact ⟨L, v, hv, hlim⟩
  obtain ⟨L, v, hv, hlim⟩ := hconv
  have hdist : Tendsto (fun j => dist (x j) (y j)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun j => (hd j).le)
    have hat : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num))
        (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (tendsto_inv_atTop_zero.comp hat).congr (fun j => (one_div _).symm)
  refine ⟨L, isClosed_closure.mem_of_tendsto hlim
    (Eventually.of_forall fun j => subset_closure (hy (v j))), v, hv, ?_⟩
  exact hlim.congr_dist ((hdist.comp hv.tendsto_atTop).congr
    (fun j => dist_comm (x (v j)) (y (v j))))

/-- The normalized boundary laws of finite families at each row form a
relatively compact family when their vertex counts grow uniformly. -/
theorem isCompact_closure_of_boundary_rows {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {A : ℕ → Type} [∀ j, Finite (A j)] {m : ℕ → ℕ}
    (a : (j : ℕ) → A j → BoundaryRow (m j + 1))
    (hm : Tendsto m atTop atTop)
    (hg : ∀ N : ℕ, ∀ᶠ j in atTop, ∀ d, N ≤ (a j d).verticesSubOne) :
    IsCompact (closure (⋃ j, Set.range fun d =>
      (a j d).boundaryLaw (Real.sqrt ((a j d).sigma + (a j d).perimeterHalf))⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (a j d).sigma_pos (Nat.cast_nonneg _)))))) := by
  apply isCompact_closure_of_finite_rows _ (fun j => Set.finite_range _)
  intro u μ hu hμ
  choose d hd using hμ
  obtain ⟨hgq, _, _⟩ := quadrangulation_sphere_premises
  have hgu : Tendsto (fun j => (a (u j) (d j)).verticesSubOne) atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    exact (hu.eventually (hg N)).mono fun j hj => hj (d j)
  obtain ⟨v, C, hv, hC, hmem⟩ := MapsTransfer.compact_boundary_subseq hIP
    (fun j => a (u j) (d j)) (hm.comp hu) hgu quadrangulationArray hgq
  have hμC (j : ℕ) : μ (v j) ∈ C := by
    rw [← hd (v j)]
    exact hmem j
  obtain ⟨L, _, w, hw, hlim⟩ := hC.tendsto_subseq hμC
  exact ⟨L, v ∘ w, hv.comp hw, hlim⟩

/-- Uniform tightness is preserved by rescaling each member of a family by a
factor from a fixed compact subset of the positive reals. -/
theorem tight_scaled_family {I : Type} (μ : I → MapLaw)
    (hμ : IsTightMeasureSet (Set.range fun i => (μ i : Measure MeasuredGHSpace.{0})))
    (f : I → Set.Ioi (0 : ℝ)) {C : Set (Set.Ioi (0 : ℝ))}
    (hC : IsCompact C) (hf : ∀ i, f i ∈ C) :
    IsTightMeasureSet (Set.range fun i =>
      ((μ i).map (MeasuredGHSpace.scale (f i).val (f i).property) : Measure MeasuredGHSpace.{0})) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hμ ⊢
  intro ε hε
  obtain ⟨K, hK, htail⟩ := hμ ε hε
  let F := fun z : Set.Ioi (0 : ℝ) × MeasuredGHSpace.{0} =>
    MeasuredGHSpace.scale z.1.val z.1.property z.2
  have hF : Continuous F := MeasuredGHSpace.continuous_scale_joint
  let L : Set MeasuredGHSpace.{0} := F '' (C ×ˢ K)
  have hL : IsCompact L := (hC.prod hK).image hF
  refine ⟨L, hL, ?_⟩
  rintro _ ⟨i, rfl⟩
  let s := MeasuredGHSpace.scale (f i).val (f i).property
  have hs : Measurable s := (MeasuredGHSpace.continuous_scale (f i).val (f i).property).measurable
  change Measure.map s (μ i : Measure _) Lᶜ ≤ ε
  rw [Measure.map_apply hs hL.isClosed.measurableSet.compl]
  refine (measure_mono ?_).trans (htail _ ⟨i, rfl⟩)
  intro x hx hxK
  exact hx ⟨(f i, x), ⟨hf i, hxK⟩, rfl⟩

/-- Tightness of a mixture whose high-probability fibers are prescribed boundary
laws rescaled by factors in a common compact subset of the positive reals. -/
theorem tight_of_boundary_mixture {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {A : ℕ → Type} [∀ j, Finite (A j)] (p : (j : ℕ) → PMF (A j))
    (ν : (j : ℕ) → A j → PMF MeasuredGHSpace.{0})
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (good : (j : ℕ) → Set (A j))
      (a : (j : ℕ) → good j → BoundaryRow (m j + 1))
      (f : (j : ℕ) → good j → Set.Ioi (0 : ℝ)) (C : Set (Set.Ioi (0 : ℝ))),
      IsCompact C ∧ (∀ j d, f j d ∈ C) ∧ (∀ j d, K j ≤ (a j d).verticesSubOne) ∧
      (∀ j d, pmfLaw (ν j d.val) =
        ((a j d).boundaryLaw (Real.sqrt ((a j d).sigma + (a j d).perimeterHalf))⁻¹
          (inv_pos.mpr (Real.sqrt_pos.mpr
            (add_pos_of_pos_of_nonneg (a j d).sigma_pos (Nat.cast_nonneg _))))).map
          (MeasuredGHSpace.scale (f j d).val (f j d).property)) ∧
      (∀ᶠ j in atTop, (p j).toOuterMeasure (good j)ᶜ ≤ ε)) :
    IsTightMeasureSet (Set.range fun j => ((p j).bind (ν j)).toMeasure) := by
  apply tight_of_pmf_mixture p ν
  intro ε hε
  obtain ⟨G, a, f, C, hC, hf, hsize, heq, hbad⟩ := h ε hε
  refine ⟨G, hbad, ?_⟩
  let μ (i : Sigma fun j => G j) : MapLaw :=
    (a i.1 i.2).boundaryLaw (Real.sqrt ((a i.1 i.2).sigma + (a i.1 i.2).perimeterHalf))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg (a i.1 i.2).sigma_pos (Nat.cast_nonneg _))))
  have hcomp := isCompact_closure_of_boundary_rows hIP a hm
    (fun N => (hK.eventually_ge_atTop N).mono (fun j hj d => hj.trans (hsize j d)))
  have hrange : (Set.range μ) = ⋃ j, Set.range fun d : G j => μ ⟨j, d⟩ := by
    ext L
    constructor
    · rintro ⟨⟨j, d⟩, rfl⟩
      exact mem_iUnion.mpr ⟨j, d, rfl⟩
    · intro hL
      obtain ⟨j, d, hd⟩ := mem_iUnion.mp hL
      exact ⟨⟨j, d⟩, hd⟩
  have ht : IsTightMeasureSet (Set.range fun i => (μ i : Measure MeasuredGHSpace.{0})) := by
    have hc : IsCompact (closure (Set.range μ)) := by rwa [hrange]
    apply (isTightMeasureSet_of_isCompact_closure hc).subset
    rintro _ ⟨i, rfl⟩
    exact ⟨μ i, ⟨i, rfl⟩, rfl⟩
  refine (tight_scaled_family μ ht (fun i => f i.1 i.2) hC (fun i => hf i.1 i.2)).subset ?_
  rintro _ ⟨j, d, hd, rfl⟩
  exact ⟨⟨j, ⟨d, hd⟩⟩, congrArg ProbabilityMeasure.toMeasure (heq j ⟨d, hd⟩).symm⟩

end BiconditionedTreesMaps.MapsStable
