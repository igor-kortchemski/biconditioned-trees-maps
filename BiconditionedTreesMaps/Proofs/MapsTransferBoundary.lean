module

public import BiconditionedTreesMaps.Defs.MapsTreeLimit
public import BiconditionedTreesMaps.Defs.MapsInvariance
import BGW.MetricMeasure.GHPSeparability
import BGW.Probability.WeakConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Finite

/-! Reindexing prescribed boundary laws by their inner face counts. -/

public section

set_option autoImplicit false

open Filter BGW.MetricMeasure MeasureTheory
open scoped Topology

namespace BiconditionedTreesMaps.MapsTransfer

noncomputable section

private def completeArray {m : ℕ → ℕ} (a : (j : ℕ) → BoundaryRow (m j + 1))
    (filler : PrescribedBoundaryArray) (i : ℕ) : BoundaryRow (i + 1) := by
  classical
  exact if h : ∃ j, m j = i then
    cast (congrArg (fun k : ℕ => BoundaryRow (k + 1)) h.choose_spec) (a h.choose)
    else filler i

private theorem completeArray_at {m : ℕ → ℕ} (hm : Function.Injective m)
    (a : (j : ℕ) → BoundaryRow (m j + 1)) (filler : PrescribedBoundaryArray) (j : ℕ) :
    completeArray a filler (m j) = a j := by
  let h : ∃ k, m k = m j := ⟨j, rfl⟩
  rw [completeArray, dite_eq_left h]
  have hcast (u v : ℕ) (huv : u = v) :
      cast (congrArg (fun k : ℕ => BoundaryRow (k + 1)) (congrArg m huv)) (a u) = a v := by
    cases huv
    rfl
  exact hcast _ _ (hm h.choose_spec)

private theorem completeArray_tendsto {X : Type*} {l : Filter X} {m : ℕ → ℕ}
    (hm : Function.Injective m) (a : (j : ℕ) → BoundaryRow (m j + 1))
    (filler : PrescribedBoundaryArray) (F : {k : ℕ} → BoundaryRow k → X)
    (ha : Tendsto (fun j => F (a j)) atTop l)
    (hfiller : Tendsto (fun j => F (filler j)) atTop l) :
    Tendsto (fun j => F (completeArray a filler j)) atTop l := by
  intro S hS
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually_mem hS)
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hfiller.eventually_mem hS)
  let U := (Finset.range N).sup m
  refine eventually_atTop.mpr ⟨max Q (U + 1), fun i hi => ?_⟩
  change F (completeArray a filler i) ∈ S
  by_cases h : ∃ j, m j = i
  · obtain ⟨j, rfl⟩ := h
    rw [completeArray_at hm]
    apply hN
    by_contra! hj
    have hu : m j ≤ U := Finset.le_sup (f := m) (Finset.mem_range.mpr hj)
    exact (Nat.not_succ_le_self U) ((le_max_right Q (U + 1)).trans (hi.trans hu))
  · rw [completeArray, dite_eq_right h]
    exact hQ _ ((le_max_left Q (U + 1)).trans hi)

/-- The sphere limit applies to prescribed boundary arrays along arbitrary diverging
inner face counts. A fixed array supplying the missing counts must satisfy the same
growth and small-perimeter conditions. -/
theorem sphere_boundary_of_counts {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {m : ℕ → ℕ} (a : (j : ℕ) → BoundaryRow (m j + 1))
    (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun j => (a j).verticesSubOne) atTop atTop)
    (hp : Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop (𝓝 0))
    (hd : Tendsto (fun j => (a j).delta / (a j).sigma) atTop (𝓝 0))
    (filler : PrescribedBoundaryArray) (hfg : BoundaryArrayGrows filler)
    (hfp : Tendsto (fun j => (filler j).perimeterHalf / (filler j).sigma) atTop (𝓝 0))
    (hfd : Tendsto (fun j => (filler j).delta / (filler j).sigma) atTop (𝓝 0)) :
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (3 / (2 * (a j).sigma)))
      (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) (a j).sigma_pos))))
      atTop (𝓝 B) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hm.comp hns)
  change StrictMono (fun j => m (ns (ms j))) at hmono
  let b := fun j => a (ns (ms j))
  have hs : Tendsto (ns ∘ ms) atTop atTop := hns.comp hms.tendsto_atTop
  let c := completeArray b filler
  have hc := hIP.sphere c
    (completeArray_tendsto hmono.injective b filler BoundaryRow.verticesSubOne (hg.comp hs) hfg)
    (completeArray_tendsto hmono.injective b filler (fun r => r.perimeterHalf / r.sigma)
      (hp.comp hs) hfp)
    (completeArray_tendsto hmono.injective b filler (fun r => r.delta / r.sigma)
      (hd.comp hs) hfd)
  refine ⟨ms, (hc.comp hmono.tendsto_atTop).congr' (Eventually.of_forall fun j => ?_)⟩
  exact congrArg (fun r : BoundaryRow (m (ns (ms j)) + 1) =>
    r.boundaryLaw (Real.sqrt (3 / (2 * r.sigma)))
      (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) r.sigma_pos))))
    (completeArray_at hmono.injective b filler j)

/-- Varying positive rescalings with limit one preserve the weak limit of map laws. -/
theorem tendsto_scale_laws {μ : ℕ → MapLaw} {B : MapLaw}
    (hμ : Tendsto μ atTop (𝓝 B)) (s : ℕ → Set.Ioi (0 : ℝ))
    (hs : Tendsto (fun j => (s j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => (μ j).map (MeasuredGHSpace.scale (s j).val (s j).property))
      atTop (𝓝 B) := by
  let o : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have hs' : Tendsto s atTop (𝓝 o) := tendsto_subtype_rng.mpr hs
  have hid (P : MapLaw) : P.map id = P := by
    apply Subtype.ext
    exact Measure.map_id
  have hjoint := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error μ
    (X := fun _ => id) (Y := fun j _ => s j)
    (fun _ => measurable_id) (fun _ => measurable_const) (c := o)
    (show Tendsto (fun j => (μ j).map id) atTop (𝓝 B) by simpa only [hid] using hμ)
    (by
      intro ε hε
      have hh := Metric.tendsto_nhds.1 hs' ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hh] with j hj
      have he : {x : MeasuredGHSpace.{0} | ε < dist (s j) o} = ∅ := by
        ext x
        simp [not_lt_of_ge hj.le]
      simp [he, Measure.real])
  let scalePair := fun z : MeasuredGHSpace.{0} × Set.Ioi (0 : ℝ) =>
    MeasuredGHSpace.scale z.2.val z.2.property z.1
  have hscale : Continuous scalePair :=
    MeasuredGHSpace.continuous_scale_joint.comp continuous_swap
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint hscale
  have hcomp (P : MapLaw) (r : Set.Ioi (0 : ℝ)) :
      ((P.map (fun x => (x, r))).map scalePair) =
        P.map (MeasuredGHSpace.scale r.val r.property) := by
    apply Subtype.ext
    exact Measure.map_map hscale.measurable (measurable_id.prodMk measurable_const)
  have ho : MeasuredGHSpace.scale o.val o.property = id :=
    funext MeasuredGHSpace.scale_one
  have hB : (B.map (fun x => (x, o))).map scalePair = B :=
    (hcomp B o).trans ((congrArg (fun f => B.map f) ho).trans (hid B))
  change Tendsto (fun j => ((μ j).map (fun x => (x, s j))).map scalePair)
    atTop (𝓝 ((B.map (fun x => (x, o))).map scalePair)) at ht
  rw [hB] at ht
  exact ht.congr' (Eventually.of_forall fun j => hcomp (μ j) (s j))

/-- A deterministic sequence of prescribed boundary fibers with diverging face and
vertex counts has a subsequence of normalized laws contained in a compact set. -/
theorem compact_boundary_subseq {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {m : ℕ → ℕ} (a : (j : ℕ) → BoundaryRow (m j + 1))
    (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun j => (a j).verticesSubOne) atTop atTop)
    (filler : PrescribedBoundaryArray) (hfiller : BoundaryArrayGrows filler) :
    ∃ (u : ℕ → ℕ) (S : Set MapLaw), StrictMono u ∧ IsCompact S ∧ ∀ j,
      (a (u j)).boundaryLaw (Real.sqrt ((a (u j)).sigma + (a (u j)).perimeterHalf))⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (a (u j)).sigma_pos (Nat.cast_nonneg _)))) ∈ S := by
  obtain ⟨u, hu, hm'⟩ := strictMono_subseq_of_tendsto_atTop hm
  let b := fun j => a (u j)
  let c := completeArray b filler
  have hc := hIP.compact c
    (completeArray_tendsto hm'.injective b filler BoundaryRow.verticesSubOne
      (hg.comp hu.tendsto_atTop) hfiller)
  refine ⟨u, _, hu, hc, fun j => ?_⟩
  apply subset_closure
  refine ⟨m (u j), ?_⟩
  exact congrArg (fun r : BoundaryRow (m (u j) + 1) =>
    r.boundaryLaw (Real.sqrt (r.sigma + r.perimeterHalf))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg r.sigma_pos (Nat.cast_nonneg _)))))
    (completeArray_at hm'.injective b filler j)

/-- The CRT limit applies along arbitrary diverging inner face counts. The
filling array supplies the missing counts and has the same perimeter regime. -/
theorem tree_boundary_of_counts (hTree : MapTreeLimit)
    {m : ℕ → ℕ} (a : (j : ℕ) → BoundaryRow (m j + 1))
    (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun j => (a j).verticesSubOne) atTop atTop)
    (hp : Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop atTop)
    (filler : PrescribedBoundaryArray) (hfg : BoundaryArrayGrows filler)
    (hfp : Tendsto (fun j => (filler j).perimeterHalf / (filler j).sigma) atTop atTop) :
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (2 * (a j).perimeterHalf))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num)
        (Nat.cast_pos.mpr (a j).perimeter_pos))))) atTop (𝓝 crtLaw) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hm.comp hns)
  change StrictMono (fun j => m (ns (ms j))) at hmono
  let b := fun j => a (ns (ms j))
  have hs : Tendsto (ns ∘ ms) atTop atTop := hns.comp hms.tendsto_atTop
  let c := completeArray b filler
  have hc := hTree c
    (completeArray_tendsto hmono.injective b filler BoundaryRow.verticesSubOne (hg.comp hs) hfg)
    (completeArray_tendsto hmono.injective b filler (fun r => r.perimeterHalf / r.sigma)
      (hp.comp hs) hfp)
  refine ⟨ms, (hc.comp hmono.tendsto_atTop).congr' (Eventually.of_forall fun j => ?_)⟩
  exact congrArg (fun r : BoundaryRow (m (ns (ms j)) + 1) =>
    r.boundaryLaw (Real.sqrt (2 * r.perimeterHalf))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num)
        (Nat.cast_pos.mpr r.perimeter_pos)))))
    (completeArray_at hmono.injective b filler j)

end
end BiconditionedTreesMaps.MapsTransfer
