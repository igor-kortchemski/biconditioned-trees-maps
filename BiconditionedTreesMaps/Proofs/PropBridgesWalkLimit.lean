module

public import BiconditionedTreesMaps.Proofs.PropBridgesBlockLaws
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import BGW.StableTrees.WalkPathFDD
import BGW.StableTrees.StableProcessLaw
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.MeasurableJumps
import BGW.Skorokhod.Separable
import BGW.Skorokhod.CompleteMetricCompleteness
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Identification of tight triangular step paths by the limits of their block sums.
The right approximation of evaluation times follows the triangular Donsker proof in BGW. -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.PropBridges

private theorem tendsto_floor_sub_div {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ((⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊ : ℕ) : ℝ) / n) atTop
      (𝓝 (t - s)) := by
  have ht : 0 ≤ t := hs.trans hst
  have hb' := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht).comp tendsto_natCast_atTop_atTop
  have ha' := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hs).comp tendsto_natCast_atTop_atTop
  have hsub := hb'.sub ha'
  apply hsub.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hfloor : ⌊(n : ℝ) * s⌋₊ ≤ ⌊(n : ℝ) * t⌋₊ := by
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)
  simp only [Function.comp_apply]
  rw [Nat.cast_sub hfloor, mul_comm (n : ℝ) t, mul_comm (n : ℝ) s]
  field_simp

private theorem ae_continuous_eval_of_no_jump' {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (t : Set.Icc (0 : ℝ) T)
    (ht : (P : Measure (D T ℝ)) {f | Function.leftLim f t ≠ f t} = 0) :
    ∀ᵐ f ∂(P : Measure (D T ℝ)), ContinuousAt (fun g : D T ℝ => g t) f := by
  have hj : ∀ᵐ f : D T ℝ ∂(P : Measure (D T ℝ)), Function.leftLim f t = f t := by
    simpa only [ae_iff, not_not] using ht
  filter_upwards [hj] with f hf
  apply continuousAt_eval
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · change Tendsto f (𝓝[<] t) (𝓝 (f t))
    simpa [hf] using (isCadlag f).tendsto_nhdsLT_leftLim t
  · exact (isCadlag f).isRightContinuous t

private theorem exists_good_approximation' {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (t : Set.Icc (0 : ℝ) T) :
    ∃ s : ℕ → Set.Icc (0 : ℝ) T,
      (∀ n, t ≤ s n) ∧ Tendsto s atTop (𝓝 t) ∧
      ∀ n, ∀ᵐ f ∂(P : Measure (D T ℝ)),
        ContinuousAt (fun g : D T ℝ => g (s n)) f := by
  by_cases ht : (t : ℝ) = T
  · refine ⟨fun _ => t, fun _ => le_rfl, tendsto_const_nhds, fun _ => ?_⟩
    have heq : t = ⟨T, t.property.1.trans t.property.2, le_rfl⟩ := Subtype.ext ht
    rw [heq]
    have hT : 0 ≤ T := t.property.1.trans t.property.2
    have hLip : LipschitzWith 1 (fun g : D T ℝ => g ⟨T, hT, le_rfl⟩) :=
      LipschitzWith.of_dist_le_mul fun f g => by simpa using dist_eval_top_le hT f g
    exact Eventually.of_forall fun _ => hLip.continuous.continuousAt
  · have htT : (t : ℝ) < T := lt_of_le_of_ne t.property.2 ht
    have hex (n : ℕ) : ∃ s : Set.Icc (0 : ℝ) T, t < s ∧ (s : ℝ) < (t : ℝ) + 1 / (n + 1 : ℝ) ∧
        (P : Measure (D T ℝ)) {f | Function.leftLim f s ≠ f s} = 0 := by
      have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      let J := {s : Set.Icc (0 : ℝ) T |
        (P : Measure (D T ℝ)) {f | Function.leftLim f s ≠ f s} ≠ 0}
      have hJ : Set.Countable (Subtype.val '' J : Set ℝ) :=
        (countable_setOf_measure_jump_ne_zero P).image Subtype.val
      have hd := hJ.dense_compl ℝ
      obtain ⟨s, hsJ, hs⟩ := hd.exists_mem_open isOpen_Ioo
        (Set.nonempty_Ioo.mpr (lt_min htT (by linarith : (t : ℝ) < (t : ℝ) + 1 / (n + 1 : ℝ))))
      let u : Set.Icc (0 : ℝ) T := ⟨s, t.property.1.trans hs.1.le,
        (hs.2.trans_le (min_le_left _ _)).le⟩
      refine ⟨u, hs.1, hs.2.trans_le (min_le_right _ _), ?_⟩
      by_contra hu
      exact hsJ ⟨u, hu, rfl⟩
    choose s hts hclose hj using hex
    refine ⟨s, fun n => (hts n).le, ?_, fun n =>
      ae_continuous_eval_of_no_jump' P (s n) (hj n)⟩
    apply tendsto_subtype_rng.mpr
    have hr : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hr)
      (fun n => (hts n).le) (fun n => (hclose n).le)

private theorem tendsto_eval_of_right' {T : ℝ} (f : D T ℝ)
    {s : ℕ → Set.Icc (0 : ℝ) T} {t : Set.Icc (0 : ℝ) T}
    (hs : ∀ n, t ≤ s n) (hlim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => f (s n)) atTop (𝓝 (f t)) := by
  exact (continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag f).isRightContinuous t)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hs⟩)

private theorem tendsto_stableLawAt_of_pos {α d : ℝ} (hd : 0 < d)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 d)) :
    Tendsto (fun n => stableLawAt α (u n)) atTop (𝓝 (stableLawAt α d)) := by
  have hp : Tendsto (fun n => (u n) ^ (1 / α)) atTop (𝓝 (d ^ (1 / α))) :=
    (Real.continuousAt_rpow_const d (1 / α) (Or.inl hd.ne')).tendsto.comp hu
  apply tendsto_probabilityMeasure_map_of_ae_tendsto (stableLaw α)
    (fun _ => by fun_prop) (by fun_prop)
  exact Eventually.of_forall fun x => hp.mul_const x

/-- Every cluster law of a family whose increments converge to independent stable increments has
these increments. -/
private theorem map_increments_of_tendsto' {α : ℝ} {Q : ℕ → ProbabilityMeasure (D 1 ℝ)}
    (hinc : ∀ {k : ℕ} (v : Fin (k + 1) → Set.Icc (0 : ℝ) 1), StrictMono v →
      Tendsto (fun n => (Q n).map (incrementsMap v)) atTop
        (𝓝 (incrementVectorLaw α (fun i => (v i : ℝ)))))
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {P : ProbabilityMeasure (D 1 ℝ)}
    (hP : Tendsto (fun j => Q (q j)) atTop (𝓝 P))
    {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) 1) (ht : StrictMono t) :
    P.map (incrementsMap t) = incrementVectorLaw α (fun i => (t i : ℝ)) := by
  choose s hs hlim hcont using fun i => exists_good_approximation' P (t i)
  let v : ℕ → Fin (k + 1) → Set.Icc (0 : ℝ) 1 := fun n i => s i n
  have hv : ∀ᶠ n in atTop, StrictMono (v n) := by
    have hpair : ∀ i j, ∀ᶠ n in atTop, i < j → v n i < v n j := by
      intro i j
      by_cases hij : i < j
      · exact ((hlim i).eventually_lt (hlim j) (ht hij)).mono fun _ hn _ => hn
      · exact Eventually.of_forall fun _ hh => (hij hh).elim
    have hh := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)
    exact hh.mono fun _ hn i j hij => hn i j hij
  have heq : ∀ᶠ n in atTop,
      P.map (incrementsMap (v n)) = incrementVectorLaw α (fun i => (v n i : ℝ)) := by
    filter_upwards [hv] with n hn
    have hc : ∀ᵐ f ∂(P : Measure (D 1 ℝ)), ContinuousAt (incrementsMap (v n)) f := by
      have hh := ae_all_iff.mpr fun i => hcont i n
      filter_upwards [hh] with f hf
      apply continuousAt_pi.mpr
      intro i
      exact (hf i.succ).sub (hf i.castSucc)
    have hm := BGW.Probability.tendsto_map_of_ae_continuousAt hP
      (fun _ => (measurable_incrementsMap (v n)).aemeasurable) hc
    exact tendsto_nhds_unique hm ((hinc (v n) hn).comp hq)
  have hleft : Tendsto (fun n => P.map (incrementsMap (v n))) atTop
      (𝓝 (P.map (incrementsMap t))) := by
    apply tendsto_probabilityMeasure_map_of_ae_tendsto P
      (fun _ => measurable_incrementsMap _) (measurable_incrementsMap _)
    apply Eventually.of_forall
    intro f
    apply tendsto_pi_nhds.mpr
    intro i
    exact (tendsto_eval_of_right' f (hs i.succ) (hlim i.succ)).sub
      (tendsto_eval_of_right' f (hs i.castSucc) (hlim i.castSucc))
  have hright : Tendsto (fun n => incrementVectorLaw α (fun i => (v n i : ℝ))) atTop
      (𝓝 (incrementVectorLaw α (fun i => (t i : ℝ)))) := by
    apply ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_stableLawAt_of_pos (sub_pos.mpr (ht Fin.castSucc_lt_succ))
    exact ((continuous_subtype_val.tendsto _).comp (hlim i.succ)).sub
      ((continuous_subtype_val.tendsto _).comp (hlim i.castSucc))
  exact tendsto_nhds_unique hleft (hright.congr' (heq.mono fun _ hh => hh.symm))

/-- Cluster laws of step paths start at zero. -/
private theorem ae_start_of_tendsto {ρ : ℕ → ProbabilityMeasure ℝ} {B : ℕ → ℝ}
    {q : ℕ → ℕ} {P : ProbabilityMeasure (D 1 ℝ)}
    (hP : Tendsto (fun j => stepPathLaw (ρ (q j)) 1 B (q j)) atTop (𝓝 P)) :
    ∀ᵐ f : D 1 ℝ ∂(P : Measure (D 1 ℝ)), f ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let Q : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have hz : Continuous (fun f : D 1 ℝ => f z) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [NNReal.coe_one, one_mul]
    exact dist_eval_zero_le zero_le_one f g
  have hzero (n : ℕ) (ν : ProbabilityMeasure ℝ) :
      (stepPathLaw ν 1 B n).map (fun f : D 1 ℝ => f z) = Q := by
    apply Subtype.ext
    change Measure.map (fun f : D 1 ℝ => f z)
      (Measure.map (realStepPath 1 n (B n)) (iidLaw ν : Measure (ℕ → ℝ))) = _
    rw [Measure.map_map (measurable_eval z) (measurable_realStepPath 1 n (B n))]
    have heq : (fun f : D 1 ℝ => f z) ∘ realStepPath 1 n (B n) = fun _ => 0 := by
      funext ω
      exact realStepPath_apply_zero zero_le_one n (B n) ω
    rw [heq]
    simp [Q]
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hz
  have hPQ : P.map (fun f : D 1 ℝ => f z) = Q :=
    tendsto_nhds_unique hm (by simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Q) atTop (𝓝 Q)))
  have hae : ∀ᵐ x : ℝ ∂(P.map (fun f : D 1 ℝ => f z) : Measure ℝ), x = 0 := by
    rw [hPQ]
    simp [Q]
  exact (ae_map_iff (measurable_eval z).aemeasurable (measurableSet_singleton 0)).mp hae

/-- Tightness and weak convergence of proportional block sums identify the row-wise
step-path limit as the stable process law. -/
theorem tendsto_row_stepPathLaw {ν : ℕ → ProbabilityMeasure ℝ} {α : ℝ}
    (hα : 1 < α ∧ α ≤ 2)
    (htight : IsTightMeasureSet (Set.range fun n =>
      (stepPathLaw (ν n) 1 (fun _ => 1) n : Measure (D 1 ℝ))))
    (hblock : ∀ {k : ℕ → ℕ} {t : ℝ}, 0 < t →
      Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 t) →
      Tendsto (fun n => sumLaw (ν n) (k n)) atTop (𝓝 (stableLawAt α t))) :
    Tendsto (fun n => stepPathLaw (ν n) 1 (fun _ => 1) n) atTop
      (𝓝 (stableProcessLaw α 1)) := by
  let Q := fun n => stepPathLaw (ν n) 1 (fun _ => 1) n
  have hinc {k : ℕ} (t : Fin (k + 1) → Icc (0 : ℝ) 1) (ht : StrictMono t) :
      Tendsto (fun n => (Q n).map (incrementsMap t)) atTop
        (𝓝 (incrementVectorLaw α (fun i => (t i : ℝ)))) := by
    let m := fun (i : Fin k) (n : ℕ) => ⌊(n : ℝ) * t i.succ⌋₊ - ⌊(n : ℝ) * t i.castSucc⌋₊
    have hprod : Tendsto (fun n i => sumLaw (ν n) (m i n)) atTop
        (𝓝 fun i : Fin k => stableLawAt α ((t i.succ : ℝ) - t i.castSucc)) := by
      apply tendsto_pi_nhds.2
      intro i
      exact hblock (sub_pos.mpr (ht Fin.castSucc_lt_succ))
        (tendsto_floor_sub_div (t i.castSucc).property.1 (ht Fin.castSucc_lt_succ).le)
    have h := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hprod
    refine h.congr fun n => ?_
    apply ProbabilityMeasure.toMeasure_injective
    have he := map_stepPathLaw_incrementsMap (ν n) 1 (fun _ => 1) n t ht.monotone
    simpa [Q, m, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi] using he.symm
  have htight' : IsTightMeasureSet
      {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) | μ ∈ Set.range Q} := by
    convert htight using 1
    ext μ
    simp [Q]
  apply Filter.tendsto_of_subseq_tendsto
  intro q hq
  have hc := isCompact_closure_of_isTightMeasureSet htight'
  obtain ⟨P, _, r, hr, hlim⟩ := hc.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self (q n)))
  have hqr : Tendsto (q ∘ r) atTop atTop := hq.comp hr.tendsto_atTop
  have hstable : IsStableLevyLaw α 1 P := by
    refine ⟨fun _ => ae_start_of_tendsto (ρ := ν) (B := fun _ => 1) (q := q ∘ r) hlim, ?_⟩
    intro k t ht _
    have h := map_increments_of_tendsto' hinc hqr hlim t ht
    exact congrArg ProbabilityMeasure.toMeasure h
  have heq := (eq_stableProcessLaw_iff hα zero_lt_one).mpr hstable
  exact ⟨r, heq ▸ hlim⟩

private theorem sumLaw_map_sub (μ : ProbabilityMeasure ℝ) (c : ℝ) (k : ℕ) :
    sumLaw (μ.map (fun x : ℝ => x - c)) k =
      (sumLaw μ k).map (fun x : ℝ => x - (k : ℝ) * c) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_sumLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  simp only [sub_eq_add_neg, charFun_map_add_const, Real.inner_apply, charFun_sumLaw, mul_pow]
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Fixed-time convergence of the linearly centered walks gives J₁ convergence
of the grid-centered step paths. The per-step centering discrepancy vanishes. -/
theorem tendsto_row_stepPathLaw_of_marginals (ν : ℕ → ProbabilityMeasure ℝ) (b : ℕ → ℝ)
    {α : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hfix : ∀ t > 0, Tendsto (fun n => (sumLaw (ν n) ⌊(n : ℝ) * t⌋₊).map
      (fun x : ℝ => x - b n * t)) atTop (𝓝 (stableLawAt α t))) :
    Tendsto (fun n => b n / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => stepPathLaw ((ν n).map (fun x : ℝ => x - b n / n)) 1 (fun _ => 1) n)
      atTop (𝓝 (stableProcessLaw α 1)) ∧
    ∀ ε > 0, ∀ η > 0, ∃ d > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ,
      (j : ℝ) ≤ d * n + 2 → maxTail ((ν n).map (fun x : ℝ => x - b n / n)) j ε ≤ η := by
  obtain ⟨hb, hblock⟩ := stable_gridBlockLimits ν b hα hfix
  refine ⟨hb, ?_⟩
  let μ := fun n => (ν n).map (fun x : ℝ => x - b n / n)
  have hm {q k : ℕ → ℕ} {t : ℝ} (hq : Tendsto q atTop atTop) (ht : 0 ≤ t)
      (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 t)) :
      Tendsto (fun n => sumLaw (μ (q n)) (k n)) atTop (𝓝 (stableLawAt α t)) := by
    refine (hblock hq ht hk).congr fun n => ?_
    dsimp only [μ]
    rw [sumLaw_map_sub]
    congr 1
    funext x
    ring
  have hzero : stableLawAt α 0 = diracProba 0 := by
    apply ProbabilityMeasure.toMeasure_injective
    have hexp : 0 < 1 / α := by have := hα.1; positivity
    rw [stableLawAt, ProbabilityMeasure.toMeasure_map, Real.zero_rpow hexp.ne']
    simp [diracProba]
  have hsmall := row_small_block_max μ (fun hq hk => by rw [← hzero]; exact hm hq le_rfl hk)
  have hlarge := row_horizon_max μ (stableLawAt α) (fun hq ht hk => hm hq ht hk)
  refine ⟨?_, hsmall⟩
  apply tendsto_row_stepPathLaw hα
  · apply isTightMeasureSet_row_stepPathLaw μ (fun _ => 1) (Eventually.of_forall fun _ => one_pos)
    · simpa only [mul_one] using hsmall
    · exact zero_lt_one
    · simpa only [mul_one, Nat.floor_natCast] using hlarge
  · exact fun ht hk => hm (q := id) tendsto_id ht.le hk

end BiconditionedTreesMaps.PropBridges
