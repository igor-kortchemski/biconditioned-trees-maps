module

public import BiconditionedTreesMaps.Proofs.PropBridgesAtoms
import Mathlib.MeasureTheory.Function.Floor
public import BGW.StableTrees.StableDensityAPI
import BGW.StableTrees.Scalar.DensityPositive
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! From lattice local limits to weak limits of individual sums. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BiconditionedTreesMaps.PropBridges

private noncomputable def cellIndex (s c x : ℝ) : ℤ := ⌊s * x + c⌋

private noncomputable def cellPoint (s c : ℝ) (k : ℤ) : ℝ := ((k : ℝ) - c) / s

private theorem cellIndex_preimage {s : ℝ} (hs : 0 < s) (c : ℝ) (k : ℤ) :
    cellIndex s c ⁻¹' {k} = Ico (cellPoint s c k) (cellPoint s c (k + 1)) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_Ico, cellIndex, cellPoint, Int.cast_add,
    Int.cast_one, div_le_iff₀ hs, lt_div_iff₀ hs, Int.floor_eq_iff]
  constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]

private theorem cellPoint_error {s : ℝ} (hs : 0 < s) (c x : ℝ) :
    |cellPoint s c (cellIndex s c x) - x| ≤ 1 / s := by
  have hlo := Int.floor_le (s * x + c)
  have hhi := Int.lt_floor_add_one (s * x + c)
  unfold cellIndex
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, cellPoint, le_div_iff₀ hs]
    rw [add_mul, neg_mul, div_mul_cancel₀ _ hs.ne']
    linarith
  · rw [sub_le_iff_le_add, cellPoint, div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    linarith

private noncomputable def smoothedDensity (p : Measure ℤ) (s c : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal s * p {cellIndex s c x}

private theorem measurable_cellIndex (s c : ℝ) : Measurable (cellIndex s c) :=
  Measurable.floor (by fun_prop)

private theorem measurable_smoothedDensity (p : Measure ℤ) (s c : ℝ) :
    Measurable (smoothedDensity p s c) :=
  measurable_const.mul ((measurable_of_countable (fun k : ℤ => p {k})).comp (measurable_cellIndex s c))

private noncomputable def smoothedLaw (p : Measure ℤ) (s c : ℝ) : Measure ℝ :=
  volume.withDensity (smoothedDensity p s c)

private theorem smoothedLaw_cell {p : Measure ℤ} {s : ℝ} (hs : 0 < s) (c : ℝ) (k : ℤ) :
    smoothedLaw p s c (cellIndex s c ⁻¹' {k}) = p {k} := by
  rw [smoothedLaw, withDensity_apply _ ((measurable_cellIndex s c) (measurableSet_singleton _))]
  have heq : ∀ x ∈ cellIndex s c ⁻¹' {k},
      smoothedDensity p s c x = ENNReal.ofReal s * p {k} := by
    intro x hx
    have hk : cellIndex s c x = k := hx
    rw [smoothedDensity, hk]
  rw [setLIntegral_congr_fun ((measurable_cellIndex s c) (measurableSet_singleton _)) heq,
    lintegral_const, Measure.restrict_apply_univ, cellIndex_preimage hs, Real.volume_Ico]
  have hwidth : cellPoint s c (k + 1) - cellPoint s c k = 1 / s := by
    simp only [cellPoint, Int.cast_add, Int.cast_one]
    ring
  rw [hwidth, mul_right_comm, ← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne',
    ENNReal.ofReal_one, one_mul]

private theorem map_cellIndex_smoothedLaw {p : Measure ℤ} {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (smoothedLaw p s c).map (cellIndex s c) = p := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_cellIndex s c) (measurableSet_singleton _),
    smoothedLaw_cell hs]

private theorem smoothedDensity_tendsto {p : ℕ → ProbabilityMeasure ℤ} {s c : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hscale : Tendsto s atTop atTop)
    {d : ℝ → ℝ} (hd : Continuous d)
    (x : ℝ)
    (hLLT : ∀ ε > 0, ∀ᶠ n in atTop,
      |s n * (p n : Measure ℤ).real {cellIndex (s n) (c n) x} -
        d (cellPoint (s n) (c n) (cellIndex (s n) (c n) x))| < ε) :
    Tendsto (fun n => smoothedDensity (p n) (s n) (c n) x) atTop (𝓝 (ENNReal.ofReal (d x))) := by
  have harg : Tendsto (fun n => cellPoint (s n) (c n) (cellIndex (s n) (c n) x))
      atTop (𝓝 x) := by
    have hinv := tendsto_inv_atTop_zero.comp hscale
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hinv.eventually (gt_mem_nhds hε)] with n hn
    exact (cellPoint_error (hs n) (c n) x).trans_lt (by simpa [one_div] using hn)
  have herror : Tendsto (fun n => s n * (p n : Measure ℤ).real {cellIndex (s n) (c n) x} -
      d (cellPoint (s n) (c n) (cellIndex (s n) (c n) x))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hLLT ε hε] with n hn
    simpa [Real.dist_eq] using hn
  have hlim : Tendsto (fun n => s n * (p n : Measure ℤ).real {cellIndex (s n) (c n) x})
      atTop (𝓝 (d x)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      herror.add ((hd.tendsto x).comp harg)
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).congr fun n => ?_
  simp only [Function.comp_apply, Measure.real, ENNReal.ofReal_mul (hs n).le, smoothedDensity,
    ENNReal.ofReal_toReal (measure_ne_top (p n : Measure ℤ) _)]

private theorem tendsto_latticeLaw_of_cellApproximation {p : ℕ → ProbabilityMeasure ℤ} {s c : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hscale : Tendsto s atTop atTop)
    {d : ℝ → ℝ} (hd : Continuous d) {P : ProbabilityMeasure ℝ}
    (hP : (P : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (d x)))
    (hLLT : ∀ x : ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      |s n * (p n : Measure ℤ).real {cellIndex (s n) (c n) x} -
        d (cellPoint (s n) (c n) (cellIndex (s n) (c n) x))| < ε) :
    Tendsto (fun n => (p n).map (fun k : ℤ => ((k : ℝ) - c n) / s n)) atTop (𝓝 P) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  let ψ := fun n x => cellPoint (s n) (c n) (cellIndex (s n) (c n) x)
  have hψ (n : ℕ) : Measurable (ψ n) :=
    (measurable_of_countable (cellPoint (s n) (c n))).comp (measurable_cellIndex _ _)
  let F := fun n => (ψ n ⁻¹' G).indicator (smoothedDensity (p n) (s n) (c n))
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_smoothedDensity _ _ _).indicator (hψ n hG.measurableSet)
  have hmass (n : ℕ) : (∫⁻ x, F n x) =
      ((p n).map (cellPoint (s n) (c n)) : Measure ℝ) G := by
    dsimp only [F]
    rw [lintegral_indicator (hψ n hG.measurableSet),
      ← withDensity_apply _ (hψ n hG.measurableSet), ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_of_countable _) hG.measurableSet]
    change smoothedLaw (p n) (s n) (c n) (ψ n ⁻¹' G) =
      (p n : Measure ℤ) (cellPoint (s n) (c n) ⁻¹' G)
    conv_rhs => rw [← map_cellIndex_smoothedLaw (p := (p n : Measure ℤ)) (hs n) (c n)]
    rw [Measure.map_apply (measurable_cellIndex _ _) ((measurable_of_countable _) hG.measurableSet)]
    rfl
  change (P : Measure ℝ) G ≤ liminf (fun n =>
    ((p n).map (cellPoint (s n) (c n)) : Measure ℝ) G) atTop
  rw [hP, withDensity_apply _ hG.measurableSet, ← lintegral_indicator hG.measurableSet]
  simp_rw [← hmass]
  refine (lintegral_mono fun x => ?_).trans (lintegral_liminf_le hF)
  by_cases hx : x ∈ G
  · have hinv := tendsto_inv_atTop_zero.comp hscale
    have hψx : Tendsto (fun n => ψ n x) atTop (𝓝 x) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards [hinv.eventually (gt_mem_nhds hε)] with n hn
      exact (cellPoint_error (hs n) (c n) x).trans_lt (by simpa [one_div] using hn)
    have hlim := smoothedDensity_tendsto hs hscale hd x (hLLT x)
    have hlim' : Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (d x))) := by
      refine hlim.congr' ?_
      filter_upwards [hψx.eventually (hG.mem_nhds hx)] with n hn
      exact (indicator_of_mem (show x ∈ ψ n ⁻¹' G from hn) _).symm
    rw [indicator_of_mem hx, hlim'.liminf_eq]
  · rw [indicator_of_notMem hx]
    exact bot_le

/-- A lattice local limit on the full integer grid implies weak convergence of the
centered and scaled variables. The endpoint mass on each cell is spread uniformly
over that cell when applying Fatou's lemma. -/
theorem tendsto_latticeLaw_of_localLimit {p : ℕ → ProbabilityMeasure ℤ} {s c : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hscale : Tendsto s atTop atTop)
    {d : ℝ → ℝ} (hd : Continuous d) {P : ProbabilityMeasure ℝ}
    (hP : (P : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (d x)))
    (hLLT : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |s n * (p n : Measure ℤ).real {k} - d (((k : ℝ) - c n) / s n)| < ε) :
    Tendsto (fun n => (p n).map (fun k : ℤ => ((k : ℝ) - c n) / s n)) atTop (𝓝 P) :=
  tendsto_latticeLaw_of_cellApproximation hs hscale hd hP fun x ε hε =>
    (hLLT ε hε).mono fun n hn => hn (cellIndex (s n) (c n) x)

/-- A local limit restricted to natural endpoints suffices when zero recedes to
minus infinity in centered coordinates. Each fixed point then belongs to a
cell whose index is covered by the local limit. -/
theorem tendsto_latticeLaw_of_nat_localLimit {p : ℕ → ProbabilityMeasure ℤ} {s c : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hscale : Tendsto s atTop atTop)
    (hcenter : Tendsto (fun n => c n / s n) atTop atTop)
    {d : ℝ → ℝ} (hd : Continuous d) {P : ProbabilityMeasure ℝ}
    (hP : (P : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (d x)))
    (hLLT : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |s n * (p n : Measure ℤ).real {(k : ℤ)} - d (((k : ℝ) - c n) / s n)| < ε) :
    Tendsto (fun n => (p n).map (fun k : ℤ => ((k : ℝ) - c n) / s n)) atTop (𝓝 P) := by
  apply tendsto_latticeLaw_of_cellApproximation hs hscale hd hP
  intro x ε hε
  filter_upwards [hLLT ε hε, hcenter.eventually_ge_atTop (-x)] with n hn hc
  have hnonneg : 0 ≤ cellIndex (s n) (c n) x := by
    apply Int.floor_nonneg.mpr
    have := (le_div_iff₀ (hs n)).mp hc
    linarith
  have hh := hn (cellIndex (s n) (c n) x).toNat
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hnonneg] at hh
  exact hh

/-- Tightness of the centered sums along rows whose lower support bound stays
finite forces the centering to escape when the local-limit density has full support. -/
theorem center_div_scale_tendsto_atTop {p : ℕ → ProbabilityMeasure ℤ} {s c : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hscale : Tendsto s atTop atTop)
    (hsupport : ∀ n k, k < 0 → (p n : Measure ℤ) {k} = 0)
    {d : ℝ → ℝ} (hd : Continuous d) (hdpos : ∀ x, 0 < d x)
    (M : ℝ) (hdM : ∀ x, d x ≤ M)
    {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (d x)))
    (hLLT : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |s n * (p n : Measure ℤ).real {(k : ℤ)} - d (((k : ℝ) - c n) / s n)| < ε)
    (htight : ∀ A : ℝ, ∀ e > (0 : ℝ≥0∞), ∃ K : ℝ, ∀ᶠ n in atTop,
      c n / s n ≤ A → (p n : Measure ℤ) ((fun k : ℤ => ((k : ℝ) - c n) / s n) ⁻¹' Iic K) ≥ 1 - e) :
    Tendsto (fun n => c n / s n) atTop atTop := by
  by_contra ht
  simp only [tendsto_atTop] at ht
  push Not at ht
  obtain ⟨A, hA⟩ := ht
  obtain ⟨q, hq, hqA⟩ := extraction_of_frequently_atTop hA
  have hqt := hq.tendsto_atTop
  have hlim : (P : Measure ℝ) (Ici (-A)) < 1 := by
    have hp : (P : Measure ℝ) (Iio (-A)) ≠ 0 := by
      rw [hP, withDensity_apply _ measurableSet_Iio]
      intro hzero
      have hae := (lintegral_eq_zero_iff' hd.measurable.ennreal_ofReal.aemeasurable).mp hzero
      have hfalse : ∀ᵐ x ∂(volume.restrict (Iio (-A))), False :=
        hae.mono fun x hx => (ENNReal.ofReal_pos.mpr (hdpos x)).ne' hx
      have hvol : volume (Iio (-A)) = 0 := by
        rw [ae_iff] at hfalse
        simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hfalse
      have hsub : Ioc (-A - 2) (-A - 1) ⊆ Iio (-A) := fun x hx => by
        have := hx.2
        change x < -A
        linarith
      have hv : volume (Ioc (-A - 2) (-A - 1)) ≤ 0 := hvol ▸ measure_mono hsub
      rw [Real.volume_Ioc, show -A - 1 - (-A - 2) = 1 by ring, ENNReal.ofReal_one] at hv
      exact one_ne_zero (le_antisymm hv bot_le)
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp
  let e := (1 - (P : Measure ℝ) (Ici (-A))) / 2
  have he : 0 < e := ENNReal.div_pos (tsub_pos_of_lt hlim).ne' (by norm_num)
  obtain ⟨K, hK⟩ := htight A e he
  let L := Icc (-A) (K + 1)
  let f := fun n => smoothedDensity (p (q n)) (s (q n)) (c (q n))
  have hlower : ∀ᶠ n in atTop, 1 - e ≤ ∫⁻ x in L, f n x := by
    filter_upwards [hqt.eventually hK, (hscale.comp hqt).eventually_ge_atTop 1] with n hn hsₙ
    have hqn : c (q n) / s (q n) ≤ A := (hqA n).le
    rw [← withDensity_apply _ measurableSet_Icc]
    change 1 - e ≤ smoothedLaw (p (q n)) (s (q n)) (c (q n)) L
    have hl := hn hqn
    change 1 - e ≤ (p (q n) : Measure ℤ) (cellPoint (s (q n)) (c (q n)) ⁻¹' Iic K) at hl
    refine hl.trans ?_
    conv_lhs => rw [← map_cellIndex_smoothedLaw (p := (p (q n) : Measure ℤ)) (hs (q n)) (c (q n))]
    rw [Measure.map_apply (measurable_cellIndex _ _) ((measurable_of_countable _) measurableSet_Iic)]
    have hnull : smoothedLaw (p (q n)) (s (q n)) (c (q n)) (Iio (-A)) = 0 := by
      rw [smoothedLaw, withDensity_apply _ measurableSet_Iio]
      refine setLIntegral_eq_zero measurableSet_Iio fun x hx => ?_
      have hk : cellIndex (s (q n)) (c (q n)) x < 0 := by
        apply Int.floor_lt.mpr
        have hc := (div_le_iff₀ (hs (q n))).mp hqn
        have hxR : x < -A := hx
        push_cast
        nlinarith [mul_neg_of_pos_of_neg (hs (q n)) (sub_neg.mpr hxR)]
      simp [smoothedDensity, hsupport _ _ hk]
    have hsub : cellIndex (s (q n)) (c (q n)) ⁻¹'
        (cellPoint (s (q n)) (c (q n)) ⁻¹' Iic K) ⊆ L ∪ Iio (-A) := by
      intro x hx
      rcases lt_or_ge x (-A) with hxneg | hxnonneg
      · exact Or.inr hxneg
      · left
        refine ⟨hxnonneg, ?_⟩
        have herr := (abs_le.mp (cellPoint_error (hs (q n)) (c (q n)) x)).1
        have hcell : cellPoint (s (q n)) (c (q n)) (cellIndex (s (q n)) (c (q n)) x) ≤ K := hx
        have hsone : 1 / s (q n) ≤ 1 := (div_le_iff₀ (hs (q n))).mpr (by simpa using hsₙ)
        linarith
    refine (measure_mono hsub).trans ?_
    have hUnion := measure_union_le (μ := smoothedLaw (p (q n)) (s (q n)) (c (q n))) L (Iio (-A))
    simpa [hnull] using hUnion
  have hpoint (x : ℝ) : limsup (fun n => f n x) atTop ≤ ENNReal.ofReal (d x) := by
    refine le_of_forall_gt fun y hy => ?_
    have harg : Tendsto (fun n => cellPoint (s (q n)) (c (q n)) (cellIndex (s (q n)) (c (q n)) x))
        atTop (𝓝 x) := by
      have hinv := tendsto_inv_atTop_zero.comp (hscale.comp hqt)
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards [hinv.eventually (gt_mem_nhds hε)] with n hn
      exact (cellPoint_error (hs (q n)) (c (q n)) x).trans_lt (by simpa [one_div] using hn)
    obtain ⟨ε, hε, hεy⟩ : ∃ ε > 0, ENNReal.ofReal (d x + 2 * ε) < y := by
      have h : ContinuousAt (fun ε : ℝ => ENNReal.ofReal (d x + 2 * ε)) 0 :=
        ENNReal.continuous_ofReal.continuousAt.comp (by fun_prop)
      have h' : Tendsto (fun ε : ℝ => ENNReal.ofReal (d x + 2 * ε)) (𝓝 0)
          (𝓝 (ENNReal.ofReal (d x))) := by simpa only [mul_zero, add_zero] using h.tendsto
      have hgood : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ENNReal.ofReal (d x + 2 * ε) < y :=
        (h'.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
      exact (eventually_mem_nhdsWithin.and hgood).exists
    refine lt_of_le_of_lt (limsup_le_of_le (a := ENNReal.ofReal (d x + 2 * ε)) (h := ?_)) hεy
    filter_upwards [hqt.eventually (hLLT ε hε),
      ((hd.tendsto x).comp harg).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn hdn
    let k := cellIndex (s (q n)) (c (q n)) x
    by_cases hk : k < 0
    · simp [f, smoothedDensity, show cellIndex (s (q n)) (c (q n)) x = k from rfl,
        hsupport _ _ hk]
    · have hkn := Int.toNat_of_nonneg (le_of_not_gt hk)
      have hh := hn k.toNat
      rw [← Int.cast_natCast (R := ℝ), hkn] at hh
      have hb : s (q n) * (p (q n) : Measure ℤ).real {k} ≤ d x + 2 * ε := by
        have he := (abs_lt.mp hh).2
        change d (((k : ℝ) - c (q n)) / s (q n)) < d x + ε at hdn
        linarith
      have heq : f n x = ENNReal.ofReal (s (q n) * (p (q n) : Measure ℤ).real {k}) := by
        simp [f, smoothedDensity, Measure.real, ENNReal.ofReal_mul (hs (q n)).le, k]
      rw [heq]
      exact ENNReal.ofReal_le_ofReal hb
  let bound := ENNReal.ofReal (M + 1)
  have hM : ∀ᶠ n in atTop, ∀ x, f n x ≤ bound := by
    filter_upwards [hqt.eventually (hLLT 1 one_pos)] with n hn x
    let k := cellIndex (s (q n)) (c (q n)) x
    by_cases hk : k < 0
    · simp [f, smoothedDensity, show cellIndex (s (q n)) (c (q n)) x = k from rfl,
        hsupport _ _ hk]
    · have hkn := Int.toNat_of_nonneg (le_of_not_gt hk)
      have hh := hn k.toNat
      rw [← Int.cast_natCast (R := ℝ), hkn] at hh
      have hb : s (q n) * (p (q n) : Measure ℤ).real {k} ≤ M + 1 := by
        linarith [(abs_lt.mp hh).2, hdM (((k : ℝ) - c (q n)) / s (q n))]
      have heq : f n x = ENNReal.ofReal (s (q n) * (p (q n) : Measure ℤ).real {k}) := by
        simp [f, smoothedDensity, Measure.real, ENNReal.ofReal_mul (hs (q n)).le, k]
      exact heq ▸ ENNReal.ofReal_le_ofReal hb
  have hu : limsup (fun n => ∫⁻ x in L, f n x) atTop ≤ (P : Measure ℝ) (Ici (-A)) := by
    have hcapped : (fun n => ∫⁻ x in L, f n x) =ᶠ[atTop]
        (fun n => ∫⁻ x in L, min (f n x) bound) := by
      filter_upwards [hM] with n hn
      exact lintegral_congr fun x => (min_eq_left (hn x)).symm
    rw [limsup_congr hcapped]
    refine (limsup_lintegral_le (fun _ => bound) (fun n =>
      (measurable_smoothedDensity _ _ _).min measurable_const)
      (fun _ => Eventually.of_forall fun _ => min_le_right _ _) ?_).trans ?_
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_lt_top.ne
    · refine (lintegral_mono fun x => (limsup_le_limsup (Eventually.of_forall
        fun n => min_le_left (f n x) bound)).trans (hpoint x)).trans ?_
      rw [← withDensity_apply _ measurableSet_Icc]
      exact hP ▸ measure_mono (fun x hx => hx.1)
  have hl : 1 - e ≤ limsup (fun n => ∫⁻ x in L, f n x) atTop :=
    le_limsup_of_frequently_le hlower.frequently
  have hcontr := hl.trans hu
  let v := (P : Measure ℝ) (Ici (-A))
  have hv : v ≠ ∞ := measure_ne_top _ _
  have hev : e ≤ 1 := ENNReal.half_le_self.trans tsub_le_self
  have hc := ENNReal.toReal_mono hv hcontr
  rw [ENNReal.toReal_sub_of_le hev ENNReal.one_ne_top, ENNReal.toReal_one] at hc
  have hreal : e.toReal = (1 - v.toReal) / 2 := by
    dsimp only [e]
    rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le hlim.le ENNReal.one_ne_top]
    norm_num [v]
  have hvlt : v.toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlim
  linarith

/-- The tightness condition used for the half-lattice local limit follows from
bounded normalized first moments along rows with bounded centering. -/
theorem lattice_tightness_of_mean_bound (p : ℕ → ProbabilityMeasure ℤ) (s c : ℕ → ℝ)
    (hs : ∀ n, 0 < s n) (L : ℝ) (hc₀ : ∀ n, L ≤ c n / s n)
    (hnonneg : ∀ n, ∀ᵐ k : ℤ ∂(p n : Measure ℤ), 0 ≤ k)
    (hint : ∀ n, Integrable (fun k : ℤ => (k : ℝ)) (p n : Measure ℤ))
    (hmean : ∀ A : ℝ, ∃ M : ℝ, ∀ᶠ n in atTop, c n / s n ≤ A →
      (∫ k : ℤ, (k : ℝ) ∂(p n : Measure ℤ)) / s n ≤ M) :
    ∀ A : ℝ, ∀ e > (0 : ℝ≥0∞), ∃ K : ℝ, ∀ᶠ n in atTop, c n / s n ≤ A →
      (p n : Measure ℤ) ((fun k : ℤ => ((k : ℝ) - c n) / s n) ⁻¹' Iic K) ≥ 1 - e := by
  intro A e he
  obtain ⟨M, hM⟩ := hmean A
  let δ := (min e 1).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos (lt_min he zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hδe : ENNReal.ofReal δ ≤ e :=
    (ENNReal.ofReal_toReal_le).trans (min_le_left _ _)
  let R := (max M 0 + 1) / δ
  have hR : 0 < R := div_pos (by positivity) hδ
  refine ⟨R - L, ?_⟩
  filter_upwards [hM] with n hn hc
  have hset : (((fun k : ℤ => ((k : ℝ) - c n) / s n) ⁻¹' Iic (R - L))ᶜ :
      Set ℤ) ⊆ {k : ℤ | R * s n ≤ (k : ℝ)} := by
    intro k hk
    have hk' : R - L < ((k : ℝ) - c n) / s n := lt_of_not_ge hk
    have h := (lt_div_iff₀ (hs n)).mp hk'
    change R * s n ≤ (k : ℝ)
    have hL := (le_div_iff₀ (hs n)).mp (hc₀ n)
    linarith [h, hL]
  have htail := mul_meas_ge_le_integral_of_nonneg
    ((hnonneg n).mono fun k hk => show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk) (hint n) (R * s n)
  have htail' : (p n : Measure ℤ).real {k : ℤ | R * s n ≤ (k : ℝ)} ≤ δ := by
    have hRM : M ≤ R * δ := by
      dsimp [R]
      rw [div_mul_cancel₀ _ hδ.ne']
      linarith [le_max_left M 0]
    have hbound := (div_le_iff₀ (hs n)).mp (hn hc)
    have hprod : R * s n * (p n : Measure ℤ).real {k : ℤ | R * s n ≤ (k : ℝ)} ≤
        (R * s n) * δ := htail.trans (hbound.trans (by
          nlinarith [mul_le_mul_of_nonneg_right hRM (hs n).le]))
    exact le_of_mul_le_mul_left hprod (mul_pos hR (hs n))
  have ht : (p n : Measure ℤ) (((fun k : ℤ => ((k : ℝ) - c n) / s n) ⁻¹'
      Iic (R - L))ᶜ) ≤ e := by
    refine (measure_mono hset).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (p n : Measure ℤ) _)]
    exact (ENNReal.ofReal_le_ofReal htail').trans hδe
  have hm : MeasurableSet ((fun k : ℤ => ((k : ℝ) - c n) / s n) ⁻¹' Iic (R - L)) :=
    (measurable_of_countable _) measurableSet_Iic
  apply tsub_le_iff_right.mpr
  simpa only [measure_univ] using
    (measure_add_measure_compl (μ := (p n : Measure ℤ)) hm).symm.le.trans (add_le_add_right ht _)
open BGW.StableTrees BGW.Probability.BridgeConvergence

/-- Proportional local limits for normalized natural-valued rows give weak stable
limits of their linearly centered sums at every positive time. The centering is
the row mean times its length plus a fixed multiple of the scale. -/
theorem tendsto_proportional_sumLaw (p : ℕ → PMF ℕ) (s c : ℕ → ℝ)
    (hs : ∀ n, 0 < s n) (hscale : Tendsto s atTop atTop)
    {α drift : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hint : ∀ n, Integrable (fun k : ℕ => (k : ℝ)) (p n).toMeasure)
    (hc : ∀ n, c n = (n : ℝ) * (∫ k : ℕ, (k : ℝ) ∂(p n).toMeasure) + drift * s n)
    (hLLT : ∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |s n * (sumMeasureZ (p n) ⌊(n : ℝ) * t⌋₊ {(k : ℤ)}).toReal -
        stableDensityAt α t (((k : ℝ) - c n * t) / s n)| < ε) :
    Tendsto (fun n => c n / s n) atTop atTop ∧
    ∀ t > 0, Tendsto (fun n => (sumProbabilityZ (p n) ⌊(n : ℝ) * t⌋₊).map
      (fun k : ℤ => ((k : ℝ) - c n * t) / s n)) atTop (𝓝 (stableLawAt α t)) := by
  let full := fun n => sumProbabilityZ (p n) n
  have hfull : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |s n * (full n : Measure ℤ).real {(k : ℤ)} -
        stableDensityAt α 1 (((k : ℝ) - c n) / s n)| < ε := by
    intro ε hε
    filter_upwards [hLLT 1 zero_lt_one ε hε] with n hn k
    simpa [full, sumProbabilityZ, Measure.real] using hn k
  have hp₀ (n : ℕ) : ∀ᵐ k : ℤ ∂(full n : Measure ℤ), 0 ≤ k := by
    rw [ae_iff_of_countable]
    intro k hk
    by_contra! h
    exact hk (sumMeasureZ_negative (p n) n h)
  have hc₀ (n : ℕ) : drift ≤ c n / s n := by
    rw [le_div_iff₀ (hs n), hc]
    have hm : 0 ≤ ∫ k : ℕ, (k : ℝ) ∂(p n).toMeasure :=
      integral_nonneg fun k => Nat.cast_nonneg k
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm]
  have hmean (A : ℝ) : ∃ M : ℝ, ∀ᶠ n in atTop, c n / s n ≤ A →
      (∫ k : ℤ, (k : ℝ) ∂(full n : Measure ℤ)) / s n ≤ M := by
    refine ⟨A - drift, Eventually.of_forall fun n hn => ?_⟩
    dsimp only [full]
    rw [div_le_iff₀ (hs n), sumProbabilityZ_mean _ _ (hint n)]
    rw [div_le_iff₀ (hs n), hc] at hn
    linarith
  obtain ⟨M, hM⟩ := stableDensityAt_le_of_ge hα zero_lt_one
  have hctop := center_div_scale_tendsto_atTop hs hscale
    (p := full) (fun n k hk => sumMeasureZ_negative (p n) n hk)
    (stableDensityAt_continuous hα)
    (fun x => by simpa only [stableDensityAt_one] using stableDensity_pos hα x)
    M (hM 1 le_rfl) (stableLawAt_eq_withDensity hα zero_lt_one) hfull
    (lattice_tightness_of_mean_bound full s c hs drift hc₀ hp₀
      (fun n => sumProbabilityZ_integrable (p n) n (hint n)) hmean)
  refine ⟨hctop, ?_⟩
  intro t ht
  apply tendsto_latticeLaw_of_nat_localLimit hs hscale
    (show Tendsto (fun n => c n * t / s n) atTop atTop from by
      refine (hctop.const_mul_atTop ht).congr fun n => ?_
      ring)
    (stableDensityAt_continuous hα) (stableLawAt_eq_withDensity hα ht)
  exact hLLT t ht

end BiconditionedTreesMaps.PropBridges
