module

public import BiconditionedTreesMaps.Proofs.PropBridgesMarginals
public import BiconditionedTreesMaps.Proofs.PropBridgesWalkLimit
import BGW.MetricMeasure.WeakPerturbation
import BGW.Skorokhod.Postcomp
import BGW.Skorokhod.ProductPaths
import BGW.Skorokhod.MeasurableExtrema

/-! Transporting the grid-centered real walk to the endpoint-centered natural walk. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RealWalk
open BGW.Skorokhod BGW.StableTrees
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.PropBridges

private noncomputable def realStep (p : PMF ℕ) (s : ℝ) : ProbabilityMeasure ℝ :=
  (pmfProbability p).map (fun k : ℕ => (k : ℝ) / s)

private theorem centered_sumLaw (p : PMF ℕ) (s : ℝ) (j : ℕ) (c : ℝ) :
    (sumLaw (realStep p s) j).map (fun x : ℝ => x - c / s) =
      (sumProbabilityZ p j).map (fun k : ℤ => ((k : ℝ) - c) / s) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hsum : (sumLaw (realStep p s) j : Measure ℝ) =
      (Measure.pi fun _ : Fin j => (realStep p s : Measure ℝ)).map
        (fun x : Fin j → ℝ => ∑ i, x i) := by
    rw [coe_sumLaw, ← iidLaw_map_prefix, Measure.map_map (by fun_prop) (measurable_prefixVec j)]
    congr 1
    funext ω
    exact (Fin.sum_univ_eq_sum_range (fun i => ω i) j).symm
  simp only [ProbabilityMeasure.toMeasure_map, hsum]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi (fun _ : Fin j => (realStep p s : Measure ℝ))).map
    ((fun x : ℝ => x - c / s) ∘ (fun u : Fin j → ℝ => ∑ i, u i)) =
      (sumMeasureZ p j).map (fun k : ℤ => ((k : ℝ) - c) / s)
  have heq : (Measure.pi fun _ : Fin j => (realStep p s : Measure ℝ)) =
      (Measure.pi fun _ : Fin j => p.toMeasure).map (fun u i => (u i : ℝ) / s) := by
    exact (measurePreserving_pi (fun _ : Fin j => p.toMeasure)
      (fun _ : Fin j => (realStep p s : Measure ℝ))
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq.symm
  rw [heq, Measure.map_map (by fun_prop) (measurable_of_countable _),
    sumMeasureZ_map, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext u
  dsimp only [Function.comp_apply]
  simp only [Int.cast_sum, Int.cast_natCast, ← Finset.sum_div, sub_div]

private theorem continuous_drift (c : ℝ) : Continuous (driftPath c) := by
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t => c * (t : ℝ), by fun_prop⟩
  let φ : C(ℝ × ℝ, ℝ) := ⟨fun p => p.1 - p.2, continuous_fst.sub continuous_snd⟩
  have hc := (D.continuous_postcomp φ).comp
    ((continuous_prodWithCont (T := 1) (E := ℝ) (F := ℝ)).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : D 1 ℝ => g))))
  exact hc.congr (fun x => BGW.Skorokhod.ext fun _ => rfl)

private theorem movingPath_error (m n : ℕ) {s c lam : ℝ} (hn : 0 < n) (hs : 0 < s)
    (ω : ℕ → ℕ) :
    dist (movingWalkPath m s n ω)
      (driftPath lam (realStepPath 1 n (1 : ℝ) (fun i => (ω i : ℝ) / s - (c / s) / n))) ≤
      |(m - c) / s - lam| + |(c / s) / n| := by
  apply (dist_le_iSup_dist _ _).trans
  refine ciSup_le fun t => ?_
  let k := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have ht := t.property
  have hk : |(n : ℝ) * (t : ℝ) - (k : ℝ)| ≤ 1 := by
    apply abs_le.mpr
    have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht.1)
    have h₂ := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))
    dsimp [k]
    constructor <;> linarith
  change |partialSum (fun i => (ω i : ℝ)) k / s - (m : ℝ) / s * (t : ℝ) -
    (partialSum (fun i => (ω i : ℝ) / s - (c / s) / n) k / 1 - lam * (t : ℝ))| ≤ _
  simp only [partialSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_div, div_one]
  rw [show (∑ i ∈ Finset.range k, (ω i : ℝ)) / s - (m : ℝ) / s * (t : ℝ) -
    ((∑ i ∈ Finset.range k, (ω i : ℝ)) / s - (k : ℝ) * (c / s / n) - lam * (t : ℝ)) =
      -(((m : ℝ) - c) / s - lam) * (t : ℝ) +
        ((k : ℝ) - n * (t : ℝ)) * (c / s / n) by
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  · rw [abs_mul, abs_sub_comm (k : ℝ)]
    simpa using mul_le_mul_of_nonneg_right hk (abs_nonneg (c / s / n))

private theorem realGridIid_eq_map (p : PMF ℕ) (s c : ℝ) :
    (iidLaw ((realStep p s).map (fun x : ℝ => x - c)) : Measure (ℕ → ℝ)) =
    (natIidLaw p : Measure (ℕ → ℕ)).map (fun ω i => (ω i : ℝ) / s - c) := by
  have hrow : (((realStep p s).map (fun x : ℝ => x - c)) : Measure ℝ) =
      p.toMeasure.map (fun k : ℕ => (k : ℝ) / s - c) := by
    simp only [realStep, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
    rfl
  change Measure.infinitePi _ = _
  simp only [hrow]
  exact (Measure.infinitePi_map_pi (μ := fun _ : ℕ => p.toMeasure)
    (f := fun _ (k : ℕ) => (k : ℝ) / s - c) (fun _ => measurable_of_countable _)).symm

private theorem realGridWalk_eq_map (p : PMF ℕ) (s c lam : ℝ) (n : ℕ) :
    ((stepPathLaw ((realStep p s).map (fun x : ℝ => x - (c / s) / n)) 1 (fun _ => 1) n).map
      (driftPath lam) : Measure (D 1 ℝ)) =
    (natIidLaw p : Measure (ℕ → ℕ)).map
      (fun ω => driftPath lam (realStepPath 1 n (1 : ℝ)
        (fun i => (ω i : ℝ) / s - (c / s) / n))) := by
  have hF : Measurable (fun (ω : ℕ → ℕ) (i : ℕ) => (ω i : ℝ) / s - (c / s) / n) :=
    Measurable.of_eval fun i => (measurable_of_countable (fun k : ℕ => (k : ℝ) / s - (c / s) / n)).comp
      (measurable_pi_apply i)
  rw [ProbabilityMeasure.toMeasure_map, coe_stepPathLaw, realGridIid_eq_map,
    Measure.map_map (measurable_realStepPath 1 n 1) hF,
    Measure.map_map (measurable_driftPath lam) ((measurable_realStepPath 1 n 1).comp hF)]
  rfl

private theorem measurable_initial {a r : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    MeasurableSet {f : D 1 ℝ | ∃ t : Icc (0 : ℝ) 1, (t : ℝ) ≤ a ∧ r < |f t|} := by
  let J : Set (Icc (0 : ℝ) 1) := Iic ⟨a, ha⟩
  have hJ : J.OrdConnected := ordConnected_Iic
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  let KT := {q : J // q ∈ K}
  let _ : Countable KT := hKc.to_subtype
  have heq : {f : D 1 ℝ | ∃ t : Icc (0 : ℝ) 1, (t : ℝ) ≤ a ∧ r < |f t|} =
      ⋃ q : KT, {f | r < |f q.val.val|} := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨q, hq, hxq⟩ := hK ℝ x {z | r < |z|}
        (isOpen_lt continuous_const continuous_abs) ⟨t, ht⟩ hx
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact ⟨q.val.val, q.val.property, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_eval (E := ℝ) q.val.val))

/-- Proportional local limits give the endpoint-centered unconditioned walk
limit and the estimates on grid rounding and one-step means. -/
theorem tendsto_movingWalk_of_proportionalLLT (p : ℕ → PMF ℕ) (m : ℕ → ℕ) (s c : ℕ → ℝ)
    (hs : ∀ n, 0 < s n) (hscale : Tendsto s atTop atTop)
    {α drift lam : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hint : ∀ n, Integrable (fun k : ℕ => (k : ℝ)) (p n).toMeasure)
    (hc : ∀ n, c n = (n : ℝ) * (∫ k : ℕ, (k : ℝ) ∂(p n).toMeasure) + drift * s n)
    (hend : Tendsto (fun n => ((m n : ℝ) - c n) / s n) atTop (𝓝 lam))
    (hLLT : ∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |s n * (sumMeasureZ (p n) ⌊(n : ℝ) * t⌋₊ {(k : ℤ)}).toReal -
        stableDensityAt α t (((k : ℝ) - c n * t) / s n)| < ε) :
    Tendsto (fun n => c n / s n) atTop atTop ∧
    Tendsto (fun n => (m n : ℝ) / (n * s n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (∫ k : ℕ, (k : ℝ) ∂(p n).toMeasure) / s n) atTop (𝓝 0) ∧
    Tendsto (fun n => movingWalkLaw p m s n) atTop
      (𝓝 ((stableProcessLaw α 1).map (driftPath lam))) ∧
    ∀ {r q : ℝ}, 0 < r → 0 < q → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      (movingWalkLaw p m s n : Measure (D 1 ℝ))
        {f | ∃ t : Icc (0 : ℝ) 1, (t : ℝ) ≤ a ∧ r < |f t|} ≤ ENNReal.ofReal q := by
  obtain ⟨hctop, hfix⟩ := tendsto_proportional_sumLaw p s c hs hscale hα hint hc hLLT
  have hfix' (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n => (sumLaw (realStep (p n) (s n)) ⌊(n : ℝ) * t⌋₊).map
        (fun x : ℝ => x - c n / s n * t)) atTop (𝓝 (stableLawAt α t)) := by
    refine (hfix t ht).congr fun n => ?_
    have he := centered_sumLaw (p n) (s n) ⌊(n : ℝ) * t⌋₊ (c n * t)
    simpa only [mul_div_right_comm] using he.symm
  obtain ⟨hb, hgrid, hsmall⟩ := tendsto_row_stepPathLaw_of_marginals
    (fun n => realStep (p n) (s n)) (fun n => c n / s n) hα hfix'
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmd : Tendsto (fun n => (m n : ℝ) / (n * s n)) atTop (𝓝 0) := by
    have hh := hb.add (hend.mul hinv)
    simp only [mul_zero, add_zero] at hh
    refine hh.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  have hmean : Tendsto (fun n => (∫ k : ℕ, (k : ℝ) ∂(p n).toMeasure) / s n) atTop (𝓝 0) := by
    have h := hb.sub (hinv.const_mul drift)
    simp only [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, hc n]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [(hs n).ne', hnR]
    ring
  refine ⟨hctop, hmd, hmean, ?_⟩
  let U := fun n => natIidLaw (p n)
  let F := fun n => movingWalkPath (m n) (s n) n
  let G := fun n (ω : ℕ → ℕ) => driftPath lam (realStepPath 1 n (1 : ℝ)
    (fun i => (ω i : ℝ) / s n - (c n / s n) / n))
  have hG n : Measurable (G n) :=
    (measurable_driftPath lam).comp ((measurable_realStepPath 1 n 1).comp (Measurable.of_eval
      fun i => (measurable_of_countable (fun k : ℕ => (k : ℝ) / s n - (c n / s n) / n)).comp
        (measurable_pi_apply i)))
  have hF n : Measurable (F n) :=
    (measurable_driftPath _).comp ((measurable_realStepPath 1 n (s n)).comp (Measurable.of_eval
      fun _ => (measurable_of_countable _).comp (measurable_pi_apply _)))
  have hw : Tendsto (fun n => (U n).map (F n)) atTop
      (𝓝 ((stableProcessLaw α 1).map (driftPath lam))) := by
    apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability U hF hG
    · intro ε hε
      have hbound := (hend.sub_const lam).abs.add hb.abs
      simp only [sub_self, abs_zero, add_zero] at hbound
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hbound.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn hn₀
      have hempty : {ω | ε < dist (F n ω) (G n ω)} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
        exact (not_lt_of_ge ((movingPath_error _ _ hn₀ (hs n) ω).trans hn.le)) hω
      simp [hempty]
    · have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hgrid
        (continuous_drift lam)
      refine hlim.congr fun n => ?_
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact realGridWalk_eq_map _ _ _ _ _
  refine ⟨hw, ?_⟩
  intro r q hr hq
  obtain ⟨d, hd, N, hN⟩ := hsmall (r / 2) (half_pos hr) q hq
  let a := min d (min 1 (r / (4 * (|lam| + 1))))
  have ha : 0 < a := lt_min hd (lt_min one_pos (by positivity))
  have ha₁ : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have had : a ≤ d := min_le_left _ _
  have hal : |lam| * a ≤ r / 4 := by
    have hh := (min_le_right d _).trans (min_le_right 1 (r / (4 * (|lam| + 1))))
    have := (le_div_iff₀ (by positivity : 0 < 4 * (|lam| + 1))).mp hh
    nlinarith
  refine ⟨a, ha, ?_⟩
  have hbound := (hend.sub_const lam).abs.add hb.abs
  simp only [sub_self, abs_zero, add_zero] at hbound
  filter_upwards [hbound.eventually (gt_mem_nhds (show 0 < r / 4 by positivity)),
    eventually_gt_atTop 0, eventually_ge_atTop N] with n hn hn₀ hnN
  let k := ⌊(n : ℝ) * a⌋₊
  let Ψ := fun (ω : ℕ → ℕ) (i : ℕ) => (ω i : ℝ) / s n - (c n / s n) / n
  let Q := (realStep (p n) (s n)).map (fun x : ℝ => x - (c n / s n) / n)
  have hΨ : Measurable Ψ := Measurable.of_eval fun i =>
    (measurable_of_countable (fun l : ℕ => (l : ℝ) / s n - (c n / s n) / n)).comp
      (measurable_pi_apply i)
  have hset : F n ⁻¹' {f | ∃ t : Icc (0 : ℝ) 1, (t : ℝ) ≤ a ∧ r < |f t|} ⊆
      Ψ ⁻¹' maxExceed k (r / 2) := by
    rintro ω ⟨t, ht, hω⟩
    let j := ⌊(n : ℝ) * (t : ℝ)⌋₊
    have hjk : j ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    have hj : |(n : ℝ) * (t : ℝ) - (j : ℝ)| ≤ 1 := by
      have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.2.1)
      have h₂ := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff : |F n ω t - partialSum (Ψ ω) j| ≤ r / 2 := by
      change |partialSum (fun i => (ω i : ℝ)) j / s n - (m n : ℝ) / s n * (t : ℝ) -
        partialSum (Ψ ω) j| ≤ _
      simp only [Ψ, partialSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.sum_div]
      rw [show (∑ i ∈ Finset.range j, (ω i : ℝ)) / s n - (m n : ℝ) / s n * (t : ℝ) -
        ((∑ i ∈ Finset.range j, (ω i : ℝ)) / s n - (j : ℝ) * (c n / s n / n)) =
          -( (((m n : ℝ) - c n) / s n - lam)) * (t : ℝ) +
          ((j : ℝ) - n * (t : ℝ)) * (c n / s n / n) - lam * (t : ℝ) by
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn₀.ne'
        field_simp [(hs n).ne', hnR]
        ring]
      have h₁ : |-( ((m n : ℝ) - c n) / s n - lam) * (t : ℝ)| ≤
          |((m n : ℝ) - c n) / s n - lam| := by
        rw [abs_mul, abs_neg, abs_of_nonneg t.2.1]
        exact mul_le_of_le_one_right (abs_nonneg _) t.2.2
      have h₂ : |((j : ℝ) - n * (t : ℝ)) * (c n / s n / n)| ≤ |c n / s n / n| := by
        rw [abs_mul, abs_sub_comm (j : ℝ)]
        simpa using mul_le_mul_of_nonneg_right hj (abs_nonneg (c n / s n / n))
      have h₃ : |lam * (t : ℝ)| ≤ r / 4 := by
        rw [abs_mul, abs_of_nonneg t.2.1]
        exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans hal
      have htri := abs_sub (-( ((m n : ℝ) - c n) / s n - lam) * (t : ℝ) +
          ((j : ℝ) - n * (t : ℝ)) * (c n / s n / n)) (lam * (t : ℝ))
      linarith [htri, abs_add_le (-( ((m n : ℝ) - c n) / s n - lam) * (t : ℝ))
          (((j : ℝ) - n * (t : ℝ)) * (c n / s n / n))]
    have htail : r / 2 < |partialSum (Ψ ω) j| := by
      have htri := abs_sub_le (F n ω t) (partialSum (Ψ ω) j) 0
      simp only [sub_zero] at htri
      linarith
    exact ⟨j, hjk, htail⟩
  change ((U n).map (F n) : Measure (D 1 ℝ)) _ ≤ _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hF n) (measurable_initial ⟨ha.le, ha₁⟩)]
  refine (measure_mono hset).trans ?_
  rw [← Measure.map_apply hΨ (measurableSet_maxExceed _ _)]
  change ((natIidLaw (p n) : Measure (ℕ → ℕ)).map Ψ) (maxExceed k (r / 2)) ≤ _
  rw [← realGridIid_eq_map (p n) (s n) ((c n / s n) / n)]
  have hk : (k : ℝ) ≤ d * n + 2 := by
    have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ha.le)
    nlinarith [mul_le_mul_of_nonneg_right had (Nat.cast_nonneg (α := ℝ) n)]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (iidLaw Q : Measure (ℕ → ℝ)) _)]
  exact ENNReal.ofReal_le_ofReal (hN n hnN k hk)


end BiconditionedTreesMaps.PropBridges
