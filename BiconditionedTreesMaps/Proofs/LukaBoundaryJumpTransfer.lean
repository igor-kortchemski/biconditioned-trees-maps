module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryExpandRows
public import BiconditionedTreesMaps.Proofs.LukaBoundaryClock

/-! The separated shuffle when the mask fluctuations vanish at the path scale. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.Skorokhod Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

open LukaSmall LukaBoundaryCoupling

private theorem isCadlag_mask_comp {n K : ℕ} (hn : 0 < n) (l : BinaryBridge n K)
    (f : D 1 ℝ) : IsCadlag (fun t => f (maskClock l t)) := by
  let g (k : ℕ) := f (maskClock l (projIcc 0 1 zero_le_one ((k : ℝ) / n)))
  let ω (k : ℕ) := g (k + 1) - g k
  let P := realStepPath 1 n 1 ω
  have hsum (k : ℕ) : BGW.Probability.RealWalk.partialSum ω k = g k - g 0 := by
    induction k with
    | zero => simp [BGW.Probability.RealWalk.partialSum]
    | succ k ih =>
      rw [BGW.Probability.RealWalk.partialSum, Finset.sum_range_succ,
        ← BGW.Probability.RealWalk.partialSum, ih]
      dsimp [ω]
      ring
  have he (t : unitInterval) : P t + g 0 = f (maskClock l t) := by
    let j := maskGridIndex n t
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hj : (j.val : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt)⟩
    rw [show P t = _ from realStepPath_apply t, div_one, hsum]
    change g j.val - g 0 + g 0 = _
    simp only [sub_add_cancel, g]
    have hj' : maskGridIndex n (projIcc 0 1 zero_le_one ((j.val : ℝ) / n)) =
        maskGridIndex n t := by
      apply Fin.ext
      change ⌊(n : ℝ) * (projIcc 0 1 zero_le_one ((j.val : ℝ) / n) : ℝ)⌋₊ = j.val
      rw [projIcc_of_mem zero_le_one hj, mul_div_cancel₀ _ hn'.ne', Nat.floor_natCast]
    apply congrArg f
    apply Subtype.ext
    exact congrArg (fun k : Fin (n + 1) => ((k.val - position l.1 k : ℕ) : ℝ) /
      (n - K : ℕ)) hj'
  rw [← funext he]
  exact (isCadlag P).continuous_comp (continuous_id.add continuous_const)

/-- With asymptotically negligible mask fluctuations, the centered nonleaf
bridge and the shuffled path have the same limit, even with interior jumps. -/
theorem tendsto_stepPath_separated_negligible
    {n K : ℕ → ℕ} (hK : ∀ j, 1 ≤ K j) (hKn : ∀ j, K j ≤ n j)
    (s : ∀ j, Bridge (n j - K j) (K j - 1)) (l : ∀ j, BinaryBridge (n j) (K j))
    (S L : ℕ → ℝ) (hS : ∀ j, S j ≠ 0) (hL : ∀ j, L j ≠ 0)
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (hscale : Tendsto (fun j => L j / (n j - K j : ℕ)) atTop (𝓝 0))
    (herror : Tendsto (fun j => ((K j : ℝ) / (n j - K j : ℕ) + 1) / |S j|) atTop (𝓝 0))
    (hmask : Tendsto (fun j => L j / S j * ((n j : ℝ) / (n j - K j : ℕ))) atTop (𝓝 0))
    {f : D 1 ℝ} {g : C(unitInterval, ℝ)}
    (hf : ContinuousAt f ⟨1, zero_le_one, le_rfl⟩)
    (hs : Tendsto (fun j => movingWalkPath (K j - 1) (S j) (n j - K j)
      (extendIncrements (s j).val)) atTop (𝓝 f))
    (hl : Tendsto (fun j => movingWalkPath (K j) (L j) (n j)
      (extendIncrements (l j).1.val)) atTop (𝓝 (ofContinuous g))) :
    Tendsto (fun j => stepPath (separatedLukaWord (s j) (l j).1) (S j)) atTop (𝓝 f) := by
  classical
  let u j := movingWalkPath (K j - 1) (S j) (n j - K j) (extendIncrements (s j).val)
  let κ j := if K j < n j then maskClock (l j) else id
  let v (j : ℕ) : D 1 ℝ := ⟨fun t => u j (κ j t), by
    dsimp [κ]
    split
    · exact isCadlag_mask_comp (by have := hK j; have := hKn j; omega) (l j) (u j)
    · exact isCadlag (u j)⟩
  have hk : ∀ᶠ j in atTop, K j < n j :=
    (hN.eventually_gt_atTop 0).mono fun _ h => Nat.sub_pos_iff_lt.mp h
  have hclock := tendstoUniformly_maskClock_of_maskLimit l L hL hN hscale hl
  have hκ : TendstoUniformly κ id atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hk, Metric.tendstoUniformly_iff.mp hclock ε hε] with j hj h t
    simpa [κ, hj] using h t
  have hv := tendsto_comp_of_monotone_clocks hs hf κ
    (fun j => by
      by_cases hj : K j < n j
      · simpa only [κ, ite_eq_left hj] using monotone_maskClock (l j)
      · simpa only [κ, ite_eq_right hj] using monotone_id)
    (fun j t => by
      by_cases hj : K j < n j
      · simpa only [κ, ite_eq_left hj] using continuousWithinAt_maskClock (l j) t
      · simpa only [κ, ite_eq_right hj] using continuous_id.continuousWithinAt)
    (fun j => by
      by_cases hj : K j < n j
      · simpa only [κ, ite_eq_left hj] using maskClock_one hj (l j)
      · simp [κ, hj]) hκ (v := v) (fun _ _ => rfl)
  let w (j : ℕ) := stepPath (separatedLukaWord (s j) (l j).1) (S j)
  let R (j : ℕ) (t : unitInterval) :=
    ((K j : ℝ) / (n j - K j : ℕ) *
      ((maskGridIndex (n j) t).val - (n j : ℝ) * (t : ℝ)) - (maskClock (l j) t : ℝ)) / S j
  have hR : TendstoUniformly R (fun _ => 0) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp herror ε hε] with j hj t
    rw [Real.dist_eq, sub_zero] at hj
    rw [dist_comm, Real.dist_eq, sub_zero]
    apply lt_of_le_of_lt _ ((le_abs_self _).trans_lt hj)
    have hgrid : |((maskGridIndex (n j) t).val : ℝ) - (n j : ℝ) * (t : ℝ)| ≤ 1 :=
      Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
    have hq : |(maskClock (l j) t : ℝ)| ≤ 1 :=
      (abs_of_nonneg (maskClock (l j) t).2.1).trans_le (maskClock (l j) t).2.2
    dsimp only [R]
    rw [abs_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hgrid (by positivity)) hq
  have hl' := (tendstoUniformly_mul_continuous (tendstoUniformly_of_tendsto_continuous hl) hmask)
  have he := hR.sub hl'
  have hdist : Tendsto (fun j => dist (w j) (v j)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hk, Metric.tendstoUniformly_iff.mp he _ (half_pos hε)] with j hj h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    refine (dist_le_iSup_dist (w j) (v j)).trans_lt ((ciSup_le fun t => ?_).trans_lt (half_lt_self hε))
    have ht : |0 - (R j t - (L j / S j * ((n j : ℝ) / (n j - K j : ℕ))) *
        movingWalkPath (K j) (L j) (n j) (extendIncrements (l j).1.val) t)| < ε / 2 :=
      by simpa only [Real.dist_eq, Pi.sub_apply, Pi.zero_apply, zero_mul, sub_zero] using h t
    rw [zero_sub, abs_neg] at ht
    rw [Real.dist_eq]
    dsimp only [w]
    rw [stepPath_separatedLukaWord (hK j) hj _ _ _ _ _ (hS j) (hL j), div_self (hS j),
      one_mul]
    change |u j (maskClock (l j) t) - _ + R j t - u j (κ j t)| ≤ _
    rw [show κ j = maskClock (l j) by simp [κ, hj]]
    convert ht.le using 2
    ring
  exact tendsto_of_tendsto_of_dist hv (hdist.congr fun j => dist_comm _ _)

private theorem exists_row_path_coupling {A : ℕ → Type} [∀ j, Countable (A j)]
    [∀ j, MeasurableSpace (A j)] [∀ j, MeasurableSingletonClass (A j)]
    (p : ∀ j, PMF (A j)) (F : ∀ j, A j → D 1 ℝ)
    (hinj : ∀ j, Function.Injective (F j)) {Q : ProbabilityMeasure (D 1 ℝ)}
    (hlim : Tendsto (fun j => pmfProbability ((p j).map (F j))) atTop (𝓝 Q)) :
    ∃ (X : ∀ j, unitInterval → A j) (Y : unitInterval → D 1 ℝ),
      (∀ j, Measurable (X j)) ∧ Measurable Y ∧
      (∀ j, (volume : Measure unitInterval).map (X j) = (p j).toMeasure) ∧
      (volume : Measure unitInterval).map Y = ↑Q ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval), Tendsto (fun j => F j (X j ω)) atTop (𝓝 (Y ω)) := by
  obtain ⟨U, Y, hU, hY, hUlaw, hYlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hlim
  have hEmb (j : ℕ) : MeasurableEmbedding (F j) :=
    ⟨hinj j, measurable_of_countable _, fun E _ =>
      ((Set.to_countable E).image (F j)).measurableSet⟩
  let lukaBoundaryNonempty (j : ℕ) : Nonempty (A j) := ⟨(p j).support_nonempty.choose⟩
  let X (j : ℕ) := (hEmb j).invFun ∘ U j
  have hXm (j : ℕ) : Measurable (X j) := (hEmb j).measurable_invFun.comp (hU j)
  have hmap (j : ℕ) : (volume : Measure unitInterval).map (U j) = (p j).toMeasure.map (F j) :=
    (hUlaw j).trans (PMF.toMeasure_map (F j) (p j) (hEmb j).measurable).symm
  have hleft (j : ℕ) : (hEmb j).invFun ∘ F j = id := funext (hEmb j).leftInverse_invFun
  refine ⟨X, Y, hXm, hY, ?_, hYlaw, ?_⟩
  · intro j
    change Measure.map ((hEmb j).invFun ∘ U j) _ = _
    rw [← Measure.map_map (hEmb j).measurable_invFun (hU j), hmap,
      Measure.map_map (hEmb j).measurable_invFun (hEmb j).measurable, hleft, Measure.map_id]
  · have hre (j : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval), F j (X j ω) = U j ω := by
      have ha : ∀ᵐ u ∂((volume : Measure unitInterval).map (U j)), F j ((hEmb j).invFun u) = u := by
        rw [hmap]
        exact (ae_map_iff (hEmb j).measurable.aemeasurable
          (measurableSet_eq_fun ((hEmb j).measurable.comp (hEmb j).measurable_invFun)
            measurable_id)).mpr (Eventually.of_forall fun a =>
              congrArg (F j) ((hEmb j).leftInverse_invFun a))
      exact ae_of_ae_map (hU j).aemeasurable ha
    filter_upwards [ae_all_iff.mpr hre, hconv] with ω hω hc
    exact hc.congr (fun j => (hω j).symm)

/-- In the infinite-variance regime, the mask sets the clock without contributing
to the limiting path at the nonleaf scale. -/
theorem tendsto_separatedLukaLaw_negligible
    {n K : ℕ → ℕ} (hK : ∀ j, 1 ≤ K j) (hKn : ∀ j, K j ≤ n j)
    (p : ∀ j, PMF (Bridge (n j - K j) (K j - 1)))
    (q : ∀ j, PMF (BinaryBridge (n j) (K j)))
    (S L : ℕ → ℝ) (hS : ∀ j, S j ≠ 0) (hL : ∀ j, L j ≠ 0)
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (hscale : Tendsto (fun j => L j / (n j - K j : ℕ)) atTop (𝓝 0))
    (herror : Tendsto (fun j => ((K j : ℝ) / (n j - K j : ℕ) + 1) / |S j|) atTop (𝓝 0))
    (hmask : Tendsto (fun j => L j / S j * ((n j : ℝ) / (n j - K j : ℕ))) atTop (𝓝 0))
    {Q : ProbabilityMeasure (D 1 ℝ)}
    (hQ : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ContinuousAt f ⟨1, zero_le_one, le_rfl⟩)
    (hp : Tendsto (fun j => pmfProbability ((p j).map fun a =>
      movingWalkPath (K j - 1) (S j) (n j - K j) (extendIncrements a.val))) atTop (𝓝 Q))
    (hq : Tendsto (fun j => pmfProbability ((q j).map fun l =>
      movingWalkPath (K j) (L j) (n j) (extendIncrements l.1.val))) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1))) :
    Tendsto (fun j => pmfProbability ((p j).bind (fun a => (q j).map fun l =>
      stepPath (separatedLukaWord a l.1) (S j)))) atTop (𝓝 Q) := by
  let A (j : ℕ) := Bridge (n j - K j) (K j - 1)
  let C (j : ℕ) := BinaryBridge (n j) (K j)
  let lukaBoundaryJumpMeasurableA (j : ℕ) : MeasurableSpace (A j) := ⊤
  let lukaBoundaryJumpMeasurableC (j : ℕ) : MeasurableSpace (C j) := ⊤
  let lukaBoundaryJumpSingletonA (j : ℕ) : MeasurableSingletonClass (A j) := ⟨fun _ => trivial⟩
  let lukaBoundaryJumpSingletonC (j : ℕ) : MeasurableSingletonClass (C j) := ⟨fun _ => trivial⟩
  let Fs (j : ℕ) (s : A j) :=
    movingWalkPath (K j - 1) (S j) (n j - K j) (extendIncrements s.val)
  let Fl (j : ℕ) (l : C j) :=
    movingWalkPath (K j) (L j) (n j) (extendIncrements l.1.val)
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hXY⟩ :=
    exists_row_path_coupling p Fs (fun j => movingWalkPath_bridge_injective (hS j)) hp
  obtain ⟨ν, M, hM, hMlaw, _, hMconv⟩ :=
    exists_bridgeCoupling (A := C) q Fl
      (fun j => (movingWalkPath_bridge_injective (hL j)).comp Subtype.val_injective) hq
  let Ω := unitInterval × C(unitInterval, ℝ)
  let μ : Measure (unitInterval × Ω) := (volume : Measure unitInterval).prod (ν : Measure Ω)
  let lukaBoundaryJumpProb : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let P : ProbabilityMeasure (unitInterval × Ω) := ⟨μ, lukaBoundaryJumpProb⟩
  let G (j : ℕ) (z : A j × C j) := stepPath (separatedLukaWord z.1 z.2.1) (S j)
  let F (j : ℕ) : unitInterval × Ω → D 1 ℝ := G j ∘ Prod.map (X j) (M j)
  let Z : unitInterval × Ω → D 1 ℝ := Y ∘ Prod.fst
  have hG (j : ℕ) : Measurable (G j) := measurable_of_countable _
  have hF (j : ℕ) : Measurable (F j) := (hG j).comp ((hX j).prodMap (hM j))
  have hZ : Measurable Z := hY.comp measurable_fst
  have hZlaw : P.map Z = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (Y ∘ Prod.fst) μ = _
    rw [← Measure.map_map hY measurable_fst]
    simpa [μ] using hYlaw
  have hFlaw (j : ℕ) : P.map (F j) = pmfProbability ((p j).bind (fun a =>
      (q j).map fun l => stepPath (separatedLukaWord a l.1) (S j))) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (G j ∘ Prod.map (X j) (M j))
      ((volume : Measure unitInterval).prod (ν : Measure Ω)) = _
    rw [← Measure.map_map (hG j) ((hX j).prodMap (hM j)),
      ← Measure.map_prod_map _ _ (hX j) (hM j), hXlaw, hMlaw]
    exact map_prod_pmf_toMeasure (p j) (q j) (fun a b => G j (a, b)) (hG j)
  have hfirst : ∀ᵐ w ∂μ, Tendsto (fun j => Fs j (X j w.1)) atTop (𝓝 (Y w.1)) :=
    ae_of_ae_map measurable_fst.aemeasurable (by
      change ∀ᵐ w ∂Measure.map Prod.fst ((volume : Measure unitInterval).prod (ν : Measure Ω)), _
      simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hXY)
  have hsecond : ∀ᵐ w ∂μ, Tendsto (fun j => Fl j (M j w.2)) atTop (𝓝 (ofContinuous w.2.2)) :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      change ∀ᵐ w ∂Measure.map Prod.snd ((volume : Measure unitInterval).prod (ν : Measure Ω)), _
      simpa only [Measure.map_snd_prod, measure_univ, one_smul] using hMconv)
  have hterminal : ∀ᵐ w ∂μ, ContinuousAt (Z w) ⟨1, zero_le_one, le_rfl⟩ :=
    ae_of_ae_map hZ.aemeasurable (by
      change ∀ᵐ f ∂(P.map Z : Measure (D 1 ℝ)), _
      rw [hZlaw]
      exact hQ)
  rw [← hZlaw]
  refine (BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto P hF hZ ?_).congr hFlaw
  filter_upwards [hfirst, hsecond, hterminal] with w hw₁ hw₂ htw
  exact tendsto_stepPath_separated_negligible hK hKn (fun j => X j w.1) (fun j => M j w.2)
    S L hS hL hN hscale herror hmask htw hw₁ hw₂

end BiconditionedTreesMaps.LukaBoundary
