module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryJumpTransfer
public import BiconditionedTreesMaps.Proofs.LukaBoundaryVervaat
import BGW.Skorokhod.Postcomp
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxScaling

/-! Mask bridge limits along compatible sizes and rescaling of excursion laws. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open BGW.ContinuumTrees
open scoped NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

open LukaBoundaryTransfer LukaSmall

/-- The mask limit at a fixed limiting leaf fraction, along arbitrary compatible sizes. -/
theorem tendsto_mask_rows {n K : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hKn : ∀ j, K j ≤ n j) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hfrac : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 γ)) :
    Tendsto (fun j => pmfProbability
      ((binaryMaskLaw (n j) (K j) (binaryMask_normalizer_pos (n j) (K j) (hKn j))).map
        (fun l => movingWalkPath (K j) (positiveRowScale (Real.sqrt ((n j : ℝ) * (γ * (1 - γ)))))
          (n j) (extendIncrements l.1.val)))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
  classical
  let L (m : ℕ) := positiveRowScale (Real.sqrt ((m : ℝ) * (γ * (1 - γ))))
  let W (m k : ℕ) := if h : k ≤ m then pmfProbability
    ((binaryMaskLaw m k (binaryMask_normalizer_pos m k h)).map
      (fun l => movingWalkPath k (L m) m (extendIncrements l.1.val))) else BrownianD.bridgeD 1
  let y (m : ℕ) := ⌊γ * (m : ℝ)⌋₊
  have hy (m : ℕ) : y m ≤ m :=
    Nat.floor_le_of_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1.le (Nat.cast_nonneg m))
  have hyLim : Tendsto (fun m => (y m : ℝ) / m) atTop (𝓝 γ) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hγ0.le).comp tendsto_natCast_atTop_atTop
  have hall (x : ℕ → ℕ) (hx : ∀ m, x m ≤ m)
      (hxLim : Tendsto (fun m => (x m : ℝ) / m) atTop (𝓝 γ)) :
      Tendsto (fun m => W m (x m)) atTop (𝓝 (BrownianD.bridgeD 1)) := by
    have hh := (LukaBoundaryMask.binaryMask_pathLimit x
      (fun m => binaryMask_normalizer_pos m (x m) (hx m)) γ hγ0 hγ1 hxLim).2
    refine hh.congr fun m => ?_
    dsimp only [W]
    rw [dite_eq_left (hx m), show (fun l : BinaryBridge m (x m) =>
      movingWalkPath (x m) (L m) m (extendIncrements l.1.val)) =
        (fun l : Bridge m (x m) =>
          movingWalkPath (x m) (L m) m (extendIncrements l.val)) ∘ binaryBridgeVal m (x m) by rfl,
      ← PMF.map_comp, binaryMaskLaw_map_val]
    apply ProbabilityMeasure.toMeasure_injective
    let lukaBoundaryMaskMeasurable : MeasurableSpace (Bridge m (x m)) := ⊤
    exact PMF.toMeasure_map _ _ (measurable_of_countable _)
  have hh := tendsto_along_rows (fun m k => k ≤ m) (fun m k => (k : ℝ) / m) W
    hn hKn hfrac y hy hyLim hall
  exact hh.congr fun j => by simp [W, hKn j, L]

/-- Joint scaling of the path and its deterministic spatial factor. -/
theorem tendsto_luka_map_mulPath {P : ℕ → ProbabilityMeasure (D 1 ℝ)}
    {Q : ProbabilityMeasure (D 1 ℝ)} (hP : Tendsto P atTop (𝓝 Q)) {b : ℕ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hb : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun j => (P j).map (mulPath (b j))) atTop (𝓝 (Q.map (mulPath a))) := by
  have h := hb.div_const a
  rw [div_self ha] at h
  have hu := tendsto_map_mulPath hP h
  have hcont : Continuous (mulPath (T := 1) a) :=
    D.continuous_postcomp ⟨fun x => a * x, continuous_const.mul continuous_id⟩
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hu hcont
  refine hlim.congr fun j => ?_
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (mulPath a) (Measure.map (mulPath (b j / a)) (P j : Measure (D 1 ℝ))) = _
  rw [Measure.map_map hcont.measurable (measurable_mulPath _)]
  congr 1
  funext f
  apply BGW.Skorokhod.ext
  intro t
  change a * (b j / a * f t) = b j * f t
  field_simp

/-- Changing the normalization of a Łukasiewicz excursion multiplies its limiting path. -/
theorem lukaPathLimit_rescale {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {S R : ℕ → ℝ}
    (hR : ∀ᶠ j in atTop, 0 < R j) {Q : ProbabilityMeasure (D 1 ℝ)} {a : ℝ}
    (ha : a ≠ 0) (hratio : Tendsto (fun j => S j / R j) atTop (𝓝 a))
    (hS : LukaPathLimit θ n K h S Q) :
    LukaPathLimit θ n K h R (Q.map (mulPath a)) := by
  refine ⟨hR, (tendsto_luka_map_mulPath hS.2 ha hratio).congr' ?_⟩
  filter_upwards [hR, hS.1] with j hrj hsj
  let lukaBoundaryExcursionMeasurable : MeasurableSpace (LukaExcursion (n j) (K j)) := ⊤
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (PMF.toMeasure _) = _
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_mulPath _) (measurable_of_countable _),
    PMF.toMeasure_map _ _ (measurable_of_countable _)]
  congr 2
  funext e
  apply BGW.Skorokhod.ext
  intro t
  simp only [Function.comp_apply, positiveRowScale, ite_eq_left hsj, ite_eq_left hrj]
  change S j / R j * (_ / S j) = _ / R j
  field_simp

/-- The nonleaf scale gives the excursion path limit when square-root size
is negligible. -/
theorem lukaPathLimit_of_negligible_mask {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) (hn : Tendsto n atTop atTop)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hfrac : Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 δ))
    (hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 (1 - δ)))
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (S : ℕ → ℝ) (hS : ∀ j, 0 < S j) (hStop : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun j => (n j : ℝ) / S j ^ 2) atTop (𝓝 0))
    {α pin : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (p : ∀ j, 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1))
    (hp : Tendsto (fun j => pmfProbability
      ((law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (p j)).map
        (fun a => movingWalkPath (K j - 1) (S j) (n j - K j) (extendIncrements a.val))))
      atTop (𝓝 (centeredStableBridgeLaw α pin))) :
    LukaPathLimit θ n K h S ((centeredStableBridgeLaw α pin).map vervaatD) := by
  let L (j : ℕ) := positiveRowScale (Real.sqrt ((n j : ℝ) * ((1 - δ) * (1 - (1 - δ)))))
  have hLform (j : ℕ) : L j = Real.sqrt ((n j : ℝ) * ((1 - δ) * δ)) := by
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.mpr (by have := (h j).1; have := (h j).2.1; omega)
    simp only [L, sub_sub_cancel]
    exact ite_eq_left (Real.sqrt_pos.mpr (mul_pos hn0 (mul_pos (sub_pos.mpr hδ.2) hδ.1)))
  have hL (j : ℕ) : 0 < L j := by
    unfold L positiveRowScale
    split <;> positivity
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hLdivS : Tendsto (fun j => L j / S j) atTop (𝓝 0) := by
    have hlim := (hsmall.mul_const ((1 - δ) * δ)).sqrt
    simp only [zero_mul, Real.sqrt_zero] at hlim
    refine hlim.congr fun j => ?_
    rw [hLform, div_mul_eq_mul_div, Real.sqrt_div (by
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sub_nonneg.mpr hδ.2.le) hδ.1.le)),
      Real.sqrt_sq (hS j).le]
  have hLdivN : Tendsto (fun j => L j / (n j - K j : ℕ)) atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := Real.sqrt ((1 - δ) * δ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp hnR)).div hfrac hδ.1.ne'
    simp only [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0, hN.eventually_gt_atTop 0] with j hj hjN
    have hNj : (0 : ℝ) < (n j - K j : ℕ) := Nat.cast_pos.mpr hjN
    rw [hLform, Real.sqrt_mul hj.le]
    change (Real.sqrt ((1 - δ) * δ) / Real.sqrt (n j) /
      ((n j - K j : ℕ) / (n j : ℝ))) = _
    field_simp [Real.sqrt_ne_zero'.mpr hj]
    rw [Real.sq_sqrt hj.le]
  have hinv := hfrac.inv₀ hδ.1.ne'
  simp only [inv_div] at hinv
  have hmask := hLdivS.mul hinv
  rw [zero_mul] at hmask
  have herror : Tendsto (fun j => ((K j : ℝ) / (n j - K j : ℕ) + 1) / |S j|) atTop (𝓝 0) := by
    have hAbs := hStop.congr (f₂ := fun j => |S j|) (fun j => (abs_of_pos (hS j)).symm)
    have hh := ((hK.div hfrac hδ.1.ne').add_const 1).div_atTop hAbs
    refine hh.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0] with j hj
    dsimp
    rw [div_div_div_cancel_right₀ hj.ne']
  let q (j : ℕ) := binaryMaskLaw (n j) (K j) (binaryMask_normalizer_pos (n j) (K j) (h j).2.1)
  have hq := tendsto_mask_rows hn (fun j => (h j).2.1) (sub_pos.mpr hδ.2)
    (by linarith [hδ.1] : 1 - δ < 1) hK
  have hterminal : ∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw α pin : Measure (D 1 ℝ)),
      ContinuousAt f ⟨1, zero_le_one, le_rfl⟩ := by
    filter_upwards [ae_endpoints_centeredStableBridgeLaw hα pin] with f hf
    let t : unitInterval := ⟨1, zero_le_one, le_rfl⟩
    change ContinuousAt f t
    rw [ContinuousAt, ← nhdsLT_sup_nhdsGE t, tendsto_sup]
    have he : Function.leftLim f t = f t := hf.2.2.trans hf.2.1.symm
    refine ⟨by simpa only [he] using (isCadlag f).tendsto_nhdsLT_leftLim t, ?_⟩
    have ht : Set.Ici t = {t} := by
      ext x
      change t ≤ x ↔ x = t
      constructor
      · intro hx
        exact le_antisymm (show x ≤ t from x.2.2) hx
      · rintro rfl
        exact le_rfl
    rw [ht]
    exact continuousWithinAt_singleton.tendsto
  have hlim := tendsto_separatedLukaLaw_negligible (fun j => (h j).1) (fun j => (h j).2.1)
    (fun j => law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (p j)) q S L
    (fun j => (hS j).ne') (fun j => (hL j).ne') hN hLdivN herror hmask hterminal hp hq
  let hb (j : ℕ) := lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2
  apply lukaPathLimit_vervaat_of_bridge θ n K h S (Eventually.of_forall hS) hb
    (ae_continuousAt_vervaatD_centered hα pin)
  exact hlim.congr fun j => by
    obtain ⟨_, _, he⟩ := lukaBridgeLaw_map_stepPath_eq_separated θ (n j) (K j)
      (h j).1 (h j).2.1 (hb j) (S j)
    exact congrArg pmfProbability he

end BiconditionedTreesMaps.LukaBoundary
