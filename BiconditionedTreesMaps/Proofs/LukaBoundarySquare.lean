module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryExpandRows

/-! The affine correction to excursion square sums under lattice expansion. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

open LukaBoundaryCompress LukaBoundaryTransfer LukaSmall

private theorem tendsto_probability_affine {P : ℕ → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (hP : Tendsto P atTop (𝓝 Q))
    {A B : ℕ → ℝ} {a b : ℝ} (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun j => (P j).map (fun x => A j * x + B j)) atTop
      (𝓝 (Q.map (fun x => a * x + b))) := by
  let c (j : ℕ) := (A j, B j)
  let c₀ := (a, b)
  have hc : Tendsto c atTop (𝓝 c₀) := hA.prodMk_nhds hB
  have hh := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P
    (X := fun _ x => x) (Y := fun j _ => c j)
    (fun _ => measurable_id) (fun _ => measurable_const) (c := c₀)
    (hP.congr fun j => by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id.symm) (fun ε hε => tendsto_const_nhds.congr' (by
      filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with j hj
      rw [show {x : ℝ | ε < dist (c j) c₀} = ∅ by simp [not_lt.mpr hj.le]]
      simp))
  let F (z : ℝ × (ℝ × ℝ)) := z.2.1 * z.1 + z.2.2
  have hF : Continuous F := by unfold F; fun_prop
  have he (p : ProbabilityMeasure ℝ) (c' : ℝ × ℝ) :
      (p.map (fun x => (x, c'))).map F = p.map (fun x => c'.1 * x + c'.2) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map F (Measure.map (fun x => (x, c')) (p : Measure ℝ)) = _
    exact Measure.map_map hF.measurable (measurable_id.prodMk measurable_const)
  simpa only [he, c, c₀] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh hF

/-- Excursion square sums differ from the compressed bridge square sums by
deterministic lattice terms and the contribution of the leaves. -/
theorem lukaSquareLawLimit_of_compressed {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    {y : ℕ → ℕ} (hy : ∀ j, K j - 1 = i * (n j - K j) + d * y j)
    (hypos : ∀ j, 0 < normalizer (compressWeights (nonnegativeLukaWeights θ) i d) (n j - K j) (y j))
    {R S : ℕ → ℝ} (hR : ∀ᶠ j in atTop, 0 < R j) (hS : ∀ᶠ j in atTop, 0 < S j)
    {a b : ℝ}
    (ha : Tendsto (fun j => ((d : ℝ) * S j / R j) ^ 2) atTop (𝓝 a))
    (hb : Tendsto (fun j => ((K j : ℝ) + 2 * i * d * y j + (n j - K j : ℕ) * (i : ℝ) ^ 2) /
      R j ^ 2) atTop (𝓝 b))
    {Q : ProbabilityMeasure ℝ}
    (hQ : Tendsto (fun j => pmfProbability
      ((law (compressWeights (nonnegativeLukaWeights θ) i d) (n j - K j) (y j) (hypos j)).map
        (fun a => bridgeSquares a / positiveRowScale (S j ^ 2)))) atTop (𝓝 Q)) :
    LukaSquareLawLimit θ n K h (fun j => R j ^ 2) (Q.map (fun x => a * x + b)) := by
  let P (j : ℕ) := pmfProbability
    ((law (compressWeights (nonnegativeLukaWeights θ) i d) (n j - K j) (y j) (hypos j)).map
      (fun a => bridgeSquares a / positiveRowScale (S j ^ 2)))
  have ht := tendsto_probability_affine (P := P) hQ ha hb
  refine ⟨hR.mono (fun _ hp => sq_pos_of_pos hp), ht.congr' ?_⟩
  filter_upwards [hR, hS] with j hrj hsj
  have hnrm : 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) :=
    (lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1
      (lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2)).1
  have hfull (v : ℝ → ℝ) :
      ((lukaExcursionLaw θ (n j) (K j) (h j).2.2).map (fun e => v (lukaSquares e.val.val.val))) =
      ((law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) hnrm).map
        (fun s => v ((K j : ℝ) + bridgeSquares s))) := by
    simpa only [PMF.map_comp, Function.comp_def] using
      congrArg (fun p : PMF ℝ => p.map v)
        (map_lukaExcursionLaw_lukaSquares θ (n j) (K j) (h j).1 (h j).2.1 (h j).2.2 hnrm)
  rw [hfull (fun x => x / positiveRowScale (R j ^ 2))]
  have hnrm' := hnrm
  rw [hy j] at hnrm'
  have hexpand (v : ℝ → ℝ) :
      (law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) hnrm).map
        (fun s => v ((K j : ℝ) + bridgeSquares s)) =
      (law (compressWeights (nonnegativeLukaWeights θ) i d) (n j - K j) (y j) (hypos j)).map
        (fun s => v ((K j : ℝ) + ((d : ℝ) ^ 2 * bridgeSquares s + 2 * i * d * y j +
          (n j - K j : ℕ) * (i : ℝ) ^ 2))) := by
    generalize hxy : K j - 1 = x at hnrm ⊢
    have hx : x = i * (n j - K j) + d * y j := hxy.symm.trans (hy j)
    clear hxy
    subst x
    rw [← map_law_expandBridge hd hs hnrm', PMF.map_comp]
    congr 1
    funext a
    exact congrArg (fun z => v ((K j : ℝ) + z)) (bridgeSquares_expandBridge a i d)
  rw [hexpand (fun x => x / positiveRowScale (R j ^ 2))]
  let lukaBoundarySquareMeasurable : MeasurableSpace (Bridge (n j - K j) (y j)) := ⊤
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (PMF.toMeasure _) = _
  rw [← PMF.toMeasure_map _ _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    PMF.toMeasure_map _ _ (by fun_prop)]
  congr 2
  funext a
  simp only [Function.comp_apply, positiveRowScale, ite_eq_left (sq_pos_of_pos hrj),
    ite_eq_left (sq_pos_of_pos hsj)]
  field_simp
  ring

end BiconditionedTreesMaps.LukaBoundary
