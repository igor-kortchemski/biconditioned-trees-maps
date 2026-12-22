module

public import BiconditionedTreesMaps.Proofs.LukaPositiveBaseline
public import BiconditionedTreesMaps.Proofs.CondensationPathTheorem

/-! Applying condensation at positive endpoints along arbitrary diverging lengths. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.StableTrees.Attraction BGW.Skorokhod
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace BiconditionedTreesMaps.LukaPositive

/-- Extend a limit for compatible condensation arrays to diverging row lengths.
The Boolean coordinate records a fixed choice of logarithmic threshold. -/
theorem tendsto_along_positive_rows {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (hspan : WeightSpanOne w)
    {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk : ∀ j, 0 < normalizer w (n j) (k j))
    (hdev : Tendsto (fun j => ((k j : ℝ) - (n j : ℝ) * mean (stepIntegerMeasure bd.law)) /
      r (n j)) atTop atTop)
    (c : ℝ)
    (hth : ∀ᶠ j in atTop, Real.sqrt (c * (n j : ℝ) * Real.log (n j : ℝ)) ≤
      (k j : ℝ) - (n j : ℝ) * mean (stepIntegerMeasure bd.law))
    {Y : Type*} {ly : Filter Y} (law : ℕ → ℕ → Y)
    (hall : ∀ x : ℕ → ℕ, CompatibleBridges w x →
      Tendsto (fun j => endpointDeviation bd.law x j / r j) atTop atTop →
      (∀ᶠ j : ℕ in atTop, Real.sqrt (c * (j : ℝ) * Real.log (j : ℝ)) ≤
        endpointDeviation bd.law x j) →
      Tendsto (fun j => law j (x j)) atTop ly) :
    Tendsto (fun j => law (n j) (k j)) atTop ly := by
  classical
  let A (l y : ℕ) := 0 < normalizer w l y
  let Δ (l y : ℕ) := (y : ℝ) - (l : ℝ) * mean (stepIntegerMeasure bd.law)
  let G (l y : ℕ) := Real.sqrt (c * (l : ℝ) * Real.log (l : ℝ)) ≤ Δ l y
  let param (l y : ℕ) : ℝ × Bool := (Δ l y / r l, decide (G l y))
  have hgood (z v : ℕ → ℕ) (hg : ∀ᶠ j in atTop, G (z j) (v j)) :
      Tendsto (fun j => (param (z j) (v j)).2) atTop (pure true) :=
    tendsto_pure.mpr (hg.mono fun _ h => decide_eq_true h)
  obtain ⟨x₀, hx₀, hd₀, ht₀⟩ := exists_positive_baseline bd hspan hst hr c
  apply LukaBoundary.tendsto_along_rows A param law hn hk
    (hdev.prodMk (hgood n k hth)) x₀ hx₀ (hd₀.prodMk (hgood id x₀ ht₀))
  intro x hx ht
  apply hall x hx (tendsto_fst.comp ht)
  have he := tendsto_pure.mp (tendsto_snd.comp ht)
  exact he.mono (fun _ h => of_decide_eq_true h)

/-- Both the path limit and the maximum statistics of Theorem 3.3 (iii)
hold at diverging compatible lengths, including repetitions. -/
theorem positiveBridgeLimits_along_rows {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) (hspan : WeightSpanOne w)
    {α β : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ} (hst : BoundaryStableStep bd.law α L)
    (hr : StableNorming bd.law α L r) (htail : CondensationTail w ρ β)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk : ∀ j, 0 < normalizer w (n j) (k j))
    (hdev : Tendsto (fun j => ((k j : ℝ) - (n j : ℝ) * mean (stepIntegerMeasure bd.law)) /
      r (n j)) atTop atTop)
    (hth : FiniteSecondMoment bd.law →
      CondensationThreshold β (variance (stepIntegerMeasure bd.law)) n
        (fun j => (k j : ℝ) - n j * mean (stepIntegerMeasure bd.law))) :
    let e (j : ℕ) := (k j : ℝ) - n j * mean (stepIntegerMeasure bd.law)
    Tendsto (fun j => pmfProbability ((law w (n j) (k j) (hk j)).map
      (fun a => movingWalkPath (k j) (positiveRowScale (e j)) (n j)
        (extendIncrements a.val)))) atTop (𝓝 uniformJumpCenteredBridge) ∧
    RowConvergesInProbability (fun j => law w (n j) (k j) (hk j))
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 ∧
    RowConvergesInProbability (fun j => law w (n j) (k j) (hk j))
      (fun j a => (bridgeMaximum a : ℝ) / positiveRowScale (e j)) 1 := by
  classical
  intro e
  have he : Tendsto e atTop atTop := by
    refine (hdev.atTop_mul_atTop₀ (hr.1.comp hn)).congr' ?_
    filter_upwards [(hr.1.comp hn).eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ (ne_of_gt hj)
  have hc : ∃ c : ℝ, (FiniteSecondMoment bd.law → (β - 3) * variance (stepIntegerMeasure bd.law) < c) ∧
      ∀ᶠ j in atTop, Real.sqrt (c * (n j : ℝ) * Real.log (n j : ℝ)) ≤ e j := by
    by_cases hf : FiniteSecondMoment bd.law
    · obtain ⟨c, hc, hh⟩ := hth hf
      exact ⟨c, fun _ => hc, hh⟩
    · refine ⟨0, fun h => (hf h).elim, ?_⟩
      simpa only [zero_mul, Real.sqrt_zero] using he.eventually_ge_atTop 0
  obtain ⟨c, hc, hth'⟩ := hc
  let A (l y : ℕ) := 0 < normalizer w l y
  let Δ (l y : ℕ) := (y : ℝ) - (l : ℝ) * mean (stepIntegerMeasure bd.law)
  let Q : ProbabilityMeasure ℝ := pmfProbability (PMF.pure 1)
  let laws (l y : ℕ) : ProbabilityMeasure (D 1 ℝ) × ProbabilityMeasure ℝ × ProbabilityMeasure ℝ :=
    if h : A l y then
      (pmfProbability ((law w l y h).map (fun a =>
        movingWalkPath y (positiveRowScale (Δ l y)) l (extendIncrements a.val))),
        pmfProbability ((law w l y h).map (fun a =>
          (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a))),
        pmfProbability ((law w l y h).map (fun a =>
          (bridgeMaximum a : ℝ) / positiveRowScale (Δ l y))))
    else (uniformJumpCenteredBridge, Q, Q)
  have hl (x : ℕ → ℕ) (hx : CompatibleBridges w x)
      (hd : Tendsto (fun j => endpointDeviation bd.law x j / r j) atTop atTop)
      (ht : ∀ᶠ j : ℕ in atTop, Real.sqrt (c * (j : ℝ) * Real.log (j : ℝ)) ≤
        endpointDeviation bd.law x j) :
      Tendsto (fun j => laws j (x j)) atTop (𝓝 (uniformJumpCenteredBridge, Q, Q)) := by
    obtain ⟨hp, hq, hm⟩ := CondensationPath.theorem_3_3_iii_proof
      w x hx ρ bd α β L r hspan hst hr hd htail (fun h => ⟨c, hc h, ht⟩)
    have hP : Tendsto (fun j => (laws j (x j)).1) atTop (𝓝 uniformJumpCenteredBridge) := by
      refine hp.2.congr (fun j => ?_)
      simp only [laws, A, hx j, ↓reduceDIte]
      apply ProbabilityMeasure.toMeasure_injective
      let lukaPositiveBridgeDiscrete : MeasurableSpace (Bridge j (x j)) := ⊤
      exact PMF.toMeasure_map _ _ (fun _ _ => trivial)
    have hQ : Tendsto (fun j => (laws j (x j)).2.1) atTop (𝓝 Q) := by
      refine ((LukaNegative.row_concentration_iff_weak _ _ _).mp hq).congr (fun j => ?_)
      simp [laws, A, hx j]
    have hM : Tendsto (fun j => (laws j (x j)).2.2) atTop (𝓝 Q) := by
      refine ((LukaNegative.row_concentration_iff_weak _ _ _).mp hm).congr (fun j => ?_)
      simp [laws, A, hx j, Δ, endpointDeviation]
    exact hP.prodMk_nhds (hQ.prodMk_nhds hM)
  have ht := tendsto_along_positive_rows bd hspan hst hr hn hk hdev c hth' laws hl
  have hp := (continuous_fst.tendsto (uniformJumpCenteredBridge, Q, Q)).comp ht
  have hq := ((continuous_fst.comp continuous_snd).tendsto (uniformJumpCenteredBridge, Q, Q)).comp ht
  have hm := ((continuous_snd.comp continuous_snd).tendsto (uniformJumpCenteredBridge, Q, Q)).comp ht
  refine ⟨hp.congr (fun j => by simp [laws, A, hk j, e, Δ]), ?_, ?_⟩
  · exact (LukaNegative.row_concentration_iff_weak _ _ _).mpr
      (hq.congr (fun j => by simp [laws, A, hk j]))
  · exact (LukaNegative.row_concentration_iff_weak _ _ _).mpr
      (hm.congr (fun j => by simp [laws, A, hk j, e, Δ]))

end BiconditionedTreesMaps.LukaPositive
