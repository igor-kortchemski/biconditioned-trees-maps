module

public import BiconditionedTreesMaps.Defs.WalksIICore

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- Lemma 2.2 (i), `lem:techn`. At frequencies bounded away from zero and within the
Fourier integration range, the tilted characteristic function is uniformly of order
at most `σₙ⁻ᵅ`. -/
theorem lemma_2_2_i (p : PMF ℕ) (x : ℕ → ℕ) (b : ℕ → ℝ) (ρ c α : ℝ)
    (_hspan : WeightSpanOne (stepWeights p))
    (_hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop)
    (_hb : MatchesEndpoint (stepWeights p) x b) :
    let σ := fun n => Real.sqrt (tiltedVariance (stepWeights p) (b n))
    (∀ᶠ n in atTop, 0 < σ n) ∧
    ∀ η' : ℝ, 0 < η' → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in atTop, ∀ s : ℝ, η' * σ n ≤ |s| → |s| ≤ Real.pi * σ n →
        ‖tiltedCharacteristic (stepWeights p) (b n) (s / σ n)‖ ≤ C * σ n ^ (-α) :=
  lemma_2_2_i_proof p x b ρ c α _hspan _hG _hx _hb

/-- Lemma 2.2 (ii), `lem:techn`. On the intermediate frequency range, the tilted
characteristic function is uniformly bounded both by a strict contraction depending
on the inner cutoff and by a power bound independent of that cutoff. -/
theorem lemma_2_2_ii (p : PMF ℕ) (x : ℕ → ℕ) (b : ℕ → ℝ) (ρ c α : ℝ)
    (_hspan : WeightSpanOne (stepWeights p))
    (_hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop)
    (_hb : MatchesEndpoint (stepWeights p) x b) :
    let σ := fun n => Real.sqrt (tiltedVariance (stepWeights p) (b n))
    (∀ᶠ n in atTop, 0 < σ n) ∧
    ∃ η' C : ℝ, 0 < η' ∧ 0 < C ∧
      ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 < q ∧ q < 1 ∧
        ∀ᶠ n in atTop, ∀ s : ℝ, η ≤ |s| → |s| ≤ η' * σ n →
          ‖tiltedCharacteristic (stepWeights p) (b n) (s / σ n)‖ ≤ min q (C * |s| ^ (-α)) :=
  lemma_2_2_ii_proof p x b ρ c α _hspan _hG _hx _hb

/-- Theorem 3.2 (i), `thm:CVmarches`, `thm:gencrit_marches`. At the bulk limiting
tilt the centered bridge converges to the standard Brownian bridge at squared scale
`n σ_b²`, and the square sum at that scale concentrates at `1 + m_b²/σ_b²`. -/
theorem theorem_3_2_i (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (γ : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hlower : (leastPositiveDegree w : ℝ) < γ)
    (_hupper : ENNReal.ofReal γ < upperTiltMean w)
    (_hx : Tendsto (endpointRate x) atTop (𝓝 γ)) :
    ∃ b : ℝ, InteriorTilt w b ∧ tiltMean w b = γ ∧
      BridgePathLimit w x h (fun n => Real.sqrt ((n : ℝ) * tiltedVariance w b))
        (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => (n : ℝ) * tiltedVariance w b)
        (1 + tiltMean w b ^ 2 / tiltedVariance w b) :=
  theorem_3_2_i_proof w x γ h _hspan _hlower _hupper _hx

/-- Proposition 3.4, `prop:LLT_implique_convergence_loi_varie`. A uniform
proportional-time local limit of the unconditioned matched tilts gives weak
convergence of the centered bridges to the stable process bridge pinned at zero. -/
theorem proposition_3_4 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (b v : ℕ → ℝ) (α a drift : ℝ)
    (_hspan : WeightSpanOne w) (_hα : 1 < α ∧ α ≤ 2) (_ha : 0 < a)
    (_hbulk : ∀ᶠ n in atTop, (leastPositiveDegree w : ℝ) < endpointRate x n ∧
      ENNReal.ofReal (endpointRate x n) < upperTiltMean w)
    (_hb : MatchesEndpoint w x b) (_hv : Tendsto v atTop atTop)
    (_hLLT : ProportionalWalkLLT w b (fun n => x n) v (driftedStableDensity α a drift)) :
    BridgePathLimit w x h v (driftedStableBridge α a drift 0) :=
  proposition_3_4_proof w x h b v α a drift _hspan _hα _ha _hbulk _hb _hv _hLLT

/-- Proposition 3.5, `prop:LLT_implique_convergence_loi_fixe`. A uniform
proportional-time local limit of the unconditioned boundary walk yields the centered
bridge to the limiting normalized displacement. -/
theorem proposition_3_5 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (v : ℕ → ℝ) (α a drift c : ℝ)
    (_hspan : WeightSpanOne w) (_hα : 1 < α ∧ α ≤ 2) (_ha : 0 < a)
    (_hm : Integrable (fun k : ℤ => (k : ℝ)) (stepIntegerMeasure bd.law))
    (_hv : Tendsto v atTop atTop)
    (_hLLT : ProportionalWalkLLT w (fun _ => ρ)
      (fun n => (n : ℝ) * mean (stepIntegerMeasure bd.law)) v (driftedStableDensity α a drift))
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / v n) atTop (𝓝 c)) :
    BridgePathLimit w x h v (driftedStableBridge α a drift c) :=
  proposition_3_5_proof w x h ρ bd v α a drift c _hspan _hα _ha _hm _hv _hLLT _hdev

/-- Proposition 3.6, `prop:dTV`. After deleting the first largest increment in
the condensation regime, the remaining ordered centered increments approach the
independent centered boundary steps in total variation. -/
theorem proposition_3_6 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop)
    (_htail : CondensationTail w ρ β)
    (_hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (variance (stepIntegerMeasure bd.law)) id
        (endpointDeviation bd.law x)) :
    Tendsto (fun n => tvDist (deletedBridgeLaw w x h (mean (stepIntegerMeasure bd.law)) n)
      (centeredStepProduct bd.law (n - 1))) atTop (𝓝 0) :=
  proposition_3_6_proof w x h ρ bd α β L r _hspan _hst _hr _hdev _htail _hthreshold

/-- Theorem 3.3 (iii), `thm:stable_marches`, `thm:stable_marches_condensation`.
In the condensation regime the centered path has a uniform jump time, the
largest increment accounts for asymptotically all the square sum, and its size
is asymptotic in probability to the excess. -/
theorem theorem_3_3_iii (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atTop)
    (_htail : CondensationTail w ρ β)
    (_hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (variance (stepIntegerMeasure bd.law)) id
        (endpointDeviation bd.law x)) :
    BridgePathLimit w x h (endpointDeviation bd.law x) uniformJumpCenteredBridge ∧
    RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 ∧
    RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
      (fun n a => (bridgeMaximum a : ℝ) / positiveRowScale (endpointDeviation bd.law x n)) 1 :=
  CondensationPath.theorem_3_3_iii_proof w x h ρ bd α β L r _hspan _hst _hr _hdev _htail _hthreshold

end BiconditionedTreesMaps
