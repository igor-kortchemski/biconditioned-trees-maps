module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryBaseline
public import BiconditionedTreesMaps.Proofs.BoundaryBridges

/-! Boundary bridge limits at repeated or skipped lengths. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

/-- The sealed boundary bridge limit along arbitrary compatible rows of diverging length. -/
theorem boundaryBridgeLimits_along_rows (w : ℕ → ℝ≥0) (n k : ℕ → ℕ) {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ} {lam : ℝ}
    (hn : Tendsto n atTop atTop) (hk : ∀ j, 0 < normalizer w (n j) (k j))
    (hspan : WeightSpanOne w) (hst : BoundaryStableStep bd.law α L)
    (hr : StableNorming bd.law α L r)
    (hdev : Tendsto (fun j => ((k j : ℝ) - (n j : ℝ) * mean (stepIntegerMeasure bd.law)) /
      r (n j)) atTop (𝓝 lam))
    (x₀ : ℕ → ℕ) (hx₀ : CompatibleBridges w x₀)
    (hdev₀ : Tendsto (fun l => endpointDeviation bd.law x₀ l / r l) atTop (𝓝 lam)) :
    Tendsto (fun j => pmfProbability ((law w (n j) (k j) (hk j)).map
      (fun a => movingWalkPath (k j) (positiveRowScale (r (n j))) (n j)
        (extendIncrements a.val)))) atTop (𝓝 (centeredStableBridgeLaw α lam)) ∧
    (α ≠ 2 → ∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw α lam : Measure (D 1 ℝ)),
      Summable (fun t : unitInterval => pathJump f t ^ 2)) ∧
    Tendsto (fun j => pmfProbability ((law w (n j) (k j) (hk j)).map
      (fun a => bridgeSquares a / positiveRowScale (r (n j) ^ 2)))) atTop
      (𝓝 (if α = 2 then pmfProbability (PMF.pure (2 + 2 * boundarySquareCorrection bd.law))
        else (centeredStableBridgeLaw α lam).map jumpSquareSum)) := by
  classical
  let A (l y : ℕ) := 0 < normalizer w l y
  let p (l y : ℕ) := ((y : ℝ) - (l : ℝ) * mean (stepIntegerMeasure bd.law)) / r l
  let paths (l y : ℕ) : ProbabilityMeasure (D 1 ℝ) :=
    if h : A l y then pmfProbability ((law w l y h).map
      (fun a => movingWalkPath y (positiveRowScale (r l)) l (extendIncrements a.val)))
    else centeredStableBridgeLaw α lam
  let Q : ProbabilityMeasure ℝ := if α = 2
    then pmfProbability (PMF.pure (2 + 2 * boundarySquareCorrection bd.law))
    else (centeredStableBridgeLaw α lam).map jumpSquareSum
  let squares (l y : ℕ) : ProbabilityMeasure ℝ :=
    if h : A l y then pmfProbability ((law w l y h).map
      (fun a => bridgeSquares a / positiveRowScale (r l ^ 2)))
    else Q
  have hpaths (x : ℕ → ℕ) (hx : CompatibleBridges w x)
      (hd : Tendsto (fun l => p l (x l)) atTop (𝓝 lam)) :
      Tendsto (fun l => paths l (x l)) atTop (𝓝 (centeredStableBridgeLaw α lam)) := by
    have hh := (theorem_3_3_i_proof w x ρ bd α L r lam hx hspan hst hr hd).1.2
    apply hh.congr
    intro l
    rw [show paths l (x l) = pmfProbability ((law w l (x l) (hx l)).map
      (fun a => movingWalkPath (x l) (positiveRowScale (r l)) l (extendIncrements a.val))) by
        simp [paths, A, hx l]]
    apply Subtype.ext
    let lukaBoundaryBridgeMeasurable : MeasurableSpace (Bridge l (x l)) := ⊤
    change (law w l (x l) (hx l)).toMeasure.map
      (fun a => movingWalkPath (x l) (positiveRowScale (r l)) l (extendIncrements a.val)) = _
    exact PMF.toMeasure_map _ _ (fun _ _ => trivial)
  have hsq (x : ℕ → ℕ) (hx : CompatibleBridges w x)
      (hd : Tendsto (fun l => p l (x l)) atTop (𝓝 lam)) :
      Tendsto (fun l => squares l (x l)) atTop (𝓝 Q) := by
    have hh := (theorem_3_3_i_proof w x ρ bd α L r lam hx hspan hst hr hd).2
    by_cases hα : α = 2
    · simp only [hα, ↓reduceIte] at hh
      simp only [Q, hα, ↓reduceIte]
      exact hh.2.congr fun l => by simp [squares, A, hx l]
    · simp only [hα, ↓reduceIte] at hh
      simp only [Q, hα, ↓reduceIte]
      exact hh.2.2.congr fun l => by simp [squares, A, hx l]
  refine ⟨?_, ?_, ?_⟩
  · have hh := tendsto_along_rows A p paths hn hk hdev x₀ hx₀ hdev₀ hpaths
    exact hh.congr fun j => by simp [paths, A, hk j]
  · intro hα
    have hh := (theorem_3_3_i_proof w x₀ ρ bd α L r lam hx₀ hspan hst hr hdev₀).2
    simp only [hα, ↓reduceIte] at hh
    exact hh.1
  · have hh := tendsto_along_rows A p squares hn hk hdev x₀ hx₀ hdev₀ hsq
    exact hh.congr fun j => by simp [squares, A, hk j]

end BiconditionedTreesMaps.LukaBoundary
