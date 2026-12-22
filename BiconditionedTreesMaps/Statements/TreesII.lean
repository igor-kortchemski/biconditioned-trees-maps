module

public import BiconditionedTreesMaps.Defs.TreesIICore

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- Theorem 4.3 (i), `thm:CVluka`, `thm:CVluka_bulk`. Along compatible sizes in
any lattice class, bulk leaf proportions yield a standard Brownian excursion
at squared scale `nbF''(b)/F'(b)` and square-sum concentration at one at that scale. -/
theorem theorem_4_3_i (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (τ : ℝ) (_hn : Tendsto n atTop atTop) (_hρ : 0 < weightRadius θ)
    (_h0 : 0 < θ 0) (_hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k)
    (_hτ₀ : 1 - 1 / (lukaMinPositiveDegree θ : ℝ) < τ)
    (_hτρ : ENNReal.ofReal τ < lukaLeafRateUpper θ)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    ∃ b : ℝ, InteriorTilt θ b ∧ lukaLeafRate θ b = τ ∧
      let v := fun j => (n j : ℝ) * (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b
      LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) standardExcursionD ∧
      LukaSquareLimit θ n K h v 1 :=
  theorem_4_3_i_proof θ n K h τ _hn _hρ _h0 _hbranch _hτ₀ _hτρ _hK

/-- Theorem 4.3 (iii), `thm:CVluka`, `thm:CVluka_large`. Along compatible sizes (any
lattice class; no unary weight required), with asymptotically all vertices leaves, a
diverging number of nonleaves and the algebraic disk asymptotic, the path converges to
the standard Brownian excursion at square scale `(1+α)n²/(α(n−Kₙ))` and the rescaled
square sum tends to one in probability. -/
theorem theorem_4_3_iii (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ c α : ℝ) (_h0 : 0 < θ 0) (_hbranch : ∃ j : ℕ, 2 ≤ j ∧ 0 < θ j)
    (_hF : LargeEndpointPGF θ ρ c α)
    (_hN : Tendsto (fun j => n j - K j) atTop atTop)
    (_hrate : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    let v := fun j => (1 + α) * (n j : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ))
    LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) standardExcursionD ∧
      LukaSquareLimit θ n K h v 1 :=
  theorem_4_3_iii_proof θ n K h ρ c α _h0 _hbranch _hF _hN _hrate

/-- Theorem 4.4 (i), `thm:CVluka_distorted`, `thm:CVluka_distorted_drift`.
A finite normalized leaf excess yields the Vervaat excursion of the duration-`1/m`
bridge at the stated spatial scale. The square sum converges to the Gaussian
constant or the square-jump sum of that excursion. -/
theorem theorem_4_4_i (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ : ℝ≥0) (bd : BoundaryStep θ ρ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_hn : Tendsto n atTop atTop) (_h0 : 0 < θ 0)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let m := mean (stepIntegerMeasure bd.law)
    let R := lukaBoundaryVarianceFactor bd.law
    let E := lukaDurationExcursion α m lam (lukaComplement bd.law)
    LukaPathLimit θ n K h (fun j => r (n j)) (E.map (mulPath (Real.sqrt R))) ∧
    if α = 2 then
      LukaSquareLawLimit θ n K h (fun j => r (n j) ^ 2)
        (pmfProbability (PMF.pure (2 * R / m)))
    else
      (∀ᵐ f : D 1 ℝ ∂(E : Measure (D 1 ℝ)), Summable (fun t : unitInterval => pathJump f t ^ 2)) ∧
      LukaSquareLawLimit θ n K h (fun j => r (n j) ^ 2) (E.map jumpSquareSum) :=
  theorem_4_4_i_proof θ n K h ρ bd α L r lam _hn _h0 _hst _hr _hdev

/-- Theorem 4.4 (ii), `thm:CVluka_distorted`, `thm:CVluka_distorted_gaussien`.
For a sublinear negative excess beyond the stable norming, the leaf-matched
tilts give the Brownian excursion multiplied by `√C` and square-sum
concentration at `C` under the corresponding rescalings. -/
theorem theorem_4_4_ii (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ : ℝ≥0) (bd : BoundaryStep θ ρ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hn : Tendsto n atTop atTop) (_h0 : 0 < θ 0)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop atBot)
    (_hsub : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / n j) atTop (𝓝 0)) :
    let C := lukaNegativeConstant bd.law α
    ∃ ε : ℕ → ℝ,
      (∀ᶠ j in atTop, ε j ∈ Set.Ioo 0 1 ∧
        lukaLeafRate θ ((ρ : ℝ) * (1 - ε j)) = (K j : ℝ) / n j) ∧
      let v := fun j => |lukaLeafDeviation bd.law (n j) (K j)| / ε j
      LukaPathLimit θ n K h (fun j => Real.sqrt (v j)) (standardExcursionD.map (mulPath (Real.sqrt C))) ∧
      LukaSquareLimit θ n K h v C :=
  theorem_4_4_ii_proof θ n K h ρ bd α L r _hn _h0 _hst _hr _hdev _hsub

/-- Theorem 4.4 (iii), `thm:CVluka_distorted`, `thm:CVluka_distorted_condensation`.
With sufficiently large positive excess, the extended path has a single jump
at zero and decreases linearly thereafter. The maximum accounts for the square
sum and is asymptotic in probability to the leaf excess divided by `1 - A(ρ)`. -/
theorem theorem_4_4_iii (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ : ℝ≥0) (bd : BoundaryStep θ ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hn : Tendsto n atTop atTop) (_h0 : 0 < θ 0)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop atTop)
    (_htail : CondensationTail θ ρ β)
    (_hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (lukaNonleafVariance bd.law) (fun j => n j - K j)
        (fun j => lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law - 1)) :
    let s := fun j => lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law
    let law := fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2
    (∀ᶠ j in atTop, 0 < s j) ∧
    Tendsto (fun j => pmfProbability ((law j).map
      (fun a => lukaExtendedPath a.val.val.val (positiveRowScale (s j))))) atTop
      (𝓝 (pmfProbability (PMF.pure lukaCondensationPath))) ∧
    RowConvergesInProbability law
      (fun _ a => (lukaMaximum a.val.val.val : ℝ) ^ 2 / lukaSquares a.val.val.val) 1 ∧
    RowConvergesInProbability law
      (fun j a => (lukaMaximum a.val.val.val : ℝ) / positiveRowScale (s j)) 1 :=
  theorem_4_4_iii_proof θ n K h ρ bd α β L r _hn _h0 _hst _hr _hdev _htail _hthreshold

end BiconditionedTreesMaps
