/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump

/-!
# The path of partial sums of a uniformly permuted vector

Copied from the Lean project *Triangulating stable laminations*, file
`TriangulatingStableLaminations/Proofs/PermutedPath.lean` of
<https://github.com/igor-kortchemski/triangulating-stable-laminations> at `9d42101`, with the namespace
and the imports changed.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology
open scoped ENNReal

namespace BiconditionedTreesMaps.PermutedBridge

/-- Convergence in law of `P n` to `Q` along the filter `l`: convergence of the integrals of every
bounded continuous function. -/
def ConvergesInLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (P : ℕ → Measure E) (l : Filter ℕ) (Q : Measure E) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂(P n)) l (𝓝 (∫ x, f x ∂Q))

/-- The law of the path `t ↦ a_{π(0)} + ⋯ + a_{π(⌊mt⌋-1)}`, for a uniform permutation `π` of
`{0, …, m-1}`. -/
noncomputable def permutedPathLaw {m : ℕ} (a : Fin m → ℝ) : Measure (BGW.Skorokhod.D 1 ℝ) :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹ •
    ∑ π : Equiv.Perm (Fin m),
      Measure.dirac (BGW.Probability.OneLargeJump.finStepPath m 1 (a ∘ π))

end BiconditionedTreesMaps.PermutedBridge
