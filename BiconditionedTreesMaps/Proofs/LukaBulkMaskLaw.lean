module

public import BiconditionedTreesMaps.Proofs.LukaBulkMask

/-! The binary-mask law at its bulk path scale. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

open LukaSmall

/-- The mask PMF pushed to the centered moving path is the bulk path law. -/
theorem binaryMaskLaw_bulkPathAt (bm : ℝ) (n K : ℕ)
    (hpos : 0 < WeightedBridge.normalizer binaryMaskWeights n K)
    (hj : 0 < Real.sqrt ((n : ℝ) * tiltedVariance binaryMaskWeights bm)) :
    bulkPathAt binaryMaskWeights bm n K hpos =
      pmfProbability ((binaryMaskLaw n K hpos).map (fun l =>
        movingWalkPath K (positiveRowScale (Real.sqrt ((n : ℝ) * tiltedVariance binaryMaskWeights bm))) n
          (extendIncrements l.1.val))) := by
  rw [show (fun l : BinaryBridge n K =>
      movingWalkPath K (positiveRowScale (Real.sqrt ((n : ℝ) * tiltedVariance binaryMaskWeights bm))) n
        (extendIncrements l.1.val)) =
      (fun l : WeightedBridge.Bridge n K =>
        movingWalkPath K (positiveRowScale (Real.sqrt ((n : ℝ) * tiltedVariance binaryMaskWeights bm))) n
          (extendIncrements l.val)) ∘ binaryBridgeVal n K from rfl, ← PMF.map_comp]
  rw [binaryMaskLaw_map_val]
  apply Subtype.ext
  let maskSpace : MeasurableSpace (WeightedBridge.Bridge n K) := ⊤
  let maskSingleton : MeasurableSingletonClass (WeightedBridge.Bridge n K) := ⟨fun _ => trivial⟩
  dsimp only [bulkPathAt, weightedMovingBridgeLaw, pmfProbability]
  rw [positiveRowScale, ite_eq_left hj]
  ext s hs
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) hs,
    Measure.map_apply (measurable_of_countable _) hs]

end BiconditionedTreesMaps.LukaBulk
