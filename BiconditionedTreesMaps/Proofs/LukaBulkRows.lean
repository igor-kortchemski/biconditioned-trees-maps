module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
public import BiconditionedTreesMaps.Proofs.LukaSmallVervaatLimit
public import BiconditionedTreesMaps.Proofs.LukaSmall

/-! Row lemmas for arbitrary compatible Łukasiewicz sizes. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

open LukaSmall

/-- Lemma 4.1 gives a positive bridge normalizer at every compatible size. -/
theorem lukaBridgeTotal_pos_sizes (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (j : ℕ) : 0 < lukaBridgeTotal θ (n j) (K j) := by
  rw [lukaBridgeTotal_eq_mul_lukaExcursionTotal]
  have hn : 0 < n j := lt_of_lt_of_le (h j).1 (h j).2.1
  exact mul_pos (by exact_mod_cast hn) (h j).2.2

/-- The nonnegative separated bridge is compatible at every compatible size. -/
theorem nonnegativeLukaNormalizer_pos_sizes (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (j : ℕ) :
    0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) := by
  obtain ⟨hs, _, _⟩ := lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1
    (lukaBridgeTotal_pos_sizes θ n K h j)
  exact hs

/-- Binary mask bridges are compatible whenever the leaf count is at most the size. -/
theorem binaryMaskNormalizer_pos_sizes (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K)
    (j : ℕ) : 0 < WeightedBridge.normalizer binaryMaskWeights (n j) (K j) :=
  normalizer_pos_of_le _ (by norm_num [binaryMaskWeights]) (by norm_num [binaryMaskWeights])
    (h j).2.1

/-- Vervaat transfer along arbitrary compatible sizes. -/
theorem tendsto_lukaExcursionLaw_of_tendsto_bridge_sizes (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (B : ℕ → ℝ) (hB : ∀ᶠ j in atTop, 0 < B j)
    (hb : ∀ j, 0 < lukaBridgeTotal θ (n j) (K j))
    (hlim : Tendsto (fun j => pmfProbability ((lukaBridgeLaw θ (n j) (K j) (hb j)).map
      (fun w => stepPath w.val.val (B j)))) atTop (𝓝 (BrownianD.bridgeD 1))) :
    Tendsto (fun j => pmfProbability ((lukaExcursionLaw θ (n j) (K j) (h j).2.2).map
      (fun e => stepPath e.val.val.val (B j)))) atTop (𝓝 standardExcursionD) := by
  rw [← bridgeD_map_vervaatD]
  refine (BGW.Probability.tendsto_map_of_ae_continuousAt hlim
    (fun _ => measurable_vervaatD.aemeasurable) ae_continuousAt_vervaatD_bridge).congr' ?_
  filter_upwards [hB] with j hj
  exact map_vervaatD_lukaBridgeLaw θ (n j) (K j) (h j).1 (h j).2.1 (h j).2.2 (hb j) hj

end BiconditionedTreesMaps.LukaBulk
