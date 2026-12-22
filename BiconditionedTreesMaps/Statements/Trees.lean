module

public import BiconditionedTreesMaps.Defs.TreesCoding
public import BiconditionedTreesMaps.Proofs.LukaSeparation
public import BiconditionedTreesMaps.Proofs.LukaSmall

/-! Draft statements for biconditioned Łukasiewicz laws and their Brownian limits. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability
open Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- Lemma 4.1, `lem:vervaat`. The discrete Vervaat rotation of the joint walk and
leaf-count coordinates under the bridge law has their biconditioned excursion law. -/
theorem lemma_4_1 (θ : ℕ → ℝ≥0) (n K : ℕ) (_hK : 1 ≤ K) (_hKn : K ≤ n)
    (h : 0 < lukaExcursionTotal θ n K) :
    ∃ hb : 0 < lukaBridgeTotal θ n K,
      (lukaBridgeLaw θ n K hb).map (fun w => lukaVervaatCoordinates (n := n) w.val.val) =
        (lukaExcursionLaw θ n K h).map (fun w => lukaCoordinates (n := n) w.val.val.val) :=
  LukaSmall.map_lukaVervaatCoordinates_eq_lukaCoordinates θ n K _hK _hKn h

/-- Lemma 4.2, `lem:separation_sauts`. The walk from an independent nonnegative bridge
of length `n−K` and endpoint `K−1` and a binary mask bridge of length `n` and
endpoint `K`, placed by `Wₖ = Sₖ₋Lₖ − Lₖ`, has the biconditioned bridge law. -/
theorem lemma_4_2 (θ : ℕ → ℝ≥0) (n K : ℕ) (_hK : 1 ≤ K) (_hKn : K ≤ n)
    (h : 0 < lukaBridgeTotal θ n K) :
    ∃ (hs : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1))
      (hl : 0 < WeightedBridge.normalizer binaryMaskWeights n K),
      (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
          (fun s => (WeightedBridge.law binaryMaskWeights n K hl).map (separatedLukaPositions s)) =
        (lukaBridgeLaw θ n K h).map (fun w (k : Fin (n + 1)) => (w.val.val.take k.val).sum) :=
  lemma_4_2_proof θ n K _hK _hKn h

/-- Theorem 4.3 (ii), `thm:CVluka`, `thm:CVluka_small`. With a diverging sublinear
number of leaves and positive unary and binary weights, the rescaled path converges
to the standard Brownian excursion and the square sum divided by `2Kₙ` tends to one
in probability. -/
theorem theorem_4_3_ii (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (h : CompatibleLukaRows θ K)
    (_hρ : 0 < weightRadius θ) (_h0 : 0 < θ 0)
    (_h1 : 0 < θ 1) (_h2 : 0 < θ 2)
    (_hK : Tendsto K atTop atTop)
    (_hrate : Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    BrownianLukaLimits θ K h (fun n => 2 * (K n : ℝ)) :=
  theorem_4_3_ii_proof θ K h _hρ _h0 _h1 _h2 _hK _hrate

example : ∃ (θ : ℕ → ℝ≥0), 1 ≤ (2 : ℕ) ∧ 2 ≤ (3 : ℕ) ∧
    0 < lukaBridgeTotal θ 3 2 ∧ 0 < lukaExcursionTotal θ 3 2 := by
  let w : LukaBridge 3 2 :=
    ⟨⟨[1, -1, -1], by
      refine ⟨rfl, ?_, by norm_num⟩
      intro a ha
      simp at ha
      rcases ha with rfl | rfl <;> norm_num⟩, by
      norm_num [wordACount, List.countP_cons]⟩
  let e : LukaExcursion 3 2 := ⟨w, by
    refine ⟨w.val.property.2.1, w.val.property.2.2, ?_⟩
    intro i hi
    have h : i < 3 := hi
    interval_cases i <;> norm_num [w]⟩
  refine ⟨fun _ => 1, by decide, by decide, ?_, ?_⟩
  · refine Finset.sum_pos' (fun _ _ => by positivity) ⟨w, Finset.mem_univ _, ?_⟩
    norm_num [lukaWordWeight, w]
  · refine Finset.sum_pos' (fun _ _ => by positivity) ⟨e, Finset.mem_univ _, ?_⟩
    norm_num [lukaWordWeight, e, w]

private def stemmedStar (K : ℕ) : ℕ → PlaneTree
  | 0 => .node (List.replicate K (.node []))
  | s + 1 => .node [stemmedStar K s]

private theorem stemmedStarSize (K s : ℕ) :
    (stemmedStar K s).size = K + 1 + s := by
  induction s with
  | zero => simp [stemmedStar, PlaneTree.size_node, Nat.add_comm]
  | succ s ih =>
    simp [stemmedStar, PlaneTree.size_node, ih]
    omega

private theorem stemmedStarLeaves (K s : ℕ) (hK : 0 < K) :
    (stemmedStar K s).treeACount {0} = K := by
  induction s with
  | zero =>
    simp [stemmedStar, PlaneTree.treeACount, List.countP_replicate, Nat.ne_zero_of_lt hK]
  | succ s ih =>
    simpa [stemmedStar, PlaneTree.treeACount, List.countP_cons] using ih

private theorem constantTreeTotal (n K : ℕ) (hK : 1 ≤ K) (hle : K ≤ n) :
    0 < lukaExcursionTotal (fun _ => 1) (n + 1) K := by
  let t : BiconditionedPlaneTree (n + 1) K :=
    ⟨stemmedStar K (n - K), by rw [stemmedStarSize]; omega, stemmedStarLeaves _ _ hK⟩
  let w := lukaTreeEquiv (n + 1) K t
  refine Finset.sum_pos' (fun _ _ => by positivity) ⟨w, Finset.mem_univ _, ?_⟩
  simp [lukaWordWeight]

private theorem constantLeafRows (K : ℕ → ℕ) (hzero : K 0 = 1)
    (hK : ∀ n : ℕ, 1 ≤ n → 1 ≤ K n ∧ K n ≤ n) :
    CompatibleLukaRows (fun _ => 1) K := by
  intro n
  cases n with
  | zero =>
    rw [hzero]
    let t : BiconditionedPlaneTree 1 1 :=
      ⟨PlaneTree.node [], by simp [PlaneTree.size_node], by simp [PlaneTree.treeACount]⟩
    refine ⟨le_rfl, le_rfl, ?_⟩
    let w := lukaTreeEquiv 1 1 t
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨w, Finset.mem_univ _, ?_⟩
    simp [lukaWordWeight]
  | succ n =>
    obtain ⟨hpos, hle⟩ := hK (n + 1) (by omega)
    exact ⟨hpos, by omega, constantTreeTotal (n + 1) (K (n + 1)) hpos hle⟩

private theorem constantSparseRows :
    ∃ K : ℕ → ℕ, K 0 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ K n ∧ K n ≤ n) ∧ Tendsto K atTop atTop ∧
      Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  obtain ⟨x, hx, hdiv, hrate⟩ := WalksTrees.smallEndpointSequence
  refine ⟨fun n => max 1 (x n), by simp [Nat.eq_zero_of_le_zero (hx 0)], ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨le_max_left _ _, max_le hn (hx n)⟩
  · exact tendsto_atTop_mono (fun _ => le_max_right _ _) hdiv
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
    · exact Eventually.of_forall fun _ => by positivity
    · filter_upwards [hdiv.eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (1 : ℕ)] with n hx1 hn
      rw [max_eq_right hx1, endpointRate, max_eq_left hn]
      exact div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast (show 0 < n by omega)) (by linarith)

example : ∃ K : ℕ → ℕ, CompatibleLukaRows (fun _ => 1) K ∧
    0 < weightRadius (fun _ => 1) ∧ (0 : ℝ≥0) < 1 ∧ (0 : ℝ≥0) < 1 ∧ (0 : ℝ≥0) < 1 ∧
    Tendsto K atTop atTop ∧ Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  obtain ⟨K, hzero, hK, hdiv, hrate⟩ := constantSparseRows
  refine ⟨K, constantLeafRows K hzero hK, ?_, by simp, by simp, by simp, hdiv, hrate⟩
  rw [WalksTrees.constantWeightsLargeEndpoint.2.2.2.1]
  simp

example : ∃ K : ℕ → ℕ, CompatibleLukaRows (fun _ => 1) K ∧
    (0 : ℝ≥0) < 1 ∧ (∃ j : ℕ, 2 ≤ j ∧ (0 : ℝ≥0) < 1) ∧
    LargeEndpointPGF (fun _ => 1) 1 1 1 ∧
    Tendsto (fun n => n + 1 - K n) atTop atTop ∧
    Tendsto (fun n => (K n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  obtain ⟨S, _, hS, hdiv, hrate⟩ := constantSparseRows
  let K n := if n = 0 then 1 else n + 1 - S n
  have ha (n : ℕ) (hn : 1 ≤ n) : K n = n + 1 - S n := by simp [K, show n ≠ 0 by omega]
  have hK (n : ℕ) (hn : 1 ≤ n) : 1 ≤ K n ∧ K n ≤ n := by
    have := hS n hn
    rw [ha n hn]
    omega
  refine ⟨K, constantLeafRows K (by simp [K]) hK, by simp, ⟨2, le_rfl, by simp⟩,
    WalksTrees.constantWeightsLargeEndpoint, ?_, ?_⟩
  · apply hdiv.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [ha n hn]
    have := hS n hn
    omega
  · have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hrate
    rw [sub_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [ha n hn, Nat.cast_sub (show S n ≤ n + 1 from (hS n hn).2.trans (Nat.le_succ n)),
      Nat.cast_add, Nat.cast_one, sub_div, div_self (by positivity : (n : ℝ) + 1 ≠ 0)]

end BiconditionedTreesMaps
