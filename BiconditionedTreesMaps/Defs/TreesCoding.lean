module

public import BiconditionedTreesMaps.Defs.WalksCore
public import BGW.Probability.WeightedBridge.Positions
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import BGW.Skorokhod.VervaatStep
public import BGW.Tree.CycleLemma
public import BGW.Tree.Finite
public import BGW.Tree.MarkedCount

/-! Finite biconditioned Łukasiewicz laws and their path coordinates. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability BGW.Skorokhod
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- A Łukasiewicz bridge word of length `n` with `K` negative steps. On bridge words
the marked outdegree zero occurs exactly at increments equal to `-1`. -/
def LukaBridge (n K : ℕ) :=
  {w : bridgeWords n // wordACount {0} w.val = K}

/-- A biconditioned Łukasiewicz excursion, with nonnegative proper prefixes. -/
def LukaExcursion (n K : ℕ) :=
  {w : LukaBridge n K // IsTreeExcursion w.val.val}

noncomputable instance walksTreesLukaBridgeFintype (n K : ℕ) : Fintype (LukaBridge n K) :=
  Fintype.ofInjective
    (fun w : LukaBridge n K => (PlaneTree.shiftEquiv n).symm w.val)
    (fun _ _ h => Subtype.ext ((PlaneTree.shiftEquiv n).symm.injective h))

noncomputable instance walksTreesLukaExcursionFintype (n K : ℕ) :
    Fintype (LukaExcursion n K) :=
  Fintype.ofInjective (fun w : LukaExcursion n K => w.val) Subtype.val_injective

/-- The finite class of plane trees with `n` vertices and `K` leaves. -/
def BiconditionedPlaneTree (n K : ℕ) :=
  {t : PlaneTree // t.size = n ∧ t.treeACount {0} = K}

/-- The depth-first coding restricts to an equivalence with the biconditioned excursions. -/
noncomputable def lukaTreeEquiv (n K : ℕ) : BiconditionedPlaneTree n K ≃ LukaExcursion n K :=
  Equiv.ofBijective
    (fun t =>
      ⟨⟨⟨t.val.increments, by simpa [t.property.1] using t.val.increments_mem_bridgeWords⟩,
          (PlaneTree.wordACount_increments {0} t.val).trans t.property.2⟩,
        t.val.isTreeExcursion_increments⟩)
    (by
      constructor
      · intro t u heq
        apply Subtype.ext
        exact PlaneTree.increments_injective
          (congrArg (fun w : LukaExcursion n K => w.val.val.val) heq)
      · intro w
        obtain ⟨t, ht, _⟩ :=
          (PlaneTree.isTreeExcursion_iff_existsUnique w.val.val.val).mp w.property
        refine ⟨⟨t, ?_, ?_⟩, ?_⟩
        · rw [← PlaneTree.length_increments, ht]
          exact w.val.val.property.1
        · rw [← PlaneTree.wordACount_increments, ht]
          exact w.val.property
        · exact Subtype.ext (Subtype.ext (Subtype.ext ht)))

/-- The product of vertex-degree weights encoded by a word. -/
def lukaWordWeight (θ : ℕ → ℝ≥0) (w : List ℤ) : ℝ≥0 :=
  (w.map fun z => θ (z + 1).toNat).prod

namespace WalksTrees

/-- The weight of an encoded tree is the product over its depth-first degree word. -/
theorem lukaWordWeight_increments (θ : ℕ → ℝ≥0) (t : PlaneTree) :
    lukaWordWeight θ t.increments = (t.degrees.map θ).prod := by
  simp [lukaWordWeight, PlaneTree.increments, List.map_map, Function.comp_def]

end WalksTrees

/-- The unnormalized total of the biconditioned bridge weights. -/
noncomputable def lukaBridgeTotal (θ : ℕ → ℝ≥0) (n K : ℕ) : ℝ≥0 :=
  ∑ w : LukaBridge n K, lukaWordWeight θ w.val.val

/-- The unnormalized total of the biconditioned excursion weights. -/
noncomputable def lukaExcursionTotal (θ : ℕ → ℝ≥0) (n K : ℕ) : ℝ≥0 :=
  ∑ w : LukaExcursion n K, lukaWordWeight θ w.val.val.val

/-- The bridge law on words with fixed length, endpoint, and leaf count. -/
noncomputable def lukaBridgeLaw (θ : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < lukaBridgeTotal θ n K) : PMF (LukaBridge n K) :=
  weightedFinitePMFNNReal (fun w => lukaWordWeight θ w.val.val) h

/-- The biconditioned Łukasiewicz law, weighted by the product of the vertex-degree weights. -/
noncomputable def lukaExcursionLaw (θ : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < lukaExcursionTotal θ n K) : PMF (LukaExcursion n K) :=
  weightedFinitePMFNNReal (fun w => lukaWordWeight θ w.val.val.val) h

/-- The biconditioned plane-tree law, transported from the degree-product weights
on its unique Łukasiewicz codes. -/
noncomputable def biconditionedTreeLaw (θ : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < lukaExcursionTotal θ n K) : PMF (BiconditionedPlaneTree n K) :=
  (lukaExcursionLaw θ n K h).map (lukaTreeEquiv n K).symm

namespace WalksTrees

/-- Under depth-first coding the weighted plane-tree law is the excursion law on words. -/
theorem map_biconditionedTreeLaw (θ : ℕ → ℝ≥0) (n K : ℕ)
    (h : 0 < lukaExcursionTotal θ n K) :
    (biconditionedTreeLaw θ n K h).map (lukaTreeEquiv n K) = lukaExcursionLaw θ n K h := by
  rw [biconditionedTreeLaw, PMF.map_comp]
  have hid : (lukaTreeEquiv n K) ∘ (lukaTreeEquiv n K).symm = id :=
    funext (lukaTreeEquiv n K).apply_symm_apply
  rw [hid, PMF.map_id]

end WalksTrees

/-- The walk and cumulative leaf count, obtained by summing the word and its leaf indicators. -/
noncomputable def lukaCoordinates {n : ℕ} (w : List ℤ) : Fin (n + 1) → ℤ × ℕ :=
  fun k => ((w.take k.val).sum, wordACount {0} (w.take k.val))

/-- Rotate the walk increments and their leaf marks at the first minimizing index.
The leaf marks are recovered from the rotated increment word. -/
noncomputable def lukaVervaatCoordinates {n : ℕ} (w : List ℤ) : Fin (n + 1) → ℤ × ℕ :=
  lukaCoordinates (w.rotate (vervaatIndex w))

/-- The weights on a nonnegative increment after separating the negative steps. -/
def nonnegativeLukaWeights (θ : ℕ → ℝ≥0) : ℕ → ℝ≥0 :=
  fun k => θ (k + 1)

/-- The mask weights give equal weight to either binary digit. -/
def binaryMaskWeights (k : ℕ) : ℝ≥0 :=
  if k ≤ 1 then 1 else 0

/-- Reassemble the walk coordinates from the nonnegative bridge and the leaf mask.
On the binary support, `k - Lₖ` is the number of unmasked coordinates up to time `k`. -/
def separatedLukaPositions {n K : ℕ} (s : WeightedBridge.Bridge (n - K) (K - 1))
    (l : WeightedBridge.Bridge n K) : Fin (n + 1) → ℤ :=
  fun k =>
    let leaves := WeightedBridge.position l k
    let positivePrefix := ∑ i : Fin (n - K) with i.val < k.val - leaves, s.val i
    (positivePrefix : ℤ) - (leaves : ℤ)

/-- The sum of the squared Łukasiewicz increments, including the negative unit steps. -/
noncomputable def lukaSquares (w : List ℤ) : ℝ :=
  (w.map fun z => (z : ℝ) ^ 2).sum

/-- The standard Brownian excursion on Skorokhod space, obtained by rotating a standard
Brownian bridge at its minimum. -/
noncomputable def standardExcursionD : ProbabilityMeasure (D 1 ℝ) :=
  BGW.ContinuumTrees.StandardBrownianExcursion.law.map ofContinuous

/-- Compatible rows of size `n+1` with the specified leaf count. The successor
indexing includes every positive tree size. -/
def CompatibleLukaRows (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ K n ∧ K n ≤ n + 1 ∧ 0 < lukaExcursionTotal θ (n + 1) (K n)

/-- Weak convergence of the rescaled Łukasiewicz paths and convergence in probability
of their rescaled square sums. The argument `v` is the squared path scale. -/
def BrownianLukaLimits (θ : ℕ → ℝ≥0) (K : ℕ → ℕ) (h : CompatibleLukaRows θ K)
    (v : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < v n) ∧
  Tendsto (fun n => pmfProbability
    ((lukaExcursionLaw θ (n + 1) (K n) (h n).2.2).map
      (fun a => stepPath a.val.val.val (Real.sqrt (positiveRowScale (v n))))))
    atTop (𝓝 standardExcursionD) ∧
  RowConvergesInProbability (fun n => lukaExcursionLaw θ (n + 1) (K n) (h n).2.2)
    (fun n a => lukaSquares a.val.val.val / positiveRowScale (v n)) 1

end BiconditionedTreesMaps
