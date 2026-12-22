module

public import BiconditionedTreesMaps.Defs.TreesCoding
public import BiconditionedTreesMaps.Defs.WalksIIRegimes
public import BGW.Skorokhod.VervaatMeasurable

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- Compatibility along a size sequence, including sequences confined to a lattice class.
Requiring a size-two row would force a positive unary weight. A sequence of compatible
sizes tending to infinity also represents the tail of an eventually compatible family. -/
def CompatibleLukaSizes (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) : Prop :=
  ∀ j, 1 ≤ K j ∧ K j ≤ n j ∧ 0 < lukaExcursionTotal θ (n j) (K j)

/-- The smallest positive offspring degree in the support. -/
noncomputable def lukaMinPositiveDegree (θ : ℕ → ℝ≥0) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ 0 < θ k}

/-- The interior leaf proportion `A(b) = 1 - (F(b) - F(0))/(b F'(b))`. -/
noncomputable def lukaLeafRate (θ : ℕ → ℝ≥0) (b : ℝ) : ℝ :=
  1 - (1 - (θ 0 : ℝ) / (weightPGF θ (b : ℂ)).re) / tiltMean θ b

/-- Boundary value of the increasing leaf proportion as the supremum of its interior range. -/
noncomputable def lukaLeafRateUpper (θ : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ⨆ b : {b : ℝ // InteriorTilt θ b}, ENNReal.ofReal (lukaLeafRate θ b.val)

/-- The nonleaf mass of the normalized boundary offspring distribution. -/
noncomputable def lukaNonleafMass (p : PMF ℕ) : ℝ :=
  1 - (p 0).toReal

/-- The boundary nonleaf proportion `d = 1 - A(ρ) = P(Z > 0)/m`. -/
noncomputable def lukaComplement (p : PMF ℕ) : ℝ :=
  lukaNonleafMass p / mean (stepIntegerMeasure p)

/-- Excess leaf count over the boundary proportion `A(ρ) = 1 - d`, with `d = P(Z > 0)/m`. -/
noncomputable def lukaLeafDeviation (p : PMF ℕ) (n K : ℕ) : ℝ :=
  (K : ℝ) - (1 - lukaNonleafMass p / mean (stepIntegerMeasure p)) * (n : ℝ)

/-- The excursion law on Skorokhod space at a positive spatial scale. -/
def LukaPathLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (s : ℕ → ℝ) (lim : ProbabilityMeasure (D 1 ℝ)) : Prop :=
  (∀ᶠ j in atTop, 0 < s j) ∧
  Tendsto (fun j => pmfProbability
    ((lukaExcursionLaw θ (n j) (K j) (h j).2.2).map
      (fun a => stepPath a.val.val.val (positiveRowScale (s j))))) atTop (𝓝 lim)

/-- Concentration of the excursion square sum divided by the row scale. -/
def LukaSquareLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (v : ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ᶠ j in atTop, 0 < v j) ∧
  RowConvergesInProbability (fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2)
    (fun j a => lukaSquares a.val.val.val / positiveRowScale (v j)) c

/-- Weak convergence of the excursion square sum divided by the row scale. -/
def LukaSquareLawLimit (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (v : ℕ → ℝ) (lim : ProbabilityMeasure ℝ) : Prop :=
  (∀ᶠ j in atTop, 0 < v j) ∧
  Tendsto (fun j => pmfProbability
    ((lukaExcursionLaw θ (n j) (K j) (h j).2.2).map
      (fun a => lukaSquares a.val.val.val / positiveRowScale (v j)))) atTop (𝓝 lim)

/-- The constant factor in the boundary excursion's squared scale. -/
noncomputable def lukaBoundaryVarianceFactor (p : PMF ℕ) : ℝ :=
  let m := mean (stepIntegerMeasure p)
  if FiniteSecondMoment p then 1 + (m ^ 2 - m) / variance (stepIntegerMeasure p)
  else 1

/-- The stable excursion from the duration-`1/m` bridge, traversed in unit time.
Stable self-similarity gives the unit-duration endpoint parameter and spatial factor. -/
noncomputable def lukaDurationExcursion (α m lam d : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (centeredStableBridgeLaw α (m ^ (1 / α) * lam / d)).map
    (fun f => mulPath (m ^ (-1 / α)) (vervaatD f))

/-- The variance of `Z - 1` given `Z > 0` for the boundary offspring law. -/
noncomputable def lukaNonleafVariance (p : PMF ℕ) : ℝ :=
  let m := mean (stepIntegerMeasure p)
  let d := lukaNonleafMass p
  (variance (stepIntegerMeasure p) + m ^ 2) / d - (m / d) ^ 2

/-- The square-sum constant for the negative boundary deviation. In finite variance
`2ℓ = E[Z(Z-1)] = σ² + m² - m`. -/
noncomputable def lukaNegativeConstant (p : PMF ℕ) (α : ℝ) : ℝ :=
  let m := mean (stepIntegerMeasure p)
  let d := lukaComplement p
  let a := 1 - lukaNonleafMass p / m
  let twoEll := variance (stepIntegerMeasure p) + m ^ 2 - m
  if FiniteSecondMoment p then twoEll / (twoEll * d - m * a)
  else (α - 1) / d

/-- The largest Łukasiewicz increment in a word. The maximum is used on nonempty rows. -/
def lukaMaximum (w : List ℤ) : ℤ := w.max?.getD 0

/-- A Łukasiewicz path padded with zeros on negative times, in the coordinates
`u = t + 1` that identify `[-1,1]` with `[0,2]`. -/
noncomputable def lukaExtendedPath (w : List ℤ) (s : ℝ) : D 2 ℝ :=
  realStepPath 2 w.length s (fun i => if i < w.length then 0 else (w[i - w.length]?.getD 0 : ℝ))

/-- The right-continuous condensation limit on the translated interval: zero
before time one, then the line from one to zero. -/
noncomputable def lukaCondensationPath : D 2 ℝ :=
  let jump := realStepPath 2 1 1 (fun i => if i = 0 then 1 else 0)
  let ramp : D 2 ℝ := ofContinuous ⟨fun u => max 0 ((u : ℝ) - 1), by fun_prop⟩
  ⟨fun u => jump u - ramp u, (isCadlag jump).sub (isCadlag ramp)⟩

private def binaryComb : ℕ → PlaneTree
  | 0 => .node []
  | j + 1 => .node [.node [], binaryComb j]

private theorem binaryComb_counts (j : ℕ) :
    (binaryComb j).size = 2 * j + 1 ∧ (binaryComb j).treeACount {0} = j + 1 := by
  induction j with
  | zero => simp [binaryComb, PlaneTree.size_node, PlaneTree.treeACount]
  | succ j ih =>
    have hcount := ih.2
    simp [PlaneTree.treeACount] at hcount
    simp [binaryComb, PlaneTree.size_node, PlaneTree.treeACount, ih.1, hcount]
    omega

example : ∃ n K : ℕ → ℕ, CompatibleLukaSizes (fun _ => 1) n K ∧ Tendsto n atTop atTop ∧
    0 < weightRadius (fun _ => 1) ∧ (0 : ℝ≥0) < 1 ∧ (∃ k : ℕ, 2 ≤ k ∧ (0 : ℝ≥0) < 1) ∧
    1 - 1 / (lukaMinPositiveDegree (fun _ => 1) : ℝ) < 1 / 2 ∧
    ENNReal.ofReal (1 / 2) < lukaLeafRateUpper (fun _ => 1) ∧
    Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 (1 / 2)) := by
  let n (j : ℕ) := 2 * j + 1
  let K (j : ℕ) := j + 1
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono (fun j => by dsimp [n]; omega) tendsto_id
  have hr : weightRadius (fun _ => 1) = 1 := by simpa using WalksTrees.constantWeightsLargeEndpoint.2.2.2.1
  refine ⟨n, K, ?_, hn, by simp [hr], by simp, ⟨2, le_rfl, by simp⟩, ?_, ?_, ?_⟩
  · intro j
    let tree : BiconditionedPlaneTree (n j) (K j) :=
      ⟨binaryComb j, (binaryComb_counts j).1, (binaryComb_counts j).2⟩
    refine ⟨by dsimp [K]; omega, by dsimp [K, n]; omega, ?_⟩
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨lukaTreeEquiv _ _ tree, Finset.mem_univ _, ?_⟩
    simp [lukaWordWeight]
  · have h : lukaMinPositiveDegree (fun _ => 1) = 1 := by
      let S : Set ℕ := {k | 0 < k ∧ (0 : ℝ≥0) < 1}
      have h1 : 1 ∈ S := by simp [S]
      exact le_antisymm (Nat.sInf_le h1) (Nat.sInf_mem ⟨1, h1⟩).1
    norm_num [h]
  · have hb : InteriorTilt (fun _ => 1) (3 / 4) := by
      refine ⟨by norm_num, ?_⟩
      rw [hr, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num
    let b : {b : ℝ // InteriorTilt (fun _ => 1) b} := ⟨3 / 4, hb⟩
    have hu : ENNReal.ofReal (lukaLeafRate (fun _ => 1) b.val) ≤ lukaLeafRateUpper (fun _ => 1) :=
      le_iSup (fun z : {z : ℝ // InteriorTilt (fun _ => 1) z} =>
        ENNReal.ofReal (lukaLeafRate (fun _ => 1) z.val)) b
    refine lt_of_lt_of_le ?_ hu
    change ENNReal.ofReal (1 / 2) < ENNReal.ofReal (lukaLeafRate (fun _ => 1) (3 / 4))
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    have hg : weightPGF (fun _ => 1) (3 / 4 : ℂ) = 4 := by
      change (∑' k : ℕ, (1 : ℂ) * (3 / 4 : ℂ) ^ k) = 4
      rw [show (∑' k : ℕ, (1 : ℂ) * (3 / 4 : ℂ) ^ k) =
        ∑' k : ℕ, (3 / 4 : ℂ) ^ k by simp]
      rw [tsum_geometric_of_norm_lt_one (by norm_num [norm_div] : ‖(3 / 4 : ℂ)‖ < 1)]
      norm_num
    have hm : tiltMean (fun _ => 1) (3 / 4) = 3 := by
      simp only [tiltMean, NNReal.coe_one, mul_one, one_mul]
      rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num), tsum_geometric_of_norm_lt_one (by norm_num)]
      norm_num
    norm_num [lukaLeafRate, hg, hm]
  · have ht : Tendsto (fun j => ((n j : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    have hl := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (ht.div_const 2)
    simp only [zero_div, add_zero] at hl
    apply hl.congr'
    filter_upwards with j
    dsimp [n, K]
    push_cast
    field_simp
    ring

end BiconditionedTreesMaps
