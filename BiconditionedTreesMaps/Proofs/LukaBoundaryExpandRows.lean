module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryCompressedRows
import BGW.MetricMeasure.WeakPerturbation

/-! Transporting weak convergence through the affine expansion of bridge increments. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

open LukaBoundaryCompress LukaSmall

/-- Weak limits of maps of countable rows survive uniformly vanishing perturbations. -/
theorem tendsto_pmf_map_of_uniform_dist {A : ℕ → Type} [∀ j, Countable (A j)]
    {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : ∀ j, PMF (A j)) {F G : ∀ j, A j → E} {Q : ProbabilityMeasure E}
    (hG : Tendsto (fun j => pmfProbability ((p j).map (G j))) atTop (𝓝 Q))
    (herror : ∀ ε > 0, ∀ᶠ j in atTop, ∀ a, dist (F j a) (G j a) ≤ ε) :
    Tendsto (fun j => pmfProbability ((p j).map (F j))) atTop (𝓝 Q) := by
  let lukaBoundaryDiscrete (j : ℕ) : MeasurableSpace (A j) := ⊤
  let lukaBoundarySingleton (j : ℕ) : MeasurableSingletonClass (A j) := ⟨fun _ => trivial⟩
  let μ (j : ℕ) := pmfProbability (p j)
  have heq (H : ∀ j, A j → E) (j : ℕ) :
      (μ j).map (H j) = pmfProbability ((p j).map (H j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact PMF.toMeasure_map _ _ (measurable_of_countable _)
  have hlim := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability μ
    (F := F) (G := G) (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _)
    (fun ε hε => tendsto_const_nhds.congr' (by
      filter_upwards [herror ε hε] with j hj
      rw [show {a | ε < dist (F j a) (G j a)} = ∅ by
        ext a
        exact iff_false_intro (not_lt.mpr (hj a))]
      simp)) (by simpa only [heq] using hG)
  simpa only [heq] using hlim

/-- The expanded bridge has the same centered path limit when its scale is
multiplied by the lattice span. -/
theorem tendsto_path_after_lattice_expansion {w : ℕ → ℝ≥0} {n y : ℕ → ℕ}
    {i d : ℕ} (hd : 0 < d) (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j)
    (h : ∀ j, 0 < normalizer w (n j) (i * n j + d * y j))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) {Q : ProbabilityMeasure (D 1 ℝ)}
    (hlim : Tendsto (fun j => pmfProbability
      ((law (compressWeights w i d) (n j) (y j)
        (normalizer_eq_compressWeights hd hs ▸ h j)).map
        (fun a => movingWalkPath (y j) (positiveRowScale (R j)) (n j) (extendIncrements a.val))))
      atTop (𝓝 Q)) :
    Tendsto (fun j => pmfProbability ((law w (n j) (i * n j + d * y j) (h j)).map
      (fun a => movingWalkPath (i * n j + d * y j) ((d : ℝ) * positiveRowScale (R j)) (n j)
        (extendIncrements a.val)))) atTop (𝓝 Q) := by
  let P (j : ℕ) := law (compressWeights w i d) (n j) (y j)
    (normalizer_eq_compressWeights hd hs ▸ h j)
  let F (j : ℕ) (a : Bridge (n j) (y j)) :=
    movingWalkPath (i * n j + d * y j) ((d : ℝ) * positiveRowScale (R j)) (n j)
      (extendIncrements (expandBridge a i d).val)
  let G (j : ℕ) (a : Bridge (n j) (y j)) :=
    movingWalkPath (y j) (positiveRowScale (R j)) (n j) (extendIncrements a.val)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he : Tendsto (fun j => (i : ℝ) / ((d : ℝ) * R j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hR.const_mul_atTop hdR)
  have hFG : Tendsto (fun j => pmfProbability ((P j).map (F j))) atTop (𝓝 Q) :=
    tendsto_pmf_map_of_uniform_dist P (G := G) hlim (fun ε hε => by
      filter_upwards [he.eventually (gt_mem_nhds hε), hR.eventually_gt_atTop 0]
        with j hj hpos a
      have hh := dist_le_iSup_dist (F j a) (G j a)
      refine hh.trans (ciSup_le fun t => ?_)
      dsimp only [F, G]
      simp only [positiveRowScale, ite_eq_left hpos]
      rw [movingWalkPath_expandBridge a i d _ hpos.ne' hdR.ne', Real.dist_eq, add_sub_cancel_left,
        abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg i), abs_of_pos (mul_pos hdR hpos)]
      apply le_trans _ hj.le
      gcongr
      change (i : ℝ) * |(⌊(n j : ℝ) * (t : ℝ)⌋₊ : ℝ) - (n j : ℝ) * (t : ℝ)| ≤ i
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg (n j)) t.2.1)) (Nat.cast_nonneg i))
  apply hFG.congr
  intro j
  rw [← map_law_expandBridge hd hs (h j), PMF.map_comp]
  rfl

/-- The nonleaf moving path recovers the limit of its compressed path. -/
theorem tendsto_nonleaf_path_of_compressed {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    {i d : ℕ} (hd : 0 < d)
    (hs : ∀ k, 0 < nonnegativeLukaWeights θ k → ∃ j, k = i + d * j)
    {y : ℕ → ℕ} (hy : ∀ j, K j - 1 = i * (n j - K j) + d * y j)
    (hypos : ∀ j, 0 < normalizer (compressWeights (nonnegativeLukaWeights θ) i d) (n j - K j) (y j))
    (p : ∀ j, 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) {Q : ProbabilityMeasure (D 1 ℝ)}
    (hlim : Tendsto (fun j => pmfProbability
      ((law (compressWeights (nonnegativeLukaWeights θ) i d) (n j - K j) (y j) (hypos j)).map
        (fun a => movingWalkPath (y j) (positiveRowScale (R j)) (n j - K j) (extendIncrements a.val))))
      atTop (𝓝 Q)) :
    Tendsto (fun j => pmfProbability
      ((law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (p j)).map
        (fun a => movingWalkPath (K j - 1) ((d : ℝ) * positiveRowScale (R j)) (n j - K j)
          (extendIncrements a.val)))) atTop (𝓝 Q) := by
  have hp (j : ℕ) : 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j)
      (i * (n j - K j) + d * y j) := hy j ▸ p j
  refine (tendsto_path_after_lattice_expansion hd hs hp R hR hlim).congr fun j => ?_
  have he {x x' : ℕ} (hxx' : x = x')
      (hx : 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) x)
      (hx' : 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) x') :
      pmfProbability ((law (nonnegativeLukaWeights θ) (n j - K j) x hx).map
        (fun a => movingWalkPath x ((d : ℝ) * positiveRowScale (R j)) (n j - K j)
          (extendIncrements a.val))) =
      pmfProbability ((law (nonnegativeLukaWeights θ) (n j - K j) x' hx').map
        (fun a => movingWalkPath x' ((d : ℝ) * positiveRowScale (R j)) (n j - K j)
          (extendIncrements a.val))) := by
    subst x'
    rfl
  exact he (hy j).symm (hp j) (p j)

end BiconditionedTreesMaps.LukaBoundary
