module

public import BiconditionedTreesMaps.Proofs.LukaPositiveTransfer

/-! Transporting the condensation statistics to excursion rows. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.WeightedBridge BGW.Probability.BridgeConvergence
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaPositive

private theorem row_transform {A : ℕ → Type} (p : ∀ j, PMF (A j))
    {f g : ∀ j, A j → ℝ} {a b c : ℝ} {t : ℕ → ℝ} {F : ℝ × ℝ × ℝ → ℝ}
    (hf : RowConvergesInProbability p f a) (hg : RowConvergesInProbability p g b)
    (ht : Tendsto t atTop (𝓝 c)) (hF : ContinuousAt F (a, b, c)) :
    RowConvergesInProbability p (fun j x => F (f j x, g j x, t j)) (F (a, b, c)) := by
  intro ε hε
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hF ε hε
  have htail := (hf (η / 2) (half_pos hη)).add (hg (η / 2) (half_pos hη))
  rw [add_zero] at htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Metric.tendsto_nhds.mp ht η hη] with j hj
  refine ((p j).toOuterMeasure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  have hx' := hx.1
  change ε < |F (f j x, g j x, t j) - F (a, b, c)| at hx'
  change η / 2 < |f j x - a| ∨ η / 2 < |g j x - b|
  by_contra! h
  have hfg : dist (f j x, g j x, t j) (a, b, c) < η := by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨h.1.trans_lt (half_lt_self hη), h.2.trans_lt (half_lt_self hη), hj⟩
  have hh : ε < dist (F (f j x, g j x, t j)) (F (a, b, c)) := by
    rw [Real.dist_eq]
    exact hx'
  exact hh.not_ge (hcont hfg).le

private theorem row_congr_eventually {A : ℕ → Type} (p : ∀ j, PMF (A j))
    {f g : ∀ j, A j → ℝ} {c : ℝ} (hf : RowConvergesInProbability p f c)
    (hfg : ∀ᶠ j in atTop, ∀ x, f j x = g j x) :
    RowConvergesInProbability p g c := by
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [hfg] with j hj
  simp only [hj]

/-- At the condensation scale, the leaves contribute a negligible deterministic square sum.
The maximum and its fraction of the excursion square sum inherit the
two nonnegative-bridge concentration limits. -/
theorem excursion_statistics_of_nonleaf {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K)
    (hs : ∀ j, 0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1))
    (hK : ∀ᶠ j in atTop, K j < n j) {s : ℕ → ℝ} (hsTop : Tendsto s atTop atTop)
    (hvan : Tendsto (fun j => (n j : ℝ) / s j ^ 2) atTop (𝓝 0))
    (hq : RowConvergesInProbability
      (fun j => law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (hs j))
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1)
    (hm : RowConvergesInProbability
      (fun j => law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (hs j))
      (fun j a => (bridgeMaximum a : ℝ) / positiveRowScale (s j - 1)) 1) :
    let p := fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2
    RowConvergesInProbability p
      (fun _ a => (lukaMaximum a.val.val.val : ℝ) ^ 2 / lukaSquares a.val.val.val) 1 ∧
    RowConvergesInProbability p
      (fun j a => (lukaMaximum a.val.val.val : ℝ) / positiveRowScale (s j)) 1 := by
  intro p
  let q (j : ℕ) := law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (hs j)
  have he : ∀ᶠ j in atTop, 0 < s j - 1 :=
    (hsTop.eventually_gt_atTop 1).mono fun _ hj => sub_pos.mpr hj
  have hss : ∀ᶠ j in atTop, 0 < s j := hsTop.eventually_gt_atTop 0
  have ht : Tendsto (fun j => (s j - 1) / s j) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsTop)
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hss] with j hj
    rw [sub_div, div_self hj.ne']
  have hm' := row_transform q hm hm ht (F := fun u => u.1 * u.2.2)
    (by fun_prop)
  have hm'' : RowConvergesInProbability q
      (fun j a => (bridgeMaximum a : ℝ) / positiveRowScale (s j)) 1 := by
    refine row_congr_eventually q (by simpa only [one_mul] using hm') ?_
    filter_upwards [he, hss] with j hj hj' a
    simp only [positiveRowScale, hj, hj', ↓reduceIte]
    exact div_mul_div_cancel₀ hj.ne'
  have hsmall : Tendsto (fun j => (K j : ℝ) / s j ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvan
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun j => ?_)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (h j).2.1) (sq_nonneg _)
  let F (u : ℝ × ℝ × ℝ) := u.2.1 * u.1 ^ 2 / (u.1 ^ 2 + u.2.2 * u.2.1)
  have hF : ContinuousAt F (1, 1, 0) := by
    unfold F
    exact (by fun_prop : ContinuousAt (fun u : ℝ × ℝ × ℝ => u.2.1 * u.1 ^ 2) (1, 1, 0)).div
      (by fun_prop) (by norm_num)
  have hq' := row_transform q hm'' hq hsmall hF
  have hq'' : RowConvergesInProbability q (fun j a =>
      (bridgeMaximum a : ℝ) ^ 2 / ((K j : ℝ) + bridgeSquares a)) 1 := by
    refine row_congr_eventually q (by simpa [F] using hq') ?_
    filter_upwards [hss] with j hj a
    let M : ℝ := bridgeMaximum a
    let Q := bridgeSquares a
    have hQ : 0 ≤ Q := by
      dsimp only [Q]
      rw [CondensationPath.bridgeSquares_eq_max_sq_add_residual]
      exact add_nonneg (sq_nonneg _) (CondensationPath.residualBridgeSquares_nonneg a)
    have hsum : 0 < (K j : ℝ) + Q := add_pos_of_pos_of_nonneg
      (Nat.cast_pos.mpr (h j).1) hQ
    change F (M / positiveRowScale (s j), M ^ 2 / positiveRowScale Q,
      (K j : ℝ) / s j ^ 2) = M ^ 2 / ((K j : ℝ) + Q)
    by_cases hM : M = 0
    · simp [F, hM]
    · have hQ' : 0 < Q := by
        dsimp only [Q]
        rw [CondensationPath.bridgeSquares_eq_max_sq_add_residual]
        exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hM)
          (CondensationPath.residualBridgeSquares_nonneg a)
      simp only [F, positiveRowScale, hj, hQ', ↓reduceIte]
      field_simp [hj.ne', hQ'.ne', hM, hsum.ne']
      ring
  have hrow (f : ℕ → ℤ × ℝ → ℝ) {c : ℝ}
      (hf : RowConvergesInProbability q
        (fun j a => f j ((bridgeMaximum a : ℤ), (K j : ℝ) + bridgeSquares a)) c) :
      RowConvergesInProbability p
        (fun j a => f j (lukaMaximum a.val.val.val, lukaSquares a.val.val.val)) c := by
    intro ε hε
    refine (hf ε hε).congr' ?_
    filter_upwards [hK] with j hj
    let E := {z : ℤ × ℝ | ε < |f j z - c|}
    have hh := congrArg (fun (u : PMF (ℤ × ℝ)) => u.toOuterMeasure E)
      (map_maximum_squares_of_excursion θ (n j) (K j) (h j).1 hj (h j).2.2 (hs j))
    simpa only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq, E, p, q] using hh.symm
  exact ⟨hrow (fun _ x => (x.1 : ℝ) ^ 2 / x.2) (by simpa using hq''),
    hrow (fun j x => (x.1 : ℝ) / positiveRowScale (s j)) (by simpa using hm'')⟩

end BiconditionedTreesMaps.LukaPositive
