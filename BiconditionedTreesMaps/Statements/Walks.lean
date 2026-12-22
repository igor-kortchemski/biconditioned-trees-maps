module

public import BiconditionedTreesMaps.Defs.WalksCore
import Mathlib.Order.Interval.Finset.Fin

/-! Draft statements for local limits and weighted walk bridges. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability
open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod BGW.StableTrees.Attraction
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- Theorem 1.1 (i), `thm:LTT_bulk`. In the bulk mean range, the matched exponential
tilt gives a uniform Gaussian approximation at the row standard-deviation scale. -/
theorem theorem_1_1_i (p : PMF ℕ) (x : ℕ → ℕ) (γ : ℝ)
    (_hspan : HasSpan (stepIntegerMeasure p) 1)
    (_hlower : (leastPositiveDegree (stepWeights p) : ℝ) < γ)
    (_hupper : ENNReal.ofReal γ < upperTiltMean (stepWeights p))
    (_hx : Tendsto (endpointRate x) atTop (𝓝 γ)) :
    ∃ b : ℕ → ℝ, MatchesEndpoint (stepWeights p) x b ∧
      WalkGaussianLLT p x b
        (fun n => Real.sqrt ((n : ℝ) * tiltedVariance (stepWeights p) (b n))) :=
  theorem_1_1_i_proof p x γ _hspan _hlower _hupper _hx

/-- Theorem 1.1 (ii), `thm:LTT_small_endpoint`. For diverging sublinear endpoints and
positive atoms at zero and one, the matched-tilt local limit has variance scale `xₙ`. -/
theorem theorem_1_1_ii (p : PMF ℕ) (x : ℕ → ℕ)
    (_h0 : 0 < p 0) (_h1 : 0 < p 1)
    (_hx : Tendsto x atTop atTop) (_hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    ∃ b : ℕ → ℝ, MatchesEndpoint (stepWeights p) x b ∧
      WalkGaussianLLT p x b (fun n => Real.sqrt (x n)) :=
  theorem_1_1_ii_proof p x _h0 _h1 _hx _hrate

/-- Theorem 1.1 (iii), `thm:LTT_large_endpoint`. For superlinear endpoints and the
algebraic disk asymptotic, the matched-tilt Gaussian variance scale is `xₙ²/(αn)`. -/
theorem theorem_1_1_iii (p : PMF ℕ) (x : ℕ → ℕ) (ρ c α : ℝ)
    (_hspan : HasSpan (stepIntegerMeasure p) 1)
    (_hG : LargeEndpointPGF (stepWeights p) ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop) :
    ∃ b : ℕ → ℝ, MatchesEndpoint (stepWeights p) x b ∧
      WalkGaussianLLT p x b (fun n => Real.sqrt ((x n : ℝ) ^ 2 / (α * n))) :=
  theorem_1_1_iii_proof p x ρ c α _hspan _hG _hx

/-- Theorem 2.4, `thm:lls1`. Sublinear negative deviations larger than the stable norming
satisfy the uniform Gaussian local limit with variance scale `(α−1)|λₙ|/εₙ`. -/
theorem theorem_2_4 (p : PMF ℕ) (x : ℕ → ℕ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hspan : HasSpan (stepIntegerMeasure p) 1) (_hstable : StableStep p α L)
    (_hr : StableNorming p α L r)
    (_hlarge : Tendsto (fun n => endpointDeviation p x n / r n) atTop atBot)
    (_hsub : Tendsto (fun n => (endpointDeviation p x n) / (max n 1 : ℕ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, MatchesBoundary (stepWeights p) 1 x ε ∧
      WalkGaussianLLT p x (fun n => 1 - ε n)
        (fun n => Real.sqrt ((α - 1) * |endpointDeviation p x n| / ε n)) :=
  theorem_2_4_proof p x α L r _hspan _hstable _hr _hlarge _hsub

/-- Lemma 3.1 (i), `lem:tilting`. A positive exponential tilt preserves the weighted
bridge law on increments at fixed length and endpoint. -/
theorem lemma_3_1_i (w : ℕ → ℝ≥0) (n x : ℕ) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (h : 0 < WeightedBridge.normalizer w n x) :
    WeightedBridge.law (WeightedBridge.tilt w a b) n x
        ((WeightedBridge.normalizer_tilt_pos_iff w ha hb n x).2 h) =
      WeightedBridge.law w n x h := lemma_3_1_i_proof w n x ha hb h

/-- Lemma 3.1 (ii), `lem:tilting`. At a positive tilt up to the radius, a finite first
derivative lets us normalize the weights by `G(b)` and the resulting mean is `Ψ(b)`. -/
theorem lemma_3_1_ii (w : ℕ → ℝ≥0) (b : ℝ≥0)
    (_hb : 0 < b) (_hρ : (b : ℝ≥0∞) ≤ weightRadius w)
    (_hsupp : ∃ k : ℕ, 0 < w k)
    (_hfirst : Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * (b : ℝ) ^ k)) :
    ∃ p : PMF ℕ,
      (∀ k : ℕ, (p k).toReal = (w k : ℝ) * (b : ℝ) ^ k / (weightPGF w (b : ℂ)).re) ∧
      stepMean p = tiltMean w b := lemma_3_1_ii_proof w b _hb _hρ _hsupp _hfirst

/-- Theorem 3.2 (ii), `thm:CVmarches`, `thm:gencrit0_marches`. For diverging
sublinear endpoints and two positive initial weights, the centered bridge divided
by `√xₙ` converges to a standard Brownian bridge and its square sum divided by `xₙ`
converges in probability to one. -/
theorem theorem_3_2_ii (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (_hρ : 0 < weightRadius w) (_h0 : 0 < w 0) (_h1 : 0 < w 1)
    (_hx : Tendsto x atTop atTop) (_hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    BridgePathLimit w x h (fun n => Real.sqrt (x n)) (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => x n) 1 :=
  theorem_3_2_ii_proof w x h _hρ _h0 _h1 _hx _hrate

/-- Theorem 3.2 (iii), `thm:CVmarches`, `thm:nongenneg_marches`. For superlinear
endpoints and the algebraic disk asymptotic, the centered bridge converges at square
scale `xₙ²/(αn)` to a standard Brownian bridge and its square sum at that scale
concentrates at `α+1`. -/
theorem theorem_3_2_iii (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ c α : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hG : LargeEndpointPGF w ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop) :
    BridgePathLimit w x h (fun n => Real.sqrt ((x n : ℝ) ^ 2 / (α * n)))
      (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => (x n : ℝ) ^ 2 / (α * n)) (α + 1) :=
  theorem_3_2_iii_proof w x ρ c α h _hspan _hG _hx

/-- Theorem 3.3 (i), `thm:stable_marches`, `thm:stable_marches_drift`. A finite
normalized endpoint displacement gives the corresponding centered stable bridge.
The normalized square sum converges in law to the Gaussian-case constant or the
sum of squared jumps of the stable bridge. -/
theorem theorem_3_3_i (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop (𝓝 lam)) :
    BridgePathLimit w x h r (centeredStableBridgeLaw α lam) ∧
      if α = 2 then
        BridgeSquareLawLimit w x h (fun n => r n ^ 2)
          (pmfProbability (PMF.pure (2 + 2 * boundarySquareCorrection bd.law)))
      else
        (∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw α lam : Measure (D 1 ℝ)),
          Summable (fun t : unitInterval => pathJump f t ^ 2)) ∧
        BridgeSquareLawLimit w x h (fun n => r n ^ 2)
          ((centeredStableBridgeLaw α lam).map jumpSquareSum) :=
  theorem_3_3_i_proof w x ρ bd α L r lam h _hspan _hst _hr _hdev

/-- Theorem 3.3 (ii), `thm:stable_marches`, `thm:stable_marches_gaussien`. A sublinear
negative endpoint displacement exceeding the stable norming gives a Brownian bridge
at square scale `(α−1)|λₙ|/εₙ` and square-sum concentration at the boundary constant
when scaled by `εₙ/|λₙ|`. -/
theorem theorem_3_3_ii (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hlarge : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atBot)
    (_hsub : Tendsto (fun n => (endpointDeviation bd.law x n) / (max n 1 : ℕ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, MatchesBoundary w ρ x ε ∧
      BridgePathLimit w x h
        (fun n => Real.sqrt ((α - 1) * |endpointDeviation bd.law x n| / ε n))
        (BGW.ContinuumTrees.BrownianD.bridgeD 1) ∧
      BridgeSquareLimit w x h (fun n => |endpointDeviation bd.law x n| / ε n)
        (α - 1 + boundarySquareCorrection bd.law) :=
  theorem_3_3_ii_proof w x ρ bd α L r h _hspan _hst _hr _hlarge _hsub

/-- Proposition A.1, `prop:ctegeneric`. In the bulk mean range, the square sum per
step converges in probability to the raw second moment at the limiting tilt. -/
theorem proposition_A_1 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (γ : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hlower : (leastPositiveDegree w : ℝ) < γ)
    (_hupper : ENNReal.ofReal γ < upperTiltMean w)
    (_hx : Tendsto (endpointRate x) atTop (𝓝 γ)) :
    ∃ b : ℝ, InteriorTilt w b ∧ tiltMean w b = γ ∧
      BridgeSquareLimit w x h (fun n => n) (tiltedRawSecond w b) :=
  proposition_A_1_proof w x γ h _hspan _hlower _hupper _hx

/-- Proposition A.2, `prop:ctegencritfewvertices`. With a diverging sublinear endpoint
and positive weights at zero and one, the square sum divided by the endpoint
converges in probability to one. -/
theorem proposition_A_2 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (_hρ : 0 < weightRadius w) (_h0 : 0 < w 0) (_h1 : 0 < w 1)
    (_hx : Tendsto x atTop atTop) (_hrate : Tendsto (endpointRate x) atTop (𝓝 0)) :
    BridgeSquareLimit w x h (fun n => x n) 1 :=
  proposition_A_2_proof w x h _hρ _h0 _h1 _hx _hrate

/-- Proposition A.3, `prop:ctenongenericnegativeindex`. For superlinear endpoints
under the disk hypothesis of Theorem 3.2 (iii), the square sum times `n/xₙ²`
converges in probability to `(α+1)/α`. -/
theorem proposition_A_3 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ c α : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hG : LargeEndpointPGF w ρ c α)
    (_hx : Tendsto (endpointRate x) atTop atTop) :
    BridgeSquareLimit w x h (fun n => (x n : ℝ) ^ 2 / n) ((α + 1) / α) :=
  proposition_A_3_proof w x ρ c α h _hspan _hG _hx

/-- Proposition A.4, `prop:cte_nongenstable_lambda_moins_infini`. In the sublinear
large-negative-deviation regime, the square sum times `εₙ/|λₙ|` concentrates at
`α−1` plus the finite-variance correction. -/
theorem proposition_A_4 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law α L)
    (_hr : StableNorming bd.law α L r)
    (_hlarge : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop atBot)
    (_hsub : Tendsto (fun n => (endpointDeviation bd.law x n) / (max n 1 : ℕ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, MatchesBoundary w ρ x ε ∧
      BridgeSquareLimit w x h (fun n => |endpointDeviation bd.law x n| / ε n)
        (α - 1 + boundarySquareCorrection bd.law) :=
  proposition_A_4_proof w x ρ bd α L r h _hspan _hst _hr _hlarge _hsub

/-- Proposition A.5, `prop:ctealpha2`. At Gaussian stable index and finite normalized
displacement, the square sum divided by `rₙ²` converges in probability to two plus
twice the finite-variance correction. -/
theorem proposition_A_5 (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ) (h : CompatibleBridges w x)
    (_hspan : WeightSpanOne w) (_hst : BoundaryStableStep bd.law 2 L)
    (_hr : StableNorming bd.law 2 L r)
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / r n) atTop (𝓝 lam)) :
    BridgeSquareLimit w x h (fun n => r n ^ 2) (2 + 2 * boundarySquareCorrection bd.law) :=
  proposition_A_5_proof w x ρ bd L r lam h _hspan _hst _hr _hdev

private def smallEndpointWeights (k : ℕ) : ℝ≥0 := if k ≤ 1 then 1 else 0

private theorem smallEndpointWeightRadius : weightRadius smallEndpointWeights = ∞ := by
  apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  rw [FormalMultilinearSeries.ofScalars_eq_zero]
  simp [smallEndpointWeights, show ¬k ≤ 1 by omega]

private theorem smallEndpointCompatible (x : ℕ → ℕ) (hx : ∀ n, x n ≤ n) :
    CompatibleBridges smallEndpointWeights x := by
  intro n
  let a : WeightedBridge.Bridge n (x n) := ⟨fun i => if i.val < x n then 1 else 0, by
    rcases (hx n).lt_or_eq with hlt | heq
    · rw [Finset.sum_boole]
      have hf : (Finset.univ.filter (fun i : Fin n => i.val < x n)) =
          Finset.Iio (⟨x n, hlt⟩ : Fin n) := by
        ext i
        simp [Fin.lt_def]
      simp [hf]
    · simp [heq]⟩
  have ha : WeightedBridge.weight smallEndpointWeights a = 1 := by
    unfold WeightedBridge.weight
    apply Finset.prod_eq_one
    intro i _
    change smallEndpointWeights (if i.val < x n then 1 else 0) = 1
    split <;> simp [smallEndpointWeights]
  refine Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩
  simp [ha]

example : ∃ x : ℕ → ℕ, CompatibleBridges smallEndpointWeights x ∧
    0 < weightRadius smallEndpointWeights ∧
    0 < smallEndpointWeights 0 ∧ 0 < smallEndpointWeights 1 ∧
    Tendsto x atTop atTop ∧ Tendsto (endpointRate x) atTop (𝓝 0) := by
  obtain ⟨x, hx, hdiv, h0⟩ := WalksTrees.smallEndpointSequence
  refine ⟨x, smallEndpointCompatible x hx, ?_, ?_, ?_, hdiv, h0⟩
  · simp [smallEndpointWeightRadius]
  · simp [smallEndpointWeights]
  · simp [smallEndpointWeights]

example : ∃ (w : ℕ → ℝ≥0) (a b : ℝ≥0),
    0 < a ∧ 0 < b ∧ 0 < WeightedBridge.normalizer w 2 1 := by
  let s : WeightedBridge.Bridge 2 1 := ⟨fun i => if i = 0 then 1 else 0, by decide⟩
  refine ⟨fun _ => 1, 2, 3, by norm_num, by norm_num, ?_⟩
  refine Finset.sum_pos' (fun _ _ => by positivity) ⟨s, Finset.mem_univ _, ?_⟩
  simp [WeightedBridge.weight]

example : ∃ (w : ℕ → ℝ≥0) (b : ℝ≥0), 0 < b ∧ (b : ℝ≥0∞) ≤ weightRadius w ∧
    (∃ k : ℕ, 0 < w k) ∧ Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * (b : ℝ) ^ k) := by
  refine ⟨smallEndpointWeights, 1, by simp, ?_, ⟨0, by simp [smallEndpointWeights]⟩, ?_⟩
  · simp [smallEndpointWeightRadius]
  · apply summable_of_ne_finset_zero (s := Finset.range 2)
    intro k hk
    simp [smallEndpointWeights, show ¬ k ≤ 1 by simpa using hk]

example : ∃ (p : PMF ℕ) (x : ℕ → ℕ), 0 < p 0 ∧ 0 < p 1 ∧
    Tendsto x atTop atTop ∧ Tendsto (endpointRate x) atTop (𝓝 0) := by
  let m := PMF.ofFintype (fun _ : Fin 2 => (1 / 2 : ℝ≥0∞))
    (by norm_num [Fin.sum_univ_succ, ENNReal.mul_inv_cancel])
  let p := m.map Fin.val
  obtain ⟨x, _, hdiv, h0⟩ := WalksTrees.smallEndpointSequence
  have hatom (k : Fin 2) : 0 < p k.val := by
    apply pos_iff_ne_zero.mpr
    apply (PMF.mem_support_iff _ _).mp
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨k, by norm_num [m, PMF.mem_support_iff, PMF.ofFintype_apply], rfl⟩
  exact ⟨p, x, hatom 0, hatom 1, hdiv, h0⟩

private theorem adjacentWeightSpan {w : ℕ → ℝ≥0}
    (h0 : 0 < w 0) (h1 : 0 < w 1) : WeightSpanOne w := by
  intro d a hd
  exact_mod_cast (show (d : ℤ) ∣ 1 by
    simpa using dvd_sub (hd 1 h1) (hd 0 h0))

example : ∃ (x : ℕ → ℕ), CompatibleBridges (fun _ => 1) x ∧
    WeightSpanOne (fun _ => 1) ∧ LargeEndpointPGF (fun _ => 1) 1 1 1 ∧
    Tendsto (endpointRate x) atTop atTop := by
  refine ⟨fun n => n ^ 2, ?_, adjacentWeightSpan (by simp) (by simp),
    WalksTrees.constantWeightsLargeEndpoint, ?_⟩
  · intro n
    let a : WeightedBridge.Bridge n (n ^ 2) := ⟨fun _ => n, by simp [pow_two]⟩
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩
    simp [WeightedBridge.weight]
  · apply (tendsto_natCast_atTop_atTop (R := ℝ)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp [endpointRate, max_eq_left hn, pow_two,
      show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_zero_of_lt (by omega : 0 < n)]

example : ∃ (w : ℕ → ℝ≥0) (x : ℕ → ℕ), CompatibleBridges w x ∧ WeightSpanOne w ∧
    (leastPositiveDegree w : ℝ) < 1 ∧ ENNReal.ofReal 1 < upperTiltMean w ∧
    Tendsto (endpointRate x) atTop (𝓝 1) := by
  let w (k : ℕ) : ℝ≥0 := if k ≤ 2 then 1 else 0
  refine ⟨w, id, ?_, adjacentWeightSpan (by simp [w]) (by simp [w]), ?_, ?_, ?_⟩
  · intro n
    let a : WeightedBridge.Bridge n n := ⟨fun _ => 1, by simp⟩
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩
    simp [WeightedBridge.weight, a, w]
  · have h : leastPositiveDegree w = 0 := by
      unfold leastPositiveDegree
      exact Nat.sInf_eq_zero.mpr (Or.inl (by simp [w]))
    simp [h]
  · have hr : weightRadius w = ∞ := by
      apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
      rw [FormalMultilinearSeries.ofScalars_eq_zero]
      simp [w, show ¬k ≤ 2 by omega]
    have hb : InteriorTilt w 2 := by
      refine ⟨by norm_num, ?_⟩
      rw [hr]
      exact ENNReal.ofReal_lt_top
    let b : {b : ℝ // InteriorTilt w b} := ⟨2, hb⟩
    have hu : ENNReal.ofReal (tiltMean w 2) ≤ upperTiltMean w :=
      le_iSup (fun z : {z : ℝ // InteriorTilt w z} => ENNReal.ofReal (tiltMean w z.val)) b
    refine lt_of_lt_of_le ?_ hu
    have hmean : tiltMean w 2 = 10 / 7 := by
      unfold tiltMean
      rw [tsum_eq_sum (s := Finset.range 3), tsum_eq_sum (s := Finset.range 3)]
      · norm_num [Finset.sum_range_succ, w]
      all_goals
        intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        simp [w, show ¬k ≤ 2 by omega]
    change ENNReal.ofReal 1 < ENNReal.ofReal (tiltMean w 2)
    rw [hmean, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp [endpointRate, max_eq_left hn,
      show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_zero_of_lt (by omega : 0 < n)]

end BiconditionedTreesMaps
