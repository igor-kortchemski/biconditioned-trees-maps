module

public import BiconditionedTreesMaps.Defs.WalksBase
public import BGW.Analysis.RegularVariation.Defs
public import BGW.Probability.WordStatistics.DeleteMaximum
public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump
public import BGW.Skorokhod.ScalingMultiplication

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

/-- Characteristic function of the normalized interior tilt, via its generating series. -/
noncomputable def tiltedCharacteristic (w : ℕ → ℝ≥0) (b t : ℝ) : ℂ :=
  weightPGF w ((b : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
    weightPGF w (b : ℂ)

/-- The density of the process `a X^α_t + drift * t` under the paper's stable normalization. -/
noncomputable def driftedStableDensity (α a drift t y : ℝ) : ℝ :=
  BGW.StableTrees.stableDensityAt α t ((y - drift * t) / a) / a

/-- The bridge of `a X^α_t + drift * t` to endpoint `c`, centered by `c * t`. -/
noncomputable def driftedStableBridge (α a drift c : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (centeredStableBridgeLaw α ((c - drift) / a)).map (mulPath a)

/-- Uniform local approximation for unconditioned walks at proportional times.
The normalizer is the coefficient of `z^k` in the corresponding power of the series. -/
def ProportionalWalkLLT (w : ℕ → ℝ≥0) (b center v : ℕ → ℝ) (density : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    let j := ⌊(n : ℝ) * t⌋₊
    |v n * (b n ^ k * (WeightedBridge.normalizer w j k : ℝ) /
        (weightPGF w (b n : ℂ)).re ^ j) -
      density t (((k : ℝ) - center n * t) / v n)| < δ

/-- Regular variation of the positively tilted weights, with the index range for condensation. -/
def CondensationTail (w : ℕ → ℝ≥0) (ρ : ℝ≥0) (β : ℝ) : Prop :=
  2 < β ∧ β ≠ 3 ∧ (∀ᶠ k in atTop, 0 < w k) ∧
    BGW.Analysis.RegularVariation.RegularlyVaryingSeq (-β)
      (fun k => (w k : ℝ) * (ρ : ℝ) ^ k)

/-- Finite-variance big-jump threshold for a row of length `N` and excess `excess`. -/
def CondensationThreshold (β σSq : ℝ) (N : ℕ → ℕ) (excess : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, (β - 3) * σSq < c ∧
    ∀ᶠ n in atTop, Real.sqrt (c * (N n : ℝ) * Real.log (N n : ℝ)) ≤ excess n

/-- Largest increment of the bridge, with zero for the empty row. -/
def bridgeMaximum {n x : ℕ} (a : WeightedBridge.Bridge n x) : ℕ :=
  Finset.univ.sup a.val

/-- The ordered centered bridge increments after removal of the first largest increment. -/
noncomputable def deletedBridgeLaw (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (m : ℝ) (n : ℕ) : Measure (Fin (n - 1) → ℝ) :=
  ((WeightedBridge.law w n (x n) (h n)).map
    (fun a =>
      let residual := BGW.Probability.WordStatistics.deleteMaxCounts (List.ofFn a.val)
      fun (i : Fin (n - 1)) =>
        have hi : (i : ℕ) < residual.length := by
          have hn : n ≠ 0 := by have := i.isLt; omega
          rw [BGW.Probability.WordStatistics.length_deleteMaxCounts (by simp [hn]), List.length_ofFn]
          exact i.isLt
        (residual[i.val] : ℝ) - m)).toMeasure

/-- The product distribution of independent steps centered at their mean. -/
noncomputable def centeredStepProduct (p : PMF ℕ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => (p.map (fun k => (k : ℝ) - mean (stepIntegerMeasure p))).toMeasure)

/-- The law of `1_{U ≤ t} - t` for uniform `U`. -/
noncomputable def uniformJumpCenteredBridge : ProbabilityMeasure (D 1 ℝ) :=
  (BGW.Probability.OneLargeJump.oneJumpBridgeLaw 1).map (driftPath 1)

private theorem unitWeightMean (b : ℝ) (hb : ‖b‖ < 1) :
    tiltMean (fun _ => 1) b = b / (1 - b) := by
  simp only [tiltMean, NNReal.coe_one, mul_one, one_mul]
  rw [tsum_coe_mul_geometric_of_norm_lt_one hb, tsum_geometric_of_norm_lt_one hb]
  have h : b ≠ 1 := by rintro rfl; norm_num at hb
  field_simp

example : ∃ (w : ℕ → ℝ≥0) (x : ℕ → ℕ), CompatibleBridges w x ∧ WeightSpanOne w ∧
    (leastPositiveDegree w : ℝ) < 1 ∧ ENNReal.ofReal 1 < upperTiltMean w ∧
    Tendsto (endpointRate x) atTop (𝓝 1) := by
  let w : ℕ → ℝ≥0 := fun _ => 1
  have hr : weightRadius w = 1 := by simpa [w] using WalksTrees.constantWeightsLargeEndpoint.2.2.2.1
  refine ⟨w, id, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    let a : WeightedBridge.Bridge n n := ⟨fun _ => 1, by simp⟩
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩
    simp [WeightedBridge.weight, w]
  · intro d z hz
    have hd : (d : ℤ) ∣ (1 - z) - (0 - z) := dvd_sub (hz 1 (by simp [w])) (hz 0 (by simp [w]))
    ring_nf at hd
    exact_mod_cast hd
  · have h : leastPositiveDegree w = 0 := Nat.sInf_eq_zero.mpr (Or.inl (by simp [w]))
    simp [h]
  · let b : {b : ℝ // InteriorTilt w b} := ⟨3 / 4, by
      refine ⟨by norm_num, ?_⟩
      rw [hr, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)⟩
    have hu : ENNReal.ofReal (tiltMean w b.val) ≤ upperTiltMean w :=
      le_iSup (fun z : {z : ℝ // InteriorTilt w z} => ENNReal.ofReal (tiltMean w z.val)) b
    refine lt_of_lt_of_le ?_ hu
    change ENNReal.ofReal 1 < ENNReal.ofReal (tiltMean (fun _ => 1) (3 / 4))
    rw [unitWeightMean _ (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    norm_num
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp [endpointRate, max_eq_left hn, Nat.ne_zero_of_lt (by omega : 0 < n)]

end BiconditionedTreesMaps
