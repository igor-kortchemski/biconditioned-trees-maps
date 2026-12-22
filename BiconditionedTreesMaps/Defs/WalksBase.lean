module

public import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointWeights
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquares
public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import Mathlib.Analysis.Analytic.OfScalars

/-! Generating functions, weighted rows, and convergence for the walk statements. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod BGW.StableTrees.Attraction
open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Classical ENNReal NNReal Topology

namespace BiconditionedTreesMaps

open BGW.Probability

/-- The complex power-series radius of a nonnegative weight sequence. -/
noncomputable def weightRadius (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ fun k => (w k : ℂ)).radius

/-- All positive atoms lie in no proper translated integer lattice. -/
def WeightSpanOne (w : ℕ → ℝ≥0) : Prop :=
  ∀ (d : ℕ) (a : ℤ), (∀ k : ℕ, 0 < w k → (d : ℤ) ∣ (k : ℤ) - a) → d ∣ 1

/-- A positive tilt in the open disk of convergence. -/
def InteriorTilt (w : ℕ → ℝ≥0) (b : ℝ) : Prop :=
  0 < b ∧ ENNReal.ofReal b < weightRadius w

/-- The upper edge of the mean range, as the supremum of all interior tilted means. -/
noncomputable def upperTiltMean (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ⨆ b : {b : ℝ // InteriorTilt w b}, ENNReal.ofReal (tiltMean w b.val)

/-- Raw second moment of the normalized tilt, evaluated on the interior domain. -/
noncomputable def tiltedRawSecond (w : ℕ → ℝ≥0) (b : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) ^ 2 * (w k : ℝ) * b ^ k) / (weightPGF w b).re

/-- Variance of the normalized tilt, evaluated on the interior domain. -/
noncomputable def tiltedVariance (w : ℕ → ℝ≥0) (b : ℝ) : ℝ :=
  tiltedRawSecond w b - tiltMean w b ^ 2

/-- Endpoint per step at positive lengths, with denominator one at the empty row. -/
noncomputable def endpointRate (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  (x n : ℝ) / (max n 1 : ℕ)

/-- At every sufficiently large row, the tilt is interior and has the prescribed mean. -/
def MatchesEndpoint (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, InteriorTilt w (b n) ∧ tiltMean w (b n) = endpointRate x n

/-- The large-endpoint hypothesis. The interior series is bounded uniformly on the interior
portion of each compact set in the punctured closed disk, which is equivalent to using its
extension by zero on the boundary. The equivalent uses the principal complex power. -/
def LargeEndpointPGF (w : ℕ → ℝ≥0) (ρ c α : ℝ) : Prop :=
  0 < ρ ∧ 0 < c ∧ 0 < α ∧ weightRadius w = ENNReal.ofReal ρ ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | ‖z‖ ≤ ρ ∧ z ≠ (ρ : ℂ)} →
    ∃ B : ℝ, ∀ z ∈ K, ‖z‖ < ρ → ‖weightPGF w z‖ ≤ B) ∧
  Tendsto (fun z : ℂ => weightPGF w ((ρ : ℂ) - z) / ((c : ℂ) * z ^ (-(α : ℂ))))
    (𝓝[{z : ℂ | ‖(ρ : ℂ) - z‖ < ρ}] (0 : ℂ)) (𝓝 1)

/-- The uniform Gaussian approximation to the exponentially reweighted original atoms. -/
def WalkGaussianLLT (p : PMF ℕ) (x : ℕ → ℕ) (b v : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < v n) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ k : ℤ, -(x n : ℤ) ≤ k →
    |v n * (b n ^ ((x n : ℤ) + k) / (weightPGF (stepWeights p) (b n : ℂ)).re ^ n) *
        (sumMeasureZ p n).real {((x n : ℤ) + k)} -
      (Real.exp (-(((k : ℝ) / v n) ^ 2) / 2) / Real.sqrt (2 * Real.pi))| < δ

/-- The row of a normalized weighted bridge for each length. At length zero the
compatibility requirement forces the empty bridge. -/
def CompatibleBridges (w : ℕ → ℝ≥0) (x : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < WeightedBridge.normalizer w n (x n)

/-- The sum of the squares of the increments in a weighted bridge. -/
noncomputable def bridgeSquares {n x : ℕ} (a : WeightedBridge.Bridge n x) : ℝ :=
  ∑ i, (a.val i : ℝ) ^ 2

/-- Positive scales are used exactly. The value 1 completes an asymptotic family at
exceptional indices, with eventual positivity required by each limit using this definition. -/
noncomputable def positiveRowScale (s : ℝ) : ℝ :=
  if 0 < s then s else 1

/-- Concentration at a constant under varying row laws, tested by all positive error
thresholds. A PMF's outer measure gives the probability of every subset of its discrete carrier. -/
def RowConvergesInProbability {A : ℕ → Type} (p : (n : ℕ) → PMF (A n))
    (f : (n : ℕ) → A n → ℝ) (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => (p n).toOuterMeasure {a : A n | δ < |f n a - c|})
      atTop (𝓝 0)

/-- Package the measure of a PMF as a probability measure. -/
noncomputable def pmfProbability {A : Type} [MeasurableSpace A] (p : PMF A) :
    ProbabilityMeasure A :=
  ⟨p.toMeasure, inferInstance⟩

/-- Weak convergence of the endpoint-centered bridge paths in Skorokhod J₁. -/
def BridgePathLimit (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (s : ℕ → ℝ) (lim : ProbabilityMeasure (D 1 ℝ)) : Prop :=
  (∀ᶠ n in atTop, 0 < s n) ∧
  Tendsto (fun n => weightedMovingBridgeLaw w x (fun j => positiveRowScale (s j)) n (h n))
    atTop (𝓝 lim)

/-- Concentration of the weighted-bridge square sum divided by the specified row scale. -/
def BridgeSquareLimit (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (s : ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < s n) ∧
  RowConvergesInProbability (fun n => WeightedBridge.law w n (x n) (h n))
    (fun n a => bridgeSquares a / positiveRowScale (s n)) c

/-- Weak convergence of the weighted-bridge square sum divided by the specified row scale. -/
def BridgeSquareLawLimit (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (s : ℕ → ℝ) (lim : ProbabilityMeasure ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < s n) ∧
  Tendsto (fun n => pmfProbability
    ((WeightedBridge.law w n (x n) (h n)).map
      (fun a => bridgeSquares a / positiveRowScale (s n)))) atTop (𝓝 lim)

/-- The stable generating-function hypothesis for a natural-valued step law. -/
def StableStep (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  1 < α ∧ α ≤ 2 ∧
  Integrable (fun k : ℤ => (k : ℝ)) (stepIntegerMeasure p) ∧
  0 < mean (stepIntegerMeasure p) ∧
  IsGeneratingFunctionStable (stepIntegerMeasure p) α L

/-- Finiteness of the step law's raw second moment. -/
def FiniteSecondMoment (p : PMF ℕ) : Prop :=
  Integrable (fun k : ℤ => (k : ℝ) ^ 2) (stepIntegerMeasure p)

/-- The stable norming of the paper, with the finite-variance scale specified at each positive
length and the diverging asymptotic scale used in the infinite-variance case. -/
def StableNorming (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  Tendsto r atTop atTop ∧
  if FiniteSecondMoment p then
    ∀ n : ℕ, 0 < n → r n = Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure p) / 2)
  else
    (fun n => r n ^ α) ~[atTop] (fun n => (n : ℝ) * L (r n))

/-- The boundary law at a finite positive radius, specified by the normalized positive tilt. -/
structure BoundaryStep (w : ℕ → ℝ≥0) (ρ : ℝ≥0) where
  /-- The radius is positive. -/
  radius_pos : 0 < ρ
  /-- This is the actual radius of the complex series. -/
  radius_eq : weightRadius w = (ρ : ℝ≥0∞)
  /-- At least one weight is positive at the boundary. -/
  mass_ne_zero : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ 0
  /-- The boundary series has finite mass. -/
  mass_ne_top : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 ρ) ≠ ∞

/-- The step distribution with generating function `G(ρs)/G(ρ)`. -/
noncomputable def BoundaryStep.law {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (b : BoundaryStep w ρ) : PMF ℕ :=
  normalizedTiltAt w ρ b.mass_ne_zero b.mass_ne_top

/-- The boundary generating-function condition also specifies the expansion at zero. -/
def BoundaryStableStep (p : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) : Prop :=
  StableStep p α L ∧ generatingFunction (stepIntegerMeasure p) 0 =
    1 - mean (stepIntegerMeasure p) + L 1

/-- The displacement from the unconditioned mean at row length `n`. -/
noncomputable def endpointDeviation (p : PMF ℕ) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  (x n : ℝ) - (n : ℝ) * mean (stepIntegerMeasure p)

/-- Positive relative tilts, eventually satisfying the endpoint equation in a boundary regime. -/
def MatchesBoundary (w : ℕ → ℝ≥0) (ρ : ℝ) (x : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  (∀ n, ε n ∈ Ioo (0 : ℝ) 1) ∧
  ∀ᶠ n in atTop, InteriorTilt w (ρ * (1 - ε n)) ∧
    tiltMean w (ρ * (1 - ε n)) = endpointRate x n

/-- The finite-variance correction in the boundary square limits, interpreted by cases. -/
noncomputable def boundarySquareCorrection (p : PMF ℕ) : ℝ :=
  if FiniteSecondMoment p then
    mean (stepIntegerMeasure p) ^ 2 / variance (stepIntegerMeasure p)
  else 0

namespace WalksTrees

/-- Integer endpoints given by square roots grow to infinity and are sublinear, with each
endpoint at most its row length. -/
theorem smallEndpointSequence :
    ∃ x : ℕ → ℕ, (∀ n, x n ≤ n) ∧ Tendsto x atTop atTop ∧
      Tendsto (endpointRate x) atTop (𝓝 0) := by
  let x (n : ℕ) := ⌊Real.sqrt (n : ℝ)⌋₊
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨x, ?_, tendsto_nat_floor_atTop.comp hs, ?_⟩
  · intro n
    by_cases hn : n = 0
    · simp [x, hn]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hb := (Nat.floor_le (Real.sqrt_nonneg (n : ℝ))).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
      exact_mod_cast hb
  · have invLimit : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hs
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds invLimit
    · exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      change endpointRate x n ≤ (Real.sqrt (n : ℝ))⁻¹
      rw [← Real.sqrt_div_self, endpointRate, max_eq_left hn]
      exact div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

/-- Constant weights give the algebraic generating function `1/(1-z)`. -/
theorem constantWeightsLargeEndpoint : LargeEndpointPGF (fun _ => 1) 1 1 1 := by
  have hG (z : ℂ) (hz : ‖z‖ < 1) : weightPGF (fun _ => 1) z = (1 - z)⁻¹ := by
    simpa [weightPGF] using tsum_geometric_of_norm_lt_one hz
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hr := FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ
      (c := fun _ => (1 : ℂ)) (r := 1) (by simp) (by simp)
    simpa [weightRadius] using hr
  · intro K hK hsub
    have hc : ContinuousOn (fun z : ℂ => ‖(1 - z)⁻¹‖) K :=
      ((continuous_const.sub continuous_id).continuousOn.inv₀
        (fun z hz => sub_ne_zero.mpr (Ne.symm (hsub hz).2))).norm
    obtain ⟨B, hB⟩ := hK.bddAbove_image hc
    exact ⟨B, fun z hz hn => hG z hn ▸ hB ⟨z, hz, rfl⟩⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change ‖1 - z‖ < 1 at hz
    have hz0 : z ≠ 0 := by
      intro heq
      simp [heq] at hz
    simp [hG _ hz, Complex.cpow_neg_one, hz0]

end WalksTrees

end BiconditionedTreesMaps
