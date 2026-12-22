module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
public import BiconditionedTreesMaps.Proofs.CondensationPathTheorem
public import BiconditionedTreesMaps.Proofs.LukaBoundarySquareScale
public import BiconditionedTreesMaps.Proofs.LukaPositiveGeometry
public import BiconditionedTreesMaps.Proofs.LukaPositiveTransfer
public import BiconditionedTreesMaps.Proofs.LukaPositiveRows
public import BiconditionedTreesMaps.Proofs.LukaPositiveStatistics
public import BiconditionedTreesMaps.Proofs.LukaPositiveBridgeGeometry
public import BiconditionedTreesMaps.Proofs.LukaPositiveMask
public import BiconditionedTreesMaps.Proofs.LukaPositivePath
public import BiconditionedTreesMaps.Proofs.LukaPositiveFixedLimits
import BGW.StableTrees.Attraction.QuantileAnalysis

/-! Reduction to the nonnegative component in Theorem 4.4 (iii). -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.Skorokhod
open BGW.Analysis.RegularVariation Filter MeasureTheory ProbabilityTheory Set
open BGW.StableTrees.Attraction
open scoped Classical NNReal Topology

namespace BiconditionedTreesMaps.LukaPositive

open LukaBoundary LukaBoundaryCompress

/-- An eventually positive weight sequence has span one. -/
theorem weightSpanOne_of_eventually_pos {w : ℕ → ℝ≥0}
    (h : ∀ᶠ k in atTop, 0 < w k) : WeightSpanOne w := by
  intro d a hd
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  have h₁ := hd k (hk k le_rfl)
  have h₂ := hd (k + 1) (hk _ (Nat.le_succ k))
  have hone := dvd_sub h₂ h₁
  rw [show (((k + 1 : ℕ) : ℤ) - a) - ((k : ℤ) - a) = 1 by push_cast; ring] at hone
  exact_mod_cast hone

/-- Removing the negative increment preserves the regular variation index. -/
theorem condensationTail_nonnegative {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} {β : ℝ}
    (hρ : 0 < ρ) (ht : CondensationTail θ ρ β) :
    CondensationTail (nonnegativeLukaWeights θ) ρ β := by
  obtain ⟨hβ, hβ3, hp, hrv⟩ := ht
  have hh := tendsto_add_atTop_nat 1
  refine ⟨hβ, hβ3, hh.eventually hp, ?_⟩
  let a (k : ℕ) := (θ k : ℝ) * (ρ : ℝ) ^ k
  have ha : ∀ᶠ k in atTop, 0 < a k := hp.mono fun k h =>
    mul_pos (NNReal.coe_pos.mpr h) (pow_pos (NNReal.coe_pos.mpr hρ) _)
  have hs := Condensation.regularlyVaryingSeq_add_ratio (by linarith : -β < 0) hrv ha 1
  intro c hc
  have hfloor : Tendsto (fun n : ℕ => ⌊c * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hlim := ((hs.comp hfloor).div hs one_ne_zero).mul (hrv c hc)
  simp only [div_one, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [ha, hh.eventually ha, hfloor.eventually ha] with k hk hks hkc
  change (a (⌊c * (k : ℝ)⌋₊ + 1) / a ⌊c * (k : ℝ)⌋₊) /
    (a (k + 1) / a k) * (a ⌊c * (k : ℝ)⌋₊ / a k) = _
  have hρ' : (0 : ℝ) < ρ := NNReal.coe_pos.mpr hρ
  dsimp only [nonnegativeLukaWeights, a]
  rw [pow_succ (ρ : ℝ) ⌊c * (k : ℝ)⌋₊, pow_succ (ρ : ℝ) k,
    ← mul_assoc, ← mul_assoc]
  have hk' : (θ k : ℝ) * (ρ : ℝ) ^ k ≠ 0 := hk.ne'
  have hkc' : (θ ⌊c * (k : ℝ)⌋₊ : ℝ) * (ρ : ℝ) ^ ⌊c * (k : ℝ)⌋₊ ≠ 0 := hkc.ne'
  have hks' : (θ (k + 1) : ℝ) * (ρ : ℝ) ^ k ≠ 0 := by
    intro hz
    apply hks.ne'
    change (θ (k + 1) : ℝ) * (ρ : ℝ) ^ (k + 1) = 0
    rw [pow_succ, ← mul_assoc, hz, zero_mul]
  have hw (j : ℕ) (hj : a j ≠ 0) : (θ j : ℝ) ≠ 0 := fun hz => hj (by simp [a, hz])
  field_simp [hk', hkc', hks', hρ'.ne', hw _ hk.ne', hw _ hkc.ne', hw _ hks.ne']

/-- The nonnegative component variance equals the expression in the frozen threshold. -/
theorem nonnegative_variance_eq {θ : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure bd.law))
    (hf : FiniteSecondMoment bd.law) :
    variance (stepIntegerMeasure (boundaryStep_nonnegativeLukaWeights bd).law) =
      lukaNonleafVariance bd.law := by
  let b := boundaryStep_nonnegativeLukaWeights bd
  let a := lukaNonleafMass bd.law
  let m := mean (stepIntegerMeasure bd.law)
  let μ := mean (stepIntegerMeasure b.law)
  let V := variance (stepIntegerMeasure bd.law)
  let W := variance (stepIntegerMeasure b.law)
  have ha : 0 < a := lukaNonleafMass_pos_of_boundaryStep bd
  have hmean : a * (μ + 1) = m := (nonnegative_boundary_mean bd hint).2
  have hvar : V + m ^ 2 = a * (W + (μ + 1) ^ 2) := boundary_variance_nonleaf bd hint hf
  change W = (V + m ^ 2) / a - (m / a) ^ 2
  rw [hvar, ← hmean, mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ ha.ne', add_sub_cancel_right]

/-- The nonnegative component inherits the boundary attraction and its norming. -/
theorem nonnegative_stableNorming {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let Lb := boundarySlowFactor b.law α
    let rb := if FiniteSecondMoment bd.law then
      fun n : ℕ => Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure b.law) / 2)
      else fun n : ℕ => r n / lukaNonleafMass bd.law ^ (1 / α)
    BoundaryStableStep b.law α Lb ∧ StableNorming b.law α Lb rb := by
  intro b Lb rb
  let w := nonnegativeLukaWeights θ
  have hs : ∀ k, 0 < w k → ∃ j, k = 0 + 1 * j := fun k _ => ⟨k, by simp⟩
  let B (v : ℕ → ℝ≥0) (q : ℝ≥0) (bv : BoundaryStep v q) : Prop :=
    let L' := boundarySlowFactor bv.law α
    let r' := if FiniteSecondMoment bd.law then
      fun n : ℕ => Real.sqrt ((n : ℝ) * variance (stepIntegerMeasure bv.law) / 2)
      else fun n : ℕ => r n / lukaNonleafMass bd.law ^ (1 / α)
    BoundaryStableStep bv.law α L' ∧ StableNorming bv.law α L' r'
  have hc : B (compressWeights w 0 1) (ρ ^ 1) (boundaryStep_compressWeights b one_pos hs) := by
    simpa only [B, Nat.cast_one, one_mul] using
      boundaryStableStep_and_norming_compressed bd hst hr (i := 0) (d := 1) one_pos hs
  have hw : compressWeights w 0 1 = w := by ext j; simp [compressWeights]
  have H (v : ℕ → ℝ≥0) (q : ℝ≥0) (e : v = w) (eq : q = ρ) :
      ∀ bv : BoundaryStep v q, B v q bv → B w ρ b := by
    subst v
    subst q
    intro bv hb
    have he : bv = b := Subsingleton.elim _ _
    rwa [he] at hb
  exact H _ _ hw (pow_one ρ) _ hc

/-- At the positive leaf-deviation scale the number of vertices is negligible
compared with the squared excess. -/
theorem length_div_positive_scale_sq {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r)
    {n K : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop atTop) :
    let s (j : ℕ) := lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law
    Tendsto s atTop atTop ∧ Tendsto (fun j => (n j : ℝ) / s j ^ 2) atTop (𝓝 0) := by
  intro s
  let δ := lukaComplement bd.law
  let e (j : ℕ) := lukaLeafDeviation bd.law (n j) (K j)
  have hδ := (nonnegative_boundary_proportions bd hst.1.2.2.1).1.1
  have hrTop := hr.1.comp hn
  have hTop : Tendsto e atTop atTop := by
    refine (hdev.atTop_mul_atTop₀ hrTop).congr' ?_
    filter_upwards [hrTop.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ (show r (n j) ≠ 0 from (ne_of_gt hj))
  refine ⟨hTop.atTop_div_const hδ, ?_⟩
  have hratio := (hdev.inv_tendsto_atTop.const_mul δ).pow 2
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hratio
  have ht := ((length_div_norming_sq bd hst hr).comp hn).mul hratio
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hrTop.eventually_gt_atTop 0] with j hj
  change (n j : ℝ) / r (n j) ^ 2 * (δ * (e j / r (n j))⁻¹) ^ 2 = (n j : ℝ) / s j ^ 2
  have hj' : r (n j) ≠ 0 := ne_of_gt hj
  change _ = (n j : ℝ) / (e j / δ) ^ 2
  rw [inv_div]
  have hjδ : δ ≠ 0 := ne_of_gt hδ
  by_cases he : e j = 0
  · simp [he]
  · field_simp [hj', hjδ, he]

/-- For diverging nonleaf lengths, the nonleaf norming is bounded by a fixed
multiple of the norming at the original length. -/
theorem nonnegative_norming_bounded {θ : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep θ ρ) {α : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r)
    {n N : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hN : Tendsto N atTop atTop)
    (hNn : ∀ j, N j ≤ n j) :
    let b := boundaryStep_nonnegativeLukaWeights bd
    let rb := if FiniteSecondMoment bd.law then
      fun l : ℕ => Real.sqrt ((l : ℝ) * variance (stepIntegerMeasure b.law) / 2)
      else fun l : ℕ => r l / lukaNonleafMass bd.law ^ (1 / α)
    ∃ B > 0, ∀ᶠ j in atTop, rb (N j) ≤ B * r (n j) := by
  intro b rb
  by_cases hf : FiniteSecondMoment bd.law
  · have hvar : 0 < variance (stepIntegerMeasure bd.law) := variance_pos_of_norming hr hf
    let V := variance (stepIntegerMeasure bd.law)
    let W := variance (stepIntegerMeasure b.law)
    let B := Real.sqrt (W / V) + 1
    have hW : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
    have hr' := hr.2
    simp only [hf, ↓reduceIte] at hr'
    refine ⟨B, by dsimp [B]; positivity, ?_⟩
    filter_upwards [hn.eventually_gt_atTop 0, (hr.1.comp hn).eventually_gt_atTop 0] with j hj hjr
    have he : Real.sqrt (W / V) * r (n j) = Real.sqrt ((n j : ℝ) * W / 2) := by
      rw [hr' _ hj, ← Real.sqrt_mul (div_nonneg hW hvar.le)]
      congr 1
      change W / V * ((n j : ℝ) * V / 2) = _
      field_simp [show V ≠ 0 from hvar.ne']
    have hle : rb (N j) ≤ Real.sqrt ((n j : ℝ) * W / 2) := by
      simp only [rb, hf, ↓reduceIte]
      apply Real.sqrt_le_sqrt
      gcongr
      exact hNn j
    rw [← he] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hjr.le)
  · let lukaPositiveProbability := stepIntegerMeasure_isProbability bd.law
    let q := norming (stepIntegerMeasure bd.law) α
    have hmono : Monotone q := QuantileAnalysis.norming_monotone_of_infinite_variance
      (measure_mono_null (t := {z : ℤ | z < 0})
        (fun z hz => show z < 0 from lt_trans (show z < -1 from hz) (by norm_num))
        (stepIntegerMeasure_natural bd.law)) hst.1.2.2.1 hf α ⟨hst.1.1, hst.1.2.1⟩
    have hr' := hr.2
    simp only [hf, ↓reduceIte] at hr'
    have hratio : Tendsto (fun j => q j / r j) atTop (𝓝 1) :=
      hst.1.2.2.2.2.tendsto_norming_div (stepIntegerMeasure_natural bd.law) hst.1.1
        (fun _ => hf) hr.1 hr'
    let A := lukaNonleafMass bd.law ^ (1 / α)
    have hA : 0 < A := Real.rpow_pos_of_pos (lukaNonleafMass_pos_of_boundaryStep bd) _
    refine ⟨4 / A, by positivity, ?_⟩
    filter_upwards [(hratio.comp hn).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      (hratio.comp hN).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      (hr.1.comp hn).eventually_gt_atTop 0, (hr.1.comp hN).eventually_gt_atTop 0]
      with j hj hj' hnr hNr
    have hn' := (div_lt_iff₀ (show 0 < r (n j) from hnr)).mp hj
    have hN' := (lt_div_iff₀ (show 0 < r (N j) from hNr)).mp hj'
    have hq := hmono (hNn j)
    simp only [rb, hf, ↓reduceIte]
    change r (N j) / A ≤ 4 / A * r (n j)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hA]
    linarith only [hn', hN', hq]

/-- Compatible weighted tree rows give compatible nonnegative bridges. -/
theorem nonnegative_normalizer_pos {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) (j : ℕ) :
    0 < normalizer (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) :=
  (LukaSmall.lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1
    (LukaBoundaryTransfer.lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2)).1

/-- At sufficiently large size there is at least one nonleaf. -/
theorem eventually_nonnegativeLength_pos {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) (hn : Tendsto n atTop atTop) :
    ∀ᶠ j in atTop, 0 < n j - K j := by
  filter_upwards [hn.eventually_gt_atTop 1] with j hj
  by_contra! hzero
  have he : n j - K j = 0 := by omega
  have hKn := (h j).2.1
  have hK : K j - 1 ≠ 0 := by omega
  have hpos := nonnegative_normalizer_pos h j
  rw [he, normalizer_empty_of_ne_zero _ hK] at hpos
  exact (lt_irrefl _) hpos

/-- The nonnegative bridge satisfies the hypotheses of Theorem 3.3 (iii)
along diverging nonleaf lengths. The reference excess is the leaf scale minus one. -/
theorem nonleaf_condensation_of_diverging {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {ρ : ℝ≥0} (bd : BoundaryStep θ ρ)
    {α β : ℝ} {L : ℝ → ℝ} {r : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (hst : BoundaryStableStep bd.law α L) (hr : StableNorming bd.law α L r)
    (hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop atTop)
    (htail : CondensationTail θ ρ β)
    (hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (lukaNonleafVariance bd.law) (fun j => n j - K j)
        (fun j => lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law - 1)) :
    let w := nonnegativeLukaWeights θ
    let N := fun j => n j - K j
    let e := fun j => lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law - 1
    let p (j : ℕ) := law w (N j) (K j - 1) (nonnegative_normalizer_pos h j)
    Tendsto (fun j => pmfProbability ((p j).map (fun a =>
      movingWalkPath (K j - 1) (positiveRowScale (e j)) (N j)
        (extendIncrements a.val)))) atTop (𝓝 uniformJumpCenteredBridge) ∧
    RowConvergesInProbability p
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 ∧
    RowConvergesInProbability p (fun j a => (bridgeMaximum a : ℝ) / positiveRowScale (e j)) 1 := by
  intro w N e p
  let b := boundaryStep_nonnegativeLukaWeights bd
  let rb := if FiniteSecondMoment bd.law then
    fun l : ℕ => Real.sqrt ((l : ℝ) * variance (stepIntegerMeasure b.law) / 2)
    else fun l : ℕ => r l / lukaNonleafMass bd.law ^ (1 / α)
  let δ := lukaComplement bd.law
  have hint := hst.1.2.2.1
  have hδ : 0 < δ := (nonnegative_boundary_proportions bd hint).1.1
  have he (j : ℕ) : ((K j - 1 : ℕ) : ℝ) - (N j : ℝ) * mean (stepIntegerMeasure b.law) = e j :=
    nonnegative_boundary_endpointDeviation bd hint (h j).1 (h j).2.1
  have hbTail := condensationTail_nonnegative bd.radius_pos htail
  have hbSpan := weightSpanOne_of_eventually_pos hbTail.2.2.1
  have ⟨hbStable, hbNorming⟩ := nonnegative_stableNorming bd hst hr
  obtain ⟨B, hB, hbound⟩ := nonnegative_norming_bounded bd hst hr hn hN
    (fun j => Nat.sub_le (n j) (K j))
  have hs := (length_div_positive_scale_sq bd hst hr hn hdev).1
  have heTop : Tendsto e atTop atTop := by
    exact tendsto_atTop_add_const_right _ (-1 : ℝ) hs
  have heDiv : Tendsto (fun j => e j / r (n j)) atTop atTop := by
    have hlim := hdev.atTop_div_const hδ
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hr.1.comp hn)
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1 : ℝ) hlim)
    filter_upwards [hinv.eventually (gt_mem_nhds zero_lt_one)] with j hj
    change 1 / r (n j) < 1 at hj
    change lukaLeafDeviation bd.law (n j) (K j) / r (n j) / δ + -1 ≤ e j / r (n j)
    dsimp only [e]
    rw [sub_div, div_right_comm _ δ]
    linarith
  have hbDev : Tendsto (fun j => e j / rb (N j)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (heDiv.atTop_div_const hB)
    filter_upwards [hbound, (hbNorming.1.comp hN).eventually_gt_atTop 0,
      heTop.eventually_gt_atTop 0] with j hh hrb hj
    change 0 < rb (N j) at hrb
    change e j / r (n j) / B ≤ _
    rw [div_div, mul_comm (r (n j))]
    exact div_le_div_of_nonneg_left hj.le hrb hh
  have hbTh (hf : FiniteSecondMoment b.law) :
      CondensationThreshold β (variance (stepIntegerMeasure b.law)) N e := by
    have hf' := (finiteSecondMoment_nonnegative_boundary_iff bd).mp hf
    rw [nonnegative_variance_eq bd hint hf']
    exact hthreshold hf'
  have he' : (fun j => ((K j - 1 : ℕ) : ℝ) -
      (N j : ℝ) * mean (stepIntegerMeasure b.law)) = e := funext he
  have hh := positiveBridgeLimits_along_rows b hbSpan hbStable hbNorming hbTail
    (n := N) (k := fun j => K j - 1) hN (nonnegative_normalizer_pos h)
    (show Tendsto (fun j => (((K j - 1 : ℕ) : ℝ) -
      (N j : ℝ) * mean (stepIntegerMeasure b.law)) / rb (N j)) atTop atTop from by
      exact hbDev.congr fun j => by rw [he])
    (fun hf => by rw [he']; exact hbTh hf)
  dsimp only at hh
  refine ⟨hh.1.congr (fun j => ?_), hh.2.1, ?_⟩
  · rw [he j]
  · intro ε hε
    exact (hh.2.2 ε hε).congr (fun j => by simp only [he j, p, w])

end BiconditionedTreesMaps.LukaPositive

namespace BiconditionedTreesMaps.LukaPositive

/-- A positive integer sequence either tends to infinity or visits a fixed
positive value infinitely often. -/
theorem diverges_or_extracted_fixed {N : ℕ → ℕ} (hN : ∀ᶠ j in atTop, 0 < N j) :
    Tendsto N atTop atTop ∨ ∃ m : ℕ, ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      ∀ j, N (u j) = m + 1 := by
  classical
  by_cases h : Tendsto N atTop atTop
  · exact Or.inl h
  · right
    rw [tendsto_atTop] at h
    push Not at h
    obtain ⟨B, hB⟩ := h
    have hfreq : ∃ᶠ j in atTop, N j < B := by
      simpa only [Filter.Frequently, not_lt] using hB
    have hh := (hfreq.and_eventually hN).mono (fun j hj =>
      show ∃ k ∈ Finset.range B, N j = k ∧ 0 < k from
        ⟨N j, Finset.mem_range.mpr hj.1, rfl, hj.2⟩)
    obtain ⟨k, _, hk⟩ := (Finset.range B).frequently_exists.mp hh
    obtain ⟨u, hu, hk'⟩ := exists_seq_forall_of_frequently hk
    have hk0 := (hk' 0).2
    exact ⟨k - 1, u, hu, fun j => by have hj := (hk' j).1; omega⟩

end BiconditionedTreesMaps.LukaPositive

namespace BiconditionedTreesMaps

open LukaPositive LukaBoundary LukaBoundaryCompress LukaBoundaryTransfer LukaSmall

/-- Theorem 4.4 (iii). -/
theorem theorem_4_4_iii_proof (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ) (h : CompatibleLukaSizes θ n K)
    (ρ : ℝ≥0) (bd : BoundaryStep θ ρ) (α β : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_hn : Tendsto n atTop atTop) (_h0 : 0 < θ 0)
    (_hst : BoundaryStableStep bd.law α L) (_hr : StableNorming bd.law α L r)
    (_hdev : Tendsto (fun j => lukaLeafDeviation bd.law (n j) (K j) / r (n j)) atTop atTop)
    (_htail : CondensationTail θ ρ β)
    (_hthreshold : FiniteSecondMoment bd.law →
      CondensationThreshold β (lukaNonleafVariance bd.law) (fun j => n j - K j)
        (fun j => lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law - 1)) :
    let s := fun j => lukaLeafDeviation bd.law (n j) (K j) / lukaComplement bd.law
    let law := fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2
    (∀ᶠ j in atTop, 0 < s j) ∧
    Tendsto (fun j => pmfProbability ((law j).map
      (fun a => lukaExtendedPath a.val.val.val (positiveRowScale (s j))))) atTop
      (𝓝 (pmfProbability (PMF.pure lukaCondensationPath))) ∧
    RowConvergesInProbability law
      (fun _ a => (lukaMaximum a.val.val.val : ℝ) ^ 2 / lukaSquares a.val.val.val) 1 ∧
    RowConvergesInProbability law
      (fun j a => (lukaMaximum a.val.val.val : ℝ) / positiveRowScale (s j)) 1 := by
  intro s exc
  let δ := lukaComplement bd.law
  let N (j : ℕ) := n j - K j
  let w := nonnegativeLukaWeights θ
  let b := boundaryStep_nonnegativeLukaWeights bd
  let μ := mean (stepIntegerMeasure b.law)
  have hp := nonnegative_normalizer_pos h
  let p (j : ℕ) := law w (N j) (K j - 1) (hp j)
  have hint := _hst.1.2.2.1
  have hδ : δ ∈ Ioo 0 1 := (nonnegative_boundary_proportions bd hint).1
  have ⟨hs, hvan⟩ := length_div_positive_scale_sq bd _hst _hr _hn _hdev
  have hNpos := eventually_nonnegativeLength_pos h _hn
  have hbTail := condensationTail_nonnegative bd.radius_pos _htail
  have hex (j : ℕ) : s j - 1 = ((K j - 1 : ℕ) : ℝ) - μ * (N j : ℝ) := by
    rw [mul_comm μ]
    exact (nonnegative_boundary_endpointDeviation bd hint (h j).1 (h j).2.1).symm
  have hs' (j : ℕ) : s j = (K j : ℝ) - μ * (N j : ℕ) := by
    have he := hex j
    rw [Nat.cast_sub (h j).1, Nat.cast_one] at he
    linarith
  let Good (u : ℕ → ℕ) : Prop :=
    (∀ η > 0, Tendsto (fun j => (p (u j)).toOuterMeasure
      {a | ¬ NonleafPrefixBound a μ (s (u j)) η}) atTop (𝓝 0)) ∧
    RowConvergesInProbability (fun j => p (u j))
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 ∧
    RowConvergesInProbability (fun j => p (u j))
      (fun j a => (bridgeMaximum a : ℝ) / positiveRowScale (s (u j) - 1)) 1
  have sample : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∃ v : ℕ → ℕ, Good (u ∘ v) := by
    intro u hu
    rcases diverges_or_extracted_fixed (N := N ∘ u) (hu.eventually hNpos) with hdiv | ⟨m, v, hv, hfixed⟩
    · refine ⟨id, ?_⟩
      have h' : CompatibleLukaSizes θ (n ∘ u) (K ∘ u) := fun j => h (u j)
      obtain ⟨hpath, hq, hm⟩ := nonleaf_condensation_of_diverging h' bd (_hn.comp hu) hdiv
        _hst _hr (_hdev.comp hu) _htail (fun hf => by
          obtain ⟨c, hc, hth⟩ := _hthreshold hf
          exact ⟨c, hc, hu.eventually hth⟩)
      change Good u
      exact ⟨tendsto_nonleaf_prefix_bad_of_bridgeLimit (fun j => p (u j)) (hs.comp hu)
        (hu.eventually hNpos) (fun j => hex (u j)) hpath, hq, hm⟩
    · let z := u ∘ v
      exact ⟨v, fixed_length_condensation_along b hbTail hfixed (hs.comp (hu.comp hv))
        (fun j => hex (z j)) (fun j => hp (z j))⟩
  have hres : ∀ η > 0, Tendsto (fun j => (p j).toOuterMeasure
      {a | ¬ NonleafPrefixBound a μ (s j) η}) atTop (𝓝 0) := by
    intro η hη
    apply tendsto_of_subseq_tendsto
    intro u hu
    obtain ⟨v, hv⟩ := sample u hu
    exact ⟨v, hv.1 η hη⟩
  have hq : RowConvergesInProbability p
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 := by
    intro η hη
    apply tendsto_of_subseq_tendsto
    intro u hu
    obtain ⟨v, hv⟩ := sample u hu
    exact ⟨v, hv.2.1 η hη⟩
  have hm : RowConvergesInProbability p
      (fun j a => (bridgeMaximum a : ℝ) / positiveRowScale (s j - 1)) 1 := by
    intro η hη
    apply tendsto_of_subseq_tendsto
    intro u hu
    obtain ⟨v, hv⟩ := sample u hu
    exact ⟨v, hv.2.2 η hη⟩
  have hKlt := hNpos.mono (fun _ hj => Nat.sub_pos_iff_lt.mp hj)
  exact ⟨hs.eventually_gt_atTop 0, excursion_path_of_prefix_control h _hn hp hs hs' hres
      (fun _ hη => tendsto_mask_bad _hn (fun j => (h j).2.1) hδ hs (fun j => rfl) hvan hη),
    excursion_statistics_of_nonleaf h hp hKlt hs hvan hq hm⟩

end BiconditionedTreesMaps
