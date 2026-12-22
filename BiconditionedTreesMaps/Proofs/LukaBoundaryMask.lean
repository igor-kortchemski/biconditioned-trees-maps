module

public import BiconditionedTreesMaps.Defs.TreesCoding
public import BiconditionedTreesMaps.Defs.WalksIIRegimes
public import BiconditionedTreesMaps.Proofs.BulkLLT
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussian
import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointWeights
import Mathlib.Probability.Moments.Variance

/-! The bulk Brownian-bridge limit and its square-sum companion. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal BigOperators
open BGW.Probability BGW.Probability.RandomWalk BGW.Probability.BridgeConvergence
open BGW.Skorokhod

namespace BiconditionedTreesMaps.LukaBoundaryMask

open BiconditionedTreesMaps.BulkLLT


private theorem tsum_eq_shift {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    {f : ℕ → A} (i : ℕ) (hz : ∀ k < i, f k = 0) : ∑' k, f k = ∑' k, f (k + i) := by
  symm
  apply Function.Injective.tsum_eq (g := fun k : ℕ => k + i) (by
    intro k l h
    exact Nat.add_right_cancel h)
  intro k hk
  have hi : i ≤ k := by
    by_contra! h
    exact hk (hz k h)
  exact ⟨k - i, Nat.sub_add_cancel hi⟩

private noncomputable def dropSteps (p : PMF ℕ) (i : ℕ) (hz : ∀ k < i, p k = 0) : PMF ℕ :=
  ⟨fun k => p (k + i), by
    have he := (tsum_eq_shift i hz).symm.trans p.tsum_coe
    exact he ▸ ENNReal.summable.hasSum⟩

private theorem map_add_dropSteps (p : PMF ℕ) (i : ℕ) (hz : ∀ k < i, p k = 0) :
    (dropSteps p i hz).map (fun k => k + i) = p := by
  ext k
  rw [PMF.map_apply]
  by_cases hk : i ≤ k
  · rw [tsum_eq_single (k - i)]
    · rw [ite_eq_left (Nat.sub_add_cancel hk).symm]
      change p (k - i + i) = p k
      rw [Nat.sub_add_cancel hk]
    · intro a ha
      rw [ite_eq_right (by omega)]
  · rw [hz k (by omega)]
    trans ∑' _ : ℕ, (0 : ℝ≥0∞)
    · exact tsum_congr fun a => ite_eq_right (by omega)
    · exact tsum_zero

private theorem stepIntegerMeasure_map_add (p q : PMF ℕ) (i : ℕ)
    (hp : q.map (fun k => k + i) = p) :
    (stepIntegerMeasure q).map (fun z => z + (i : ℤ)) = stepIntegerMeasure p := by
  unfold stepIntegerMeasure
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    ← hp, ← PMF.toMeasure_map _ q (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1

private theorem sumMeasureZ_map (p q : PMF ℕ) (i n : ℕ)
    (hp : q.map (fun k => k + i) = p) :
    sumMeasureZ p n = (sumMeasureZ q n).map (fun z => z + (n : ℤ) * i) := by
  have bulkP : IsProbabilityMeasure (stepIntegerMeasure p) := by
    unfold stepIntegerMeasure
    infer_instance
  have bulkQ : IsProbabilityMeasure (stepIntegerMeasure q) := by
    unfold stepIntegerMeasure
    infer_instance
  change intWalk (stepIntegerMeasure p) n = (intWalk (stepIntegerMeasure q) n).map _
  rw [← map_sum_pi_eq_intWalk, ← map_sum_pi_eq_intWalk, ← stepIntegerMeasure_map_add p q i hp,
    ← Measure.pi_map_pi (fun _ : Fin n => (measurable_of_countable _).aemeasurable),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext z
  simp [Finset.sum_add_distrib]

private theorem sumMeasureZ_map_atom (p q : PMF ℕ) (i n : ℕ) (z : ℤ)
    (hp : q.map (fun k => k + i) = p) :
    sumMeasureZ p n {z} = sumMeasureZ q n {z - (n : ℤ) * i} := by
  rw [sumMeasureZ_map p q i n hp, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  congr 1
  ext a
  simp only [mem_preimage, mem_singleton_iff]
  omega

private theorem exp_dropSteps {p : PMF ℕ} {i : ℕ} {hz : ∀ k < i, p k = 0} (t : ℝ)
    (hs : Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (p k).toReal)) :
    Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (dropSteps p i hz k).toReal) := by
  have h := ((summable_nat_add_iff i).2 hs).mul_left (Real.exp (-(t * i)))
  convert h using 1
  funext k
  change _ = Real.exp (-(t * i)) * (Real.exp (t * ((k + i : ℕ) : ℝ)) * (p (k + i)).toReal)
  rw [← mul_assoc, ← Real.exp_add]
  push_cast
  ring_nf
  rfl

private theorem tilt_zero_below (p : PMF ℕ) (i : ℕ) (hz : ∀ k < i, p k = 0)
    (t : ℝ) (hs : Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (p k).toReal)) :
    ∀ k < i, tiltedStepLaw p t hs k = 0 := by
  intro k hk
  by_contra hn
  exact (tiltedStepLaw_ne_zero_iff p t hs k).mp hn (hz k hk)

private theorem tilt_dropSteps (p : PMF ℕ) (i : ℕ) (hz : ∀ k < i, p k = 0) (t : ℝ)
    (hs : Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (p k).toReal)) :
    tiltedStepLaw (dropSteps p i hz) t (exp_dropSteps t hs) =
      dropSteps (tiltedStepLaw p t hs) i (tilt_zero_below p i hz t hs) := by
  let q := dropSteps p i hz
  have hmass : tiltMass p t = Real.exp (t * i) * tiltMass q t := by
    unfold tiltMass
    rw [tsum_eq_shift (f := fun k : ℕ => Real.exp (t * (k : ℝ)) * (p k).toReal) i (fun k hk => by simp [hz k hk]), ← tsum_mul_left]
    apply tsum_congr
    intro k
    change Real.exp (t * ((k + i : ℕ) : ℝ)) * (p (k + i)).toReal =
      Real.exp (t * i) * (Real.exp (t * k) * (p (k + i)).toReal)
    push_cast
    rw [mul_add, Real.exp_add]
    ring
  apply PMF.ext
  intro k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  change (tiltedStepLaw q t (exp_dropSteps t hs) k).toReal =
    (tiltedStepLaw p t hs (k + i)).toReal
  rw [tiltedStepLaw_apply_toReal, tiltedStepLaw_apply_toReal, hmass]
  change Real.exp (t * (k : ℝ)) * (p (k + i)).toReal / tiltMass q t =
    Real.exp (t * ((k + i : ℕ) : ℝ)) * (p (k + i)).toReal /
      (Real.exp (t * i) * tiltMass q t)
  push_cast
  rw [mul_add, Real.exp_add]
  field_simp [(tiltMass_pos_of_pmf q t (exp_dropSteps t hs)).ne', (Real.exp_pos _).ne']

private theorem expNeighborhood_dropSteps {p : PMF ℕ} {i : ℕ} {hz : ∀ k < i, p k = 0}
    {η : ℝ} (he : HasExponentialMomentNeighborhood p η) :
    HasExponentialMomentNeighborhood (dropSteps p i hz) η :=
  ⟨he.1, fun t ht => exp_dropSteps t (he.2 t ht)⟩

private theorem summable_rawMoment (p : PMF ℕ) {η : ℝ}
    (he : HasExponentialMomentNeighborhood p η) (r : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ r * (p k).toReal) := by
  apply ((he.2 η ⟨by linarith [he.1], le_rfl⟩).mul_left
    (polynomialExpFactor r η)).of_nonneg_of_le
  · intro k
    positivity
  · intro k
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (polynomial_mul_exp_le r he.1 k) ENNReal.toReal_nonneg

private theorem integrable_integer_sq (p : PMF ℕ) {η : ℝ}
    (he : HasExponentialMomentNeighborhood p η) :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure p) := by
  rw [stepIntegerMeasure, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  have hs := summable_rawMoment p he 2
  rw [← Measure.sum_smul_dirac p.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  apply integrable_sum_dirac (fun k => PMF.apply_ne_top p k)
  simpa only [Function.comp_def, Int.cast_natCast, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)), mul_comm] using hs

private theorem mean_map_add (p q : PMF ℕ) (i : ℕ) (hp : q.map (fun k => k + i) = p)
    (hpe : ∃ η, HasExponentialMomentNeighborhood p η)
    (hqe : ∃ η, HasExponentialMomentNeighborhood q η) :
    stepMean p = stepMean q + i := by
  have bulkQ : IsProbabilityMeasure (stepIntegerMeasure q) := by
    unfold stepIntegerMeasure
    infer_instance
  have hqi : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure q) := by
    obtain ⟨η, he⟩ := hqe
    exact ((memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).2 (integrable_integer_sq q he)).integrable
      (by norm_num)
  rw [stepMean_eq_randomWalkMean p hpe, stepMean_eq_randomWalkMean q hqe]
  change mean (stepIntegerMeasure p) = mean (stepIntegerMeasure q) + _
  rw [← stepIntegerMeasure_map_add p q i hp]
  unfold mean
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_add, Int.cast_natCast]
  rw [integral_add hqi (integrable_const _)]
  simp

private theorem variance_map_add (p q : PMF ℕ) (i : ℕ) (hp : q.map (fun k => k + i) = p)
    (hpe : ∃ η, HasExponentialMomentNeighborhood p η)
    (hqe : ∃ η, HasExponentialMomentNeighborhood q η) :
    stepVariance p = stepVariance q := by
  rw [stepVariance_eq_randomWalkVariance p hpe, stepVariance_eq_randomWalkVariance q hqe]
  change BGW.Probability.RandomWalk.variance (stepIntegerMeasure p) = BGW.Probability.RandomWalk.variance (stepIntegerMeasure q)
  have he := mean_map_add p q i hp hpe hqe
  rw [stepMean_eq_randomWalkMean p hpe, stepMean_eq_randomWalkMean q hqe] at he
  change mean (stepIntegerMeasure p) = mean (stepIntegerMeasure q) + _ at he
  unfold BGW.Probability.RandomWalk.variance
  rw [he, ← stepIntegerMeasure_map_add p q i hp,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  push_cast
  ring



/-- Translate by the least support point to apply the Fourier estimates with an atom at zero.
Translating the atom and the row mean by the same amount preserves the centered error on all of
`ℤ`. -/
private theorem triangular_of_spanOne (p : PMF ℕ) (t : ℕ → ℝ)
    (hspan : HasSpan (stepIntegerMeasure p) 1)
    (he : ∃ η, HasExponentialMomentNeighborhood p η)
    (ht : Tendsto t atTop (𝓝 0))
    (hs : ∀ n, Summable (fun k : ℕ => Real.exp (t n * (k : ℝ)) * (p k).toReal))
    (heRow : ∀ n, ∃ η, HasExponentialMomentNeighborhood (tiltedStepLaw p (t n) (hs n)) η)
    {σ : ℝ} (hσ : 0 < σ) (hv : stepVariance p = σ ^ 2) :
    UniformTriangularGaussianLLT (movingStepLaw p t hs) σ := by
  let i := sInf {k : ℕ | p k ≠ 0}
  have hw : {k : ℕ | p k ≠ 0}.Nonempty := by
    by_contra h
    have hz (k : ℕ) : p k = 0 := by
      by_contra hk
      exact h ⟨k, hk⟩
    simpa [hz] using p.tsum_coe
  have hi : p i ≠ 0 := Nat.sInf_mem hw
  have hz : ∀ k < i, p k = 0 := by
    intro k hk
    by_contra h
    exact hk.not_ge (Nat.sInf_le (show k ∈ {k : ℕ | p k ≠ 0} from h))
  let q := dropSteps p i hz
  have hq0 : q 0 ≠ 0 := by
    change p (0 + i) ≠ 0
    simpa using hi
  have hqspan : HasSpan (stepIntegerMeasure q) 1 := by
    rw [weightSpanOne_iff_hasSpan] at hspan ⊢
    intro d a hd
    apply hspan d (a + i)
    intro k hk
    have hik : i ≤ k := Nat.sInf_le (show k ∈ {k : ℕ | p k ≠ 0} from hk)
    have hqk : q (k - i) ≠ 0 := by
      change p (k - i + i) ≠ 0
      rwa [Nat.sub_add_cancel hik]
    convert hd (k - i) hqk using 1
    rw [Nat.cast_sub hik]
    ring
  have hqe : ∃ η, HasExponentialMomentNeighborhood q η := by
    obtain ⟨η, hη⟩ := he
    exact ⟨η, expNeighborhood_dropSteps hη⟩
  have hqv := (variance_map_add p q i (map_add_dropSteps p i hz) he hqe).symm.trans hv
  have hl : UniformTriangularGaussianLLT (movingStepLaw q t
      (fun n => exp_dropSteps (t n) (hs n))) σ :=
    triangularGaussianLLT_spanOne q t hq0 hqspan hqe ht
    (fun n => exp_dropSteps (t n) (hs n)) hσ hqv
  intro δ T hδ hT ε hε
  filter_upwards [hl hδ hT ε hε] with n hn k hk hkn z
  let pn := tiltedStepLaw p (t n) (hs n)
  let qn := tiltedStepLaw q (t n) (exp_dropSteps (t n) (hs n))
  have hqn : qn = dropSteps pn i (tilt_zero_below p i hz (t n) (hs n)) :=
    tilt_dropSteps p i hz _ _
  have hmap : qn.map (fun k => k + i) = pn := by
    rw [hqn, map_add_dropSteps]
  have hqne : ∃ η, HasExponentialMomentNeighborhood qn η := by
    obtain ⟨η, hη⟩ := heRow n
    exact ⟨η, hqn ▸ expNeighborhood_dropSteps hη⟩
  have hmn := mean_map_add pn qn i hmap (heRow n) hqne
  have ha := hn k hk hkn (z - (k : ℤ) * i)
  unfold triangularLLTError at ha ⊢
  change |Real.sqrt (n : ℝ) * (sumMeasureZ pn k {z}).toReal -
    normalDensity _ (((z : ℝ) - (k : ℝ) * stepMean pn) / Real.sqrt n)| < ε
  rw [sumMeasureZ_map_atom pn qn i k z hmap, hmn]
  have hc : (z : ℝ) - (k : ℝ) * (stepMean qn + i) =
      ((z - (k : ℤ) * i : ℤ) : ℝ) - (k : ℝ) * stepMean qn := by
    push_cast
    ring
  rw [hc]
  exact ha


open BGW.Probability

private noncomputable def interiorWeights (w : ℕ → ℝ≥0) (b : ℝ) (hb : 0 < b) : ℕ → ℝ≥0 :=
  WeightedBridge.tilt w 1 ⟨b, hb.le⟩

private theorem interiorWeights_real (w : ℕ → ℝ≥0) (b : ℝ) (hb : 0 < b) (k : ℕ) :
    (interiorWeights w b hb k : ℝ) = (w k : ℝ) * b ^ k := by
  let q : ℝ≥0 := ⟨b, hb.le⟩
  change ((1 * q ^ k * w k : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_pow, one_mul]
  exact mul_comm _ _

private theorem interiorWeights_mass_ne_top {w : ℕ → ℝ≥0} {b : ℝ} (hb : InteriorTilt w b) :
    WeightedBridge.stepTotalMass (interiorWeights w b hb.1) ≠ ⊤ := by
  apply ENNReal.tsum_coe_ne_top_iff_summable.mpr
  apply NNReal.summable_coe.mp
  simpa only [interiorWeights_real] using summable_weight_pow w hb.1 hb.2

private theorem interiorWeights_mass_ne_zero {w : ℕ → ℝ≥0} (hs : WeightSpanOne w)
    {b : ℝ} (hb : InteriorTilt w b) :
    WeightedBridge.stepTotalMass (interiorWeights w b hb.1) ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_pos_weight_of_weightSpanOne hs
  intro h
  have he : interiorWeights w b hb.1 k = 0 :=
    ENNReal.coe_eq_zero.mp (ENNReal.tsum_eq_zero.mp h k)
  have heR : (interiorWeights w b hb.1 k : ℝ) = 0 := by rw [he, NNReal.coe_zero]
  rw [interiorWeights_real] at heR
  exact (mul_pos (NNReal.coe_pos.mpr hk) (pow_pos hb.1 _)).ne' heR

private noncomputable def interiorLaw (w : ℕ → ℝ≥0) (hs : WeightSpanOne w) (b : ℝ)
    (hb : InteriorTilt w b) : PMF ℕ :=
  WeightedBridge.normalizedStepLaw (interiorWeights w b hb.1)
    (interiorWeights_mass_ne_zero hs hb) (interiorWeights_mass_ne_top hb)

private theorem interiorLaw_real {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) (k : ℕ) :
    (interiorLaw w hs b hb k).toReal = (w k : ℝ) * b ^ k / (weightPGF w b).re := by
  rw [interiorLaw, WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div, weightPGF_re_eq_tsum]
  unfold WeightedBridge.stepTotalMass
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top)]
  simp only [ENNReal.coe_toReal, interiorWeights_real]

private theorem interiorLaw_span {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) : HasSpan (stepIntegerMeasure (interiorLaw w hs b hb)) 1 := by
  apply (weightSpanOne_iff_hasSpan _).2
  intro d a hd
  apply hs d a
  intro k hk
  apply hd k
  have hp : 0 < (weightPGF w b).re := weightPGF_re_pos w hb.1 hb.2
    (exists_pos_weight_of_weightSpanOne hs)
  intro h
  have hz := interiorLaw_real hs hb k
  rw [h, ENNReal.toReal_zero] at hz
  exact (div_pos (mul_pos (NNReal.coe_pos.mpr hk) (pow_pos hb.1 _)) hp).ne' hz.symm

private theorem interiorLaw_rawMoment {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) (r : ℕ) :
    stepRawMoment (interiorLaw w hs b hb) r =
      (∑' k : ℕ, (k : ℝ) ^ r * (w k : ℝ) * b ^ k) / (weightPGF w b).re := by
  unfold stepRawMoment
  simp_rw [interiorLaw_real hs hb, ← mul_div_assoc]
  rw [tsum_div_const]
  exact congrArg (fun x : ℝ => x / (weightPGF w b).re) (tsum_congr fun k => by ring)

private theorem interiorLaw_mean {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) :
    stepMean (interiorLaw w hs b hb) = tiltMean w b := by
  rw [← stepRawMoment_one, interiorLaw_rawMoment hs hb 1, tiltMean, weightPGF_re_eq_tsum]
  simp only [pow_one]

private theorem interiorLaw_exp_apply {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) (t : ℝ) (k : ℕ) :
    Real.exp (t * (k : ℝ)) * (interiorLaw w hs b hb k).toReal =
      (w k : ℝ) * (b * Real.exp t) ^ k / (weightPGF w b).re := by
  rw [interiorLaw_real hs hb, mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]
  ring

private theorem interiorLaw_exp {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) :
    ∃ η, HasExponentialMomentNeighborhood (interiorLaw w hs b hb) η := by
  obtain ⟨r, hr, hrρ⟩ := exists_between_lt_weightRadius w hb.1 hb.2
  let η := Real.log (r / b)
  have hη : 0 < η := Real.log_pos (by rwa [lt_div_iff₀ hb.1, one_mul])
  refine ⟨η, hη, fun t ht => ?_⟩
  have hle : b * Real.exp t ≤ r := by
    have hex := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hb.1.le
    rwa [Real.exp_log (div_pos (hb.1.trans hr) hb.1), mul_div_cancel₀ _ hb.1.ne'] at hex
  simp_rw [interiorLaw_exp_apply hs hb]
  exact (summable_weight_pow w (mul_pos hb.1 (Real.exp_pos _))
    ((ENNReal.ofReal_le_ofReal hle).trans_lt hrρ)).div_const _

private theorem interiorLaw_tilt {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b B : ℝ}
    (hb : InteriorTilt w b) (hB : InteriorTilt w B) :
    let t := Real.log B - Real.log b
    ∃ ht : Summable (fun k : ℕ => Real.exp (t * (k : ℝ)) * (interiorLaw w hs b hb k).toReal),
      tiltedStepLaw (interiorLaw w hs b hb) t ht = interiorLaw w hs B hB := by
  dsimp only
  let t := Real.log B - Real.log b
  have htB : b * Real.exp t = B := by
    dsimp [t]
    rw [Real.exp_sub, Real.exp_log hB.1, Real.exp_log hb.1, mul_div_cancel₀ _ hb.1.ne']
  have he (k : ℕ) : Real.exp (t * (k : ℝ)) * (interiorLaw w hs b hb k).toReal =
      (w k : ℝ) * B ^ k / (weightPGF w b).re := by
    rw [interiorLaw_exp_apply hs hb, htB]
  have hsum : Summable
      (fun k : ℕ => Real.exp (t * (k : ℝ)) * (interiorLaw w hs b hb k).toReal) := by
    simp_rw [he]
    exact (summable_weight_pow w hB.1 hB.2).div_const _
  refine ⟨hsum, ?_⟩
  apply PMF.ext
  intro k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [tiltedStepLaw_apply_toReal, interiorLaw_real hs hB, he]
  have hmass : tiltMass (interiorLaw w hs b hb) t =
      (weightPGF w B).re / (weightPGF w b).re := by
    unfold tiltMass
    simp_rw [he]
    rw [tsum_div_const, weightPGF_re_eq_tsum w B]
  rw [hmass, div_div_div_cancel_right₀]
  exact (weightPGF_re_pos w hb.1 hb.2 (exists_pos_weight_of_weightSpanOne hs)).ne'


/-- The library's bulk bridge assembly with the span-one triangular LLT supplied directly. -/
private theorem bulkMovingBridge_tendsto_of_LLT (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (m n))
    (hLLT : UniformTriangularGaussianLLT (movingStepLaw μ θ hθsum) σ) :
    Tendsto (fun n => movingBridgeLaw μ m (bulkNorm σ) n (hpos n)) atTop
      (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  have hB (n : ℕ) (hn : 1 ≤ n) : bulkNorm σ n ≠ 0 := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  apply tendsto_of_prefixLaw_tendsto
  · intro a ha
    exact tendsto_prefixLaw_of_withDensity
      (fun n => movingWalkLaw (movingStepLaw μ θ hθsum) m (bulkNorm σ) n)
      (fun n => movingBridgeLaw μ m (bulkNorm σ) n (hpos n))
      ((BGW.ContinuumTrees.BrownianD.wienerD 1 1).map (driftPath (lambda / σ)))
      (BGW.ContinuumTrees.BrownianD.bridgeD 1) ha
      (fun n => movingPrefixDensity (movingStepLaw μ θ hθsum) m (bulkNorm σ) n a)
      (gaussianPrefixDensity 1 (lambda / σ) a)
      (movingWalkLaw_tendsto μ θ m hμexp hθ hθsum hσ hvar hend)
      (driftWiener_ae_continuousAt (lambda / σ) a ha.2.le)
      (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact movingBridgeLaw_prefix_withDensity μ θ m hθsum hσ ha n (hpos n) (hB n hn))
      (driftWiener_prefix_withDensity (σ := σ) (lambda := lambda) ha)
      (fun n => measurable_movingPrefixDensity _ m _ n a)
      (measurable_gaussianPrefixDensity 1 (lambda / σ) a)
      (fun hx => tendsto_movingPrefixDensity_of_LLT hσ hLLT
        (tendsto_stepMean_movingStepLaw μ θ hμexp hθ hθsum) hend ha hx)
      (exists_movingPrefixDensity_bound_of_LLT hσ hLLT hend ha)
  · intro ε η hε hη
    have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨C, hC⟩ := exists_movingPrefixDensity_bound_of_LLT hσ hLLT hend ha
    exact movingBridge_terminalWindow_of_bound μ θ m hμexp hθ hθsum hσ hvar hend hpos ha
      ⟨C, hC.mono fun _ hn x => (hn x).2⟩ hε hη
  · intro ε η hε hη
    exact brownianBridge_terminalWindow hε hη

/-- Row-wise variance norming for the span-one bulk bridge assembly. -/
private theorem bulkMovingBridge_tendsto_movingVariance_of_LLT
    (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (m n))
    (hLLT : UniformTriangularGaussianLLT (movingStepLaw μ θ hθsum) σ) :
    Tendsto (fun n => movingBridgeLaw μ m
      (fun k => bulkNorm (Real.sqrt (stepVariance (movingStepLaw μ θ hθsum k))) k) n (hpos n))
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  have hbase := bulkMovingBridge_tendsto_of_LLT μ θ m hμexp hθ hθsum hσ hvar hend hpos hLLT
  refine (tendsto_map_mulPath hbase
    (tendsto_bulkNorm_div_movingVariance μ θ hμexp hθ hθsum hσ hvar)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hB : bulkNorm σ n ≠ 0 := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact movingBridgeLaw_map_mulPath μ m (bulkNorm σ)
    (fun k => bulkNorm (Real.sqrt (stepVariance (movingStepLaw μ θ hθsum k))) k) (hpos n) hB


/-- Matched interior tilts give the original weighted bridge path limit. -/
private theorem bulkPathTransfer (w : ℕ → ℝ≥0) (x : ℕ → ℕ)
    (h : CompatibleBridges w x) (hs : WeightSpanOne w) {b : ℝ} (hb : InteriorTilt w b)
    {B : ℕ → ℝ} (hB : ∀ n, InteriorTilt w (B n)) (hmatch : MatchesEndpoint w x B)
    (hlim : Tendsto B atTop (𝓝 b)) :
    BridgePathLimit w x h (fun n => Real.sqrt ((n : ℝ) * tiltedVariance w b))
      (BGW.ContinuumTrees.BrownianD.bridgeD 1) := by
  let μ := interiorLaw w hs b hb
  let t (n : ℕ) := Real.log (B n) - Real.log b
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (hlim.log hb.1.ne').sub_const (Real.log b)
  have he (n : ℕ) := interiorLaw_tilt hs hb (hB n)
  choose hsum htilt using he
  have hN (n : ℕ) : movingStepLaw μ t hsum n = interiorLaw w hs (B n) (hB n) := htilt n
  have hspan : HasSpan (stepIntegerMeasure μ) 1 := interiorLaw_span hs hb
  obtain ⟨η, hη⟩ := interiorLaw_exp hs hb
  have heRow (n : ℕ) : ∃ η, HasExponentialMomentNeighborhood (tiltedStepLaw μ (t n) (hsum n)) η := by
    change ∃ η, HasExponentialMomentNeighborhood (movingStepLaw μ t hsum n) η
    rw [hN]
    exact interiorLaw_exp hs (hB n)
  have hvarRaw : stepVariance μ = tiltedVariance w b := by
    rw [stepVariance, ← stepRawMoment_two, interiorLaw_rawMoment hs hb, interiorLaw_mean hs hb]
    rfl
  have hvar : 0 < stepVariance μ := by
    rw [stepVariance_eq_randomWalkVariance μ ⟨η, hη⟩]
    exact variance_pos_of_span_one (integrable_integer_sq μ hη) hspan
  let σ := Real.sqrt (tiltedVariance w b)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (hvarRaw ▸ hvar)
  have hv : stepVariance μ = σ ^ 2 := hvarRaw.trans (Real.sq_sqrt (hvarRaw ▸ hvar.le)).symm
  have hLLT : UniformTriangularGaussianLLT (movingStepLaw μ t hsum) σ :=
    triangular_of_spanOne μ t hspan ⟨η, hη⟩ ht hsum heRow hσ hv
  have hend : Tendsto
      (fun n => ((x n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ t hsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmatch, eventually_gt_atTop (0 : ℕ)] with n hm hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hN, interiorLaw_mean hs (hB n), hm.2, endpointRate,
      max_eq_left (by omega : 1 ≤ n)]
    field_simp [hnR]
    ring
  have hpos (n : ℕ) : 0 < WeightedBridge.normalizer (stepWeights μ) n (x n) := by
    exact (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w (q := ⟨b, hb.1.le⟩) zero_lt_one
      hb.1 (interiorWeights_mass_ne_zero hs hb) (interiorWeights_mass_ne_top hb)
      n (x n)).2 (h n)
  have hpath := bulkMovingBridge_tendsto_of_LLT μ t x ⟨η, hη⟩ ht hsum hσ hv hend hpos hLLT
  have hscale (n : ℕ) (hn : 0 < n) :
      positiveRowScale (Real.sqrt ((n : ℝ) * tiltedVariance w b)) = bulkNorm σ n := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt ((n : ℝ) * tiltedVariance w b) :=
      Real.sqrt_pos.mpr (mul_pos hnR (hvarRaw ▸ hvar))
    rw [positiveRowScale, ite_eq_left hs, bulkNorm_eq_mul_sqrt hσ,
      Real.sqrt_mul (Nat.cast_nonneg n), mul_comm]
  refine ⟨(eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
    Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hn) (hvarRaw ▸ hvar)), hpath.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change movingBridgeLaw (interiorLaw w hs b hb) x (bulkNorm σ) n _ = _
  calc
    movingBridgeLaw (interiorLaw w hs b hb) x (bulkNorm σ) n _ =
        weightedMovingBridgeLaw w x (bulkNorm σ) n (h n) :=
      movingBridgeLaw_normalizedTiltAt w ⟨b, hb.1.le⟩ hb.1
        (interiorWeights_mass_ne_zero hs hb) (interiorWeights_mass_ne_top hb)
        x (bulkNorm σ) n (h n)
    _ = weightedMovingBridgeLaw w x
        (fun j => positiveRowScale (Real.sqrt ((j : ℝ) * tiltedVariance w b))) n (h n) := by
      unfold weightedMovingBridgeLaw
      apply ProbabilityMeasure.toMeasure_injective
      dsimp only
      simp only [hscale n hn]


/-- Positivity of the variance at an interior tilt under span one. -/
private theorem tiltedVariance_pos {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b : ℝ}
    (hb : InteriorTilt w b) : 0 < tiltedVariance w b := by
  let μ := interiorLaw w hs b hb
  obtain ⟨η, hη⟩ := interiorLaw_exp hs hb
  have hvarRaw : stepVariance μ = tiltedVariance w b := by
    rw [stepVariance, ← stepRawMoment_two, interiorLaw_rawMoment hs hb, interiorLaw_mean hs hb]
    rfl
  rw [← hvarRaw, stepVariance_eq_randomWalkVariance μ ⟨η, hη⟩]
  exact variance_pos_of_span_one (integrable_integer_sq μ hη) (interiorLaw_span hs hb)

/-- Rescale a per-step square concentration by a fixed positive variance. -/
private theorem rescaleBridgeSquareLimit {w : ℕ → ℝ≥0} {x : ℕ → ℕ}
    (h : CompatibleBridges w x) {V R : ℝ} (hV : 0 < V)
    (hs : BridgeSquareLimit w x h (fun n => (n : ℝ)) R) :
    BridgeSquareLimit w x h (fun n => (n : ℝ) * V) (R / V) := by
  have hp : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * V :=
    (eventually_gt_atTop (0 : ℕ)).mono fun n hn => mul_pos (by exact_mod_cast hn) hV
  refine ⟨hp, fun δ hδ => ?_⟩
  apply (hs.2 (δ * V) (mul_pos hδ hV)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, positiveRowScale, ite_eq_left hnR,
    ite_eq_left (mul_pos hnR hV)]
  have hid : bridgeSquares a / ((n : ℝ) * V) - R / V =
      (bridgeSquares a / (n : ℝ) - R) / V := by
    field_simp [hnR.ne', hV.ne']
  rw [hid, abs_div, abs_of_pos hV, lt_div_iff₀ hV]

end BiconditionedTreesMaps.LukaBoundaryMask

namespace BiconditionedTreesMaps.LukaBoundaryMask

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Skorokhod Filter MeasureTheory
open scoped Topology ENNReal NNReal

/-- The binary mask weights have infinite radius. -/
lemma weightRadius_binaryMaskWeights : weightRadius binaryMaskWeights = ∞ := by
  apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  rw [FormalMultilinearSeries.ofScalars_eq_zero]
  simp [binaryMaskWeights, not_le.mpr (by omega : 1 < k)]

/-- The binary mask weights have span one. -/
lemma weightSpanOne_binaryMaskWeights : WeightSpanOne binaryMaskWeights := by
  intro d a hdiv
  have h0 : (d : ℤ) ∣ (0 : ℤ) - a := hdiv 0 (by simp [binaryMaskWeights])
  have h1 : (d : ℤ) ∣ (1 : ℤ) - a := hdiv 1 (by simp [binaryMaskWeights])
  have hsub : (d : ℤ) ∣ ((1 : ℤ) - a) - ((0 : ℤ) - a) := dvd_sub h1 h0
  have hd1 : (d : ℤ) ∣ (1 : ℤ) := by simpa using hsub
  exact_mod_cast hd1

private lemma summable_binaryMaskWeights_real (b : ℝ) :
    Summable (fun k : ℕ => (binaryMaskWeights k : ℝ) * b ^ k) := by
  apply summable_of_ne_finset_zero (s := {0, 1})
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hk2 : 2 ≤ k := by omega
  simp [binaryMaskWeights, not_le.mpr (by omega : 1 < k)]

private lemma summable_binaryMaskWeights_complex (b : ℂ) :
    Summable (fun k : ℕ => (binaryMaskWeights k : ℂ) * b ^ k) := by
  apply summable_of_ne_finset_zero (s := {0, 1})
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hk2 : 2 ≤ k := by omega
  simp [binaryMaskWeights, not_le.mpr (by omega : 1 < k)]

/-- The interior tilted mean of the binary mask weights. -/
lemma tiltMean_binaryMaskWeights (b : ℝ) :
    tiltMean binaryMaskWeights b = b / (1 + b) := by
  unfold tiltMean
  have hnum : (∑' k : ℕ, (k : ℝ) * (binaryMaskWeights k : ℝ) * b ^ k) = b := by
    rw [tsum_eq_single 1]
    · norm_num [binaryMaskWeights]
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [binaryMaskWeights, not_le.mpr (by omega : 1 < k)]
  have hden : (∑' k : ℕ, (binaryMaskWeights k : ℝ) * b ^ k) = 1 + b := by
    rw [← (summable_binaryMaskWeights_real b).sum_add_tsum_nat_add 2]
    have htail : (∑' j : ℕ, (binaryMaskWeights (j + 2) : ℝ) * b ^ (j + 2)) = 0 := by
      simp [binaryMaskWeights]
    rw [htail, add_zero]
    simp [binaryMaskWeights, Finset.sum_range_succ]
  rw [hnum, hden]

/-- The variance of the binary mask law at tilt `b`. -/
lemma tiltedVariance_binaryMaskWeights (b : ℝ) (hb1 : 1 + b ≠ 0) :
    tiltedVariance binaryMaskWeights b = b / (1 + b) ^ 2 := by
  unfold tiltedVariance tiltedRawSecond
  have hnum : (∑' k : ℕ, (k : ℝ) ^ 2 * (binaryMaskWeights k : ℝ) * b ^ k) = b := by
    rw [tsum_eq_single 1]
    · norm_num [binaryMaskWeights]
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [binaryMaskWeights, not_le.mpr (by omega : 1 < k)]
  have hden : (∑' k : ℕ, (binaryMaskWeights k : ℝ) * b ^ k) = 1 + b := by
    rw [← (summable_binaryMaskWeights_real b).sum_add_tsum_nat_add 2]
    have htail : (∑' j : ℕ, (binaryMaskWeights (j + 2) : ℝ) * b ^ (j + 2)) = 0 := by
      simp [binaryMaskWeights]
    rw [htail, add_zero]
    simp [binaryMaskWeights, Finset.sum_range_succ]
  have hpgf : weightPGF binaryMaskWeights (b : ℂ) = ((1 + b : ℝ) : ℂ) := by
    rw [weightPGF]
    rw [← (summable_binaryMaskWeights_complex (b : ℂ)).sum_add_tsum_nat_add 2]
    have htail : (∑' j : ℕ, (binaryMaskWeights (j + 2) : ℂ) * (b : ℂ) ^ (j + 2)) = 0 := by
      simp [binaryMaskWeights]
    rw [htail, add_zero]
    simp [binaryMaskWeights, Finset.sum_range_succ]
  rw [hnum, hpgf]
  have hreal : ((1 + b : ℝ) : ℂ).re = 1 + b := by simp
  rw [hreal, tiltMean_binaryMaskWeights]
  field_simp [hb1]
  ring

private lemma div_one_sub_div_one_add (q : ℝ) (hq : q ≠ 1) :
    (q / (1 - q)) / (1 + q / (1 - q)) = q := by
  have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have h2 : 1 + q / (1 - q) ≠ 0 := by
    intro h
    field_simp [h1] at h
    linarith
  field_simp [h1, h2]
  ring

/-- Proportional binary mask bridge path limit: if `K n / n → γ ∈ (0,1)`, the uniform
binary bridge of length `n` and endpoint `K n` converges at scale `√(n γ (1 - γ))` to the
standard Brownian bridge. -/
theorem binaryMask_pathLimit (K : ℕ → ℕ) (h : CompatibleBridges binaryMaskWeights K)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hrate : Tendsto (fun n => (K n : ℝ) / (n : ℝ)) atTop (𝓝 γ)) :
    BridgePathLimit binaryMaskWeights K h
      (fun n => Real.sqrt ((n : ℝ) * (γ * (1 - γ))))
      (BGW.ContinuumTrees.BrownianD.bridgeD 1) := by
  let b : ℝ := γ / (1 - γ)
  have h1γ : 1 - γ ≠ 0 := by linarith
  have hb0 : 0 < b := div_pos hγ0 (by linarith)
  have hbρ : ENNReal.ofReal b < weightRadius binaryMaskWeights := by
    rw [weightRadius_binaryMaskWeights]
    exact ENNReal.ofReal_lt_top
  have hb : InteriorTilt binaryMaskWeights b := ⟨hb0, hbρ⟩
  let B : ℕ → ℝ := fun n =>
    if 0 < K n ∧ K n < n then ((K n : ℝ) / (n : ℝ)) / (1 - (K n : ℝ) / (n : ℝ)) else 1
  have hmin : 0 < min γ (1 - γ) := lt_min hγ0 (by linarith)
  have hev : ∀ᶠ n : ℕ in atTop, 0 < K n ∧ K n < n ∧ (K n : ℝ) / (n : ℝ) < 1 := by
    filter_upwards [hrate.eventually (Metric.ball_mem_nhds γ hmin),
      eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hdist : |(K n : ℝ) / (n : ℝ) - γ| < min γ (1 - γ) := by
      simpa [Real.dist_eq] using hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hgt : (K n : ℝ) / (n : ℝ) > 0 := by
      have hle : min γ (1 - γ) ≤ γ := min_le_left _ _
      have := (abs_lt.mp hdist).1
      linarith
    have hlt : (K n : ℝ) / (n : ℝ) < 1 := by
      have hle : min γ (1 - γ) ≤ 1 - γ := min_le_right _ _
      have := (abs_lt.mp hdist).2
      linarith
    have hK0 : 0 < K n := by
      exact_mod_cast (div_pos_iff_of_pos_right hnR).mp hgt
    have hKlt : K n < n := by
      exact_mod_cast (div_lt_one hnR).mp hlt
    exact ⟨hK0, hKlt, hlt⟩
  have hB : ∀ n, InteriorTilt binaryMaskWeights (B n) := by
    intro n
    unfold B
    split_ifs with hn
    · refine ⟨?_, ?_⟩
      · apply div_pos
        · exact div_pos (by exact_mod_cast hn.1) (by exact_mod_cast (by omega : 0 < n))
        · have hK : (K n : ℝ) < (n : ℝ) := by exact_mod_cast hn.2
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have : (K n : ℝ) / (n : ℝ) < 1 := (div_lt_one hn0).2 hK
          linarith
      · rw [weightRadius_binaryMaskWeights]
        exact ENNReal.ofReal_lt_top
    · exact ⟨by norm_num, by rw [weightRadius_binaryMaskWeights]; exact ENNReal.ofReal_lt_top⟩
  have hmatch : MatchesEndpoint binaryMaskWeights K B := by
    filter_upwards [hev] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hK0 : 0 < K n := hn.1
    have hKn : K n < n := hn.2.1
    have hq : (K n : ℝ) / (n : ℝ) < 1 := hn.2.2
    have hqne : (K n : ℝ) / (n : ℝ) ≠ 1 := by linarith
    simp only [B, hK0, hKn, and_self, ↓reduceIte]
    refine ⟨by simpa only [B, hK0, hKn, and_self, ↓reduceIte] using hB n, ?_⟩
    rw [tiltMean_binaryMaskWeights, div_one_sub_div_one_add _ hqne, endpointRate,
      max_eq_left (by exact_mod_cast (by omega : 0 < n))]
  have hlim : Tendsto B atTop (𝓝 b) := by
    have hlim2 : Tendsto (fun n : ℕ => ((K n : ℝ) / (n : ℝ)) /
        (1 - (K n : ℝ) / (n : ℝ))) atTop (𝓝 b) :=
      hrate.div (tendsto_const_nhds.sub hrate) (by linarith)
    apply hlim2.congr'
    filter_upwards [hev] with n hn
    have hK0 : 0 < K n := hn.1
    have hKn : K n < n := hn.2.1
    simp only [B, hK0, hKn, and_self, ↓reduceIte]
  have hvar : tiltedVariance binaryMaskWeights b = γ * (1 - γ) := by
    have hb1 : 1 + b ≠ 0 := by
      dsimp [b]
      field_simp [h1γ]
      linarith
    rw [tiltedVariance_binaryMaskWeights b hb1]
    dsimp [b]
    field_simp [h1γ]
    ring
  have hpath := bulkPathTransfer binaryMaskWeights K h weightSpanOne_binaryMaskWeights hb hB hmatch hlim
  simpa only [hvar] using hpath

end BiconditionedTreesMaps.LukaBoundaryMask
