module

public import BiconditionedTreesMaps.Proofs.CondensationRotation
public import BGW.StableTrees.Attraction.Norming
public import BGW.StableTrees.Scalar.AbstractLocalLimit
public import BGW.Probability.WeakConvergence
public import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic

/-!
# Stable-regime condensation inputs

Concentration and tightness of centered sums at the stable scale, used to apply the
Armendáriz–Loulakis moderate-regime criterion.
-/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.OneLargeJump BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGW.Probability.WordStatistics BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.Scalar
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal BigOperators

namespace BiconditionedTreesMaps.Condensation

/-- The boundary law has span one. -/
lemma boundary_hasSpan {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    (hspan : WeightSpanOne w) : HasSpan (stepIntegerMeasure (bd.law : PMF ℕ)) 1 := by
  refine ⟨one_pos, ⟨0, ?_⟩, ?_⟩
  · filter_upwards with z
    exact one_dvd _
  · intro d hd
    obtain ⟨a, ha⟩ := hd
    apply hspan d a
    intro k hk
    have hne : (stepIntegerMeasure (bd.law : PMF ℕ)) {(k : ℤ)} ≠ 0 := by
      rw [stepIntegerMeasure]
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hpre : (fun k : ℕ => (k : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by
        ext j
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact Int.ofNat_inj
      rw [hpre]
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
      exact boundaryLaw_apply_ne_zero bd hk
    rw [ae_iff_of_countable] at ha
    exact ha (k : ℤ) hne

lemma not_isLatticeLaw_of_hasSpan_one {ν : Measure ℤ} (h : HasSpan ν 1) :
    ¬ IsLatticeLaw ν := by
  rintro ⟨b, d, hd, hbd⟩
  exact (not_le_of_gt hd) (Nat.le_of_dvd (by omega) (h.2.2 d ⟨b, hbd⟩))

lemma pi_real_sum_eq_intWalkProb (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) (k : ℤ) :
    (Measure.pi fun _ : Fin n => ν).real {z : Fin n → ℤ | ∑ i, z i = k} = intWalkProb ν n k := by
  rw [intWalkProb, BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic.intWalk_eq_map_sum ν n]
  rw [Measure.real, Measure.real, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton k)]
  congr 1

lemma pi_centered_real_Ioc_eq_intWalkProb (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) (x m : ℝ) :
    (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + (-m))).real
        {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc x (x + 1)} =
      intWalkProb ν n (⌊x + n * m⌋ + 1) := by
  let f : (Fin n → ℤ) → (Fin n → ℝ) := fun z i => (z i : ℝ) + (-m)
  have hf : Measurable f := measurable_of_countable _
  have hpi : (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + (-m))) =
      (Measure.pi fun _ : Fin n => ν).map f := by
    symm
    exact Measure.pi_map_pi (μ := fun _ : Fin n => ν)
      (f := fun _ : Fin n => fun z : ℤ => (z : ℝ) + (-m))
      (fun _ => (measurable_of_countable _).aemeasurable)
  have hpre : f ⁻¹' {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc x (x + 1)} =
      {z : Fin n → ℤ | ∑ i, z i = (⌊x + n * m⌋ + 1 : ℤ)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsum : ∑ i, f z i = ((∑ i, z i : ℤ) : ℝ) - n * m := by
      simp only [f, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum]
    let k : ℤ := ⌊x + n * m⌋ + 1
    have hk1 : x + n * m < (k : ℝ) := by
      dsimp [k]; push_cast; linarith [Int.lt_floor_add_one (x + n * m)]
    have hk2 : (k : ℝ) ≤ x + n * m + 1 := by
      dsimp [k]; push_cast; linarith [Int.floor_le (x + n * m)]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hlo' : (k : ℝ) - 1 < ((∑ i, z i : ℤ) : ℝ) := by linarith
      have hhi_lt : ((∑ i, z i : ℤ) : ℝ) < (k : ℝ) + 1 := by linarith
      have hlo'' : k - 1 < (∑ i, z i : ℤ) := by
        by_contra hnot
        have hle : (∑ i, z i : ℤ) ≤ k - 1 := by omega
        have hleR : ((∑ i, z i : ℤ) : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hle
        linarith
      have hhi'' : (∑ i, z i : ℤ) ≤ k := by
        by_contra hnot
        have hge : k + 1 ≤ (∑ i, z i : ℤ) := by omega
        have hgeR : (k : ℝ) + 1 ≤ ((∑ i, z i : ℤ) : ℝ) := by exact_mod_cast hge
        linarith
      omega
    · intro h
      rw [h]
      constructor <;> linarith
  rw [hpi]
  change (((Measure.pi fun _ : Fin n => ν).map f)
    ((fun y : Fin n → ℝ => ∑ i, y i) ⁻¹' Set.Ioc x (x + 1))).toReal = _
  rw [Measure.map_apply hf
    (measurableSet_Ioc.preimage (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i))]
  change ((Measure.pi fun _ : Fin n => ν) (f ⁻¹' {y : Fin n → ℝ |
    ∑ i, y i ∈ Set.Ioc x (x + 1)})).toReal = _
  rw [hpre]
  exact pi_real_sum_eq_intWalkProb ν n _

end BiconditionedTreesMaps.Condensation
