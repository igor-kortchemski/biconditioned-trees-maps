module

public import BiconditionedTreesMaps.Proofs.CondensationBasic
public import BGW.LocallyFinite.MaximumDeletion

/-!
# Bridge transport for condensation

Identification of the weighted bridge law with the product law conditioned on the exact
endpoint, and transfer between ordered maximum deletion and the Armendáriz–Loulakis
swap-and-drop map.
-/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.OneLargeJump BGW.Probability.WordStatistics BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal BigOperators

namespace BiconditionedTreesMaps.Condensation

/-- The step law `μ` as a measure on `ℕ`. -/
lemma stepIntegerMeasure_nat (μ : PMF ℕ) :
    stepIntegerMeasure μ = Measure.map (fun k : ℕ => (k : ℤ)) μ.toMeasure := rfl

lemma stepIntegerMeasure_nat_atom (μ : PMF ℕ) (k : ℕ) :
    (stepIntegerMeasure μ).real {(k : ℤ)} = (μ k).toReal := by
  rw [stepIntegerMeasure, Measure.real, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  have hpre : (fun k : ℕ => (k : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Int.ofNat_inj
  rw [hpre, PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k)]

lemma stepIntegerMeasure_lt_neg_one (μ : PMF ℕ) :
    stepIntegerMeasure μ {z : ℤ | z < -1} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  have hpre : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < -1} = ∅ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [hpre, measure_empty]


lemma pmf_toMeasure_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (a : α) : p.toMeasure {a} = p a :=
  PMF.toMeasure_apply_singleton p a (measurableSet_singleton a)

/-- The local regular-variation bundle of the boundary law from the condensation tail. -/
lemma boundary_isLocalRegVaryStepLaw {w : ℕ → ℝ≥0} {ρ : ℝ≥0} {β : ℝ}
    (bd : BoundaryStep w ρ) (htail : CondensationTail w ρ β) :
    ∃ L : ℝ → ℝ, BGW.Probability.OneLargeJump.IsLocalRegVaryStepLaw
      (stepIntegerMeasure (bd.law : PMF ℕ)) (β - 1) L := by
  obtain ⟨L, hLpos, hLmeas, hLslow, hLlim⟩ :=
    exists_slowlyVarying_of_regularlyVaryingSeq (by linarith [htail.1])
      (bd_law_regularlyVarying bd htail) (bd_law_eventually_pos bd htail)
  refine ⟨L, ?_, stepIntegerMeasure_lt_neg_one (bd.law : PMF ℕ), hLpos, hLmeas, hLslow, ?_⟩
  · linarith [htail.1]
  · have hlim : Tendsto (fun k : ℕ => (bd.law k).toReal /
        (L k / (k : ℝ) ^ (1 + (β - 1)))) atTop (𝓝 1) := by
      simpa [show 1 + (β - 1) = β by ring] using hLlim
    refine hlim.congr' ?_
    filter_upwards [] with k
    rw [stepIntegerMeasure_nat_atom]

/-- The product measure of the exact-endpoint set equals the bridge normalizer. -/
lemma pi_measure_sum_eq_normalizer (μ : PMF ℕ) (n x : ℕ) :
    (Measure.pi fun _ : Fin n => μ.toMeasure) {ω : Fin n → ℕ | ∑ i, ω i = x} =
      ENNReal.ofNNReal (WeightedBridge.normalizer (stepWeights μ) n x) := by
  classical
  let P : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n => μ.toMeasure
  let E : Set (Fin n → ℕ) := {ω | ∑ i, ω i = x}
  change P E = _
  have hsing : ∀ η : E, P {η.val} =
      ENNReal.ofNNReal (WeightedBridge.weight (stepWeights μ)
        (⟨η.val, η.property⟩ : WeightedBridge.Bridge n x)) := by
    intro η
    dsimp [P]
    rw [Measure.pi_singleton]
    dsimp [WeightedBridge.weight]
    rw [ENNReal.ofNNReal_finsetProd]
    apply Finset.prod_congr rfl
    intro i _
    rw [PMF.toMeasure_apply_singleton μ (η.val i) (measurableSet_singleton _)]
    simp only [stepWeights]
    exact (ENNReal.coe_toNNReal (PMF.apply_ne_top μ _)).symm
  have hsum : (∑' η : E, P {η.val}) =
      ENNReal.ofNNReal (WeightedBridge.normalizer (stepWeights μ) n x) := by
    let e : E ≃ WeightedBridge.Bridge n x :=
      { toFun := fun η => (⟨η.val, η.property⟩ : WeightedBridge.Bridge n x)
        invFun := fun p => ⟨p.val, p.property⟩
        left_inv := fun η => rfl
        right_inv := fun p => rfl }
    let F : WeightedBridge.Bridge n x → ℝ≥0∞ :=
      fun p => ENNReal.ofNNReal (WeightedBridge.weight (stepWeights μ) p)
    calc
      (∑' η : E, P {η.val}) = ∑' η : E, F (e η) := by
        apply tsum_congr
        intro η
        exact hsing η
      _ = ∑' p : WeightedBridge.Bridge n x, F p := e.tsum_eq F
      _ = ENNReal.ofNNReal (∑ p : WeightedBridge.Bridge n x,
          WeightedBridge.weight (stepWeights μ) p) := by
        rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
      _ = ENNReal.ofNNReal (WeightedBridge.normalizer (stepWeights μ) n x) := rfl
  rw [← hsum]
  have htsum := tsum_measure_preimage_singleton (μ := P) (s := E) (Set.to_countable E)
    (f := id) (fun η _ => measurableSet_singleton (η : Fin n → ℕ))
  rw [Set.preimage_id] at htsum
  exact htsum.symm

/-- The weighted bridge law on `Fin n → ℕ` is the product law conditioned on the endpoint. -/
lemma weightedLaw_map_val_eq_cond_pi (μ : PMF ℕ) (n x : ℕ)
    [MeasurableSpace (WeightedBridge.Bridge n x)]
    [MeasurableSingletonClass (WeightedBridge.Bridge n x)]
    (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n x) :
    (WeightedBridge.law (stepWeights μ) n x hpos).toMeasure.map
        (fun p : WeightedBridge.Bridge n x => p.val) =
      (Measure.pi fun _ : Fin n => μ.toMeasure)[|
        {ω : Fin n → ℕ | ∑ i, ω i = x}] := by
  classical
  let P : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n => μ.toMeasure
  let E : Set (Fin n → ℕ) := {ω | ∑ i, ω i = x}
  apply Measure.ext_of_singleton
  intro ω
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ω)]
  have hpre : (fun p : WeightedBridge.Bridge n x => p.val) ⁻¹' {ω} =
      if h : ∑ i, ω i = x then
        ({(⟨ω, h⟩ : WeightedBridge.Bridge n x)} : Set (WeightedBridge.Bridge n x)) else ∅ := by
    ext p
    by_cases h : ∑ i, ω i = x
    · simp only [h, ↓reduceDIte, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hp
        exact Subtype.ext hp
      · intro hp
        rw [hp]
    · simp only [h, ↓reduceDIte, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      constructor
      · intro hp
        exact h (by rw [← hp]; exact p.property)
      · intro hf
        exact hf.elim
  rw [hpre]
  have hnorm : P E = ENNReal.ofNNReal (WeightedBridge.normalizer (stepWeights μ) n x) :=
    pi_measure_sum_eq_normalizer μ n x
  by_cases hE : ∑ i, ω i = x
  · simp only [hE, ↓reduceDIte]
    have hωE : ω ∈ E := hE
    let q : WeightedBridge.Bridge n x := ⟨ω, hE⟩
    change (WeightedBridge.law (stepWeights μ) n x hpos).toMeasure {q} = P[|E] {ω}
    rw [pmf_toMeasure_singleton _ q, WeightedBridge.law_apply]
    rw [cond_apply (Set.to_countable E).measurableSet]
    rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hωE), Measure.pi_singleton]
    rw [hnorm, ENNReal.coe_div (ne_of_gt hpos)]
    dsimp [WeightedBridge.weight]
    rw [ENNReal.ofNNReal_finsetProd, div_eq_mul_inv, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [PMF.toMeasure_apply_singleton μ (q.val i) (measurableSet_singleton _)]
    simp only [stepWeights]
    exact ENNReal.coe_toNNReal (PMF.apply_ne_top μ (q.val i))
  · simp only [hE, ↓reduceDIte, measure_empty]
    change (0 : ℝ≥0∞) = P[|E] {ω}
    rw [cond_apply (Set.to_countable E).measurableSet]
    have hnot : ω ∉ E := hE
    rw [Set.inter_singleton_eq_empty.mpr hnot, measure_empty, mul_zero]

end BiconditionedTreesMaps.Condensation
