module

public import BiconditionedTreesMaps.Proofs.LukaLargeSpan
public import BiconditionedTreesMaps.Proofs.LargeBridge
public import BiconditionedTreesMaps.Proofs.LukaSmallRows
public import BiconditionedTreesMaps.Proofs.LukaSmallShuffle
public import BiconditionedTreesMaps.Proofs.LukaSmall
import Mathlib.Data.Nat.Sqrt

/-! Reindexed large-endpoint bridge limits and the complement binary mask. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.ContinuumTrees Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps

namespace LukaLarge

open LukaSmall

/-! ## Complement of a binary bridge -/

/-- Count zeros in a binary bridge. -/
private lemma sum_one_sub_eq_sub (m : ℕ) (l : Fin m → ℕ) (hl : ∀ i, l i ≤ 1) :
    (∑ i : Fin m, (1 - l i)) = m - ∑ i : Fin m, l i := by
  have hsum : (∑ i : Fin m, (1 - l i)) + ∑ i : Fin m, l i = m := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin m, (1 - l i) + l i = 1 := fun i => Nat.sub_add_cancel (hl i)
    simp [h1]
  omega

/-- Complementing each binary increment turns a bridge with `K` ones into one with `m - K` ones. -/
def complementBinaryBridge {m K : ℕ} (l : BinaryBridge m K) :
    BinaryBridge m (m - K) :=
  ⟨⟨fun i => 1 - l.1.val i, by
      rw [sum_one_sub_eq_sub m l.1.val l.2, l.1.property]⟩,
    fun i => Nat.sub_le 1 _⟩

theorem complementBinaryBridge_injective {m K : ℕ} :
    Function.Injective (complementBinaryBridge (m := m) (K := K)) := by
  intro l₁ l₂ h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hi := congrArg (fun l : BinaryBridge m (m - K) => l.1.val i) h
  simp only [complementBinaryBridge] at hi
  have h1 := l₁.2 i
  have h2 := l₂.2 i
  omega

theorem complementBinaryBridge_surjective {m K : ℕ} (hKm : K ≤ m) :
    Function.Surjective (complementBinaryBridge (m := m) (K := K)) := by
  intro l'
  have hsub : m - (m - K) = K := by omega
  let l : BinaryBridge m K :=
    ⟨⟨fun i => 1 - l'.1.val i, by
        rw [sum_one_sub_eq_sub m l'.1.val l'.2, l'.1.property, hsub]⟩,
      fun i => Nat.sub_le 1 _⟩
  refine ⟨l, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext i
  simp only [complementBinaryBridge, l]
  have hle := l'.2 i
  omega

/-- The inverse complement: a bridge with `m - K` ones becomes one with `K` ones. -/
def complementToK {m K : ℕ} (hKm : K ≤ m) (l' : BinaryBridge m (m - K)) :
    BinaryBridge m K :=
  ⟨⟨fun i => 1 - l'.1.val i, by
      rw [sum_one_sub_eq_sub m l'.1.val l'.2, l'.1.property]
      omega⟩,
    fun i => Nat.sub_le 1 _⟩

/-- The complement bijection on binary bridges. -/
noncomputable def complementBinaryEquiv (m K : ℕ) (hKm : K ≤ m) :
    BinaryBridge m K ≃ BinaryBridge m (m - K) where
  toFun := complementBinaryBridge
  invFun := complementToK hKm
  left_inv := by
    intro l
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp only [complementBinaryBridge, complementToK]
    have h := l.2 i
    omega
  right_inv := by
    intro l'
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp only [complementBinaryBridge, complementToK]
    have h := l'.2 i
    omega

theorem complementBinaryEquiv_apply {m K : ℕ} (hKm : K ≤ m) (l : BinaryBridge m K) :
    complementBinaryEquiv m K hKm l = complementBinaryBridge l := rfl

/-! ## Large-endpoint reindexing -/

theorem normalizer_binaryMaskWeights_eq_card (m K : ℕ) :
    WeightedBridge.normalizer binaryMaskWeights m K = Fintype.card (BinaryBridge m K) := by
  rw [← sum_binaryMaskWeights_eq_normalizer]
  have h1 : ∀ l : BinaryBridge m K, WeightedBridge.weight binaryMaskWeights l.1 = 1 :=
    fun l => weight_binaryMaskWeights_eq_one_of_le_one l.2
  simp [h1]

theorem binaryMaskNormalizer_eq_complement (m K : ℕ) (hKm : K ≤ m) :
    WeightedBridge.normalizer binaryMaskWeights m K =
      WeightedBridge.normalizer binaryMaskWeights m (m - K) := by
  rw [normalizer_binaryMaskWeights_eq_card, normalizer_binaryMaskWeights_eq_card]
  exact_mod_cast Fintype.card_congr (complementBinaryEquiv m K hKm)

theorem binaryMaskLaw_complement (m K : ℕ) (hKm : K ≤ m)
    (hl : 0 < WeightedBridge.normalizer binaryMaskWeights m K)
    (hl' : 0 < WeightedBridge.normalizer binaryMaskWeights m (m - K)) :
    (binaryMaskLaw m K hl).map (complementBinaryEquiv m K hKm) =
      binaryMaskLaw m (m - K) hl' := by
  classical
  apply PMF.ext
  intro l'
  rw [PMF.map_apply, tsum_fintype]
  have hsum : (∑ l : BinaryBridge m K,
      if l' = complementBinaryEquiv m K hKm l then binaryMaskLaw m K hl l else 0) =
      binaryMaskLaw m K hl ((complementBinaryEquiv m K hKm).symm l') := by
    rw [Finset.sum_eq_single ((complementBinaryEquiv m K hKm).symm l')]
    · simp
    · intro l _ hne
      have hne' : l' ≠ complementBinaryEquiv m K hKm l := by
        intro heq
        apply hne
        apply (complementBinaryEquiv m K hKm).injective
        rw [Equiv.apply_symm_apply, heq]
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, binaryMaskLaw_apply, binaryMaskLaw_apply]
  congr 1
  rw [binaryMaskNormalizer_eq_complement m K hKm]

theorem exists_largeEndpointExtension (w : ℕ → ℝ≥0) {ρ : ℝ}
    (_hρ : 0 < ρ) (hrad : weightRadius w = ENNReal.ofReal ρ)
    {m x : ℕ → ℕ} (hm : StrictMono m) (hx : Tendsto x atTop atTop)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop atTop)
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    ∃ y : ℕ → ℕ, CompatibleBridges w y ∧ Tendsto y atTop atTop ∧
      Tendsto (endpointRate y) atTop atTop ∧ ∀ n, y (m n) = x n := by
  classical
  let k (j : ℕ) := Classical.choose (exists_weight_pos_ge_of_weightRadius_eq_ofReal w hrad j)
  have hk_ge : ∀ j, j ≤ k j :=
    fun j => (Classical.choose_spec (exists_weight_pos_ge_of_weightRadius_eq_ofReal w hrad j)).1
  have hk_ne : ∀ j, w (k j) ≠ 0 :=
    fun j => (Classical.choose_spec (exists_weight_pos_ge_of_weightRadius_eq_ofReal w hrad j)).2
  let i := Function.invFun m
  let y (j : ℕ) := if j ∈ Set.range m then x (i j) else if j = 0 then 0 else j * k j
  have hi (j : ℕ) (hj : j ∈ Set.range m) : m (i j) = j := Function.invFun_eq hj
  have hmatch (n : ℕ) : y (m n) = x n := by
    simp [y, i, Function.leftInverse_invFun hm.injective n]
  have hpos : CompatibleBridges w y := by
    intro j
    by_cases hj : j ∈ Set.range m
    · simp only [y, ite_eq_left hj]
      have hji : m (i j) = j := hi j hj
      simpa [hji] using h (i j)
    · by_cases hj0 : j = 0
      · subst hj0
        have hy0 : y 0 = 0 := by
          simp only [y, ite_eq_right hj]
          simp
        rw [hy0]
        unfold WeightedBridge.normalizer
        have hweight : (0 : ℝ≥0) < WeightedBridge.weight w
            ⟨fun _ : Fin 0 => (0 : ℕ), by rw [Finset.univ_eq_empty, Finset.sum_empty]⟩ := by
          unfold WeightedBridge.weight
          simp
        exact Finset.sum_pos' (fun _ _ => zero_le) ⟨_, Finset.mem_univ _, hweight⟩
      · have hyj : y j = j * k j := by
          simp only [y, ite_eq_right hj, ite_eq_right hj0]
        rw [hyj]
        let p : WeightedBridge.Bridge j (j * k j) :=
          ⟨fun _ => k j, by simp [Finset.sum_const]⟩
        have hp : 0 < WeightedBridge.weight w p := by
          unfold WeightedBridge.weight
          simp only [p]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_pos (pos_iff_ne_zero.mpr (hk_ne j)) j
        exact Finset.sum_pos' (fun _ _ => zero_le) ⟨p, Finset.mem_univ _, hp⟩
  have hinf : Tendsto y atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    obtain ⟨A, hA⟩ := eventually_atTop.1 (tendsto_atTop.1 hx N)
    filter_upwards [eventually_ge_atTop (max (m A) (N + 1))] with j hj
    have hjN : N + 1 ≤ j := le_trans (le_max_right _ _) hj
    have hjA : m A ≤ j := le_trans (le_max_left _ _) hj
    by_cases hjmem : j ∈ Set.range m
    · have hyj : y j = x (i j) := by simp only [y, ite_eq_left hjmem]
      rw [hyj]
      have hmi : m (i j) = j := hi j hjmem
      have hAle : A ≤ i j := by
        by_contra hlt
        push Not at hlt
        have : m (i j) < m A := hm hlt
        omega
      exact hA _ hAle
    · have hj0 : j ≠ 0 := by omega
      have hyj : y j = j * k j := by
        simp only [y, ite_eq_right hjmem, ite_eq_right hj0]
      rw [hyj]
      have hkj1 : 1 ≤ k j := by have := hk_ge j; omega
      have hmul : j ≤ j * k j := by
        calc j = j * 1 := (mul_one j).symm
          _ ≤ j * k j := Nat.mul_le_mul_left j hkj1
      exact le_trans (by omega : N ≤ j) hmul
  have hrate' : Tendsto (endpointRate y) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨A, hA⟩ := eventually_atTop.1 (tendsto_atTop.1 hrate M)
    obtain ⟨J, hJ⟩ := exists_nat_ge M
    filter_upwards [eventually_ge_atTop (max (m A) (J + 1))] with j hj
    have hjJ : J + 1 ≤ j := le_trans (le_max_right _ _) hj
    have hjA : m A ≤ j := le_trans (le_max_left _ _) hj
    by_cases hjmem : j ∈ Set.range m
    · have hyj : y j = x (i j) := by simp only [y, ite_eq_left hjmem]
      have hmi : m (i j) = j := hi j hjmem
      have hAle : A ≤ i j := by
        by_contra hlt
        push Not at hlt
        have : m (i j) < m A := hm hlt
        omega
      have h := hA _ hAle
      have hjpos : 1 ≤ j := by omega
      have hmax : max j 1 = j := max_eq_left hjpos
      have hmax' : max (m (i j)) 1 = j := by rw [hmi, hmax]
      change M ≤ (y j : ℝ) / ((max j 1 : ℕ) : ℝ)
      rw [hyj, hmax]
      simpa only [hmax'] using h
    · have hj0 : j ≠ 0 := by omega
      have hyj : y j = j * k j := by
        simp only [y, ite_eq_right hjmem, ite_eq_right hj0]
      simp only [endpointRate, hyj]
      have hjpos : 1 ≤ j := by omega
      rw [max_eq_left hjpos]
      have hjposR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      rw [Nat.cast_mul]
      field_simp [hjposR.ne']
      have hkj : j ≤ k j := hk_ge j
      calc M ≤ (J : ℝ) := hJ
        _ ≤ (j : ℝ) := by exact_mod_cast (show J ≤ j by omega)
        _ ≤ (k j : ℝ) := by exact_mod_cast hkj
  exact ⟨y, hpos, hinf, hrate', hmatch⟩

theorem tendsto_largeEndpoint_reindex (w : ℕ → ℝ≥0) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α)
    {Y : Type*} [TopologicalSpace Y]
    (F : ∀ m x, 0 < WeightedBridge.normalizer w m x → Y) (L : Y)
    (hlim : ∀ y (hy : CompatibleBridges w y), Tendsto y atTop atTop →
      Tendsto (endpointRate y) atTop atTop → Tendsto (fun n => F n (y n) (hy n)) atTop (𝓝 L))
    (m x : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hx : Tendsto x atTop atTop)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop atTop)
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    Tendsto (fun n => F (m n) (x n) (h n)) atTop (𝓝 L) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hstrict⟩ := strictMono_subseq_of_tendsto_atTop (hm.comp hns)
  have hh := hns.comp hms.tendsto_atTop
  obtain ⟨y, hy, hyinf, hyrate, hmatch⟩ := exists_largeEndpointExtension w hG.1 hG.2.2.2.1
    (m := m ∘ ns ∘ ms) (x := x ∘ ns ∘ ms) hstrict (hx.comp hh) (hrate.comp hh)
    (fun n => h (ns (ms n)))
  refine ⟨ms, ((hlim y hy hyinf hyrate).comp (hm.comp hh)).congr ?_⟩
  intro n
  change F (m (ns (ms n))) (y (m (ns (ms n)))) (hy _) =
    F (m (ns (ms n))) (x (ns (ms n))) (h _)
  have congrEnd (j a b : ℕ) (ha : 0 < WeightedBridge.normalizer w j a)
      (hb : 0 < WeightedBridge.normalizer w j b) (e : a = b) : F j a ha = F j b hb := by
    subst b
    rfl
  exact congrEnd _ _ _ _ _ (hmatch n)

theorem largeEndpoint_bridgeLimit_reindex (w : ℕ → ℝ≥0) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) (m x : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hx : Tendsto x atTop atTop)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop atTop)
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    Tendsto (fun n => weightedMovingBridgeLaw w (fun _ => x n)
      (fun _ => positiveRowScale (Real.sqrt ((x n : ℝ) ^ 2 / (α * (m n : ℝ)))))
      (m n) (h n)) atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  refine tendsto_largeEndpoint_reindex w hG
    (fun m₀ x₀ h₀ => weightedMovingBridgeLaw w (fun _ => x₀)
      (fun _ => positiveRowScale (Real.sqrt ((x₀ : ℝ) ^ 2 / (α * (m₀ : ℝ))))) m₀ h₀)
    (BGW.ContinuumTrees.BrownianD.bridgeD 1) ?_ m x hm hx hrate h
  intro y hy hyinf hyrate
  have hspan : WeightSpanOne w := weightSpanOne_of_largeEndpointPGF w hG
  have hpath := (theorem_3_2_iii_proof w y ρ c α hy hspan hG hyrate).1.2
  exact hpath.congr fun n => rfl

theorem largeEndpoint_squareLimit_reindex (w : ℕ → ℝ≥0) {ρ c α : ℝ}
    (hG : LargeEndpointPGF w ρ c α) (m x : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hx : Tendsto x atTop atTop)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop atTop)
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    RowConvergesInProbability (fun n => WeightedBridge.law w (m n) (x n) (h n))
      (fun n a => bridgeSquares a / positiveRowScale (((x n : ℝ) ^ 2) / (m n : ℝ)))
      ((α + 1) / α) := by
  intro δ hδ
  have hspan : WeightSpanOne w := weightSpanOne_of_largeEndpointPGF w hG
  exact tendsto_largeEndpoint_reindex w hG
    (fun m₀ x₀ h₀ => (WeightedBridge.law w m₀ x₀ h₀).toOuterMeasure
      {a | δ < |bridgeSquares a / positiveRowScale (((x₀ : ℝ) ^ 2) / (m₀ : ℝ)) -
        (α + 1) / α|})
    0
    (fun y hy hyinf hyrate =>
      (proposition_A_3_proof w y ρ c α hy hspan hG hyrate).2 δ hδ)
    m x hm hx hrate h

/-- The large-endpoint binary mask bridge limit, along lengths `m` and zero counts `m - K`. -/
theorem binaryMask_complement_limit (m K : ℕ → ℕ)
    (hKle : ∀ n, K n ≤ m n) (hm : Tendsto m atTop atTop)
    (hD : Tendsto (fun n => m n - K n) atTop atTop)
    (hrate : Tendsto (fun n => (K n : ℝ) / (max (m n) 1 : ℕ)) atTop (𝓝 1))
    (hDpos : ∀ n, 0 < WeightedBridge.normalizer binaryMaskWeights (m n) (m n - K n)) :
    Tendsto (fun n => pmfProbability ((binaryMaskLaw (m n) (m n - K n) (hDpos n)).map
      (fun l' : BinaryBridge (m n) (m n - K n) =>
        movingWalkPath (m n - K n) (positiveRowScale (Real.sqrt (m n - K n))) (m n)
          (extendIncrements l'.1.val)))) atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  have hm_ratio : Tendsto (fun n => ((m n : ℕ) : ℝ) / (max (m n) 1 : ℕ)) atTop (𝓝 1) := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [hm.eventually_ge_atTop 1] with n hn
    have hne : ((m n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m n ≠ 0 by omega)
    rw [max_eq_left hn]
    field_simp [hne]
  have hDrate : Tendsto (fun n => ((m n - K n : ℕ) : ℝ) / (max (m n) 1 : ℕ))
      atTop (𝓝 0) := by
    have hsub := hm_ratio.sub hrate
    have hzero : (1 : ℝ) - 1 = 0 := by norm_num
    rw [hzero] at hsub
    refine hsub.congr' ?_
    filter_upwards with n
    rw [← sub_div, ← Nat.cast_sub (hKle n)]
  have hsmall := (smallEndpointLimits_reindex binaryMaskWeights weightRadius_binaryMaskWeights_pos
    (by norm_num [binaryMaskWeights]) (by norm_num [binaryMaskWeights]) m (fun n => m n - K n)
    hm hD hDrate hDpos).1
  refine hsmall.congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  let maskBridgeMeasurable : MeasurableSpace (WeightedBridge.Bridge (m n) (m n - K n)) := ⊤
  let maskBinaryMeasurable : MeasurableSpace (BinaryBridge (m n) (m n - K n)) := ⊤
  simp only [smallEndpointPathAt, weightedMovingBridgeLaw, ProbabilityMeasure.coe_mk, pmfProbability]
  rw [← binaryMaskLaw_map_val (m n) (m n - K n) (hDpos n)]
  rw [← PMF.toMeasure_map (binaryBridgeVal (m n) (m n - K n))
    (binaryMaskLaw (m n) (m n - K n) (hDpos n)) (measurable_of_countable _)]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rw [← PMF.toMeasure_map (fun l' : BinaryBridge (m n) (m n - K n) =>
      movingWalkPath (m n - K n) (positiveRowScale (Real.sqrt (m n - K n))) (m n)
        (extendIncrements l'.1.val)) (binaryMaskLaw (m n) (m n - K n) (hDpos n))
    (measurable_of_countable _)]
  congr 1
  funext l'
  simp only [Function.comp_apply, binaryBridgeVal]
  rw [Nat.cast_sub (hKle n)]

end LukaLarge



end BiconditionedTreesMaps
