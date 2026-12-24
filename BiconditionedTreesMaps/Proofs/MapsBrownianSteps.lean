module

public import LevyMaps.Statements.Theorem23
public import LevyMaps.Statements.Theorem11
import BiconditionedTreesMaps.Proofs.PermutedBridge
import LevyMaps.Proofs.Brownian.GaussianBridge
import BGW.MetricMeasure.WeakPerturbation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Maps whose coding increments converge to the Brownian bridge

Given laws on pointed maps depending only on face degrees whose coding increments have a
deterministic multiset with asymptotically negligible maximum, zero mean and unit square sum,
the rescaled maps converge to the scaled Brownian sphere of Theorem 5.5.
-/

public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory BGW.MetricMeasure
open BGW.Skorokhod BGW.ContinuumTrees
open scoped NNReal ENNReal Topology BoundedContinuousFunction unitInterval

namespace BiconditionedTreesMaps.MapsTransfer

noncomputable section

/-! ## Sums of a list read through `Fin` -/

private lemma sum_getD_toList (s : Multiset ℤ) (m : ℕ) (hm : s.card = m) (f : ℤ → ℝ) :
    (∑ i : Fin m, f (s.toList.getD (i : ℕ) 0)) = (s.map f).sum := by
  have hlen : s.toList.length = m := by
    rw [Multiset.length_toList, hm]
  rw [← hlen]
  change (∑ i : Fin s.toList.length, f (s.toList.getD (i : ℕ) 0)) = (s.map f).sum
  have hget : ∀ i : Fin s.toList.length, s.toList.getD (i : ℕ) 0 = s.toList[i] :=
    fun i => List.getD_eq_getElem s.toList 0 i.2
  simp_rw [hget]
  rw [← List.sum_ofFn]
  have hmap : List.ofFn (fun i : Fin s.toList.length => f s.toList[i]) = s.toList.map f := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hmap]
  rw [← Multiset.sum_coe, ← Multiset.map_coe f s.toList]
  rw [show (↑s.toList : Multiset ℤ) = s from Multiset.coe_toList s]

private lemma multiset_sum_cast (s : Multiset ℤ) :
    ((s.map fun z : ℤ => (z : ℝ)).sum) = (s.sum : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]
    norm_num

private lemma sum_getD_toList_real (s : Multiset ℤ) (m : ℕ) (hm : s.card = m) :
    (∑ i : Fin m, ((s.toList.getD (i : ℕ) 0 : ℤ) : ℝ)) = (s.sum : ℝ) := by
  rw [sum_getD_toList s m hm (fun z : ℤ => (z : ℝ)), multiset_sum_cast]

/-! ## Deterministic comparison of the two clock conventions -/

private lemma floor_le_of_mem_I {n : ℕ} (t : I) : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n := by
  have h1 : (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.2.1)
  have h2 : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg (α := ℝ) n)
  exact_mod_cast h1.trans h2

private lemma floor_succ_le_floor_add_one {n : ℕ} (t : I) :
    ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ ≤ ⌊(n : ℝ) * (t : ℝ)⌋₊ + 1 := by
  have hnonneg : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg n) t.2.1
  have hle : ((n + 1 : ℕ) : ℝ) * (t : ℝ) ≤ (n : ℝ) * (t : ℝ) + 1 := by
    push_cast
    nlinarith [t.2.2]
  calc
    ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ ≤ ⌊(n : ℝ) * (t : ℝ) + 1⌋₊ := Nat.floor_mono hle
    _ = ⌊(n : ℝ) * (t : ℝ)⌋₊ + 1 := Nat.floor_add_one hnonneg

private lemma dist_finStepPath_bridgePath_le {n : ℕ} {r : ℝ} (hr : 0 < r)
    (x : Fin (n + 1) → ℤ) {b : ℝ} (hb : ∀ i, |(x i : ℝ)| ≤ b) :
    dist (BGW.Probability.OneLargeJump.finStepPath (n + 1) 1 (fun i => (x i : ℝ) / r))
      (LevyMaps.bridgePath n r x) ≤ b / r := by
  have hb0 : 0 ≤ b := (abs_nonneg (x 0 : ℝ)).trans (hb 0)
  refine le_trans (dist_le_iSup_dist _ _) ?_
  refine ciSup_le fun t : I => ?_
  let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  let k' : ℕ := ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊
  have hkk' : k ≤ k' := by
    apply Nat.floor_mono
    have hnonneg : 0 ≤ (t : ℝ) := t.2.1
    push_cast
    nlinarith
  have hk'n : k' ≤ k + 1 := floor_succ_le_floor_add_one t
  have hkn : k ≤ n := floor_le_of_mem_I t
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => (i : ℕ) < k)
  let S' : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => (i : ℕ) < k')
  have hA : BGW.Probability.OneLargeJump.finStepPath (n + 1) 1 (fun i => (x i : ℝ) / r) t =
      (∑ i ∈ S', (x i : ℝ)) / r := by
    rw [BGW.Probability.OneLargeJump.finStepPath_apply, div_one]
    dsimp [S', k']
    rw [← Finset.sum_div]
  have hB : LevyMaps.bridgePath n r x t = (∑ i ∈ S, (x i : ℝ)) / r := by
    change (((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k), x i : ℤ) : ℝ) / r) = _
    rw [Int.cast_sum]
  have hsub : S ⊆ S' := by
    intro i hi
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hdiff_card : (S' \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [S, S', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    apply Fin.ext
    omega
  have hsum_diff : (∑ i ∈ S', (x i : ℝ)) - (∑ i ∈ S, (x i : ℝ)) =
      ∑ i ∈ S' \ S, (x i : ℝ) := by
    have h := Finset.sum_sdiff (f := fun i : Fin (n + 1) => (x i : ℝ)) hsub
    linarith
  have habs : |(∑ i ∈ S', (x i : ℝ)) - (∑ i ∈ S, (x i : ℝ))| ≤ b := by
    rw [hsum_diff]
    calc
      |∑ i ∈ S' \ S, (x i : ℝ)| ≤ ∑ i ∈ S' \ S, |(x i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S' \ S, b := Finset.sum_le_sum (fun i _ => hb i)
      _ = ((S' \ S).card : ℝ) * b := by simp
      _ ≤ 1 * b := by
        gcongr
        exact_mod_cast hdiff_card
      _ = b := one_mul b
  rw [Real.dist_eq, hA, hB, ← sub_div, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right habs hr.le

/-! ## Uniform permutations and `bridgePathLaw` -/

private lemma map_uniform_perm_eq_permutedPathLaw {m : ℕ} (a : Fin m → ℝ) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin m)))).map
        (fun π : Equiv.Perm (Fin m) => BGW.Probability.OneLargeJump.finStepPath m 1 (a ∘ π))
      = BiconditionedTreesMaps.PermutedBridge.permutedPathLaw a := by
  classical
  have hf : Measurable (fun π : Equiv.Perm (Fin m) =>
      BGW.Probability.OneLargeJump.finStepPath m 1 (a ∘ π)) := Measurable.of_discrete
  rw [Measure.uniformOfFinset, Finset.card_univ, Measure.map_finset_sum hf.aemeasurable]
  simp_rw [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]
  simp only [BiconditionedTreesMaps.PermutedBridge.permutedPathLaw, Finset.smul_sum]

private lemma bridgePathLaw_toMeasure {n : ℕ} (μ : Measure (LevyMaps.PointedMap n))
    [IsProbabilityMeasure μ] (r : ℝ) :
    ((LevyMaps.bridgePathLaw μ r : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) =
      ((μ.prod (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))))).map
        (fun p : LevyMaps.PointedMap n × Equiv.Perm (Fin (n + 1)) =>
          LevyMaps.bridgePath n r (LevyMaps.arrangedSteps p.1 p.2))) := rfl

private lemma bridgePathLaw_eq_map_bridgePath {n : ℕ} (μ : Measure (LevyMaps.PointedMap n))
    [IsProbabilityMeasure μ] {r : ℝ} (s : Multiset ℤ)
    (hs : ∀ᵐ m ∂μ, LevyMaps.codingSteps m = s) :
    ((LevyMaps.bridgePathLaw μ r : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) =
      (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))).map
        (fun π : Equiv.Perm (Fin (n + 1)) =>
          LevyMaps.bridgePath n r (fun i : Fin (n + 1) => s.toList.getD (π i : ℕ) 0)) := by
  classical
  let uniform := Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))
  let F : LevyMaps.PointedMap n × Equiv.Perm (Fin (n + 1)) → D 1 ℝ := fun p =>
    LevyMaps.bridgePath n r (LevyMaps.arrangedSteps p.1 p.2)
  let Y : Equiv.Perm (Fin (n + 1)) → D 1 ℝ := fun π =>
    LevyMaps.bridgePath n r (fun i : Fin (n + 1) => s.toList.getD (π i : ℕ) 0)
  rw [bridgePathLaw_toMeasure]
  have hF_eq : F =ᵐ[μ.prod uniform] (Y ∘ Prod.snd) := by
    change ∀ᵐ p ∂(μ.prod uniform), F p = (Y ∘ Prod.snd) p
    rw [ae_iff]
    have hsub : {p : LevyMaps.PointedMap n × Equiv.Perm (Fin (n + 1)) |
        ¬ F p = (Y ∘ Prod.snd) p} ⊆
        {m | LevyMaps.codingSteps m ≠ s} ×ˢ
          (Set.univ : Set (Equiv.Perm (Fin (n + 1)))) := by
      rintro ⟨m, π⟩ h
      simp only [Set.mem_ofPred_eq, Function.comp_apply] at h
      by_contra hc
      simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, not_not] at hc
      refine h ?_
      change LevyMaps.bridgePath n r (LevyMaps.arrangedSteps m π) =
        LevyMaps.bridgePath n r (fun i : Fin (n + 1) => s.toList.getD (π i : ℕ) 0)
      rw [show LevyMaps.arrangedSteps m π =
          (fun i : Fin (n + 1) => s.toList.getD (π i : ℕ) 0) by
        funext i
        simp [LevyMaps.arrangedSteps, hc]]
    refine measure_mono_null hsub ?_
    have huniform : IsProbabilityMeasure uniform :=
      LevyMaps.isProbabilityMeasure_uniformOfFinset_univ
    calc
      (μ.prod uniform) ({m | LevyMaps.codingSteps m ≠ s} ×ˢ Set.univ)
          = μ {m | LevyMaps.codingSteps m ≠ s} * uniform Set.univ := Measure.prod_prod _ _
      _ = 0 * 1 := by rw [ae_iff.mp hs, measure_univ]
      _ = 0 := by simp
  have hF_eq' : Measure.map F (μ.prod uniform) =
      Measure.map (Y ∘ Prod.snd) (μ.prod uniform) := Measure.map_congr hF_eq
  rw [hF_eq']
  have hYmeas : Measurable Y := Measurable.of_discrete
  rw [← Measure.map_map hYmeas measurable_snd]
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-! ## Convergence of the coding bridge from a deterministic multiset -/

private lemma tendsto_bridgePathLaw_of_steps
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (μ : ∀ k, Measure (LevyMaps.PointedMap (N k))) [∀ k, IsProbabilityMeasure (μ k)]
    (s : ℕ → Multiset ℤ) (hs : ∀ k, ∀ᵐ m ∂(μ k), LevyMaps.codingSteps m = s k)
    (hcard : ∀ k, (s k).card = N k + 1)
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hsum : Tendsto (fun k => ((s k).sum : ℝ) / r k) atTop (𝓝 0))
    (hsq : Tendsto (fun k => ((s k).map fun x : ℤ => (x : ℝ) ^ 2).sum / r k ^ 2)
      atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ s k, |(x : ℝ)| ≤ ε * r k) :
    Tendsto (fun k => LevyMaps.bridgePathLaw (μ k) (r k)) atTop
      (𝓝 (BrownianD.bridgeD 1)) := by
  classical
  let m : ℕ → ℕ := fun k => N k + 1
  let a : (k : ℕ) → Fin (m k) → ℝ := fun k i =>
    (((s k).toList.getD (i : ℕ) 0 : ℤ) : ℝ) / r k
  let perm : (k : ℕ) → ProbabilityMeasure (Equiv.Perm (Fin (m k))) := fun k =>
    ⟨Measure.uniformOfFinset Finset.univ, LevyMaps.isProbabilityMeasure_uniformOfFinset_univ⟩
  let G : (k : ℕ) → Equiv.Perm (Fin (m k)) → D 1 ℝ := fun k π =>
    BGW.Probability.OneLargeJump.finStepPath (m k) 1 (a k ∘ π)
  let Y : (k : ℕ) → Equiv.Perm (Fin (m k)) → D 1 ℝ := fun k π =>
    LevyMaps.bridgePath (N k) (r k)
      (fun i : Fin (N k + 1) => (s k).toList.getD (π i : ℕ) 0)
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ (N k)) hN
  have hsum_eq : ∀ k, (∑ i : Fin (m k), a k i) = ((s k).sum : ℝ) / r k := by
    intro k
    dsimp [a, m]
    rw [← Finset.sum_div, sum_getD_toList_real (s k) (N k + 1) (hcard k)]
  have hsum_a : Tendsto (fun k => ∑ i : Fin (m k), a k i) atTop (𝓝 0) := by
    simpa only [hsum_eq] using hsum
  have hsq_eq : ∀ k, (∑ i : Fin (m k), a k i ^ 2) =
      ((s k).map fun x : ℤ => (x : ℝ) ^ 2).sum / (r k) ^ 2 := by
    intro k
    have h1 : (∑ i : Fin (N k + 1),
        ((((s k).toList.getD (i : ℕ) 0 : ℤ) : ℝ) / r k) ^ 2) =
        (∑ i : Fin (N k + 1),
          ((((s k).toList.getD (i : ℕ) 0 : ℤ) : ℝ) ^ 2)) / (r k) ^ 2 := by
      simp_rw [div_pow]
      exact (Finset.sum_div Finset.univ
        (fun i : Fin (N k + 1) => ((((s k).toList.getD (i : ℕ) 0 : ℤ) : ℝ) ^ 2))
        ((r k) ^ 2)).symm
    dsimp [a, m]
    rw [h1, sum_getD_toList (s k) (N k + 1) (hcard k) (fun z : ℤ => (z : ℝ) ^ 2)]
  have hsq_a : Tendsto (fun k => ∑ i : Fin (m k), a k i ^ 2) atTop (𝓝 1) := by
    simpa only [hsq_eq] using hsq
  have hmax_a : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i : Fin (m k), |a k i| ≤ ε := by
    intro ε hε
    filter_upwards [hmax ε hε] with k hk i
    have hlen : (s k).toList.length = N k + 1 := by
      rw [Multiset.length_toList, hcard k]
    have hlt : (i : ℕ) < (s k).toList.length := by
      rw [hlen]
      exact i.2
    have hmem : (s k).toList.getD (i : ℕ) 0 ∈ s k := by
      rw [List.getD_eq_getElem _ 0 hlt]
      exact Multiset.mem_toList.mp (List.getElem_mem hlt)
    have hxi := hk _ hmem
    dsimp [a]
    rw [abs_div, abs_of_pos (hr k), div_le_iff₀ (hr k)]
    exact hxi
  have hG_eq : ∀ k, ((perm k).map (G k) : Measure (D 1 ℝ)) =
      BiconditionedTreesMaps.PermutedBridge.permutedPathLaw (a k) := by
    intro k
    exact map_uniform_perm_eq_permutedPathLaw (a k)
  have hconvG : Tendsto (fun k => (perm k).map (G k)) atTop (𝓝 (BrownianD.bridgeD 1)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h := BiconditionedTreesMaps.PermutedBridge.tendsto_permutedPathLaw
      hm a hsum_a hsq_a hmax_a f
    refine h.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [hG_eq k]
  have hYmeas : ∀ k, Measurable (Y k) := fun _ => Measurable.of_discrete
  have hGmeas : ∀ k, Measurable (G k) := fun _ => Measurable.of_discrete
  have herr : ∀ ε : ℝ, 0 < ε → Tendsto (fun k =>
      (perm k : Measure (Equiv.Perm (Fin (m k)))).real
        {π | ε < dist (Y k π) (G k π)}) atTop (𝓝 0) := by
    intro ε hε
    have hev : ∀ᶠ k in atTop, ∀ π : Equiv.Perm (Fin (m k)), dist (Y k π) (G k π) ≤ ε := by
      filter_upwards [hmax (ε / 2) (half_pos hε)] with k hk π
      have hlen : (s k).toList.length = N k + 1 := by
        rw [Multiset.length_toList, hcard k]
      have hb : ∀ i : Fin (N k + 1),
          |(((s k).toList.getD (π i : ℕ) 0 : ℤ) : ℝ)| ≤ (ε / 2) * r k := by
        intro i
        have hlt : (π i : ℕ) < (s k).toList.length := by
          rw [hlen]
          exact (π i).2
        have hmem : (s k).toList.getD (π i : ℕ) 0 ∈ s k := by
          rw [List.getD_eq_getElem _ 0 hlt]
          exact Multiset.mem_toList.mp (List.getElem_mem hlt)
        exact hk _ hmem
      have hdist := dist_finStepPath_bridgePath_le (r := r k) (hr k)
        (x := fun i : Fin (N k + 1) => (s k).toList.getD (π i : ℕ) 0) hb
      have hG_eq : G k π = BGW.Probability.OneLargeJump.finStepPath (N k + 1) 1
          (fun i : Fin (N k + 1) =>
            (((s k).toList.getD (π i : ℕ) 0 : ℤ) : ℝ) / r k) := by
        dsimp [G, m, a]
        rfl
      have hY_eq : Y k π = LevyMaps.bridgePath (N k) (r k)
          (fun i : Fin (N k + 1) => (s k).toList.getD (π i : ℕ) 0) := rfl
      rw [hG_eq, hY_eq, dist_comm]
      refine hdist.trans ?_
      rw [mul_div_cancel_right₀ _ (hr k).ne']
      linarith
    have hev' : ∀ᶠ k in atTop,
        (perm k : Measure (Equiv.Perm (Fin (m k)))).real
          {π | ε < dist (Y k π) (G k π)} = 0 := by
      filter_upwards [hev] with k hk
      have hset : {π : Equiv.Perm (Fin (m k)) | ε < dist (Y k π) (G k π)} = ∅ := by
        ext π
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact not_lt.mpr (hk π)
      simp [hset]
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev'.mono fun k hk => hk.symm)
  have hbridgeY : Tendsto (fun k => (perm k).map (Y k)) atTop (𝓝 (BrownianD.bridgeD 1)) :=
    tendsto_probabilityMap_of_error_probability perm hYmeas hGmeas herr hconvG
  have hbridge_eq : ∀ k,
      ((LevyMaps.bridgePathLaw (μ k) (r k) : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) =
        ((perm k).map (Y k) : Measure (D 1 ℝ)) := by
    intro k
    exact bridgePathLaw_eq_map_bridgePath (μ k) (r := r k) (s := s k) (hs k)
  have hbridge_eq_pm : ∀ k, (LevyMaps.bridgePathLaw (μ k) (r k) : ProbabilityMeasure (D 1 ℝ)) =
      (perm k).map (Y k) := fun k => ProbabilityMeasure.toMeasure_injective (hbridge_eq k)
  exact hbridgeY.congr' (Eventually.of_forall fun k => (hbridge_eq_pm k).symm)

/-! ## The main transfer theorem -/

open LevyMaps in
/-- **Theorem 5.5, prescribed steps.** Let `μ k` be laws on pointed maps with `N k` edges that
depend only on face degrees and whose coding increments are almost surely a deterministic multiset
`s k` of `N k + 1` integers. If the rescaled maximum increment vanishes, the rescaled sum tends to
zero and the rescaled square sum tends to one, then the rescaled maps converge in law to the scaled
Brownian sphere. -/
theorem tendsto_rescaledMapLaw_of_steps
    (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (hE : BrownianMap.IsLabelledExcursionLaw E)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (μ : ∀ k, Measure (LevyMaps.PointedMap (N k))) [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, LevyMaps.DependsOnFaceDegrees (μ k))
    (s : ℕ → Multiset ℤ) (hs : ∀ k, ∀ᵐ m ∂(μ k), LevyMaps.codingSteps m = s k)
    (hcard : ∀ k, (s k).card = N k + 1)
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hsum : Tendsto (fun k => ((s k).sum : ℝ) / r k) atTop (𝓝 0))
    (hsq : Tendsto (fun k => ((s k).map fun x : ℤ => (x : ℝ) ^ 2).sum / r k ^ 2) atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ s k, |(x : ℝ)| ≤ ε * r k) :
    Tendsto (fun k => LevyMaps.rescaledMapLaw (μ k) (r k) (hr k)) atTop
      (𝓝 (LevyMaps.scaledSphereLaw (1 / 2) (by norm_num) E)) := by
  classical
  let T : LevyMaps.LevyTriple := ⟨0, 1 / 2, 0⟩
  have hT : T.Admissible := by
    refine ⟨by norm_num, ?_, ?_, Or.inl (by norm_num)⟩
    · simp [T]
    · simp [T]
  obtain ⟨P, hPprob, hX⟩ := LevyMaps.exists_isLevyProcess hT
  have hPinst : IsProbabilityMeasure P := hPprob
  have hint : LevyMaps.HasIntegrableCharFun id P :=
    LevyMaps.hasIntegrableCharFun_of_beta_pos hT hX (by norm_num)
  obtain ⟨Q₀, hQ₀, -⟩ := LevyMaps.existsUnique_isBridgeLaw hT hX hint
  let Q₀p : ProbabilityMeasure (D 1 ℝ) := ⟨Q₀, hQ₀.isProbabilityMeasure⟩
  have hQ₀_eq : (Q₀ : Measure (D 1 ℝ)) = (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    have h := LevyMaps.bridgeLaw_eq_brownianBridge (Q := Q₀p) hT hX hint hQ₀ (by rfl : T.π = 0)
    have hfun : (fun g : C(unitInterval, ℝ) => ofContinuous (T := 1) (√(2 * T.β) • g)) =
        (fun g : C(unitInterval, ℝ) => ofContinuous (T := 1) (((1 : ℝ≥0) : ℝ) • g)) := by
      funext g
      have hsqrt : √(2 * T.β) = ((1 : ℝ≥0) : ℝ) := by
        show √(2 * (1 / 2 : ℝ)) = 1
        norm_num
      rw [hsqrt]
    change (Q₀p : Measure (D 1 ℝ)) = _
    rw [h, BrownianD.coe_bridgeD 1, hfun]
  have hQ : LevyMaps.IsBridgeLaw id P (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← hQ₀_eq]
    exact hQ₀
  obtain ⟨L₀, hL₀, -⟩ := (LevyMaps.labelledLooptree_spec
      (Q := (BrownianD.bridgeD 1 : Measure (D 1 ℝ)).map vervaatD)
      hT hX hint (Or.inr (Or.inr ⟨(BrownianD.bridgeD 1 : Measure (D 1 ℝ)), hQ, rfl⟩))).2
  have hL₀inst : IsProbabilityMeasure L₀ := by
    obtain ⟨κ, hκ, hLκ, -⟩ := hL₀
    rw [hLκ]
    infer_instance
  let L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) := ⟨L₀, inferInstance⟩
  have hL : LevyMaps.IsLabelledLaw (1 / 3)
      (((BrownianD.bridgeD 1 : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)).map vervaatD)
      (L : Measure (D 1 ℝ × C(I, ℝ))) := hL₀
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hmono⟩ := Filter.strictMono_subseq_of_tendsto_atTop (hN.comp hns)
  change StrictMono (fun j => N (ns (ms j))) at hmono
  let k : ℕ → ℕ := fun j => ns (ms j)
  have hk : Tendsto k atTop atTop := hns.comp hms.tendsto_atTop
  have hbridge : Tendsto (fun j => LevyMaps.bridgePathLaw (μ (k j)) (r (k j))) atTop
      (𝓝 (BrownianD.bridgeD 1)) := by
    refine tendsto_bridgePathLaw_of_steps (N := fun j => N (k j)) hmono.tendsto_atTop
      (fun j => μ (k j)) (fun j => s (k j)) (fun j => hs (k j))
      (fun j => hcard (k j)) (fun j => hr (k j)) (hsum.comp hk) (hsq.comp hk) ?_
    intro ε hε
    exact hk.eventually (hmax ε hε)
  have hmain := LevyMaps.mapCodes_converge_brownian
    (T := T) (X := id) (P := P) (Q := BrownianD.bridgeD 1) (L := L) (B := E)
    (N := fun j => N (k j)) (μ := fun j => μ (k j)) (r := fun j => r (k j))
    hT hX hint hQ rfl hL hE hmono (fun j => hμ (k j)) (fun j => hr (k j))
    (hr'.comp hk) hbridge
  obtain ⟨_, _, _, _, hconv⟩ := hmain
  exact ⟨ms, hconv⟩

end

end BiconditionedTreesMaps.MapsTransfer
