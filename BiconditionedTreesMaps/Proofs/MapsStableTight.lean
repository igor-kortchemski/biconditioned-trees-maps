module

public import BiconditionedTreesMaps.Proofs.MapsPointedLift
public import BiconditionedTreesMaps.Proofs.MapsStableSkew
public import BiconditionedTreesMaps.Proofs.MapsTransferGeometry
public import BiconditionedTreesMaps.Proofs.LukaBoundary
public import BiconditionedTreesMaps.Proofs.LukaBoundaryPath
public import BiconditionedTreesMaps.Proofs.LukaSmallVervaat
public import BiconditionedTreesMaps.Proofs.LukaBoundaryBridgeRows
public import BiconditionedTreesMaps.Proofs.LukaBoundaryExpandRows
public import BiconditionedTreesMaps.Proofs.LukaBoundaryJumpTransfer
public import BiconditionedTreesMaps.Proofs.LukaBoundaryCompressedRows
public import BiconditionedTreesMaps.Proofs.LukaBoundaryCoupling
public import LevyMaps.Statements.Theorem23
public import LevyMaps.Statements.Corollary31
public import LevyMaps.Statements.Theorem11
import BGW.ContinuumTrees.BridgeConvergence.CriticalDrift
import Mathlib.Data.List.FinRange

/-! Tightness in Theorem 5.5 without the imported invariance principle. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.MetricMeasure BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Probability.WeightedBridge BGW.Skorokhod Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace BiconditionedTreesMaps.MapsTransfer

open LevyMaps
open BiconditionedTreesMaps.LukaBoundary BiconditionedTreesMaps.LukaBoundaryCompress BiconditionedTreesMaps.LukaBoundaryTransfer BiconditionedTreesMaps.LukaSmall

/-! ## A permutation action on the Łukasiewicz bridge law -/

private lemma getD_eq_getElem_length {l : List ℤ} {n : ℕ} (hl : l.length = n) (i : Fin n) :
    l.getD (i : ℕ) 0 = l[(i : ℕ)]'(by omega) := by
  exact List.getD_eq_getElem l 0 (by omega)

private lemma ofFn_getD_eq_self {l : List ℤ} {n : ℕ} (hl : l.length = n) :
    List.ofFn (fun i : Fin n => l.getD (i : ℕ) 0) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    change l.getD i 0 = l[i]
    exact List.getD_eq_getElem l 0 (by simpa [hl] using hi2)

private lemma listPerm_perm {l : List ℤ} {n : ℕ} (hl : l.length = n) (π : Equiv.Perm (Fin n)) :
    (List.ofFn (fun i : Fin n => l.getD ((π i : Fin n) : ℕ) 0)).Perm l := by
  have hcomp : (fun i : Fin n => l.getD ((π i : Fin n) : ℕ) 0) =
      (fun i : Fin n => l.getD (i : ℕ) 0) ∘ π := rfl
  rw [hcomp]
  have hperm := Equiv.Perm.ofFn_comp_perm π (fun i : Fin n => l.getD (i : ℕ) 0)
  rwa [ofFn_getD_eq_self hl] at hperm

/-- Reorder the increments of a Łukasiewicz bridge by a permutation of positions. -/
private noncomputable def permuteLukaBridge (n K : ℕ) (π : Equiv.Perm (Fin n))
    (w : LukaBridge n K) : LukaBridge n K :=
  let l := List.ofFn (fun i : Fin n => w.val.val.getD ((π i : Fin n) : ℕ) 0)
  have hperm : l.Perm w.val.val := listPerm_perm w.val.property.1 π
  have hlen : l.length = n := hperm.length_eq.trans w.val.property.1
  have hge : ∀ a ∈ l, -1 ≤ a := fun a ha =>
    w.val.property.2.1 a (hperm.mem_iff.mp ha)
  have hsum : l.sum = -1 := by
    rw [hperm.sum_eq]
    exact w.val.property.2.2
  have hcount : wordACount {0} l = K := by
    change l.countP _ = K
    rw [hperm.countP_eq]
    exact w.property
  ⟨⟨l, ⟨hlen, hge, hsum⟩⟩, hcount⟩

private lemma permuteLukaBridge_val (n K : ℕ) (π : Equiv.Perm (Fin n)) (w : LukaBridge n K) :
    (permuteLukaBridge n K π w).val.val =
      List.ofFn (fun i : Fin n => w.val.val.getD ((π i : Fin n) : ℕ) 0) := rfl

private lemma permuteLukaBridge_apply_getD (n K : ℕ) (π : Equiv.Perm (Fin n)) (w : LukaBridge n K)
    (i : Fin n) :
    (permuteLukaBridge n K π w).val.val.getD (i : ℕ) 0 =
      w.val.val.getD ((π i : Fin n) : ℕ) 0 := by
  let l := List.ofFn (fun i : Fin n => w.val.val.getD ((π i : Fin n) : ℕ) 0)
  have hlen : l.length = n := by simp [l]
  have hi : (i : ℕ) < l.length := by rw [hlen]; exact i.2
  change l.getD (i : ℕ) 0 = _
  rw [List.getD_eq_getElem l 0 hi, List.getElem_ofFn]

private lemma permuteLukaBridge_length (n K : ℕ) (π : Equiv.Perm (Fin n)) (w : LukaBridge n K) :
    (permuteLukaBridge n K π w).val.val.length = n := by
  rw [permuteLukaBridge_val, List.length_ofFn]

private lemma list_eq_of_length_eq {l₁ l₂ : List ℤ} {n : ℕ}
    (h1 : l₁.length = n) (h2 : l₂.length = n)
    (h : ∀ i : Fin n, l₁.getD (i : ℕ) 0 = l₂.getD (i : ℕ) 0) : l₁ = l₂ := by
  apply List.ext_getElem
  · omega
  · intro i hi1 hi2
    have hi : i < n := by omega
    rw [← List.getD_eq_getElem l₁ 0 hi1, ← List.getD_eq_getElem l₂ 0 hi2]
    exact h ⟨i, hi⟩

private lemma permuteLukaBridge_invol (n K : ℕ) (π : Equiv.Perm (Fin n)) (w : LukaBridge n K) :
    permuteLukaBridge n K π.symm (permuteLukaBridge n K π w) = w := by
  apply Subtype.ext
  apply Subtype.ext
  apply list_eq_of_length_eq (permuteLukaBridge_length n K π.symm _) w.val.property.1
  intro i
  rw [permuteLukaBridge_apply_getD, permuteLukaBridge_apply_getD]
  simp

private lemma permuteLukaBridge_symm_invol (n K : ℕ) (π : Equiv.Perm (Fin n)) (w : LukaBridge n K) :
    permuteLukaBridge n K π (permuteLukaBridge n K π.symm w) = w := by
  simpa using permuteLukaBridge_invol n K π.symm w

/-- The coordinate permutation equivalence on Łukasiewicz bridge words. -/
private noncomputable def permBridgeEquiv (n K : ℕ) (π : Equiv.Perm (Fin n)) :
    LukaBridge n K ≃ LukaBridge n K where
  toFun := permuteLukaBridge n K π
  invFun := permuteLukaBridge n K π.symm
  left_inv := permuteLukaBridge_invol n K π
  right_inv := permuteLukaBridge_symm_invol n K π

private lemma lukaWordWeight_permuteLukaBridge (θ : ℕ → ℝ≥0) (n K : ℕ)
    (π : Equiv.Perm (Fin n)) (w : LukaBridge n K) :
    lukaWordWeight θ (permuteLukaBridge n K π w).val.val =
      lukaWordWeight θ w.val.val := by
  have hperm : (permuteLukaBridge n K π w).val.val.Perm w.val.val :=
    listPerm_perm w.val.property.1 π
  unfold lukaWordWeight
  exact (hperm.map (fun z => θ (z + 1).toNat)).prod_eq

private lemma lukaBridgeLaw_apply_permBridgeEquiv {θ : ℕ → ℝ≥0} {n K : ℕ}
    (hb : 0 < lukaBridgeTotal θ n K) (π : Equiv.Perm (Fin n)) (w : LukaBridge n K) :
    lukaBridgeLaw θ n K hb (permBridgeEquiv n K π w) = lukaBridgeLaw θ n K hb w := by
  rw [LukaSmall.lukaBridgeLaw_apply hb, LukaSmall.lukaBridgeLaw_apply hb]
  exact congrArg (fun x : ℝ≥0 => ((x : ℝ≥0∞) / (lukaBridgeTotal θ n K : ℝ≥0∞)))
    (lukaWordWeight_permuteLukaBridge θ n K π w)

private lemma lukaBridgeLaw_map_permBridgeEquiv (θ : ℕ → ℝ≥0) (n K : ℕ)
    (hb : 0 < lukaBridgeTotal θ n K) (π : Equiv.Perm (Fin n)) :
    (lukaBridgeLaw θ n K hb).map (permBridgeEquiv n K π) = lukaBridgeLaw θ n K hb := by
  classical
  ext w
  let e := permBridgeEquiv n K π
  rw [PMF.map_apply]
  calc
    (∑' x, if w = e x then lukaBridgeLaw θ n K hb x else 0)
        = lukaBridgeLaw θ n K hb (e.symm w) := by
          rw [tsum_eq_single (e.symm w)]
          · simp [e.apply_symm_apply]
          · intro x hx
            have hne : w ≠ e x := by
              intro h
              apply hx
              calc
                x = e.symm (e x) := (e.symm_apply_apply x).symm
                _ = e.symm w := by rw [h]
            simp [hne]
    _ = lukaBridgeLaw θ n K hb w := by
      have h := lukaBridgeLaw_apply_permBridgeEquiv hb π (e.symm w)
      rw [e.apply_symm_apply w] at h
      exact h.symm

private noncomputable def liftFinPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (π i).succ)
  invFun := Fin.cases 0 (fun i => (π.symm i).succ)
  left_inv := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · simp
  right_inv := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · simp

private lemma exists_perm_getD {a b : List ℤ} (h : a.Perm b) :
    ∃ π : Equiv.Perm (Fin a.length),
      ∀ i : Fin a.length,
        a.getD (i : ℕ) 0 = b.getD (((π i : Fin a.length) : ℕ)) 0 := by
  induction h with
  | nil =>
      exact ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
  | cons x h ih =>
      obtain ⟨π, hπ⟩ := ih
      refine ⟨liftFinPerm π, fun i => ?_⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [liftFinPerm]
      · have hval : (((liftFinPerm π) j.succ : Fin (_ + 1)) : ℕ) = (π j : ℕ) + 1 := by
          simp [liftFinPerm]
        rw [hval, Fin.val_succ, List.getD_cons_succ, List.getD_cons_succ]
        simpa using hπ j
  | swap x y l =>
      refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i => ?_⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i1, rfl⟩
      · simp [Equiv.swap_apply_left]
      · rcases Fin.eq_zero_or_eq_succ i1 with rfl | ⟨i2, rfl⟩
        · simp [Equiv.swap_apply_right]
        · have hne0 : (i2.succ.succ : Fin (l.length + 2)) ≠ 0 := by simp
          have hne1 : (i2.succ.succ : Fin (l.length + 2)) ≠ 1 := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          simp
  | trans h₁ h₂ ih₁ ih₂ =>
      obtain ⟨π₁, hπ₁⟩ := ih₁
      obtain ⟨π₂, hπ₂⟩ := ih₂
      let e : Fin _ ≃ Fin _ := finCongr h₁.length_eq
      refine ⟨(π₁.trans e).trans (π₂.trans e.symm), fun i => ?_⟩
      have h1 := hπ₁ i
      have h2 := hπ₂ (e (π₁ i))
      rw [h1]
      have hval : ((((π₁.trans e).trans (π₂.trans e.symm)) i : Fin _) : ℕ) =
          ((π₂ (e (π₁ i)) : Fin _) : ℕ) := by
        simp [e, Equiv.trans_apply]
      rw [hval]
      simpa [e] using h2


private lemma exists_perm_getD_fin {a b : List ℤ} {n : ℕ} (ha : a.length = n) (h : a.Perm b) :
    ∃ π : Equiv.Perm (Fin n),
      ∀ i : Fin n, a.getD (i : ℕ) 0 = b.getD (((π i : Fin n) : ℕ)) 0 := by
  obtain ⟨π₀, hπ₀⟩ := exists_perm_getD h
  let e : Fin a.length ≃ Fin n := finCongr ha
  refine ⟨(e.symm.trans π₀).trans e, fun i => ?_⟩
  have hval : ((e.symm i : Fin a.length) : ℕ) = (i : ℕ) := by simp [e]
  have hval2 : ((((e.symm.trans π₀).trans e) i : Fin n) : ℕ) =
      ((π₀ (e.symm i) : Fin a.length) : ℕ) := by
    simp [e, Equiv.trans_apply]
  rw [hval2, ← hval]
  exact hπ₀ (e.symm i)

private noncomputable def lukaBridgeWord {n K : ℕ} (w : LukaBridge n K) : Fin n → ℤ :=
  fun i => w.val.val.getD (i : ℕ) 0

private lemma lukaBridgeWord_injective {n K : ℕ} :
    Function.Injective (lukaBridgeWord (n := n) (K := K)) := by
  intro w w' h
  apply Subtype.ext
  apply Subtype.ext
  apply list_eq_of_length_eq w.val.property.1 w'.val.property.1
  intro i
  exact congrFun h i

private lemma lukaBridgeWord_permute {n K : ℕ} (π : Equiv.Perm (Fin n)) (w : LukaBridge n K) :
    lukaBridgeWord (permuteLukaBridge n K π w) =
      fun i => lukaBridgeWord w (π i) := by
  funext i
  exact permuteLukaBridge_apply_getD n K π w i

private noncomputable def canonicalWord (n : ℕ) (s : Multiset ℤ) : Fin n → ℤ :=
  fun i => s.toList.getD (i : ℕ) 0

private lemma canonicalWord_entries_perm {n K : ℕ} (w : LukaBridge n K) :
    ∃ σ : Equiv.Perm (Fin n),
      canonicalWord n (w.val.val : Multiset ℤ) =
        fun i => lukaBridgeWord w (σ i) := by
  let s : Multiset ℤ := (w.val.val : Multiset ℤ)
  have hcoe : (w.val.val : Multiset ℤ) = (s.toList : Multiset ℤ) := by
    rw [Multiset.coe_toList]
  have hperm : w.val.val.Perm s.toList := Multiset.coe_eq_coe.mp hcoe
  obtain ⟨π, hπ⟩ := exists_perm_getD_fin w.val.property.1 hperm
  refine ⟨π.symm, ?_⟩
  funext i
  have h := hπ (π.symm i)
  have hπi : π (π.symm i) = i := π.apply_symm_apply i
  have h' : lukaBridgeWord w (π.symm i) =
      canonicalWord n s i := by
    simpa [lukaBridgeWord, canonicalWord, hπi] using h
  exact h'.symm

private lemma measure_prod_uniformOfFinset_map
    {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    [Fintype β] [MeasurableSingletonClass β]
    (μ : Measure α) [SFinite μ]
    (H : α → β → δ) (hH : Measurable (Function.uncurry H)) :
    (μ.prod (Measure.uniformOfFinset (Finset.univ : Finset β))).map (fun q : α × β => H q.1 q.2) =
      ∑ b : β, ((Fintype.card β : ℝ≥0∞)⁻¹) • (μ.map (fun a => H a b)) := by
  classical
  let c : ℝ≥0∞ := (Fintype.card β : ℝ≥0∞)⁻¹
  have hunif : Measure.uniformOfFinset (Finset.univ : Finset β) =
      Measure.sum (fun b : β => c • Measure.dirac b) := by
    rw [Measure.sum_fintype]
    unfold Measure.uniformOfFinset
    simp [c]
  have hH' : Measurable (fun q : α × β => H q.1 q.2) := hH
  calc
    (μ.prod (Measure.uniformOfFinset (Finset.univ : Finset β))).map (fun q : α × β => H q.1 q.2)
        = (μ.prod (Measure.sum (fun b : β => c • Measure.dirac b))).map
            (fun q : α × β => H q.1 q.2) := by rw [hunif]
    _ = (Measure.sum (fun b : β => μ.prod (c • Measure.dirac b))).map
            (fun q : α × β => H q.1 q.2) := by rw [Measure.prod_sum_right]
    _ = Measure.sum (fun b : β => (μ.prod (c • Measure.dirac b)).map
            (fun q : α × β => H q.1 q.2)) := by
          rw [Measure.map_sum hH'.aemeasurable]
    _ = Measure.sum (fun b : β => c • (μ.map (fun a => H a b))) := by
          apply congrArg Measure.sum
          funext b
          have hpair : Measurable (fun a : α => (a, b)) := measurable_id.prodMk measurable_const
          rw [Measure.prod_smul_right, Measure.prod_dirac, Measure.map_smul c hH'.aemeasurable,
            Measure.map_map hH' hpair]
          rfl
    _ = ∑ b : β, c • (μ.map (fun a => H a b)) := by
          rw [Measure.sum_fintype]

private lemma toMeasure_pmf_map_singleton {α β : Type*} [Fintype α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    ((PMF.map f p).toMeasure) {y} = ∑ a : α, if y = f a then p a else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  rw [PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : y = f a <;> simp [h]

private lemma sum_comp_perm_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin n) → ℝ≥0∞) :
    (∑ π : Equiv.Perm (Fin n), g (π.trans σ)) = ∑ π : Equiv.Perm (Fin n), g π := by
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun π => π.trans σ
      invFun := fun π => π.trans σ.symm
      left_inv := fun π => by
        ext i
        simp [Equiv.trans_apply]
      right_inv := fun π => by
        ext i
        simp [Equiv.trans_apply] }
  exact Equiv.sum_comp e g

private lemma lukaBridgeLaw_canonical_uniform_perm
    (θ : ℕ → ℝ≥0) (n K : ℕ) (hb : 0 < lukaBridgeTotal θ n K) :
    (((PMF.map (fun w : LukaBridge n K => canonicalWord n (w.val.val : Multiset ℤ))
        (lukaBridgeLaw θ n K hb)).toMeasure).prod
      (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin n))))).map
        (fun q : (Fin n → ℤ) × Equiv.Perm (Fin n) => fun i => q.1 (q.2 i)) =
    ((PMF.map (lukaBridgeWord (n := n) (K := K)) (lukaBridgeLaw θ n K hb)).toMeasure) := by
  classical
  let L := lukaBridgeLaw θ n K hb
  let canon : LukaBridge n K → Fin n → ℤ :=
    fun w => canonicalWord n (w.val.val : Multiset ℤ)
  let wword : LukaBridge n K → Fin n → ℤ := lukaBridgeWord
  let c : ℝ≥0∞ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹
  have hH : Measurable (Function.uncurry
      (fun (x : Fin n → ℤ) (π : Equiv.Perm (Fin n)) => fun i => x (π i))) :=
    measurable_of_countable _
  have hmain := measure_prod_uniformOfFinset_map (μ := (PMF.map canon L).toMeasure)
    (H := fun (x : Fin n → ℤ) (π : Equiv.Perm (Fin n)) => fun i => x (π i)) hH
  rw [hmain]
  apply Measure.ext_of_singleton
  intro y
  let m (π : Equiv.Perm (Fin n)) : ℝ≥0∞ :=
    (((PMF.map canon L).toMeasure).map (fun x : Fin n → ℤ => fun i => x (π i))) {y}
  have hm (π : Equiv.Perm (Fin n)) : m π =
      ∑ w : LukaBridge n K, if y = (fun i => canon w (π i)) then L w else 0 := by
    change ((((PMF.map canon L).toMeasure).map
      (fun x : Fin n → ℤ => fun i => x (π i))) {y}) = _
    have hmeas : Measurable (fun x : Fin n → ℤ => fun i => x (π i)) := measurable_of_countable _
    rw [PMF.toMeasure_map (p := PMF.map canon L)
      (fun x : Fin n → ℤ => fun i => x (π i)) hmeas]
    rw [PMF.map_comp]
    exact toMeasure_pmf_map_singleton L (fun w => fun i => canon w (π i)) y
  -- Evaluate the singleton mass of the finite sum.
  have hbase :
      (∑ b : Equiv.Perm (Fin n), c •
        (Measure.map (fun x : Fin n → ℤ => fun i => x (b i))
          (PMF.map canon L).toMeasure)) {y} =
        ∑ π : Equiv.Perm (Fin n), c * m π := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro π _
    rw [Measure.smul_apply, smul_eq_mul]
  rw [hbase]
  simp_rw [hm]
  -- Swap the two finite sums and reindex the permutation sum for each word.
  have hswap :
      (∑ π : Equiv.Perm (Fin n), c * ∑ w : LukaBridge n K,
          if y = (fun i => canon w (π i)) then L w else 0) =
      ∑ w : LukaBridge n K, ∑ π : Equiv.Perm (Fin n),
          c * (if y = (fun i => lukaBridgeWord w (π i)) then L w else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    obtain ⟨σ, hσ⟩ := canonicalWord_entries_perm w
    have hfun : ∀ π : Equiv.Perm (Fin n),
        (fun i => canon w (π i)) = (fun i => lukaBridgeWord w ((π.trans σ) i)) := by
      intro π
      funext i
      change canonicalWord n (w.val.val : Multiset ℤ) (π i) =
        lukaBridgeWord w (σ (π i))
      rw [hσ]
    let g : Equiv.Perm (Fin n) → ℝ≥0∞ :=
      fun π => if y = (fun i => lukaBridgeWord w (π i)) then L w else 0
    have hre := sum_comp_perm_eq σ g
    calc
      (∑ π : Equiv.Perm (Fin n), c *
          (if y = (fun i => canon w (π i)) then L w else 0))
          = ∑ π : Equiv.Perm (Fin n), c * g (π.trans σ) := by
            apply Finset.sum_congr rfl
            intro π _
            rw [hfun π]
      _ = ∑ π : Equiv.Perm (Fin n), c * g π := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, hre]
  rw [hswap, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  -- Now each permutation acts on the bridge law, which is invariant.
  have hpermπ : ∀ π : Equiv.Perm (Fin n),
      (PMF.map (fun w : LukaBridge n K => fun i => lukaBridgeWord w (π i)) L) =
        PMF.map (fun w : LukaBridge n K => lukaBridgeWord w) L := by
    intro π
    have hfun : (fun w : LukaBridge n K => fun i => lukaBridgeWord w (π i)) =
        lukaBridgeWord ∘ permBridgeEquiv n K π := by
      funext w
      exact (lukaBridgeWord_permute π w).symm
    rw [hfun, ← PMF.map_comp, lukaBridgeLaw_map_permBridgeEquiv]
  have hinner : ∀ π : Equiv.Perm (Fin n),
      (∑ w : LukaBridge n K,
          if y = (fun i => lukaBridgeWord w (π i)) then L w else 0) =
        ((PMF.map (fun w : LukaBridge n K => lukaBridgeWord w) L).toMeasure) {y} := by
    intro π
    rw [← hpermπ π]
    exact (toMeasure_pmf_map_singleton L (fun w => fun i => lukaBridgeWord w (π i)) y).symm
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * c = 1 := by
    simp only [c]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (by exact ENNReal.natCast_ne_top _)
  rw [← mul_assoc, mul_comm c (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞), hc, one_mul]

private noncomputable def codingWord (N : ℕ) (m : PointedMap N) : Fin (N + 1) → ℤ :=
  fun i => (codingSteps m).toList.getD (i : ℕ) 0

private noncomputable def profileWord (N K : ℕ) (M : MapsRootedCell (N + 1) K) :
    Fin (N + 1) → ℤ :=
  fun i => (profileSteps K (mapHalfDegrees M.val)).toList.getD (i : ℕ) 0

private lemma arrangedSteps_eq_codingWord {N : ℕ} (m : PointedMap N)
    (π : Equiv.Perm (Fin (N + 1))) (i : Fin (N + 1)) :
    arrangedSteps m π i = codingWord N m (π i) := rfl

private lemma pointedLift_map_codingWord {N K : ℕ} (p : PMF (MapsRootedCell (N + 1) K))
    (hSteps : ∀ S : Set (Multiset ℤ),
      pointedLift p {m | codingSteps m ∈ S} =
        p.toOuterMeasure {M | profileSteps K (mapHalfDegrees M.val) ∈ S}) :
    (pointedLift p).map (codingWord N) =
      (PMF.map (profileWord N K) p).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro y
  have hmeas : Measurable (codingWord N) := measurable_from_top
  let S : Set (Multiset ℤ) :=
    {s | (fun i : Fin (N + 1) => s.toList.getD (i : ℕ) 0) = y}
  have hleft : (pointedLift p) ((codingWord N) ⁻¹' {y}) =
      (pointedLift p) {m : PointedMap N | codingSteps m ∈ S} := by
    congr 1
  have hS : (pointedLift p) {m : PointedMap N | codingSteps m ∈ S} =
      p.toOuterMeasure {M | profileSteps K (mapHalfDegrees M.val) ∈ S} := hSteps S
  rw [Measure.map_apply hmeas (measurableSet_singleton y), hleft, hS]
  have hright : (profileWord N K) ⁻¹' {y} =
      {M : MapsRootedCell (N + 1) K | profileSteps K (mapHalfDegrees M.val) ∈ S} := by
    ext M
    rfl
  rw [← hright]
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply (p := PMF.map (profileWord N K) p)
    (measurableSet_singleton y)]
  rw [PMF.toOuterMeasure_map_apply]

private noncomputable def wordProfileMultiset (s : Multiset ℤ) : Multiset ℕ :=
  (s.map (fun z : ℤ => (z + 1).toNat)).filter (0 < ·)

private lemma wordProfile_eq_multiset (l : List ℤ) :
    wordProfile l = wordProfileMultiset (l : Multiset ℤ) := by
  rfl

private lemma profileSteps_wordProfileMultiset (s : Multiset ℤ) (hs : ∀ z ∈ s, -1 ≤ z) :
    profileSteps (s.countP (fun z : ℤ => (z + 1).toNat = 0)) (wordProfileMultiset s) = s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [wordProfileMultiset, profileSteps]
  | cons z s ih =>
      have hst : ∀ u ∈ s, -1 ≤ u := fun u hu => hs u (Multiset.mem_cons_of_mem hu)
      have hz : -1 ≤ z := hs z (Multiset.mem_cons_self z s)
      have ih' := ih hst
      have hcount : (z ::ₘ s).countP (fun u : ℤ => (u + 1).toNat = 0) =
          s.countP (fun u : ℤ => (u + 1).toNat = 0) +
            (if (z + 1).toNat = 0 then 1 else 0) := by
        rw [Multiset.countP_cons]
      by_cases hneg : z = -1
      · subst z
        have hq : ((-1 : ℤ) + 1).toNat = 0 := by norm_num
        have hK : ((-1 : ℤ) ::ₘ s).countP (fun u : ℤ => (u + 1).toNat = 0) =
            s.countP (fun u : ℤ => (u + 1).toNat = 0) + 1 := by
          rw [hcount, hq]
          simp
        have hprof : wordProfileMultiset ((-1 : ℤ) ::ₘ s) = wordProfileMultiset s := by
          unfold wordProfileMultiset
          rw [Multiset.map_cons, Multiset.filter_cons]
          simp
        rw [hK, hprof]
        unfold profileSteps
        rw [Multiset.replicate_succ, Multiset.add_comm, Multiset.cons_add,
          Multiset.add_comm (Multiset.replicate _ _)]
        change (-1 : ℤ) ::ₘ profileSteps _ (wordProfileMultiset s) = _ ::ₘ s
        rw [ih']
      · have hzpos : -1 < z := by omega
        have hq : ¬ ((z + 1).toNat = 0) := by
          have : 0 < (z + 1).toNat := by omega
          omega
        have hK : (z ::ₘ s).countP (fun u : ℤ => (u + 1).toNat = 0) =
            s.countP (fun u : ℤ => (u + 1).toNat = 0) := by
          rw [hcount]
          simp [hq]
        have hprof : wordProfileMultiset (z ::ₘ s) =
            ((z + 1).toNat) ::ₘ wordProfileMultiset s := by
          unfold wordProfileMultiset
          rw [Multiset.map_cons, Multiset.filter_cons_of_pos]
          have hpos : 0 < (z + 1).toNat := by omega
          exact hpos
        have hcast : ((((z + 1).toNat : ℕ) : ℤ) - 1) = z := by
          have h1 : (((z + 1).toNat : ℕ) : ℤ) = z + 1 := by
            rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ z + 1)]
          rw [h1]
          ring
        rw [hK, hprof]
        unfold profileSteps
        rw [Multiset.map_cons, hcast, Multiset.cons_add]
        change z ::ₘ profileSteps _ (wordProfileMultiset s) = z ::ₘ s
        rw [ih']

private lemma profileSteps_excursionProfile {n K : ℕ} (e : LukaExcursion n K) :
    profileSteps K (excursionProfile e) = (e.val.val.val : Multiset ℤ) := by
  classical
  have hge : ∀ z ∈ (e.val.val.val : Multiset ℤ), -1 ≤ z := by
    intro z hz
    exact e.val.val.property.2.1 z (Multiset.mem_coe.mp hz)
  have h := profileSteps_wordProfileMultiset (e.val.val.val : Multiset ℤ) hge
  have hlist : e.val.val.val.countP (fun z : ℤ => decide ((z + 1).toNat = 0)) = K := by
    simpa [wordACount] using e.val.property
  have hcnt : (e.val.val.val : Multiset ℤ).countP (fun z : ℤ => (z + 1).toNat = 0) = K := by
    simpa [Multiset.coe_countP] using hlist
  have hprof : wordProfileMultiset (e.val.val.val : Multiset ℤ) = excursionProfile e := by
    rw [← wordProfile_eq_multiset e.val.val.val]
    rfl
  rw [hcnt, hprof] at h
  exact h

private lemma boltzmann_map_profileWord_eq (q : ℕ → ℝ≥0) {N K : ℕ}
    (hn : 2 ≤ N + 1) (hKpos : 1 ≤ K) (hK : K ≤ N + 1)
    (hZ : 0 < mapPartition q (N + 1) K) :
    (PMF.map (profileWord N K) (boltzmannMapPMF q (N + 1) K hZ)) =
      (PMF.map (fun w : LukaBridge (N + 1) K =>
        canonicalWord (N + 1) (w.val.val : Multiset ℤ))
        (lukaBridgeLaw (mapMobileTheta q) (N + 1) K
          (LukaBoundaryTransfer.lukaBridgeTotal_pos_of_compatible (mapMobileTheta q)
            hKpos hK (excursionTotal_pos q hn hZ)))) := by
  classical
  let θ := mapMobileTheta q
  let hexc := excursionTotal_pos q hn hZ
  let hb : 0 < lukaBridgeTotal θ (N + 1) K :=
    LukaBoundaryTransfer.lukaBridgeTotal_pos_of_compatible θ hKpos hK hexc
  have hprof := boltzmann_profile_eq_excursion q hn hZ
  let g : Multiset ℕ → Fin (N + 1) → ℤ :=
    fun d => canonicalWord (N + 1) (profileSteps K d)
  have hL : PMF.map (profileWord N K) (boltzmannMapPMF q (N + 1) K hZ) =
      (lukaExcursionLaw θ (N + 1) K hexc).map (g ∘ excursionProfile) := by
    have hfun : profileWord N K =
        g ∘ (fun M : MapsRootedCell (N + 1) K => mapHalfDegrees M.val) := by
      funext M
      rfl
    rw [hfun, ← PMF.map_comp, hprof, PMF.map_comp]
  have hL' : (g ∘ excursionProfile : LukaExcursion (N + 1) K → Fin (N + 1) → ℤ) =
      (fun e : LukaExcursion (N + 1) K =>
        canonicalWord (N + 1) (e.val.val.val : Multiset ℤ)) := by
    funext e
    change canonicalWord (N + 1) (profileSteps K (excursionProfile e)) =
      canonicalWord (N + 1) (e.val.val.val : Multiset ℤ)
    rw [profileSteps_excursionProfile e]
  rw [hL, hL']
  obtain ⟨hb', hmap⟩ :=
    LukaSmall.map_lukaVervaatWord_eq_lukaExcursionLaw θ (N + 1) K hKpos hK hexc
  have hb_eq : hb' = hb := Subsingleton.elim _ _
  have hrot : (fun e : LukaExcursion (N + 1) K =>
      canonicalWord (N + 1) (e.val.val.val : Multiset ℤ)) ∘ LukaSmall.lukaVervaatWord =
      (fun w : LukaBridge (N + 1) K =>
        canonicalWord (N + 1) (w.val.val : Multiset ℤ)) := by
    funext w
    change canonicalWord (N + 1) ((LukaSmall.lukaVervaatWord w).val.val.val : Multiset ℤ) =
      canonicalWord (N + 1) (w.val.val : Multiset ℤ)
    have hperm : (LukaSmall.lukaVervaatWord w).val.val.val.Perm w.val.val := by
      rw [LukaSmall.lukaVervaatWord_val]
      exact List.rotate_perm _ _
    have heq : ((LukaSmall.lukaVervaatWord w).val.val.val : Multiset ℤ) =
        (w.val.val : Multiset ℤ) := Multiset.coe_eq_coe.mpr hperm
    rw [heq]
  rw [← hmap, hb_eq, PMF.map_comp, hrot]

private lemma bridgePathLaw_eq_wordLaw_map {N : ℕ} (μ : Measure (PointedMap N))
    [IsProbabilityMeasure μ] (r : ℝ) :
    (bridgePathLaw μ r : Measure (D 1 ℝ)) =
      (((μ.map (codingWord N)).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin (N + 1)))))).map
        (fun q : (Fin (N + 1) → ℤ) × Equiv.Perm (Fin (N + 1)) =>
          bridgePath N r (fun i => q.1 (q.2 i)))) := by
  classical
  let ρ := Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin (N + 1))))
  let f : PointedMap N × Equiv.Perm (Fin (N + 1)) →
      (Fin (N + 1) → ℤ) × Equiv.Perm (Fin (N + 1)) :=
    Prod.map (codingWord N) id
  let G : (Fin (N + 1) → ℤ) × Equiv.Perm (Fin (N + 1)) → D 1 ℝ :=
    fun q => bridgePath N r (fun i => q.1 (q.2 i))
  let F : PointedMap N × Equiv.Perm (Fin (N + 1)) → D 1 ℝ :=
    fun q => bridgePath N r (arrangedSteps q.1 q.2)
  have hF : F = G ∘ f := by
    funext q
    simp only [F, G, f, Function.comp_apply]
    congr 1
  let _ : Finite (PointedMap N) :=
    BGW.RandomMaps.OrientedRootedPointedBipartiteMap.instFinite N
  have hf : Measurable f := Measurable.of_discrete
  have hG : Measurable G := measurable_of_countable _
  calc
    (bridgePathLaw μ r : Measure (D 1 ℝ)) = (μ.prod ρ).map F := rfl
    _ = ((μ.prod ρ).map f).map G := by
          rw [hF, Measure.map_map hG hf]
    _ = ((μ.map (codingWord N)).prod ρ).map G := by
          have hprod := Measure.map_prod_map μ ρ (Measurable.of_discrete (f := codingWord N))
            measurable_id
          simp only [Measure.map_id] at hprod
          rw [hprod]

private lemma bridgePathLaw_pointedLift_eq_bridgeWord {N K : ℕ} (q : ℕ → ℝ≥0)
    (hn : 2 ≤ N + 1) (hKpos : 1 ≤ K) (hK : K ≤ N + 1)
    (hZ : 0 < mapPartition q (N + 1) K)
    (hSteps : ∀ S : Set (Multiset ℤ),
      pointedLift (boltzmannMapPMF q (N + 1) K hZ) {m | codingSteps m ∈ S} =
        (boltzmannMapPMF q (N + 1) K hZ).toOuterMeasure
          {M | profileSteps K (mapHalfDegrees M.val) ∈ S})
    (r : ℝ) [IsProbabilityMeasure (pointedLift (boltzmannMapPMF q (N + 1) K hZ))] :
    (bridgePathLaw (pointedLift (boltzmannMapPMF q (N + 1) K hZ)) r : Measure (D 1 ℝ)) =
      ((PMF.map (lukaBridgeWord (n := N + 1) (K := K))
        (lukaBridgeLaw (mapMobileTheta q) (N + 1) K
          (LukaBoundaryTransfer.lukaBridgeTotal_pos_of_compatible (mapMobileTheta q)
            hKpos hK (excursionTotal_pos q hn hZ)))).toMeasure).map (bridgePath N r) := by
  classical
  let θ := mapMobileTheta q
  let hb : 0 < lukaBridgeTotal θ (N + 1) K :=
    LukaBoundaryTransfer.lukaBridgeTotal_pos_of_compatible θ hKpos hK
      (excursionTotal_pos q hn hZ)
  have hcod := pointedLift_map_codingWord (N := N) (K := K)
    (boltzmannMapPMF q (N + 1) K hZ) hSteps
  have hpmf := boltzmann_map_profileWord_eq q hn hKpos hK hZ
  have hcod' : (pointedLift (boltzmannMapPMF q (N + 1) K hZ)).map (codingWord N) =
      ((PMF.map (fun w : LukaBridge (N + 1) K =>
        canonicalWord (N + 1) (w.val.val : Multiset ℤ))
        (lukaBridgeLaw θ (N + 1) K hb)).toMeasure) := by
    rw [hcod, hpmf]
  rw [bridgePathLaw_eq_wordLaw_map (N := N)
    (μ := pointedLift (boltzmannMapPMF q (N + 1) K hZ)) (r := r)]
  rw [hcod']
  let A : Measure (Fin (N + 1) → ℤ) :=
    ((PMF.map (fun w : LukaBridge (N + 1) K =>
      canonicalWord (N + 1) (w.val.val : Multiset ℤ))
      (lukaBridgeLaw θ (N + 1) K hb)).toMeasure)
  let ρ := Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin (N + 1))))
  have hword : (A.prod ρ).map
      (fun q : (Fin (N + 1) → ℤ) × Equiv.Perm (Fin (N + 1)) => fun i => q.1 (q.2 i)) =
      ((PMF.map (lukaBridgeWord (n := N + 1) (K := K))
        (lukaBridgeLaw θ (N + 1) K hb)).toMeasure) := by
    simpa [A, ρ, θ] using lukaBridgeLaw_canonical_uniform_perm θ (N + 1) K hb
  have hbridgeMeas : Measurable (bridgePath N r : (Fin (N + 1) → ℤ) → D 1 ℝ) :=
    measurable_of_countable _
  calc
    ((A.prod ρ).map (fun q : (Fin (N + 1) → ℤ) × Equiv.Perm (Fin (N + 1)) =>
        bridgePath N r (fun i => q.1 (q.2 i))))
        = (((A.prod ρ).map (fun q : (Fin (N + 1) → ℤ) × Equiv.Perm (Fin (N + 1)) =>
            fun i => q.1 (q.2 i))).map (bridgePath N r)) := by
          rw [Measure.map_map hbridgeMeas (measurable_of_countable _)]
          rfl
    _ = (((PMF.map (lukaBridgeWord (n := N + 1) (K := K))
          (lukaBridgeLaw θ (N + 1) K hb)).toMeasure).map (bridgePath N r)) := by
          rw [hword]


private noncomputable def stableTightClockReal (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ ((n : ℝ) - 1) / (n : ℝ) then
    (n : ℝ) / ((n : ℝ) + 1) * t
  else
    (2 * (n : ℝ) * t - ((n : ℝ) - 1)) / ((n : ℝ) + 1)

private lemma stableTightClockReal_mem_Icc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ stableTightClockReal n t ∧ stableTightClockReal n t ≤ 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold stableTightClockReal
  by_cases h : t ≤ ((n : ℝ) - 1) / (n : ℝ)
  · rw [ite_eq_left h]
    constructor
    · positivity
    · have hcoef : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hden]
        linarith
      calc
        (n : ℝ) / ((n : ℝ) + 1) * t
            ≤ (n : ℝ) / ((n : ℝ) + 1) * 1 :=
              mul_le_mul_of_nonneg_left ht1 (by positivity)
        _ ≤ 1 := by simpa using hcoef
  · rw [ite_eq_right h]
    have hgt : ((n : ℝ) - 1) / (n : ℝ) < t := lt_of_not_ge h
    constructor
    · apply div_nonneg _ hden.le
      have hmul := mul_lt_mul_of_pos_left hgt hnR
      have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
        field_simp [hnR.ne']
      rw [hc] at hmul
      have hnonneg : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    · rw [div_le_one hden]
      have hnum : 2 * (n : ℝ) * t - ((n : ℝ) - 1) ≤ (n : ℝ) + 1 := by
        have hmul := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2 * (n : ℝ))
        nlinarith
      exact hnum

private lemma stableTightClockReal_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (stableTightClockReal n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro s t hst
  unfold stableTightClockReal
  by_cases hs : s ≤ ((n : ℝ) - 1) / (n : ℝ)
  · by_cases ht : t ≤ ((n : ℝ) - 1) / (n : ℝ)
    · rw [ite_eq_left hs, ite_eq_left ht]
      exact mul_lt_mul_of_pos_left hst (by positivity)
    · rw [ite_eq_left hs, ite_eq_right ht]
      have hs_le : (n : ℝ) / ((n : ℝ) + 1) * s ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
        calc
          (n : ℝ) / ((n : ℝ) + 1) * s
              ≤ (n : ℝ) / ((n : ℝ) + 1) * (((n : ℝ) - 1) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
          _ = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
                field_simp [hnR.ne']
      have ht_gt : ((n : ℝ) - 1) / ((n : ℝ) + 1) <
          (2 * (n : ℝ) * t - ((n : ℝ) - 1)) / ((n : ℝ) + 1) := by
        apply div_lt_div_of_pos_right _ hden
        have htgt : ((n : ℝ) - 1) / (n : ℝ) < t := lt_of_not_ge ht
        have hmul := mul_lt_mul_of_pos_left htgt hnR
        have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
          field_simp [hnR.ne']
        rw [hc] at hmul
        nlinarith
      exact lt_of_le_of_lt hs_le ht_gt
  · have ht : ¬ t ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      intro htt
      exact hs (le_trans hst.le htt)
    rw [ite_eq_right hs, ite_eq_right ht]
    apply div_lt_div_of_pos_right _ hden
    have := mul_lt_mul_of_pos_left hst (by positivity : 0 < 2 * (n : ℝ))
    nlinarith

private lemma stableTightClockReal_surj {n : ℕ} (hn : 0 < n) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, stableTightClockReal n t = y := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro y hy
  by_cases hyc : y ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1)
  · refine ⟨((n : ℝ) + 1) / (n : ℝ) * y, ?_, ?_⟩
    · constructor
      · exact mul_nonneg (by positivity) hy.1
      · have ht_le : ((n : ℝ) + 1) / (n : ℝ) * y ≤ ((n : ℝ) - 1) / (n : ℝ) := by
          calc
            ((n : ℝ) + 1) / (n : ℝ) * y
                ≤ ((n : ℝ) + 1) / (n : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hyc (by positivity)
            _ = ((n : ℝ) - 1) / (n : ℝ) := by
                  field_simp [hnR.ne']
        have hle1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hnR]
          linarith
        exact ht_le.trans hle1
    · unfold stableTightClockReal
      have ht_le : ((n : ℝ) + 1) / (n : ℝ) * y ≤ ((n : ℝ) - 1) / (n : ℝ) := by
        calc
          ((n : ℝ) + 1) / (n : ℝ) * y
              ≤ ((n : ℝ) + 1) / (n : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hyc (by positivity)
          _ = ((n : ℝ) - 1) / (n : ℝ) := by
                field_simp [hnR.ne']
      rw [ite_eq_left ht_le]
      field_simp [hnR.ne']
  · have hyc' : ((n : ℝ) - 1) / ((n : ℝ) + 1) < y := lt_of_not_ge hyc
    let t : ℝ := (((n : ℝ) + 1) * y + ((n : ℝ) - 1)) / (2 * (n : ℝ))
    have hnum_nonneg : 0 ≤ ((n : ℝ) + 1) * y + ((n : ℝ) - 1) := by
      have hnm1 : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact add_nonneg (mul_nonneg (by positivity) hy.1) hnm1
    have ht0 : 0 ≤ t := div_nonneg hnum_nonneg (by positivity)
    have ht1 : t ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 2 * (n : ℝ))]
      have hy1 := mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ (n : ℝ) + 1)
      nlinarith
    have ht_gt_thr : ((n : ℝ) - 1) / (n : ℝ) < t := by
      have hnum : 0 < ((n : ℝ) + 1) * y - ((n : ℝ) - 1) := by
        have hmul := mul_lt_mul_of_pos_left hyc' hden
        have hc : ((n : ℝ) + 1) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) = (n : ℝ) - 1 := by
          field_simp [hden.ne']
        rw [hc] at hmul
        linarith
      have hdiff : t - ((n : ℝ) - 1) / (n : ℝ) =
          (((n : ℝ) + 1) * y - ((n : ℝ) - 1)) / (2 * (n : ℝ)) := by
        dsimp [t]
        field_simp [hnR.ne']
        ring
      have hpos : 0 < (((n : ℝ) + 1) * y - ((n : ℝ) - 1)) / (2 * (n : ℝ)) :=
        div_pos hnum (by positivity)
      linarith
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    unfold stableTightClockReal
    rw [ite_eq_right (not_le.mpr ht_gt_thr)]
    dsimp [t]
    field_simp [hnR.ne', hden.ne']
    ring

private noncomputable def stableTightClock (n : ℕ) (hn : 0 < n) : TimeChange 1 :=
  let φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨stableTightClockReal n (t : ℝ),
      stableTightClockReal_mem_Icc hn t.2.1 t.2.2⟩
  StrictMono.orderIsoOfSurjective φ
    (fun s t hst => stableTightClockReal_strictMono hn hst)
    (by
      intro y
      obtain ⟨t, ht, hval⟩ := stableTightClockReal_surj hn (y : ℝ) y.2
      exact ⟨⟨t, ht⟩, Subtype.ext hval⟩)

private lemma stableTightClock_apply_of_le {n : ℕ} (hn : 0 < n) {t : Set.Icc (0 : ℝ) 1}
    (h : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)) :
    ((stableTightClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) =
      (n : ℝ) / ((n : ℝ) + 1) * (t : ℝ) := by
  change stableTightClockReal n (t : ℝ) = _
  unfold stableTightClockReal
  rw [ite_eq_left h]

private lemma stableTightClock_apply_of_gt {n : ℕ} (hn : 0 < n) {t : Set.Icc (0 : ℝ) 1}
    (h : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ)) :
    ((stableTightClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) =
      (2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1)) / ((n : ℝ) + 1) := by
  change stableTightClockReal n (t : ℝ) = _
  unfold stableTightClockReal
  rw [ite_eq_right (not_le.mpr h)]

private lemma stableTightClock_abs_sub_le {n : ℕ} (hn : 0 < n) (t : Set.Icc (0 : ℝ) 1) :
    |(((stableTightClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ))| ≤
      2 / ((n : ℝ) + 1) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases h : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)
  · rw [stableTightClock_apply_of_le hn h]
    have hval : (n : ℝ) / ((n : ℝ) + 1) * (t : ℝ) - (t : ℝ) =
        -((t : ℝ) / ((n : ℝ) + 1)) := by
      field_simp [hden.ne']
      ring
    rw [hval, abs_neg, abs_of_nonneg (div_nonneg t.2.1 hden.le)]
    have hle : (t : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right t.2.2 hden.le
    have hle2 : 1 / ((n : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) := by
      gcongr
      norm_num
    linarith
  · have hgt : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ) := lt_of_not_ge h
    rw [stableTightClock_apply_of_gt hn hgt]
    have hval : (2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1)) / ((n : ℝ) + 1) - (t : ℝ) =
        -((((n : ℝ) - 1) * (1 - (t : ℝ))) / ((n : ℝ) + 1)) := by
      field_simp [hden.ne']
      ring
    rw [hval, abs_neg]
    have hnum_nonneg : 0 ≤ ((n : ℝ) - 1) * (1 - (t : ℝ)) := by
      have hnm1 : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact mul_nonneg hnm1 (by linarith [t.2.2])
    rw [abs_of_nonneg (div_nonneg hnum_nonneg hden.le)]
    apply div_le_div_of_nonneg_right _ hden.le
    have h1t : 1 - (t : ℝ) ≤ 1 / (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hgt hnR
      have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
        field_simp [hnR.ne']
      rw [hc] at hmul
      have hle : 1 - 1 / (n : ℝ) ≤ (t : ℝ) := by
        have hthr : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
          field_simp [hnR.ne']
        exact (hthr ▸ hgt).le
      linarith
    have hprod : ((n : ℝ) - 1) * (1 - (t : ℝ)) ≤ 1 := by
      calc
        ((n : ℝ) - 1) * (1 - (t : ℝ)) ≤ (n : ℝ) * (1 - (t : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [t.2.2])
        _ ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h1t hnR.le
        _ = 1 := by field_simp [hnR.ne']
    linarith

private noncomputable def wordPrefix {m : ℕ} (x : Fin m → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, if h : j < m then x ⟨j, h⟩ else 0

private lemma wordPrefix_succ {m : ℕ} (x : Fin m → ℤ) {k : ℕ} (hk : k < m) :
    wordPrefix x (k + 1) = wordPrefix x k + x ⟨k, hk⟩ := by
  unfold wordPrefix
  rw [Finset.sum_range_succ]
  simp [hk]

private lemma sum_take_ofFn_eq_wordPrefix {m k : ℕ} (hk : k ≤ m) (x : Fin m → ℤ) :
    ((List.ofFn x).take k).sum = wordPrefix x k := by
  induction k with
  | zero => simp [wordPrefix]
  | succ k ih =>
      have hklt : k < m := by omega
      rw [List.sum_take_succ _ _ (by rw [List.length_ofFn]; exact hklt),
        ih (by omega), List.getElem_ofFn, wordPrefix_succ x hklt]

private lemma sum_filter_lt_eq_wordPrefix {m k : ℕ} (hk : k ≤ m) (x : Fin m → ℤ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), x i) = wordPrefix x k := by
  classical
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), x i) =
      ∑ i : Fin m, if (i : ℕ) < k then x i else 0 := by
    rw [Finset.sum_filter]
  rw [h1, Finset.sum_fin_eq_sum_range]
  let F : ℕ → ℤ := fun j => if h : j < m then x ⟨j, h⟩ else 0
  have hw : wordPrefix x k = ∑ j ∈ Finset.range k, F j := rfl
  rw [hw]
  have hEq : (∑ j ∈ Finset.range k, F j) =
      ∑ j ∈ Finset.range k,
        (if hj : j < m then (if j < k then x ⟨j, hj⟩ else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have hjm : j < m := lt_of_lt_of_le hjk hk
    simp [hjm, hjk, F]
  rw [hEq]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hk)
  intro j hjrange hjnot
  have hjm := Finset.mem_range.mp hjrange
  have hjk : ¬ j < k := by
    intro h
    exact hjnot (Finset.mem_range.mpr h)
  simp [hjm, hjk]

private lemma bridgePath_apply_wordPrefix {n : ℕ} (r : ℝ) (x : Fin (n + 1) → ℤ) (t : Set.Icc (0 : ℝ) 1) :
    bridgePath n r x t =
      ((wordPrefix x ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℤ) : ℝ) / r := by
  have hle : (n : ℝ) * (t : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    calc
      (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
      _ = (n : ℝ) := mul_one _
      _ ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hk : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n + 1 := by
    calc
      ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ)⌋₊ := Nat.floor_mono hle
      _ = n + 1 := Nat.floor_natCast (n + 1)
  change (((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), x i) : ℤ) : ℝ) / r = _
  rw [sum_filter_lt_eq_wordPrefix hk x]

private lemma stepPath_ofFn_apply {n : ℕ} (r : ℝ) (x : Fin (n + 1) → ℤ) (t : Set.Icc (0 : ℝ) 1) :
    stepPath (List.ofFn x) r t =
      ((wordPrefix x ⌊(((n + 1 : ℕ) : ℝ)) * (t : ℝ)⌋₊ : ℤ) : ℝ) / r := by
  have hle : (((n + 1 : ℕ) : ℝ)) * (t : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    calc
      (((n + 1 : ℕ) : ℝ)) * (t : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg _)
      _ = ((n + 1 : ℕ) : ℝ) := mul_one _
  have hk : ⌊(((n + 1 : ℕ) : ℝ)) * (t : ℝ)⌋₊ ≤ n + 1 := by
    calc
      ⌊(((n + 1 : ℕ) : ℝ)) * (t : ℝ)⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ)⌋₊ := Nat.floor_mono hle
      _ = n + 1 := Nat.floor_natCast (n + 1)
  change ((((List.ofFn x).take
      ⌊((List.ofFn x).length : ℝ) * (t : ℝ)⌋₊).sum : ℤ) : ℝ) / r = _
  rw [List.length_ofFn]
  rw [sum_take_ofFn_eq_wordPrefix hk x]


private lemma abs_wordPrefix_sub_adjacent {n : ℕ} (hn : 0 < n) (x : Fin (n + 1) → ℤ)
    {i j : ℕ} (hi1 : n - 1 ≤ i) (hi2 : i ≤ n)
    (hj1 : n - 1 ≤ j) (hj2 : j ≤ n + 1) :
    |(wordPrefix x i : ℝ) - (wordPrefix x j : ℝ)| ≤
      |(x ⟨n - 1, by omega⟩ : ℝ)| + |(x ⟨n, by omega⟩ : ℝ)| := by
  let A : ℤ := x ⟨n - 1, by omega⟩
  let B : ℤ := x ⟨n, by omega⟩
  have hWn : wordPrefix x n = wordPrefix x (n - 1) + A := by
    have h := wordPrefix_succ (m := n + 1) x (k := n - 1) (by omega)
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simpa [A, hn1] using h
  have hWn1 : wordPrefix x (n + 1) = wordPrefix x n + B := by
    have h := wordPrefix_succ (m := n + 1) x (k := n) (by omega)
    simpa [B] using h
  have hcastWn : (wordPrefix x n : ℝ) = (wordPrefix x (n - 1) : ℝ) + (A : ℝ) := by
    rw [hWn]
    push_cast
    rfl
  have hcastWn1 : (wordPrefix x (n + 1) : ℝ) = (wordPrefix x n : ℝ) + (B : ℝ) := by
    rw [hWn1]
    push_cast
    rfl
  have hcastWn1' : (wordPrefix x (n + 1) : ℝ) =
      (wordPrefix x (n - 1) : ℝ) + (A : ℝ) + (B : ℝ) := by
    rw [hcastWn1, hcastWn]
  have hA : |(A : ℝ)| ≤ |(A : ℝ)| + |(B : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
  have hB : |(B : ℝ)| ≤ |(A : ℝ)| + |(B : ℝ)| := le_add_of_nonneg_left (abs_nonneg _)
  have hAB : |(A : ℝ) + (B : ℝ)| ≤ |(A : ℝ)| + |(B : ℝ)| := abs_add_le _ _
  have hi_cases : i = n - 1 ∨ i = n := by omega
  have hj_cases : j = n - 1 ∨ j = n ∨ j = n + 1 := by omega
  rcases hi_cases with hi | hi
  · subst i
    rcases hj_cases with hj | hj | hj
    · subst j
      simp only [sub_self, abs_zero]
      positivity
    · subst j
      rw [hcastWn]
      rw [show (wordPrefix x (n - 1) : ℝ) - ((wordPrefix x (n - 1) : ℝ) + (A : ℝ)) =
        -(A : ℝ) by ring]
      rw [abs_neg]
      exact hA
    · subst j
      rw [hcastWn1']
      rw [show (wordPrefix x (n - 1) : ℝ) -
        ((wordPrefix x (n - 1) : ℝ) + (A : ℝ) + (B : ℝ)) = -((A : ℝ) + (B : ℝ)) by ring]
      rw [abs_neg]
      exact hAB
  · subst i
    rcases hj_cases with hj | hj | hj
    · subst j
      rw [hcastWn]
      rw [show (wordPrefix x (n - 1) : ℝ) + (A : ℝ) - (wordPrefix x (n - 1) : ℝ) =
        (A : ℝ) by ring]
      exact hA
    · subst j
      rw [hcastWn]
      rw [show (wordPrefix x (n - 1) : ℝ) + (A : ℝ) -
        ((wordPrefix x (n - 1) : ℝ) + (A : ℝ)) = 0 by ring, abs_zero]
      positivity
    · subst j
      rw [hcastWn1, hcastWn]
      rw [show (wordPrefix x (n - 1) : ℝ) + (A : ℝ) -
        ((wordPrefix x (n - 1) : ℝ) + (A : ℝ) + (B : ℝ)) = -(B : ℝ) by ring]
      rw [abs_neg]
      exact hB

private lemma dist_bridgePath_stepPath_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (x : Fin (n + 1) → ℤ) :
    dist (bridgePath n r x) (stepPath (List.ofFn x) r) ≤
      2 / ((n : ℝ) + 1) +
        (|(x ⟨n - 1, by omega⟩ : ℝ)| + |(x ⟨n, by omega⟩ : ℝ)|) / r := by
  let σ : TimeChange 1 := stableTightClock n hn
  have hdisp : (⨆ t : Set.Icc (0 : ℝ) 1,
      |((σ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|) ≤ 2 / ((n : ℝ) + 1) :=
    ciSup_le fun t => stableTightClock_abs_sub_le hn t
  have hpath : (⨆ t : Set.Icc (0 : ℝ) 1,
      dist (bridgePath n r x t) (stepPath (List.ofFn x) r (σ t))) ≤
      (|(x ⟨n - 1, by omega⟩ : ℝ)| + |(x ⟨n, by omega⟩ : ℝ)|) / r := by
    refine ciSup_le fun t => ?_
    let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
    let k' : ℕ := ⌊((n + 1 : ℕ) : ℝ) * ((σ t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊
    have hBP : bridgePath n r x t = (wordPrefix x k : ℝ) / r := by
      simpa [k] using bridgePath_apply_wordPrefix r x t
    have hSP : stepPath (List.ofFn x) r (σ t) = (wordPrefix x k' : ℝ) / r := by
      simpa [k'] using stepPath_ofFn_apply r x (σ t)
    have hdist_eq : dist ((wordPrefix x k : ℝ) / r) ((wordPrefix x k' : ℝ) / r) =
        |(wordPrefix x k : ℝ) - (wordPrefix x k' : ℝ)| / r := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr]
    rw [hBP, hSP, hdist_eq]
    by_cases hle : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)
    · have hmul : ((n + 1 : ℕ) : ℝ) * ((σ t : Set.Icc (0 : ℝ) 1) : ℝ) =
          (n : ℝ) * (t : ℝ) := by
        rw [stableTightClock_apply_of_le hn hle]
        push_cast
        field_simp
      have hk'eq : k' = k := by
        dsimp [k', k]
        rw [hmul]
      rw [hk'eq, sub_self, abs_zero, zero_div]
      positivity
    · have hgt : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ) := lt_of_not_ge hle
      have hmul : ((n + 1 : ℕ) : ℝ) * ((σ t : Set.Icc (0 : ℝ) 1) : ℝ) =
          2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) := by
        rw [stableTightClock_apply_of_gt hn hgt]
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        push_cast
        field_simp [hden.ne']
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk1 : n - 1 ≤ k := by
        rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) t.2.1)]
        have hm := mul_lt_mul_of_pos_left hgt hnR
        have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
          field_simp [hnR.ne']
        rw [hc] at hm
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn]
          norm_num
        rw [hcast]
        exact hm.le
      have hk2 : k ≤ n := by
        have hle1 : (n : ℝ) * (t : ℝ) ≤ n := by
          calc
            (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
            _ = n := mul_one _
        have := Nat.floor_mono hle1
        simpa [k] using this
      have hk'1 : n - 1 ≤ k' := by
        have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hm := mul_lt_mul_of_pos_left hgt hnR
        have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
          field_simp [hnR.ne']
        rw [hc] at hm
        have hu_gt : (n : ℝ) - 1 < 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) := by
          nlinarith
        dsimp [k']
        rw [hmul, Nat.le_floor_iff (le_trans hn1 hu_gt.le)]
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn]
          norm_num
        rw [hcast]
        exact hu_gt.le
      have hk'2 : k' ≤ n + 1 := by
        have ht1' : 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) ≤ ((n + 1 : ℕ) : ℝ) := by
          have hmul2 := mul_le_mul_of_nonneg_left t.2.2 (by positivity : 0 ≤ 2 * (n : ℝ))
          push_cast
          nlinarith
        have hu_le : 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) ≤ ((n + 1 : ℕ) : ℝ) := ht1'
        dsimp [k']
        rw [hmul]
        calc
          ⌊2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1)⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ)⌋₊ :=
            Nat.floor_mono hu_le
          _ = n + 1 := Nat.floor_natCast (n + 1)
      have hnum := abs_wordPrefix_sub_adjacent hn x hk1 hk2 hk'1 hk'2
      exact div_le_div_of_nonneg_right hnum hr.le
  have hA_nonneg : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  have hB_nonneg : 0 ≤
      (|(x ⟨n - 1, by omega⟩ : ℝ)| + |(x ⟨n, by omega⟩ : ℝ)|) / r := by positivity
  have hdist : dist (bridgePath n r x) (stepPath (List.ofFn x) r) ≤
      max (⨆ t : Set.Icc (0 : ℝ) 1, |((σ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|)
        (⨆ t : Set.Icc (0 : ℝ) 1,
          dist (bridgePath n r x t) (stepPath (List.ofFn x) r (σ t))) := by
    rw [dist_eq_j1Dist]
    exact j1Dist_le_timeChange_cost zero_le_one _ _ σ
  calc
    dist (bridgePath n r x) (stepPath (List.ofFn x) r)
        ≤ max (⨆ t : Set.Icc (0 : ℝ) 1, |((σ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|)
            (⨆ t : Set.Icc (0 : ℝ) 1,
              dist (bridgePath n r x t) (stepPath (List.ofFn x) r (σ t))) := hdist
    _ ≤ 2 / ((n : ℝ) + 1) +
          (|(x ⟨n - 1, by omega⟩ : ℝ)| + |(x ⟨n, by omega⟩ : ℝ)|) / r := by
          apply max_le
          · exact hdisp.trans (le_add_of_nonneg_right hB_nonneg)
          · exact hpath.trans (le_add_of_nonneg_left hA_nonneg)

private lemma lukaBridge_stepPath_limit_rescale {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    {hb : ∀ j, 0 < lukaBridgeTotal θ (n j) (K j)}
    {S R : ℕ → ℝ} (hS : ∀ j, 0 < S j) (hR : ∀ᶠ j in atTop, 0 < R j)
    {Q : ProbabilityMeasure (D 1 ℝ)}
    (hratio : Tendsto (fun j => S j / R j) atTop (𝓝 1))
    (hlim : Tendsto (fun j => pmfProbability ((lukaBridgeLaw θ (n j) (K j) (hb j)).map
      (fun w : LukaBridge (n j) (K j) => stepPath w.val.val (S j)))) atTop (𝓝 Q)) :
    Tendsto (fun j => pmfProbability ((lukaBridgeLaw θ (n j) (K j) (hb j)).map
      (fun w : LukaBridge (n j) (K j) => stepPath w.val.val (R j)))) atTop (𝓝 Q) := by
  have hlim' := LukaBoundary.tendsto_luka_map_mulPath hlim (by norm_num : (1 : ℝ) ≠ 0) hratio
  have hQ1 : Q.map (mulPath (1 : ℝ)) = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (mulPath (T := 1) (1 : ℝ)) (Q : Measure (D 1 ℝ)) = _
    rw [show mulPath (T := 1) (1 : ℝ) = id by
      funext f
      apply BGW.Skorokhod.ext
      intro t
      exact one_mul _, Measure.map_id]
  rw [hQ1] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [hR] with j hj
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (mulPath (S j / R j))
      (PMF.toMeasure (PMF.map (fun w : LukaBridge (n j) (K j) =>
        stepPath w.val.val (S j)) (lukaBridgeLaw θ (n j) (K j) (hb j)))) =
    PMF.toMeasure (PMF.map (fun w : LukaBridge (n j) (K j) =>
      stepPath w.val.val (R j)) (lukaBridgeLaw θ (n j) (K j) (hb j)))
  rw [PMF.toMeasure_map (f := mulPath (S j / R j))
    (p := PMF.map (fun w : LukaBridge (n j) (K j) =>
      stepPath w.val.val (S j)) (lukaBridgeLaw θ (n j) (K j) (hb j)))
    (measurable_mulPath _)]
  congr 1
  rw [PMF.map_comp]
  apply congrArg (fun f : LukaBridge (n j) (K j) → D 1 ℝ =>
    PMF.map f (lukaBridgeLaw θ (n j) (K j) (hb j)))
  funext w
  apply BGW.Skorokhod.ext
  intro t
  change (S j / R j) * stepPath w.val.val (S j) t = stepPath w.val.val (R j) t
  simp only [stepPath]
  have hcn : (((S j / R j) *
      ((((w.val.val.take ⌊(w.val.val.length : ℝ) * (t : ℝ)⌋₊).sum : ℤ) : ℝ) / S j)) =
      (((w.val.val.take ⌊(w.val.val.length : ℝ) * (t : ℝ)⌋₊).sum : ℤ) : ℝ) / R j) := by
    field_simp [(hS j).ne', hj.ne']
  exact hcn

/-- Pre-Vervaat convergence of the rescaled coding bridges of Boltzmann maps in the stable
boundary regime of Theorem 5.5. The scale and pin are those needed for the limiting
stable bridge with drift. -/
theorem tendsto_lukaBridge_stepPath_of_boundaryStep
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes (mapMobileTheta q) n K)
    (hn : Tendsto n atTop atTop)
    {ρ : ℝ≥0} (b : BoundaryStep (mapMobileTheta q) ρ)
    {α : ℝ} (hα : α < 2) {L : ℝ → ℝ} {r : ℕ → ℝ} {lam : ℝ}
    (hst : BoundaryStableStep b.law α L) (hr : StableNorming b.law α L r)
    (hdev : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    Tendsto (fun j => pmfProbability
      ((lukaBridgeLaw (mapMobileTheta q) (n j) (K j)
        (lukaBridgeTotal_pos_of_compatible (mapMobileTheta q)
          (h j).1 (h j).2.1 (h j).2.2)).map
        (fun w : LukaBridge (n j) (K j) =>
          stepPath w.val.val
            (mapBoundaryMean b ^ (-1 / α) * r (n j)))))
      atTop (𝓝 (centeredStableBridgeLaw α
        (mapBoundaryMean b ^ (1 / α) * lam / mapBoundaryComplement b))) := by
  classical
  let θ := mapMobileTheta q
  let m := mapBoundaryMean b
  let δ := mapBoundaryComplement b
  have hdev' : Tendsto (fun j => lukaLeafDeviation b.law (n j) (K j) / r (n j))
      atTop (𝓝 lam) := by
    simpa [mapBoundaryExcess, lukaLeafDeviation, mapBoundaryComplement, lukaComplement,
      mapBoundaryMean, lukaNonleafMass, m, δ] using hdev
  have hδ : δ ∈ Set.Ioo 0 1 := by
    have h := (nonnegative_boundary_proportions b hst.1.2.2.1).1
    simpa [δ, mapBoundaryComplement, lukaComplement, lukaNonleafMass, mapBoundaryMean] using h
  have hm : 0 < m := by
    have ha := lukaNonleafMass_pos_of_boundaryStep b
    have hd := hδ.1
    change 0 < lukaNonleafMass b.law / m at hd
    exact (div_pos_iff.mp hd).elim (fun h => h.2) (fun h => (ha.not_gt h.1).elim)
  obtain ⟨_, hfrac0, hK0, hN⟩ := finite_boundary_proportions h b hn hst hr hdev'
  have hfrac : Tendsto (fun j => ((n j - K j : ℕ) : ℝ) / n j) atTop (𝓝 δ) := by
    simpa [δ, mapBoundaryComplement, lukaComplement, lukaNonleafMass, mapBoundaryMean] using hfrac0
  have hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 (1 - δ)) := by
    simpa [δ, mapBoundaryComplement, lukaComplement, lukaNonleafMass, mapBoundaryMean] using hK0
  let N : ℕ → ℕ := fun j => n j - K j
  let T : ℕ → ℝ := fun j => r (n j)
  have hT : Tendsto T atTop atTop := hr.1.comp hn
  have hTpos : ∀ᶠ j in atTop, 0 < T j := hT.eventually_gt_atTop 0
  have hα' : 1 < α ∧ α ≤ 2 := ⟨hst.1.1, le_of_lt hα⟩
  have him : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure b.law) := hst.1.2.2.1
  let lukaBoundaryProbability : IsProbabilityMeasure (stepIntegerMeasure b.law) :=
    stepIntegerMeasure_isProbability b.law
  have hf : ¬ FiniteSecondMoment b.law := by
    intro hfi
    have hαeq : α = 2 :=
      hst.1.2.2.2.2.eq_two_of_integrable_sq (stepIntegerMeasure_natural b.law) hfi
    linarith
  obtain ⟨i, d, hd, hs, hspan, _⟩ := exists_spanOne_nonnegativeLukaWeights b
  obtain ⟨y, hy, hypos⟩ := exists_compressed_luka_rows h hd hs
  let c := boundaryStep_compressWeights (boundaryStep_nonnegativeLukaWeights b) hd hs
  let rc := if FiniteSecondMoment b.law then
    fun l : ℕ => Real.sqrt ((l : ℝ) * variance (stepIntegerMeasure c.law) / 2)
    else fun l : ℕ => r l / ((d : ℝ) * lukaNonleafMass b.law ^ (1 / α))
  let s := if FiniteSecondMoment b.law then
      (d : ℝ) * Real.sqrt (δ * variance (stepIntegerMeasure c.law) /
        variance (stepIntegerMeasure b.law))
    else m ^ (-1 / α)
  let pin := lam / δ / s
  have ⟨hsc, hrc⟩ := boundaryStableStep_and_norming_compressed b hst hr hd hs
  have hrc' : StableNorming c.law α (boundarySlowFactor c.law α) rc := hrc
  have ⟨hs0, hratio⟩ := tendsto_compressed_luka_scale (N := N) b hst hr hd hs hn hfrac
  change 0 < s at hs0
  change Tendsto (fun j => (d : ℝ) * rc (N j) / T j) atTop (𝓝 s) at hratio
  obtain ⟨hpath, _, _⟩ := compressed_luka_bridge_limits h b hn him hr.1 hdev' hd hs hspan
    y hy hypos hN rc hs0 hratio hsc hrc'
  let w := nonnegativeLukaWeights θ
  let p (j : ℕ) : 0 < normalizer w (N j) (K j - 1) :=
    (lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1
      (lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2)).1
  let S (j : ℕ) := (d : ℝ) * positiveRowScale (rc (N j))
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hS (j : ℕ) : 0 < S j := by
    apply mul_pos hdR
    unfold positiveRowScale
    split <;> positivity
  have hrcTop : Tendsto (fun j => rc (N j)) atTop atTop := hrc'.1.comp hN
  have hStop : Tendsto S atTop atTop :=
    (hrcTop.const_mul_atTop hdR).congr' (by
      filter_upwards [hrcTop.eventually_gt_atTop 0] with j hj
      change 0 < rc (N j) at hj
      simp [S, positiveRowScale, hj])
  have hratioS : Tendsto (fun j => S j / T j) atTop (𝓝 s) :=
    hratio.congr' (by
      filter_upwards [hrcTop.eventually_gt_atTop 0] with j hj
      change 0 < rc (N j) at hj
      simp [S, positiveRowScale, hj])
  have hp := tendsto_nonleaf_path_of_compressed hd hs hy hypos p (fun j => rc (N j)) hrcTop hpath
  have hsize : Tendsto (fun j => (n j : ℝ) / T j ^ 2) atTop
      (𝓝 (if FiniteSecondMoment b.law then 2 / variance (stepIntegerMeasure b.law) else 0)) :=
    (length_div_norming_sq b hst hr).comp hn
  have hsize' : Tendsto (fun j => (n j : ℝ) / T j ^ 2) atTop (𝓝 0) := by
    simpa [hf] using hsize
  have hsmall : Tendsto (fun j => (n j : ℝ) / S j ^ 2) atTop (𝓝 0) := by
    have hh := hsize'.div (hratioS.pow 2) (sq_pos_of_pos hs0).ne'
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hTpos] with j hj
    change ((n j : ℝ) / T j ^ 2) / ((S j / T j) ^ 2) = _
    field_simp [(hS j).ne', hj.ne']
  let L (j : ℕ) := positiveRowScale (Real.sqrt ((n j : ℝ) * ((1 - δ) * (1 - (1 - δ)))))
  have hLform (j : ℕ) : L j = Real.sqrt ((n j : ℝ) * ((1 - δ) * δ)) := by
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.mpr (by have := (h j).1; have := (h j).2.1; omega)
    simp only [L, sub_sub_cancel]
    exact ite_eq_left (Real.sqrt_pos.mpr (mul_pos hn0 (mul_pos (sub_pos.mpr hδ.2) hδ.1)))
  have hL (j : ℕ) : 0 < L j := by
    unfold L positiveRowScale
    split <;> positivity
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hLdivS : Tendsto (fun j => L j / S j) atTop (𝓝 0) := by
    have hlim := (hsmall.mul_const ((1 - δ) * δ)).sqrt
    simp only [zero_mul, Real.sqrt_zero] at hlim
    refine hlim.congr fun j => ?_
    rw [hLform, div_mul_eq_mul_div, Real.sqrt_div (by
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sub_nonneg.mpr hδ.2.le) hδ.1.le)),
      Real.sqrt_sq (hS j).le]
  have hLdivN : Tendsto (fun j => L j / (n j - K j : ℕ)) atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := Real.sqrt ((1 - δ) * δ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp hnR)).div hfrac hδ.1.ne'
    simp only [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0, hN.eventually_gt_atTop 0] with j hj hjN
    have hNj : (0 : ℝ) < (n j - K j : ℕ) := Nat.cast_pos.mpr hjN
    rw [hLform, Real.sqrt_mul hj.le]
    change (Real.sqrt ((1 - δ) * δ) / Real.sqrt (n j) /
      ((n j - K j : ℕ) / (n j : ℝ))) = _
    field_simp [Real.sqrt_ne_zero'.mpr hj]
    rw [Real.sq_sqrt hj.le]
  have hinv := hfrac.inv₀ hδ.1.ne'
  simp only [inv_div] at hinv
  have hmask := hLdivS.mul hinv
  rw [zero_mul] at hmask
  have herror : Tendsto (fun j => ((K j : ℝ) / (n j - K j : ℕ) + 1) / |S j|) atTop (𝓝 0) := by
    have hAbs := hStop.congr (f₂ := fun j => |S j|) (fun j => (abs_of_pos (hS j)).symm)
    have hh := ((hK.div hfrac hδ.1.ne').add_const 1).div_atTop hAbs
    refine hh.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0] with j hj
    dsimp
    rw [div_div_div_cancel_right₀ hj.ne']
  let qmask (j : ℕ) := binaryMaskLaw (n j) (K j)
    (binaryMask_normalizer_pos (n j) (K j) (h j).2.1)
  have hq := tendsto_mask_rows hn (fun j => (h j).2.1) (sub_pos.mpr hδ.2)
    (by linarith [hδ.1] : 1 - δ < 1) hK
  have hterminal : ∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw α pin : Measure (D 1 ℝ)),
      ContinuousAt f ⟨1, zero_le_one, le_rfl⟩ := by
    filter_upwards [ae_endpoints_centeredStableBridgeLaw hα' pin] with f hf
    let t : unitInterval := ⟨1, zero_le_one, le_rfl⟩
    change ContinuousAt f t
    rw [ContinuousAt, ← nhdsLT_sup_nhdsGE t, tendsto_sup]
    have he : Function.leftLim f t = f t := hf.2.2.trans hf.2.1.symm
    refine ⟨by simpa only [he] using (isCadlag f).tendsto_nhdsLT_leftLim t, ?_⟩
    have ht : Set.Ici t = {t} := by
      ext x
      change t ≤ x ↔ x = t
      constructor
      · intro hx
        exact le_antisymm (show x ≤ t from x.2.2) hx
      · rintro rfl
        exact le_rfl
    rw [ht]
    exact continuousWithinAt_singleton.tendsto
  have hlimN := tendsto_separatedLukaLaw_negligible (fun j => (h j).1) (fun j => (h j).2.1)
    (fun j => law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (p j)) qmask S L
    (fun j => (hS j).ne') (fun j => (hL j).ne') hN hLdivN herror hmask hterminal hp hq
  let hb (j : ℕ) := lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2
  have hlimBridge : Tendsto (fun j => pmfProbability
      ((lukaBridgeLaw θ (n j) (K j) (hb j)).map
        (fun w : LukaBridge (n j) (K j) => stepPath w.val.val (S j))))
      atTop (𝓝 (centeredStableBridgeLaw α pin)) := by
    refine hlimN.congr fun j => ?_
    obtain ⟨_, _, he⟩ := lukaBridgeLaw_map_stepPath_eq_separated θ (n j) (K j)
      (h j).1 (h j).2.1 (hb j) (S j)
    exact congrArg pmfProbability he
  have hspin : s = m ^ (-1 / α) := by
    simp only [s, hf, ↓reduceIte]
  let R (j : ℕ) := m ^ (-1 / α) * T j
  have hmneg : m ^ (-1 / α) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  have hRpos : ∀ᶠ j in atTop, 0 < R j :=
    hTpos.mono fun j hj => mul_pos (Real.rpow_pos_of_pos hm _) hj
  have hratioR : Tendsto (fun j => S j / R j) atTop (𝓝 1) := by
    have hS_m : Tendsto (fun j => S j / T j) atTop (𝓝 (m ^ (-1 / α))) := by
      simpa [hspin] using hratioS
    have hdiv := hS_m.div_const (m ^ (-1 / α))
    rw [div_self hmneg] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hTpos] with j hj
    change (S j / T j) / (m ^ (-1 / α)) = S j / (m ^ (-1 / α) * T j)
    field_simp [hj.ne', hmneg]
  have hlimR := lukaBridge_stepPath_limit_rescale (hb := hb) (S := S) (R := R)
    hS hRpos hratioR hlimBridge
  have hpin : pin = m ^ (1 / α) * lam / δ := by
    rw [show pin = lam / δ / s from rfl, hspin, show -1 / α = -(1 / α) by ring,
      Real.rpow_neg hm.le]
    rw [div_inv_eq_mul, mul_div_assoc]
    ring
  have hlimFinal : Tendsto (fun j => pmfProbability
      ((lukaBridgeLaw θ (n j) (K j) (hb j)).map
        (fun w : LukaBridge (n j) (K j) => stepPath w.val.val (R j))))
      atTop (𝓝 (centeredStableBridgeLaw α (m ^ (1 / α) * lam / δ))) := by
    simpa [hpin] using hlimR
  simpa [θ, m, δ, R, T] using hlimFinal

private noncomputable instance mapsStableTightLukaBridgeMeasurableSpace (n K : ℕ) :
    MeasurableSpace (LukaBridge n K) := ⊤

private noncomputable instance mapsStableTightLukaBridgeMeasurableSingleton (n K : ℕ) :
    MeasurableSingletonClass (LukaBridge n K) := ⟨fun _ => trivial⟩

private lemma list_abs_sum_eq (l : List ℤ) (hge : ∀ z ∈ l, -1 ≤ z) :
    ((l.map fun z : ℤ => |(z : ℝ)|).sum) =
      2 * (l.countP (fun z : ℤ => decide (z = -1)) : ℝ) + (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons z tl ih =>
      have hzt : ∀ u ∈ tl, -1 ≤ u := fun u hu => hge u (List.mem_cons_of_mem z hu)
      have hz := hge z (List.mem_cons_self ..)
      rw [List.map_cons, List.sum_cons, List.sum_cons, List.countP_cons, ih hzt]
      by_cases hneg : z = -1
      · subst z
        have hdec : decide ((-1 : ℤ) = -1) = true := by simp
        have h1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
        simp
        ring
      · have hpos : 0 ≤ z := by omega
        have h1 : |(z : ℝ)| = (z : ℝ) := abs_of_nonneg (by exact_mod_cast hpos)
        simp [hneg, h1]
        ring

private lemma lukaBridgeWord_abs_sum {n K : ℕ} (w : LukaBridge n K) :
    (∑ i : Fin n, |(lukaBridgeWord w i : ℝ)|) = 2 * (K : ℝ) - 1 := by
  let l := w.val.val
  have hl : l.length = n := w.val.property.1
  have hof : List.ofFn (fun i : Fin n => l.getD (i : ℕ) 0) = l := ofFn_getD_eq_self hl
  have hcount : l.countP (fun z : ℤ => decide (z = -1)) = K := by
    have hw : l.countP (fun z : ℤ => decide ((z + 1).toNat = 0)) = K := by
      simpa [wordACount, l] using w.property
    rw [← hw]
    apply List.countP_congr
    intro z hz
    have hzge : -1 ≤ z := w.val.property.2.1 z hz
    by_cases h : z = -1
    · subst z
      simp
    · have hne : (z + 1).toNat ≠ 0 := by omega
      simp [h, hne]
  have hsum := list_abs_sum_eq l w.val.property.2.1
  have hsumval : l.sum = -1 := w.val.property.2.2
  have hrel : (∑ i : Fin n, |(lukaBridgeWord w i : ℝ)|) =
      ((l.map fun z : ℤ => |(z : ℝ)|).sum) := by
    have h1 : (fun i : Fin n => |(lukaBridgeWord w i : ℝ)|) =
        (fun i : Fin n => (fun z : ℤ => |(z : ℝ)|) (l.getD (i : ℕ) 0)) := rfl
    rw [h1, ← List.sum_ofFn]
    change (List.ofFn ((fun z : ℤ => |(z : ℝ)|) ∘
      fun i : Fin n => l.getD (i : ℕ) 0)).sum = _
    rw [← List.map_ofFn, hof]
  rw [hrel, hsum, hcount, hsumval]
  push_cast
  ring

private lemma toMeasure_lukaBridgeLaw_singleton {θ : ℕ → ℝ≥0} {n K : ℕ}
    (hb : 0 < lukaBridgeTotal θ n K) (w : LukaBridge n K) :
    (lukaBridgeLaw θ n K hb).toMeasure {w} = lukaBridgeLaw θ n K hb w := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w)]

private lemma lukaBridgeLaw_lintegral_coord_eq
    (θ : ℕ → ℝ≥0) (n K : ℕ) (hb : 0 < lukaBridgeTotal θ n K) (i j : Fin n) :
    (∫⁻ w : LukaBridge n K, ENNReal.ofReal |(lukaBridgeWord w i : ℝ)| ∂
        (lukaBridgeLaw θ n K hb).toMeasure) =
      ∫⁻ w : LukaBridge n K, ENNReal.ofReal |(lukaBridgeWord w j : ℝ)| ∂
        (lukaBridgeLaw θ n K hb).toMeasure := by
  let L := lukaBridgeLaw θ n K hb
  let π : Equiv.Perm (Fin n) := Equiv.swap i j
  let e := permBridgeEquiv n K π
  have he : Measurable e := Measurable.of_discrete
  have hmeas : Measurable (fun w : LukaBridge n K =>
      ENNReal.ofReal |(lukaBridgeWord w i : ℝ)|) := Measurable.of_discrete
  have hmap : L.toMeasure.map e = L.toMeasure := by
    have h : L.map e = L := lukaBridgeLaw_map_permBridgeEquiv θ n K hb π
    calc
      L.toMeasure.map e = (L.map e).toMeasure := PMF.toMeasure_map e L he
      _ = L.toMeasure := by rw [h]
  calc
    (∫⁻ w : LukaBridge n K, ENNReal.ofReal |(lukaBridgeWord w i : ℝ)| ∂L.toMeasure)
        = ∫⁻ w : LukaBridge n K, ENNReal.ofReal |(lukaBridgeWord w i : ℝ)| ∂
            (L.toMeasure.map e) := by rw [hmap]
    _ = ∫⁻ w : LukaBridge n K,
          ENNReal.ofReal |(lukaBridgeWord (e w) i : ℝ)| ∂L.toMeasure := by
          rw [lintegral_map hmeas he]
    _ = ∫⁻ w : LukaBridge n K,
          ENNReal.ofReal |(lukaBridgeWord w j : ℝ)| ∂L.toMeasure := by
          apply lintegral_congr
          intro w
          change ENNReal.ofReal |(lukaBridgeWord (permuteLukaBridge n K π w) i : ℝ)| =
            ENNReal.ofReal |(lukaBridgeWord w j : ℝ)|
          rw [lukaBridgeWord_permute π w]
          simp [π]

private lemma lukaBridgeLaw_coord_lintegral_le_two
    (θ : ℕ → ℝ≥0) {n K : ℕ} (hKpos : 1 ≤ K) (hKn : K ≤ n)
    (hb : 0 < lukaBridgeTotal θ n K) (i : Fin n) :
    (∫⁻ w : LukaBridge n K, ENNReal.ofReal |(lukaBridgeWord w i : ℝ)| ∂
        (lukaBridgeLaw θ n K hb).toMeasure) ≤ 2 := by
  let L := lukaBridgeLaw θ n K hb
  let I := ∫⁻ w : LukaBridge n K, ENNReal.ofReal |(lukaBridgeWord w i : ℝ)| ∂L.toMeasure
  have hmeas (j : Fin n) : Measurable (fun w : LukaBridge n K =>
      ENNReal.ofReal |(lukaBridgeWord w j : ℝ)|) := Measurable.of_discrete
  have hsum_fun (w : LukaBridge n K) :
      (∑ j : Fin n, ENNReal.ofReal |(lukaBridgeWord w j : ℝ)|) =
        ENNReal.ofReal (2 * (K : ℝ) - 1) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
    congr 1
    exact lukaBridgeWord_abs_sum w
  have hsum_int :
      (∑ j : Fin n, ∫⁻ w : LukaBridge n K,
        ENNReal.ofReal |(lukaBridgeWord w j : ℝ)| ∂L.toMeasure) =
        ∫⁻ w : LukaBridge n K, ENNReal.ofReal (2 * (K : ℝ) - 1) ∂L.toMeasure := by
    rw [← lintegral_finsetSum Finset.univ (fun j _ => hmeas j)]
    apply lintegral_congr
    intro w
    exact hsum_fun w
  have hconst : (∫⁻ w : LukaBridge n K, ENNReal.ofReal (2 * (K : ℝ) - 1) ∂L.toMeasure) =
      ENNReal.ofReal (2 * (K : ℝ) - 1) := by
    rw [lintegral_const]
    simp [L]
  have hall_eq : (∑ j : Fin n, ∫⁻ w : LukaBridge n K,
      ENNReal.ofReal |(lukaBridgeWord w j : ℝ)| ∂L.toMeasure) =
      (n : ℝ≥0∞) * I := by
    calc
      (∑ j : Fin n, ∫⁻ w : LukaBridge n K,
          ENNReal.ofReal |(lukaBridgeWord w j : ℝ)| ∂L.toMeasure)
          = ∑ j : Fin n, I := by
            apply Finset.sum_congr rfl
            intro j _
            exact lukaBridgeLaw_lintegral_coord_eq θ n K hb j i
      _ = (n : ℝ≥0∞) * I := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp
  have hcalc : (n : ℝ≥0∞) * I = ENNReal.ofReal (2 * (K : ℝ) - 1) := by
    rw [← hall_eq, hsum_int, hconst]
  have hnpos : 0 < n := by omega
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hnpos)
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hbound : ENNReal.ofReal (2 * (K : ℝ) - 1) ≤ (n : ℝ≥0∞) * 2 := by
    have hreal : 2 * (K : ℝ) - 1 ≤ 2 * (n : ℝ) := by
      have hKle : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKn
      linarith
    have hofn : ENNReal.ofReal (2 * (n : ℝ)) = (n : ℝ≥0∞) * 2 := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp [mul_comm]
    rw [← hofn]
    exact ENNReal.ofReal_le_ofReal hreal
  have h2 : I * (n : ℝ≥0∞) ≤ 2 * (n : ℝ≥0∞) := by
    rw [mul_comm I, mul_comm (2 : ℝ≥0∞)]
    rw [hcalc]
    exact hbound
  exact (ENNReal.mul_le_mul_iff_left hn0 hntop).mp h2

private lemma lukaBridgeLaw_coord_tail_real_le
    (θ : ℕ → ℝ≥0) {n K : ℕ} (hKpos : 1 ≤ K) (hKn : K ≤ n)
    (hb : 0 < lukaBridgeTotal θ n K) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    (lukaBridgeLaw θ n K hb).toMeasure.real
      {w : LukaBridge n K | t < |(lukaBridgeWord w i : ℝ)|} ≤ 2 / t := by
  let L := lukaBridgeLaw θ n K hb
  let f : LukaBridge n K → ℝ≥0∞ := fun w => ENNReal.ofReal |(lukaBridgeWord w i : ℝ)|
  have hf : Measurable f := Measurable.of_discrete
  have hsub : {w : LukaBridge n K | t < |(lukaBridgeWord w i : ℝ)|} ⊆
      {w : LukaBridge n K | ENNReal.ofReal t ≤ f w} := by
    intro w hw
    exact ENNReal.ofReal_le_ofReal hw.le
  have hmarkov : ENNReal.ofReal t *
      L.toMeasure {w : LukaBridge n K | ENNReal.ofReal t ≤ f w} ≤
        ∫⁻ w : LukaBridge n K, f w ∂L.toMeasure :=
    mul_meas_ge_le_lintegral hf (ENNReal.ofReal t)
  have hle : ENNReal.ofReal t *
      L.toMeasure {w : LukaBridge n K | t < |(lukaBridgeWord w i : ℝ)|} ≤ 2 := by
    calc
      ENNReal.ofReal t * L.toMeasure {w : LukaBridge n K | t < |(lukaBridgeWord w i : ℝ)|}
          ≤ ENNReal.ofReal t * L.toMeasure {w : LukaBridge n K | ENNReal.ofReal t ≤ f w} := by
            gcongr
      _ ≤ ∫⁻ w : LukaBridge n K, f w ∂L.toMeasure := hmarkov
      _ ≤ 2 := lukaBridgeLaw_coord_lintegral_le_two θ hKpos hKn hb i
  have hreal := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hle
  rw [ENNReal.toReal_mul] at hreal
  have hof : (ENNReal.ofReal t).toReal = t := ENNReal.toReal_ofReal ht.le
  rw [hof] at hreal
  have hreal' : t * L.toMeasure.real
      {w : LukaBridge n K | t < |(lukaBridgeWord w i : ℝ)|} ≤ 2 := by
    simpa [measureReal_def] using hreal
  rw [le_div_iff₀ ht]
  simpa [mul_comm] using hreal'

private lemma pmfProbability_map_eq_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (p : PMF α) (f : α → β) (hf : Measurable f) :
    pmfProbability (PMF.map f p) = (pmfProbability p).map f := by
  apply ProbabilityMeasure.toMeasure_injective
  exact (PMF.toMeasure_map f p hf).symm

private lemma bridgePathLaw_pointedLift_eq_map_bridgePath {N K : ℕ} (q : ℕ → ℝ≥0)
    (hn : 2 ≤ N + 1) (hKpos : 1 ≤ K) (hK : K ≤ N + 1)
    (hZ : 0 < mapPartition q (N + 1) K)
    (hSteps : ∀ S : Set (Multiset ℤ),
      pointedLift (boltzmannMapPMF q (N + 1) K hZ) {m | codingSteps m ∈ S} =
        (boltzmannMapPMF q (N + 1) K hZ).toOuterMeasure
          {M | profileSteps K (mapHalfDegrees M.val) ∈ S})
    (r : ℝ) [IsProbabilityMeasure (pointedLift (boltzmannMapPMF q (N + 1) K hZ))] :
    (bridgePathLaw (pointedLift (boltzmannMapPMF q (N + 1) K hZ)) r :
        ProbabilityMeasure (D 1 ℝ)) =
      (pmfProbability (lukaBridgeLaw (mapMobileTheta q) (N + 1) K
        (LukaBoundaryTransfer.lukaBridgeTotal_pos_of_compatible (mapMobileTheta q)
          hKpos hK (excursionTotal_pos q hn hZ)))).map
        (fun w : LukaBridge (N + 1) K =>
          bridgePath N r (lukaBridgeWord w)) := by
  classical
  let θ := mapMobileTheta q
  let hb : 0 < lukaBridgeTotal θ (N + 1) K :=
    LukaBoundaryTransfer.lukaBridgeTotal_pos_of_compatible θ hKpos hK
      (excursionTotal_pos q hn hZ)
  let L := lukaBridgeLaw θ (N + 1) K hb
  let F : LukaBridge (N + 1) K → D 1 ℝ := fun w => bridgePath N r (lukaBridgeWord w)
  have hFmeas : Measurable F := measurable_of_countable _
  apply ProbabilityMeasure.toMeasure_injective
  rw [bridgePathLaw_pointedLift_eq_bridgeWord q hn hKpos hK hZ hSteps r]
  change ((PMF.map (lukaBridgeWord (n := N + 1) (K := K)) L).toMeasure).map
      (bridgePath N r) = L.toMeasure.map F
  rw [PMF.toMeasure_map (bridgePath N r)
    (p := PMF.map (lukaBridgeWord (n := N + 1) (K := K)) L)
    (measurable_of_countable _)]
  rw [PMF.map_comp]
  rw [PMF.toMeasure_map F L hFmeas]
  rfl

private lemma bridgePathLaw_boltzmann_tendsto_of_stepPath
    (q : ℕ → ℝ≥0) (N K : ℕ → ℕ)
    (hNtop : Tendsto N atTop atTop) (hNpos : ∀ j, 1 ≤ N j)
    (hKpos : ∀ j, 1 ≤ K j) (hKn : ∀ j, K j ≤ N j + 1)
    (hZ : ∀ j, 0 < mapPartition q (N j + 1) (K j))
    (hSteps : ∀ j (S : Set (Multiset ℤ)),
      pointedLift (boltzmannMapPMF q (N j + 1) (K j) (hZ j)) {m | codingSteps m ∈ S} =
        (boltzmannMapPMF q (N j + 1) (K j) (hZ j)).toOuterMeasure
          {M | profileSteps (K j) (mapHalfDegrees M.val) ∈ S})
    [∀ j, IsProbabilityMeasure (pointedLift (boltzmannMapPMF q (N j + 1) (K j) (hZ j)))]
    (R : ℕ → ℝ) (hRpos : ∀ j, 0 < R j) (hRtop : Tendsto R atTop atTop)
    {Q : ProbabilityMeasure (D 1 ℝ)}
    (hstep : Tendsto (fun j => pmfProbability ((lukaBridgeLaw (mapMobileTheta q) (N j + 1) (K j)
      (LukaBoundaryTransfer.lukaBridgeTotal_pos_of_compatible (mapMobileTheta q) (hKpos j) (hKn j)
        (excursionTotal_pos q (by have := hNpos j; omega) (hZ j)))).map
      (fun w : LukaBridge (N j + 1) (K j) => stepPath w.val.val (R j)))) atTop (𝓝 Q)) :
    Tendsto (fun j => (bridgePathLaw (pointedLift (boltzmannMapPMF q (N j + 1) (K j) (hZ j))) (R j) :
        ProbabilityMeasure (D 1 ℝ))) atTop (𝓝 Q) := by
  classical
  let θ := mapMobileTheta q
  let hb : ∀ j, 0 < lukaBridgeTotal θ (N j + 1) (K j) := fun j =>
    LukaBoundaryTransfer.lukaBridgeTotal_pos_of_compatible θ (hKpos j) (hKn j)
      (excursionTotal_pos q (by have := hNpos j; omega) (hZ j))
  let L : ∀ j, PMF (LukaBridge (N j + 1) (K j)) := fun j =>
    lukaBridgeLaw θ (N j + 1) (K j) (hb j)
  let μ : ∀ j, ProbabilityMeasure (LukaBridge (N j + 1) (K j)) := fun j =>
    pmfProbability (L j)
  let F : ∀ j, LukaBridge (N j + 1) (K j) → D 1 ℝ := fun j w =>
    bridgePath (N j) (R j) (lukaBridgeWord w)
  let G : ∀ j, LukaBridge (N j + 1) (K j) → D 1 ℝ := fun j w =>
    stepPath w.val.val (R j)
  have hF : ∀ j, Measurable (F j) := fun _ => measurable_of_countable _
  have hG : ∀ j, Measurable (G j) := fun _ => measurable_of_countable _
  have hlimG : Tendsto (fun j => (μ j).map (G j)) atTop (𝓝 Q) := by
    refine hstep.congr fun j => ?_
    exact pmfProbability_map_eq_map (L j) (G j) (hG j)
  have herr : ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
      (μ j : Measure (LukaBridge (N j + 1) (K j))).real
        {w | ε < dist (F j w) (G j w)}) atTop (𝓝 0) := by
    intro ε hε
    have hAcmp : Tendsto (fun j => 2 / ((N j : ℝ) + 1)) atTop (𝓝 0) := by
      have hNcast : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hNtop
      have hNadd : Tendsto (fun j => (N j : ℝ) + 1) atTop atTop :=
        hNcast.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hNadd
    have hevA : ∀ᶠ j in atTop, 2 / ((N j : ℝ) + 1) < ε / 2 :=
      hAcmp.eventually_lt_const (half_pos hε)
    have hBcmp : Tendsto (fun j => 16 / (ε * R j)) atTop (𝓝 0) := by
      have hden : Tendsto (fun j => ε * R j) atTop atTop :=
        hRtop.const_mul_atTop hε
      exact (tendsto_const_nhds (x := (16 : ℝ))).div_atTop hden
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hBcmp
    filter_upwards [hevA, hRtop.eventually_gt_atTop 0] with j hAj hRj
    let t : ℝ := ε * R j / 4
    have ht : 0 < t := by positivity
    let i₁ : Fin (N j + 1) := ⟨N j - 1, by omega⟩
    let i₂ : Fin (N j + 1) := ⟨N j, by omega⟩
    let S1 : Set (LukaBridge (N j + 1) (K j)) :=
      {w | t < |(lukaBridgeWord w i₁ : ℝ)|}
    let S2 : Set (LukaBridge (N j + 1) (K j)) :=
      {w | t < |(lukaBridgeWord w i₂ : ℝ)|}
    have hsub : {w : LukaBridge (N j + 1) (K j) | ε < dist (F j w) (G j w)} ⊆ S1 ∪ S2 := by
      intro w hw
      change ε < dist (F j w) (G j w) at hw
      have hd := dist_bridgePath_stepPath_le (n := N j) (by have := hNpos j; omega) (hRpos j) (lukaBridgeWord w)
      have hlist : List.ofFn (lukaBridgeWord w) = w.val.val := by
        simpa [lukaBridgeWord] using ofFn_getD_eq_self w.val.property.1
      rw [hlist] at hd
      have hd' : dist (F j w) (G j w) ≤ 2 / ((N j : ℝ) + 1) +
          (|(lukaBridgeWord w i₁ : ℝ)| + |(lukaBridgeWord w i₂ : ℝ)|) / R j := by
        simpa [F, G, i₁, i₂] using hd
      have hgt : ε / 2 < (|(lukaBridgeWord w i₁ : ℝ)| +
          |(lukaBridgeWord w i₂ : ℝ)|) / R j := by
        have h1 : ε / 2 < dist (F j w) (G j w) - 2 / ((N j : ℝ) + 1) := by linarith
        have h2 : dist (F j w) (G j w) - 2 / ((N j : ℝ) + 1) ≤
            (|(lukaBridgeWord w i₁ : ℝ)| + |(lukaBridgeWord w i₂ : ℝ)|) / R j := by linarith
        linarith
      by_contra hnot
      have hnot1 : ¬ (t < |(lukaBridgeWord w i₁ : ℝ)|) := fun h => hnot (Or.inl h)
      have hnot2 : ¬ (t < |(lukaBridgeWord w i₂ : ℝ)|) := fun h => hnot (Or.inr h)
      have hle1 : |(lukaBridgeWord w i₁ : ℝ)| ≤ t := le_of_not_gt hnot1
      have hle2 : |(lukaBridgeWord w i₂ : ℝ)| ≤ t := le_of_not_gt hnot2
      have : (|(lukaBridgeWord w i₁ : ℝ)| +
          |(lukaBridgeWord w i₂ : ℝ)|) / R j ≤ (t + t) / R j := by
        gcongr
      have ht2 : (t + t) / R j = ε / 2 := by
        dsimp [t]
        field_simp [hRj.ne']
        ring
      linarith
    calc
      (μ j : Measure (LukaBridge (N j + 1) (K j))).real
          {w | ε < dist (F j w) (G j w)}
          ≤ (μ j : Measure (LukaBridge (N j + 1) (K j))).real (S1 ∪ S2) :=
            measureReal_mono hsub
      _ ≤ (μ j : Measure (LukaBridge (N j + 1) (K j))).real S1 +
            (μ j : Measure (LukaBridge (N j + 1) (K j))).real S2 :=
            measureReal_union_le S1 S2
      _ ≤ 2 / t + 2 / t := by
            gcongr
            · change (L j).toMeasure.real S1 ≤ 2 / t
              exact lukaBridgeLaw_coord_tail_real_le θ (hKpos j) (hKn j) (hb j) i₁ ht
            · change (L j).toMeasure.real S2 ≤ 2 / t
              exact lukaBridgeLaw_coord_tail_real_le θ (hKpos j) (hKn j) (hb j) i₂ ht
      _ = 16 / (ε * R j) := by
            dsimp [t]
            field_simp [hε.ne', hRj.ne']
            ring
  have hlimF := tendsto_probabilityMap_of_error_probability (μ := μ) (F := F) (G := G) (ν := Q) hF hG herr hlimG
  refine hlimF.congr fun j => ?_
  rw [bridgePathLaw_pointedLift_eq_map_bridgePath q (by have := hNpos j; omega)
    (hKpos j) (hKn j) (hZ j) (hSteps j) (R j)]

private lemma centeredStableBridgeLaw_eq_stableDriftBridgeLaw (α ϑ : ℝ) :
    centeredStableBridgeLaw α ϑ = stableDriftBridgeLaw α ϑ := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (driftPath ϑ) (BGW.StableTrees.stableBridgeAtLaw α ϑ : Measure (D 1 ℝ)) =
    Measure.map (addLinear (-ϑ)) (BGW.StableTrees.stableBridgeAtLaw α ϑ : Measure (D 1 ℝ))
  congr 1
  funext f
  apply BGW.Skorokhod.ext
  intro t
  change f t - linearPath ϑ t = f t + (-ϑ) * (t : ℝ)
  rw [show linearPath ϑ t = ϑ * (t : ℝ) from rfl]
  ring


private lemma stableTight_seqCompact_closure_of_subseq
    (f : ℕ → ProbabilityMeasure MeasuredGHSpace.{0})
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
        Tendsto (f ∘ φ ∘ χ) atTop (𝓝 Λ)) :
    IsCompact (closure (range f)) := by
  classical
  let _ : PseudoMetricSpace (ProbabilityMeasure MeasuredGHSpace.{0}) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have hchoose : ∀ n, ∃ k : ℕ, dist (x n) (f k) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
    rcases hy with ⟨k, rfl⟩
    exact ⟨k, hdist⟩
  choose k hk using hchoose
  by_cases hconst : ∃ b, ∀ N, ∃ n > N, k n = b
  · rcases hconst with ⟨b, hb⟩
    obtain ⟨φ, hφm, hφb⟩ := Nat.exists_strictMono_subsequence hb
    refine ⟨f b, subset_closure ⟨b, rfl⟩, φ, hφm, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hφtop : Tendsto φ atTop atTop := hφm.tendsto_atTop
    have hbound : ∀ n, dist (x (φ n)) (f b) ≤ 1 / ((φ n : ℝ) + 1) := by
      intro n
      have h := (hk (φ n)).le
      have hkb : k (φ n) = b := hφb n
      simpa [hkb, dist_comm] using h
    have hzero : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφtop
    exact squeeze_zero (fun n => dist_nonneg) hbound hzero
  · have hfin : ∀ b, {n | k n = b}.Finite := by
      intro b
      by_contra hinf
      refine hconst ⟨b, fun N => ?_⟩
      by_contra hno
      push Not at hno
      apply hinf
      refine (Finset.finite_toSet (Finset.range (N + 1))).subset ?_
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      exact hno n (by omega) hn
    have hk_tendsto : Tendsto k atTop atTop := by
      rw [tendsto_atTop]
      intro B
      have hset : {n | k n ≤ B}.Finite := by
        have hsubs : {n | k n ≤ B} ⊆ ⋃ b ∈ Finset.range (B + 1), {n | k n = b} := by
          intro n hn
          simp only [Set.mem_ofPred_eq] at hn
          exact Set.mem_iUnion₂.mpr
            ⟨k n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩
        exact ((Finset.finite_toSet (Finset.range (B + 1))).biUnion
          (fun b _ => hfin b)).subset hsubs
      obtain ⟨N, hN⟩ := hset.bddAbove
      refine eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩
      by_contra hlt
      have hmem : k n ≤ B := le_of_lt (lt_of_not_ge hlt)
      have hleN : n ≤ N := hN (a := n) hmem
      exact (not_le_of_gt (by omega : N < n)) hleN
    obtain ⟨φ, hφm, hψm⟩ := strictMono_subseq_of_tendsto_atTop hk_tendsto
    let ψ : ℕ → ℕ := k ∘ φ
    have hψ : StrictMono ψ := hψm
    obtain ⟨χ, Λ, hχm, hlim⟩ := hsub ψ hψ
    refine ⟨Λ, ?_, φ ∘ χ, hφm.comp hχm, ?_⟩
    · refine isClosed_closure.mem_of_tendsto hlim ?_
      filter_upwards with n
      exact subset_closure ⟨ψ (χ n), rfl⟩
    · have hφχ_top : Tendsto (fun n => φ (χ n)) atTop atTop :=
        (hφm.comp hχm).tendsto_atTop
      have hdist0 : Tendsto (fun n => dist (f (ψ (χ n))) (x (φ (χ n)))) atTop (𝓝 0) := by
        have hsmall : Tendsto (fun n => 1 / ((φ (χ n) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφχ_top
        refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hsmall
        have h := (hk (φ (χ n))).le
        dsimp [ψ]
        simpa [dist_comm] using h
      exact hlim.congr_dist hdist0

private lemma stableTight_tightness_of_subseq
    (f : ℕ → ProbabilityMeasure MeasuredGHSpace.{0})
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
        Tendsto (f ∘ φ ∘ χ) atTop (𝓝 Λ)) :
    IsTightMeasureSet (range fun k => (f k : Measure MeasuredGHSpace.{0})) := by
  have hcomp := stableTight_seqCompact_closure_of_subseq f hsub
  have hset : (range fun k => (f k : Measure MeasuredGHSpace.{0})) =
      {((μ : ProbabilityMeasure MeasuredGHSpace.{0}) : Measure MeasuredGHSpace.{0}) |
        μ ∈ (range f : Set (ProbabilityMeasure MeasuredGHSpace.{0}))} := by
    ext x
    simp [Set.mem_range]
  rw [hset]
  exact MeasureTheory.isTightMeasureSet_of_isCompact_closure (𝓧 := MeasuredGHSpace.{0})
    (S := range f) hcomp

private lemma scaledSamplingLaw_map_scale {n K : ℕ} (p : PMF (MapsRootedCell n K))
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (scaledSamplingLaw p d hd).map (MeasuredGHSpace.scale c hc) =
      scaledSamplingLaw p (c * d) (mul_pos hc hd) := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold scaledSamplingLaw
  change Measure.map (MeasuredGHSpace.scale c hc)
      (PMF.toMeasure (p.map fun M => MeasuredGHSpace.scale d hd (mapSpace M.val))) =
    PMF.toMeasure (p.map fun M => MeasuredGHSpace.scale (c * d) (mul_pos hc hd) (mapSpace M.val))
  rw [PMF.toMeasure_map _ _ (MeasuredGHSpace.measurable_scale c hc), PMF.map_comp]
  congr 2
  funext M
  exact scale_mul c d hc hd (mapSpace M.val)

private lemma isTightMeasureSet_range_scale {f : ℕ → Measure MeasuredGHSpace.{0}}
    (hf : IsTightMeasureSet (Set.range f)) {C : ℝ} (hC : 0 < C) :
    IsTightMeasureSet (Set.range fun j => (f j).map (MeasuredGHSpace.scale C hC)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hf ⊢
  intro ε hε
  obtain ⟨K, hK, hmass⟩ := hf ε hε
  let K' : Set MeasuredGHSpace.{0} := MeasuredGHSpace.scale C hC '' K
  have hK' : IsCompact K' := hK.image (MeasuredGHSpace.continuous_scale C hC)
  refine ⟨K', hK', ?_⟩
  rintro μ ⟨j, rfl⟩
  have hsub : (MeasuredGHSpace.scale C hC) ⁻¹' K'ᶜ ⊆ Kᶜ := by
    intro x hx hxK
    exact hx ⟨x, hxK, rfl⟩
  have hmeas : Measurable (MeasuredGHSpace.scale C hC) :=
    (MeasuredGHSpace.continuous_scale C hC).measurable
  rw [Measure.map_apply hmeas hK'.isClosed.measurableSet.compl]
  exact (measure_mono hsub).trans (hmass (f j) ⟨j, rfl⟩)

private lemma scaledSamplingLaw_congr_scale {n K : ℕ} (p : PMF (MapsRootedCell n K))
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c = d) :
    scaledSamplingLaw p c hc = scaledSamplingLaw p d hd := by
  subst d
  rfl

/-- Tightness in Theorem 5.5 from the pointed-lift properties and the stable boundary bridge limit. -/
theorem stable_boltzmann_tight_of_pointedLift
    (hProb : ∀ {n K : ℕ} (p : PMF (MapsRootedCell n K)), IsProbabilityMeasure (pointedLift p))
    (hDep : ∀ {n K : ℕ} (p : PMF (MapsRootedCell n K)),
      (∀ M N, mapHalfDegrees M.val = mapHalfDegrees N.val → p M = p N) →
      LevyMaps.DependsOnFaceDegrees (pointedLift p))
    (hSteps : ∀ {n K : ℕ} (p : PMF (MapsRootedCell n K)) (S : Set (Multiset ℤ)),
      pointedLift p {m | LevyMaps.codingSteps m ∈ S} =
        p.toOuterMeasure {M | profileSteps K (mapHalfDegrees M.val) ∈ S})
    (hSpace : ∀ {n K : ℕ} (p : PMF (MapsRootedCell n K)) [IsProbabilityMeasure (pointedLift p)]
      {r : ℝ} (hr : 0 < r), LevyMaps.rescaledMapLaw (pointedLift p) r hr =
        scaledSamplingLaw p (Real.sqrt (2 * r))⁻¹ (by positivity))
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (hα : α < 2) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (hst : BoundaryStableStep b.law α L) (hr : StableNorming b.law α L r)
    (hdev : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    (∀ᶠ j in atTop, 0 < r (n j)) ∧ IsTightMeasureSet (Set.range fun j =>
      (boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹ :
        Measure MeasuredGHSpace.{0})) := by
  classical
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.sub_le _ _) setup.faces
  have hR := hr.1.comp hn
  refine ⟨hR.eventually_gt_atTop 0, ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (setup.compatible.and
    (setup.vertices.eventually_gt_atTop 0 |>.and
      ((setup.faces.eventually_gt_atTop 0).and (hR.eventually_ge_atTop 1))))
  let f := fun j : ℕ => j + J
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat J
  let N0 : ℕ → ℕ := n ∘ f
  let K0 : ℕ → ℕ := K ∘ f
  have hrow (j : ℕ) : 0 < mapPartition q (N0 j) (K0 j) ∧ 0 < K0 j ∧
      K0 j < N0 j ∧ 1 ≤ r (N0 j) := by
    obtain ⟨hz, hk, hF, hrj⟩ := hJ (f j) (by dsimp [f]; omega)
    exact ⟨hz, hk, by change K (f j) < n (f j); omega, hrj⟩
  let hZ0 (j : ℕ) : 0 < mapPartition q (N0 j) (K0 j) := (hrow j).1
  have hN0top : Tendsto N0 atTop atTop := hn.comp hf
  have hK0top : Tendsto K0 atTop atTop := setup.vertices.comp hf
  have hrow_eq : ∀ j, K0 j < N0 j ∧ 0 < K0 j := fun j => ⟨(hrow j).2.2.1, (hrow j).2.1⟩
  let θ := mapMobileTheta q
  have hCompatN : CompatibleLukaSizes θ N0 K0 := by
    have hc := compatibleLukaSizes_of_mapPartition q N0 K0
      (fun j => (hrow j).2.1) (fun j => (hrow j).2.2.1) hZ0
    simpa [θ] using hc
  let M : ℕ → ℕ := fun j => N0 j - 1
  let Nm : ℕ → ℕ := fun j => M j + 1
  have hMN : ∀ j, Nm j = N0 j := fun j => by
    dsimp [Nm, M]
    have h1 := (hrow j).2.2.1
    have h2 := (hrow j).2.1
    omega
  have hMtop : Tendsto M atTop atTop := by
    rw [tendsto_atTop]
    intro B
    have hev := hN0top.eventually_ge_atTop (B + 1)
    filter_upwards [hev] with j hj
    dsimp [M]
    omega
  have hNm_top : Tendsto Nm atTop atTop :=
    hN0top.congr' (Eventually.of_forall fun j => (hMN j).symm)
  have hMpos : ∀ j, 1 ≤ M j := by
    intro j
    have h1 := (hrow j).2.2.1
    have h2 := (hrow j).2.1
    dsimp [M]
    omega
  have hK0pos : ∀ j, 1 ≤ K0 j := fun j => (hrow j).2.1
  have hK0leM : ∀ j, K0 j ≤ M j + 1 := by
    intro j
    have h := (hrow j).2.2.1
    rw [← hMN j] at h
    exact le_of_lt (by simpa [Nm] using h)
  have hZ_boltz : ∀ j, 0 < mapPartition q (Nm j) (K0 j) := by
    intro j
    rw [hMN j]
    exact hZ0 j
  have hdev0 : Tendsto (fun j => mapBoundaryExcess b (N0 j) (K0 j) / r (N0 j))
      atTop (𝓝 lam) := hdev.comp hf
  have hdevM : Tendsto (fun j => mapBoundaryExcess b (Nm j) (K0 j) / r (Nm j))
      atTop (𝓝 lam) := by
    refine hdev0.congr' ?_
    filter_upwards with j
    rw [hMN j]
  have hCompatM : CompatibleLukaSizes θ Nm K0 := by
    intro j
    have hc := hCompatN j
    rw [hMN j]
    exact hc
  let m := mapBoundaryMean b
  let δ := mapBoundaryComplement b
  let ϑ : ℝ := m ^ (1 / α) * lam / δ
  have hδ : δ ∈ Set.Ioo 0 1 := by
    have h := (nonnegative_boundary_proportions b hst.1.2.2.1).1
    simpa [δ, mapBoundaryComplement, lukaComplement, lukaNonleafMass, mapBoundaryMean] using h
  have hm : 0 < m := by
    have ha := lukaNonleafMass_pos_of_boundaryStep b
    have hd := hδ.1
    change 0 < lukaNonleafMass b.law / m at hd
    exact (div_pos_iff.mp hd).elim (fun h => h.2) (fun h => (ha.not_gt h.1).elim)
  let Q : ProbabilityMeasure (D 1 ℝ) := stableDriftBridgeLaw α ϑ
  let R : ℕ → ℝ := fun j => m ^ (-1 / α) * r (Nm j)
  have hRrow (j : ℕ) : 0 < r (Nm j) := by
    have h1 := (hrow j).2.2.2
    rw [hMN j]
    exact lt_of_lt_of_le zero_lt_one h1
  have hRpos (j : ℕ) : 0 < R j := by
    exact mul_pos (Real.rpow_pos_of_pos hm _) (hRrow j)
  have hRtop : Tendsto R atTop atTop :=
    (hr.1.comp hNm_top).const_mul_atTop (Real.rpow_pos_of_pos hm _)
  have hstepM := tendsto_lukaBridge_stepPath_of_boundaryStep q Nm K0 hCompatM hNm_top
    b hα hst hr hdevM
  have hNm2 : ∀ j, 2 ≤ Nm j := by
    intro j
    rw [hMN j]
    have h1 := (hrow j).2.2.1
    have h2 := (hrow j).2.1
    omega
  have hstepQ : Tendsto (fun j => pmfProbability
      ((lukaBridgeLaw (mapMobileTheta q) (Nm j) (K0 j)
        (lukaBridgeTotal_pos_of_compatible (mapMobileTheta q) (hK0pos j) (hK0leM j)
          (excursionTotal_pos q (hNm2 j) (hZ_boltz j)))).map
        (fun w : LukaBridge (Nm j) (K0 j) => stepPath w.val.val (R j))))
      atTop (𝓝 Q) := by
    have hQeq : centeredStableBridgeLaw α ϑ = Q := by
      dsimp [Q]
      rw [centeredStableBridgeLaw_eq_stableDriftBridgeLaw]
    rw [← hQeq]
    simpa [θ, ϑ, m, δ, R] using hstepM
  let pB : ∀ j, PMF (MapsRootedCell (Nm j) (K0 j)) := fun j =>
    boltzmannMapPMF q (Nm j) (K0 j) (hZ_boltz j)
  have hStepsB : ∀ j (S : Set (Multiset ℤ)),
      pointedLift (pB j) {m | codingSteps m ∈ S} =
        (pB j).toOuterMeasure {M | profileSteps (K0 j) (mapHalfDegrees M.val) ∈ S} :=
    fun j S => hSteps (p := pB j) S
  have mapsStableTightLiftedProbability : ∀ j, IsProbabilityMeasure (pointedLift (pB j)) :=
    fun j => hProb (pB j)
  have hbridgeB := bridgePathLaw_boltzmann_tendsto_of_stepPath q M K0 hMtop hMpos hK0pos hK0leM
    hZ_boltz hStepsB R hRpos hRtop hstepQ
  have hdepB : ∀ j, LevyMaps.DependsOnFaceDegrees (pointedLift (pB j)) := by
    intro j
    refine hDep (pB j) ?_
    intro M1 M2 hdeg
    simp only [pB, boltzmannMapPMF_apply]
    congr 1
    simp [mapFaceWeight, hdeg]
  have hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
        Tendsto ((fun j => (LevyMaps.rescaledMapLaw (pointedLift (pB j)) (R j) (hRpos j) :
          ProbabilityMeasure MeasuredGHSpace.{0})) ∘ φ ∘ χ) atTop (𝓝 Λ) := by
    intro φ hφ
    obtain ⟨ψ, hψ, hMφψ⟩ :=
      strictMono_subseq_of_tendsto_atTop (hMtop.comp hφ.tendsto_atTop)
    let Nseq : ℕ → ℕ := fun k => M (φ (ψ k))
    let pseq : ∀ k, PMF (MapsRootedCell (Nseq k + 1) (K0 (φ (ψ k)))) :=
      fun k => pB (φ (ψ k))
    let Rseq : ℕ → ℝ := fun k => R (φ (ψ k))
    have hRseqpos : ∀ k, 0 < Rseq k := fun k => hRpos (φ (ψ k))
    have hRseqtop : Tendsto Rseq atTop atTop :=
      hRtop.comp ((hφ.comp hψ).tendsto_atTop)
    have hbridge_seq : Tendsto (fun k => LevyMaps.bridgePathLaw (pointedLift (pseq k)) (Rseq k))
        atTop (𝓝 Q) := by
      have hcomp := hbridgeB.comp ((hφ.comp hψ).tendsto_atTop)
      exact hcomp
    have mapsStableTightSeqProbability :
        ∀ k, IsProbabilityMeasure (pointedLift (pseq k)) :=
      fun k => mapsStableTightLiftedProbability (φ (ψ k))
    have hT : (stableDriftTriple α ϑ).Admissible :=
      (Cor31.stableDriftBridge_spec.{0} (α := α) (ϑ := ϑ) ⟨hst.1.1, hα⟩).1
    obtain ⟨P, hP, hX⟩ := exists_isLevyProcess (T := stableDriftTriple α ϑ) hT
    let Pp : ProbabilityMeasure DLoc := ⟨P, hP⟩
    have hXp : IsLevyProcess (stableDriftTriple α ϑ) id (Pp : Measure DLoc) := by
      simpa [Pp] using hX
    obtain ⟨hint, hQ⟩ :=
      (Cor31.stableDriftBridge_spec.{0} (α := α) (ϑ := ϑ) ⟨hst.1.1, hα⟩).2.2
        (Ω := DLoc) (P := (Pp : Measure DLoc)) (X := id) hXp
    have hQ' : IsBridgeLaw id (Pp : Measure DLoc) (Q : Measure (D 1 ℝ)) := by
      simpa [Q] using hQ
    let μseq : ∀ k, ProbabilityMeasure (PointedMap (Nseq k)) := fun k =>
      ⟨pointedLift (pseq k), mapsStableTightSeqProbability k⟩
    have hjoint := LevyMaps.jointMapLimit_theorem23 (T := stableDriftTriple α ϑ)
      (X := id) (P := (Pp : Measure DLoc)) (Q := Q) (N := Nseq)
      (μ := fun k => (μseq k : Measure (PointedMap (Nseq k)))) (r := Rseq)
      hT hXp hint hQ' hMφψ (fun k => hdepB (φ (ψ k))) hRseqpos hRseqtop hbridge_seq
    obtain ⟨χ, Λ, hχ, hjointid⟩ := hjoint.1 id strictMono_id
    have hlim := (hjoint.2 χ Λ hjointid).2.2.2.1
    have hlim' : Tendsto (fun x => LevyMaps.rescaledMapLaw
        (pointedLift (pB (φ (ψ (χ x))))) (R (φ (ψ (χ x))))
        (hRpos (φ (ψ (χ x))))) atTop (𝓝 (Λ.map fun p => LevyMaps.codeSpace p.2)) := by
      refine hlim.congr' (Eventually.of_forall fun x => ?_)
      simp only [μseq, pseq, Nseq, Rseq]
      rfl
    refine ⟨ψ ∘ χ, Λ.map (fun p => LevyMaps.codeSpace p.2), hψ.comp hχ, ?_⟩
    simpa [Function.comp_def] using hlim'
  let rescaled : ℕ → ProbabilityMeasure MeasuredGHSpace.{0} := fun j =>
    LevyMaps.rescaledMapLaw (pointedLift (pB j)) (R j) (hRpos j)
  have htight_resc : IsTightMeasureSet
      (Set.range fun j => (rescaled j : Measure MeasuredGHSpace.{0})) :=
    stableTight_tightness_of_subseq rescaled hsubseq
  let C : ℝ := Real.sqrt (2 * m ^ (-1 / α))
  have hCpos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hCmul (j : ℕ) : C * (Real.sqrt (2 * R j))⁻¹ = (Real.sqrt (r (Nm j)))⁻¹ := by
    have hmpos : 0 < m ^ (-1 / α) := Real.rpow_pos_of_pos hm _
    have hrpos := hRrow j
    dsimp [C, R]
    rw [show 2 * (m ^ (-1 / α) * r (Nm j)) = (2 * m ^ (-1 / α)) * r (Nm j) by ring]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * m ^ (-1 / α)), mul_inv]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * m ^ (-1 / α))).ne',
      (Real.sqrt_pos.mpr hrpos).ne']
  let tailLaw : ℕ → Measure MeasuredGHSpace.{0} := fun j =>
    (boltzmannMapLaw q (Nm j) (K0 j) (Real.sqrt (r (Nm j)))⁻¹ : Measure MeasuredGHSpace.{0})
  have htail_meas (j : ℕ) : tailLaw j =
      ((rescaled j : ProbabilityMeasure MeasuredGHSpace.{0}).map
        (MeasuredGHSpace.scale C hCpos) : Measure MeasuredGHSpace.{0}) := by
    have hcBoltz : 0 < (Real.sqrt (r (Nm j)))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (hRrow j))
    have hcRes : 0 < (Real.sqrt (2 * R j))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hRpos j)))
    have htail_prob :
        (boltzmannMapLaw q (Nm j) (K0 j) (Real.sqrt (r (Nm j)))⁻¹ :
            ProbabilityMeasure MeasuredGHSpace.{0}) =
          (scaledSamplingLaw (pB j) (Real.sqrt (r (Nm j)))⁻¹ hcBoltz) := by
      exact boltzmannMapLaw_eq_scaledSamplingLaw q (Nm j) (K0 j) (hZ_boltz j) hcBoltz
    have hres_prob : rescaled j =
        scaledSamplingLaw (pB j) (Real.sqrt (2 * R j))⁻¹ hcRes := by
      simpa [rescaled] using hSpace (p := pB j) (r := R j) (hRpos j)
    have hmul : C * (Real.sqrt (2 * R j))⁻¹ = (Real.sqrt (r (Nm j)))⁻¹ := hCmul j
    have hmap_scale :
        (scaledSamplingLaw (pB j) (Real.sqrt (2 * R j))⁻¹ hcRes).map
          (MeasuredGHSpace.scale C hCpos) =
        scaledSamplingLaw (pB j) (Real.sqrt (r (Nm j)))⁻¹ hcBoltz := by
      have hpp := scaledSamplingLaw_map_scale (p := pB j) hCpos hcRes
      exact hpp.trans (scaledSamplingLaw_congr_scale (pB j) (mul_pos hCpos hcRes) hcBoltz hmul)
    have hprobEq :
        (boltzmannMapLaw q (Nm j) (K0 j) (Real.sqrt (r (Nm j)))⁻¹ :
            ProbabilityMeasure MeasuredGHSpace.{0}) =
          (rescaled j).map (MeasuredGHSpace.scale C hCpos) := by
      rw [htail_prob, hres_prob, hmap_scale]
    exact congrArg Subtype.val hprobEq
  have htight_tail : IsTightMeasureSet (Set.range tailLaw) := by
    have h := isTightMeasureSet_range_scale htight_resc hCpos
    have hrangeEq : (fun j => tailLaw j) =
        fun j => (((rescaled j : ProbabilityMeasure MeasuredGHSpace.{0}).map
          (MeasuredGHSpace.scale C hCpos) : Measure MeasuredGHSpace.{0})) := funext htail_meas
    simpa [hrangeEq] using h
  apply MapsStable.tight_range_of_eventually_compact
    (fun j => boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹)
  intro ε hε
  obtain ⟨Kset, hKset, hmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight_tail ε hε
  refine ⟨Kset, hKset, ?_⟩
  rw [← map_add_atTop_eq_nat J]
  change ∀ᶠ j in atTop, (boltzmannMapLaw q (N0 j) (K0 j)
    (Real.sqrt (r (N0 j)))⁻¹ : Measure MeasuredGHSpace.{0}) Ksetᶜ ≤ ε
  exact Eventually.of_forall fun j => by
    have heq : (boltzmannMapLaw q (N0 j) (K0 j)
        (Real.sqrt (r (N0 j)))⁻¹ : Measure MeasuredGHSpace.{0}) = tailLaw j := by
      rw [show tailLaw j = (boltzmannMapLaw q (Nm j) (K0 j)
        (Real.sqrt (r (Nm j)))⁻¹ : Measure MeasuredGHSpace.{0}) from rfl]
      rw [hMN j]
    rw [heq]
    exact hmass (tailLaw j) ⟨j, rfl⟩
