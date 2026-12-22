module

public import BiconditionedTreesMaps.Defs.TreesCoding
import Mathlib.Data.List.Rotate

/-!
# The discrete Vervaat rotation for biconditioned Łukasiewicz words

This module proves the finite Vervaat law identity (published Lemma 4.1, in its intended
increment-rotation form): the Vervaat rotation of the bridge law is the excursion law,
both on coordinate paths and on increment words. It also records rotation invariance of
the squared-increment sum.
-/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability BGW.Skorokhod ProbabilityTheory
open scoped ENNReal NNReal

namespace BiconditionedTreesMaps

namespace LukaSmall

/-! ## Rotation invariance of the weights -/

/-- The Łukasiewicz word weight is invariant under cyclic rotation. -/
theorem lukaWordWeight_rotate (θ : ℕ → ℝ≥0) (x : List ℤ) (i : ℕ) :
    lukaWordWeight θ (x.rotate i) = lukaWordWeight θ x := by
  unfold lukaWordWeight
  rw [List.map_rotate]
  exact (List.rotate_perm _ _).prod_eq

/-- The sum of squared increments is invariant under cyclic rotation. -/
theorem lukaSquares_rotate (x : List ℤ) (i : ℕ) :
    lukaSquares (x.rotate i) = lukaSquares x := by
  unfold lukaSquares
  simp only [List.bind_eq_flatMap, List.pure_def]
  rw [← List.map_eq_flatMap, ← List.map_eq_flatMap]
  rw [List.map_map, List.map_map, List.map_rotate]
  exact (List.rotate_perm _ _).sum_eq

/-- A rotation of a bridge word is a bridge word. -/
theorem rotate_mem_bridgeWords {m : ℕ} {x : List ℤ} (hx : x ∈ bridgeWords m) (i : ℕ) :
    x.rotate i ∈ bridgeWords m := by
  obtain ⟨hlen, hge, hsum⟩ := hx
  exact ⟨by simp [hlen], fun a ha => hge a (List.mem_rotate.mp ha),
    by rw [(List.rotate_perm x i).sum_eq]; exact hsum⟩

/-! ## The discrete Vervaat index -/

/-- The discrete Vervaat index lies in `[1, length]` for a nonempty word. -/
private theorem vervaatIndex_mem {x : List ℤ} (hx : 0 < x.length) :
    1 ≤ vervaatIndex x ∧ vervaatIndex x ≤ x.length := by
  classical
  have hmem : vervaatIndex x ∈ {i | 1 ≤ i ∧ i ≤ x.length ∧
      ∀ j, 1 ≤ j → j ≤ x.length → (x.take i).sum ≤ (x.take j).sum} := by
    apply Nat.sInf_mem
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 x.length)
      (fun j => (x.take j).sum) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
    exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
      fun j hj hj' => hmin j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)⟩
  exact ⟨hmem.1, hmem.2.1⟩

/-- Rotation by the Vervaat index of a rotation of an excursion word recovers the word. -/
theorem vervaatIndex_rotate_isTreeExcursion {m : ℕ} {x : List ℤ} (hx : x ∈ bridgeWords m)
    (hexc : IsTreeExcursion x) (i : ℕ) (hi : i < m) :
    (x.rotate i).rotate (vervaatIndex (x.rotate i)) = x := by
  classical
  have hx_mem : x ∈ bridgeWords m := hx
  obtain ⟨hlen, -, hsum⟩ := hx
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    have hxlen : x.length = 0 := hlen.trans hm0
    have hx_nil : x = [] := List.length_eq_zero_iff.mp hxlen
    rw [hx_nil] at hsum
    simp at hsum
  let y := x.rotate i
  have hy_mem : y ∈ bridgeWords m := rotate_mem_bridgeWords hx_mem i
  have hy_len : y.length = m := by simp [y, hlen]
  let j := (m - i) % m
  have hj_lt : j < m := Nat.mod_lt _ hm
  have hy_rot_j : y.rotate j = x := by
    dsimp [y, j]
    rw [List.rotate_rotate]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · have hlt : m - i < m := by omega
      have hrot : x.rotate m = x := by rw [← hlen, List.rotate_length]
      rw [Nat.mod_eq_of_lt hlt]
      rw [show i + (m - i) = m by omega, hrot]
  have hexc_yj : IsTreeExcursion (y.rotate j) := by rw [hy_rot_j]; exact hexc
  have huniq := exists_unique_rotate_isTreeExcursion hy_mem
  have hrot_le : vervaatIndex y ≤ m := by
    simpa [hy_len] using (vervaatIndex_mem (x := y) (by rw [hy_len]; exact hm)).2
  have hverv_exc : IsTreeExcursion (y.rotate (vervaatIndex y)) :=
    isTreeExcursion_rotate_vervaatIndex hy_mem
  rcases lt_or_eq_of_le hrot_le with hlt | heq
  · have hidx : vervaatIndex y = j := huniq.unique ⟨hlt, hverv_exc⟩ ⟨hj_lt, hexc_yj⟩
    show y.rotate (vervaatIndex y) = x
    rw [hidx, hy_rot_j]
  · show y.rotate (vervaatIndex y) = x
    have hy_exc : IsTreeExcursion y := by
      have h' := hverv_exc
      rw [heq] at h'
      rwa [← hy_len, List.rotate_length] at h'
    rw [heq, ← hy_len, List.rotate_length]
    have hj0 : j = 0 := huniq.unique ⟨hj_lt, hexc_yj⟩ ⟨hm, by simpa using hy_exc⟩
    rw [← hy_rot_j, hj0, List.rotate_zero]

/-! ## The Vervaat map on biconditioned bridges -/

/-- The Vervaat rotation of a biconditioned bridge word. -/
noncomputable def lukaVervaatWord {m k : ℕ} (w : LukaBridge m k) : LukaExcursion m k :=
  ⟨⟨⟨w.val.val.rotate (vervaatIndex w.val.val),
      rotate_mem_bridgeWords w.val.property _⟩,
    by rw [wordACount_rotate]; exact w.property⟩,
    isTreeExcursion_rotate_vervaatIndex w.val.property⟩

/-- The underlying word of `lukaVervaatWord w` is the Vervaat rotation of `w`. -/
@[simp] theorem lukaVervaatWord_val {m k : ℕ} (w : LukaBridge m k) :
    (lukaVervaatWord w).val.val.val = w.val.val.rotate (vervaatIndex w.val.val) := rfl

/-- The product of a biconditioned tree and an index as a subtype of the domain of
the cycle-lemma equivalence. -/
noncomputable def biconditionedPlaneTreeProdEquiv (m k : ℕ) :
    BiconditionedPlaneTree m k × Fin m ≃
      {p : {t : PlaneTree // t.size = m} × Fin m // p.1.1.treeACount {0} = k} where
  toFun p := ⟨(⟨p.1.1, p.1.2.1⟩, p.2), p.1.2.2⟩
  invFun p := (⟨p.1.1.1, p.1.1.2, p.2⟩, p.1.2)
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- Rotation of the increments of a tree, equivalently of the corresponding excursion. -/
noncomputable def lukaShiftEquiv (m k : ℕ) :
    BiconditionedPlaneTree m k × Fin m ≃ LukaBridge m k :=
  (biconditionedPlaneTreeProdEquiv m k).trans
    (Equiv.subtypeEquiv (PlaneTree.shiftEquiv m) (by
      intro x
      change x.1.1.treeACount {0} = k ↔ wordACount {0} (x.1.1.increments.rotate x.2) = k
      rw [wordACount_rotate, PlaneTree.wordACount_increments]))

/-- The increments of a tree rotated by an index are the rotated increments of the tree. -/
@[simp] theorem lukaShiftEquiv_apply_val (m k : ℕ) (p : BiconditionedPlaneTree m k × Fin m) :
    (lukaShiftEquiv m k p).val.val = p.1.1.increments.rotate p.2.val := by
  rfl

/-- Rotating the increments of an excursion word, transported through the tree coding. -/
noncomputable def lukaExcursionRotateEquiv (m k : ℕ) :
    LukaExcursion m k × Fin m ≃ LukaBridge m k :=
  (Equiv.prodCongr (lukaTreeEquiv m k).symm (Equiv.refl (Fin m))).trans (lukaShiftEquiv m k)

/-- The increments of `lukaExcursionRotateEquiv` are the rotated excursion increments. -/
@[simp] theorem lukaExcursionRotateEquiv_apply_val (m k : ℕ) (e : LukaExcursion m k) (i : Fin m) :
    (lukaExcursionRotateEquiv m k (e, i)).val.val = e.val.val.val.rotate i.val := by
  have htree : (((lukaTreeEquiv m k).symm e)).val.increments = e.val.val.val := by
    have h := (lukaTreeEquiv m k).apply_symm_apply e
    exact congrArg (fun x : LukaExcursion m k => x.val.val.val) h
  change (lukaShiftEquiv m k (((lukaTreeEquiv m k).symm e), i)).val.val = _
  rw [lukaShiftEquiv_apply_val, htree]

/-- The Vervaat rotation inverts the excursion-rotation equivalence. -/
theorem lukaVervaatWord_rotateEquiv {m k : ℕ} (e : LukaExcursion m k) (i : Fin m) :
    lukaVervaatWord (lukaExcursionRotateEquiv m k (e, i)) = e := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rw [lukaVervaatWord_val, lukaExcursionRotateEquiv_apply_val]
  exact vervaatIndex_rotate_isTreeExcursion e.val.val.property e.property i.val i.isLt

/-! ## The Vervaat law identity -/

/-- The total bridge weight is `m` times the total excursion weight. -/
theorem lukaBridgeTotal_eq_mul_lukaExcursionTotal (θ : ℕ → ℝ≥0) (m k : ℕ) :
    lukaBridgeTotal θ m k = (m : ℝ≥0) * lukaExcursionTotal θ m k := by
  classical
  calc
    lukaBridgeTotal θ m k
        = ∑ w : LukaBridge m k, lukaWordWeight θ w.val.val := rfl
    _ = ∑ p : LukaExcursion m k × Fin m,
          lukaWordWeight θ (lukaExcursionRotateEquiv m k p).val.val :=
        (Equiv.sum_comp (lukaExcursionRotateEquiv m k)
          (fun w : LukaBridge m k => lukaWordWeight θ w.val.val)).symm
    _ = ∑ p : LukaExcursion m k × Fin m, lukaWordWeight θ p.1.val.val.val := by
        apply Finset.sum_congr rfl
        intro p _
        rw [lukaExcursionRotateEquiv_apply_val, lukaWordWeight_rotate]
    _ = (m : ℝ≥0) * lukaExcursionTotal θ m k := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        rfl

/-- The mass of a point under the bridge law. -/
theorem lukaBridgeLaw_apply {θ : ℕ → ℝ≥0} {m k : ℕ}
    (hb : 0 < lukaBridgeTotal θ m k) (w : LukaBridge m k) :
    lukaBridgeLaw θ m k hb w =
      ((lukaWordWeight θ w.val.val : ℝ≥0) : ℝ≥0∞) / (lukaBridgeTotal θ m k : ℝ≥0∞) := by
  have hsum : (∑ y : LukaBridge m k, (lukaWordWeight θ y.val.val : ℝ≥0∞)) =
      ((lukaBridgeTotal θ m k : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofNNReal_finsetSum]
    rfl
  unfold lukaBridgeLaw weightedFinitePMFNNReal
  rw [weightedFinitePMF_apply, hsum]

/-- The mass of a point under the excursion law. -/
theorem lukaExcursionLaw_apply {θ : ℕ → ℝ≥0} {m k : ℕ}
    (h : 0 < lukaExcursionTotal θ m k) (e : LukaExcursion m k) :
    lukaExcursionLaw θ m k h e =
      ((lukaWordWeight θ e.val.val.val : ℝ≥0) : ℝ≥0∞) / (lukaExcursionTotal θ m k : ℝ≥0∞) := by
  have hsum : (∑ y : LukaExcursion m k, (lukaWordWeight θ y.val.val.val : ℝ≥0∞)) =
      ((lukaExcursionTotal θ m k : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofNNReal_finsetSum]
    rfl
  unfold lukaExcursionLaw weightedFinitePMFNNReal
  rw [weightedFinitePMF_apply, hsum]

/-- The Vervaat pushforward of the bridge law on words is the excursion law. -/
theorem map_lukaVervaatWord_eq_lukaExcursionLaw (θ : ℕ → ℝ≥0) (m k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (h : 0 < lukaExcursionTotal θ m k) :
    ∃ hb : 0 < lukaBridgeTotal θ m k,
      (lukaBridgeLaw θ m k hb).map lukaVervaatWord = lukaExcursionLaw θ m k h := by
  classical
  have hm : 0 < m := by omega
  have hm0 : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hm)
  have hZ : lukaExcursionTotal θ m k ≠ 0 := ne_of_gt h
  have hb : 0 < lukaBridgeTotal θ m k := by
    rw [lukaBridgeTotal_eq_mul_lukaExcursionTotal]
    positivity
  refine ⟨hb, ?_⟩
  ext e
  rw [PMF.map_apply, tsum_fintype]
  let E := lukaExcursionRotateEquiv m k
  have hfib : ∀ w : LukaBridge m k, (e = lukaVervaatWord w) ↔
      ∃ i : Fin m, w = E (e, i) := by
    intro w
    constructor
    · intro hw
      let p := E.symm w
      have hp : E p = w := E.apply_symm_apply w
      have hfirst : p.1 = e := by
        have hp' : E (p.1, p.2) = w := by simp [p]
        have h1 : lukaVervaatWord w = p.1 := by
          rw [← hp']
          exact lukaVervaatWord_rotateEquiv p.1 p.2
        exact (hw ▸ h1).symm
      refine ⟨p.2, ?_⟩
      rw [← hp]
      congr 1
      exact Prod.ext hfirst rfl
    · rintro ⟨i, rfl⟩
      rw [lukaVervaatWord_rotateEquiv]
  have hsum : (∑ w : LukaBridge m k, if e = lukaVervaatWord w then
      lukaBridgeLaw θ m k hb w else 0) =
      ∑ i : Fin m, lukaBridgeLaw θ m k hb (E (e, i)) := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_nbij (fun i : Fin m => E (e, i))
    · intro i _
      simp only [Finset.mem_univ, Finset.mem_filter, true_and]
      exact (lukaVervaatWord_rotateEquiv e i).symm
    · intro i _ j _ hij
      exact congrArg Prod.snd (E.injective hij)
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_univ, true_and, Finset.mem_filter] at hw
      obtain ⟨i, rfl⟩ := (hfib w).mp hw
      exact ⟨i, Finset.mem_univ _, rfl⟩
    · intro i _
      rfl
  rw [hsum]
  simp_rw [lukaBridgeLaw_apply hb]
  rw [lukaExcursionLaw_apply h]
  have hw : ∀ i : Fin m, lukaWordWeight θ (E (e, i)).val.val =
      lukaWordWeight θ e.val.val.val := by
    intro i
    rw [lukaExcursionRotateEquiv_apply_val, lukaWordWeight_rotate]
  simp_rw [hw]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR : (m : ℝ≥0) * (lukaWordWeight θ e.val.val.val / lukaBridgeTotal θ m k) =
      lukaWordWeight θ e.val.val.val / lukaExcursionTotal θ m k := by
    rw [lukaBridgeTotal_eq_mul_lukaExcursionTotal, ← mul_div_assoc, mul_div_mul_left _ _ hm0]
  rw [show ((m : ℕ) : ℝ≥0∞) = ((m : ℝ≥0) : ℝ≥0∞) by simp]
  rw [← ENNReal.coe_div (ne_of_gt hb), ← ENNReal.coe_mul, hR, ENNReal.coe_div hZ]

/-- The Vervaat pushforward of the bridge law on increment words is the excursion law. -/
theorem map_lukaVervaatRotate_eq_lukaExcursionLaw (θ : ℕ → ℝ≥0) (m k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (h : 0 < lukaExcursionTotal θ m k) :
    ∃ hb : 0 < lukaBridgeTotal θ m k,
      (lukaBridgeLaw θ m k hb).map
          (fun w : LukaBridge m k => w.val.val.rotate (vervaatIndex w.val.val)) =
        (lukaExcursionLaw θ m k h).map (fun e : LukaExcursion m k => e.val.val.val) := by
  obtain ⟨hb, hlaw⟩ := map_lukaVervaatWord_eq_lukaExcursionLaw θ m k hk hkm h
  refine ⟨hb, ?_⟩
  have hcomp : (fun w : LukaBridge m k => w.val.val.rotate (vervaatIndex w.val.val)) =
      (fun e : LukaExcursion m k => e.val.val.val) ∘ lukaVervaatWord := by
    funext w
    exact (lukaVervaatWord_val w).symm
  calc
    (lukaBridgeLaw θ m k hb).map
        (fun w : LukaBridge m k => w.val.val.rotate (vervaatIndex w.val.val))
        = (lukaBridgeLaw θ m k hb).map
            ((fun e : LukaExcursion m k => e.val.val.val) ∘ lukaVervaatWord) := by rw [hcomp]
    _ = ((lukaBridgeLaw θ m k hb).map lukaVervaatWord).map
            (fun e : LukaExcursion m k => e.val.val.val) := (PMF.map_comp _ _ _).symm
    _ = (lukaExcursionLaw θ m k h).map
            (fun e : LukaExcursion m k => e.val.val.val) := by rw [hlaw]

/-- The Vervaat pushforward of the bridge coordinates is the excursion coordinates
(published Lemma 4.1, intended increment-rotation reading). -/
theorem map_lukaVervaatCoordinates_eq_lukaCoordinates (θ : ℕ → ℝ≥0) (m k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) (h : 0 < lukaExcursionTotal θ m k) :
    ∃ hb : 0 < lukaBridgeTotal θ m k,
      (lukaBridgeLaw θ m k hb).map (fun w => lukaVervaatCoordinates (n := m) w.val.val) =
        (lukaExcursionLaw θ m k h).map (fun e => lukaCoordinates (n := m) e.val.val.val) := by
  obtain ⟨hb, hlaw⟩ := map_lukaVervaatRotate_eq_lukaExcursionLaw θ m k hk hkm h
  refine ⟨hb, ?_⟩
  calc
    (lukaBridgeLaw θ m k hb).map (fun w => lukaVervaatCoordinates (n := m) w.val.val)
        = (lukaBridgeLaw θ m k hb).map
            (lukaCoordinates (n := m) ∘ fun w : LukaBridge m k =>
              w.val.val.rotate (vervaatIndex w.val.val)) := rfl
    _ = ((lukaBridgeLaw θ m k hb).map
            (fun w : LukaBridge m k => w.val.val.rotate (vervaatIndex w.val.val))).map
              (lukaCoordinates (n := m)) := (PMF.map_comp _ _ _).symm
    _ = ((lukaExcursionLaw θ m k h).map (fun e : LukaExcursion m k => e.val.val.val)).map
              (lukaCoordinates (n := m)) := by rw [hlaw]
    _ = (lukaExcursionLaw θ m k h).map
            (fun e => lukaCoordinates (n := m) e.val.val.val) := PMF.map_comp _ _ _

end LukaSmall

end BiconditionedTreesMaps
