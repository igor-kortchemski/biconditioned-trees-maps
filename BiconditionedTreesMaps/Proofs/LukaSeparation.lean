module

public import BiconditionedTreesMaps.Defs.TreesCoding
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Separated positions for biconditioned Łukasiewicz bridges

This module proves Lemma 4.2 (`lem:separation_sauts`): a biconditioned Łukasiewicz bridge is
the shuffle of an independent nonnegative bridge of length `n - K` and endpoint `K - 1` with a
binary mask bridge of length `n` and endpoint `K`.
-/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BiconditionedTreesMaps

/-! ## List rewrites for the shuffle decomposition -/

private lemma countP_eq_sum_map {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
      by_cases h : p a = true <;> simp [h, Nat.add_comm]

private lemma countP_ofFn {α : Type*} {n : ℕ} (p : α → Bool) (f : Fin n → α) :
    (List.ofFn f).countP p = ∑ i : Fin n, if p (f i) then 1 else 0 := by
  rw [countP_eq_sum_map, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma wordACount_zero_eq_countP (l : List ℤ) (hge : ∀ z ∈ l, -1 ≤ z) :
    wordACount {0} l = l.countP (fun z => decide (z = -1)) := by
  simp only [wordACount]
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha : -1 ≤ a := hge a (by simp)
      have hl : ∀ z ∈ l, -1 ≤ z := fun z hz => hge z (by simp [hz])
      rw [List.countP_cons, List.countP_cons, ih hl]
      have h0 : ((a + 1).toNat ∈ ({0} : Set ℕ)) ↔ a = -1 := by
        simp only [Set.mem_singleton_iff]
        omega
      simp [h0]

private def lukaMaskList (l : List ℤ) : List ℕ :=
  l.map fun z => if z = -1 then 1 else 0

private def lukaPosList (l : List ℤ) : List ℕ :=
  (l.filter fun z => !decide (z = -1)).map fun z => z.toNat

@[simp] private lemma lukaMaskList_nil : lukaMaskList [] = [] := rfl

@[simp] private lemma lukaMaskList_cons (a : ℤ) (l : List ℤ) :
    lukaMaskList (a :: l) = (if a = -1 then 1 else 0) :: lukaMaskList l := rfl

@[simp] private lemma lukaPosList_nil : lukaPosList [] = [] := rfl

@[simp] private lemma lukaPosList_cons (a : ℤ) (l : List ℤ) :
    lukaPosList (a :: l) =
      (if a = -1 then lukaPosList l else a.toNat :: lukaPosList l) := by
  by_cases h : a = -1 <;> simp [lukaPosList, h]

private lemma sum_lukaMaskList (l : List ℤ) :
    (lukaMaskList l).sum = l.countP (fun z => decide (z = -1)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : a = -1
      · simp [h, ih]
        omega
      · simp [h, ih]

private lemma length_lukaPosList_add_count (l : List ℤ) :
    (lukaPosList l).length + l.countP (fun z => decide (z = -1)) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : a = -1 <;> simp [h] at ih ⊢ <;> omega

private lemma cast_sum_map {α : Type*} (f : α → ℕ) (l : List α) :
    ((l.map f).sum : ℤ) = (l.map fun x => (f x : ℤ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma sum_lukaPosList_eq_filter_sum (l : List ℤ) (hge : ∀ z ∈ l, -1 ≤ z) :
    ((lukaPosList l).sum : ℤ) = (l.filter fun z => !decide (z = -1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : -1 ≤ a := hge a (by simp)
      have hl : ∀ z ∈ l, -1 ≤ z := fun z hz => hge z (by simp [hz])
      by_cases h : a = -1
      · rw [lukaPosList_cons]
        simp [h, ih hl]
      · have hpos : 0 ≤ a := by omega
        have htoNat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hpos
        rw [lukaPosList_cons]
        simp only [h, ite_false, List.sum_cons, Int.natCast_add, htoNat]
        simp [h, ih hl]

private lemma sum_eq_sum_filter_add (l : List ℤ) (p : ℤ → Bool) :
    l.sum = (l.filter p).sum + (l.filter fun z => !p z).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases hp : p a <;> simp [hp, ih] <;> ring

private lemma sum_filter_eq_neg_one (l : List ℤ) :
    (l.filter fun z => decide (z = -1)).sum =
      - (l.countP (fun z => decide (z = -1)) : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases h : a = -1
      · simp [h, ih]
      · simp [h, ih]

private lemma sum_lukaPosList_cast (l : List ℤ) (hge : ∀ z ∈ l, -1 ≤ z) (hsum : l.sum = -1) :
    ((lukaPosList l).sum : ℤ) = (l.countP (fun z => decide (z = -1)) : ℤ) - 1 := by
  have hsplit := sum_eq_sum_filter_add l (fun z => decide (z = -1))
  have hneg := sum_filter_eq_neg_one l
  have hpos := sum_lukaPosList_eq_filter_sum l hge
  omega

private lemma ofFn_cast_get {α : Type*} {n : ℕ} (l : List α) (hlen : l.length = n) :
    List.ofFn (fun i : Fin n => l.get (Fin.cast hlen.symm i)) = l := by
  simpa using (List.ofFn_congr hlen l.get).symm.trans (List.ofFn_get l)

private def bridgeOfList {n m : ℕ} (l : List ℕ) (hlen : l.length = n) (hsum : l.sum = m) :
    WeightedBridge.Bridge n m :=
  ⟨fun i : Fin n => l.get (Fin.cast hlen.symm i), by
    rw [← List.sum_ofFn (f := fun i : Fin n => l.get (Fin.cast hlen.symm i))]
    rw [ofFn_cast_get l hlen]
    exact hsum⟩

private def bridgeToList {n m : ℕ} (p : WeightedBridge.Bridge n m) : List ℕ :=
  List.ofFn p.val

@[simp] private lemma bridgeToList_length {n m : ℕ} (p : WeightedBridge.Bridge n m) :
    (bridgeToList p).length = n := by
  simp [bridgeToList]

@[simp] private lemma bridgeToList_sum {n m : ℕ} (p : WeightedBridge.Bridge n m) :
    (bridgeToList p).sum = m := by
  simp [bridgeToList, List.sum_ofFn, p.property]

private lemma bridgeToList_bridgeOfList {n m : ℕ} (l : List ℕ) (hlen : l.length = n)
    (hsum : l.sum = m) :
    bridgeToList (bridgeOfList l hlen hsum) = l := by
  unfold bridgeToList bridgeOfList
  exact ofFn_cast_get l hlen

private lemma bridgeOfList_bridgeToList {n m : ℕ} (p : WeightedBridge.Bridge n m) :
    bridgeOfList (bridgeToList p) (bridgeToList_length p) (bridgeToList_sum p) = p := by
  apply Subtype.ext
  funext i
  simp only [bridgeOfList, bridgeToList, Subtype.coe_mk]
  rw [List.get_ofFn]
  congr 1

private lemma bridgeToList_injective {n m : ℕ} : Function.Injective (@bridgeToList n m) := by
  intro p q h
  apply Subtype.ext
  exact List.ofFn_injective h

/-! ## The shuffle bijection -/

private def lukaShuffle : List ℕ → List ℕ → List ℤ
  | _, [] => []
  | sl, b :: bs =>
      if b = 0 then
        match sl with
        | [] => 0 :: lukaShuffle [] bs
        | x :: xs => (x : ℤ) :: lukaShuffle xs bs
      else -1 :: lukaShuffle sl bs

private lemma lukaShuffle_cons_zero_nil (bs : List ℕ) :
    lukaShuffle [] (0 :: bs) = 0 :: lukaShuffle [] bs := by
  simp [lukaShuffle]

private lemma lukaShuffle_cons_zero_cons (x : ℕ) (xs bs : List ℕ) :
    lukaShuffle (x :: xs) (0 :: bs) = (x : ℤ) :: lukaShuffle xs bs := by
  simp [lukaShuffle]

private lemma lukaShuffle_cons_ne_zero (sl : List ℕ) (b : ℕ) (bs : List ℕ) (hb : b ≠ 0) :
    lukaShuffle sl (b :: bs) = -1 :: lukaShuffle sl bs := by
  simp [lukaShuffle, hb]

private lemma lukaWordWeight_nil (θ : ℕ → ℝ≥0) : lukaWordWeight θ [] = 1 := rfl

private lemma lukaWordWeight_cons (θ : ℕ → ℝ≥0) (a : ℤ) (l : List ℤ) :
    lukaWordWeight θ (a :: l) = θ (a + 1).toNat * lukaWordWeight θ l := rfl

private lemma lukaShuffle_split (l : List ℤ) (hge : ∀ z ∈ l, -1 ≤ z) :
    lukaShuffle (lukaPosList l) (lukaMaskList l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha : -1 ≤ a := hge a (by simp)
      have hl : ∀ z ∈ l, -1 ≤ z := fun z hz => hge z (by simp [hz])
      by_cases h : a = -1
      · have hpos : lukaPosList (a :: l) = lukaPosList l := by
          simp [h]
        have hmask : lukaMaskList (a :: l) = 1 :: lukaMaskList l := by
          simp [h]
        rw [hpos, hmask]
        simp [lukaShuffle, ih hl, h]
      · have hpos_nonneg : 0 ≤ a := by omega
        have htoNat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hpos_nonneg
        have hpos : lukaPosList (a :: l) = a.toNat :: lukaPosList l := by
          simp [h]
        have hmask : lukaMaskList (a :: l) = 0 :: lukaMaskList l := by
          simp [h]
        rw [hpos, hmask]
        simp [lukaShuffle, ih hl, htoNat]

private lemma lukaPosList_shuffle (sl bl : List ℕ)
    (hle : ∀ b ∈ bl, b ≤ 1)
    (hzero : bl.countP (fun b => decide (b = 0)) ≤ sl.length) :
    lukaPosList (lukaShuffle sl bl) =
      sl.take (bl.countP (fun b => decide (b = 0))) := by
  induction bl generalizing sl with
  | nil => simp [lukaShuffle]
  | cons b bs ih =>
      have hb : b ≤ 1 := hle b (by simp)
      have hle_bs : ∀ x ∈ bs, x ≤ 1 := fun x hx => hle x (by simp [hx])
      by_cases hb0 : b = 0
      · subst b
        have hcnt : (0 :: bs).countP (fun b => decide (b = 0)) =
            1 + bs.countP (fun b => decide (b = 0)) := by
          simp [Nat.add_comm]
        have hlenpos : 0 < sl.length := by
          rw [hcnt] at hzero
          omega
        cases sl with
        | nil => simp at hlenpos
        | cons x xs =>
            have htail : bs.countP (fun b => decide (b = 0)) ≤ xs.length := by
              rw [hcnt] at hzero
              simp at hzero
              omega
            have hx : (x : ℤ) ≠ -1 := by omega
            rw [lukaShuffle_cons_zero_cons, lukaPosList_cons]
            simp only [hx, ite_false, Int.toNat_natCast]
            rw [ih xs hle_bs htail, hcnt, Nat.add_comm 1, List.take_succ_cons]
      · have hb1 : b = 1 := by omega
        subst b
        have hcnt : (1 :: bs).countP (fun b => decide (b = 0)) =
            bs.countP (fun b => decide (b = 0)) := by
          simp
        have htail : bs.countP (fun b => decide (b = 0)) ≤ sl.length := by
          rw [hcnt] at hzero
          exact hzero
        rw [lukaShuffle_cons_ne_zero sl 1 bs (by norm_num), lukaPosList_cons]
        simp only [ite_true]
        rw [ih sl hle_bs htail, hcnt]

private lemma lukaMaskList_shuffle (sl bl : List ℕ)
    (hle : ∀ b ∈ bl, b ≤ 1) :
    lukaMaskList (lukaShuffle sl bl) = bl := by
  induction bl generalizing sl with
  | nil => rfl
  | cons b bs ih =>
      have hb : b ≤ 1 := hle b (by simp)
      have hle_bs : ∀ x ∈ bs, x ≤ 1 := fun x hx => hle x (by simp [hx])
      by_cases hb0 : b = 0
      · subst b
        cases sl with
        | nil =>
            rw [lukaShuffle_cons_zero_nil, lukaMaskList_cons]
            simp only [show (0 : ℤ) ≠ -1 by norm_num, ite_false]
            rw [ih [] hle_bs]
        | cons x xs =>
            have hx : (x : ℤ) ≠ -1 := by omega
            rw [lukaShuffle_cons_zero_cons, lukaMaskList_cons]
            simp only [hx, ite_false]
            rw [ih xs hle_bs]
      · have hb1 : b = 1 := by omega
        subst b
        rw [lukaShuffle_cons_ne_zero sl 1 bs (by norm_num), lukaMaskList_cons]
        simp only [ite_true]
        rw [ih sl hle_bs]

private lemma length_lukaShuffle (sl bl : List ℕ)
    (hle : ∀ b ∈ bl, b ≤ 1)
    (hzero : bl.countP (fun b => decide (b = 0)) ≤ sl.length) :
    (lukaShuffle sl bl).length = bl.length := by
  induction bl generalizing sl with
  | nil => rfl
  | cons b bs ih =>
      have hb : b ≤ 1 := hle b (by simp)
      have hle_bs : ∀ x ∈ bs, x ≤ 1 := fun x hx => hle x (by simp [hx])
      by_cases hb0 : b = 0
      · subst b
        have hcnt : (0 :: bs).countP (fun b => decide (b = 0)) =
            1 + bs.countP (fun b => decide (b = 0)) := by
          simp [Nat.add_comm]
        have hlenpos : 0 < sl.length := by
          rw [hcnt] at hzero
          omega
        cases sl with
        | nil => simp at hlenpos
        | cons x xs =>
            have htail : bs.countP (fun b => decide (b = 0)) ≤ xs.length := by
              rw [hcnt] at hzero
              simp at hzero
              omega
            rw [lukaShuffle_cons_zero_cons]
            simp only [List.length_cons]
            rw [ih xs hle_bs htail]
      · have hb1 : b = 1 := by omega
        subst b
        have hcnt : (1 :: bs).countP (fun b => decide (b = 0)) =
            bs.countP (fun b => decide (b = 0)) := by
          simp
        have htail : bs.countP (fun b => decide (b = 0)) ≤ sl.length := by
          rw [hcnt] at hzero
          exact hzero
        rw [lukaShuffle_cons_ne_zero sl 1 bs (by norm_num)]
        simp only [List.length_cons]
        rw [ih sl hle_bs htail]

private lemma ge_neg_one_lukaShuffle (sl bl : List ℕ) :
    ∀ z ∈ lukaShuffle sl bl, -1 ≤ z := by
  induction bl generalizing sl with
  | nil => simp [lukaShuffle]
  | cons b bs ih =>
      by_cases hb0 : b = 0
      · cases sl with
        | nil =>
            rw [hb0, lukaShuffle_cons_zero_nil]
            intro z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz
            · norm_num
            · exact ih [] z hz
        | cons x xs =>
            rw [hb0, lukaShuffle_cons_zero_cons]
            intro z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz
            · simp
            · exact ih xs z hz
      · rw [lukaShuffle_cons_ne_zero sl b bs hb0]
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · norm_num
        · exact ih sl z hz

private lemma sum_lukaShuffle (sl bl : List ℕ)
    (hle : ∀ b ∈ bl, b ≤ 1)
    (hzero : bl.countP (fun b => decide (b = 0)) = sl.length) :
    (lukaShuffle sl bl).sum = (sl.sum : ℤ) - (bl.sum : ℤ) := by
  induction bl generalizing sl with
  | nil =>
      have hsl : sl = [] := by
        have h := hzero
        simp at h
        exact List.length_eq_zero_iff.mp h.symm
      subst hsl
      simp [lukaShuffle]
  | cons b bs ih =>
      have hb : b ≤ 1 := hle b (by simp)
      have hle_bs : ∀ x ∈ bs, x ≤ 1 := fun x hx => hle x (by simp [hx])
      by_cases hb0 : b = 0
      · subst b
        have hcnt : (0 :: bs).countP (fun b => decide (b = 0)) =
            1 + bs.countP (fun b => decide (b = 0)) := by
          simp [Nat.add_comm]
        have hlenpos : 0 < sl.length := by
          rw [hcnt] at hzero
          omega
        cases sl with
        | nil => simp at hlenpos
        | cons x xs =>
            have htail : bs.countP (fun b => decide (b = 0)) = xs.length := by
              rw [hcnt] at hzero
              simp at hzero
              omega
            have hsum := ih xs hle_bs htail
            rw [lukaShuffle_cons_zero_cons]
            simp only [List.sum_cons] at hsum ⊢
            rw [hsum]
            simp
            ring
      · have hb1 : b = 1 := by omega
        subst b
        have hcnt : (1 :: bs).countP (fun b => decide (b = 0)) =
            bs.countP (fun b => decide (b = 0)) := by
          simp
        have htail : bs.countP (fun b => decide (b = 0)) = sl.length := by
          rw [hcnt] at hzero
          exact hzero
        have hsum := ih sl hle_bs htail
        rw [lukaShuffle_cons_ne_zero sl 1 bs (by norm_num)]
        simp only [List.sum_cons]
        rw [hsum]
        push_cast
        ring

private lemma wordACount_lukaShuffle (sl bl : List ℕ) (hle : ∀ b ∈ bl, b ≤ 1) :
    wordACount {0} (lukaShuffle sl bl) = bl.sum := by
  rw [wordACount_zero_eq_countP _ (ge_neg_one_lukaShuffle sl bl)]
  rw [← sum_lukaMaskList (lukaShuffle sl bl)]
  rw [lukaMaskList_shuffle sl bl hle]

private lemma lukaWordWeight_lukaShuffle (θ : ℕ → ℝ≥0) (sl bl : List ℕ)
    (hle : ∀ b ∈ bl, b ≤ 1)
    (hzero : bl.countP (fun b => decide (b = 0)) = sl.length) :
    lukaWordWeight θ (lukaShuffle sl bl) =
      (θ 0) ^ bl.sum * (sl.map fun x => θ (x + 1)).prod := by
  induction bl generalizing sl with
  | nil =>
      have hsl : sl = [] := by
        have h := hzero
        simp at h
        exact List.length_eq_zero_iff.mp h.symm
      subst hsl
      simp [lukaShuffle, lukaWordWeight]
  | cons b bs ih =>
      have hb : b ≤ 1 := hle b (by simp)
      have hle_bs : ∀ x ∈ bs, x ≤ 1 := fun x hx => hle x (by simp [hx])
      by_cases hb0 : b = 0
      · subst b
        have hcnt : (0 :: bs).countP (fun b => decide (b = 0)) =
            1 + bs.countP (fun b => decide (b = 0)) := by
          simp [Nat.add_comm]
        have hlenpos : 0 < sl.length := by
          rw [hcnt] at hzero
          omega
        cases sl with
        | nil => simp at hlenpos
        | cons x xs =>
            have htail : bs.countP (fun b => decide (b = 0)) = xs.length := by
              rw [hcnt] at hzero
              simp at hzero
              omega
            have hsum := ih xs hle_bs htail
            have htoNat : (((x : ℤ) + 1).toNat) = x + 1 := by
              rw [show (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) by push_cast; ring]
              exact Int.toNat_natCast (x + 1)
            rw [lukaShuffle_cons_zero_cons, lukaWordWeight_cons, hsum]
            simp only [List.map_cons, List.prod_cons, List.sum_cons, zero_add, htoNat]
            ac_rfl
      · have hb1 : b = 1 := by omega
        subst b
        have hcnt : (1 :: bs).countP (fun b => decide (b = 0)) =
            bs.countP (fun b => decide (b = 0)) := by
          simp
        have htail : bs.countP (fun b => decide (b = 0)) = sl.length := by
          rw [hcnt] at hzero
          exact hzero
        have hsum := ih sl hle_bs htail
        rw [lukaShuffle_cons_ne_zero sl 1 bs (by norm_num), lukaWordWeight_cons, hsum]
        simp only [List.sum_cons, pow_add, pow_one,
          show (-1 : ℤ) + 1 = 0 by norm_num, Int.toNat_zero]
        ac_rfl

/-! ## The binary bridge subtype and the equivalence -/

private def BinaryBridge (n K : ℕ) :=
  {l : WeightedBridge.Bridge n K // ∀ i, l.val i ≤ 1}

private noncomputable instance lukaSepBinaryBridgeFintype (n K : ℕ) : Fintype (BinaryBridge n K) := by
  classical
  unfold BinaryBridge
  infer_instance

private lemma binaryBridge_toList_le {n K : ℕ} (l : BinaryBridge n K) :
    ∀ x ∈ bridgeToList l.1, x ≤ 1 := by
  intro x hx
  rw [bridgeToList] at hx
  simp only [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact l.2 i

private lemma sum_add_countP_zero_eq_length (bl : List ℕ) (hle : ∀ b ∈ bl, b ≤ 1) :
    bl.sum + bl.countP (fun b => decide (b = 0)) = bl.length := by
  induction bl with
  | nil => rfl
  | cons b bs ih =>
      have hb : b ≤ 1 := hle b (by simp)
      have hle_bs : ∀ x ∈ bs, x ≤ 1 := fun x hx => hle x (by simp [hx])
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp only [List.sum_cons, zero_add, List.countP_cons, decide_true, ite_true,
          List.length_cons]
        have h := ih hle_bs
        omega
      · have h10 : decide ((1 : ℕ) = 0) = false := by simp
        simp only [List.sum_cons, List.countP_cons, h10, Bool.false_eq_true, ite_false,
          add_zero, List.length_cons]
        have h := ih hle_bs
        omega

private noncomputable def lukaSplit (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (w : LukaBridge n K) : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K := by
  classical
  have hlen : w.val.val.length = n := w.val.property.1
  have hge : ∀ z ∈ w.val.val, -1 ≤ z := w.val.property.2.1
  have hsum : w.val.val.sum = -1 := w.val.property.2.2
  have hcnt : wordACount {0} w.val.val = K := w.property
  have hcnt' : w.val.val.countP (fun z => decide (z = -1)) = K := by
    rw [← wordACount_zero_eq_countP w.val.val hge, hcnt]
  have hposlen : (lukaPosList w.val.val).length = n - K := by
    have h := length_lukaPosList_add_count w.val.val
    omega
  have hpossum : (lukaPosList w.val.val).sum = K - 1 := by
    have h := sum_lukaPosList_cast w.val.val hge hsum
    rw [hcnt'] at h
    have hZ : ((lukaPosList w.val.val).sum : ℤ) = ((K - 1 : ℕ) : ℤ) := by omega
    exact_mod_cast hZ
  have hblen : (lukaMaskList w.val.val).length = n := by
    simp [lukaMaskList, hlen]
  have hblsum : (lukaMaskList w.val.val).sum = K := by
    rw [sum_lukaMaskList, hcnt']
  have hblle : ∀ x ∈ lukaMaskList w.val.val, x ≤ 1 := by
    intro x hx
    simp only [lukaMaskList, List.mem_map] at hx
    obtain ⟨z, _, rfl⟩ := hx
    split_ifs <;> omega
  refine ⟨bridgeOfList (lukaPosList w.val.val) hposlen hpossum,
    ⟨bridgeOfList (lukaMaskList w.val.val) hblen hblsum, ?_⟩⟩
  intro i
  have hmem : (bridgeOfList (lukaMaskList w.val.val) hblen hblsum).val i ∈
      lukaMaskList w.val.val := by
    unfold bridgeOfList
    exact List.get_mem _ _
  exact hblle _ hmem

private noncomputable def lukaMerge (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K) : LukaBridge n K := by
  classical
  have hsl_len : (bridgeToList p.1).length = n - K := bridgeToList_length p.1
  have hsl_sum : (bridgeToList p.1).sum = K - 1 := bridgeToList_sum p.1
  have hbl_len : (bridgeToList p.2.1).length = n := bridgeToList_length p.2.1
  have hbl_sum : (bridgeToList p.2.1).sum = K := bridgeToList_sum p.2.1
  have hbl_le : ∀ b ∈ bridgeToList p.2.1, b ≤ 1 := binaryBridge_toList_le p.2
  have hzero : (bridgeToList p.2.1).countP (fun b => decide (b = 0)) =
      (bridgeToList p.1).length := by
    have h := sum_add_countP_zero_eq_length (bridgeToList p.2.1) hbl_le
    omega
  have hlen : (lukaShuffle (bridgeToList p.1) (bridgeToList p.2.1)).length = n := by
    rw [length_lukaShuffle _ _ hbl_le (le_of_eq hzero), hbl_len]
  have hge : ∀ z ∈ lukaShuffle (bridgeToList p.1) (bridgeToList p.2.1), -1 ≤ z :=
    ge_neg_one_lukaShuffle _ _
  have hsum : (lukaShuffle (bridgeToList p.1) (bridgeToList p.2.1)).sum = -1 := by
    rw [sum_lukaShuffle _ _ hbl_le hzero, hsl_sum, hbl_sum]
    omega
  have hword : wordACount {0} (lukaShuffle (bridgeToList p.1) (bridgeToList p.2.1)) = K := by
    rw [wordACount_lukaShuffle _ _ hbl_le, hbl_sum]
  exact ⟨⟨lukaShuffle (bridgeToList p.1) (bridgeToList p.2.1), hlen, hge, hsum⟩, hword⟩

private lemma lukaSplit_fst_bridgeToList (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (w : LukaBridge n K) :
    bridgeToList (lukaSplit n K hK hKn w).1 = lukaPosList w.val.val := by
  unfold lukaSplit
  dsimp only
  exact bridgeToList_bridgeOfList _ _ _

private lemma lukaSplit_snd_bridgeToList (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (w : LukaBridge n K) :
    bridgeToList (lukaSplit n K hK hKn w).2.1 = lukaMaskList w.val.val := by
  unfold lukaSplit
  dsimp only
  exact bridgeToList_bridgeOfList _ _ _

private lemma lukaMerge_val (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K) :
    (lukaMerge n K hK hKn p).val.val =
      lukaShuffle (bridgeToList p.1) (bridgeToList p.2.1) := by
  unfold lukaMerge
  rfl

private lemma lukaMerge_lukaSplit (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n) (w : LukaBridge n K) :
    lukaMerge n K hK hKn (lukaSplit n K hK hKn w) = w := by
  apply Subtype.ext
  apply Subtype.ext
  rw [lukaMerge_val, lukaSplit_fst_bridgeToList, lukaSplit_snd_bridgeToList]
  exact lukaShuffle_split w.val.val w.val.property.2.1

private lemma lukaSplit_lukaMerge (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K) :
    lukaSplit n K hK hKn (lukaMerge n K hK hKn p) = p := by
  obtain ⟨s, l⟩ := p
  have hsl_len : (bridgeToList s).length = n - K := bridgeToList_length s
  have hbl_len : (bridgeToList l.1).length = n := bridgeToList_length l.1
  have hbl_sum : (bridgeToList l.1).sum = K := bridgeToList_sum l.1
  have hbl_le : ∀ b ∈ bridgeToList l.1, b ≤ 1 := binaryBridge_toList_le l
  have hzero : (bridgeToList l.1).countP (fun b => decide (b = 0)) =
      (bridgeToList s).length := by
    have h := sum_add_countP_zero_eq_length (bridgeToList l.1) hbl_le
    omega
  apply Prod.ext
  · apply bridgeToList_injective
    rw [lukaSplit_fst_bridgeToList, lukaMerge_val]
    rw [lukaPosList_shuffle (bridgeToList s) (bridgeToList l.1) hbl_le (le_of_eq hzero),
      hzero, List.take_length]
  · apply Subtype.ext
    apply bridgeToList_injective
    rw [lukaSplit_snd_bridgeToList, lukaMerge_val]
    rw [lukaMaskList_shuffle (bridgeToList s) (bridgeToList l.1) hbl_le]

private noncomputable def lukaSepEquiv (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n) :
    LukaBridge n K ≃ WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K where
  toFun := lukaSplit n K hK hKn
  invFun := lukaMerge n K hK hKn
  left_inv := lukaMerge_lukaSplit n K hK hKn
  right_inv := lukaSplit_lukaMerge n K hK hKn

/-! ## Weights and positivity -/

private lemma weight_nonnegativeLukaWeights_eq_prod_map {n m : ℕ} (θ : ℕ → ℝ≥0)
    (s : WeightedBridge.Bridge n m) :
    WeightedBridge.weight (nonnegativeLukaWeights θ) s =
      ((bridgeToList s).map fun x => θ (x + 1)).prod := by
  simp [WeightedBridge.weight, nonnegativeLukaWeights, bridgeToList, List.prod_ofFn,
    List.map_ofFn]

private lemma weight_binaryMaskWeights_of_binary {n K : ℕ} (l : BinaryBridge n K) :
    WeightedBridge.weight binaryMaskWeights l.1 = 1 := by
  unfold WeightedBridge.weight binaryMaskWeights
  apply Finset.prod_eq_one
  intro i _
  simp [l.2 i]

private lemma weight_binaryMaskWeights_eq_zero_of_not_binary {n K : ℕ}
    (l : WeightedBridge.Bridge n K) (hl : ¬ ∀ i, l.val i ≤ 1) :
    WeightedBridge.weight binaryMaskWeights l = 0 := by
  unfold WeightedBridge.weight binaryMaskWeights
  obtain ⟨i, hi⟩ := not_forall.mp hl
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma lukaWordWeight_lukaMerge (θ : ℕ → ℝ≥0) (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K) :
    lukaWordWeight θ (lukaMerge n K hK hKn p).val.val =
      (θ 0) ^ K * (WeightedBridge.weight (nonnegativeLukaWeights θ) p.1 *
        WeightedBridge.weight binaryMaskWeights p.2.1) := by
  classical
  have hbl_le : ∀ b ∈ bridgeToList p.2.1, b ≤ 1 := binaryBridge_toList_le p.2
  have hzero : (bridgeToList p.2.1).countP (fun b => decide (b = 0)) =
      (bridgeToList p.1).length := by
    have h := sum_add_countP_zero_eq_length (bridgeToList p.2.1) hbl_le
    have hbl_sum := bridgeToList_sum p.2.1
    have hbl_len := bridgeToList_length p.2.1
    have hsl_len := bridgeToList_length p.1
    omega
  rw [lukaMerge_val, lukaWordWeight_lukaShuffle θ _ _ hbl_le hzero]
  rw [weight_nonnegativeLukaWeights_eq_prod_map,
    weight_binaryMaskWeights_of_binary p.2, mul_one, bridgeToList_sum]

private lemma sum_bridge_eq_sum_binary {n K : ℕ}
    (f : WeightedBridge.Bridge n K → ℝ≥0) (hf : ∀ l, (¬ ∀ i, l.val i ≤ 1) → f l = 0) :
    (∑ l : WeightedBridge.Bridge n K, f l) = ∑ l : BinaryBridge n K, f l.1 := by
  classical
  let p : WeightedBridge.Bridge n K → Prop := fun l => ∀ i, l.val i ≤ 1
  have hsub : (∑ l ∈ Finset.univ.filter p, f l) = ∑ l : BinaryBridge n K, f l.1 := by
    rw [Finset.sum_subtype (s := Finset.univ.filter p)]
    · rfl
    · intro x
      simp [p]
  rw [← hsub]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ hl
  have hnot : ¬ p l := by
    intro h
    exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact hf l hnot

private lemma normalizer_binaryMask_eq_sum_binary (n K : ℕ) :
    WeightedBridge.normalizer binaryMaskWeights n K =
      ∑ l : BinaryBridge n K, WeightedBridge.weight binaryMaskWeights l.1 := by
  classical
  unfold WeightedBridge.normalizer
  exact sum_bridge_eq_sum_binary (fun l => WeightedBridge.weight binaryMaskWeights l)
    (fun l hl => weight_binaryMaskWeights_eq_zero_of_not_binary l hl)

private lemma lukaBridgeTotal_eq_normalizer (θ : ℕ → ℝ≥0) (n K : ℕ) (hK : 1 ≤ K)
    (hKn : K ≤ n) :
    lukaBridgeTotal θ n K =
      (θ 0) ^ K * (WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1) *
        WeightedBridge.normalizer binaryMaskWeights n K) := by
  classical
  let e := lukaSepEquiv n K hK hKn
  let W1 : WeightedBridge.Bridge (n - K) (K - 1) → ℝ≥0 :=
    WeightedBridge.weight (nonnegativeLukaWeights θ)
  let W2 : WeightedBridge.Bridge n K → ℝ≥0 := WeightedBridge.weight binaryMaskWeights
  let c : ℝ≥0 := (θ 0) ^ K
  have hsum : (∑ w : LukaBridge n K, lukaWordWeight θ w.val.val) =
      ∑ p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K,
        c * (W1 p.1 * W2 p.2.1) := by
    rw [← Equiv.sum_comp e.symm (fun w : LukaBridge n K => lukaWordWeight θ w.val.val)]
    apply Finset.sum_congr rfl
    intro p _
    simpa [e, c, W1, W2, lukaSepEquiv] using lukaWordWeight_lukaMerge θ n K hK hKn p
  rw [lukaBridgeTotal, hsum]
  have hprod : (∑ p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K,
      c * (W1 p.1 * W2 p.2.1)) =
      c * ((∑ s : WeightedBridge.Bridge (n - K) (K - 1), W1 s) *
        (∑ l : BinaryBridge n K, W2 l.1)) := by
    calc
      ∑ p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K,
          c * (W1 p.1 * W2 p.2.1)
          = ∑ s : WeightedBridge.Bridge (n - K) (K - 1), ∑ l : BinaryBridge n K,
              (c * W1 s) * W2 l.1 := by
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl
              intro s _
              apply Finset.sum_congr rfl
              intro l _
              rw [mul_assoc]
      _ = ∑ s : WeightedBridge.Bridge (n - K) (K - 1),
            (c * W1 s) * (∑ l : BinaryBridge n K, W2 l.1) := by
              apply Finset.sum_congr rfl
              intro s _
              rw [Finset.mul_sum]
      _ = c * ((∑ s : WeightedBridge.Bridge (n - K) (K - 1), W1 s) *
            (∑ l : BinaryBridge n K, W2 l.1)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  rw [hprod]
  have hW1 : (∑ s : WeightedBridge.Bridge (n - K) (K - 1), W1 s) =
      WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1) := rfl
  have hW2 : (∑ l : BinaryBridge n K, W2 l.1) =
      WeightedBridge.normalizer binaryMaskWeights n K := by
    simpa [W2] using (normalizer_binaryMask_eq_sum_binary n K).symm
  rw [hW1, hW2]

private def firstKOnes (n K : ℕ) : Fin n → ℕ := fun i => if i.val < K then 1 else 0

private lemma sum_firstKOnes (n K : ℕ) (hKn : K ≤ n) :
    ∑ i : Fin n, firstKOnes n K i = K := by
  simp only [firstKOnes]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < K then 1 else 0) n]
  have hfilter : (Finset.range n).filter (fun i => i < K) = Finset.range K := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.card_filter, hfilter, Finset.card_range]

private def firstKOnesBridge (n K : ℕ) (hKn : K ≤ n) : BinaryBridge n K :=
  ⟨⟨firstKOnes n K, sum_firstKOnes n K hKn⟩, by
    intro i
    simp only [firstKOnes]
    split_ifs <;> omega⟩

private lemma normalizer_binaryMask_pos (n K : ℕ) (hKn : K ≤ n) :
    0 < WeightedBridge.normalizer binaryMaskWeights n K := by
  classical
  let l := firstKOnesBridge n K hKn
  refine Finset.sum_pos' (fun _ _ => by positivity) ⟨l.1, Finset.mem_univ _, ?_⟩
  rw [weight_binaryMaskWeights_of_binary l]
  norm_num

/-! ## Prefix sums and separated positions -/

private lemma countP_take_le {α : Type*} (p : α → Bool) (l : List α) (k : ℕ) :
    (l.take k).countP p ≤ l.countP p := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
      cases k with
      | zero => simp
      | succ k =>
          by_cases hp : p a = true
          · simp only [List.take_succ_cons, List.countP_cons, hp, ite_true]
            exact Nat.succ_le_succ (ih k)
          · have hp' : p a = false := by cases h : p a <;> simp_all
            simp only [List.take_succ_cons, List.countP_cons, hp', Bool.false_eq_true,
              ite_false, add_zero]
            exact ih k

private lemma countP_not_add_countP {α : Type*} (p : α → Bool) (l : List α) :
    l.countP (fun x => !p x) + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases hp : p a = true
      · rw [List.countP_cons, List.countP_cons, List.length_cons, hp]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        omega
      · have hp' : p a = false := by cases h : p a <;> simp_all
        rw [List.countP_cons, List.countP_cons, List.length_cons, hp']
        simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
        omega

private lemma sum_eq_sum_lukaPosList_sub_lukaMaskList (x : List ℤ)
    (hge : ∀ z ∈ x, -1 ≤ z) :
    x.sum = ((lukaPosList x).sum : ℤ) - ((lukaMaskList x).sum : ℤ) := by
  have hsplit := sum_eq_sum_filter_add x (fun z => decide (z = -1))
  have hneg := sum_filter_eq_neg_one x
  have hpos := sum_lukaPosList_eq_filter_sum x hge
  have hmask := sum_lukaMaskList x
  omega

private lemma filter_take_eq_take_filter {α : Type*} (l : List α) (p : α → Bool) (k : ℕ) :
    (l.take k).filter p = (l.filter p).take ((l.take k).countP p) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
      cases k with
      | zero => simp
      | succ k =>
          by_cases hp : p a = true
          · have hcount : ((a :: l).take (k + 1)).countP p = (l.take k).countP p + 1 := by
              simp [hp]
            rw [hcount, List.take_succ_cons, List.filter_cons_of_pos hp,
              List.filter_cons_of_pos hp, List.take_succ_cons]
            exact congrArg (List.cons a) (ih k)
          · have hp' : p a = false := by cases h : p a <;> simp_all
            have hcount : ((a :: l).take (k + 1)).countP p = (l.take k).countP p := by
              simp [hp']
            have hneg : ¬ p a = true := by simp [hp']
            rw [hcount, List.take_succ_cons, List.filter_cons_of_neg hneg,
              List.filter_cons_of_neg hneg]
            exact ih k

private lemma lukaMaskList_take (x : List ℤ) (k : ℕ) :
    lukaMaskList (x.take k) = (lukaMaskList x).take k := by
  simp [lukaMaskList, List.map_take]

private lemma lukaPosList_take (x : List ℤ) (k : ℕ) :
    lukaPosList (x.take k) =
      (lukaPosList x).take ((x.take k).countP (fun z => !decide (z = -1))) := by
  unfold lukaPosList
  rw [filter_take_eq_take_filter, List.map_take]

private lemma countP_ne_neg_one_eq_length_lukaPosList (x : List ℤ) :
    x.countP (fun z => !decide (z = -1)) = (lukaPosList x).length := by
  have h1 := length_lukaPosList_add_count x
  have h2 := countP_not_add_countP (fun z : ℤ => decide (z = -1)) x
  omega

private lemma countP_nonneg_take_shuffle (sl bl : List ℕ) (hle : ∀ b ∈ bl, b ≤ 1)
    (hzero : bl.countP (fun b => decide (b = 0)) ≤ sl.length)
    (k : ℕ) (hk : k ≤ bl.length) :
    ((lukaShuffle sl bl).take k).countP (fun z => !decide (z = -1)) =
      k - (bl.take k).sum := by
  let x := lukaShuffle sl bl
  change (x.take k).countP (fun z => !decide (z = -1)) = k - (bl.take k).sum
  have hxlen : x.length = bl.length := length_lukaShuffle sl bl hle hzero
  have htake_len : (x.take k).length = k := by
    rw [List.length_take, hxlen]
    omega
  have hneg : (x.take k).countP (fun z => decide (z = -1)) = (bl.take k).sum := by
    rw [← sum_lukaMaskList (x.take k), lukaMaskList_take]
    have hxmask : lukaMaskList x = bl := lukaMaskList_shuffle sl bl hle
    rw [hxmask]
  have h := countP_not_add_countP (fun z : ℤ => decide (z = -1)) (x.take k)
  rw [hneg, htake_len] at h
  omega

private lemma sum_take_lukaShuffle (sl bl : List ℕ) (hle : ∀ b ∈ bl, b ≤ 1)
    (hzero : bl.countP (fun b => decide (b = 0)) = sl.length)
    (k : ℕ) (hk : k ≤ bl.length) :
    ((lukaShuffle sl bl).take k).sum =
      (((sl.take (k - (bl.take k).sum)).sum : ℕ) : ℤ) - ((bl.take k).sum : ℤ) := by
  let x := lukaShuffle sl bl
  change (x.take k).sum =
    (((sl.take (k - (bl.take k).sum)).sum : ℕ) : ℤ) - ((bl.take k).sum : ℤ)
  have hxge : ∀ z ∈ x, -1 ≤ z := ge_neg_one_lukaShuffle sl bl
  have hxge_take : ∀ z ∈ x.take k, -1 ≤ z := by
    intro z hz
    apply hxge z
    have hmem : z ∈ List.take k x ++ List.drop k x := List.mem_append_left _ hz
    rw [List.take_append_drop] at hmem
    exact hmem
  have hzero_le : bl.countP (fun b => decide (b = 0)) ≤ sl.length := le_of_eq hzero
  have hcount := countP_nonneg_take_shuffle sl bl hle hzero_le k hk
  have hposx : lukaPosList x = sl := by
    change lukaPosList (lukaShuffle sl bl) = sl
    rw [lukaPosList_shuffle sl bl hle hzero_le, hzero, List.take_length]
  have hpos_take : lukaPosList (x.take k) = sl.take (k - (bl.take k).sum) := by
    rw [lukaPosList_take, hcount, hposx]
  have hmask_take : lukaMaskList (x.take k) = (bl.take k) := by
    change lukaMaskList ((lukaShuffle sl bl).take k) = bl.take k
    rw [lukaMaskList_take, lukaMaskList_shuffle sl bl hle]
  rw [sum_eq_sum_lukaPosList_sub_lukaMaskList (x.take k) hxge_take, hpos_take, hmask_take]

private lemma position_eq_sum_take_bridgeToList {n m : ℕ} (p : WeightedBridge.Bridge n m)
    (k : Fin (n + 1)) :
    WeightedBridge.position p k = ((bridgeToList p).take k.val).sum := by
  unfold WeightedBridge.position bridgeToList
  rw [List.sum_take_ofFn]

private lemma sum_fin_filter_lt_eq_sum_take_bridgeToList {n m : ℕ}
    (p : WeightedBridge.Bridge n m) (i : ℕ) :
    (∑ j : Fin n with j.val < i, p.val j) = ((bridgeToList p).take i).sum := by
  rw [bridgeToList, List.sum_take_ofFn]

private lemma separatedLukaPositions_eq_sum_take {n K : ℕ}
    (s : WeightedBridge.Bridge (n - K) (K - 1)) (l : WeightedBridge.Bridge n K)
    (k : Fin (n + 1)) :
    separatedLukaPositions s l k =
      (↑(∑ i : Fin (n - K) with i.val < k.val - ((bridgeToList l).take k.val).sum, s.val i) : ℤ) -
        (((bridgeToList l).take k.val).sum : ℤ) := by
  unfold separatedLukaPositions
  rw [position_eq_sum_take_bridgeToList l k]

private lemma separatedLukaPositions_lukaMerge (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K) :
    ∀ k : Fin (n + 1),
      ((lukaMerge n K hK hKn p).val.val.take k.val).sum =
        separatedLukaPositions p.1 p.2.1 k := by
  obtain ⟨s, l⟩ := p
  intro k
  have hbl_len : (bridgeToList l.1).length = n := bridgeToList_length l.1
  have hbl_le : ∀ b ∈ bridgeToList l.1, b ≤ 1 := binaryBridge_toList_le l
  have hzero : (bridgeToList l.1).countP (fun b => decide (b = 0)) =
      (bridgeToList s).length := by
    have h := sum_add_countP_zero_eq_length (bridgeToList l.1) hbl_le
    have hsl_len := bridgeToList_length s
    have hbl_sum := bridgeToList_sum l.1
    omega
  have hk : k.val ≤ (bridgeToList l.1).length := by
    rw [hbl_len]
    exact Nat.lt_succ_iff.mp k.isLt
  rw [lukaMerge_val]
  rw [sum_take_lukaShuffle (bridgeToList s) (bridgeToList l.1) hbl_le hzero k.val hk]
  rw [separatedLukaPositions_eq_sum_take s l.1 k]
  rw [sum_fin_filter_lt_eq_sum_take_bridgeToList s
    (k.val - ((bridgeToList l.1).take k.val).sum)]

private lemma separatedLukaPositions_equiv_symm (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K) :
    (fun k : Fin (n + 1) =>
        (((lukaSepEquiv n K hK hKn).symm p).val.val.take k.val).sum) =
      separatedLukaPositions p.1 p.2.1 := by
  funext k
  exact separatedLukaPositions_lukaMerge n K hK hKn p k

private lemma separatedLukaPositions_equiv (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (w : LukaBridge n K) :
    (fun k : Fin (n + 1) => (w.val.val.take k.val).sum) =
      separatedLukaPositions (lukaSepEquiv n K hK hKn w).1
        (lukaSepEquiv n K hK hKn w).2.1 := by
  funext k
  have h := separatedLukaPositions_lukaMerge n K hK hKn (lukaSepEquiv n K hK hKn w) k
  have he : lukaMerge n K hK hKn (lukaSepEquiv n K hK hKn w) = w :=
    (lukaSepEquiv n K hK hKn).symm_apply_apply w
  rw [he] at h
  exact h

/-! ## Finite weighted PMF identities -/

private lemma weightedFinitePMFNNReal_apply_eq {X : Type*} [Fintype X] (W : X → ℝ≥0)
    (h : 0 < ∑ x, W x) (x : X) :
    weightedFinitePMFNNReal W h x = ((W x / ∑ y, W y : ℝ≥0) : ℝ≥0∞) := by
  unfold weightedFinitePMFNNReal
  rw [weightedFinitePMF_apply, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_div (ne_of_gt h)]

private lemma weightedFinitePMFNNReal_bind_map_apply {α β γ : Type*}
    [Fintype α] [Fintype β] [DecidableEq γ]
    (W : α → ℝ≥0) (V : β → ℝ≥0) (hW : 0 < ∑ a, W a) (hV : 0 < ∑ b, V b)
    (f : α → β → γ) (x : γ) :
    ((weightedFinitePMFNNReal W hW).bind
        (fun a => (weightedFinitePMFNNReal V hV).map (f a))) x =
      (((∑ a, ∑ b, if x = f a b then W a * V b else 0) /
          ((∑ a, W a) * (∑ b, V b)) : ℝ≥0) : ℝ≥0∞) := by
  classical
  let ZW : ℝ≥0 := ∑ a, W a
  let ZV : ℝ≥0 := ∑ b, V b
  have hZW : ZW ≠ 0 := ne_of_gt hW
  have hZV : ZV ≠ 0 := ne_of_gt hV
  have hterm : ∀ a : α,
      (W a / ZW) * (∑ b : β, if x = f a b then V b / ZV else 0) =
        (∑ b : β, if x = f a b then W a * V b else 0) / (ZW * ZV) := by
    intro a
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : x = f a b
    · simp only [h, ite_true]
      rw [div_mul_div_comm]
    · simp [h]
  rw [PMF.bind_apply]
  simp only [PMF.map_apply, tsum_fintype]
  simp_rw [weightedFinitePMFNNReal_apply_eq]
  calc
    ∑ a : α, (↑(W a / ZW) : ℝ≥0∞) *
        (∑ b : β, if x = f a b then ↑(V b / ZV) else 0)
        = ∑ a : α, (↑(W a / ZW) : ℝ≥0∞) *
            ↑(∑ b : β, if x = f a b then V b / ZV else 0) := by
            apply Finset.sum_congr rfl
            intro a _
            congr 1
            rw [ENNReal.ofNNReal_finsetSum]
            apply Finset.sum_congr rfl
            intro b _
            by_cases h : x = f a b <;> simp [h]
    _ = ∑ a : α, ↑((W a / ZW) * (∑ b : β, if x = f a b then V b / ZV else 0)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [ENNReal.coe_mul]
    _ = ∑ a : α, ↑((∑ b : β, if x = f a b then W a * V b else 0) / (ZW * ZV)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [hterm a]
    _ = ↑(∑ a : α, (∑ b : β, if x = f a b then W a * V b else 0) / (ZW * ZV)) := by
            rw [ENNReal.ofNNReal_finsetSum]
    _ = ↑((∑ a : α, ∑ b : β, if x = f a b then W a * V b else 0) /
          ((∑ a, W a) * (∑ b, V b))) := by
            congr 1
            rw [Finset.sum_div]

theorem lemma_4_2_proof (θ : ℕ → ℝ≥0) (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (h : 0 < lukaBridgeTotal θ n K) :
    ∃ (hs : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1))
      (hl : 0 < WeightedBridge.normalizer binaryMaskWeights n K),
      (WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
          (fun s => (WeightedBridge.law binaryMaskWeights n K hl).map (separatedLukaPositions s)) =
        (lukaBridgeLaw θ n K h).map (fun w (k : Fin (n + 1)) => (w.val.val.take k.val).sum) := by
  classical
  let W1 : WeightedBridge.Bridge (n - K) (K - 1) → ℝ≥0 :=
    WeightedBridge.weight (nonnegativeLukaWeights θ)
  let W2 : WeightedBridge.Bridge n K → ℝ≥0 := WeightedBridge.weight binaryMaskWeights
  let Wl : LukaBridge n K → ℝ≥0 := fun w => lukaWordWeight θ w.val.val
  let Z1 : ℝ≥0 := ∑ s, W1 s
  let Z2 : ℝ≥0 := ∑ l, W2 l
  let Zl : ℝ≥0 := ∑ w, Wl w
  let c : ℝ≥0 := (θ 0) ^ K
  have htot : Zl = c * (Z1 * Z2) := by
    simpa [Zl, Z1, Z2, c, W1, W2, Wl, lukaBridgeTotal, WeightedBridge.normalizer]
      using lukaBridgeTotal_eq_normalizer θ n K hK hKn
  have hZl : 0 < Zl := by
    simpa [Zl, Wl, lukaBridgeTotal] using h
  have hl : 0 < WeightedBridge.normalizer binaryMaskWeights n K :=
    normalizer_binaryMask_pos n K hKn
  have hZ2 : 0 < Z2 := by
    simpa [Z2, W2, WeightedBridge.normalizer] using hl
  have hc : 0 < c := by
    by_contra hnot
    have hc0 : c = 0 := le_antisymm (le_of_not_gt hnot) (by positivity)
    have : Zl = 0 := by rw [htot, hc0, zero_mul]
    exact (ne_of_gt hZl) this
  have hZ1 : 0 < Z1 := by
    by_contra hnot
    have hZ10 : Z1 = 0 := le_antisymm (le_of_not_gt hnot) (by positivity)
    have hprod0 : Z1 * Z2 = 0 := by rw [hZ10, zero_mul]
    have : Zl = 0 := by rw [htot, hprod0, mul_zero]
    exact (ne_of_gt hZl) this
  have hs : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1) := by
    simpa [Z1, W1, WeightedBridge.normalizer] using hZ1
  refine ⟨hs, hl, ?_⟩
  have h1 : 0 < ∑ s : WeightedBridge.Bridge (n - K) (K - 1), W1 s := by
    simpa [Z1] using hZ1
  have h2 : 0 < ∑ l : WeightedBridge.Bridge n K, W2 l := by
    simpa [Z2] using hZ2
  have hWl : 0 < ∑ w : LukaBridge n K, Wl w := by
    simpa [Zl] using hZl
  have hlaw1 : WeightedBridge.law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs =
      weightedFinitePMFNNReal W1 h1 := by
    simpa [W1, h1, WeightedBridge.normalizer] using
      WeightedBridge.law_eq_weightedFinitePMFNNReal (nonnegativeLukaWeights θ) (n - K) (K - 1) hs
  have hlaw2 : WeightedBridge.law binaryMaskWeights n K hl =
      weightedFinitePMFNNReal W2 h2 := by
    simpa [W2, h2, WeightedBridge.normalizer] using
      WeightedBridge.law_eq_weightedFinitePMFNNReal binaryMaskWeights n K hl
  have hlawL : lukaBridgeLaw θ n K h = weightedFinitePMFNNReal Wl hWl := by
    unfold lukaBridgeLaw
    rfl
  rw [hlaw1, hlaw2, hlawL]
  ext x
  let S1 : ℝ≥0 := ∑ s : WeightedBridge.Bridge (n - K) (K - 1),
      ∑ l : WeightedBridge.Bridge n K,
        if x = separatedLukaPositions s l then W1 s * W2 l else 0
  let S2 : ℝ≥0 := ∑ p : WeightedBridge.Bridge (n - K) (K - 1) × BinaryBridge n K,
        if x = separatedLukaPositions p.1 p.2.1 then W1 p.1 * W2 p.2.1 else 0
  let S3 : ℝ≥0 := ∑ w : LukaBridge n K,
    if x = (fun k : Fin (n + 1) => (w.val.val.take k.val).sum) then Wl w else 0
  have hLHS : ((weightedFinitePMFNNReal W1 h1).bind
      (fun s => (weightedFinitePMFNNReal W2 h2).map (separatedLukaPositions s))) x =
      ((S1 / (Z1 * Z2) : ℝ≥0) : ℝ≥0∞) := by
    rw [weightedFinitePMFNNReal_bind_map_apply W1 W2 h1 h2
      (fun s l => separatedLukaPositions s l) x]
  have hRHS : ((weightedFinitePMFNNReal Wl hWl).map
      (fun w (k : Fin (n + 1)) => (w.val.val.take k.val).sum)) x =
      ((S3 / Zl : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.map_apply]
    simp only [tsum_fintype]
    simp_rw [weightedFinitePMFNNReal_apply_eq]
    calc
      (∑ w : LukaBridge n K,
          (if x = (fun k : Fin (n + 1) => (w.val.val.take k.val).sum) then
            ((Wl w / Zl : ℝ≥0) : ℝ≥0∞) else 0) : ℝ≥0∞)
          = ((∑ w : LukaBridge n K,
              if x = (fun k : Fin (n + 1) => (w.val.val.take k.val).sum) then
                Wl w / Zl else 0 : ℝ≥0) : ℝ≥0∞) := by
              rw [ENNReal.ofNNReal_finsetSum]
              apply Finset.sum_congr rfl
              intro w _
              by_cases hw : x = (fun k : Fin (n + 1) => (w.val.val.take k.val).sum)
              · simp [hw]
              · simp [hw]
      _ = ((S3 / Zl : ℝ≥0) : ℝ≥0∞) := by
              congr 1
              simp only [S3]
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro w _
              by_cases hw : x = (fun k : Fin (n + 1) => (w.val.val.take k.val).sum)
              · simp [hw]
              · simp [hw]
  have hS12 : S1 = S2 := by
    simp only [S1, S2]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    exact sum_bridge_eq_sum_binary
      (fun l : WeightedBridge.Bridge n K =>
        if x = separatedLukaPositions s l then W1 s * W2 l else 0)
      (by
        intro l hl
        have hzero : W2 l = 0 := by
          simpa [W2] using weight_binaryMaskWeights_eq_zero_of_not_binary l hl
        simp [hzero])
  have hS32 : S3 = c * S2 := by
    simp only [S3, S2]
    rw [← Equiv.sum_comp (lukaSepEquiv n K hK hKn).symm
      (fun w : LukaBridge n K =>
        if x = (fun k : Fin (n + 1) => (w.val.val.take k.val).sum) then Wl w else 0)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hpx := separatedLukaPositions_equiv_symm n K hK hKn p
    have hw : Wl ((lukaSepEquiv n K hK hKn).symm p) = c * (W1 p.1 * W2 p.2.1) := by
      simpa [Wl, c, W1, W2, lukaSepEquiv] using lukaWordWeight_lukaMerge θ n K hK hKn p
    rw [hpx, hw]
    by_cases hp : x = separatedLukaPositions p.1 p.2.1 <;> simp [hp]
  rw [hLHS, hRHS, hS12, hS32, htot]
  congr 1
  exact (mul_div_mul_left S2 (Z1 * Z2) (ne_of_gt hc)).symm

end BiconditionedTreesMaps
