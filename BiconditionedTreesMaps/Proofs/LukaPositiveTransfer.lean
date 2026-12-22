module

public import BiconditionedTreesMaps.Proofs.LukaPositiveGeometry
public import BiconditionedTreesMaps.Proofs.CondensationPathStatistics
public import BiconditionedTreesMaps.Proofs.LukaBoundarySquare

/-! Mask and rotation identities for the condensation statistics and path. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Skorokhod
open BGW.Probability.WeightedBridge BGW.Probability.BridgeConvergence
open Filter Set
open scoped NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaPositive

open LukaSmall

/-- Rotation preserves the largest increment. -/
theorem lukaMaximum_rotate (w : List ℤ) (i : ℕ) :
    lukaMaximum (w.rotate i) = lukaMaximum w := by
  unfold lukaMaximum
  congr 1
  cases hw : w.max? with
  | none =>
    rw [List.max?_eq_none_iff] at hw ⊢
    simp [hw]
  | some m =>
    rw [List.max?_eq_some_iff] at hw ⊢
    exact ⟨List.mem_rotate.mpr hw.1, fun x hx => hw.2 x (List.mem_rotate.mp hx)⟩

/-- Inserting the negative steps preserves the largest nonnegative increment. -/
theorem lukaMaximum_separated {n K : ℕ} (hN : 0 < n - K)
    (s : Bridge (n - K) (K - 1)) (l : BinaryBridge n K) :
    lukaMaximum (separatedLukaWord s l.1) = (bridgeMaximum s : ℤ) := by
  have hn : Nonempty (Fin (n - K)) := ⟨⟨0, hN⟩⟩
  have hnonempty : (Finset.univ : Finset (Fin (n - K))).Nonempty := Finset.univ_nonempty
  have he : bridgeMaximum s ∈ s.val '' (Finset.univ : Finset (Fin (n - K))) :=
    Finset.sup_mem_of_nonempty hnonempty
  obtain ⟨k, _, hk⟩ := he
  let j := (zeroEquiv l).symm k
  have hj : zeroEquiv l j = k := (zeroEquiv l).apply_symm_apply k
  have hmax : (separatedLukaWord s l.1).max? = some (bridgeMaximum s : ℤ) := by
    rw [List.max?_eq_some_iff]
    constructor
    · apply List.mem_ofFn.mpr
      refine ⟨j.1, ?_⟩
      rw [separatedLukaPositions_succ_sub_of_zero s l j.1 j.2]
      change (s.val (zeroEquiv l j) : ℤ) = _
      rw [hj, hk]
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      by_cases hi : l.1.val i = 0
      · rw [separatedLukaPositions_succ_sub_of_zero s l i hi]
        exact_mod_cast (Finset.le_sup (f := s.val) (Finset.mem_univ _))
      · have hi' : l.1.val i = 1 := by have := l.2 i; omega
        rw [separatedLukaPositions_succ_sub_of_one s l i hi']
        exact (by norm_num : (-1 : ℤ) ≤ 0).trans (Int.natCast_nonneg _)
  simp [lukaMaximum, hmax]

/-- Joint law of the maximum and square sum in terms of the separated bridge. -/
theorem map_maximum_squares_of_excursion (θ : ℕ → ℝ≥0) (n K : ℕ)
    (hK : 1 ≤ K) (hKn : K < n) (he : 0 < lukaExcursionTotal θ n K)
    (hs : 0 < normalizer (nonnegativeLukaWeights θ) (n - K) (K - 1)) :
    (lukaExcursionLaw θ n K he).map (fun e =>
      (lukaMaximum e.val.val.val, lukaSquares e.val.val.val)) =
    (law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).map (fun s =>
      ((bridgeMaximum s : ℤ), (K : ℝ) + bridgeSquares s)) := by
  obtain ⟨hb, hv⟩ := map_lukaVervaatRotate_eq_lukaExcursionLaw θ n K hK hKn.le he
  obtain ⟨_, hl, hh⟩ := lukaBridgeLaw_map_word_eq_separated θ n K hK hKn.le hb
  let F (w : List ℤ) := (lukaMaximum w, lukaSquares w)
  calc
    _ = ((lukaBridgeLaw θ n K hb).map (fun w => w.val.val.rotate (vervaatIndex w.val.val))).map F := by
      rw [hv, PMF.map_comp]
      rfl
    _ = ((lukaBridgeLaw θ n K hb).map (fun w => w.val.val)).map F := by
      simp only [PMF.map_comp, Function.comp_def, F, lukaSquares_rotate, lukaMaximum_rotate]
    _ = (law (nonnegativeLukaWeights θ) (n - K) (K - 1) hs).bind
          (fun s => (binaryMaskLaw n K hl).map (fun l => F (separatedLukaWord s l.1))) := by
      rw [← hh, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
    _ = _ := by
      have hmask (s : Bridge (n - K) (K - 1)) :
          (binaryMaskLaw n K hl).map (fun l => F (separatedLukaWord s l.1)) =
            PMF.pure ((bridgeMaximum s : ℤ), (K : ℝ) + bridgeSquares s) := by
        have hf : (fun l : BinaryBridge n K => F (separatedLukaWord s l.1)) =
            Function.const _ ((bridgeMaximum s : ℤ), (K : ℝ) + bridgeSquares s) := by
          funext l
          dsimp only [F]
          rw [lukaMaximum_separated (Nat.sub_pos_of_lt hKn), lukaSquares_separatedLukaWord]
          rfl
        rw [hf, PMF.map_const]
      simp_rw [hmask]
      exact PMF.bind_pure_comp _ _

/-- Inserting the mask changes the linear residual only by the discrepancy
between the observed and proportional leaf counts. -/
theorem one_jump_prefix_separated {n K : ℕ} (a : Bridge (n - K) (K - 1))
    (l : BinaryBridge n K) (g : Fin (n - K)) {μ s E H : ℝ} (hs : 0 < s)
    (hs' : s = (K : ℝ) - μ * (n - K : ℕ))
    (hres : ∀ i ≤ n - K, |(∑ k : Fin (n - K) with k.val < i, (a.val k : ℝ)) / s -
      ((if g.val < i then 1 else 0) + μ * i / s)| ≤ E)
    (hmask : ∀ i : Fin (n + 1), |((K : ℝ) * i.val / n - position l.1 i) / s| ≤ H) :
    ∃ g' < (separatedLukaWord a l.1).length,
      ∀ i ≤ (separatedLukaWord a l.1).length,
        |prefixLevel (separatedLukaWord a l.1) i / s -
          ((if g' < i then 1 else 0) - (i : ℝ) / (separatedLukaWord a l.1).length)| ≤
        E + |μ + 1| * H := by
  let z := (zeroEquiv l).symm g
  let q (j : Fin (n + 1)) := j.val - position l.1 j
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := z.1.isLt; omega)
  have hK : K ≤ n := by have := g.isLt; omega
  have hq : Monotone q := by
    refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    have hi := l.2 i
    dsimp only [q, Fin.val_castSucc, Fin.val_succ]
    rw [position_succ]
    omega
  have hqg : q z.1.castSucc = g.val := by
    exact congrArg Fin.val ((zeroEquiv l).apply_symm_apply g)
  have hqg' : q z.1.succ = g.val + 1 := by
    have hz : position l.1 z.1.castSucc ≤ z.1.val := position_le_val l z.1.castSucc
    change z.1.val - position l.1 z.1.castSucc = _ at hqg
    change z.1.val + 1 - position l.1 z.1.succ = _
    rw [position_succ, z.2, add_zero]
    omega
  have htop : q (Fin.last n) = n - K := by
    simp [q, position_last]
  have hlen : (separatedLukaWord a l.1).length = n := by simp [separatedLukaWord]
  refine ⟨z.1.val, by rw [hlen]; exact z.1.isLt, ?_⟩
  intro i hi
  rw [hlen] at hi ⊢
  let j : Fin (n + 1) := ⟨i, by omega⟩
  have hgj : g.val < q j ↔ z.1.val < i := by
    constructor
    · intro hg
      by_contra! hle
      have hh := hq (show j ≤ z.1.castSucc from hle)
      rw [hqg] at hh
      omega
    · intro hg
      have hh := hq (show z.1.succ ≤ j from by change z.1.val + 1 ≤ i; omega)
      rw [hqg'] at hh
      omega
  have hj : q j ≤ n - K := htop ▸ hq (Fin.le_last _)
  have hrl := hres (q j) hj
  simp only [hgj] at hrl
  have hml := hmask j
  have hpre : prefixLevel (separatedLukaWord a l.1) i =
      (∑ k : Fin (n - K) with k.val < q j, (a.val k : ℝ)) - position l.1 j := by
    change prefixLevel (separatedLukaWord a l.1) j.val = _
    rw [prefixLevel, separatedLukaWord_prefix]
    unfold separatedLukaPositions
    push_cast
    rfl
  have hcalc : μ * (q j : ℝ) / s - (position l.1 j : ℝ) / s + (i : ℝ) / n =
      (μ + 1) * (((K : ℝ) * i / n - position l.1 j) / s) := by
    have hs'' : s = (K : ℝ) - μ * ((n : ℝ) - K) := by rwa [Nat.cast_sub hK] at hs'
    have hle : position l.1 j ≤ i := position_le_val l j
    rw [show (q j : ℝ) = (i : ℝ) - position l.1 j from Nat.cast_sub hle]
    field_simp [hs.ne', hn.ne']
    linear_combination (i : ℝ) * hs''
  rw [hpre, sub_div]
  have he : (∑ k : Fin (n - K) with k.val < q j, (a.val k : ℝ)) / s -
      (position l.1 j : ℝ) / s - ((if z.1.val < i then 1 else 0) - (i : ℝ) / n) =
      ((∑ k : Fin (n - K) with k.val < q j, (a.val k : ℝ)) / s -
        ((if z.1.val < i then 1 else 0) + μ * (q j : ℝ) / s)) +
      (μ + 1) * (((K : ℝ) * i / n - position l.1 j) / s) := by
    rw [← hcalc]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hrl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hml (abs_nonneg _)

end BiconditionedTreesMaps.LukaPositive
