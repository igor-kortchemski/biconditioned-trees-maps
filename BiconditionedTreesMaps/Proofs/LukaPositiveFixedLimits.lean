module

public import BiconditionedTreesMaps.Proofs.LukaPositiveFixed
public import BiconditionedTreesMaps.Proofs.LukaPositiveBridgeGeometry

/-! The two condensation statistics and the single-jump prefix estimate at fixed nonleaf length. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.WeightedBridge BGW.Probability.BridgeConvergence
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaPositive

private theorem fixed_length_good_bounds {m x T : ℕ} (a : Bridge (m + 1) x)
    (hT : x - bridgeMaximum a ≤ T) :
    ∃ g : Fin (m + 1), a.val g = bridgeMaximum a ∧
      (∀ i : ℕ, ∃ E : ℝ, 0 ≤ E ∧ E ≤ T ∧
        (∑ k : Fin (m + 1) with k.val < i, (a.val k : ℝ)) =
          (if g.val < i then (bridgeMaximum a : ℝ) else 0) + E) ∧
      (bridgeMaximum a : ℝ) ^ 2 ≤ bridgeSquares a ∧
      bridgeSquares a - (bridgeMaximum a : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by
  classical
  obtain ⟨g, _, hg⟩ := Finset.sup_mem_of_nonempty
    (f := a.val) (Finset.univ_nonempty : (Finset.univ : Finset (Fin (m + 1))).Nonempty)
  change a.val g = bridgeMaximum a at hg
  have hsum : a.val g + ∑ k : Fin m, a.val (g.succAbove k) = x :=
    (Fin.sum_univ_succAbove a.val g).symm.trans a.property
  have hsum' : (∑ k : Fin m, (a.val (g.succAbove k) : ℝ)) ≤ T := by
    have hh : (∑ k : Fin m, a.val (g.succAbove k)) ≤ T := by
      rw [← hg] at hT
      omega
    exact_mod_cast hh
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · intro i
    let f (k : Fin (m + 1)) : ℝ := if k.val < i then a.val k else 0
    refine ⟨∑ k : Fin m, f (g.succAbove k), Finset.sum_nonneg (fun _ _ => by
      unfold f; split <;> positivity), ?_, ?_⟩
    · refine (Finset.sum_le_sum (g := fun k => (a.val (g.succAbove k) : ℝ)) (fun k _ => ?_)).trans hsum'
      dsimp [f]
      split
      · exact le_rfl
      · exact Nat.cast_nonneg _
    · have hForm : (∑ k : Fin (m + 1) with k.val < i, (a.val k : ℝ)) = ∑ k, f k :=
        Finset.sum_filter ..
      rw [hForm, Fin.sum_univ_succAbove f g]
      simp only [f, hg]
  · change (bridgeMaximum a : ℝ) ^ 2 ≤ ∑ i, (a.val i : ℝ) ^ 2
    rw [Fin.sum_univ_succAbove (fun i => (a.val i : ℝ) ^ 2) g, hg]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · change (∑ i, (a.val i : ℝ) ^ 2) - (bridgeMaximum a : ℝ) ^ 2 ≤ (T : ℝ) ^ 2
    rw [Fin.sum_univ_succAbove (fun i => (a.val i : ℝ) ^ 2) g, hg, add_sub_cancel_left]
    exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hsum' 2)

/-- Fixed positive nonleaf lengths have the same maximum, square-sum and
prefix conclusions needed for excursion condensation. -/
theorem fixed_length_condensation {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    {β : ℝ} (ht : CondensationTail w ρ β) {m : ℕ} {x : ℕ → ℕ} {s : ℕ → ℝ} {μ : ℝ}
    (hs : Tendsto s atTop atTop) (hex : ∀ j, s j - 1 = (x j : ℝ) - μ * (m + 1))
    (h : ∀ j, 0 < normalizer w (m + 1) (x j)) :
    let p (j : ℕ) := law w (m + 1) (x j) (h j)
    (∀ η > 0, Tendsto (fun j => (p j).toOuterMeasure {a | ¬ NonleafPrefixBound a μ (s j) η})
      atTop (𝓝 0)) ∧
    RowConvergesInProbability p
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 ∧
    RowConvergesInProbability p
      (fun j a => (bridgeMaximum a : ℝ) / positiveRowScale (s j - 1)) 1 := by
  intro p
  let c := μ * ((m : ℝ) + 1)
  have hxR : Tendsto (fun j => (x j : ℝ)) atTop atTop := by
    refine (tendsto_atTop_add_const_right _ (c - 1) hs).congr (fun j => ?_)
    dsimp only [c]
    linarith [hex j]
  have hx := (tendsto_natCast_atTop_iff (R := ℝ)).mp hxR
  have he : Tendsto (fun j => s j - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1 : ℝ) hs
  have htail := tendsto_bad_of_fixed_length_control bd ht hx h
  refine ⟨?_, ?_, ?_⟩
  · intro η hη
    apply htail
    intro T
    let D := 2 * (T : ℝ) + 2 * |μ| * ((m : ℝ) + 1) + 1
    have ht := (tendsto_const_nhds (x := D)).div_atTop hs
    filter_upwards [ht.eventually (gt_mem_nhds hη), hs.eventually_gt_atTop 0] with j hj hsj
    intro a ha
    change T < x j - bridgeMaximum a
    by_contra! hT
    obtain ⟨g, hg, hpre, _, _⟩ := fixed_length_good_bounds a hT
    apply ha
    refine ⟨g, fun i hi => ?_⟩
    obtain ⟨E, hE0, hE, hpre'⟩ := hpre i
    have hMx : bridgeMaximum a ≤ x j := by
      rw [← hg]
      exact (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)).trans_eq a.property
    have hres : (x j : ℝ) - (bridgeMaximum a : ℝ) ≤ T := by
      rw [← Nat.cast_sub hMx]
      exact_mod_cast hT
    have hm : |(bridgeMaximum a : ℝ) - s j| ≤ T + |μ| * ((m : ℝ) + 1) + 1 := by
      have hh := hex j
      change s j - 1 = (x j : ℝ) - c at hh
      have H : (bridgeMaximum a : ℝ) - s j = -((x j : ℝ) - bridgeMaximum a) + c - 1 := by linarith
      rw [H]
      refine (abs_sub _ _).trans (add_le_add ?_ (by norm_num))
      refine (abs_add_le _ _).trans ?_
      have hc : |c| = |μ| * ((m : ℝ) + 1) := by
        dsimp only [c]
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)]
      rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hMx)), hc]
      linarith only [hres]
    have hi' : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hi
    have hmul : |μ * (i : ℝ)| ≤ |μ| * ((m : ℝ) + 1) := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ i from Nat.cast_nonneg i)]
      exact mul_le_mul_of_nonneg_left hi' (abs_nonneg _)
    have hraw : |(if g.val < i then (bridgeMaximum a : ℝ) else 0) + E -
        ((if g.val < i then 1 else 0) * s j + μ * i)| ≤ D := by
      have hh : |(if g.val < i then (bridgeMaximum a : ℝ) else 0) -
          (if g.val < i then 1 else 0) * s j| ≤ T + |μ| * ((m : ℝ) + 1) + 1 := by
        split_ifs <;> simp only [one_mul, zero_mul, sub_self, abs_zero]
        · exact hm
        · positivity
      have heq : (if g.val < i then (bridgeMaximum a : ℝ) else 0) + E -
          ((if g.val < i then 1 else 0) * s j + μ * i) =
          ((if g.val < i then (bridgeMaximum a : ℝ) else 0) -
          (if g.val < i then 1 else 0) * s j) + E - μ * i := by ring
      rw [heq]
      let Z : ℝ := (if g.val < i then (bridgeMaximum a : ℝ) else 0) -
        (if g.val < i then 1 else 0) * s j
      change |Z + E - μ * i| ≤ D
      calc
        _ ≤ |Z + E| + |μ * (i : ℝ)| := abs_sub _ _
        _ ≤ (|Z| + |E|) + |μ * (i : ℝ)| := add_le_add (abs_add_le Z E) le_rfl
        _ ≤ _ := by
          rw [abs_of_nonneg hE0]
          dsimp only [D]
          linarith only [hh, hmul, hE]
    rw [hpre', show (if g.val < i then (1 : ℝ) else 0) + μ * i / s j =
        ((if g.val < i then 1 else 0) * s j + μ * i) / s j by
          rw [add_div, mul_div_cancel_right₀ _ hsj.ne'], ← sub_div, abs_div, abs_of_pos hsj]
    exact (div_le_div_of_nonneg_right hraw hsj.le).trans hj.le
  · intro η hη
    apply htail
    intro T
    let D := (T : ℝ) + 1
    have htop : Tendsto (fun j => (x j : ℝ) - D) atTop atTop :=
      tendsto_atTop_add_const_right _ (-D) hxR
    have hpow : Tendsto (fun j => ((x j : ℝ) - D) ^ 2) atTop atTop := by
      simpa only [pow_two] using htop.atTop_mul_atTop₀ htop
    have ht := (tendsto_const_nhds (x := (T : ℝ) ^ 2)).div_atTop hpow
    filter_upwards [ht.eventually (gt_mem_nhds hη), htop.eventually_gt_atTop 0] with j hj hj'
    intro a ha
    change T < x j - bridgeMaximum a
    by_contra! hT
    obtain ⟨g, hg, _, hsq, hres⟩ := fixed_length_good_bounds a hT
    let M : ℝ := bridgeMaximum a
    have hMx : bridgeMaximum a ≤ x j := by
      rw [← hg]
      exact (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)).trans_eq a.property
    have hres' : (x j : ℝ) - M ≤ T := by
      dsimp only [M]
      rw [← Nat.cast_sub hMx]
      exact_mod_cast hT
    have hlow : (x j : ℝ) - D ≤ M := by dsimp [D]; linarith
    have hj0 : 0 < (x j : ℝ) - D := hj'
    have hQ : 0 < bridgeSquares a := (sq_pos_of_pos (hj0.trans_le hlow)).trans_le hsq
    have hratio : |M ^ 2 / positiveRowScale (bridgeSquares a) - 1| =
        (bridgeSquares a - M ^ 2) / bridgeSquares a := by
      rw [positiveRowScale, ite_eq_left hQ]
      conv_lhs => congr; rw [← div_self hQ.ne', ← sub_div]
      rw [abs_div, ← neg_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hsq), abs_of_pos hQ]
    have hlu : ((x j : ℝ) - D) ^ 2 ≤ bridgeSquares a :=
      (pow_le_pow_left₀ hj0.le hlow 2).trans hsq
    have hlt : |M ^ 2 / positiveRowScale (bridgeSquares a) - 1| ≤
        (T : ℝ) ^ 2 / ((x j : ℝ) - D) ^ 2 := by
      rw [hratio]
      exact (div_le_div_of_nonneg_right hres hQ.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hj0) hlu)
    exact (show η < |M ^ 2 / positiveRowScale (bridgeSquares a) - 1| from ha).not_ge
      (hlt.trans hj.le)
  · intro η hη
    apply htail
    intro T
    let D := (T : ℝ) + |c|
    have ht := (tendsto_const_nhds (x := D)).div_atTop he
    filter_upwards [ht.eventually (gt_mem_nhds hη), he.eventually_gt_atTop 0] with j hj hje
    intro a ha
    change T < x j - bridgeMaximum a
    by_contra! hT
    obtain ⟨g, hg, _, _, _⟩ := fixed_length_good_bounds a hT
    have hMx : bridgeMaximum a ≤ x j := by
      rw [← hg]
      exact (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)).trans_eq a.property
    have hres : (x j : ℝ) - (bridgeMaximum a : ℝ) ≤ T := by
      rw [← Nat.cast_sub hMx]
      exact_mod_cast hT
    have hbound : |(bridgeMaximum a : ℝ) - (s j - 1)| ≤ D := by
      have heq : (bridgeMaximum a : ℝ) - (s j - 1) =
          -((x j : ℝ) - bridgeMaximum a) + c := by rw [hex]; dsimp only [c]; ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hMx))]
      dsimp only [D]
      linarith only [hres]

    change η < |(bridgeMaximum a : ℝ) / positiveRowScale (s j - 1) - 1| at ha
    rw [positiveRowScale, ite_eq_left hje] at ha
    have heq : (bridgeMaximum a : ℝ) / (s j - 1) - 1 = ((bridgeMaximum a : ℝ) - (s j - 1)) / (s j - 1) := by
      rw [sub_div, div_self hje.ne']
    rw [heq, abs_div, abs_of_pos hje] at ha
    exact ha.not_ge ((div_le_div_of_nonneg_right hbound hje.le).trans hj.le)

end BiconditionedTreesMaps.LukaPositive

namespace BiconditionedTreesMaps.LukaPositive

open BGW.Probability.WeightedBridge BGW.Probability.BridgeConvergence Filter Set

/-- The fixed-length result stated on rows whose lengths are given by a sequence. -/
theorem fixed_length_condensation_along {w : ℕ → ℝ≥0} {ρ : ℝ≥0} (bd : BoundaryStep w ρ)
    {β : ℝ} (ht : CondensationTail w ρ β) {m : ℕ} {N x : ℕ → ℕ} (hN : ∀ j, N j = m + 1)
    {s : ℕ → ℝ} {μ : ℝ} (hs : Tendsto s atTop atTop)
    (hex : ∀ j, s j - 1 = (x j : ℝ) - μ * N j)
    (h : ∀ j, 0 < normalizer w (N j) (x j)) :
    let p (j : ℕ) := law w (N j) (x j) (h j)
    (∀ η > 0, Tendsto (fun j => (p j).toOuterMeasure {a | ¬ NonleafPrefixBound a μ (s j) η})
      atTop (𝓝 0)) ∧
    RowConvergesInProbability p
      (fun _ a => (bridgeMaximum a : ℝ) ^ 2 / positiveRowScale (bridgeSquares a)) 1 ∧
    RowConvergesInProbability p
      (fun j a => (bridgeMaximum a : ℝ) / positiveRowScale (s j - 1)) 1 := by
  have he : N = fun _ => m + 1 := funext hN
  subst N
  exact fixed_length_condensation bd ht hs (by simpa only [Nat.cast_add, Nat.cast_one] using hex) h

end BiconditionedTreesMaps.LukaPositive
