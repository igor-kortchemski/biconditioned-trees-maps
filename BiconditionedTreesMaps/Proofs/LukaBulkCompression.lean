module

public import BiconditionedTreesMaps.Proofs.LukaBulkReindex
public import BiconditionedTreesMaps.Proofs.LukaBulkBase

/-! Affine compression of weighted bridges on a support lattice. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaBulk

/-- A span-one compression of weights supported on `i+hℕ`. -/
structure LatticeCompression (w : ℕ → ℝ≥0) where
  i : ℕ
  h : ℕ
  u : ℕ → ℝ≥0
  hi : leastPositiveDegree w = i
  hh : 0 < h
  hu : u = fun j => w (i + h * j)
  hform : ∀ k, 0 < w k → ∃ j, k = i + h * j
  hspan : WeightSpanOne u

namespace LatticeCompression

variable {w : ℕ → ℝ≥0} (c : LatticeCompression w)

/-- Expansion of a compressed bridge to the affine support lattice. -/
def expandBridge {N y : ℕ} (a : WeightedBridge.Bridge N y) :
    WeightedBridge.Bridge N (N * c.i + c.h * y) :=
  ⟨fun j => c.i + c.h * a.val j, by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, a.property]
    simp⟩

@[simp] theorem expandBridge_val {N y : ℕ} (a : WeightedBridge.Bridge N y) (j : Fin N) :
    (c.expandBridge a).val j = c.i + c.h * a.val j := rfl

@[simp] theorem weight_expandBridge {N y : ℕ} (a : WeightedBridge.Bridge N y) :
    WeightedBridge.weight w (c.expandBridge a) = WeightedBridge.weight c.u a := by
  simp [WeightedBridge.weight, c.hu]

/-- Positively weighted bridges, the support of the normalized finite law. -/
abbrev PosBridge (w : ℕ → ℝ≥0) (N x : ℕ) :=
  {a : WeightedBridge.Bridge N x // WeightedBridge.weight w a ≠ 0}

/-- Expansion as an equivalence of positively weighted bridges. -/
noncomputable def expandPos {N y : ℕ} :
    PosBridge c.u N y ≃ PosBridge w N (N * c.i + c.h * y) := by
  let expand (a : PosBridge c.u N y) : PosBridge w N (N * c.i + c.h * y) :=
    ⟨c.expandBridge a.1, by rw [c.weight_expandBridge]; exact a.2⟩
  let compress (p : PosBridge w N (N * c.i + c.h * y)) : PosBridge c.u N y := by
    have hform (j : Fin N) : ∃ a : ℕ, p.1.val j = c.i + c.h * a := by
      apply c.hform
      exact pos_iff_ne_zero.mpr ((Finset.prod_ne_zero_iff.mp p.2) j (Finset.mem_univ j))
    have hval (j : Fin N) : p.1.val j = c.i + c.h * ((p.1.val j - c.i) / c.h) := by
      obtain ⟨a, ha⟩ := hform j
      have hle : c.i ≤ p.1.val j := by omega
      rw [ha, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ c.hh]
    let q : WeightedBridge.Bridge N y := by
      refine ⟨fun j => (p.1.val j - c.i) / c.h, ?_⟩
      have hp_sum : ∑ j, p.1.val j = N * c.i + c.h * y := p.1.property
      have hs : N * c.i + c.h * (∑ j, (p.1.val j - c.i) / c.h) =
          N * c.i + c.h * y := by
        calc
          _ = ∑ j, (c.i + c.h * ((p.1.val j - c.i) / c.h)) := by
            rw [Finset.mul_sum, Finset.sum_add_distrib]
            simp
          _ = ∑ j, p.1.val j := by
            apply Finset.sum_congr rfl
            intro j _
            exact (hval j).symm
          _ = _ := hp_sum
      exact Nat.mul_left_cancel c.hh (Nat.add_left_cancel hs)
    exact ⟨q, by
      have he : c.expandBridge q = p.1 := by
        apply Subtype.ext
        funext j
        exact (hval j).symm
      rw [← c.weight_expandBridge, he]
      exact p.2⟩
  refine ⟨expand, compress, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    funext j
    simp [expand, compress]
    exact Nat.mul_div_cancel_left _ c.hh
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    funext j
    obtain ⟨a, ha⟩ := c.hform (p.1.val j)
      (pos_iff_ne_zero.mpr ((Finset.prod_ne_zero_iff.mp p.2) j (Finset.mem_univ j)))
    change c.i + c.h * ((p.1.val j - c.i) / c.h) = p.1.val j
    rw [ha, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ c.hh]

@[simp] theorem expandPos_apply_val {N y : ℕ} (a : PosBridge c.u N y) :
    (c.expandPos a).1 = c.expandBridge a.1 := rfl

/-- The normalizer is the sum over the positively weighted support. -/
theorem normalizer_eq_sum_pos (w : ℕ → ℝ≥0) (N x : ℕ) :
    (∑ a : PosBridge w N x, WeightedBridge.weight w a.1) = WeightedBridge.normalizer w N x := by
  classical
  unfold WeightedBridge.normalizer
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (WeightedBridge.Bridge N x)))
    (p := fun a => WeightedBridge.weight w a ≠ 0) (f := WeightedBridge.weight w)
  have hzero : (∑ a ∈ Finset.univ.filter (fun a : WeightedBridge.Bridge N x =>
      ¬ WeightedBridge.weight w a ≠ 0),
      WeightedBridge.weight w a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    exact not_not.mp (Finset.mem_filter.mp ha).2
  rw [hzero, add_zero] at hsplit
  rw [← hsplit]
  exact (Finset.sum_subtype (Finset.univ.filter (fun a => WeightedBridge.weight w a ≠ 0))
    (fun a => by simp) (WeightedBridge.weight w)).symm

/-- Affine compression preserves the bridge normalizer. -/
theorem normalizer_expandBridge {N y : ℕ} :
    WeightedBridge.normalizer w N (N * c.i + c.h * y) = WeightedBridge.normalizer c.u N y := by
  rw [← normalizer_eq_sum_pos, ← normalizer_eq_sum_pos]
  have he := (c.expandPos (N := N) (y := y)).sum_comp (fun a : PosBridge w N (N * c.i + c.h * y) =>
    WeightedBridge.weight w a.1)
  exact he.symm.trans (Finset.sum_congr rfl fun a _ => by
    rw [expandPos_apply_val]
    exact c.weight_expandBridge a.1)

/-- Expansion transports the normalized bridge law. -/
theorem map_expandBridge_law {N y : ℕ}
    (hw : 0 < WeightedBridge.normalizer w N (N * c.i + c.h * y))
    (hu : 0 < WeightedBridge.normalizer c.u N y) :
    (WeightedBridge.law c.u N y hu).map c.expandBridge =
      WeightedBridge.law w N (N * c.i + c.h * y) hw := by
  classical
  apply PMF.ext
  intro p
  rw [PMF.map_apply]
  by_cases hp : WeightedBridge.weight w p = 0
  · rw [WeightedBridge.law_apply, hp, zero_div]
    symm
    have hf : (fun a : WeightedBridge.Bridge N y =>
        if p = c.expandBridge a then (WeightedBridge.law c.u N y hu) a else 0) = fun _ => 0 := by
      funext a
      by_cases he : p = c.expandBridge a
      · subst p
        rw [ite_eq_left rfl, WeightedBridge.law_apply, ← c.weight_expandBridge]
        simp [hp]
      · simp [he]
    rw [hf, tsum_zero]
    simp
  · let p' : PosBridge w N (N * c.i + c.h * y) := ⟨p, hp⟩
    let a := (c.expandPos (N := N) (y := y)).symm p'
    rw [tsum_eq_single a.1]
    · have he : p = c.expandBridge a.1 := by
        have hh := congrArg Subtype.val ((c.expandPos (N := N) (y := y)).apply_symm_apply p')
        simpa only [expandPos_apply_val] using hh.symm
      rw [← he]
      simp only [ite_true, WeightedBridge.law_apply]
      rw [← c.weight_expandBridge, c.normalizer_expandBridge]
      rw [← he]
    · intro b hb
      have hne : p ≠ c.expandBridge b := by
        intro he
        apply hb
        have hbpos : WeightedBridge.weight c.u b ≠ 0 := by
          rw [← c.weight_expandBridge, ← he]
          exact hp
        let b' : PosBridge c.u N y := ⟨b, hbpos⟩
        have hba : b' = a := by
          apply (c.expandPos).injective
          apply Subtype.ext
          rw [expandPos_apply_val, expandPos_apply_val, ← he]
          exact congrArg Subtype.val ((c.expandPos (N := N) (y := y)).apply_symm_apply p').symm
        exact congrArg Subtype.val hba
      simp [hne]

end LatticeCompression

end BiconditionedTreesMaps.LukaBulk
