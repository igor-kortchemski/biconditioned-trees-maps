module

public import BiconditionedTreesMaps.Proofs.LukaBulkCompression

/-! Existence of the maximal-span affine compression. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

/-- Every weight sequence with two supported atoms has a span-one affine compression. -/
noncomputable def existsLatticeCompression (w : ℕ → ℝ≥0)
    (htwo : ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧ 0 < w k₁ ∧ 0 < w k₂) : LatticeCompression w := by
  classical
  let S := {k : ℕ | w k ≠ 0}
  have hS : S.Nonempty := by
    obtain ⟨k₁, k₂, _, hk₁, _⟩ := htwo
    exact ⟨k₁, hk₁.ne'⟩
  let i := leastPositiveDegree w
  have hiS : i ∈ S := Nat.sInf_mem hS
  have hi (k : ℕ) (hk : 0 < w k) : i ≤ k := Nat.sInf_le hk.ne'
  let k₁ := htwo.choose
  let k₂ := htwo.choose_spec.choose
  have hne : k₁ ≠ k₂ := htwo.choose_spec.choose_spec.1
  have hk₁ : 0 < w k₁ := htwo.choose_spec.choose_spec.2.1
  have hk₂ : 0 < w k₂ := htwo.choose_spec.choose_spec.2.2
  have hex : ∃ k, 0 < w k ∧ k ≠ i := by
    by_cases h : k₁ = i
    · exact ⟨k₂, hk₂, by simpa [h] using hne.symm⟩
    · exact ⟨k₁, hk₁, h⟩
  let k := hex.choose
  have hk : 0 < w k := hex.choose_spec.1
  have hki : k ≠ i := hex.choose_spec.2
  have hik : i < k := lt_of_le_of_ne (hi k hk) (Ne.symm hki)
  let P : ℕ → Prop := fun d => ∀ j, 0 < w j → d ∣ j - i
  have hP1 : P 1 := by intro j _; exact one_dvd _
  have hbound (d : ℕ) (hd : P d) : d ≤ k - i := by
    have hdvd := hd k hk
    exact Nat.le_of_dvd (by omega) hdvd
  let h := Nat.findGreatest P (k - i)
  have hPh : P h := Nat.findGreatest_spec (hbound 1 hP1) hP1
  have hh : 0 < h := by
    have hh1 : 1 ≤ h := Nat.le_findGreatest (hbound 1 hP1) hP1
    omega
  let u : ℕ → ℝ≥0 := fun j => w (i + h * j)
  have hform (j : ℕ) (hj : 0 < w j) : ∃ a, j = i + h * a := by
    obtain ⟨a, ha⟩ := hPh j hj
    refine ⟨a, ?_⟩
    have hji := hi j hj
    omega
  have hu0 : 0 < u 0 := by simpa only [u, Nat.add_zero, Nat.mul_zero] using pos_iff_ne_zero.mpr hiS
  have hspan : WeightSpanOne u := by
    intro d a hd
    have hd0 := hd 0 hu0
    have hPd : P (h * d) := by
      intro j hj
      obtain ⟨b, hb⟩ := hform j hj
      have hub : 0 < u b := by simpa [u, hb] using hj
      have hdb := hd b hub
      have hda : (d : ℤ) ∣ a := by
        have hz := hd0
        simp only [Nat.cast_zero, zero_sub] at hz
        exact dvd_neg.mp hz
      have hjb : (d : ℤ) ∣ b := by
        have hs := dvd_add hdb hda
        simpa using hs
      have hnat : d ∣ b := by exact_mod_cast hjb
      obtain ⟨e, he⟩ := hnat
      refine ⟨e, ?_⟩
      rw [hb, Nat.add_sub_cancel_left, he]
      ring
    have hle : h * d ≤ h := by
      apply Nat.le_findGreatest (hbound (h * d) hPd) hPd
    by_cases hd0 : d = 0
    · obtain ⟨e, he⟩ := hPd k hk
      simp only [hd0] at he
      have hki' : k = i := by omega
      exact (hki hki').elim
    · have hdle : d ≤ 1 := by
        have hh' := hh
        nlinarith
      have hd1 : d = 1 := by omega
      rw [hd1]
  exact ⟨i, h, u, rfl, hh, rfl, hform, hspan⟩

end BiconditionedTreesMaps.LukaBulk
