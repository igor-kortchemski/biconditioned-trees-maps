module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryCompressedExpansion

/-! Applying length-indexed limits to sequences of compatible bridge rows. -/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace BiconditionedTreesMaps.LukaBoundary

/-- A limit for every length-indexed array extends to any compatible sequence
of rows whose lengths diverge. The baseline supplies the lengths skipped by a
strictly increasing subsequence. -/
theorem tendsto_along_rows {X Y : Type*} {lx : Filter X} {ly : Filter Y}
    (A : ℕ → ℕ → Prop) (param : ℕ → ℕ → X) (law : ℕ → ℕ → Y)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk : ∀ j, A (n j) (k j))
    (hparam : Tendsto (fun j => param (n j) (k j)) atTop lx)
    (baseline : ℕ → ℕ) (hbase : ∀ m, A m (baseline m))
    (hbaseLim : Tendsto (fun m => param m (baseline m)) atTop lx)
    (hall : ∀ x : ℕ → ℕ, (∀ m, A m (x m)) →
      Tendsto (fun m => param m (x m)) atTop lx →
      Tendsto (fun m => law m (x m)) atTop ly) :
    Tendsto (fun j => law (n j) (k j)) atTop ly := by
  classical
  refine tendsto_def.mpr fun U hU => ?_
  by_contra hb
  change ¬ (∀ᶠ j in atTop, law (n j) (k j) ∈ U) at hb
  obtain ⟨j, hj, hjU⟩ := exists_seq_forall_of_frequently
    (by simpa only [Filter.Frequently, not_not] using hb :
      ∃ᶠ i in atTop, law (n i) (k i) ∉ U)
  obtain ⟨φ, hφ, hφn⟩ := strictMono_subseq_of_tendsto_atTop (hn.comp hj)
  let r := j ∘ φ
  let m := n ∘ r
  let J := Function.invFun m
  have hm : StrictMono m := hφn
  have hJ : Function.LeftInverse J m := Function.leftInverse_invFun hm.injective
  have hr : Tendsto r atTop atTop := hj.comp hφ.tendsto_atTop
  have hmr : Tendsto m atTop atTop := hn.comp hr
  let x (i : ℕ) := if i ∈ range m then k (r (J i)) else baseline i
  have hx_m (i : ℕ) : x (m i) = k (r i) := by
    have hh := hJ i
    simp [x, hh]
  have hx (i : ℕ) : A i (x i) := by
    by_cases hi : i ∈ range m
    · obtain ⟨j, rfl⟩ := hi
      rw [hx_m]
      exact hk (r j)
    · rw [show x i = baseline i from ite_eq_right (fun h => (hi h).elim)]
      exact hbase i
  have hxLim : Tendsto (fun i => param i (x i)) atTop lx := by
    refine tendsto_def.mpr fun V hV => ?_
    obtain ⟨a, ha⟩ := eventually_atTop.mp (((hparam.comp hr).eventually hV) :
      ∀ᶠ j in atTop, param (n (r j)) (k (r j)) ∈ V)
    filter_upwards [eventually_ge_atTop (m a), hbaseLim.eventually hV] with i hi hbV
    change param i (x i) ∈ V
    by_cases hiR : i ∈ range m
    · obtain ⟨b, rfl⟩ := hiR
      rw [hx_m]
      exact ha b (hm.le_iff_le.mp hi)
    · rw [show x i = baseline i from ite_eq_right (fun h => (hiR h).elim)]
      exact hbV
  have h := (hall x hx hxLim).comp hmr
  have he : ∀ᶠ i in atTop, law (m i) (x (m i)) ∈ U := h.eventually hU
  obtain ⟨i, hi⟩ := he.exists
  rw [hx_m] at hi
  exact hjU (φ i) hi

end BiconditionedTreesMaps.LukaBoundary
