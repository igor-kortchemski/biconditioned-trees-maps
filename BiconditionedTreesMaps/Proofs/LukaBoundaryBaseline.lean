module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryRows
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Data.ZMod.Basic

/-! Reachable endpoints for the length-indexed boundary bridge limit. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.WeightedBridge Filter
open scoped NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaBoundary

private theorem residue_words (w : ℕ → ℝ≥0) (a b : ℕ) (hb : 0 < b)
    (hmin : ∀ k, 0 < w k → a ≤ k) (hspan : WeightSpanOne w) :
    ∀ x : ZMod b, ∃ l : List ℕ, (∀ k ∈ l, 0 < w (a + k)) ∧ (l.sum : ZMod b) = x := by
  let S : Set (ZMod b) := {x | ∃ k : ℕ, 0 < w (a + k) ∧ (k : ZMod b) = x}
  let M := AddSubmonoid.closure S
  let H : AddSubgroup (ZMod b) :=
    { M with
      neg_mem' := by
        intro x hx
        have hzero : b • x = 0 := by simp [nsmul_eq_mul]
        have he : (b - 1) • x = -x := by
          apply eq_neg_of_add_eq_zero_left
          rw [← succ_nsmul, show b - 1 + 1 = b by omega, hzero]
        exact he ▸ M.nsmul_mem hx _ }
  let G := H.comap (Int.castAddHom (ZMod b))
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top G).mp
    G.isAddCyclic
  have hdiv : g.natAbs ∣ 1 := hspan _ a fun k hk => by
    have hs : ((k - a : ℕ) : ZMod b) ∈ M :=
      AddSubmonoid.subset_closure ⟨k - a, by rwa [Nat.add_sub_of_le (hmin k hk)], rfl⟩
    have ht : (k : ℤ) - a ∈ G := by
      change Int.castAddHom (ZMod b) ((k : ℤ) - a) ∈ M
      simpa only [Int.coe_castAddHom, Int.cast_sub, Int.cast_natCast, Nat.cast_sub (hmin k hk)]
        using hs
    rwa [← hg, ← Int.zmultiples_natAbs, Int.mem_zmultiples_iff] at ht
  have hG : G = ⊤ := by
    rw [← hg, ← Int.zmultiples_natAbs, Nat.dvd_one.mp hdiv, Nat.cast_one, Int.zmultiples_one]
  let : NeZero b := ⟨hb.ne'⟩
  have hM (x : ZMod b) : x ∈ M := by
    have hx : (x.val : ℤ) ∈ G := hG ▸ AddSubgroup.mem_top _
    change (↑(x.val : ℤ) : ZMod b) ∈ H at hx
    change (↑(x.val : ℤ) : ZMod b) ∈ M at hx
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hx
  intro x
  induction hM x using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨[k], by simpa using hk, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨l, hl, hyl⟩ := hy
    obtain ⟨r, hr, hzr⟩ := hz
    exact ⟨l ++ r, by
      intro k hk
      exact (List.mem_append.mp hk).elim (hl k) (hr k), by simp [List.sum_append, hyl, hzr]⟩

private theorem normalizer_pos_of_word {w : ℕ → ℝ≥0} (l : List ℕ)
    (hl : ∀ k ∈ l, 0 < w k) : 0 < normalizer w l.length l.sum := by
  classical
  let f (i : Fin l.length) := l[i]
  let word : Bridge l.length l.sum := ⟨f, by rw [← List.sum_ofFn]; simp [f]⟩
  apply Finset.sum_pos'
  · intro j hj
    exact zero_le
  · exact ⟨word, Finset.mem_univ _, Finset.prod_pos fun i _ =>
      hl _ (List.getElem_mem i.isLt)⟩

/-- Span one gives a whole interval of reachable endpoints between two supported slopes,
up to a fixed margin. -/
theorem exists_reachable_endpoint_interval {w : ℕ → ℝ≥0} {a b : ℕ}
    (ha : 0 < w a) (hbw : 0 < w (a + b)) (hb : 0 < b)
    (hmin : ∀ k, 0 < w k → a ≤ k) (hspan : WeightSpanOne w) :
    ∃ C : ℕ, ∀ n y : ℕ, C ≤ y → y + C ≤ b * n →
      0 < normalizer w n (a * n + y) := by
  classical
  let : NeZero b := ⟨hb.ne'⟩
  choose l hl hs using residue_words w a b hb hmin hspan
  let C := (Finset.univ : Finset (ZMod b)).sup (fun x => (l x).sum + b * (l x).length)
  refine ⟨C, fun n y hy hyn => ?_⟩
  let x : ZMod b := y
  let v := l x
  have hv : v.sum + b * v.length ≤ C := Finset.le_sup (f := fun x => (l x).sum + b * (l x).length)
    (Finset.mem_univ x)
  have hdvd : b ∣ y - v.sum := by
    have hmod := (ZMod.natCast_eq_natCast_iff v.sum y b).mp (hs x)
    exact (Nat.modEq_iff_dvd' (by omega : v.sum ≤ y)).mp hmod
  obtain ⟨q, hq⟩ := hdvd
  have hlen : v.length + q ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [Nat.mul_add, ← hq]
    omega
  let z := v ++ List.replicate q b ++ List.replicate (n - (v.length + q)) 0
  have hzlen : z.length = n := by
    simp [z]
    omega
  have hzsum : z.sum = y := by
    simp only [z, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
    rw [mul_comm q b, ← hq]
    omega
  have hword := normalizer_pos_of_word (w := w) (z.map (a + ·)) (by
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ k hk rfl
    simp only [z, List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hl x k hk
    · obtain rfl := List.eq_of_mem_replicate hk
      exact hbw
    · obtain rfl := List.eq_of_mem_replicate hk
      simpa using ha)
  have hsum (u : List ℕ) : (u.map (a + ·)).sum = a * u.length + u.sum := by
    induction u with
    | nil => simp
    | cons k u ih => simp [ih, Nat.mul_succ]; ac_rfl
  simpa only [List.length_map, hsum, hzlen, hzsum] using hword

/-- A compatible baseline at every length with prescribed limiting normalized displacement. -/
theorem exists_compatible_baseline {w : ℕ → ℝ≥0} {a b : ℕ} {m : ℝ} {r : ℕ → ℝ}
    (ha : 0 < w a) (hbw : 0 < w (a + b))
    (hmin : ∀ k, 0 < w k → a ≤ k) (hspan : WeightSpanOne w)
    (ham : (a : ℝ) < m) (hmb : m < (a : ℝ) + b)
    (hr : Tendsto r atTop atTop)
    (hsub : Tendsto (fun n => r n / (n : ℝ)) atTop (𝓝 0)) (lam : ℝ) :
    ∃ x : ℕ → ℕ, CompatibleBridges w x ∧
      Tendsto (fun n => ((x n : ℝ) - n * m) / r n) atTop (𝓝 lam) := by
  classical
  have hb : 0 < b := Nat.cast_pos.mp (by linarith : (0 : ℝ) < b)
  obtain ⟨C, hC⟩ := exists_reachable_endpoint_interval ha hbw hb hmin hspan
  let z (n : ℕ) := (n : ℝ) * (m - a) + lam * r n
  let y (n : ℕ) := ⌊z n⌋₊
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n => z n / (n : ℝ)) atTop (𝓝 (m - a)) := by
    have hh := (tendsto_const_nhds (x := m - (a : ℝ))).add (hsub.const_mul lam)
    simp only [mul_zero, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    dsimp [z]
    field_simp
  have hlow : ∀ᶠ n in atTop, (C : ℝ) ≤ z n := by
    have hh := hratio.sub ((tendsto_const_nhds (x := (C : ℝ))).div_atTop hN)
    rw [sub_zero] at hh
    filter_upwards [hh.eventually (lt_mem_nhds (sub_pos.mpr ham)), hN.eventually_gt_atTop 0]
      with n h hn
    exact (div_le_div_iff_of_pos_right hn).mp (sub_nonneg.mp h.le)
  have hhigh : ∀ᶠ n in atTop, z n + C ≤ (b : ℝ) * n := by
    have hh := hratio.add ((tendsto_const_nhds (x := (C : ℝ))).div_atTop hN)
    rw [add_zero] at hh
    have hh' : m - (a : ℝ) < b := by linarith
    filter_upwards [hh.eventually (gt_mem_nhds hh'), hN.eventually_gt_atTop 0] with n h hn
    have h' : (z n + C) / (n : ℝ) < b := by rwa [add_div]
    exact ((div_lt_iff₀ hn).mp h').le
  have hgood : ∀ᶠ n in atTop, 0 < normalizer w n (a * n + y n) := by
    filter_upwards [hlow, hhigh] with n hn hn'
    have hz : 0 ≤ z n := (Nat.cast_nonneg C).trans hn
    apply hC
    · exact (Nat.le_floor_iff hz).mpr hn
    · have hreal : (y n : ℝ) + C ≤ (b : ℝ) * n := by
        have hf : (y n : ℝ) ≤ z n := Nat.floor_le hz
        linarith
      exact_mod_cast hreal
  let x (n : ℕ) := if 0 < normalizer w n (a * n + y n) then a * n + y n else n * a
  refine ⟨x, fun n => ?_, ?_⟩
  · dsimp [x]
    split
    · assumption
    · simpa using normalizer_pos_of_word (w := w) (List.replicate n a) (by
        intro k hk
        obtain rfl := List.eq_of_mem_replicate hk
        exact ha)
  · have hsmall : Tendsto (fun n => ((y n : ℝ) - z n) / r n) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        ((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop hr) tendsto_const_nhds
      · filter_upwards [hlow, hr.eventually_gt_atTop 0] with n hn hrn
        apply div_le_div_of_nonneg_right _ hrn.le
        have hfloor := Nat.lt_floor_add_one (z n)
        change z n < (y n : ℝ) + 1 at hfloor
        linarith
      · filter_upwards [hlow, hr.eventually_gt_atTop 0] with n hn hrn
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (Nat.floor_le ((Nat.cast_nonneg C).trans hn))) hrn.le
    have hh := (tendsto_const_nhds (x := lam)).add hsmall
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hgood, hr.eventually_gt_atTop 0] with n hn hrn
    rw [show x n = a * n + y n by simp [x, hn]]
    push_cast
    dsimp [z]
    field_simp
    ring

end BiconditionedTreesMaps.LukaBoundary
