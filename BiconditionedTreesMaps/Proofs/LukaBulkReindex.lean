module

public import BiconditionedTreesMaps.Proofs.BulkBridge
public import BiconditionedTreesMaps.Proofs.LukaSmallRows

/-! Transfer of the bulk bridge limit to arbitrary diverging row lengths. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

open BulkLLT

/-- Fill omitted lengths with one fixed compatible sequence of the same bulk rate. -/
theorem exists_bulkExtension {w : ℕ → ℝ≥0} {z : ℕ → ℕ} (hz : CompatibleBridges w z)
    {γ : ℝ} (hzrate : Tendsto (endpointRate z) atTop (𝓝 γ))
    {m x : ℕ → ℕ} (hm : StrictMono m)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop (𝓝 γ))
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    ∃ y : ℕ → ℕ, CompatibleBridges w y ∧ Tendsto (endpointRate y) atTop (𝓝 γ) ∧
      ∀ n, y (m n) = x n := by
  classical
  let i := Function.invFun m
  let y (j : ℕ) := if j ∈ Set.range m then x (i j) else z j
  have hi (j : ℕ) (hj : j ∈ Set.range m) : m (i j) = j := Function.invFun_eq hj
  have hmatch (n : ℕ) : y (m n) = x n := by
    simp [y, i, Function.leftInverse_invFun hm.injective n]
  have hfin (N : ℕ) : ∀ᶠ j in atTop, j ∈ Set.range m → N ≤ i j := by
    filter_upwards [eventually_ge_atTop (m N)] with j hj hmem
    exact hm.le_iff_le.mp (by simpa only [hi j hmem] using hj)
  refine ⟨y, ?_, ?_, hmatch⟩
  · intro j
    by_cases hj : j ∈ Set.range m
    · simpa only [y, ite_eq_left hj, hi j hj] using h (i j)
    · simpa only [y, ite_eq_right hj] using hz j
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hrate ε hε)
    obtain ⟨C, hC⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hzrate ε hε)
    filter_upwards [hfin A, eventually_ge_atTop C] with j hj hCj
    by_cases hmem : j ∈ Set.range m
    · simpa only [endpointRate, y, ite_eq_left hmem, hi j hmem] using hA _ (hj hmem)
    · simpa only [endpointRate, y, ite_eq_right hmem] using hC _ hCj

/-- Transfer any bulk-row limit to arbitrary lengths tending to infinity. -/
theorem tendsto_bulk_reindex {w : ℕ → ℝ≥0} {z : ℕ → ℕ} (hz : CompatibleBridges w z)
    {γ : ℝ} (hzrate : Tendsto (endpointRate z) atTop (𝓝 γ))
    {Y : Type*} [TopologicalSpace Y]
    (F : ∀ m x, 0 < WeightedBridge.normalizer w m x → Y) (L : Y)
    (hlim : ∀ y (hy : CompatibleBridges w y), Tendsto (endpointRate y) atTop (𝓝 γ) →
      Tendsto (fun n => F n (y n) (hy n)) atTop (𝓝 L))
    (m x : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop (𝓝 γ))
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    Tendsto (fun n => F (m n) (x n) (h n)) atTop (𝓝 L) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hstrict⟩ := strictMono_subseq_of_tendsto_atTop (hm.comp hns)
  have hh := hns.comp hms.tendsto_atTop
  obtain ⟨y, hy, hyrate, hmatch⟩ := exists_bulkExtension
    (m := m ∘ ns ∘ ms) (x := x ∘ ns ∘ ms) hz hzrate hstrict (hrate.comp hh)
    (fun n => h (ns (ms n)))
  refine ⟨ms, (hlim y hy hyrate).comp (hm.comp hh) |>.congr ?_⟩
  intro n
  change F (m (ns (ms n))) (y (m (ns (ms n)))) (hy _) =
    F (m (ns (ms n))) (x (ns (ms n))) (h _)
  have congrEnd (j a b : ℕ) (ha : 0 < WeightedBridge.normalizer w j a)
      (hb : 0 < WeightedBridge.normalizer w j b) (e : a = b) : F j a ha = F j b hb := by
    subst b
    rfl
  exact congrEnd _ _ _ _ _ (hmatch n)

/-- Uniqueness of an interior tilt with a prescribed mean. -/
theorem eq_of_tiltMean_eq {w : ℕ → ℝ≥0} (hs : WeightSpanOne w) {b b' γ : ℝ}
    (hb : InteriorTilt w b) (hb' : InteriorTilt w b')
    (hbm : tiltMean w b = γ) (hbm' : tiltMean w b' = γ) : b' = b := by
  rcases lt_trichotomy b' b with hlt | heq | hgt
  · have hm := tiltMean_strictMono hs hb'.1 hb.1 hlt hb.2
    rw [hbm', hbm] at hm
    exact (lt_irrefl γ hm).elim
  · exact heq
  · have hm := tiltMean_strictMono hs hb.1 hb'.1 hgt hb'.2
    rw [hbm, hbm'] at hm
    exact (lt_irrefl γ hm).elim

/-- Path law at an explicitly indexed weighted row. -/
noncomputable def bulkPathAt (w : ℕ → ℝ≥0) (b : ℝ) (m x : ℕ)
    (h : 0 < WeightedBridge.normalizer w m x) :=
  weightedMovingBridgeLaw w (fun _ => x)
    (fun j => positiveRowScale (Real.sqrt ((j : ℝ) * tiltedVariance w b))) m h

/-- Square-error probability at an explicitly indexed weighted row. -/
noncomputable def bulkSquareErrorAt (w : ℕ → ℝ≥0) (b : ℝ) (δ : ℝ) (m x : ℕ)
    (h : 0 < WeightedBridge.normalizer w m x) : ℝ≥0∞ :=
  (WeightedBridge.law w m x h).toOuterMeasure {a | δ <
    |bridgeSquares a / positiveRowScale ((m : ℝ) * tiltedVariance w b) -
      (1 + tiltMean w b ^ 2 / tiltedVariance w b)|}

/-- Theorem 3.2 (i) and Proposition A.1 along arbitrary diverging lengths. -/
theorem bulkLimits_reindex (w : ℕ → ℝ≥0) (z : ℕ → ℕ) (hz : CompatibleBridges w z)
    (γ b : ℝ) (hspan : WeightSpanOne w) (hb : InteriorTilt w b) (hbm : tiltMean w b = γ)
    (hlower : (leastPositiveDegree w : ℝ) < γ)
    (hupper : ENNReal.ofReal γ < upperTiltMean w)
    (hzrate : Tendsto (endpointRate z) atTop (𝓝 γ))
    (m x : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop (𝓝 γ))
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    (∀ᶠ n in atTop, 0 < (m n : ℝ) * tiltedVariance w b) ∧
      Tendsto (fun n => bulkPathAt w b (m n) (x n) (h n)) atTop (𝓝 (BrownianD.bridgeD 1)) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun n => bulkSquareErrorAt w b δ (m n) (x n) (h n))
        atTop (𝓝 0) := by
  have hV : 0 < tiltedVariance w b := by
    obtain ⟨b', hb', hbm', hp, _⟩ := theorem_3_2_i_proof w z γ hz hspan hlower hupper hzrate
    have hbb := eq_of_tiltMean_eq hspan hb hb' hbm hbm'
    subst b'
    obtain ⟨n, hn⟩ := hp.1.exists
    have hprod : 0 < (n : ℝ) * tiltedVariance w b := Real.sqrt_pos.mp hn
    have hnR : (0 : ℝ) < n := by
      by_contra! hzero
      have hn0 : (n : ℝ) = 0 := le_antisymm hzero (Nat.cast_nonneg _)
      rw [hn0, zero_mul] at hprod
      exact hprod.false
    exact (mul_pos_iff_of_pos_left hnR).mp hprod
  have hpos : ∀ᶠ n in atTop, 0 < (m n : ℝ) * tiltedVariance w b := by
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    exact mul_pos (by exact_mod_cast hn) hV
  refine ⟨hpos, ?_, ?_⟩
  · apply tendsto_bulk_reindex hz hzrate (bulkPathAt w b) _ _ m x hm hrate h
    intro y hy hyrate
    obtain ⟨b', hb', hbm', hp, _⟩ := theorem_3_2_i_proof w y γ hy hspan hlower hupper hyrate
    have hbb := eq_of_tiltMean_eq hspan hb hb' hbm hbm'
    subst b'
    exact hp.2
  · intro δ hδ
    apply tendsto_bulk_reindex hz hzrate (bulkSquareErrorAt w b δ) _ _ m x hm hrate h
    intro y hy hyrate
    obtain ⟨b', hb', hbm', _, hs⟩ := theorem_3_2_i_proof w y γ hy hspan hlower hupper hyrate
    have hbb := eq_of_tiltMean_eq hspan hb hb' hbm hbm'
    subst b'
    exact hs.2 δ hδ

end BiconditionedTreesMaps.LukaBulk
