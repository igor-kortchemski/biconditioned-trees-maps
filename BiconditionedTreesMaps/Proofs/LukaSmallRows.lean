module

public import BiconditionedTreesMaps.Proofs.LukaSmallShuffle
import Mathlib.Data.Nat.Sqrt

/-! Small-endpoint bridge limits along changing row lengths. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.ContinuumTrees Filter
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaSmall

theorem normalizer_pos_of_le (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h1 : 0 < w 1)
    {n k : ℕ} (hk : k ≤ n) : 0 < WeightedBridge.normalizer w n k := by
  classical
  have hc : (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
    exact Finset.card_bij (s := Finset.univ.filter (fun i : Fin n => i.val < k))
      (t := (Finset.univ : Finset (Fin k))) (fun i hi =>
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (fun j : Fin k => j.val) h))
      (fun i _ => ⟨(⟨i.val, i.isLt.trans_le hk⟩ : Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      |>.trans (Fintype.card_fin k)
  let a : WeightedBridge.Bridge n k :=
    ⟨fun i => if i.val < k then 1 else 0, (Finset.sum_boole _ _).trans hc⟩
  apply lt_of_lt_of_le (b := WeightedBridge.weight w a)
  · apply Finset.prod_pos
    intro i _
    change 0 < w (if i.val < k then 1 else 0)
    split_ifs <;> assumption
  · exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a)

theorem weightRadius_nonnegativeLukaWeights_pos {θ : ℕ → ℝ≥0}
    (hρ : 0 < weightRadius θ) : 0 < weightRadius (nonnegativeLukaWeights θ) := by
  obtain ⟨r, hr, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs := (FormalMultilinearSeries.ofScalars ℂ (fun k => (θ k : ℂ))).summable_norm_mul_pow hrρ
  have htail := (summable_nat_add_iff (f := fun k =>
    ‖FormalMultilinearSeries.ofScalars ℂ (fun j => (θ j : ℂ)) k‖ * (r : ℝ) ^ k) 1).2 hs
  refine hr.trans_le (FormalMultilinearSeries.le_radius_of_summable _ ?_)
  refine (htail.mul_right (r : ℝ)⁻¹).congr fun k => ?_
  simp only [nonnegativeLukaWeights, FormalMultilinearSeries.ofScalars_norm, pow_succ]
  rw [← mul_assoc, mul_assoc (_ * _), mul_inv_cancel₀ hr'.ne', mul_one]

/-- Fill omitted lengths by binary-supported bridges with square-root endpoints. -/
theorem exists_smallEndpointExtension (w : ℕ → ℝ≥0) (h0 : 0 < w 0) (h1 : 0 < w 1)
    {m x : ℕ → ℕ} (hm : StrictMono m) (hx : Tendsto x atTop atTop)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop (𝓝 0))
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    ∃ y : ℕ → ℕ, CompatibleBridges w y ∧ Tendsto y atTop atTop ∧
      Tendsto (endpointRate y) atTop (𝓝 0) ∧ ∀ n, y (m n) = x n := by
  classical
  let i := Function.invFun m
  let y (j : ℕ) := if j ∈ Set.range m then x (i j) else Nat.sqrt j
  have hi (j : ℕ) (hj : j ∈ Set.range m) : m (i j) = j :=
    Function.invFun_eq hj
  have hmatch (n : ℕ) : y (m n) = x n := by
    simp [y, i, Function.leftInverse_invFun hm.injective n]
  have hfin (N : ℕ) : ∀ᶠ j in atTop, j ∈ Set.range m → N ≤ i j := by
    filter_upwards [eventually_ge_atTop (m N)] with j hj hmem
    exact hm.le_iff_le.mp (by simpa only [hi j hmem] using hj)
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop (N ^ 2)).mono fun _ hj => Nat.le_sqrt'.2 hj
  refine ⟨y, ?_, ?_, ?_, hmatch⟩
  · intro j
    by_cases hj : j ∈ Set.range m
    · simpa only [y, ite_eq_left hj, hi j hj] using h (i j)
    · simpa only [y, ite_eq_right hj] using normalizer_pos_of_le w h0 h1 (Nat.sqrt_le_self j)
  · refine tendsto_atTop.2 fun N => ?_
    obtain ⟨A, hA⟩ := eventually_atTop.1 (tendsto_atTop.1 hx N)
    filter_upwards [hfin A, tendsto_atTop.1 hsqrt N] with j hj hs
    by_cases hmem : j ∈ Set.range m
    · simpa only [y, ite_eq_left hmem] using hA _ (hj hmem)
    · simpa only [y, ite_eq_right hmem] using hs
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hrate ε hε)
    have hInv : Tendsto (fun j => ((Nat.sqrt j : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsqrt)
    filter_upwards [hfin A, Metric.tendsto_nhds.1 hInv ε hε, tendsto_atTop.1 hsqrt 1]
      with j hj hsmall hpos
    by_cases hmem : j ∈ Set.range m
    · simpa only [endpointRate, y, ite_eq_left hmem, hi j hmem] using hA _ (hj hmem)
    · simp only [endpointRate, y, ite_eq_right hmem]
      rw [ Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      apply lt_of_le_of_lt _ (by simpa [Real.dist_eq, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg j.sqrt) : (0 : ℝ) ≤ (j.sqrt : ℝ)⁻¹)]
        using hsmall)
      have hp : (0 : ℝ) < Nat.sqrt j := by exact_mod_cast hpos
      rw [← one_div, div_le_div_iff₀ (by positivity) hp]
      have hsq : (Nat.sqrt j : ℝ) * (Nat.sqrt j : ℝ) ≤ (max j 1 : ℕ) := by
        exact_mod_cast (Nat.sqrt_le j).trans (le_max_left j 1)
      simpa using hsq

/-- Transfer a small-endpoint limit to any sequence of compatible lengths tending to infinity. -/
theorem tendsto_smallEndpoint_reindex (w : ℕ → ℝ≥0)
    (h0 : 0 < w 0) (h1 : 0 < w 1) {Y : Type*} [TopologicalSpace Y]
    (F : ∀ m x, 0 < WeightedBridge.normalizer w m x → Y) (L : Y)
    (hlim : ∀ y (hy : CompatibleBridges w y), Tendsto y atTop atTop →
      Tendsto (endpointRate y) atTop (𝓝 0) → Tendsto (fun n => F n (y n) (hy n)) atTop (𝓝 L))
    (m x : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hx : Tendsto x atTop atTop)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop (𝓝 0))
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    Tendsto (fun n => F (m n) (x n) (h n)) atTop (𝓝 L) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hstrict⟩ := strictMono_subseq_of_tendsto_atTop (hm.comp hns)
  have hh := hns.comp hms.tendsto_atTop
  obtain ⟨y, hy, hyinf, hyrate, hmatch⟩ := exists_smallEndpointExtension w h0 h1
    (m := m ∘ ns ∘ ms) (x := x ∘ ns ∘ ms) hstrict (hx.comp hh) (hrate.comp hh)
    (fun n => h (ns (ms n)))
  refine ⟨ms, ((hlim y hy hyinf hyrate).comp (hm.comp hh)).congr ?_⟩
  intro n
  change F (m (ns (ms n))) (y (m (ns (ms n)))) (hy _) =
    F (m (ns (ms n))) (x (ns (ms n))) (h _)
  have congrEnd (j a b : ℕ) (ha : 0 < WeightedBridge.normalizer w j a)
      (hb : 0 < WeightedBridge.normalizer w j b) (e : a = b) : F j a ha = F j b hb := by
    subst b
    rfl
  exact congrEnd _ _ _ _ _ (hmatch n)

/-- Row laws indexed by their actual length and endpoint. -/
noncomputable def smallEndpointPathAt (w : ℕ → ℝ≥0) (m x : ℕ)
    (h : 0 < WeightedBridge.normalizer w m x) :=
  weightedMovingBridgeLaw w (fun _ => x) (fun _ => positiveRowScale (Real.sqrt x)) m h

/-- Theorem 3.2 (ii) and Proposition A.2 along arbitrary diverging row lengths. -/
theorem smallEndpointLimits_reindex (w : ℕ → ℝ≥0) (hρ : 0 < weightRadius w)
    (h0 : 0 < w 0) (h1 : 0 < w 1) (m x : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hx : Tendsto x atTop atTop)
    (hrate : Tendsto (fun n => (x n : ℝ) / (max (m n) 1 : ℕ)) atTop (𝓝 0))
    (h : ∀ n, 0 < WeightedBridge.normalizer w (m n) (x n)) :
    Tendsto (fun n => smallEndpointPathAt w (m n) (x n) (h n)) atTop (𝓝 (BrownianD.bridgeD 1)) ∧
      RowConvergesInProbability (fun n => WeightedBridge.law w (m n) (x n) (h n))
        (fun n s => bridgeSquares s / positiveRowScale (x n)) 1 := by
  constructor
  · exact tendsto_smallEndpoint_reindex w h0 h1 (smallEndpointPathAt w) _
      (fun y hy hyinf hyrate => (theorem_3_2_ii_proof w y hy hρ h0 h1 hyinf hyrate).1.2)
      m x hm hx hrate h
  · intro δ hδ
    exact tendsto_smallEndpoint_reindex w h0 h1 (fun m x h =>
      (WeightedBridge.law w m x h).toOuterMeasure
        {s | δ < |bridgeSquares s / positiveRowScale (x : ℝ) - 1|}) 0
      (fun y hy hyinf hyrate => (proposition_A_2_proof w y hy hρ h0 h1 hyinf hyrate).2 δ hδ)
      m x hm hx hrate h

end BiconditionedTreesMaps.LukaSmall
