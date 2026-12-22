module

public import BiconditionedTreesMaps.Proofs.MapsTransferData
import Mathlib.Data.Nat.Sqrt

/-! Small endpoint degree limits along compatible size sequences. -/

public section

set_option autoImplicit false

open BGW BGW.PlaneTree Filter
open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps.MapsTransfer

private def binarySpine : ℕ → PlaneTree
  | 0 => leaf
  | k + 1 => node [binarySpine k, leaf]

private def unaryStem (t : PlaneTree) : ℕ → PlaneTree
  | 0 => t
  | r + 1 => node [unaryStem t r]

private theorem binarySpine_degrees (k : ℕ) :
    (binarySpine k).degrees = List.replicate k 2 ++ List.replicate (k + 1) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [binarySpine, ih, show leaf.degrees = [0] from rfl, List.replicate_succ,
      ← List.replicate_succ']

private theorem unaryStem_degrees (t : PlaneTree) (r : ℕ) :
    (unaryStem t r).degrees = List.replicate r 1 ++ t.degrees := by
  induction r with
  | zero => rfl
  | succ r ih => simp [unaryStem, ih, List.replicate_succ]

private theorem excursionTotal_pos_binary {θ : ℕ → ℝ≥0}
    (h0 : 0 < θ 0) (h1 : 0 < θ 1) (h2 : 0 < θ 2) {j k : ℕ} (hk : 2 * k ≤ j) :
    0 < lukaExcursionTotal θ (j + 1) (k + 1) := by
  let t := unaryStem (binarySpine k) (j - 2 * k)
  have ht := unaryStem_degrees (binarySpine k) (j - 2 * k)
  rw [binarySpine_degrees] at ht
  change t.degrees = _ at ht
  have hsize : t.size = j + 1 := by
    rw [← length_degrees, ht]
    simp
    omega
  have hcount : t.treeACount {0} = k + 1 := by
    simp [treeACount, ht, List.countP_replicate]
  let a := lukaTreeEquiv (j + 1) (k + 1) ⟨t, hsize, hcount⟩
  apply Finset.sum_pos' (fun _ _ => zero_le) ⟨a, Finset.mem_univ _, ?_⟩
  change 0 < lukaWordWeight θ t.increments
  rw [WalksTrees.lukaWordWeight_increments, ht]
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
  positivity

private theorem small_filler_ratio :
    Tendsto (fun j : ℕ => (((j.sqrt / 2 + 1 : ℕ) : ℝ)) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop (N ^ 2)).mono fun _ hj => Nat.le_sqrt'.2 hj
  have hInv : Tendsto (fun j : ℕ => (j.sqrt : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsqrt)
  have hUpper := hInv.const_mul (2 : ℝ)
  rw [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun j => by positivity) ?_
  filter_upwards [hsqrt.eventually_ge_atTop 1] with j hj
  have hp : (0 : ℝ) < j.sqrt := by exact_mod_cast (show 0 < j.sqrt by omega)
  have hle : ((j.sqrt / 2 + 1 : ℕ) : ℝ) ≤ 2 * (j.sqrt : ℝ) := by
    exact_mod_cast (show j.sqrt / 2 + 1 ≤ 2 * j.sqrt by omega)
  have hsq : (j.sqrt : ℝ) * (j.sqrt : ℝ) ≤ j := by exact_mod_cast Nat.sqrt_le j
  change _ ≤ 2 * (j.sqrt : ℝ)⁻¹
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hp]
  nlinarith [mul_le_mul_of_nonneg_right hle hp.le]

private theorem small_size_extension (q : ℕ → ℝ≥0) (hq₁ : 0 < q 1) (hq₂ : 0 < q 2)
    {m K : ℕ → ℕ} (hm : StrictMono m) (hactual : ∀ j, 1 ≤ K j ∧ K j ≤ m j + 1 ∧ 0 < lukaExcursionTotal (mapMobileTheta q) (m j + 1) (K j))
    (hK : Tendsto K atTop atTop)
    (hr : Tendsto (fun j => (K j : ℝ) / ((m j : ℝ) + 1)) atTop (𝓝 0)) :
    ∃ L, CompatibleLukaRows (mapMobileTheta q) L ∧ Tendsto L atTop atTop ∧
      Tendsto (fun j => (L j : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) ∧ ∀ j, L (m j) = K j := by
  classical
  have h₀ : 0 < mapMobileTheta q 0 := by simp [mapMobileTheta]
  have h₁ := mobileTheta_pos_of_pos (by decide : 0 < (1 : ℕ)) hq₁
  have h₂ := mobileTheta_pos_of_pos (by decide : 0 < (2 : ℕ)) hq₂
  let i := Function.invFun m
  let L (j : ℕ) := if j ∈ Set.range m then K (i j) else j.sqrt / 2 + 1
  have hi {j : ℕ} (hj : j ∈ Set.range m) : m (i j) = j := Function.invFun_eq hj
  have hfin (N : ℕ) : ∀ᶠ j in atTop, j ∈ Set.range m → N ≤ i j := by
    filter_upwards [eventually_ge_atTop (m N)] with j hj hmem
    exact hm.le_iff_le.mp (by simpa only [hi hmem] using hj)
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop (N ^ 2)).mono fun _ hj => Nat.le_sqrt'.2 hj
  have hfiller : Tendsto (fun j : ℕ => j.sqrt / 2 + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [hsqrt.eventually_ge_atTop (2 * N)] with j hj
    omega
  refine ⟨L, ?_, ?_, ?_, fun j => by simp [L, i, Function.leftInverse_invFun hm.injective j]⟩
  · intro j
    by_cases hj : j ∈ Set.range m
    · simpa only [L, ite_eq_left hj, hi hj] using hactual (i j)
    · dsimp only [L]
      rw [ite_eq_right hj]
      have hle := Nat.sqrt_le_self j
      exact ⟨by omega, by omega, excursionTotal_pos_binary h₀ h₁ h₂ (by omega)⟩
  · apply tendsto_atTop.2
    intro N
    obtain ⟨A, hA⟩ := eventually_atTop.mp (hK.eventually_ge_atTop N)
    filter_upwards [hfin A, hfiller.eventually_ge_atTop N] with j hj hf
    by_cases hmem : j ∈ Set.range m
    · simpa only [L, ite_eq_left hmem] using hA _ (hj hmem)
    · simpa only [L, ite_eq_right hmem] using hf
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨A, hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.1 hr ε hε)
    filter_upwards [hfin A, Metric.tendsto_nhds.1 small_filler_ratio ε hε] with j hj hf
    by_cases hmem : j ∈ Set.range m
    · simpa only [L, ite_eq_left hmem, hi hmem] using hA _ (hj hmem)
    · simpa only [L, ite_eq_right hmem] using hf

private theorem small_reindex (q : ℕ → ℝ≥0) (hq₁ : 0 < q 1) (hq₂ : 0 < q 2)
    {Y : Type} {l : Filter Y}
    (F : ∀ j k, 0 < lukaExcursionTotal (mapMobileTheta q) (j + 1) k → Y)
    (hlim : ∀ L (hL : CompatibleLukaRows (mapMobileTheta q) L), Tendsto L atTop atTop →
      Tendsto (fun j => (L j : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) →
      Tendsto (fun j => F j (L j) (hL j).2.2) atTop l)
    (m K : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hK : Tendsto K atTop atTop)
    (hr : Tendsto (fun j => (K j : ℝ) / ((m j : ℝ) + 1)) atTop (𝓝 0))
    (h : ∀ j, 1 ≤ K j ∧ K j ≤ m j + 1 ∧ 0 < lukaExcursionTotal (mapMobileTheta q) (m j + 1) (K j)) :
    Tendsto (fun j => F (m j) (K j) (h j).2.2) atTop l := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v, hv, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hm.comp hu)
  have huv := hu.comp hv.tendsto_atTop
  obtain ⟨L, hL, hLinf, hLrate, hmatch⟩ := small_size_extension q hq₁ hq₂
    (m := fun j => m (u (v j))) (K := fun j => K (u (v j)))
    hmono (fun j => h (u (v j))) (hK.comp huv) (hr.comp huv)
  refine ⟨v, ((hlim L hL hLinf hLrate).comp (hm.comp huv)).congr fun j => ?_⟩
  have he (N k k' : ℕ) (hk : k = k')
      (h₁ : 0 < lukaExcursionTotal (mapMobileTheta q) (N + 1) k)
      (h₂ : 0 < lukaExcursionTotal (mapMobileTheta q) (N + 1) k') :
      F N k h₁ = F N k' h₂ := by subst k'; rfl
  exact he _ _ _ (hmatch j) _ _

/-- The Brownian small-endpoint estimates hold along any compatible, diverging sizes. -/
theorem smallEndpoint_brownianData_sizes (q : ℕ → ℝ≥0) (m K : ℕ → ℕ)
    (h : CompatibleLukaSizes (mapMobileTheta q) (fun j => m j + 1) K)
    (hρ : 0 < mapRadius q) (hq₁ : 0 < q 1) (hq₂ : 0 < q 2)
    (hm : Tendsto m atTop atTop) (hK : Tendsto K atTop atTop)
    (hr : Tendsto (fun j => (K j : ℝ) / ((m j : ℝ) + 1)) atTop (𝓝 0)) :
    BrownianData (fun j => lukaExcursionLaw (mapMobileTheta q) (m j + 1) (K j) (h j).2.2)
      (fun _ x => wordProfile x.val.val.val) (fun j => 2 * (K j : ℝ)) := by
  have hw : Tendsto (fun j => 2 * (K j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hK).const_mul_atTop (by norm_num)
  refine ⟨hw, ?_, ?_⟩
  · intro δ hδ
    exact small_reindex q hq₁ hq₂ (fun j k hk =>
      (lukaExcursionLaw (mapMobileTheta q) (j + 1) k hk).toOuterMeasure
        {x | δ < |profileMoment (wordProfile x.val.val.val) / (2 * (k : ℝ)) - 1|})
      (fun L hL hLi hLr => (smallEndpoint_brownianData q L hL hρ hq₁ hq₂ hLi hLr).moment δ hδ)
      m K hm hK hr h
  · intro δ hδ
    exact small_reindex q hq₁ hq₂ (fun j k hk =>
      (lukaExcursionLaw (mapMobileTheta q) (j + 1) k hk).toOuterMeasure
        {x | δ < |((wordProfile x.val.val.val).sup : ℝ) /
          Real.sqrt (profileMoment (wordProfile x.val.val.val)) - 0|})
      (fun L hL hLi hLr => (smallEndpoint_brownianData q L hL hρ hq₁ hq₂ hLi hLr).maximum δ hδ)
      m K hm hK hr h

end BiconditionedTreesMaps.MapsTransfer
