module

public import BiconditionedTreesMaps.Proofs.MapsExampleStableAux
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSourceNorming

public section

set_option autoImplicit false

open BGW.Analysis.RegularVariation BGW.Probability.BridgeConvergence
open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open Filter MeasureTheory Asymptotics
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.MapsExampleStable

noncomputable section

lemma stable_mapGenerating_at_radius {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    mapGenerating (stableExampleMapWeights α) (α : ℂ) = (α : ℂ) := by
  have h := stable_mapGenerating_closed hα₁ hα₂ (z := (1 : ℂ)) (by simp)
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast (show α ≠ 0 by linarith)
  have h' : mapGenerating (stableExampleMapWeights α) (α : ℂ) / (α : ℂ) = 1 := by
    simpa [Complex.zero_cpow (show (α : ℂ) ≠ 0 by exact_mod_cast (show α ≠ 0 by linarith))] using h
  simpa using (div_eq_iff hα0).mp h' 

lemma stable_mapGeneratingReal_at_radius {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    mapGeneratingReal (stableExampleMapWeights α) α = α := by
  rw [mapGeneratingReal, stable_mapGenerating_at_radius hα₁ hα₂]
  simp

lemma stable_tsum {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    (∑' k : ℕ, (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k) = α := by
  have hg := stable_mapGenerating_at_radius hα₁ hα₂
  have hc : (((∑' k : ℕ, (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k : ℝ) : ℂ)) =
      (α : ℂ) := by
    rw [Complex.ofReal_tsum]
    rw [← hg]
    unfold mapGenerating BGW.Probability.BridgeConvergence.weightPGF
    apply tsum_congr
    intro k
    push_cast
    rfl
  exact_mod_cast hc

lemma stable_tiltMean {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    tiltMean (mapMobileTheta (stableExampleMapWeights α)) α = 1 := by
  have hm := stable_tsum hα₁ hα₂
  have hw := stable_weighted_tsum hα₁ hα₂
  rw [tsum_div_const] at hw
  have hw' : (∑' k : ℕ, (k : ℝ) * (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k) = α :=
    by simpa using (div_eq_iff (by linarith : α ≠ 0)).mp hw
  unfold tiltMean
  rw [hw', hm]
  field_simp [show α ≠ 0 by linarith]

lemma stable_spanOne {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    MapSpanOne (stableExampleMapWeights α) := by
  intro d hd
  refine ⟨2, 3, by norm_num, by norm_num, stable_weight_pos hα₁ hα₂ 2 le_rfl,
    stable_weight_pos hα₁ hα₂ 3 (by omega), ?_⟩
  by_cases h2 : d = 2
  · subst d
    decide
  by_cases h3 : d = 3
  · subst d
    decide
  have hd4 : 4 ≤ d := by omega
  rw [Nat.mod_eq_of_lt (by omega : 2 < d), Nat.mod_eq_of_lt (by omega : 3 < d)]
  omega

lemma stable_real_interior {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {x : ℝ} (hx : |x| < α) :
    mapGeneratingReal (stableExampleMapWeights α) x = x + (1 - x / α) ^ α := by
  have hα0 : 0 < α := by linarith
  have hnorm : ‖((x / α : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hα0]
    exact (div_lt_one hα0).mpr hx
  have h := stable_mapGenerating_interior hα₁ hα₂ hnorm
  have heq : ((α : ℂ) * ((x / α : ℝ) : ℂ)) = (x : ℂ) := by
    push_cast
    field_simp [hα0.ne']
  rw [heq] at h
  have hreal : mapGenerating (stableExampleMapWeights α) (x : ℂ) =
      ((x + (1 - x / α) ^ α : ℝ) : ℂ) := by
    calc
      mapGenerating (stableExampleMapWeights α) (x : ℂ) =
          (mapGenerating (stableExampleMapWeights α) (x : ℂ) / (α : ℂ)) * (α : ℂ) := by
            field_simp [show (α : ℂ) ≠ 0 by exact_mod_cast hα0.ne']
      _ = (((x / α : ℝ) : ℂ) + (α : ℂ)⁻¹ * (1 - ((x / α : ℝ) : ℂ)) ^ (α : ℂ)) * (α : ℂ) := by rw [h]
      _ = ((x + (1 - x / α) ^ α : ℝ) : ℂ) := by
        rw [show (1 : ℂ) - ((x / α : ℝ) : ℂ) = ((1 - x / α : ℝ) : ℂ) by push_cast; ring]
        rw [← Complex.ofReal_cpow (by
          have hx' : |x / α| < 1 := by rwa [abs_div, abs_of_pos hα0, div_lt_one hα0]
          have := abs_lt.mp hx'
          linarith : 0 ≤ 1 - x / α)]
        push_cast
        field_simp [show (α : ℂ) ≠ 0 by exact_mod_cast hα0.ne']
  rw [mapGeneratingReal, hreal]
  simp

noncomputable def stableRealExplicit (α x : ℝ) : ℝ := x + (1 - x / α) ^ α

lemma stable_hasDerivAt_explicit {α : ℝ} (hα₁ : 1 < α) {x : ℝ} (hx : |x| < α) :
    HasDerivAt (stableRealExplicit α) (1 - (1 - x / α) ^ (α - 1)) x := by
  have hα0 : 0 < α := by linarith
  have hbase : HasDerivAt (fun y : ℝ => 1 - y / α) (-1 / α) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const α) using 1
    · funext y
      simp [id_eq]
    · ring
  have hpow := hbase.rpow_const (p := α) (Or.inl (by
    have := abs_lt.mp (show |x / α| < 1 by rwa [abs_div, abs_of_pos hα0, div_lt_one hα0])
    dsimp
    linarith : 1 - x / α ≠ 0))
  convert (hasDerivAt_id x).add hpow using 1
  · funext y
    rfl
  · field_simp [hα0.ne']
    ring

lemma stable_real_deriv {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {x : ℝ} (hx : |x| < α) :
    deriv (mapGeneratingReal (stableExampleMapWeights α)) x = 1 - (1 - x / α) ^ (α - 1) := by
  have hopen : IsOpen {y : ℝ | |y| < α} := isOpen_lt continuous_abs continuous_const
  have hev : mapGeneratingReal (stableExampleMapWeights α) =ᶠ[𝓝 x] stableRealExplicit α := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact stable_real_interior hα₁ hα₂ hy
  exact hev.deriv_eq.trans (stable_hasDerivAt_explicit hα₁ hx).deriv

lemma stable_mapA_le {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {x : ℝ} (hx0 : 0 < x) (hxα : x < α) : mapA (stableExampleMapWeights α) x ≤ 1 / α := by
  have hα0 : 0 < α := by linarith
  have hx : |x| < α := by rwa [abs_of_pos hx0]
  rw [mapA, stable_real_interior hα₁ hα₂ hx, stable_real_deriv hα₁ hα₂ hx]
  let u := 1 - x / α
  let v := u ^ (α - 1)
  have hu0 : 0 < u := by
    dsimp [u]
    have : x / α < 1 := (div_lt_one hα0).2 hxα
    linarith
  have hu1 : u < 1 := by
    dsimp [u]
    have : 0 < x / α := div_pos hx0 hα0
    linarith
  have hv0 : 0 < v := Real.rpow_pos_of_pos hu0 _
  have hv1 : v < 1 := Real.rpow_lt_one hu0.le hu1 (by linarith)
  have hvu : u ≤ v := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le (show α - 1 ≤ 1 by linarith)
  have huv : u ^ α = u * v := by
    rw [show α = (α - 1) + 1 by ring, Real.rpow_add hu0]
    simp [v]
    ring
  have hxrel : x = α * (1 - u) := by
    dsimp [u]
    field_simp [hα0.ne']
    ring
  have huop : u ^ (2 - α) = u / v := by
    rw [show 2 - α = 1 - (α - 1) by ring, Real.rpow_sub hu0, Real.rpow_one]
  have hp := rpow_one_add_le_one_add_mul_self (s := u - 1) (by linarith)
    (show 0 ≤ 2 - α by linarith) (show 2 - α ≤ 1 by linarith)
  have hup : u ^ (2 - α) ≤ (α - 1) + (2 - α) * u := by
    convert hp using 1 <;> ring
  have hratio : u / v ≤ (α - 1) + (2 - α) * u := by rwa [← huop]
  have hkey : u ≤ v * ((α - 1) + (2 - α) * u) := by
    have h := (div_le_iff₀ hv0).mp hratio
    nlinarith
  have hD : 0 < x * (1 - v) := mul_pos hx0 (sub_pos.mpr hv1)
  have hcross : (α - 1) * (x * (1 - v)) ≤
      (x - 1 + u ^ α) * α := by
    rw [huv, hxrel]
    nlinarith [hkey]
  have hdiv : (α - 1) / α ≤ (x - 1 + u ^ α) / (x * (1 - v)) := by
    apply (div_le_div_iff₀ hα0 hD).2
    exact hcross
  rw [show x + (1 - x / α) ^ α - 1 = x - 1 + (1 - x / α) ^ α by ring]
  change 1 - (x - 1 + u ^ α) / (x * (1 - v)) ≤ 1 / α
  have hαeq : 1 - (α - 1) / α = 1 / α := by field_simp [hα0.ne']; ring
  linarith

lemma stable_mapA_tendsto {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    Tendsto (mapA (stableExampleMapWeights α)) (𝓝[<] α) (𝓝 (1 / α)) := by
  have hα0 : 0 < α := by linarith
  have hxlim : Tendsto (fun x : ℝ => x) (𝓝[<] α) (𝓝 α) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hbase : Tendsto (fun x : ℝ => 1 - x / α) (𝓝[<] α) (𝓝 0) := by
    simpa [hα0.ne'] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hxlim.div_const α)
  have hc : ContinuousAt (fun x : ℝ => x ^ α) 0 :=
    Real.continuousAt_rpow_const 0 α (Or.inr (by linarith))
  have hc1 : ContinuousAt (fun x : ℝ => x ^ (α - 1)) 0 :=
    Real.continuousAt_rpow_const 0 (α - 1) (Or.inr (by linarith))
  have hF0 : Tendsto (stableRealExplicit α) (𝓝[<] α) (𝓝 α) := by
    change Tendsto (fun x : ℝ => x + (1 - x / α) ^ α) (𝓝[<] α) (𝓝 α)
    simpa only [Function.comp_apply, Real.zero_rpow (by linarith : α ≠ 0), add_zero] using
      hxlim.add (hc.tendsto.comp hbase)
  have hF : Tendsto (mapGeneratingReal (stableExampleMapWeights α)) (𝓝[<] α) (𝓝 α) := by
    apply hF0.congr'
    filter_upwards [Ioo_mem_nhdsLT hα0] with x hx
    exact (stable_real_interior hα₁ hα₂ (by rw [abs_of_pos hx.1]; exact hx.2)).symm
  have hD0 : Tendsto (fun x : ℝ => 1 - (1 - x / α) ^ (α - 1)) (𝓝[<] α) (𝓝 1) := by
    simpa only [Function.comp_apply, Real.zero_rpow (by linarith : α - 1 ≠ 0), sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hc1.tendsto.comp hbase)
  have hD : Tendsto (deriv (mapGeneratingReal (stableExampleMapWeights α))) (𝓝[<] α) (𝓝 1) := by
    apply hD0.congr'
    filter_upwards [Ioo_mem_nhdsLT hα0] with x hx
    exact (stable_real_deriv hα₁ hα₂ (by rw [abs_of_pos hx.1]; exact hx.2)).symm
  unfold mapA
  convert (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((hF.sub_const 1).div (hxlim.mul hD) (by simp [hα0.ne'])) using 1
  all_goals field_simp [hα0.ne']
  all_goals ring

lemma stable_mapAUpper {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    mapAUpper (stableExampleMapWeights α) = 1 / α := by
  have hα0 : 0 < α := by linarith
  have hinterior {x : ℝ} (hx0 : 0 < x) (hxα : x < α) :
      MapInterior (stableExampleMapWeights α) x := by
    refine ⟨hx0, ?_⟩
    rw [stable_radius hα₁ hα₂, Real.toNNReal_of_nonneg hα0.le, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hα0).2 hxα
  unfold mapAUpper
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨mapA (stableExampleMapWeights α) (α / 2),
      ⟨α / 2, hinterior (by positivity) (by linarith), rfl⟩⟩
  · rintro a ⟨x, hx, rfl⟩
    exact stable_mapA_le hα₁ hα₂ hx.1 (by
      have hx' := hx.2
      rw [stable_radius hα₁ hα₂, Real.toNNReal_of_nonneg hα0.le, ← ENNReal.ofReal_coe_nnreal] at hx'
      exact (ENNReal.ofReal_lt_ofReal_iff hα0).1 hx')
  · intro w hw
    have hlim := stable_mapA_tendsto hα₁ hα₂
    have hev : ∀ᶠ x : ℝ in 𝓝[<] α, w < mapA (stableExampleMapWeights α) x :=
      hlim.eventually (Ioi_mem_nhds hw)
    obtain ⟨x, hxw, hx⟩ := (hev.and (Ioo_mem_nhdsLT hα0)).exists
    exact ⟨mapA (stableExampleMapWeights α) x, ⟨x, hinterior hx.1 hx.2, rfl⟩, hxw⟩

lemma stable_mass_toReal {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    (BGW.Probability.WeightedBridge.stepTotalMass (BGW.Probability.WeightedBridge.tilt (mapMobileTheta (stableExampleMapWeights α))
      1 (Real.toNNReal α))).toReal = α := by
  rw [BGW.Probability.WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq]
  · calc
      (∑' k : ℕ, ((BGW.Probability.WeightedBridge.tilt (mapMobileTheta (stableExampleMapWeights α)) 1
        (Real.toNNReal α) k : ℝ≥0) : ℝ≥0∞).toReal) =
          ∑' k : ℕ, (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k := by
        apply tsum_congr
        intro k
        simp [BGW.Probability.WeightedBridge.tilt, Real.coe_toNNReal _ (by linarith : 0 ≤ α)]
        ring
      _ = α := stable_tsum hα₁ hα₂
  · exact fun k => ENNReal.coe_ne_top

lemma stable_mass_ne_zero {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    BGW.Probability.WeightedBridge.stepTotalMass (BGW.Probability.WeightedBridge.tilt (mapMobileTheta (stableExampleMapWeights α))
      1 (Real.toNNReal α)) ≠ 0 := by
  apply stepTotalMass_tilt_ne_zero_of_pgf _ (mapGenerating (stableExampleMapWeights α)) (α + 1)
  · exact Real.toNNReal_pos.mpr (by linarith)
  · rw [Real.coe_toNNReal _ (by linarith : 0 ≤ α)]
    linarith
  · rw [Real.coe_toNNReal _ (by linarith : 0 ≤ α)]
    have h := stable_mapGeneratingReal_at_radius hα₁ hα₂
    rw [mapGeneratingReal] at h
    rw [h]
    exact_mod_cast (show 0 < α by linarith)
  · intro z hz
    rfl

lemma stable_mass_ne_top {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    BGW.Probability.WeightedBridge.stepTotalMass (BGW.Probability.WeightedBridge.tilt (mapMobileTheta (stableExampleMapWeights α))
      1 (Real.toNNReal α)) ≠ ∞ := by
  apply stepTotalMass_tilt_ne_top_of_pgf _ (mapGenerating (stableExampleMapWeights α)) (α + 1)
  · exact Real.toNNReal_pos.mpr (by linarith)
  · rw [Real.coe_toNNReal _ (by linarith : 0 ≤ α)]
    linarith
  · rw [Real.coe_toNNReal _ (by linarith : 0 ≤ α)]
    have h := stable_mapGeneratingReal_at_radius hα₁ hα₂
    rw [mapGeneratingReal] at h
    rw [h]
    exact_mod_cast (show 0 < α by linarith)
  · intro z hz
    rfl

theorem stableBoundary {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    BoundaryStep (mapMobileTheta (stableExampleMapWeights α)) (Real.toNNReal α) where
  radius_pos := Real.toNNReal_pos.mpr (by linarith)
  radius_eq := by simpa [weightRadius, mapRadius] using stable_radius hα₁ hα₂
  mass_ne_zero := stable_mass_ne_zero hα₁ hα₂
  mass_ne_top := stable_mass_ne_top hα₁ hα₂

lemma stable_boundary_atom {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (k : ℕ) :
    ((stableBoundary hα₁ hα₂).law k).toReal =
      (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * α ^ k / α := by
  rw [BoundaryStep.law]
  rw [normalizedTiltAt, normalizedTiltStepLaw,
    BGW.Probability.WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div,
    stable_mass_toReal hα₁ hα₂]
  simp [BGW.Probability.WeightedBridge.tilt, Real.coe_toNNReal _ (by linarith : 0 ≤ α)]
  ring

lemma stable_boundary_first_summable {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    Summable (fun k : ℕ => (k : ℝ) * ((stableBoundary hα₁ hα₂).law k).toReal) := by
  apply (stable_weighted_summable_real hα₁ hα₂).congr
  intro k
  rw [stable_boundary_atom hα₁ hα₂]
  ring

lemma stable_boundary_mean {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    mapBoundaryMean (stableBoundary hα₁ hα₂) = 1 := by
  unfold mapBoundaryMean stepIntegerMeasure
  rw [← stepMean_eq_randomWalkMean_of_summable _ (stable_boundary_first_summable hα₁ hα₂)]
  rw [BoundaryStep.law]
  rw [normalizedTiltAt]
  rw [stepMean_normalizedTiltStepLaw _ (by norm_num)]
  simpa only [Real.coe_toNNReal _ (by linarith : 0 ≤ α)] using stable_tiltMean hα₁ hα₂

lemma stable_real_scaled_closed {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    mapGeneratingReal (stableExampleMapWeights α) (α * s) = α * s + (1 - s) ^ α := by
  have hnorm : ‖(s : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hs0] using hs1
  have h := stable_mapGenerating_closed hα₁ hα₂ hnorm
  have hreal : mapGenerating (stableExampleMapWeights α) ((α : ℂ) * (s : ℂ)) =
      ((α * s + (1 - s) ^ α : ℝ) : ℂ) := by
    have hdiv : mapGenerating (stableExampleMapWeights α) ((α : ℂ) * (s : ℂ)) / (α : ℂ) =
        ((α * s + (1 - s) ^ α : ℝ) : ℂ) / (α : ℂ) := by
      calc
        mapGenerating (stableExampleMapWeights α) ((α : ℂ) * (s : ℂ)) / (α : ℂ) =
            (s : ℂ) + (α : ℂ)⁻¹ * (1 - (s : ℂ)) ^ (α : ℂ) := h
        _ = ((α * s + (1 - s) ^ α : ℝ) : ℂ) / (α : ℂ) := by
          rw [show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring]
          rw [← Complex.ofReal_cpow (by linarith : 0 ≤ 1 - s)]
          push_cast
          field_simp [show (α : ℂ) ≠ 0 by exact_mod_cast (show α ≠ 0 by linarith)]
    have hmul := (div_eq_iff (show (α : ℂ) ≠ 0 by exact_mod_cast (show α ≠ 0 by linarith))).mp hdiv
    calc
      mapGenerating (stableExampleMapWeights α) ((α : ℂ) * (s : ℂ)) =
          (((α * s + (1 - s) ^ α : ℝ) : ℂ) / (α : ℂ)) * (α : ℂ) := hmul
      _ = ((α * s + (1 - s) ^ α : ℝ) : ℂ) := by
        field_simp [show (α : ℂ) ≠ 0 by exact_mod_cast (show α ≠ 0 by linarith)]
  have heq : ((α : ℂ) * (s : ℂ)) = ((α * s : ℝ) : ℂ) := by push_cast; rfl
  rw [heq] at hreal
  rw [mapGeneratingReal, hreal]
  simp

lemma stable_sum_scaled {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑' k : ℕ, (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * (α * s) ^ k) =
      α * s + (1 - s) ^ α := by
  have h := stable_real_scaled_closed hα₁ hα₂ hs0 hs1
  rw [mapGeneratingReal] at h
  have hc : (((∑' k : ℕ, (mapMobileTheta (stableExampleMapWeights α) k : ℝ) * (α * s) ^ k : ℝ) : ℂ)) =
      mapGenerating (stableExampleMapWeights α) ((α * s : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold mapGenerating BGW.Probability.BridgeConvergence.weightPGF
    apply tsum_congr
    intro k
    push_cast
    rfl
  rw [← hc] at h
  exact_mod_cast h

lemma stable_boundary_gf {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    generatingFunction (stepIntegerMeasure (stableBoundary hα₁ hα₂).law) s =
      s + α⁻¹ * (1 - s) ^ α := by
  rw [BoundaryStep.law]
  rw [generatingFunction_stepIntegerMeasure_tilt _ _ _ _ hs]
  simp only [Real.coe_toNNReal _ (by linarith : 0 ≤ α)]
  rw [stable_sum_scaled hα₁ hα₂ hs.1 hs.2, stable_tsum hα₁ hα₂]
  field_simp [show α ≠ 0 by linarith]

lemma stable_boundary_nat {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    stepIntegerMeasure (stableBoundary hα₁ hα₂).law {z : ℤ | z < 0} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.of_discrete)]
  have h : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    change ¬ ((k : ℤ) < 0)
    omega
  rw [h, measure_empty]

lemma stable_boundary_hgf {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    IsGeneratingFunctionStable (stepIntegerMeasure (stableBoundary hα₁ hα₂).law) α (fun _ => 1 / α) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [div_self (show 1 / α ≠ 0 by positivity)]
    exact tendsto_const_nhds
  · intro s hs
    have hm := stable_boundary_mean hα₁ hα₂
    unfold mapBoundaryMean at hm
    rw [stable_boundary_gf hα₁ hα₂ ⟨hs.1.le, hs.2.le⟩, hm]
    simp only [one_div]
    ring

lemma stable_boundary_stable {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    BoundaryStableStep (stableBoundary hα₁ hα₂).law α (fun _ => 1 / α) := by
  have hgf := stable_boundary_hgf hα₁ hα₂
  have hnat := stable_boundary_nat hα₁ hα₂
  let stableProbability : IsProbabilityMeasure (stepIntegerMeasure (stableBoundary hα₁ hα₂).law) := by
    unfold stepIntegerMeasure
    infer_instance
  have hint := hgf.integrable hnat hα₁
  refine ⟨⟨hα₁, hα₂.le, hint, ?_, hgf⟩, ?_⟩
  · have hm := stable_boundary_mean hα₁ hα₂
    unfold mapBoundaryMean at hm
    rw [hm]
    norm_num
  · have h := stable_boundary_gf hα₁ hα₂ (s := 0) ⟨le_rfl, by norm_num⟩
    have hm := stable_boundary_mean hα₁ hα₂
    unfold mapBoundaryMean at hm
    rw [hm]
    simpa using h

lemma stable_boundary_not_second {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    ¬ FiniteSecondMoment (stableBoundary hα₁ hα₂).law := by
  intro hs
  let stableProbability : IsProbabilityMeasure (stepIntegerMeasure (stableBoundary hα₁ hα₂).law) := by
    unfold stepIntegerMeasure
    infer_instance
  have heq := (stable_boundary_hgf hα₁ hα₂).eq_two_of_integrable_sq
    (stable_boundary_nat hα₁ hα₂) hs
  linarith

lemma stable_boundary_norming {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    StableNorming (stableBoundary hα₁ hα₂).law α (fun _ => 1 / α)
      (fun n => ((n : ℝ) / α) ^ (1 / α : ℝ)) := by
  have hα0 : 0 < α := by linarith
  constructor
  · exact (_root_.tendsto_rpow_atTop (show 0 < 1 / α by positivity)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hα0)
  · rw [ite_eq_right (stable_boundary_not_second hα₁ hα₂)]
    have heq : (fun n : ℕ => (((n : ℝ) / α) ^ (1 / α : ℝ)) ^ α) =
        (fun n : ℕ => (n : ℝ) * (fun _ => 1 / α) (((n : ℝ) / α) ^ (1 / α : ℝ))) := by
      funext n
      rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) / α)]
      rw [show (1 / α : ℝ) * α = 1 by field_simp [hα0.ne']]
      simp only [Real.rpow_one]
      ring
    rw [heq]

lemma stable_boundary_complement {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    1 - mapBoundaryComplement (stableBoundary hα₁ hα₂) = 1 / α := by
  have h0 := stable_boundary_atom hα₁ hα₂ 0
  simp [mapMobileTheta] at h0
  rw [mapBoundaryComplement, h0, stable_boundary_mean hα₁ hα₂]
  simp

end

end BiconditionedTreesMaps.MapsExampleStable
