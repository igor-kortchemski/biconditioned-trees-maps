module

public import BiconditionedTreesMaps.Defs.MapsIIBoundary
public import BiconditionedTreesMaps.Proofs.MapsTransfer
public import BiconditionedTreesMaps.Proofs.LukaBoundary
public import BiconditionedTreesMaps.Proofs.LukaNegative

public import BiconditionedTreesMaps.Proofs.MapsStableTilt
public import BiconditionedTreesMaps.Proofs.MapsStableProfile

/-! Brownian sphere limits at the boundary. -/

public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal Topology

namespace BiconditionedTreesMaps

open MapsStable MapsTransfer LukaBoundary

/-- Theorem 5.4 (i) (`thm:nongenstable_drift`), from the transfer of Brownian degree data to the sphere. -/
theorem theorem_5_4_i_of_transfer (B : MapLaw) (_hT : SphereTransfer B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law 2 L) (_norming : StableNorming b.law 2 L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
      else 8 * r (n j) ^ 2 / (9 * mapBoundaryMean b)
    (∀ᶠ j in atTop, 0 < v j) ∧
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) := by
  intro v
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (_setup.compatible.and
    ((_setup.vertices.eventually_gt_atTop 0).and (_setup.faces.eventually_gt_atTop 0)))
  let f := fun j : ℕ => j + J
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat J
  let N := n ∘ f
  let H := K ∘ f
  have hrow (j : ℕ) : 0 < mapPartition q (N j) (H j) ∧ 0 < H j ∧ H j < N j := by
    obtain ⟨hz, hk, hF⟩ := hJ (f j) (by dsimp [f]; omega)
    exact ⟨hz, hk, by change K (f j) < n (f j); omega⟩
  let hZ (j : ℕ) := (hrow j).1
  have h := compatibleLukaSizes_of_mapPartition q N H
    (fun j => (hrow j).2.1) (fun j => (hrow j).2.2) hZ
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun j => (hrow j).2.2.le) (_setup.vertices.comp hf)
  let m := mapBoundaryMean b
  let C := 2 * lukaBoundaryVarianceFactor b.law / m
  let T := r ∘ N
  let u := fun j => T j ^ 2
  have hT := _norming.1.comp hN
  have hu : Tendsto u atTop atTop := by simpa [u, T, pow_two] using hT.atTop_mul_atTop₀ hT
  have hC : 0 < C := boundaryGaussianConstant_pos b _stable _norming
  have hm : 0 < m := _stable.1.2.2.2.1
  have hE := lukaDurationExcursion_two_scaled hm
    (show 0 ≤ lukaBoundaryVarianceFactor b.law from
      (nonneg_of_mul_nonneg_right ((div_pos_iff_of_pos_right hm).mp hC).le
        (by norm_num : (0 : ℝ) < 2)) ) lam (lukaComplement b.law)
  have h44 := theorem_4_4_i_proof (mapMobileTheta q) N H h ρ b 2 L r lam
    hN (by simp [mapMobileTheta]) _stable _norming (_drift.comp hf)
  rcases h44 with ⟨hpath, hsq⟩
  dsimp only [m, mapBoundaryMean] at hE
  rw [hE] at hpath
  have hp : LukaPathLimit (mapMobileTheta q) N H h (fun j => Real.sqrt (u j))
      (standardExcursionD.map (mulPath (Real.sqrt C))) := by
    have he : ∀ᶠ j in atTop, T j = Real.sqrt (u j) :=
      (hT.eventually_gt_atTop 0).mono fun _ ht => (Real.sqrt_sq ht.le).symm
    refine ⟨(he.and (hT.eventually_gt_atTop 0)).mono (fun j ⟨he, ht⟩ => by change 0 < Real.sqrt (u j); rw [← he]; exact ht),
      hpath.2.congr' ?_⟩
    filter_upwards [he] with j hj
    change pmfProbability ((lukaExcursionLaw _ _ _ (h j).2.2).map
      (fun a => stepPath a.val.val.val (positiveRowScale (T j)))) = _
    rw [hj]
  have hsq' : LukaSquareLimit (mapMobileTheta q) N H h u C := by
    have hs : LukaSquareLawLimit (mapMobileTheta q) N H h u (pmfProbability (PMF.pure C)) := by
      simpa only [ite_eq_left (show (2 : ℝ) = 2 from rfl), ite_true, u, T, C, m, mapBoundaryMean, Function.comp_apply] using hsq
    exact ⟨hs.1, (LukaNegative.row_concentration_iff_weak _ _ _).mpr hs.2⟩
  let w := fun j => C * positiveRowScale (u j)
  have hw (j : ℕ) : 0 < w j := by
    unfold w positiveRowScale
    split <;> positivity
  have hdata := brownianData_of_gaussian h hu hC hp hsq'
  have hb := brownianData_boltzmann_of_excursion
    (fun j => by have := (hrow j).2.1; have := (hrow j).2.2; omega)
    hZ h hdata
  have ht := _hT q N H hZ (_setup.vertices.comp hf)
    (_setup.faces.comp hf) hw hb
  have hv : ∀ᶠ j in atTop, 4 * w j / 9 = v (f j) := by
    filter_upwards [hu.eventually_gt_atTop 0] with j hj
    change 4 * (C * positiveRowScale (u j)) / 9 = _
    rw [positiveRowScale, ite_eq_left hj]
    by_cases hfin : FiniteSecondMoment b.law
    · have hV := variance_pos_of_norming _norming hfin
      have hh := _norming.2
      simp only [hfin, ↓reduceIte] at hh
      have hN0 : 0 < N j := by have := (hrow j).2.2; omega
      have hcast : (0 : ℝ) < N j := by exact_mod_cast hN0
      have hfactor := boundary_factorialMoment hfin _stable.1.2.2.1
      change _ = if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (N j)
        else 8 * r (N j) ^ 2 / (9 * m)
      rw [ite_eq_left hfin, mapBoundaryFiniteScale, hfactor]
      dsimp only [C, u, T, Function.comp_apply, m]
      rw [hh _ hN0, Real.sq_sqrt (by positivity), lukaBoundaryVarianceFactor, ite_eq_left hfin]
      unfold mapBoundaryMean
      field_simp [hm.ne', hV.ne']
      ring
    · change _ = if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (N j)
        else 8 * r (N j) ^ 2 / (9 * m)
      rw [ite_eq_right hfin]
      dsimp only [C, u, T, Function.comp_apply]
      rw [lukaBoundaryVarianceFactor, ite_eq_right hfin]
      ring
  constructor
  · have hh : ∀ᶠ j in atTop, 0 < v (j + J) :=
      hv.mono fun j he => he ▸ (by have := hw j; positivity : 0 < 4 * w j / 9)
    change {j | 0 < v j} ∈ (atTop : Filter ℕ)
    rw [← map_add_atTop_eq_nat J]
    exact hh
  · apply (tendsto_add_atTop_iff_nat J).mp
    exact ht.congr' (hv.mono fun j he => congrArg
      (fun z : ℝ => boltzmannMapLaw q (N j) (H j) (z ^ (-(1 : ℝ) / 4))) he)

/-- Theorem 5.4 (i) (`thm:nongenstable_drift`). -/
theorem theorem_5_4_i_proof (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law 2 L) (_norming : StableNorming b.law 2 L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
      else 8 * r (n j) ^ 2 / (9 * mapBoundaryMean b)
    (∀ᶠ j in atTop, 0 < v j) ∧
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_4_i_of_transfer B (sphereTransfer_of_invariance _hIP) q n K _setup ρ b L r lam _stable _norming _drift

/-- Theorem 5.4 (ii) (`thm:nongenstable_gaussien`), from the transfer of Brownian degree data to the sphere. -/
theorem theorem_5_4_ii_of_transfer (B : MapLaw) (_hT : SphereTransfer B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop atBot)
    (_sublinear : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / (n j : ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, MapInterior q ((ρ : ℝ) * (1 - ε j)) ∧
        0 < ε j ∧ mapA q ((ρ : ℝ) * (1 - ε j)) = (K j : ℝ) / n j) ∧
      let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
        else 4 * (α - 1) * |mapBoundaryExcess b (n j) (K j)| /
          (9 * mapBoundaryComplement b * ε j)
      (∀ᶠ j in atTop, 0 < v j) ∧
        Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
          (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (_setup.compatible.and
    ((_setup.vertices.eventually_gt_atTop 0).and (_setup.faces.eventually_gt_atTop 0)))
  let f := fun j : ℕ => j + J
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat J
  let N := n ∘ f
  let H := K ∘ f
  have hrow (j : ℕ) : 0 < mapPartition q (N j) (H j) ∧ 0 < H j ∧ H j < N j := by
    obtain ⟨hz, hk, hF⟩ := hJ (f j) (by dsimp [f]; omega)
    exact ⟨hz, hk, by change K (f j) < n (f j); omega⟩
  let hZ (j : ℕ) := (hrow j).1
  have h := compatibleLukaSizes_of_mapPartition q N H
    (fun j => (hrow j).2.1) (fun j => (hrow j).2.2) hZ
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun j => (hrow j).2.2.le) (_setup.vertices.comp hf)
  obtain ⟨e, he, hp, hsq⟩ := theorem_4_4_ii_proof (mapMobileTheta q) N H h ρ b α L r
    hN (by simp [mapMobileTheta]) _stable _norming (_drift.comp hf) (_sublinear.comp hf)
  let u := fun j => |mapBoundaryExcess b (N j) (H j)| / e j
  let C := lukaNegativeConstant b.law α
  obtain ⟨hC, he0, hu, hfinite⟩ := matched_leaf_tilt_limits b _stable _norming h hN
    (_drift.comp hf) (_sublinear.comp hf) he
  let w := fun j => C * positiveRowScale (u j)
  have hw (j : ℕ) : 0 < w j := by
    unfold w positiveRowScale
    split <;> positivity
  have hdata := brownianData_of_gaussian h (u := u) hu hC hp hsq
  have hb := brownianData_boltzmann_of_excursion
    (fun j => by have := (hrow j).2.1; have := (hrow j).2.2; omega)
    hZ h hdata
  have ht := _hT q N H hZ (_setup.vertices.comp hf)
    (_setup.faces.comp hf) hw hb
  let ε := fun j => e (j - J)
  refine ⟨ε, he0.comp (tendsto_sub_atTop_nat J), ?_, ?_⟩
  · rw [← map_add_atTop_eq_nat J]
    change ∀ᶠ j in atTop, MapInterior q ((ρ : ℝ) * (1 - ε (f j))) ∧
      0 < ε (f j) ∧ mapA q ((ρ : ℝ) * (1 - ε (f j))) = (H j : ℝ) / N j
    filter_upwards [he] with j hj
    have hε : ε (f j) = e j := by simp [ε, f]
    have hi := LukaNegative.interior_relative b hj.1
    rw [hε, mapA_eq_leafRate b hi]
    exact ⟨mapInterior_iff.mpr hi, hj.1.1, hj.2⟩
  let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
    else 4 * (α - 1) * |mapBoundaryExcess b (n j) (K j)| /
      (9 * mapBoundaryComplement b * ε j)
  let base := fun j => 4 * w j / 9
  have hbase (j : ℕ) : 0 < base j := by have := hw j; dsimp [base]; positivity
  have hratio : Tendsto (fun j => v (f j) / base j) atTop (𝓝 1) := by
    by_cases hfin : FiniteSecondMoment b.law
    · let F := (variance (stepIntegerMeasure b.law) +
          mean (stepIntegerMeasure b.law) ^ 2 - mean (stepIntegerMeasure b.law)) /
          mean (stepIntegerMeasure b.law)
      have hm := _stable.1.2.2.2.1
      have hG := boundaryGaussianConstant_pos b _stable _norming
      have hV := variance_pos_of_norming _norming hfin
      rw [lukaBoundaryVarianceFactor, ite_eq_left hfin] at hG
      have hG' := (div_pos_iff_of_pos_right hm).mp hG
      have heq : F = (1 + (mean (stepIntegerMeasure b.law) ^ 2 -
          mean (stepIntegerMeasure b.law)) / variance (stepIntegerMeasure b.law)) *
            variance (stepIntegerMeasure b.law) / mean (stepIntegerMeasure b.law) := by
        dsimp [F]
        field_simp [hm.ne', hV.ne']
        ring
      have hF : 0 < F := by
        rw [heq]
        apply div_pos _ hm
        apply mul_pos _ hV
        linarith only [hG']
      have hd : Tendsto (fun j => w j / N j) atTop (𝓝 F) := by
        refine (hfinite hfin).congr' ?_
        filter_upwards [hu.eventually_gt_atTop 0] with j hj
        change 0 < u j at hj
        change C * u j / (N j : ℝ) = C * positiveRowScale (u j) / N j
        rw [positiveRowScale, ite_eq_left hj]
      have hfac := boundary_factorialMoment hfin _stable.1.2.2.1
      have hh := (tendsto_const_nhds (x := F)).div hd hF.ne'
      rw [div_self hF.ne'] at hh
      refine hh.congr fun j => ?_
      have hn0 : (0 : ℝ) < N j := Nat.cast_pos.mpr (by have := (hrow j).2.2; omega)
      have hw0 := hw j
      change F / (w j / (N j : ℝ)) = v (f j) / (4 * w j / 9)
      dsimp only [v]
      rw [ite_eq_left hfin, mapBoundaryFiniteScale, hfac]
      change _ = (4 * (N j : ℝ) * _ / (9 * mean (stepIntegerMeasure b.law))) / _
      dsimp only [F]
      field_simp [hm.ne', hw0.ne', hn0.ne']
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu.eventually_gt_atTop 0, he] with j hj hjε
      have hε : ε (f j) = e j := by simp [ε, f]
      have heq : v (f j) = base j := by
        change 0 < u j at hj
        dsimp only [v, base, w, C]
        rw [ite_eq_right hfin, hε, positiveRowScale, ite_eq_left hj,
          lukaNegativeConstant, ite_eq_right hfin]
        change _ = 4 * ((α - 1) / mapBoundaryComplement b * u j) / 9
        dsimp only [u]
        have hδ := (nonnegative_boundary_proportions b _stable.1.2.2.1).1
        have hδ0 : 0 < mapBoundaryComplement b := hδ.1
        field_simp [hδ0.ne', hjε.1.1.ne']
        rfl
      rw [heq, div_self (hbase j).ne']
  have hv : ∀ᶠ j in atTop, 0 < v (f j) := by
    filter_upwards [hratio.eventually_const_lt zero_lt_one] with j hj
    exact (div_pos_iff_of_pos_right (hbase j)).mp hj
  change (∀ᶠ j in atTop, 0 < v j) ∧ _
  constructor
  · rw [← map_add_atTop_eq_nat J]
    exact hv
  · apply (tendsto_add_atTop_iff_nat J).mp
    exact tendsto_boltzmannMapLaw_rpow_of_ratio q N H
      (Eventually.of_forall hZ) (Eventually.of_forall hbase) hv hratio ht

/-- Theorem 5.4 (ii) (`thm:nongenstable_gaussien`). -/
theorem theorem_5_4_ii_proof (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (L : ℝ → ℝ) (r : ℕ → ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop atBot)
    (_sublinear : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / (n j : ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, MapInterior q ((ρ : ℝ) * (1 - ε j)) ∧
        0 < ε j ∧ mapA q ((ρ : ℝ) * (1 - ε j)) = (K j : ℝ) / n j) ∧
      let v := fun j => if FiniteSecondMoment b.law then mapBoundaryFiniteScale b (n j)
        else 4 * (α - 1) * |mapBoundaryExcess b (n j) (K j)| /
          (9 * mapBoundaryComplement b * ε j)
      (∀ᶠ j in atTop, 0 < v j) ∧
        Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
          (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_4_ii_of_transfer B (sphereTransfer_of_invariance _hIP) q n K _setup ρ b α L r _stable _norming _drift _sublinear

end BiconditionedTreesMaps
