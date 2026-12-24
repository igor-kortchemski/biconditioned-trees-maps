module

public import BiconditionedTreesMaps.Proofs.MapsStableSkewConditional

/-! The diameter tails and tightness conclusions of Theorem 5.5. -/

public section

set_option autoImplicit false

open BGW.MetricMeasure BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

open MapsStable MapsTransfer

namespace MapsStable

/-- A large face at the norming scale yields positive probability of an
arbitrarily large diameter at the inverse square-root scale. -/
theorem boltzmann_rescaled_diameter_tail {n K : ℕ → ℕ}
    (q : ℕ → ℝ≥0) (hn : ∀ j, 2 ≤ n j)
    (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {c : ℝ} (hc : 0 < c) {p : ℝ≥0∞} (hp : 0 < p)
    (hlarge : ∀ᶠ j in atTop, p ≤ (boltzmannMapPMF q (n j) (K j) (hZ j)).toOuterMeasure
      {M | c * s j ≤ (mapHalfDegrees M.val).sup})
    (R : ℝ) (hR : 0 < R) :
    ∃ p' : ℝ≥0∞, 0 < p' ∧ ∀ᶠ j in atTop,
      p' ≤ (boltzmannMapLaw q (n j) (K j) (Real.sqrt (s j))⁻¹ :
        Measure MeasuredGHSpace.{0}) {X | R ≤ mapDiameter X} := by
  let A := 2 * (R + 1) * (R + 2) / c
  let p' := ENNReal.ofReal (Real.exp (-(4 * A))) * p
  refine ⟨p', ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hp.ne', ?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp hs
  filter_upwards [hlarge, hs.eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (8 * (R + 1) / c)] with j hj hsj h1 h8
  let t := Real.sqrt (s j)
  have ht0 : 0 < t := Real.sqrt_pos.mpr hsj
  have ht2 : t ^ 2 = s j := Real.sq_sqrt hsj.le
  let h := ⌈R * t⌉₊
  let d := ⌊c * s j⌋₊
  have hceil : R * t ≤ (h : ℝ) := Nat.le_ceil _
  have hh : 0 < h := Nat.cast_pos.mp ((mul_pos hR ht0).trans_le hceil)
  have htop : (h : ℝ) < R * t + 1 := Nat.ceil_lt_add_one (mul_nonneg hR.le ht0.le)
  have hc8 : 8 * (R + 1) ≤ t * c := (div_le_iff₀ hc).mp h8
  have hcts := mul_le_mul_of_nonneg_right hc8 ht0.le
  have h1' : 1 ≤ t := h1
  have hRprod : 0 ≤ R * (t - 1) := mul_nonneg hR.le (sub_nonneg.mpr h1')
  have hcr : 4 ≤ c * s j := by
    nlinarith
  have hfloor : c * s j < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd : 2 ≤ d := by
    have hd' : (2 : ℝ) ≤ d := by linarith
    exact_mod_cast hd'
  have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hdlarge : c * s j / 2 ≤ ((d - 1 : ℕ) : ℝ) := by
    rw [hdsub]
    linarith
  have hbound : (h : ℝ) ≤ (R + 1) * t := by linarith
  have hbound' : (h : ℝ) + 1 ≤ (R + 2) * t := by linarith
  have hdh : 2 * h ≤ d - 1 := by
    have hdh' : 2 * (h : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by nlinarith
    exact_mod_cast hdh'
  have hA : (h : ℝ) * ((h : ℝ) + 1) ≤ A * ((d - 1 : ℕ) : ℝ) := by
    have hmul := mul_le_mul hbound hbound' (by positivity : 0 ≤ (h : ℝ) + 1)
      (mul_nonneg (by positivity) ht0.le)
    have hA0 : 0 ≤ A := by dsimp [A]; positivity
    have heq : ((R + 1) * t) * ((R + 2) * t) = A * (c * s j / 2) := by
      rw [← ht2]
      dsimp [A]
      field_simp [hc.ne']
    exact hmul.trans (heq.trans_le (mul_le_mul_of_nonneg_left hdlarge hA0))
  let μ := boltzmannMapPMF q (n j) (K j) (hZ j)
  have hmass : p ≤ μ.toOuterMeasure {M | d ≤ (mapHalfDegrees M.val).sup} := by
    apply hj.trans (measure_mono ?_)
    intro M hM
    exact Nat.floor_le_of_le hM
  have hb := boltzmann_diameter_tail_of_large_face q (hn j) (hZ j) hd hh hdh hA
  refine ((mul_le_mul_right hmass _).trans hb).trans ?_
  have hscale : 0 < t⁻¹ := inv_pos.mpr ht0
  rw [boltzmannMapLaw_eq_scaledSamplingLaw q (n j) (K j) (hZ j) hscale]
  let J : Set MeasuredGHSpace.{0} := {X | R ≤ mapDiameter X}
  let F (M : MapsRootedCell (n j) (K j)) :=
    MeasuredGHSpace.scale t⁻¹ hscale (mapSpace M.val)
  have hJ : MeasurableSet J := (isClosed_le continuous_const continuous_mapDiameter).measurableSet
  change μ.toOuterMeasure _ ≤ (μ.map F).toMeasure J
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hJ, PMF.toOuterMeasure_map_apply]
  apply measure_mono
  intro M hM
  change R ≤ mapDiameter (F M)
  have hm : (h : ℝ) ≤ mapDiameter (mapSpace M.val) := hM
  dsimp only [F]
  rw [mapDiameter_scale, ← div_eq_inv_mul]
  exact (le_div_iff₀ ht0).mpr (hceil.trans hm)

end MapsStable

/-- Theorem 5.5, from the tightness of the rescaled maps. -/
theorem theorem_5_5_of_tight (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (_hα : α < 2) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam))
    (_hTight : (∀ᶠ j in atTop, 0 < r (n j)) ∧ IsTightMeasureSet (Set.range fun j =>
      (boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹ : Measure MeasuredGHSpace.{0}))) :
    let laws := fun j => boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹
    (∀ᶠ j in atTop, 0 < r (n j)) ∧
      IsTightMeasureSet (Set.range fun j => (laws j : Measure MeasuredGHSpace.{0})) ∧
        ∀ X : MeasuredGHSpace.{0}, ¬ Tendsto laws atTop (𝓝 (diracProba X)) := by
  intro laws
  obtain ⟨hpos, htight⟩ := _hTight
  refine ⟨hpos, htight, not_tendsto_diracProba_of_diameterTail laws ?_⟩
  intro R hR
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
  have hn : ∀ j, 2 ≤ N j := fun j => by have := (hrow j).2; omega
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun j => (hrow j).2.2.le) (_setup.vertices.comp hf)
  obtain ⟨c, hc, p, hp, hd⟩ :=
    stable_profileSup_tail hn hN hZ h b _hα _stable _norming (_drift.comp hf)
  have hs : Tendsto (fun j => r (N j)) atTop atTop := _norming.1.comp hN
  obtain ⟨p', hp', hpTail⟩ :=
    boltzmann_rescaled_diameter_tail q hn hZ hs hc hp hd R hR
  refine ⟨p', hp', Eventually.frequently ?_⟩
  rw [← map_add_atTop_eq_nat J]
  exact hpTail

/-- Theorem 5.5. -/
theorem theorem_5_5_proof (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (ρ : ℝ≥0) (b : BoundaryStep (mapMobileTheta q) ρ)
    (α : ℝ) (_hα : α < 2) (L : ℝ → ℝ) (r : ℕ → ℝ) (lam : ℝ)
    (_stable : BoundaryStableStep b.law α L) (_norming : StableNorming b.law α L r)
    (_drift : Tendsto (fun j => mapBoundaryExcess b (n j) (K j) / r (n j)) atTop (𝓝 lam)) :
    let laws := fun j => boltzmannMapLaw q (n j) (K j) (Real.sqrt (r (n j)))⁻¹
    (∀ᶠ j in atTop, 0 < r (n j)) ∧
      IsTightMeasureSet (Set.range fun j => (laws j : Measure MeasuredGHSpace.{0})) ∧
        ∀ X : MeasuredGHSpace.{0}, ¬ Tendsto laws atTop (𝓝 (diracProba X)) :=
  theorem_5_5_of_tight q n K _setup ρ b α _hα L r lam _stable _norming _drift
    (stable_boltzmann_tight B _hIP q n K _setup ρ b α _hα L r lam _stable _norming _drift)

end BiconditionedTreesMaps
