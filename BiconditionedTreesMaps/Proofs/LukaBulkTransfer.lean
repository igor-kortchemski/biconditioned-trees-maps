module

public import BiconditionedTreesMaps.Proofs.LukaBulkBridgeCompression
public import BiconditionedTreesMaps.Proofs.LukaSmallCoupling

/-! Arbitrary-length transfer from compressed to original weighted bridges. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.ContinuumTrees BGW.Skorokhod
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaBulk

open LukaSmall

namespace LatticeCompression

variable {w : ℕ → ℝ≥0} (c : LatticeCompression w)

/-- A positive original normalizer determines the compressed endpoint. -/
theorem exists_compressed_endpoint {N x : ℕ}
    (hpos : 0 < WeightedBridge.normalizer w N x) :
    ∃ y : ℕ, x = N * c.i + c.h * y ∧ 0 < WeightedBridge.normalizer c.u N y := by
  classical
  have hex : ∃ p : WeightedBridge.Bridge N x, WeightedBridge.weight w p ≠ 0 := by
    by_contra! hn
    have hz := (WeightedBridge.normalizer_eq_zero_iff w N x).mpr hn
    exact hpos.ne' hz
  obtain ⟨p, hp⟩ := hex
  have hform (j : Fin N) : ∃ a : ℕ, p.val j = c.i + c.h * a :=
    c.hform _ (pos_iff_ne_zero.mpr ((Finset.prod_ne_zero_iff.mp hp) j (Finset.mem_univ j)))
  have hval (j : Fin N) : p.val j = c.i + c.h * ((p.val j - c.i) / c.h) := by
    obtain ⟨a, ha⟩ := hform j
    rw [ha, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ c.hh]
  let y := ∑ j, (p.val j - c.i) / c.h
  have hx : x = N * c.i + c.h * y := by
    calc
      x = ∑ j, p.val j := p.property.symm
      _ = ∑ j, (c.i + c.h * ((p.val j - c.i) / c.h)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact hval j
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
  refine ⟨y, hx, ?_⟩
  rw [← c.normalizer_expandBridge (N := N) (y := y), ← hx]
  exact hpos

set_option maxHeartbeats 2000000 in
/-- The compressed Brownian limit lifts to the original affine support lattice. -/
theorem bulkPathAt_expand (c : LatticeCompression w) {b : ℝ} (hb : InteriorTilt w b)
    (N x y : ℕ → ℕ)
    (hxy : ∀ j, x j = N j * c.i + c.h * y j)
    (hN : Tendsto N atTop atTop)
    (hpos : ∀ j, 0 < WeightedBridge.normalizer w (N j) (x j))
    (hu : ∀ j, 0 < WeightedBridge.normalizer c.u (N j) (y j))
    (hscale : ∀ᶠ j in atTop, 0 < (N j : ℝ) * tiltedVariance c.u (b ^ c.h))
    (hlim : Tendsto (fun j => bulkPathAt c.u (b ^ c.h) (N j) (y j) (hu j))
      atTop (𝓝 (BrownianD.bridgeD 1))) :
    Tendsto (fun j => bulkPathAt w b (N j) (x j) (hpos j)) atTop (𝓝 (BrownianD.bridgeD 1)) := by
  let S := fun j => positiveRowScale (Real.sqrt ((N j : ℝ) * tiltedVariance c.u (b ^ c.h)))
  let T := fun j => positiveRowScale (Real.sqrt ((N j : ℝ) * tiltedVariance w b))
  have hS (j : ℕ) : S j ≠ 0 := by
    dsimp only [S, positiveRowScale]
    split_ifs with h
    · exact h.ne'
    · exact one_ne_zero
  let F := fun j (a : WeightedBridge.Bridge (N j) (y j)) =>
    movingWalkPath (y j) (S j) (N j) (extendIncrements a.val)
  let G := fun j (a : WeightedBridge.Bridge (N j) (y j)) =>
    movingWalkPath (x j) (T j) (N j) (extendIncrements (c.expandBridge a).val)
  have hF (j : ℕ) : Function.Injective (F j) := movingWalkPath_bridge_injective (hS j)
  have hp : Tendsto (fun j => pmfProbability ((WeightedBridge.law c.u (N j) (y j) (hu j)).map (F j)))
      atTop (𝓝 (BrownianD.bridgeD 1)) := by
    refine hlim.congr fun j => ?_
    apply ProbabilityMeasure.toMeasure_injective
    let rowSpace : MeasurableSpace (WeightedBridge.Bridge (N j) (y j)) := ⊤
    exact PMF.toMeasure_map _ _ measurable_from_top
  let lukaBulkTransferMeasurable (j : ℕ) : MeasurableSpace (WeightedBridge.Bridge (N j) (y j)) := ⊤
  let lukaBulkTransferSingleton (j : ℕ) : MeasurableSingletonClass
    (WeightedBridge.Bridge (N j) (y j)) := ⟨fun _ => trivial⟩
  obtain ⟨η, X, hX, hXlaw, hη, hXconv⟩ := exists_bridgeCoupling
    (fun j => WeightedBridge.law c.u (N j) (y j) (hu j)) F hF hp
  let P : ProbabilityMeasure (unitInterval × C(unitInterval, ℝ)) := η
  have hV : 0 < tiltedVariance c.u (b ^ c.h) := by
    obtain ⟨j, hj⟩ := hscale.exists
    have hn : (0 : ℝ) < N j := by
      by_contra! hz
      have hn0 : (N j : ℝ) = 0 := le_antisymm hz (Nat.cast_nonneg _)
      rw [hn0, zero_mul] at hj
      exact hj.false
    exact (mul_pos_iff_of_pos_left hn).mp hj
  have hNV : Tendsto (fun j => (N j : ℝ) * tiltedVariance c.u (b ^ c.h)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hN).atTop_mul_const hV
  have hStop : Tendsto S atTop atTop := by
    apply Real.tendsto_sqrt_atTop.comp hNV |>.congr'
    filter_upwards [hscale] with j hj
    dsimp only [S]
    rw [positiveRowScale, ite_eq_left (Real.sqrt_pos.mpr hj)]
    rfl
  have hhR : (0 : ℝ) < c.h := by exact_mod_cast c.hh
  have hHS : Tendsto (fun j => (c.h : ℝ) * S j) atTop atTop := hStop.const_mul_atTop hhR
  have herr : TendstoUniformly (fun j t =>
      (c.i : ℝ) * (((maskGridIndex (N j) t).val : ℝ) - (N j : ℝ) * (t : ℝ)) /
        ((c.h : ℝ) * S j)) (fun _ => 0) atTop := by
    have hi := hHS.inv_tendsto_atTop.norm.const_mul (c.i : ℝ)
    simp only [norm_zero, mul_zero] at hi
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hi ε hε] with j hj t
    have hf := Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg (N j)) t.2.1)
    rw [Real.dist_eq, sub_zero] at hj
    rw [Real.dist_eq, zero_sub, abs_neg]
    calc
      |(c.i : ℝ) * (((maskGridIndex (N j) t).val : ℝ) - (N j : ℝ) * (t : ℝ)) /
          ((c.h : ℝ) * S j)| ≤ (c.i : ℝ) * |((c.h : ℝ) * S j)⁻¹| := by
        rw [abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ c.i by exact_mod_cast Nat.zero_le c.i),
          abs_inv]
        have hg : (c.i : ℝ) * |(((maskGridIndex (N j) t).val : ℝ) -
            (N j : ℝ) * (t : ℝ))| ≤ c.i := by
          simpa only [maskGridIndex, mul_one] using mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (c.i))
        exact div_le_div_of_nonneg_right hg (abs_nonneg _)
      _ < ε := by
        simpa only [Function.comp_apply, Pi.inv_apply, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show (0 : ℝ) ≤ c.i by exact_mod_cast Nat.zero_le c.i), abs_abs] using hj
  have hST : ∀ᶠ j in atTop, T j = (c.h : ℝ) * S j := by
    filter_upwards [hscale] with j hj
    have hwpos : 0 < (N j : ℝ) * tiltedVariance w b := by
      have hh2 : (0 : ℝ) < (c.h : ℝ) ^ 2 := sq_pos_of_pos hhR
      have heq : (N j : ℝ) * tiltedVariance w b =
          (c.h : ℝ) ^ 2 * ((N j : ℝ) * tiltedVariance c.u (b ^ c.h)) := by
        rw [c.tiltedVariance_pow hb]
        field_simp [hhR.ne']
      rw [heq]
      positivity
    dsimp only [T, S]
    rw [positiveRowScale, ite_eq_left (Real.sqrt_pos.mpr hwpos), positiveRowScale,
      ite_eq_left (Real.sqrt_pos.mpr hj)]
    have heq : (N j : ℝ) * tiltedVariance w b =
        (c.h : ℝ) ^ 2 * ((N j : ℝ) * tiltedVariance c.u (b ^ c.h)) := by
      rw [c.tiltedVariance_pow hb]
      field_simp [hhR.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hhR.le]
  have hG (j : ℕ) : Measurable (G j) := measurable_of_countable _
  have hpos' (j : ℕ) : 0 < WeightedBridge.normalizer w (N j) (N j * c.i + c.h * y j) := hxy j ▸ hpos j
  have hGl0 (j : ℕ) : P.map (G j ∘ X j) = bulkPathAt w b (N j) (N j * c.i + c.h * y j) (hpos' j) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (G j ∘ X j) (η : Measure _) = _
    rw [← Measure.map_map (hG j) (hX j), hXlaw j]
    let rowSpace : MeasurableSpace (WeightedBridge.Bridge (N j) (y j)) := ⊤
    let originalSpace : MeasurableSpace (WeightedBridge.Bridge (N j) (x j)) := ⊤
    let expandedSpace : MeasurableSpace (WeightedBridge.Bridge (N j) (N j * c.i + c.h * y j)) := ⊤
    change Measure.map (G j) (WeightedBridge.law c.u (N j) (y j) (hu j)).toMeasure =
      Measure.map (fun p : WeightedBridge.Bridge (N j) (N j * c.i + c.h * y j) =>
        movingWalkPath (N j * c.i + c.h * y j) (T j) (N j) (extendIncrements p.val))
        (WeightedBridge.law w (N j) (N j * c.i + c.h * y j) (hpos' j)).toMeasure
    let H := fun p : WeightedBridge.Bridge (N j) (N j * c.i + c.h * y j) =>
      movingWalkPath (N j * c.i + c.h * y j) (T j) (N j) (extendIncrements p.val)
    change Measure.map (G j) (WeightedBridge.law c.u (N j) (y j) (hu j)).toMeasure =
      Measure.map H (WeightedBridge.law w (N j) (N j * c.i + c.h * y j) (hpos' j)).toMeasure
    have hmap := congrArg PMF.toMeasure (c.map_expandBridge_law (hpos' j) (hu j))
    have hGH : G j = H ∘ c.expandBridge := by
      funext a
      dsimp only [G, H]
      rw [hxy j]
      rfl
    calc
      Measure.map (G j) (WeightedBridge.law c.u (N j) (y j) (hu j)).toMeasure =
          Measure.map (H ∘ c.expandBridge) (WeightedBridge.law c.u (N j) (y j) (hu j)).toMeasure := by
            rw [hGH]
      _ = Measure.map H (Measure.map c.expandBridge (WeightedBridge.law c.u (N j) (y j) (hu j)).toMeasure) :=
        (Measure.map_map (g := H) (f := c.expandBridge) (hG j) measurable_from_top).symm
      _ = _ := by
        have hmap' : Measure.map c.expandBridge (WeightedBridge.law c.u (N j) (y j) (hu j)).toMeasure =
            (WeightedBridge.law w (N j) (N j * c.i + c.h * y j) (hpos' j)).toMeasure := by
          rw [← PMF.toMeasure_map c.expandBridge _ measurable_from_top] at hmap
          exact hmap
        exact congrArg (Measure.map H) hmap'
  have hGl (j : ℕ) : P.map (G j ∘ X j) = bulkPathAt w b (N j) (x j) (hpos j) := by
    simpa only [hxy j] using hGl0 j
  have hηD : (η : Measure (unitInterval × C(unitInterval, ℝ))).map (ofContinuous ∘ Prod.snd) =
      (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_ofContinuous measurable_snd, hη, bridgeD_eq_map_continuous]
    rfl
  have hηD' : η.map (ofContinuous ∘ Prod.snd) = BrownianD.bridgeD 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hηD
  rw [← hηD']
  refine (BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto P
    (fun j => (hG j).comp (hX j)) (measurable_ofContinuous.comp measurable_snd) ?_).congr hGl
  filter_upwards [hXconv] with ω hω
  have hu := tendstoUniformly_of_tendsto_continuous hω
  have hsum := hu.add herr
  have hsum' : TendstoUniformly (fun n t =>
      (F n (X n ω)) t + (c.i : ℝ) * (((maskGridIndex (N n) t).val : ℝ) -
        (N n : ℝ) * (t : ℝ)) / ((c.h : ℝ) * S n)) (ofContinuous ω.2) atTop := by
    convert hsum using 1
    case e'_6 =>
      ext t
      simp only [ofContinuous, coe_mk, Pi.add_apply, add_zero]
  show Tendsto (fun n => G n (X n ω)) atTop (𝓝 (ofContinuous ω.2))
  apply tendsto_of_tendstoUniformly_path
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hsum' ε hε, hST] with j he hj t
  have heq : G j (X j ω) t = (F j (X j ω)) t +
      (c.i : ℝ) * (((maskGridIndex (N j) t).val : ℝ) - (N j : ℝ) * (t : ℝ)) /
        ((c.h : ℝ) * S j) := by
    dsimp only [G, F]
    rw [hj, hxy j]
    exact c.movingWalkPath_expandBridge_apply (X j ω) (S j) t
  rw [Real.dist_eq, heq]
  exact he t

end LatticeCompression

end BiconditionedTreesMaps.LukaBulk
