module

public import BiconditionedTreesMaps.Proofs.MapsBulkInterior
import BiconditionedTreesMaps.Proofs.MapsExample
import BiconditionedTreesMaps.Proofs.MapsStableGaussian
import BGW.LocallyFinite.LeafOnlyTree
import BGW.RandomMaps.MapComputation

/-! The three scale comparisons for the uniform map law. -/

public section

set_option autoImplicit false

open BGW BGW.PlaneTree BGW.RandomMaps BGW.Probability.BridgeConvergence Filter Set
open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps

open MapsTransfer MapsStable

namespace MapsBulk

private theorem uniform_partition_pos {n K : ℕ} (hK : 0 < K) (hn : K < n) :
    0 < mapPartition uniformMapWeights n K := by
  classical
  have ht (s : ℕ) : ∃ t : PlaneTree, t.size = K + 1 + s ∧ t.degreeCount 0 = K := by
    induction s with
    | zero =>
      refine ⟨leafStar K, ?_, ?_⟩
      · simp [leafStar, size_node, Nat.add_comm]
      · simp only [degreeCount_zero_leafStar, max_eq_right (show 1 ≤ K from hK)]
    | succ s ih =>
      obtain ⟨t, hsize, hleaves⟩ := ih
      refine ⟨PlaneTree.node [t], ?_, ?_⟩
      · simp [size_node, hsize]; omega
      · simpa [degreeCount, degrees_node] using hleaves
  obtain ⟨t, htN, htK⟩ := ht (n - (K + 1))
  let L : WellLabelledPlaneTree :=
    { tree := t
      label := fun _ => 0
      label_root := rfl
      label_first := by intros; omega
      label_step := by intros; omega
      label_last := by intros; rfl }
  let T : LabelledMobileCell n K := ⟨L, by change t.size = n; omega, htK⟩
  let M := bdgjsMap (show 2 ≤ n by omega) T false
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective M.val
  have hv : unpointedVertexCount (OrientedRootedBipartiteMap.ofRaw R.forgetPoint) = K + 1 := by
    have hh := M.property
    rw [← hR, orientedVertexCount_ofRaw] at hh
    rwa [unpointedVertexCount_ofRaw, RawOrientedPointedMap.forgetPoint_rotation]
  let M' := (mapsRootedCellEquivBGW n K).symm ⟨_, hv⟩
  unfold mapPartition
  apply Finset.sum_pos' (fun _ _ => zero_le)
  exact ⟨M', Finset.mem_univ _, by rw [orientedRootedMapWeight_uniform]; norm_num⟩

private theorem uniform_setup {n K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hF : Tendsto (fun j => n j - K j) atTop atTop) : MapSetup uniformMapWeights n K := by
  refine ⟨⟨2, le_rfl, by norm_num [uniformMapWeights]⟩, ?_, hK, hF, ?_⟩
  · intro d hd
    refine ⟨1, d, by omega, by omega, by norm_num [uniformMapWeights],
      by norm_num [uniformMapWeights], ?_⟩
    rw [Nat.mod_eq_of_lt hd, Nat.mod_self]
    decide
  · filter_upwards [hK.eventually_gt_atTop 0, hF.eventually_gt_atTop 0] with j hj hfj
    exact uniform_partition_pos hj (Nat.sub_pos_iff_lt.mp hfj)

private theorem uniform_min : mapMinDegree uniformMapWeights = 1 :=
  example_5_1_proof.1

private theorem ennreal_quarter : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_one]
  norm_num

private theorem uniform_upper_ge : 1 ≤ mapAUpper uniformMapWeights := by
  have hbound : BddAbove (mapA uniformMapWeights '' {z | MapInterior uniformMapWeights z}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    have hb' := interior_iff.mp hb
    rw [(interior_identities hb').1,
      LukaBulk.lukaLeafRate_eq_mean_odds _ hb' (by simp [mapMobileTheta])
        ⟨2, le_rfl, by norm_num [mapMobileTheta, uniformMapWeights]⟩]
    have hpos := LukaBulk.tiltMean_pos_of_positive_support
      ((BulkLLT.interiorTilt_shift_iff _ 1 b).mpr hb')
      ⟨1, by decide, by norm_num [nonnegativeLukaWeights, mapMobileTheta, uniformMapWeights]⟩
    change 0 < tiltMean (nonnegativeLukaWeights (mapMobileTheta uniformMapWeights)) b at hpos
    exact (div_le_one (by linarith)).mpr (by linarith)
  by_contra! h
  let x := (max 0 (mapAUpper uniformMapWeights) + 1) / 2
  have hx : 0 < x ∧ x < 1 ∧ mapAUpper uniformMapWeights < x := by
    dsimp [x]
    have h1 := le_max_left (0 : ℝ) (mapAUpper uniformMapWeights)
    have h2 := le_max_right (0 : ℝ) (mapAUpper uniformMapWeights)
    have h3 := max_lt (by norm_num : (0 : ℝ) < 1) h
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨b, hb, hbρ, hA⟩ := (example_5_1_proof.2.2.2.2.1 x hx.1 hx.2.1).1
  have hb' : MapInterior uniformMapWeights b := by
    refine ⟨hb, ?_⟩
    rw [example_5_1_proof.2.1]
    rw [← ennreal_quarter]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hbρ
  exact hx.2.2.not_ge (hA ▸ le_csSup hbound ⟨b, hb', rfl⟩)

private noncomputable def uniformFactor (x : ℝ) : ℝ :=
  (3 + x + Real.sqrt ((1 - x) * (9 - x))) / 12

private theorem continuous_uniformFactor : Continuous uniformFactor := by
  unfold uniformFactor
  fun_prop

private theorem uniformFactor_zero : uniformFactor 0 = 1 / 2 := by
  have he : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [uniformFactor, he]

private theorem uniformScale_eq (x : ℝ) :
    uniformMapScaleFunction x = (1 - x) * uniformFactor x / x := by
  unfold uniformMapScaleFunction uniformFactor
  push_cast
  ring

private theorem uniformLimit_of_ratio {B : MapLaw} (hT : SphereTransfer B)
    {n K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hF : Tendsto (fun j => n j - K j) atTop atTop)
    (hsize : ∀ j, 0 < K j ∧ K j < n j)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1)
    (hx : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    Tendsto (fun j => uniformMapLaw (n j) (K j)
      ((9 * uniformMapScaleFunction ((K j : ℝ) / n j) / (4 * n j)) ^
        (1 / 4 : ℝ))) atTop (𝓝 B) := by
  let q := uniformMapWeights
  let x (j : ℕ) := (K j : ℝ) / n j
  let S := uniformMapScaleFunction
  let w (j : ℕ) := 4 * (n j : ℝ) / (9 * S (x j))
  have hnr (j : ℕ) : (0 : ℝ) < n j := by exact_mod_cast (show 0 < n j by have := (hsize j).2; omega)
  have hkr (j : ℕ) : (0 : ℝ) < K j := by exact_mod_cast (hsize j).1
  have hklt (j : ℕ) : (K j : ℝ) < n j := by exact_mod_cast (hsize j).2
  have hxp (j : ℕ) : 0 < x j := div_pos (hkr j) (hnr j)
  have hxlt (j : ℕ) : x j < 1 := (div_lt_one (hnr j)).mpr (hklt j)
  have hS (j : ℕ) : 0 < S (x j) := uniformMapScaleFunction_pos (hxp j) (hxlt j)
  have hw (j : ℕ) : 0 < w j := by exact div_pos (mul_pos (by norm_num) (hnr j)) (mul_pos (by norm_num) (hS j))
  have hsetup : MapSetup q n K := uniform_setup hK hF
  suffices hh : Tendsto (fun j => boltzmannMapLaw q (n j) (K j) (w j ^ (-(1 : ℝ) / 4)))
      atTop (𝓝 B) by
    refine hh.congr fun j => ?_
    have he : (w j)⁻¹ = 9 * S (x j) / (4 * n j) := by dsimp [w]; rw [inv_div]
    change boltzmannMapLaw q (n j) (K j) (w j ^ (-(1 : ℝ) / 4)) =
      boltzmannMapLaw q (n j) (K j) ((9 * S (x j) / (4 * n j)) ^ (1 / 4 : ℝ))
    rw [show -(1 : ℝ) / 4 = -(1 / 4) by ring, Real.rpow_neg_eq_inv_rpow, he]
  have htransfer {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
      (hr : Tendsto (fun j => w j / v j) atTop (𝓝 1))
      (h : Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        (v j ^ (-(1 : ℝ) / 4))) atTop (𝓝 B)) :
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j) (w j ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
    tendsto_boltzmannMapLaw_rpow_of_ratio q n K hsetup.compatible
      (Eventually.of_forall hv) (Eventually.of_forall hw) hr h
  rcases eq_or_lt_of_le hτ.1 with hτ0 | hτ0
  · subst τ
    apply htransfer (v := fun j => 8 * (K j : ℝ) / 9) (fun j => by have := hkr j; positivity) ?_
      (theorem_5_2_ii_of_transfer B hT q n K hsetup uniformMapRadius_pos
        (by norm_num [q, uniformMapWeights]) (by norm_num [q, uniformMapWeights]) hx)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hx).mul
        (continuous_uniformFactor.continuousAt.tendsto.comp hx) |>.const_mul 2)
      (by norm_num [uniformFactor_zero])
    have hh : (1 : ℝ) / (2 * ((1 - 0) * uniformFactor 0)) = 1 := by norm_num [uniformFactor_zero]
    rw [hh] at hlim
    refine hlim.congr fun j => ?_
    change 1 / (2 * ((1 - x j) * uniformFactor (x j))) = w j / (8 * (K j : ℝ) / 9)
    have hA : (1 - x j) * uniformFactor (x j) = S (x j) * x j := by
      change _ = uniformMapScaleFunction (x j) * x j
      rw [uniformScale_eq, div_mul_cancel₀ _ (hxp j).ne']
    rw [hA]
    dsimp [w, x]
    field_simp [(hnr j).ne', (hkr j).ne', (hS j).ne']
    ring
  · rcases eq_or_lt_of_le hτ.2 with hτ1 | hτ1
    · subst τ
      apply htransfer (v := fun j => 4 * (1 + (1 / 2 : ℝ)) * (n j : ℝ)^2 /
          (9 * (1 / 2 : ℝ) * ((n j : ℝ) - K j))) (fun j => by
            have := sub_pos.mpr (hklt j); have := hnr j; positivity) ?_
        (theorem_5_2_iii_of_transfer B hT q n K hsetup (1 / 4) (1 / 4) (1 / 2)
          (by norm_num) (by rw [example_5_1_proof.2.1, ennreal_quarter]) (by norm_num)
          (by norm_num) example_5_1_proof.2.2.2.2.2.1 example_5_1_proof.2.2.2.2.2.2 hx)
      have hh := hx.div ((continuous_uniformFactor.continuousAt.tendsto.comp hx).const_mul 3)
        (by norm_num [uniformFactor])
      have h1 : (1 : ℝ) / (3 * uniformFactor 1) = 1 := by norm_num [uniformFactor]
      rw [h1] at hh
      refine hh.congr fun j => ?_
      change x j / (3 * uniformFactor (x j)) =
        w j / (4 * (1 + (1 / 2 : ℝ)) * (n j : ℝ)^2 / (9 * (1 / 2 : ℝ) * ((n j : ℝ) - K j)))
      have hA : (1 - x j) * uniformFactor (x j) = S (x j) * x j := by
        change _ = uniformMapScaleFunction (x j) * x j
        rw [uniformScale_eq, div_mul_cancel₀ _ (hxp j).ne']
      have hfactor : uniformFactor (x j) ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hA
        exact (mul_pos (hS j) (hxp j)).ne' hA.symm
      have hA' : ((n j : ℝ) - K j) * uniformFactor (x j) = S (x j) * K j := by
        have hn := (hnr j).ne'
        dsimp [x] at hA
        field_simp [hn] at hA
        nlinarith
      change ((K j : ℝ) / n j) / (3 * uniformFactor (x j)) = _
      dsimp [w]
      field_simp [(hnr j).ne', (hS j).ne', hfactor, (sub_pos.mpr (hklt j)).ne']
      linear_combination -3 * hA'
    · have hSτ := uniformMapScaleFunction_pos hτ0 hτ1
      obtain ⟨hb, hbulk⟩ := theorem_5_2_i_of_transfer B hT q n K hsetup τ uniformMapRadius_pos
        (by simpa only [q, uniform_min, Nat.cast_one, div_one, sub_self] using hτ0)
        (hτ1.trans_le uniform_upper_ge) hx
      obtain ⟨b, hb, hAb⟩ := hb
      have hbρ : b < (1 / 4 : ℝ) := by
        have hr := hb.2
        rw [example_5_1_proof.2.1] at hr
        rw [← ennreal_quarter] at hr
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hr
      have hSval := (example_5_1_proof.2.2.2.2.1 τ hτ0 hτ1).2 b hb.1 hbρ hAb
      let v (j : ℕ) := 4 * (n j : ℝ) / (9 * S τ)
      apply htransfer (v := v) (fun j => by dsimp [v]; have := hnr j; positivity) ?_ ?_
      · have hs : Tendsto (fun j => S (x j)) atTop (𝓝 (S τ)) := by
          simp_rw [S, uniformScale_eq]
          exact (((tendsto_const_nhds (x := (1 : ℝ))).sub hx).mul
            (continuous_uniformFactor.continuousAt.tendsto.comp hx)).div hx hτ0.ne'
        have hh := (tendsto_const_nhds (x := S τ)).div hs hSτ.ne'
        rw [div_self hSτ.ne'] at hh
        refine hh.congr fun j => ?_
        dsimp [w, v]
        field_simp [(hnr j).ne', hSτ.ne', (hS j).ne']
      · refine (hbulk b hb hAb).congr fun j => ?_
        congr 2
        have hSd : S τ ≠ 0 := hSτ.ne'
        change S τ = deriv (mapGeneratingReal q) b /
          (b * deriv (deriv (mapGeneratingReal q)) b) at hSval
        have hD₁ : deriv (mapGeneratingReal q) b ≠ 0 := by
          intro hzero
          rw [hzero, zero_div] at hSval
          exact hSd hSval
        have hD₂ : b * deriv (deriv (mapGeneratingReal q)) b ≠ 0 := by
          intro hzero
          rw [hzero, div_zero] at hSval
          exact hSd hSval
        dsimp [v]
        rw [hSval]
        field_simp [hD₁, hD₂]

end MapsBulk
/-- Theorem 1.2, from the transfer of Brownian degree data to the sphere. -/
theorem theorem_1_2_of_transfer (B : MapLaw) (_hT : SphereTransfer B) (n K : ℕ → ℕ)
    (_hK : Tendsto K atTop atTop) (_hF : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => uniformMapLaw (n j) (K j)
      ((9 * uniformMapScaleFunction ((K j : ℝ) / n j) / (4 * n j)) ^
        (1 / 4 : ℝ))) atTop (𝓝 B) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((_hK.eventually_gt_atTop 0).and (_hF.eventually_gt_atTop 0))
  apply (tendsto_add_atTop_iff_nat J).mp
  apply tendsto_of_subseq_tendsto
  intro u hu
  let f := fun j => u j + J
  have hf : Tendsto f atTop atTop := (tendsto_add_atTop_nat J).comp hu
  have hsize (j : ℕ) : 0 < K (f j) ∧ K (f j) < n (f j) := by
    obtain ⟨h₁, h₂⟩ := hJ (f j) (by dsimp [f]; omega)
    exact ⟨h₁, by omega⟩
  have hmem (j : ℕ) : (K (f j) : ℝ) / n (f j) ∈ Icc (0 : ℝ) 1 := by
    have hk : (K (f j) : ℝ) < n (f j) := by exact_mod_cast (hsize j).2
    exact ⟨by positivity, (div_le_one ((Nat.cast_nonneg _).trans_lt hk)).mpr hk.le⟩
  obtain ⟨τ, hτ, v, hv, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hfv := hf.comp hv.tendsto_atTop
  exact ⟨v, MapsBulk.uniformLimit_of_ratio _hT (_hK.comp hfv) (_hF.comp hfv)
    (fun j => hsize (v j)) hτ hlim⟩

/-- Theorem 1.2. -/
theorem theorem_1_2_proof (B : MapLaw) (_hIP : MapInvariancePrinciple B) (n K : ℕ → ℕ)
    (_hK : Tendsto K atTop atTop) (_hF : Tendsto (fun j => n j - K j) atTop atTop) :
    Tendsto (fun j => uniformMapLaw (n j) (K j)
      ((9 * uniformMapScaleFunction ((K j : ℝ) / n j) / (4 * n j)) ^
        (1 / 4 : ℝ))) atTop (𝓝 B) :=
  theorem_1_2_of_transfer B (sphereTransfer_of_invariance _hIP) n K _hK _hF

end BiconditionedTreesMaps
