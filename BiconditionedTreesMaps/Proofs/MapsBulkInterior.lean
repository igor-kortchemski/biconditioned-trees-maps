module

public import BiconditionedTreesMaps.Proofs.MapsBulkMoments

/-! The Brownian sphere limit at a bulk vertex proportion. -/

public section

set_option autoImplicit false

open Filter Set BGW.Probability.BridgeConvergence
open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps

open MapsTransfer MapsBulk LukaBulk BulkLLT

private theorem mobileTheta_support_iff {q : ℕ → ℝ≥0} {k : ℕ} (hk : 0 < k) :
    0 < mapMobileTheta q k ↔ 0 < q k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hc : (0 : ℝ≥0) < (Nat.choose (2 * (k + 1) - 1) k : ℕ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ 2 * (k + 1) - 1 by omega)
  simp [mapMobileTheta, mul_pos_iff_of_pos_left hc]

private theorem shifted_spanOne {q : ℕ → ℝ≥0} (hs : MapSpanOne q) :
    WeightSpanOne (nonnegativeLukaWeights (mapMobileTheta q)) := by
  intro d a hd
  by_cases hb : 1 < d
  · obtain ⟨u, v, hu, hv, hqu, hqv, hne⟩ := hs d hb
    have hu' := hd (u - 1) (by
      simpa [nonnegativeLukaWeights, Nat.sub_add_cancel hu] using (mobileTheta_support_iff hu).mpr hqu)
    have hv' := hd (v - 1) (by
      simpa [nonnegativeLukaWeights, Nat.sub_add_cancel hv] using (mobileTheta_support_iff hv).mpr hqv)
    have hh := dvd_sub hu' hv'
    rw [Nat.cast_sub hu, Nat.cast_sub hv] at hh
    have hdiff : (d : ℤ) ∣ (u : ℤ) - (v : ℤ) := by
      convert hh using 1
      ring
    have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdiff)
    exact (hne (by exact_mod_cast he)).elim
  · have hd0 : d ≠ 0 := by
      intro hz
      subst d
      -- A zero lattice divisor would force all positive shifted indices to coincide.
      obtain ⟨u, v, hu, hv, hqu, hqv, hne⟩ := hs 2 (by decide)
      have h₁ := hd (u - 1) (by
        simpa [nonnegativeLukaWeights, Nat.sub_add_cancel hu] using (mobileTheta_support_iff hu).mpr hqu)
      have h₂ := hd (v - 1) (by
        simpa [nonnegativeLukaWeights, Nat.sub_add_cancel hv] using (mobileTheta_support_iff hv).mpr hqv)
      simp only [Nat.cast_zero, zero_dvd_iff] at h₁ h₂
      have huv : u = v := by omega
      exact hne (by rw [huv])
    have : d = 1 := by omega
    simp [this]

/-- Theorem 5.2 (i), from the transfer of Brownian degree data to the sphere. -/
theorem theorem_5_2_i_of_transfer (B : MapLaw) (_hT : SphereTransfer B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (τ : ℝ)
    (_hρ : 0 < mapRadius q)
    (_hτ₀ : 1 - 1 / (mapMinDegree q : ℝ) < τ) (_hτρ : τ < mapAUpper q)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    (∃ b : ℝ, MapInterior q b ∧ mapA q b = τ) ∧
    ∀ b : ℝ, MapInterior q b → mapA q b = τ →
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        ((4 * b * deriv (deriv (mapGeneratingReal q)) b * (n j : ℝ) /
          (9 * deriv (mapGeneratingReal q) b)) ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) := by
  let θ := mapMobileTheta q
  have h0 : 0 < θ 0 := by simp [θ, mapMobileTheta]
  have hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < θ k := by
    obtain ⟨k, hk, hq⟩ := _setup.nondigon
    exact ⟨k, hk, (mobileTheta_support_iff (by omega)).mpr hq⟩
  have hmin : lukaMinPositiveDegree θ = mapMinDegree q := by
    unfold lukaMinPositiveDegree mapMinDegree
    congr 1
    ext k
    exact and_congr_right fun hk => mobileTheta_support_iff hk
  have hτ₀ : 1 - 1 / (lukaMinPositiveDegree θ : ℝ) < τ := hmin.symm ▸ _hτ₀
  have hτρ : ENNReal.ofReal τ < lukaLeafRateUpper θ := by
    obtain ⟨r, hr, hrρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp _hρ
    have hi : MapInterior q (r : ℝ) := ⟨by exact_mod_cast hr, by simpa using hrρ⟩
    have hn : (mapA q '' {x | MapInterior q x}).Nonempty := ⟨_, ⟨r, hi, rfl⟩⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, hta⟩ := exists_lt_of_lt_csSup hn _hτρ
    have ha' := interior_iff.mp ha
    rw [(interior_identities ha').1] at hta
    have hle : ENNReal.ofReal (lukaLeafRate θ a) ≤ lukaLeafRateUpper θ :=
      le_iSup (fun b : {b : ℝ // InteriorTilt θ b} => ENNReal.ofReal (lukaLeafRate θ b.val)) ⟨a, ha'⟩
    have hτ : 0 ≤ τ := ge_of_tendsto _hK (Eventually.of_forall fun _ => by positivity)
    exact ((ENNReal.ofReal_lt_ofReal_iff (hτ.trans_lt hta)).mpr hta).trans_le hle
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j ≥ J,
      0 < K j ∧ K j < n j ∧ 0 < mapPartition q (n j) (K j) := by
    apply eventually_atTop.mp
    filter_upwards [_setup.vertices.eventually_gt_atTop 0, _setup.faces.eventually_gt_atTop 0,
      _setup.compatible] with j hK hF hZ
    exact ⟨hK, by omega, hZ⟩
  let u := fun j : ℕ => j + J
  have hu : Tendsto u atTop atTop := tendsto_add_atTop_nat J
  let N := n ∘ u
  let H := K ∘ u
  have hrow (j : ℕ) : 0 < H j ∧ H j < N j ∧ 0 < mapPartition q (N j) (H j) :=
    hJ (u j) (by dsimp [u]; omega)
  have hn (j : ℕ) : 2 ≤ N j := by have := (hrow j).1; have := (hrow j).2.1; omega
  let hZ (j : ℕ) := (hrow j).2.2
  have h := compatibleLukaSizes_of_mapPartition q N H
    (fun j => (hrow j).1) (fun j => (hrow j).2.1) hZ
  have hF : Tendsto (fun j => N j - H j) atTop atTop := _setup.faces.comp hu
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun _ => Nat.sub_le _ _) hF
  obtain ⟨b, hb, hleaf, hpath, hsquare⟩ := theorem_4_3_i_proof θ N H h τ hN
    ((radius_eq q) ▸ _hρ) h0 hbranch hτ₀ hτρ (_hK.comp hu)
  have hAb : mapA q b = τ := (interior_identities hb).1.trans hleaf
  refine ⟨⟨b, interior_iff.mpr hb, hAb⟩, ?_⟩
  intro a ha hAa
  have ha' := interior_iff.mp ha
  have hleafa : lukaLeafRate θ a = τ := (interior_identities ha').1.symm.trans hAa
  obtain ⟨ht0, ht1⟩ := bulkTau_pos_lt θ τ h0 hbranch hτ₀ hτρ
  have heq : tiltMean (nonnegativeLukaWeights θ) a = tiltMean (nonnegativeLukaWeights θ) b :=
    (tiltMean_nonnegativeLukaWeights_of_leafRate θ ha' h0 hbranch hleafa ht0 ht1).trans
      (tiltMean_nonnegativeLukaWeights_of_leafRate θ hb h0 hbranch hleaf ht0 ht1).symm
  have has := (interiorTilt_shift_iff θ 1 a).mpr ha'
  have hbs := (interiorTilt_shift_iff θ 1 b).mpr hb
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | he | hgt
    · exact ((tiltMean_strictMono (shifted_spanOne _setup.spanOne) has.1 hbs.1 hlt hbs.2).ne heq).elim
    · exact he
    · exact ((tiltMean_strictMono (shifted_spanOne _setup.spanOne) hbs.1 has.1 hgt has.2).ne heq.symm).elim
  subst a
  let C := (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b
  let w (j : ℕ) := (N j : ℝ) * C
  have hw (j : ℕ) : w j = (N j : ℝ) * (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b := by
    dsimp [w, C]
    rw [mul_div_assoc]
  have hwfun : w = fun j => (N j : ℝ) * (tiltedRawSecond θ b - tiltMean θ b) / tiltMean θ b := funext hw
  rw [← hwfun] at hpath hsquare
  obtain ⟨j, hj⟩ := hsquare.1.exists
  have hC : 0 < C := (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (by have := hn j; omega))).mp hj
  have hwTop : Tendsto w atTop atTop := (tendsto_natCast_atTop_atTop.comp hN).atTop_mul_const hC
  have hdata := brownianData_of_lukaLimits h hwTop hpath hsquare
  have hbm := brownianData_boltzmann_of_excursion hn hZ h hdata
  have ht := _hT q N H hZ (_setup.vertices.comp hu) hF
    (fun j => mul_pos (Nat.cast_pos.mpr (by have := hn j; omega)) hC) hbm
  apply (tendsto_add_atTop_iff_nat J).mp
  refine ht.congr fun j => ?_
  congr 2
  change 4 * ((N j : ℝ) * C) / 9 =
    4 * b * deriv (deriv (mapGeneratingReal q)) b * (N j : ℝ) / (9 * deriv (mapGeneratingReal q) b)
  rw [show C = _ from (interior_identities hb).2]
  ring

/-- Theorem 5.2 (i). -/
theorem theorem_5_2_i_proof (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (τ : ℝ)
    (_hρ : 0 < mapRadius q)
    (_hτ₀ : 1 - 1 / (mapMinDegree q : ℝ) < τ) (_hτρ : τ < mapAUpper q)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 τ)) :
    (∃ b : ℝ, MapInterior q b ∧ mapA q b = τ) ∧
    ∀ b : ℝ, MapInterior q b → mapA q b = τ →
      Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
        ((4 * b * deriv (deriv (mapGeneratingReal q)) b * (n j : ℝ) /
          (9 * deriv (mapGeneratingReal q) b)) ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_2_i_of_transfer B (sphereTransfer_of_invariance _hIP) q n K _setup τ _hρ _hτ₀ _hτρ _hK

end BiconditionedTreesMaps
