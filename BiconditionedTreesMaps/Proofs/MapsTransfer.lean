module

public import BiconditionedTreesMaps.Defs.MapsInvariance
public import BiconditionedTreesMaps.Proofs.MapsTransferSphere
public import BiconditionedTreesMaps.Proofs.MapsTransferSmallSizes

/-! The Brownian sphere limits in the small and large endpoint regimes. -/

public section

set_option autoImplicit false

open Filter
open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps

open MapsTransfer

private theorem maps_eventually_compatibleTail {q : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : MapSetup q n K) :
    ∃ J : ℕ, ∀ j ≥ J, 0 < K j ∧ K j < n j ∧ 0 < mapPartition q (n j) (K j) := by
  apply eventually_atTop.mp
  filter_upwards [h.vertices.eventually_gt_atTop 0, h.faces.eventually_gt_atTop 0,
    h.compatible] with j hK hF hZ
  exact ⟨hK, by omega, hZ⟩

/-- Theorem 5.2 (ii), from the transfer of Brownian degree data to the sphere. -/
theorem theorem_5_2_ii_of_transfer (B : MapLaw) (_hT : SphereTransfer B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (_hρ : 0 < mapRadius q) (_hq₁ : 0 < q 1) (_hq₂ : 0 < q 2)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 0)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((8 * (K j : ℝ) / 9) ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) := by
  obtain ⟨J, hJ⟩ := maps_eventually_compatibleTail _setup
  let u := fun j : ℕ => j + J
  have hu : Tendsto u atTop atTop := tendsto_add_atTop_nat J
  let m := fun j => n (u j) - 1
  let n' := fun j => m j + 1
  let K' := K ∘ u
  have hn (j : ℕ) : n' j = n (u j) := by
    have := (hJ (u j) (by dsimp [u]; omega)).2.1
    dsimp [n', m]
    omega
  have hrow (j : ℕ) : 0 < K' j ∧ K' j < n' j ∧ 0 < mapPartition q (n' j) (K' j) := by
    rw [hn]
    exact hJ (u j) (by dsimp [u]; omega)
  have hZ := fun j => (hrow j).2.2
  have h := compatibleLukaSizes_of_mapPartition q n' K'
    (fun j => (hrow j).1) (fun j => (hrow j).2.1) hZ
  have hK' : Tendsto K' atTop atTop := _setup.vertices.comp hu
  have hF : Tendsto (fun j => n' j - K' j) atTop atTop :=
    (_setup.faces.comp hu).congr fun j => by simp [K', hn]
  have hm : Tendsto m atTop atTop := by
    have hn0 := tendsto_atTop_mono (fun j => Nat.sub_le (n' j) (K' j)) hF
    exact (tendsto_sub_atTop_nat 1).comp hn0 |>.congr fun j => by simp [n']
  have hr : Tendsto (fun j => (K' j : ℝ) / ((m j : ℝ) + 1)) atTop (𝓝 0) :=
    (_hK.comp hu).congr fun j => by
      change ((K' j : ℝ) / (n (u j) : ℝ)) = _
      rw [← hn]
      simp [n']
  have hdata := smallEndpoint_brownianData_sizes q m K' h _hρ _hq₁ _hq₂ hm hK' hr
  have hb := brownianData_boltzmann_of_excursion
    (fun j => by have := (hrow j).1; have := (hrow j).2.1; omega) hZ h hdata
  have ht := _hT q n' K' hZ hK' hF
    (fun j => by have hk : (0 : ℝ) < K' j := by exact_mod_cast (hrow j).1
                 positivity) hb
  apply (tendsto_add_atTop_iff_nat J).mp
  refine ht.congr fun j => ?_
  rw [hn]
  change boltzmannMapLaw q (n (u j)) (K (u j)) _ = _
  congr 2
  change 4 * (2 * (K' j : ℝ)) / 9 = 8 * (K' j : ℝ) / 9
  ring

/-- Theorem 5.2 (ii). -/
theorem theorem_5_2_ii_proof (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K)
    (_hρ : 0 < mapRadius q) (_hq₁ : 0 < q 1) (_hq₂ : 0 < q 2)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 0)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((8 * (K j : ℝ) / 9) ^ (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_2_ii_of_transfer B (sphereTransfer_of_invariance _hIP) q n K _setup _hρ _hq₁ _hq₂ _hK

/-- Theorem 5.2 (iii), from the transfer of Brownian degree data to the sphere. -/
theorem theorem_5_2_iii_of_transfer (B : MapLaw) (_hT : SphereTransfer B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (ρ c α : ℝ)
    (_hρ : 0 < ρ) (_hradius : mapRadius q = ENNReal.ofReal ρ)
    (_hc : 0 < c) (_hα : 0 < α) (_hbounded : MapBoundedAwayFromPole q ρ)
    (_hpole : MapPole q ρ c α)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((4 * (1 + α) * (n j : ℝ) ^ 2 / (9 * α * ((n j : ℝ) - K j))) ^
        (-(1 : ℝ) / 4))) atTop (𝓝 B) := by
  obtain ⟨J, hJ⟩ := maps_eventually_compatibleTail _setup
  let u := fun j : ℕ => j + J
  have hu : Tendsto u atTop atTop := tendsto_add_atTop_nat J
  let n' := n ∘ u
  let K' := K ∘ u
  have hrow (j : ℕ) : 0 < K' j ∧ K' j < n' j ∧ 0 < mapPartition q (n' j) (K' j) :=
    hJ (u j) (by dsimp [u]; omega)
  have hZ := fun j => (hrow j).2.2
  have h := compatibleLukaSizes_of_mapPartition q n' K'
    (fun j => (hrow j).1) (fun j => (hrow j).2.1) hZ
  have hF : Tendsto (fun j => n' j - K' j) atTop atTop := _setup.faces.comp hu
  have hdata := largeEndpoint_brownianData q n' K' h _hρ _hradius _hc _hα
    _hbounded _hpole _setup.nondigon hF (_hK.comp hu)
  have hb := brownianData_boltzmann_of_excursion
    (fun j => by have := (hrow j).1; have := (hrow j).2.1; omega) hZ h hdata
  let w (j : ℕ) := (1 + α) * (n' j : ℝ) ^ 2 / (α * ((n' j - K' j : ℕ) : ℝ))
  have hw (j : ℕ) : 0 < w j := by
    have hF0 : (0 : ℝ) < ((n' j - K' j : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (hrow j).2.1
    have hn0 : (0 : ℝ) < n' j := by
      exact_mod_cast (show 0 < n' j by have := (hrow j).2.1; omega)
    dsimp [w]
    positivity
  have ht := _hT q n' K' hZ (_setup.vertices.comp hu) hF hw hb
  apply (tendsto_add_atTop_iff_nat J).mp
  refine ht.congr fun j => ?_
  congr 2
  change 4 * ((1 + α) * (n' j : ℝ) ^ 2 / (α * ((n' j - K' j : ℕ) : ℝ))) / 9 =
    4 * (1 + α) * (n' j : ℝ) ^ 2 / (9 * α * ((n' j : ℝ) - K' j))
  rw [Nat.cast_sub (hrow j).2.1.le]
  have hk : (K' j : ℝ) < n' j := by exact_mod_cast (hrow j).2.1
  field_simp [_hα.ne', (sub_pos.mpr hk).ne']

/-- Theorem 5.2 (iii). -/
theorem theorem_5_2_iii_proof (B : MapLaw) (_hIP : MapInvariancePrinciple B)
    (q : ℕ → ℝ≥0) (n K : ℕ → ℕ) (_setup : MapSetup q n K) (ρ c α : ℝ)
    (_hρ : 0 < ρ) (_hradius : mapRadius q = ENNReal.ofReal ρ)
    (_hc : 0 < c) (_hα : 0 < α) (_hbounded : MapBoundedAwayFromPole q ρ)
    (_hpole : MapPole q ρ c α)
    (_hK : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    Tendsto (fun j => boltzmannMapLaw q (n j) (K j)
      ((4 * (1 + α) * (n j : ℝ) ^ 2 / (9 * α * ((n j : ℝ) - K j))) ^
        (-(1 : ℝ) / 4))) atTop (𝓝 B) :=
  theorem_5_2_iii_of_transfer B (sphereTransfer_of_invariance _hIP) q n K _setup ρ c α _hρ _hradius _hc _hα _hbounded _hpole _hK

end BiconditionedTreesMaps
