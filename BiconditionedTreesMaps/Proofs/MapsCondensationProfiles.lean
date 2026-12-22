module

public import BiconditionedTreesMaps.Proofs.MapsCondensationData
public import BiconditionedTreesMaps.Proofs.MapsCondensationReroot

/-! CRT convergence for deterministic all-face profiles with a dominant face. -/

public section

set_option autoImplicit false

open BGW.MetricMeasure Filter
open scoped Topology NNReal

namespace BiconditionedTreesMaps.MapsCondensation

open MapsTransfer

/-- A realized profile with a nondigon remaining after deletion of its largest face
can be used as a boundary row with that largest face on the boundary. -/
theorem exists_largestBoundaryRow {n K : ℕ} (d : RealizedProfile n K)
    (h : ∃ t : Multiset ℕ, d.val = d.val.sup ::ₘ t ∧ ∃ k ∈ t, 2 ≤ k) :
    ∃ a : BoundaryRow (n - K - 1), a.perimeterHalf = d.val.sup ∧
      d.val = a.perimeterHalf ::ₘ a.inner ∧ n = 1 + a.perimeterHalf + a.inner.sum ∧
      K = a.verticesSubOne := by
  obtain ⟨M, hM⟩ := d.property
  obtain ⟨p, inner, hp, hall, _, hprof, hsum, hcard⟩ := exists_innerProfile M
  change mapHalfDegrees M.val = d.val at hM
  rw [hM] at hprof
  obtain ⟨t, ht, ht₂⟩ := h
  have hpos (k : ℕ) (hk : k ∈ d.val) : 0 < k := by
    rw [hprof, Multiset.mem_cons] at hk
    rcases hk with rfl | hk
    · exact hp
    · exact hall k hk
  have hmem {k : ℕ} (hk : k ∈ d.val.sup ::ₘ t) : k ∈ d.val := by
    exact ht.symm ▸ hk
  have hsup := hpos d.val.sup (hmem (Multiset.mem_cons_self _ _))
  have htpos (k : ℕ) (hk : k ∈ t) : 0 < k :=
    hpos k (hmem (Multiset.mem_cons_of_mem hk))
  have hc : t.card = n - K - 1 := by
    have hh := congrArg Multiset.card (ht.symm.trans hprof)
    simp only [Multiset.card_cons] at hh
    omega
  have hs : d.val.sup + t.sum = n - 1 := by
    have hh := congrArg Multiset.sum (ht.symm.trans hprof)
    simp only [Multiset.sum_cons] at hh
    omega
  let a : BoundaryRow (n - K - 1) :=
    ⟨d.val.sup, hsup, t, hc, htpos, ht₂, boundaryMapFiber_nonempty _ _ hsup htpos⟩
  have hcard' : t.card + 1 = n - K := by omega
  obtain ⟨hn, hK⟩ := sizes_eq_of_rootedProfile M hs hcard'
  exact ⟨a, rfl, ht, hn, by simpa only [BoundaryRow.verticesSubOne, a, hc] using hK⟩

/-- The uniform all-face profile laws converge to the CRT when the largest face
accounts for the asymptotic factorial moment and the remaining profile contains a nondigon. -/
theorem tree_uniformProfile {B : MapLaw} (hIP : MapInvariancePrinciple B)
    {n K : ℕ → ℕ} (d : (j : ℕ) → RealizedProfile (n j) (K j))
    (hK : Tendsto K atTop atTop) (hF : Tendsto (fun j => n j - K j) atTop atTop)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hsTop : Tendsto s atTop atTop)
    (hD : Tendsto (fun j => (((d j).val.sup : ℝ) - 1) / s j) atTop (𝓝 1))
    (hQ : Tendsto (fun j => (((d j).val.sup : ℝ) - 1)^2 /
      (profileMoment (d j).val + 1)) atTop (𝓝 1))
    (hex : ∀ᶠ j in atTop, ∃ t : Multiset ℕ, (d j).val = (d j).val.sup ::ₘ t ∧
      ∃ k ∈ t, 2 ≤ k) :
    Tendsto (fun j => scaledProfileLaw (d j) (Real.sqrt (2 * s j))⁻¹
      (by have := hs j; positivity)) atTop (𝓝 crtLaw) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (hex.and ((tendsto_atTop.1 hF) 2))
  apply (tendsto_add_atTop_iff_nat J).mp
  have hshift := tendsto_add_atTop_nat J
  let m j := n (j + J) - K (j + J) - 2
  have hm (j : ℕ) : m j + 1 = n (j + J) - K (j + J) - 1 := by
    have hh := (hJ (j + J) (by omega)).2
    dsimp [m]
    omega
  have ha (j : ℕ) : ∃ a : BoundaryRow (m j + 1), a.perimeterHalf = (d (j + J)).val.sup ∧
      (d (j + J)).val = a.perimeterHalf ::ₘ a.inner ∧
      n (j + J) = 1 + a.perimeterHalf + a.inner.sum ∧ K (j + J) = a.verticesSubOne := by
    rw [hm j]
    exact exists_largestBoundaryRow (d (j + J)) (hJ (j + J) (by omega)).1
  choose a hp ha hn haK using ha
  have hT : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [tendsto_atTop.1 (hF.comp hshift) (k + 2)] with j hj
    change k + 2 ≤ n (j + J) - K (j + J) at hj
    dsimp [m]
    omega
  have hg : Tendsto (fun j => (a j).verticesSubOne) atTop atTop :=
    (hK.comp hshift).congr fun j => haK j
  have hInv := tendsto_inv_atTop_zero.comp hsTop
  have hp0 : Tendsto (fun j => (d j).val.sup / s j) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (hD.add hInv).congr (fun j => by
        change (((d j).val.sup : ℝ) - 1) / s j + (s j)⁻¹ = _
        rw [← one_div, ← add_div, sub_add_cancel])
  have hsquare : Tendsto (fun j => profileMoment (d j).val / (s j)^2) atTop (𝓝 1) := by
    have hh := (hD.pow 2).div hQ one_ne_zero
    norm_num only [one_pow, div_one] at hh
    have hne : ∀ᶠ j in atTop, (((d j).val.sup : ℝ) - 1) ≠ 0 := by
      filter_upwards [Metric.tendsto_nhds.1 hD (1/2) (by norm_num)] with j hj
      intro he
      change dist ((((d j).val.sup : ℝ) - 1) / s j) 1 < 1 / 2 at hj
      rw [he, zero_div, Real.dist_eq] at hj
      norm_num at hj
    have hq : Tendsto (fun j => (profileMoment (d j).val + 1) / (s j)^2) atTop (𝓝 1) := by
      refine hh.congr' ?_
      filter_upwards [hne] with j hj
      change ((((d j).val.sup : ℝ) - 1) / s j)^2 /
        ((((d j).val.sup : ℝ) - 1)^2 / (profileMoment (d j).val + 1)) = _
      rw [div_div_eq_mul_div, div_pow]
      field_simp [hj, (hs j).ne']
    simpa only [pow_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hq.sub (hInv.pow 2)).congr (fun j => by
        change (profileMoment (d j).val + 1) / (s j)^2 - ((s j)⁻¹)^2 = _
        rw [inv_pow, ← one_div, ← sub_div, add_sub_cancel_right])
  have hpa : Tendsto (fun j => (a j).perimeterHalf / s (j + J)) atTop (𝓝 1) :=
    (hp0.comp hshift).congr (fun j => by dsimp only [Function.comp_apply]; rw [hp j])
  have hMa : Tendsto (fun j => profileMoment ((a j).perimeterHalf ::ₘ (a j).inner) /
      (s (j + J))^2) atTop (𝓝 1) :=
    (hsquare.comp hshift).congr (fun j => by dsimp only [Function.comp_apply]; rw [← ha j])
  have hσ := sigma_div_tendsto_zero a (fun j => hs (j + J)) (hsTop.comp hshift) hpa hMa
  refine (tree_boundary_referenceScale hIP a hT hg (fun j => hs (j + J)) hpa hσ).congr ?_
  intro j
  exact (scaledProfileLaw_eq_boundaryLaw (d (j + J)) (a j) (ha j) (hn j)
    (by simpa only [BoundaryRow.verticesSubOne, (a j).inner_card] using haK j) _ _).symm

end BiconditionedTreesMaps.MapsCondensation
