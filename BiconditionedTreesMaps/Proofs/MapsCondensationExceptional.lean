module

public import BiconditionedTreesMaps.Proofs.MapsCondensationData

/-! A counting bound for bridges with a single positive increment. -/

public section

set_option autoImplicit false

open BGW.Probability.WeightedBridge BGW.Analysis.RegularVariation ProbabilityTheory MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace BiconditionedTreesMaps.MapsCondensation

open MapsTransfer

private def singleBridge {N : ℕ} (x : ℕ) (i : Fin N) : Bridge N x :=
  ⟨fun k => if k = i then x else 0, by simp⟩

private def doubleBridge {N x : ℕ} (b : ℕ) (hb : b ≤ x) (ij : {z : Fin N × Fin N // z.1 ≠ z.2}) :
    Bridge N x :=
  ⟨fun k => if k = ij.1.1 then x - b else if k = ij.1.2 then b else 0, by
    have hh (k : Fin N) :
        (if k = ij.1.1 then x - b else if k = ij.1.2 then b else 0) =
          (if k = ij.1.1 then x - b else 0) + (if k = ij.1.2 then b else 0) := by
      split_ifs with h₁ h₂ h₂
      · exact (ij.2 (h₁.symm.trans h₂)).elim
      all_goals simp
    simp only [hh, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega⟩

private theorem doubleBridge_injective {N x b : ℕ} (hb : 0 < b) (hx : 2 * b < x) :
    Function.Injective (doubleBridge (N := N) b (show b ≤ x by omega)) := by
  intro i j h
  have he (k : Fin N) := congrFun (congrArg Subtype.val h) k
  have h₁ : i.1.1 = j.1.1 := by
    by_contra hn
    have hh := he i.1.1
    change (if i.1.1 = i.1.1 then x - b else if i.1.1 = i.1.2 then b else 0) =
      (if i.1.1 = j.1.1 then x - b else if i.1.1 = j.1.2 then b else 0) at hh
    simp only [ite_true, ite_eq_right hn] at hh
    split_ifs at hh <;> omega
  have h₂ : i.1.2 = j.1.2 := by
    by_contra hn
    have hh := he i.1.2
    have hni : i.1.2 ≠ i.1.1 := i.2.symm
    have hnj : i.1.2 ≠ j.1.1 := h₁ ▸ hni
    change (if i.1.2 = i.1.1 then x - b else if i.1.2 = i.1.2 then b else 0) =
      (if i.1.2 = j.1.1 then x - b else if i.1.2 = j.1.2 then b else 0) at hh
    simp only [ite_eq_right hni, ite_eq_right hnj, ite_true, ite_eq_right hn] at hh
    omega
  exact Subtype.ext (Prod.ext h₁ h₂)

private theorem eq_single_of_bridgeMaximum {N x : ℕ} (hN : 0 < N) (a : Bridge N x)
    (h : bridgeMaximum a = x) : ∃ i, a = singleBridge x i := by
  have hn : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.sup_mem_of_nonempty (f := a.val) hn
  change a.val i = bridgeMaximum a at hi
  rw [h] at hi
  refine ⟨i, Subtype.ext (funext fun k => ?_)⟩
  change a.val k = if k = i then x else 0
  split_ifs with hk
  · simpa [hk] using hi
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) a.val (Finset.mem_univ i)
  rw [a.property, hi] at hs
  have hle := Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
  omega

private theorem weight_single {N x : ℕ} (w : ℕ → ℝ≥0) (i : Fin N) :
    weight w (singleBridge x i) = w x * w 0 ^ (N - 1) := by
  unfold weight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he (k : Fin N) (hk : k ∈ Finset.univ.erase i) :
      w ((singleBridge x i).val k) = w 0 := by
    simp [singleBridge, (Finset.ne_of_mem_erase hk)]
  rw [Finset.prod_congr rfl he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp [singleBridge, mul_comm]

private theorem weight_double {N x b : ℕ} (w : ℕ → ℝ≥0) (hb : b ≤ x)
    (ij : {z : Fin N × Fin N // z.1 ≠ z.2}) :
    weight w (doubleBridge b hb ij) =
      w (x - b) * w b * w 0 ^ (N - 2) := by
  have hmem : ij.1.2 ∈ Finset.univ.erase ij.1.1 :=
    Finset.mem_erase.mpr ⟨ij.2.symm, Finset.mem_univ _⟩
  unfold weight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ ij.1.1), ← Finset.prod_erase_mul _ _ hmem]
  have he (k : Fin N) (hk : k ∈ (Finset.univ.erase ij.1.1).erase ij.1.2) :
      w ((doubleBridge b hb ij).val k) = w 0 := by
    have h := Finset.mem_erase.mp hk
    simp [doubleBridge, h.1, Finset.ne_of_mem_erase h.2]
  rw [Finset.prod_congr rfl he, Finset.prod_const, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ ij.1.1)]
  simp [doubleBridge, ij.2.symm, Nat.sub_sub, mul_comm, mul_left_comm, mul_assoc]

/-- If splitting the endpoint into two positive increments has comparable weight,
the law of a bridge is unlikely to attain its entire endpoint in one step. -/
theorem one_step_bridge_bound {N x b : ℕ} (w : ℕ → ℝ≥0)
    (hN : 2 ≤ N) (hb : 0 < b) (hx : 2 * b < x)
    (hZ : 0 < normalizer w N x) (C : ℝ≥0) (hC : w x * w 0 ≤ C * (w (x - b) * w b)) :
    (law w N x hZ).toOuterMeasure {a | bridgeMaximum a = x} ≤
      ((C / (N - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
  classical
  let I := {ij : Fin N × Fin N // ij.1 ≠ ij.2}
  let Z := normalizer w N x
  let S := w x * w 0 ^ (N - 1)
  let D := w (x - b) * w b * w 0 ^ (N - 2)
  have hSD : S ≤ C * D := by
    have he : N - 1 = N - 2 + 1 := by omega
    dsimp [S, D]
    rw [he, pow_succ']
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC (by positivity)
  have hCard : Fintype.card I = N * (N - 1) := by
    let e : I ≃ Σ i : Fin N, {j : Fin N // j ≠ i} :=
      { toFun := fun ij => ⟨ij.1.1, ⟨ij.1.2, ij.2.symm⟩⟩
        invFun := fun ij => ⟨(ij.1, ij.2.1), ij.2.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp [Fintype.card_subtype_compl]
  have hlower : ((N * (N - 1) : ℕ) : ℝ≥0) * D ≤ Z := by
    let f : I → Bridge N x := doubleBridge b (by omega)
    have hf : Function.Injective f := doubleBridge_injective hb hx
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ.image f)) (f := weight w)
      (fun _ _ _ => zero_le)
    change (∑ a ∈ Finset.univ.image f, weight w a) ≤ Z at hh
    rw [Finset.sum_image (fun _ _ _ _ hh => hf hh)] at hh
    simp only [f, weight_double, Finset.sum_const,
      Finset.card_univ, hCard, nsmul_eq_mul] at hh
    exact hh
  have hupper : (law w N x hZ).toOuterMeasure {a | bridgeMaximum a = x} ≤
      (((N : ℝ≥0) * S / Z : ℝ≥0) : ℝ≥0∞) := by
    have he : {a | bridgeMaximum (n := N) (x := x) a = x} ⊆ Set.range (singleBridge x) :=
      fun a ha => (eq_single_of_bridgeMaximum (by omega) a ha).imp fun i hi => hi.symm
    refine (measure_mono he).trans ?_
    have hf : Function.Injective (singleBridge (N := N) x) := by
      intro i j h
      by_contra hn
      have hh := congrFun (congrArg Subtype.val h) i
      simp [singleBridge, hn, show x ≠ 0 by omega] at hh
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    simp only [Set.indicator, Set.mem_range, ← Finset.sum_filter, law_apply]
    have hfilter : Finset.univ.filter (fun a : Bridge N x => ∃ i, singleBridge x i = a) =
        Finset.univ.image (singleBridge x) := by ext a; simp
    rw [hfilter, Finset.sum_image (fun _ _ _ _ h => hf h)]
    simp [weight_single, S, Z, div_eq_mul_inv, mul_assoc]
  refine hupper.trans ?_
  rw [ENNReal.coe_le_coe, div_le_div_iff₀ hZ (by exact_mod_cast (show 0 < N - 1 by omega))]
  rw [Nat.cast_mul] at hlower
  calc
    (N : ℝ≥0) * S * (↑(N - 1) : ℝ≥0) ≤
        (C * (((N : ℝ≥0) * ↑(N - 1)) * D)) := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hSD (show 0 ≤ (N : ℝ≥0) * ↑(N - 1) from by positivity)
    _ ≤ C * Z := mul_le_mul_of_nonneg_left hlower (by positivity)

/-- The profile still has a nondigon after deletion of one largest half-degree. -/
@[expose] def HasTwoNondigons (d : Multiset ℕ) : Prop :=
  ∃ t : Multiset ℕ, d = d.sup ::ₘ t ∧ ∃ k ∈ t, 2 ≤ k

private theorem sup_mem_of_ne_zero (d : Multiset ℕ) (h : d ≠ 0) : d.sup ∈ d := by
  induction d using Multiset.induction with
  | empty => exact (h rfl).elim
  | cons k t ih =>
    rw [Multiset.sup_cons]
    change max k t.sup ∈ k ::ₘ t
    by_cases hkt : t.sup ≤ k
    · rw [max_eq_left hkt]
      exact Multiset.mem_cons_self _ _
    · rw [max_eq_right (le_of_not_ge hkt)]
      refine Multiset.mem_cons_of_mem (ih fun he => hkt ?_)
      rw [he, Multiset.sup_zero]
      exact Nat.zero_le _

private theorem sup_eq_K_of_exception {n K : ℕ} (hK : K < n) (M : MapsRootedCell n K)
    (h : ¬ HasTwoNondigons (mapHalfDegrees M.val)) :
    (mapHalfDegrees M.val).sup = K := by
  let d := mapHalfDegrees M.val
  have hc : d.card = n - K := mapHalfDegrees_card M
  have hne : d ≠ 0 := by
    intro he
    rw [he, Multiset.card_zero] at hc
    omega
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (sup_mem_of_ne_zero d hne)
  obtain ⟨p, inner, hp, hall, _, hu, hsum, _⟩ := MapsTransfer.exists_innerProfile M
  change d = p ::ₘ inner at hu
  have hs : d.sum = n - 1 := by rw [hu, Multiset.sum_cons]; exact hsum
  have hpos (k : ℕ) (hk : k ∈ t) : 0 < k := by
    have hh : k ∈ d := ht.symm ▸ Multiset.mem_cons_of_mem hk
    rw [hu, Multiset.mem_cons] at hh
    rcases hh with rfl | hh
    · exact hp
    · exact hall k hh
  have htone (k : ℕ) (hk : k ∈ t) : k = 1 := by
    have hh : ¬ 2 ≤ k := fun he => h ⟨t, ht, k, hk, he⟩
    have := hpos k hk
    omega
  have hts : t.sum = t.card := by
    clear hpos hs hc ht h hu hne
    induction t using Multiset.induction with
    | empty => rfl
    | cons k t ih =>
      rw [Multiset.sum_cons, Multiset.card_cons, htone k (Multiset.mem_cons_self _ _),
        ih (fun a ha => htone a (Multiset.mem_cons_of_mem ha)), Nat.add_comm]
  have hsup := congrArg Multiset.sum ht
  have hcard := congrArg Multiset.card ht
  simp only [Multiset.sum_cons, Multiset.card_cons] at hsup hcard
  change d.sup = K
  omega

/-- Under a regularly varying positive tilt and diverging vertex and face counts,
profiles with fewer than two nondigons have vanishing Boltzmann probability. -/
theorem tendsto_exceptional_profile {q : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (hn : ∀ j, 2 ≤ n j) (hKn : ∀ j, K j < n j)
    (hZ : ∀ j, 0 < mapPartition q (n j) (K j))
    (h : CompatibleLukaSizes (mapMobileTheta q) n K)
    (hK : Tendsto K atTop atTop) (hF : Tendsto (fun j => n j - K j) atTop atTop)
    {ρ : ℝ≥0} (hρ : 0 < ρ) {β : ℝ} (hβ : 0 < β)
    (htail : RegularlyVaryingSeq (-β) (fun k => (mapMobileTheta q k : ℝ) * (ρ : ℝ) ^ k))
    (hnon : ∃ k, 2 ≤ k ∧ 0 < q k) :
    Tendsto (fun j => (boltzmannMapPMF q (n j) (K j) (hZ j)).toOuterMeasure
      {M | ¬ HasTwoNondigons (mapHalfDegrees M.val)}) atTop (𝓝 0) := by
  let u := mapMobileTheta q
  let w := nonnegativeLukaWeights u
  let a := fun k => (u k : ℝ) * (ρ : ℝ)^k
  obtain ⟨k, hk, hq⟩ := hnon
  let b := k - 1
  have hb : 0 < b := by dsimp [b]; omega
  have hkb : b + 1 = k := by dsimp [b]; omega
  have hwb : 0 < w b := by
    change 0 < mapMobileTheta q (b + 1)
    change 0 < (Nat.choose (2 * (b + 1) - 1) b : ℝ≥0) * q (b + 1)
    exact mul_pos (by exact_mod_cast Nat.choose_pos (by omega)) (hkb ▸ hq)
  let C : ℝ≥0 := 2 * w 0 / (ρ ^ b * w b)
  have hapos : ∀ᶠ l in atTop, 0 < a l := by
    filter_upwards [(htail 1 one_pos).eventually_const_lt (by norm_num : (0 : ℝ) < 1 ^ (-β))]
      with l hl
    by_contra! hz
    have hzero : a l = 0 := le_antisymm hz (by dsimp [a]; positivity)
    change 0 < a ⌊1 * (l : ℝ)⌋₊ / a l at hl
    simp [hzero] at hl
  have hrat0 := Condensation.regularlyVaryingSeq_add_ratio (neg_neg_of_pos hβ) htail hapos b
  have hrat : ∀ᶠ l in atTop, a (l + b) / a l < 2 :=
    hrat0.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hxTop : Tendsto (fun j => K j - 1 - b + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [tendsto_atTop.1 hK (t + b + 1)] with j hj
    omega
  have hC : ∀ᶠ j in atTop, w (K j - 1) * w 0 ≤ C * (w (K j - 1 - b) * w b) := by
    filter_upwards [hxTop.eventually (hrat.and hapos), hK.eventually_gt_atTop (2 * b + 1)]
      with j hrat' hx
    let x := K j - 1
    have hxx : x - b + 1 + b = x + 1 := by dsimp [x]; omega
    change a (x - b + 1 + b) / a (x - b + 1) < 2 ∧ 0 < a (x - b + 1) at hrat'
    have hle := (div_lt_iff₀ hrat'.2).mp hrat'.1
    rw [hxx] at hle
    have hle' : w x * ρ ^ b ≤ 2 * w (x - b) := by
      have hh : (w x : ℝ) * (ρ : ℝ)^b * (ρ : ℝ)^(x - b + 1) ≤
          2 * (w (x - b) : ℝ) * (ρ : ℝ)^(x - b + 1) := by
        change a (x + 1) < 2 * a (x - b + 1) at hle
        change (u (x + 1) : ℝ) * (ρ : ℝ)^b * (ρ : ℝ)^(x - b + 1) ≤
          2 * (u (x - b + 1) : ℝ) * (ρ : ℝ)^(x - b + 1)
        rw [mul_assoc, ← pow_add, Nat.add_comm b, hxx]
        simpa only [a, mul_assoc] using hle.le
      exact_mod_cast ((mul_le_mul_iff_of_pos_right (pow_pos (show (0 : ℝ) < ρ by exact_mod_cast hρ) _)).mp hh)
    have hden := mul_pos (pow_pos hρ b) hwb
    change w x * w 0 ≤ C * (w (x - b) * w b)
    dsimp only [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hle' (show 0 ≤ w 0 * w b by positivity)
  have hbound : ∀ᶠ j in atTop,
      (boltzmannMapPMF q (n j) (K j) (hZ j)).toOuterMeasure
        {M | ¬ HasTwoNondigons (mapHalfDegrees M.val)} ≤
        ((C / (n j - K j - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [hC, (tendsto_atTop.1 hF) 2, hK.eventually_gt_atTop (2 * b + 1)]
      with j hc hf hx
    refine (measure_mono (fun M hM => sup_eq_K_of_exception (hKn j) M hM)).trans ?_
    have he := congrArg (fun μ : PMF (Multiset ℕ) => μ.toOuterMeasure {d | d.sup = K j})
      (MapsTransfer.boltzmann_profile_eq_excursion q (hn j) (hZ j))
    simp only [PMF.toOuterMeasure_map_apply] at he
    change (boltzmannMapPMF q (n j) (K j) (hZ j)).toOuterMeasure
      {M | (mapHalfDegrees M.val).sup = K j} = _ at he
    change (boltzmannMapPMF q (n j) (K j) (hZ j)).toOuterMeasure
      {M | (mapHalfDegrees M.val).sup = K j} ≤ _
    rw [he]
    have hZb := LukaPositive.nonnegative_normalizer_pos h j
    have hM := congrArg (fun μ : PMF (ℤ × ℝ) =>
      μ.toOuterMeasure {z | z.1 = ((K j - 1 : ℕ) : ℤ)})
      (LukaPositive.map_maximum_squares_of_excursion u (n j) (K j) (h j).1 (hKn j)
        (h j).2.2 hZb)
    simp only [PMF.toOuterMeasure_map_apply] at hM
    have hset : excursionProfile ⁻¹' {d | d.sup = K j} =
        (fun e : LukaExcursion (n j) (K j) =>
          (lukaMaximum e.val.val.val, lukaSquares e.val.val.val)) ⁻¹'
          {z : ℤ × ℝ | z.1 = ((K j - 1 : ℕ) : ℤ)} := by
      ext e
      change (excursionProfile e).sup = K j ↔ lukaMaximum e.val.val.val = ((K j - 1 : ℕ) : ℤ)
      rw [← excursionProfile_sup_eq e (hn j)]
      omega
    rw [hset, hM]
    have hbnd := one_step_bridge_bound w hf hb (by omega : 2 * b < K j - 1) hZb C hc
    refine (le_of_eq ?_).trans hbnd
    congr 1
    ext a
    change ((bridgeMaximum a : ℕ) : ℤ) = ((K j - 1 : ℕ) : ℤ) ↔ _
    exact Int.natCast_inj
  have hd : Tendsto (fun j => (n j - K j - 1 : ℕ)) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [tendsto_atTop.1 hF (t + 1)] with j hj
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => zero_le) hbound
  have hi : Tendsto (fun j => (((n j - K j - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd)
  have ht := hi.const_mul (C : ℝ)
  rw [mul_zero] at ht
  apply ENNReal.tendsto_coe.mpr
  rw [← NNReal.tendsto_coe]
  simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_zero, div_eq_mul_inv] using ht

end BiconditionedTreesMaps.MapsCondensation
