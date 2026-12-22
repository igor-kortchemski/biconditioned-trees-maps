module

public import BiconditionedTreesMaps.Defs.MapsInvariance
public import BiconditionedTreesMaps.Defs.MapsGenerating
public import BiconditionedTreesMaps.Proofs.LukaSmall
public import BiconditionedTreesMaps.Proofs.LukaLargeSizes
public import BGW.Skorokhod.Jump
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Generating-function and scaling identities for the Brownian map regimes. -/

@[expose] public section

set_option autoImplicit false

open ProbabilityTheory BGW BGW.Skorokhod BGW.Probability.BridgeConvergence Filter MeasureTheory Set
open scoped Asymptotics
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.MapsTransfer

/-- The map generating series has the same radius as the mobile offspring series. -/
theorem radius_eq (q : ℕ → ℝ≥0) : mapRadius q = weightRadius (mapMobileTheta q) := by
  unfold mapRadius weightRadius
  rfl

/-- A positive face weight gives a positive mobile weight at the same degree. -/
theorem mobileTheta_pos_of_pos {q : ℕ → ℝ≥0} {k : ℕ} (hk : 0 < k) (hq : 0 < q k) :
    0 < mapMobileTheta q k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [mapMobileTheta]
    exact mul_pos (by exact_mod_cast Nat.choose_pos (show k ≤ 2 * (k + 1) - 1 by omega)) hq

/-- The generating-function conditions for Theorem 5.2 (iii) apply to the mobile PGF. -/
theorem largeEndpointPGF {q : ℕ → ℝ≥0} {ρ c α : ℝ} (hρ : 0 < ρ)
    (hradius : mapRadius q = ENNReal.ofReal ρ) (hc : 0 < c) (hα : 0 < α)
    (hbounded : MapBoundedAwayFromPole q ρ) (hpole : MapPole q ρ c α) :
    LargeEndpointPGF (mapMobileTheta q) ρ c α := by
  refine ⟨hρ, hc, hα, (radius_eq q).symm.trans hradius, hbounded, ?_⟩
  have he : {z : ℂ | ‖z - (ρ : ℂ)‖ < ρ} = {z : ℂ | ‖(ρ : ℂ) - z‖ < ρ} := by
    ext z
    simp only [Set.mem_ofPred_eq, norm_sub_rev z (ρ : ℂ)]
  change (fun z : ℂ => mapGenerating q ((ρ : ℂ) - z))
    ~[𝓝[{z : ℂ | ‖z - (ρ : ℂ)‖ < ρ}] (0 : ℂ)]
    (fun z : ℂ => (c : ℂ) * z ^ (-(α : ℂ))) at hpole
  rw [he] at hpole
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hpole
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := by
    intro hez
    subst z
    have hz' : ‖(ρ : ℂ)‖ < ρ := by simpa using hz
    simp [abs_of_pos hρ] at hz'
  exact mul_ne_zero (by exact_mod_cast hc.ne') (Complex.cpow_ne_zero_iff.mpr (Or.inl hz0))

/-- Each increment occurs as a jump of the step path, including the terminal increment. -/
theorem stepPath_increment_le_maxJump (x : List ℤ) (b : ℝ)
    (i : ℕ) (hi : i < x.length) : (x[i] : ℝ) / b ≤ maxJump (stepPath x b) := by
  have hn : (0 : ℝ) < x.length := by exact_mod_cast (show 0 < x.length by omega)
  let t : Icc (0 : ℝ) 1 :=
    ⟨(i + 1 : ℝ) / x.length, by
      refine ⟨by positivity, (div_le_one hn).2 ?_⟩
      exact_mod_cast (show i + 1 ≤ x.length by omega)⟩
  let a : Icc (0 : ℝ) 1 → ℝ := fun s => x.length * (s : ℝ)
  have hat : a t = (i : ℝ) + 1 := mul_div_cancel₀ _ hn.ne'
  have ha : Continuous a := continuous_const.mul continuous_subtype_val
  have hleft : Tendsto a (𝓝[<] t) (𝓝[<] a t) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_lt_mul_of_pos_left hs hn⟩
  have mapsTransferLeftNeBot : (𝓝[<] t).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨⟨0, le_rfl, zero_le_one⟩, by
      change 0 < (i + 1 : ℝ) / x.length
      positivity⟩
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one (a t)).comp hleft
  have hf := (tendsto_pure_nhds (fun j : ℤ => ((x.take j.toNat).sum : ℝ) / b)
    (⌈a t⌉ - 1)).comp hfloor
  have hceil : (⌈a t⌉ - 1).toNat = i := by
    rw [hat, show (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) by push_cast; rfl, Int.ceil_natCast]
    simp
  have hlim : Function.leftLim (stepPath x b) t = ((x.take i).sum : ℝ) / b := by
    apply leftLim_eq_of_tendsto
    rw [← hceil]
    change Tendsto (fun s : Icc (0 : ℝ) 1 =>
      ((x.take ⌊a s⌋₊).sum : ℝ) / b) _ _
    simpa only [Function.comp_def, Int.floor_toNat] using hf
  have hval : stepPath x b t = ((x.take (i + 1)).sum : ℝ) / b := by
    change ((x.take ⌊a t⌋₊).sum : ℝ) / b = _
    rw [hat, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
  have hjump : stepPath x b t - Function.leftLim (stepPath x b) t = (x[i] : ℝ) / b := by
    rw [hval, hlim, List.take_succ_eq_append_getElem hi, List.sum_append,
      List.sum_singleton, Int.cast_add]
    ring
  rw [← hjump]
  exact (le_max_left _ _).trans (le_ciSup (bddAbove_maxJump _) t)

/-- The profile corresponding to the nonnegative increments of a word. -/
def wordProfile (x : List ℤ) : Multiset ℕ :=
  (↑(x.map fun z => (z + 1).toNat) : Multiset ℕ).filter (0 < ·)

/-- The factorial moment of the half-degree profile. -/
noncomputable def profileMoment (d : Multiset ℕ) : ℝ :=
  (d.map fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1)).sum

private theorem profileMoment_word (x : List ℤ) (hx : ∀ z ∈ x, -1 ≤ z) :
    profileMoment (wordProfile x) = lukaSquares x + x.sum := by
  induction x with
  | nil => simp [wordProfile, profileMoment, lukaSquares]
  | cons z x ih =>
    have hz := hx z (List.mem_cons_self ..)
    have htail := ih fun u hu => hx u (List.mem_cons_of_mem _ hu)
    by_cases h0 : z = -1
    · subst z
      simp [wordProfile, profileMoment, lukaSquares] at htail ⊢
      linarith
    · have hp : 0 < (z + 1).toNat := by omega
      have hcast : ((z + 1).toNat : ℝ) = (z : ℝ) + 1 := by
        exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z + 1))
      simp [wordProfile, profileMoment, lukaSquares] at htail
      simp [wordProfile, profileMoment, lukaSquares, hp, hcast]
      linarith

/-- The all-face factorial moment of an excursion profile is its square sum minus one. -/
theorem profileMoment_excursion {n K : ℕ} (a : LukaExcursion n K) :
    profileMoment (wordProfile a.val.val.val) = lukaSquares a.val.val.val - 1 := by
  have ha := a.val.val.property
  rw [profileMoment_word _ ha.2.1, ha.2.2]
  norm_num [sub_eq_add_neg]

private theorem standardExcursionD_jumpTail_null (δ : ℝ) (hδ : 0 < δ) :
    (standardExcursionD : Measure (D 1 ℝ)) {f | δ ≤ maxJump f} = 0 := by
  have hc : Continuous (maxJump (T := 1)) := lipschitzWith_two_maxJump.continuous
  have hs : IsClosed {f : D 1 ℝ | δ ≤ maxJump f} := isClosed_le continuous_const hc
  change (Measure.map ofContinuous BGW.ContinuumTrees.StandardBrownianExcursion.law.toMeasure)
    {f | δ ≤ maxJump f} = 0
  rw [Measure.map_apply lipschitzWith_one_ofContinuous.continuous.measurable hs.measurableSet]
  have hpre : ofContinuous ⁻¹' {f : D 1 ℝ | δ ≤ maxJump f} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
    have hz : maxJump (ofContinuous f) = 0 := maxJump_eq_zero_of_continuous f.continuous
    exact hδ.not_ge ((show δ ≤ maxJump (ofContinuous f) from hf).trans_eq hz)
  rw [hpre, measure_empty]

/-- At every positive threshold the probability of a large upward jump tends to zero. -/
theorem tendsto_jumpTail {μ : ℕ → ProbabilityMeasure (D 1 ℝ)}
    (h : Tendsto μ atTop (𝓝 standardExcursionD)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun j => (μ j : Measure (D 1 ℝ)) {f | δ ≤ maxJump f}) atTop (𝓝 0) := by
  have hc : Continuous (maxJump (T := 1)) := lipschitzWith_two_maxJump.continuous
  have hs : IsClosed {f : D 1 ℝ | δ ≤ maxJump f} := isClosed_le continuous_const hc
  have hzero := standardExcursionD_jumpTail_null δ hδ
  rw [← hzero]
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
  apply le_antisymm _ bot_le
  exact (measure_mono (frontier_subset_closure.trans hs.closure_subset)).trans_eq hzero

/-- The maximum face half-degree of an excursion profile is controlled by one plus
the largest upward jump in the original spatial units. -/
theorem profileSup_div_le {n K : ℕ} (a : LukaExcursion n K) {b : ℝ} (hb : 0 < b) :
    ((wordProfile a.val.val.val).sup : ℝ) / b ≤
      maxJump (stepPath a.val.val.val b) + 1 / b := by
  let x := a.val.val.val
  have hbound : ∀ k ∈ wordProfile x,
      (k : ℝ) / b ≤ maxJump (stepPath x b) + 1 / b := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp (Multiset.mem_filter.mp hk).1)
    have hnonneg : 0 ≤ z + 1 := by
      have h := a.val.val.property.2.1 z hz
      omega
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    have hj := stepPath_increment_le_maxJump x b i hi
    have hzR : (((x[i] + 1).toNat : ℕ) : ℝ) = (x[i] : ℝ) + 1 := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hzR, add_div]
    exact add_le_add_left hj _
  have hsup (d : Multiset ℕ) : d.sup = 0 ∨ d.sup ∈ d := by
    induction d using Multiset.induction with
    | empty => exact Or.inl rfl
    | cons k d ih =>
      rw [Multiset.sup_cons]
      rcases le_total k d.sup with h | h
      · rw [sup_eq_right.mpr h]
        exact ih.imp_right Multiset.mem_cons_of_mem
      · rw [sup_eq_left.mpr h]
        exact Or.inr (Multiset.mem_cons_self _ _)
  rcases hsup (wordProfile x) with h | h
  · have hj : 0 ≤ maxJump (stepPath x b) :=
      (le_max_right _ _).trans (le_ciSup (bddAbove_maxJump _) ⟨0, le_rfl, zero_le_one⟩)
    simpa [x, h] using add_nonneg hj (by positivity : 0 ≤ 1 / b)
  · exact hbound _ h

/-- Degree data for the Brownian sphere transfer, at the squared Łukasiewicz scale. -/
structure BrownianData {A : ℕ → Type} (p : (j : ℕ) → PMF (A j))
    (d : (j : ℕ) → A j → Multiset ℕ) (w : ℕ → ℝ) : Prop where
  scale : Tendsto w atTop atTop
  moment : RowConvergesInProbability p (fun j a => profileMoment (d j a) / w j) 1
  maximum : RowConvergesInProbability p
    (fun j a => ((d j a).sup : ℝ) / Real.sqrt (profileMoment (d j a))) 0

/-- Two concentrated statistics control any error that is small when both are close. -/
theorem probability_of_small_errors {A : ℕ → Type} {p : (j : ℕ) → PMF (A j)}
    {u v : (j : ℕ) → A j → ℝ} {a b : ℝ}
    (hu : RowConvergesInProbability p u a) (hv : RowConvergesInProbability p v b)
    {f : (j : ℕ) → A j → ℝ} {c : ℝ}
    (hf : ∀ δ > 0, ∃ ε > 0, ∃ η > 0, ∀ᶠ j in atTop, ∀ x : A j,
      |u j x - a| ≤ ε → |v j x - b| ≤ η → |f j x - c| ≤ δ) :
    RowConvergesInProbability p f c := by
  intro δ hδ
  obtain ⟨ε, hε, η, hη, he⟩ := hf δ hδ
  have ht := (hu ε hε).add (hv η hη)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [he] with j hj
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_contra hn
  change ¬ (ε < |u j x - a| ∨ η < |v j x - b|) at hn
  exact (not_lt_of_ge (hj x (le_of_not_gt (fun h => hn (.inl h)))
    (le_of_not_gt (fun h => hn (.inr h))))) hx

/-- A Brownian excursion limit and concentration of the square sum yield all-face degree data. -/
theorem brownianData_of_lukaLimits {θ : ℕ → ℝ≥0} {n K : ℕ → ℕ}
    (h : CompatibleLukaSizes θ n K) {w : ℕ → ℝ}
    (hw : Tendsto w atTop atTop)
    (hpath : LukaPathLimit θ n K h (fun j => Real.sqrt (w j)) standardExcursionD)
    (hsq : LukaSquareLimit θ n K h w 1) :
    BrownianData (fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2)
      (fun _ x => wordProfile x.val.val.val) w := by
  let p := fun j => lukaExcursionLaw θ (n j) (K j) (h j).2.2
  have hmoment : RowConvergesInProbability p
      (fun j x => profileMoment (wordProfile x.val.val.val) / w j) 1 := by
    intro δ hδ
    have hinv := tendsto_inv_atTop_zero.comp hw
    have hinv' : ∀ᶠ j in atTop, (w j)⁻¹ < δ / 2 :=
      hinv.eventually_lt_const (by linarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hsq.2 (δ / 2) (by linarith)) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hinv', hsq.1] with j hj hjpos
    apply measure_mono
    intro x hx
    by_contra hn
    simp only [Set.mem_ofPred_eq, positiveRowScale, ite_eq_left hjpos, not_lt] at hn
    change δ < |profileMoment (wordProfile x.val.val.val) / w j - 1| at hx
    rw [profileMoment_excursion, sub_div, one_div, sub_right_comm] at hx
    have hb := abs_sub_le (lukaSquares x.val.val.val / w j - 1) (0 : ℝ) (w j)⁻¹
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (inv_nonneg.mpr hjpos.le)] at hb
    linarith
  have hmaximum : RowConvergesInProbability p
      (fun j x => ((wordProfile x.val.val.val).sup : ℝ) / Real.sqrt (w j)) 0 := by
    intro δ hδ
    let J : Set (D 1 ℝ) := {f | δ / 2 ≤ maxJump f}
    have hJ : MeasurableSet J :=
      (isClosed_le continuous_const lipschitzWith_two_maxJump.continuous).measurableSet
    have hlim := tendsto_jumpTail hpath.2 (show 0 < δ / 2 by linarith)
    have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hw)
    have hinv' : ∀ᶠ j in atTop, (Real.sqrt (w j))⁻¹ < δ / 2 :=
      hinv.eventually_lt_const (by linarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hinv', hpath.1] with j hj hjpos
    let f : LukaExcursion (n j) (K j) → D 1 ℝ :=
      fun x => stepPath x.val.val.val (positiveRowScale (Real.sqrt (w j)))
    change (p j).toOuterMeasure _ ≤ (PMF.map f (p j)).toMeasure J
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hJ, PMF.toOuterMeasure_map_apply]
    apply measure_mono
    intro x hx
    change δ < |((wordProfile x.val.val.val).sup : ℝ) / Real.sqrt (w j) - 0| at hx
    rw [sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hjpos.le)] at hx
    change δ / 2 ≤ maxJump (stepPath x.val.val.val (positiveRowScale (Real.sqrt (w j))))
    rw [positiveRowScale, ite_eq_left hjpos]
    have hb := profileSup_div_le x hjpos
    rw [one_div] at hb
    linarith
  refine ⟨hw, hmoment, probability_of_small_errors hmoment hmaximum ?_⟩
  intro δ hδ
  refine ⟨1 / 2, by norm_num, δ / 2, by linarith, ?_⟩
  filter_upwards [hsq.1] with j hj x hM hD
  let d := wordProfile x.val.val.val
  have hMw : w j / 2 ≤ profileMoment d := by
    change |profileMoment d / w j - 1| ≤ 1 / 2 at hM
    have h := (abs_le.mp hM).1
    have hlower : (1 / 2 : ℝ) ≤ profileMoment d / w j := by linarith
    have hh := (le_div_iff₀ hj).mp hlower
    linarith
  have hspos : 0 < Real.sqrt (profileMoment d) := Real.sqrt_pos.2 (by linarith)
  have hswpos : 0 < Real.sqrt (w j) := Real.sqrt_pos.2 hj
  have hs : Real.sqrt (w j) ≤ 2 * Real.sqrt (profileMoment d) := by
    nlinarith [Real.sq_sqrt hj.le, Real.sq_sqrt (show 0 ≤ profileMoment d by linarith)]
  have hd : (d.sup : ℝ) ≤ δ / 2 * Real.sqrt (w j) := by
    apply (div_le_iff₀ hswpos).mp
    rw [sub_zero] at hD
    exact (le_abs_self _).trans hD
  change |(d.sup : ℝ) / Real.sqrt (profileMoment d) - 0| ≤ δ
  rw [sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hspos.le)]
  apply (div_le_iff₀ hspos).mpr
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ δ / 2 by positivity)]

/-- The Brownian degree data in the small endpoint regime indexed by all positive sizes. -/
theorem smallEndpoint_brownianData (q : ℕ → ℝ≥0) (K : ℕ → ℕ)
    (h : CompatibleLukaRows (mapMobileTheta q) K)
    (hρ : 0 < mapRadius q) (hq₁ : 0 < q 1) (hq₂ : 0 < q 2)
    (hK : Tendsto K atTop atTop)
    (hrate : Tendsto (fun j => (K j : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0)) :
    BrownianData (fun j => lukaExcursionLaw (mapMobileTheta q) (j + 1) (K j) (h j).2.2)
      (fun _ x => wordProfile x.val.val.val) (fun j => 2 * (K j : ℝ)) := by
  obtain ⟨hpos, hpath, hsq⟩ := theorem_4_3_ii_proof (mapMobileTheta q) K h
    ((radius_eq q) ▸ hρ) (by simp [mapMobileTheta]) (mobileTheta_pos_of_pos (by decide) hq₁)
    (mobileTheta_pos_of_pos (by decide) hq₂) hK hrate
  have hw : Tendsto (fun j => 2 * (K j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hK).const_mul_atTop (by norm_num)
  apply brownianData_of_lukaLimits (n := fun j => j + 1) h hw _ ⟨hpos, hsq⟩
  have hpos' : ∀ᶠ j in atTop, 0 < Real.sqrt (2 * (K j : ℝ)) :=
    hpos.mono fun _ hj => Real.sqrt_pos.2 hj
  refine ⟨hpos', hpath.congr' ?_⟩
  filter_upwards [hpos, hpos'] with j hj hj'
  simp only [positiveRowScale, ite_eq_left hj', ite_eq_left hj]

/-- The large endpoint tree theorem supplies the all-face Brownian degree data along
compatible sizes. -/
theorem largeEndpoint_brownianData (q : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes (mapMobileTheta q) n K)
    {ρ c α : ℝ} (hρ : 0 < ρ) (hradius : mapRadius q = ENNReal.ofReal ρ)
    (hc : 0 < c) (hα : 0 < α) (hbounded : MapBoundedAwayFromPole q ρ)
    (hpole : MapPole q ρ c α) (hbranch : ∃ k : ℕ, 2 ≤ k ∧ 0 < q k)
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (hrate : Tendsto (fun j => (K j : ℝ) / n j) atTop (𝓝 1)) :
    BrownianData (fun j => lukaExcursionLaw (mapMobileTheta q) (n j) (K j) (h j).2.2)
      (fun _ x => wordProfile x.val.val.val)
      (fun j => (1 + α) * (n j : ℝ) ^ 2 / (α * ((n j - K j : ℕ) : ℝ))) := by
  have hθ : ∃ k : ℕ, 2 ≤ k ∧ 0 < mapMobileTheta q k := by
    obtain ⟨k, hk, hq⟩ := hbranch
    exact ⟨k, hk, mobileTheta_pos_of_pos (by omega) hq⟩
  obtain ⟨hpath, hsq⟩ := theorem_4_3_iii_proof (mapMobileTheta q) n K h ρ c α
    (by simp [mapMobileTheta]) hθ (largeEndpointPGF hρ hradius hc hα hbounded hpole) hN hrate
  refine brownianData_of_lukaLimits h ?_ hpath hsq
  have hn := tendsto_atTop_mono (fun j => Nat.sub_le (n j) (K j)) hN
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hN.eventually_gt_atTop 0] with j hj
  have hF : (0 : ℝ) < ((n j - K j : ℕ) : ℝ) := by exact_mod_cast hj
  have hle : ((n j - K j : ℕ) : ℝ) ≤ n j := by exact_mod_cast Nat.sub_le _ _
  have hn0 : (0 : ℝ) ≤ n j := Nat.cast_nonneg _
  apply (le_div_iff₀ (mul_pos hα hF)).mpr
  calc
    (n j : ℝ) * (α * ((n j - K j : ℕ) : ℝ)) ≤ (n j : ℝ) * (α * (n j : ℝ)) := by gcongr
    _ ≤ (1 + α) * (n j : ℝ) ^ 2 := by nlinarith

end BiconditionedTreesMaps.MapsTransfer
