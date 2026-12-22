module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryCoupling
import BGW.Skorokhod.CompleteMetricInterpolation
import BGW.Skorokhod.TightnessMatching
import BGW.Skorokhod.TightnessPartitions

/-! Skorokhod alignment for the separated mask clock. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability.BridgeConvergence Filter Set
open scoped Topology

namespace BiconditionedTreesMaps.LukaBoundary

/-- Two strictly ordered finite time grids with common endpoints can be aligned
by an increasing homeomorphism. -/
theorem exists_align_timeGrids {N : ℕ} (x y : Fin (N + 1) → unitInterval)
    (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : (x 0 : ℝ) = 0) (hy0 : (y 0 : ℝ) = 0)
    (hx1 : (x (Fin.last N) : ℝ) = 1) (hy1 : (y (Fin.last N) : ℝ) = 1) :
    ∃ σ : TimeChange 1, ∀ i, σ (x i) = y i := by
  classical
  let slope (i j : Fin (N + 1)) :=
    if i < j then ((y j : ℝ) - y i) / ((x j : ℝ) - x i) else 1
  let S := Finset.univ.image (fun p : Fin (N + 1) × Fin (N + 1) => slope p.1 p.2)
  have hSn : S.Nonempty := ⟨slope 0 0, Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩⟩
  let a := S.min' hSn
  let b := S.max' hSn
  have ha : 0 < a := by
    have hm := Finset.min'_mem S hSn
    obtain ⟨⟨i, j⟩, _, hij⟩ := Finset.mem_image.mp hm
    change 0 < S.min' hSn
    rw [← hij]
    dsimp only [slope]
    split_ifs with h
    · exact div_pos (sub_pos.mpr (hy h)) (sub_pos.mpr (hx h))
    · exact one_pos
  have hab : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem S hSn)
  have hsec (i j : Fin (N + 1)) (hij : x i ≤ x j) :
      a * ((x j : ℝ) - x i) ≤ (y j : ℝ) - y i ∧
        (y j : ℝ) - y i ≤ b * ((x j : ℝ) - x i) := by
    have h : i ≤ j := hx.le_iff_le.mp hij
    rcases h.lt_or_eq with hlt | rfl
    · have hpos : 0 < (x j : ℝ) - x i := sub_pos.mpr (hx hlt)
      have hs : slope i j ∈ S := Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      have hlo : a ≤ slope i j := Finset.min'_le _ _ hs
      have hhi : slope i j ≤ b := Finset.le_max' _ _ hs
      simp only [slope, hlt, ↓reduceIte] at hlo hhi
      exact ⟨(le_div_iff₀ hpos).mp hlo, (div_le_iff₀ hpos).mp hhi⟩
    · simp
  obtain ⟨σ, hσ, _⟩ := exists_timeChange_of_finite_secant_bounds x y 0 (Fin.last N)
    hx0 hx1 hy0 hy1 ha hab hsec
  exact ⟨σ, hσ⟩

/-- A uniformly negligible error after time changes converging to the identity
preserves the Skorokhod limit, including limits with jumps. -/
theorem tendsto_of_aligned_path_error {u v : ℕ → D 1 ℝ} {f : D 1 ℝ}
    (hu : Tendsto u atTop (𝓝 f)) (τ : ℕ → TimeChange 1)
    (hτ : TendstoUniformly (fun n t => τ n t) id atTop)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, dist (v n (τ n t)) (u n t) < ε) :
    Tendsto v atTop (𝓝 f) := by
  obtain ⟨σ, hσ, hp⟩ := tendsto_iff_exists_timeChange.mp hu
  refine tendsto_iff_exists_timeChange.mpr ⟨fun n => (σ n).trans (τ n), ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hτ (ε / 3) (by positivity),
      Metric.tendsto_nhds.mp hσ (ε / 3) (by positivity)] with n ht hn
    have hσnonneg : 0 ≤ ⨆ t, |(σ n t : ℝ) - (t : ℝ)| :=
      Real.iSup_nonneg (fun _ => abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hσnonneg] at hn
    have hbd : BddAbove (range fun t => |(σ n t : ℝ) - (t : ℝ)|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact abs_le.mpr ⟨by linarith [(σ n t).2.1, t.2.2], by linarith [(σ n t).2.2, t.2.1]⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg (fun _ => abs_nonneg _))]
    refine lt_of_le_of_lt (ciSup_le fun t => ?_) (by linarith : 2 * (ε / 3) < ε)
    have ht' := ht (σ n t)
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq, id_eq] at ht'
    exact (abs_sub_le (τ n (σ n t) : ℝ) (σ n t) t).trans
      (by linarith [ht', (le_ciSup hbd t).trans_lt hn])
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he (ε / 3) (by positivity), Metric.tendsto_nhds.mp hp (ε / 3) (by positivity)]
      with n hne hn
    have hpn : 0 ≤ ⨆ t, dist (u n (σ n t)) (f t) := Real.iSup_nonneg (fun _ => dist_nonneg)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpn] at hn
    have hb : BddAbove (range fun t => dist (u n (σ n t)) (f t)) := by
      obtain ⟨U, hU⟩ := (isBounded_range (u n)).bddAbove
      obtain ⟨L, hL⟩ := (isBounded_range (u n)).bddBelow
      obtain ⟨F, hF⟩ := (isBounded_range f).bddAbove
      obtain ⟨G, hG⟩ := (isBounded_range f).bddBelow
      refine ⟨max (U - G) (F - L), ?_⟩
      rintro _ ⟨t, rfl⟩
      change dist (u n (σ n t)) (f t) ≤ _
      rw [Real.dist_eq, abs_le]
      constructor
      · linarith [hL (mem_range_self (σ n t)), hF (mem_range_self t), le_max_right (U - G) (F - L)]
      · linarith [hU (mem_range_self (σ n t)), hG (mem_range_self t), le_max_left (U - G) (F - L)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg (fun _ => dist_nonneg))]
    refine lt_of_le_of_lt (ciSup_le fun t => ?_) (by linarith : 2 * (ε / 3) < ε)
    change dist (v n (τ n (σ n t))) (f t) ≤ _
    exact (dist_triangle _ (u n (σ n t)) _).trans
      (by linarith [hne (σ n t), (le_ciSup hb t).trans_lt hn])

/-- The aligning time change can be chosen to move no point farther than the
largest displacement of the prescribed nodes. -/
theorem exists_align_timeGrids_displacement {N : ℕ} (x y : Fin (N + 1) → unitInterval)
    (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : (x 0 : ℝ) = 0) (hy0 : (y 0 : ℝ) = 0)
    (hx1 : (x (Fin.last N) : ℝ) = 1) (hy1 : (y (Fin.last N) : ℝ) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hxy : ∀ i, |(y i : ℝ) - x i| ≤ δ) :
    ∃ σ : TimeChange 1, (∀ i, σ (x i) = y i) ∧ ∀ t, |(σ t : ℝ) - t| ≤ δ := by
  obtain ⟨σ, hσ⟩ := exists_align_timeGrids x y hx hy hx0 hy0 hx1 hy1
  let g (t : unitInterval) := max ((t : ℝ) - δ) (min ((t : ℝ) + δ) (σ t : ℝ))
  have hg : StrictMono g := by
    intro s t hst
    apply max_lt
    · exact (sub_lt_sub_right (show (s : ℝ) < t from hst) δ).trans_le (le_max_left _ _)
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      exact lt_min
        ((min_le_left _ _).trans_lt (add_lt_add_left (show (s : ℝ) < t from hst) δ))
        ((min_le_right _ _).trans_lt (σ.strictMono hst))
  let z : unitInterval := ⟨0, le_rfl, zero_le_one⟩
  let e : unitInterval := ⟨1, zero_le_one, le_rfl⟩
  have hn (i : Fin (N + 1)) : g (x i) = y i := by
    have hh := abs_le.mp (hxy i)
    unfold g
    rw [hσ, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hg0 : g z = 0 := by
    have he : x 0 = z := Subtype.ext hx0
    simpa only [he, hy0] using hn 0
  have hg1 : g e = 1 := by
    have he : x (Fin.last N) = e := Subtype.ext hx1
    simpa only [he, hy1] using hn (Fin.last N)
  let G (t : unitInterval) : unitInterval :=
    ⟨g t, ⟨by simpa only [hg0] using hg.monotone (show z ≤ t from t.2.1),
      by simpa only [hg1] using hg.monotone (show t ≤ e from t.2.2)⟩⟩
  have hc : Continuous g := by
    have hσc : Continuous σ := σ.continuous
    unfold g
    exact (continuous_subtype_val.sub continuous_const).max
      ((continuous_subtype_val.add continuous_const).min (continuous_subtype_val.comp hσc))
  have hs : Function.Surjective G := by
    intro t
    have ht : (t : ℝ) ∈ Icc (g z) (g e) := by simpa only [hg0, hg1] using t.2
    have ht' := (intermediate_value_Icc (show z ≤ e from zero_le_one) hc.continuousOn) ht
    obtain ⟨u, _, hu⟩ := ht'
    exact ⟨u, Subtype.ext hu⟩
  let ρ := StrictMono.orderIsoOfSurjective G hg hs
  refine ⟨ρ, fun i => Subtype.ext (hn i), fun t => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hh := le_max_left ((t : ℝ) - δ) (min ((t : ℝ) + δ) (σ t : ℝ))
    change -δ ≤ g t - (t : ℝ)
    unfold g
    linarith
  · have hh := max_le (by linarith : (t : ℝ) - δ ≤ (t : ℝ) + δ)
      (min_le_left ((t : ℝ) + δ) (σ t : ℝ))
    change g t - (t : ℝ) ≤ δ
    unfold g
    linarith

private theorem dist_le_of_alignment (f g : D 1 ℝ) (σ : TimeChange 1)
    {δ ε : ℝ} (hδ : ∀ t, |(σ t : ℝ) - t| ≤ δ)
    (hε : ∀ t, dist (f t) (g (σ t)) ≤ ε) :
    dist f g ≤ max δ ε := by
  rw [dist_eq_j1Dist, j1Dist]
  refine (ciInf_le ?_ σ).trans (max_le_max (ciSup_le hδ) (ciSup_le hε))
  refine ⟨0, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact le_max_of_le_left (Real.iSup_nonneg fun _ => abs_nonneg _)

/-- A finite-range monotone clock has a first crossing when its fibers have
closed left endpoints. -/
theorem clock_firstCrossing_of_rightContinuous (κ : unitInterval → unitInterval)
    (hκ : Monotone κ) (hr : ∀ t, ContinuousWithinAt κ (Ioi t) t)
    (h1 : κ ⟨1, zero_le_one, le_rfl⟩ = ⟨1, zero_le_one, le_rfl⟩)
    (x : unitInterval) :
    ∃ a : unitInterval, ∀ t, a ≤ t ↔ x ≤ κ t := by
  let S : Set unitInterval := {t | x ≤ κ t}
  let e : unitInterval := ⟨1, zero_le_one, le_rfl⟩
  have he : e ∈ S := by change x ≤ κ e; rw [h1]; exact x.2.2
  let R : Set ℝ := Subtype.val '' S
  have hRn : R.Nonempty := ⟨1, ⟨e, he, rfl⟩⟩
  have hRb : BddBelow R := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact t.2.1⟩
  let a : unitInterval := ⟨sInf R, le_csInf hRn (by rintro _ ⟨t, _, rfl⟩; exact t.2.1),
    csInf_le hRb ⟨e, he, rfl⟩⟩
  have hlow (t : unitInterval) (ht : t ∈ S) : a ≤ t := csInf_le hRb ⟨t, ht, rfl⟩
  have ha : a ∈ S := by
    by_contra hn
    have hlt : κ a < x := lt_of_not_ge hn
    have hae : ∀ᶠ t in 𝓝[>] a, κ t < x := (hr a).eventually (gt_mem_nhds hlt)
    by_cases htop : (a : ℝ) = 1
    · have heq : a = e := Subtype.ext htop
      exact hn (heq.symm ▸ he)
    · have ha1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 htop
      obtain ⟨b, hb, hB⟩ := (nhdsGT_basis_of_exists_gt ⟨e, ha1⟩).mem_iff.mp hae
      obtain ⟨r, hrS, hrt⟩ := exists_lt_of_csInf_lt hRn (show sInf R < (b : ℝ) from hb)
      obtain ⟨t, htS, rfl⟩ := hrS
      have hat : a < t := lt_of_le_of_ne (hlow t htS) (fun h => hn (h ▸ htS))
      have hh : κ t < x := hB ⟨hat, hrt⟩
      exact (not_lt_of_ge (show x ≤ κ t from htS)) hh
  exact ⟨a, fun t => ⟨fun ht => le_trans ha (hκ ht), hlow t⟩⟩

private theorem firstCrossing_displacement (κ : unitInterval → unitInterval)
    {x a : unitInterval} (ha : ∀ t, a ≤ t ↔ x ≤ κ t) {δ : ℝ} (hδ : 0 ≤ δ)
    (hκ : ∀ t, |(κ t : ℝ) - t| ≤ δ) : |(a : ℝ) - x| ≤ δ := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hx : (x : ℝ) ≤ κ a := (ha a).mp le_rfl
    have hh := (abs_le.mp (hκ a)).2
    linarith
  · let t : unitInterval := ⟨min 1 ((x : ℝ) + δ),
      le_min zero_le_one (add_nonneg x.2.1 hδ), min_le_left _ _⟩
    by_cases h : 1 ≤ (x : ℝ) + δ
    · linarith [a.2.2]
    · have heq : (t : ℝ) = (x : ℝ) + δ := min_eq_right (le_of_not_ge h)
      have hh := (abs_le.mp (hκ t)).1
      have hxt : x ≤ κ t := by change (x : ℝ) ≤ κ t; linarith
      have hat : (a : ℝ) ≤ t := (ha t).mpr hxt
      linarith

private theorem partition_oscillation_le_terminal {f : D 1 ℝ}
    (hterm : ContinuousAt f ⟨1, zero_le_one, le_rfl⟩)
    {a b : ℝ} {ε : ℝ} {s t : unitInterval} (has : a ≤ s) (hsb : (s : ℝ) < b)
    (hat : a ≤ t) (htb : (t : ℝ) ≤ b) (hboundary : (t : ℝ) = b → b = 1)
    (hosc : ∀ u v : unitInterval, a ≤ u → (u : ℝ) < b → a ≤ v →
      (v : ℝ) < b → dist (f u) (f v) ≤ ε) :
    dist (f s) (f t) ≤ ε := by
  by_cases ht : (t : ℝ) < b
  · exact hosc s t has hsb hat ht
  have htEq : (t : ℝ) = b := le_antisymm htb (le_of_not_gt ht)
  have hb := hboundary htEq
  have ht1 : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (htEq.trans hb)
  subst t
  let e : unitInterval := ⟨1, zero_le_one, le_rfl⟩
  have hne : (𝓝[<] e).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, show (s : ℝ) < 1 from hb ▸ hsb⟩
  have htend : Tendsto (fun u => dist (f s) (f u)) (𝓝[<] e) (𝓝 (dist (f s) (f e))) :=
    ((continuous_const.continuousAt (x := e)).dist hterm).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  have ha' : a < (e : ℝ) := has.trans_lt (by simpa [e, hb] using hsb)
  filter_upwards [self_mem_nhdsWithin,
    (continuous_subtype_val.continuousAt.eventually (lt_mem_nhds ha')).filter_mono
      (nhdsWithin_le_nhds : 𝓝[<] e ≤ 𝓝 e)] with u hu haU
  exact hosc s u has hsb haU.le (by rw [hb]; exact (show (u : ℝ) < (e : ℝ) from hu))

/-- Near-identity monotone càdlàg clocks preserve Skorokhod convergence at paths
continuous at the terminal time. A clock may reach its terminal value early. -/
theorem tendsto_comp_of_monotone_clocks {u v : ℕ → D 1 ℝ} {f : D 1 ℝ}
    (hu : Tendsto u atTop (𝓝 f))
    (hf : ContinuousAt f ⟨1, zero_le_one, le_rfl⟩)
    (κ : ℕ → unitInterval → unitInterval) (hκ : ∀ n, Monotone (κ n))
    (hkr : ∀ n t, ContinuousWithinAt (κ n) (Ioi t) t)
    (hk1 : ∀ n, κ n ⟨1, zero_le_one, le_rfl⟩ = ⟨1, zero_le_one, le_rfl⟩)
    (hk : TendstoUniformly κ id atTop)
    (hv : ∀ n t, v n t = u n (κ n t)) :
    Tendsto v atTop (𝓝 f) := by
  classical
  let e : unitInterval := ⟨1, zero_le_one, le_rfl⟩
  let z : unitInterval := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨σ, hσ, hpath⟩ := tendsto_iff_exists_timeChange.mp hu
  let γ (n : ℕ) (t : unitInterval) := (σ n).symm (κ n t)
  have hg (n : ℕ) : Monotone (γ n) := (σ n).symm.monotone.comp (hκ n)
  have hgr (n : ℕ) (t : unitInterval) : ContinuousWithinAt (γ n) (Ioi t) t :=
    (σ n).symm.continuous.continuousAt.comp_continuousWithinAt (hkr n t)
  have hg1 (n : ℕ) : γ n e = e := by
    change (σ n).symm (κ n e) = e
    rw [hk1]
    exact (σ n).symm.map_top
  have hnσ (n : ℕ) (t : unitInterval) :
      |(σ n t : ℝ) - t| ≤ ⨆ s, |(σ n s : ℝ) - s| := by
    refine le_ciSup (f := fun s : unitInterval => |(σ n s : ℝ) - s|) ⟨1, ?_⟩ t
    rintro _ ⟨s, rfl⟩
    exact abs_le.mpr ⟨by linarith [(σ n s).2.1, s.2.2],
      by linarith [(σ n s).2.2, s.2.1]⟩
  have hgclose (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ t, |(γ n t : ℝ) - t| ≤ δ := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hk (δ / 2) (half_pos hδ),
      Metric.tendsto_nhds.mp hσ (δ / 2) (half_pos hδ)] with n hn hsn t
    have ht := hn t
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq, id_eq] at ht
    have hσt := hnσ n (γ n t)
    have hEq : σ n (γ n t) = κ n t := (σ n).apply_symm_apply _
    rw [hEq, abs_sub_comm] at hσt
    rw [Real.dist_eq, sub_zero] at hsn
    have hlarge := hσt.trans_lt ((le_abs_self _).trans_lt hsn)
    exact (abs_sub_le (γ n t : ℝ) (κ n t) t).trans
      (by linarith)
  have huclose (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t, dist (u n (σ n t)) (f t) ≤ ε := by
    filter_upwards [Metric.tendsto_nhds.mp hpath ε hε] with n hn t
    rw [Real.dist_eq, sub_zero] at hn
    refine (le_ciSup ?_ t).trans ((le_abs_self _).trans hn.le)
    obtain ⟨U, hU⟩ := (isBounded_range (u n)).bddAbove
    obtain ⟨L, hL⟩ := (isBounded_range (u n)).bddBelow
    obtain ⟨F, hF⟩ := (isBounded_range f).bddAbove
    obtain ⟨G, hG⟩ := (isBounded_range f).bddBelow
    refine ⟨max (U - G) (F - L), ?_⟩
    rintro _ ⟨t, rfl⟩
    change dist (u n (σ n t)) (f t) ≤ _
    rw [Real.dist_eq, abs_le]
    constructor
    · linarith [hL (mem_range_self (σ n t)), hF (mem_range_self t), le_max_right (U - G) (F - L)]
    · linarith [hU (mem_range_self (σ n t)), hG (mem_range_self t), le_max_left (U - G) (F - L)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, p, hp0, hp1, hp, hosc⟩ := exists_partition_dist_le f zero_le_one (by positivity : 0 < ε / 3)
  let x (i : Fin (N + 1)) : unitInterval :=
    ⟨p i, ⟨hp0 ▸ hp.monotone (Fin.zero_le i), hp1 ▸ hp.monotone (Fin.le_last i)⟩⟩
  have hx : StrictMono x := fun _ _ h => hp h
  have hx0 : x 0 = z := Subtype.ext hp0
  have hx1 : x (Fin.last N) = e := Subtype.ext hp1
  have hN : 0 < N := by
    by_contra hn
    obtain rfl : N = 0 := Nat.eq_zero_of_not_pos hn
    exact zero_ne_one (hp0.symm.trans hp1)
  let gaps := Finset.univ.image (fun i : Fin N => p i.succ - p i.castSucc)
  have hgn : gaps.Nonempty := Finset.Nonempty.image (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) _
  let d := gaps.min' hgn
  have hd : 0 < d := by
    have hh := Finset.min'_mem gaps hgn
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hh
    change 0 < gaps.min' hgn
    rw [← hi]
    exact sub_pos.mpr (hp i.castSucc_lt_succ)
  let δ := min (ε / 3) (d / 3)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hgap (i : Fin N) : 2 * δ < p i.succ - p i.castSucc := by
    have hle : d ≤ p i.succ - p i.castSucc :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hδd : δ ≤ d / 3 := min_le_right _ _
    linarith
  filter_upwards [hgclose δ hδ, huclose (ε / 3) (by positivity)] with n hγ huε
  choose a ha using clock_firstCrossing_of_rightContinuous (γ n) (hg n) (hgr n) (hg1 n)
  let y (i : Fin (N + 1)) := if i = 0 then z else if i = Fin.last N then e else a (x i)
  have hy0 : y 0 = z := by simp [y]
  have hlast : Fin.last N ≠ 0 := fun h => hN.ne' (congrArg Fin.val h)
  have hy1 : y (Fin.last N) = e := by simp [y, hlast]
  have hxy (i : Fin (N + 1)) : |(y i : ℝ) - x i| ≤ δ := by
    by_cases h0 : i = 0
    · subst i; simp [hy0, hx0, hδ.le]
    by_cases h1 : i = Fin.last N
    · subst i; simp [hy1, hx1, hδ.le]
    simp only [y, h0, h1, ↓reduceIte]
    exact firstCrossing_displacement (γ n) (ha (x i)) hδ.le hγ
  have hy : StrictMono y := by
    intro i j hij
    have hh := partition_gap_lt p hp hgap hij
    have hi := (abs_le.mp (hxy i)).2
    have hj := (abs_le.mp (hxy j)).1
    change (y i : ℝ) < y j
    change (y i : ℝ) - p i ≤ δ at hi
    change -δ ≤ (y j : ℝ) - p j at hj
    linarith
  obtain ⟨τ, hτ, hτδ⟩ := exists_align_timeGrids_displacement x y hx hy hp0
    (by exact congrArg Subtype.val hy0) hp1 (by exact congrArg Subtype.val hy1)
    hδ.le hxy
  have hosc' (t : unitInterval) : dist (f t) (f (γ n (τ t))) ≤ ε / 3 := by
    by_cases ht : (t : ℝ) = 1
    · have hte : t = e := Subtype.ext ht
      rw [hte, show τ e = e from τ.map_top, hg1, dist_self]
      positivity
    obtain ⟨i, hi, hi'⟩ := exists_halfOpen_partition_block p (u := (t : ℝ)) (by rw [hp0]; exact t.2.1)
      (by rw [hp1]; exact lt_of_le_of_ne t.2.2 ht)
    have hiY : y i.castSucc ≤ τ t := by rw [← hτ]; exact τ.monotone hi
    have hjY : τ t < y i.succ := by rw [← hτ]; exact τ.strictMono hi'
    have hleft : p i.castSucc ≤ γ n (τ t) := by
      by_cases h0 : i.castSucc = 0
      · rw [h0, hp0]
        exact (γ n (τ t)).2.1
      have h1 : i.castSucc ≠ Fin.last N := by
        intro h
        have hh := congrArg Fin.val h
        exact i.isLt.ne hh
      simp only [y, h0, h1, ↓reduceIte] at hiY
      exact (ha _ _).mp hiY
    have hright : (γ n (τ t) : ℝ) ≤ p i.succ := by
      by_cases h1 : i.succ = Fin.last N
      · rw [h1, hp1]
        exact (γ n (τ t)).2.2
      have h0 : i.succ ≠ 0 := by simp
      simp only [y, h0, h1, ↓reduceIte] at hjY
      exact le_of_lt (lt_of_not_ge (fun h => hjY.not_ge ((ha _ _).mpr h)))
    apply partition_oscillation_le_terminal hf hi hi' hleft hright _ (hosc i)
    intro heq
    by_contra hn
    have h1 : i.succ ≠ Fin.last N := fun h => hn (h ▸ hp1)
    have h0 : i.succ ≠ 0 := by simp
    simp only [y, h0, h1, ↓reduceIte] at hjY
    exact hjY.not_ge ((ha _ _).mpr (show (x i.succ : ℝ) ≤ γ n (τ t) from heq.ge))
  rw [dist_comm]
  refine (dist_le_of_alignment f (v n) τ hτδ (ε := 2 * (ε / 3)) (fun t => ?_)).trans_lt
    (max_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by linarith))
  rw [hv, ← show σ n (γ n (τ t)) = κ n (τ t) from (σ n).apply_symm_apply _]
  have hh := dist_triangle (f t) (f (γ n (τ t))) (u n (σ n (γ n (τ t))))
  have h2 := huε (γ n (τ t))
  rw [dist_comm] at h2
  linarith [hosc' t]

open LukaSmall in
/-- The mask clock is nondecreasing because each new mask bit removes at most one
position from the unmasked prefix. -/
theorem monotone_maskClock {m K : ℕ} (l : BinaryBridge m K) : Monotone (maskClock l) := by
  have hp : Monotone (fun k : Fin (m + 1) => k.val -
      BGW.Probability.WeightedBridge.position l.1 k) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    rw [BGW.Probability.WeightedBridge.position_succ, Fin.val_succ, Fin.val_castSucc]
    have h := l.2 k
    omega
  intro s t hst
  have hi : maskGridIndex m s ≤ maskGridIndex m t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg m))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hp hi) (by positivity)

open LukaSmall in
/-- The mask clock reaches the end of the nonleaf bridge at time one. -/
theorem maskClock_one {m K : ℕ} (hmK : K < m) (l : BinaryBridge m K) :
    maskClock l ⟨1, zero_le_one, le_rfl⟩ = ⟨1, zero_le_one, le_rfl⟩ := by
  have he : maskGridIndex m ⟨1, zero_le_one, le_rfl⟩ = Fin.last m := by
    apply Fin.ext
    simp [maskGridIndex]
  apply Subtype.ext
  change (((maskGridIndex m ⟨1, zero_le_one, le_rfl⟩).val -
    BGW.Probability.WeightedBridge.position l.1 (maskGridIndex m ⟨1, zero_le_one, le_rfl⟩) : ℕ) :
    ℝ) / (m - K : ℕ) = 1
  rw [he, BGW.Probability.WeightedBridge.position_last, Fin.val_last]
  exact div_self (by exact_mod_cast (Nat.sub_pos_of_lt hmK).ne')

open LukaSmall in
/-- Taking the floor of a finite mask grid gives a right-continuous clock. -/
theorem continuousWithinAt_maskClock {m K : ℕ} (l : BinaryBridge m K) (t : unitInterval) :
    ContinuousWithinAt (maskClock l) (Ioi t) t := by
  let a (s : unitInterval) := (m : ℝ) * (s : ℝ)
  have hc : Continuous a := continuous_const.mul continuous_subtype_val
  have ha : Tendsto a (𝓝[>] t) (𝓝[≥] (a t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with s hs
         exact mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg m)⟩
  have hfloor := (tendsto_floor_right_pure_floor (a t)).comp ha
  have he : ∀ᶠ s in 𝓝[>] t, maskGridIndex m s = maskGridIndex m t := by
    have hh := (tendsto_pure.mp hfloor)
    filter_upwards [hh] with s hs
    apply Fin.ext
    change ⌊a s⌋₊ = ⌊a t⌋₊
    simpa only [Function.comp_apply, Int.floor_toNat] using congrArg Int.toNat hs
  unfold ContinuousWithinAt
  refine tendsto_const_nhds.congr' ?_
  exact he.mono (fun s hs => by simp only [maskClock, hs])

open LukaSmall in
/-- The separated mask clock preserves a nonleaf path limit with a continuous
terminal value. Interior jumps of the limit are allowed. -/
theorem tendsto_comp_maskClock {m K : ℕ → ℕ} {u v : ℕ → D 1 ℝ} {f : D 1 ℝ}
    (l : ∀ n, BinaryBridge (m n) (K n)) (hmK : ∀ n, K n < m n)
    (hu : Tendsto u atTop (𝓝 f))
    (hf : ContinuousAt f ⟨1, zero_le_one, le_rfl⟩)
    (hclock : TendstoUniformly (fun n t => maskClock (l n) t) id atTop)
    (hv : ∀ n t, v n t = u n (maskClock (l n) t)) :
    Tendsto v atTop (𝓝 f) :=
  tendsto_comp_of_monotone_clocks hu hf _ (fun n => monotone_maskClock (l n))
    (fun n => continuousWithinAt_maskClock (l n)) (fun n => maskClock_one (hmK n) (l n))
    hclock hv

end BiconditionedTreesMaps.LukaBoundary
