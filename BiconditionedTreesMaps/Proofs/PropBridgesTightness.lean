module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
public import BGW.StableTrees.WalkPathTightness
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.TightNormed

/-! Skorokhod tightness for independent sums with row-dependent step laws.

The modulus argument follows BGW's fixed-law proof, with the short-block estimates
supplied uniformly over the row-dependent laws.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open BGW.Probability.RealWalk BGW.Skorokhod BGW.StableTrees
open scoped ENNReal Topology

namespace BiconditionedTreesMaps.PropBridges

private theorem remainder_safe (ν : ProbabilityMeasure ℝ) (j : ℕ) {r η : ℝ}
    (hη : η ≤ 1 / 2)
    (htail : (sumLaw ν j : Measure ℝ).real {x | r < |x|} ≤ η) :
    (1 / 2 : ℝ) ≤ (sumLaw ν j : Measure ℝ).real {x | |x| ≤ r} := by
  have heq : {x : ℝ | |x| ≤ r} = {x | r < |x|}ᶜ := by
    ext x
    simp
  rw [heq, measureReal_compl (measurableSet_lt measurable_const continuous_abs.measurable), probReal_univ]
  linarith

/-- Weak convergence of all sublinear sums to zero gives uniform small-block maximal bounds. -/
theorem row_small_block_max (ν : ℕ → ProbabilityMeasure ℝ)
    (hmov : ∀ {q j : ℕ → ℕ}, Tendsto q atTop atTop →
      Tendsto (fun n => (j n : ℝ) / q n) atTop (𝓝 0) →
      Tendsto (fun n => sumLaw (ν (q n)) (j n)) atTop (𝓝 (diracProba 0))) :
    ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (m : ℝ) ≤ δ * n + 2 → maxTail (ν n) m ε ≤ η := by
  intro ε hε η hη
  let r := ε / 2
  let e := min (η / 2) (1 / 2)
  have he : 0 < e := lt_min (half_pos hη) (by norm_num)
  have hr : 0 < r := half_pos hε
  have htail : ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ δ * n + 2 →
      (sumLaw (ν n) m : Measure ℝ).real {x | r < |x|} ≤ e := by
    by_contra! h
    have hex (i : ℕ) : ∃ q ≥ i + 1, ∃ j : ℕ,
        (j : ℝ) ≤ (1 / (i + 1 : ℝ)) * q + 2 ∧
          e < (sumLaw (ν q) j : Measure ℝ).real {x | r < |x|} :=
      h (1 / (i + 1 : ℝ)) (by positivity) (i + 1)
    choose q hq j hj hbad using hex
    have hqtop : Tendsto q atTop atTop :=
      tendsto_atTop.mpr fun N => (eventually_ge_atTop N).mono fun n hn =>
        hn.trans ((Nat.le_succ n).trans (hq n))
    have hjzero : Tendsto (fun n => (j n : ℝ) / q n) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (show Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop from
            tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop)
      have h₂ : Tendsto (fun n => 2 / (q n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hqtop)).const_mul (2 : ℝ)
      have hupper := h₁.add h₂
      rw [zero_add] at hupper
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      · intro n
        positivity
      · intro n
        have hqpos : (0 : ℝ) < q n := by exact_mod_cast (Nat.zero_lt_of_lt (hq n))
        rw [div_le_iff₀ hqpos, add_mul, div_mul_cancel₀ _ hqpos.ne']
        exact hj n
    have hclosed : IsClosed {y : ℝ | r ≤ |y|} := isClosed_le continuous_const continuous_abs
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hmov hqtop hjzero) hclosed
    have hzero : (diracProba (0 : ℝ) : Measure ℝ) {y : ℝ | r ≤ |y|} = 0 := by
      simp [diracProba, Measure.dirac_apply' _ hclosed.measurableSet, not_le_of_gt hr]
    rw [hzero] at hlim
    have hsmall := eventually_lt_of_limsup_lt (hlim.trans_lt (ENNReal.ofReal_pos.mpr he))
      (by isBoundedDefault)
    obtain ⟨n, hn⟩ := hsmall.exists
    have hmono : (sumLaw (ν (q n)) (j n) : Measure ℝ) {y | r < |y|} ≤
        (sumLaw (ν (q n)) (j n) : Measure ℝ) {y | r ≤ |y|} :=
      measure_mono fun y hy => (show r < |y| from hy).le
    exact (not_lt_of_ge ((ENNReal.toReal_le_of_le_ofReal he.le (hmono.trans hn.le)))) (hbad n)
  obtain ⟨δ, hδ, N, hN⟩ := htail
  refine ⟨δ, hδ, N, fun n hn m hm => ?_⟩
  have hmax := maximal_le_two_mul_tail (ν n) m r (fun j hj => remainder_safe (ν n) j
    (min_le_right _ _) (hN n hn j ((Nat.cast_le.mpr hj).trans hm)))
  have heq : 2 * r = ε := by dsimp [r]; ring
  rw [heq] at hmax
  exact hmax.trans (by linarith [hN n hn m hm, min_le_left (η / 2) (1 / 2)])

/-- Uniform short-block maximal bounds control the Skorokhod modulus for triangular rows.
The exit-count estimate is applied to the law of each row. -/
theorem row_stepPath_modulus_eventually (ν : ℕ → ProbabilityMeasure ℝ) (B : ℕ → ℝ)
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hsmall : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (m : ℝ) ≤ δ * n + 2 → maxTail (ν n) m (ε * B n) ≤ η)
    {T : ℝ} (hT : 0 < T) :
    ∀ ε > 0, ∀ η > 0, ∃ δ : ℝ, 0 < δ ∧ δ < T ∧ ∃ N : ℕ, ∀ n ≥ N,
      (stepPathLaw (ν n) T B n : Measure (D T ℝ)) {f | ε < cadlagModulus f δ} ≤
        ENNReal.ofReal η := by
  intro ε hε η hη
  let e := ε / 8
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨a, ha, Nsafe, hsafe⟩ := hsmall e he (1 / 2) (by norm_num)
  let C := 2 * (2 * T / a + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  let q := η / (2 * (C + 2))
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨α, hα, Nshort, hshort⟩ := hsmall e he q hq
  let δ := min (α / 4) (T / 8)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδα : δ ≤ α / 4 := min_le_left _ _
  have hδT4 : 4 * δ < T := by
    have hδT : δ ≤ T / 8 := min_le_right _ _
    dsimp [δ] at hδT ⊢
    nlinarith [hT]
  have hδT : δ < T := by linarith
  have hδT2 : 2 * δ ≤ T := by linarith
  obtain ⟨Npos, hpos⟩ := Filter.eventually_atTop.1 hB
  let L := fun n : ℕ => ⌊a * (n : ℝ)⌋₊
  have hLtop : Tendsto L atTop atTop := by
    simpa [L] using tendsto_nat_floor_mul_atTop a ha
  obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.1
    (hLtop.eventually (Filter.eventually_ge_atTop 2))
  have hαtop : Tendsto (fun n : ℕ => α * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
  obtain ⟨Nα, hNα⟩ := Filter.eventually_atTop.1
    (hαtop.eventually (Filter.eventually_ge_atTop 2))
  let N := max Nsafe (max Nshort (max Npos (max NL Nα)))
  refine ⟨δ, hδpos, hδT, N, ?_⟩
  intro n hn
  have hnSafe : Nsafe ≤ n := by
    apply le_trans (le_max_left _ _)
    exact hn
  have hnShort : Nshort ≤ n := by
    apply le_trans (le_max_left _ _)
    apply le_trans (le_max_right _ _)
    exact hn
  have hnPos : Npos ≤ n := by
    apply le_trans (le_max_left _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    exact hn
  have hnL : NL ≤ n := by
    apply le_trans (le_max_left _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    exact hn
  have hnα : Nα ≤ n := by
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    exact hn
  have hnB : 0 < B n := hpos n hnPos
  let M := ⌊(n : ℝ) * T⌋₊
  let Lₙ := L n
  let mclose := ⌈2 * (n : ℝ) * δ + 2⌉₊
  let minitial := ⌊2 * (n : ℝ) * δ⌋₊
  let mterminal := ⌊(n : ℝ) * T⌋₊ - ⌊(n : ℝ) * (T - 2 * δ)⌋₊
  have hLnat : 2 ≤ Lₙ := hNL n hnL
  have hLcast : 2 ≤ (Lₙ : ℝ) := by exact_mod_cast hLnat
  have han : 2 ≤ a * (n : ℝ) := by
    have hfloor : (Lₙ : ℝ) ≤ a * (n : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.floor_le (by positivity)
    linarith
  have hLlower : a * (n : ℝ) / 2 ≤ (Lₙ : ℝ) := by
    have hfloor : a * (n : ℝ) - 1 < (Lₙ : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.sub_one_lt_floor _
    nlinarith
  have hLsafe : (Lₙ : ℝ) ≤ a * (n : ℝ) + 2 := by
    have hfloor : (Lₙ : ℝ) ≤ a * (n : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.floor_le (by positivity)
    linarith
  have hsafeN := hsafe n hnSafe Lₙ hLsafe
  have hαn : 2 ≤ α * (n : ℝ) := hNα n hnα
  have hshort_bound (m : ℕ) (hm : (m : ℝ) ≤ α * (n : ℝ) + 2) :
      maxTail (ν n) m (e * B n) ≤ q := hshort n hnShort m hm
  have hMupper : (M : ℝ) ≤ (n : ℝ) * T := by
    dsimp [M]
    exact Nat.floor_le (by positivity)
  have hLpos : 0 < (Lₙ : ℝ) := by positivity
  have hratio : (M : ℝ) / (Lₙ : ℝ) ≤ 2 * T / a := by
    apply (div_le_iff₀ hLpos).2
    calc
      (M : ℝ) ≤ (n : ℝ) * T := hMupper
      _ = (2 * T / a) * (a * (n : ℝ) / 2) := by field_simp [ha.ne']
      _ ≤ (2 * T / a) * (Lₙ : ℝ) :=
        mul_le_mul_of_nonneg_left hLlower (le_of_lt (by positivity))
  have hfactor : 2 * ((M : ℝ) / (Lₙ : ℝ) + 1) ≤ C := by
    dsimp [C]
    linarith
  have hcloseLen : (mclose : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hceil := Nat.ceil_le_floor_add_one (2 * (n : ℝ) * δ + 2)
    have hfloor :
        (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) ≤ 2 * (n : ℝ) * δ + 2 :=
      Nat.floor_le (by positivity)
    have hceilCast : (mclose : ℝ) ≤ 2 * (n : ℝ) * δ + 3 := by
      calc
        (mclose : ℝ) ≤ (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) + 1 := by
          dsimp [mclose]
          exact_mod_cast hceil
        _ ≤ 2 * (n : ℝ) * δ + 3 := by linarith
    nlinarith [hδα, hαn, hceilCast]
  have hinitialLen : (minitial : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hfloor : (minitial : ℝ) ≤ 2 * (n : ℝ) * δ := by
      dsimp [minitial]
      exact Nat.floor_le (by positivity)
    nlinarith [hδα, hαn]
  have hterminalLen : (mterminal : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hbound := floor_sub_floor_le n hδpos.le hδT2
    dsimp [mterminal] at hbound ⊢
    nlinarith [hbound, hδα, hαn]
  have hclose :
      (iidLaw (ν n) : Measure (ℕ → ℝ)).real
        {ω | closeExit M (e * B n) mclose ω} ≤ C * q := by
    calc
      _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * maxTail (ν n) mclose (e * B n) :=
        measure_closeExit_le_of_safe (ν n) (mul_pos he hnB) (by omega)
          hsafeN mclose
      _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * q :=
        mul_le_mul_of_nonneg_left (hshort_bound mclose hcloseLen) (by positivity)
      _ ≤ C * q := mul_le_mul_of_nonneg_right hfactor hq.le
  have hinitial :
      (iidLaw (ν n) : Measure (ℕ → ℝ)).real
        {ω | initialBad T n (B n) e δ ω} ≤ q := by
    calc
      _ ≤ maxTail (ν n) minitial (e * B n) :=
        measureReal_initialBad_le (ν n) T n hnB
      _ ≤ q := hshort_bound minitial hinitialLen
  have hterminal :
      (iidLaw (ν n) : Measure (ℕ → ℝ)).real
        {ω | terminalBad T n (B n) e δ ω} ≤ q := by
    calc
      _ ≤ maxTail (ν n) mterminal (e * B n) :=
        measureReal_terminalBad_le (ν n) (T := T) n hnB hδpos.le hδT2
      _ ≤ q := hshort_bound mterminal hterminalLen
  have hsum :
      (iidLaw (ν n) : Measure (ℕ → ℝ)).real
          {ω | closeExit M (e * B n) mclose ω} +
        (iidLaw (ν n) : Measure (ℕ → ℝ)).real
          {ω | initialBad T n (B n) e δ ω} +
        (iidLaw (ν n) : Measure (ℕ → ℝ)).real
          {ω | terminalBad T n (B n) e δ ω} ≤ η := by
    calc
      _ ≤ C * q + q + q := add_le_add (add_le_add hclose hinitial) hterminal
      _ = η / 2 := by dsimp [q]; field_simp; ring
      _ ≤ η := by linarith
  have hnOne : 1 ≤ n := by
    have hnZero : n ≠ 0 := by
      intro hnZero
      subst n
      norm_num at han
    exact Nat.one_le_iff_ne_zero.mpr hnZero
  have hmod := stepPathLaw_modulus_le (ν n) hT B hnOne hnB he hδpos hδT4
  have hsubset : {f : D T ℝ | ε < cadlagModulus f δ} ⊆
      {f | 4 * e < cadlagModulus f δ} := by
    intro f hf
    have heps : 4 * e < ε := by dsimp [e]; linarith
    exact lt_trans heps hf
  calc
    _ ≤ (stepPathLaw (ν n) T B n : Measure (D T ℝ)) {f | 4 * e < cadlagModulus f δ} :=
      measure_mono hsubset
    _ ≤ ENNReal.ofReal
        ((iidLaw (ν n) : Measure (ℕ → ℝ)).real
            {ω | closeExit M (e * B n) mclose ω} +
          (iidLaw (ν n) : Measure (ℕ → ℝ)).real {ω | initialBad T n (B n) e δ ω} +
          (iidLaw (ν n) : Measure (ℕ → ℝ)).real {ω | terminalBad T n (B n) e δ ω}) := by
      simpa [M, mclose, e] using hmod
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hsum

/-- Tightness of the step paths from uniform short-block bounds and compact containment. -/
theorem isTightMeasureSet_row_stepPathLaw (ν : ℕ → ProbabilityMeasure ℝ) (B : ℕ → ℝ)
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hsmall : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (m : ℝ) ≤ δ * n + 2 → maxTail (ν n) m (ε * B n) ≤ η)
    {T : ℝ} (hT : 0 < T)
    (hlarge : ∀ η > 0, ∃ K : ℝ, ∀ᶠ n in atTop,
      maxTail (ν n) ⌊(n : ℝ) * T⌋₊ (K * B n) ≤ η) :
    IsTightMeasureSet (Set.range fun n => (stepPathLaw (ν n) T B n : Measure (D T ℝ))) := by
  apply isTightMeasureSet_of_cadlagModulus_eventually
  · intro n
    exact isTightMeasureSet_stepPathLaw_singleton (ν n) T B n
  · intro η hη
    obtain ⟨K, hK⟩ := hlarge η hη
    have h := (hK.and hB).mono fun n hn =>
      (stepPathLaw_not_mem_Icc_le (ν n) hT B n hn.2 K).trans (ENNReal.ofReal_le_ofReal hn.1)
    exact ⟨Set.Icc (-K) K, Metric.isBounded_Icc _ _, eventually_atTop.1 h⟩
  · exact row_stepPath_modulus_eventually ν B hB hsmall hT

/-- Tightness of all sums of bounded proportional length gives compact
containment for the row step paths. -/
theorem row_horizon_max (ν : ℕ → ProbabilityMeasure ℝ)
    (P : ℝ → ProbabilityMeasure ℝ)
    (hmov : ∀ {q k : ℕ → ℕ} {t : ℝ}, Tendsto q atTop atTop → 0 ≤ t →
      Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 t) →
      Tendsto (fun n => sumLaw (ν (q n)) (k n)) atTop (𝓝 (P t))) :
    ∀ η > 0, ∃ K : ℝ, ∀ᶠ n in atTop, maxTail (ν n) n K ≤ η := by
  intro η hη
  let e := min (η / 2) (1 / 2)
  have he : 0 < e := lt_min (half_pos hη) (by norm_num)
  have htail : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ j ≤ n,
      (sumLaw (ν n) j : Measure ℝ).real {x | K < |x|} ≤ e := by
    by_contra ht
    push Not at ht
    have hex (i : ℕ) : ∃ q ≥ i + 1, ∃ j ≤ q,
        e < (sumLaw (ν q) j : Measure ℝ).real {x | (i : ℝ) < |x|} := by
      obtain ⟨q, hq, j, hj, hj'⟩ := frequently_atTop.mp (ht (i : ℝ)) (i + 1)
      exact ⟨q, hq, j, hj, hj'⟩
    choose q hq j hj hbad using hex
    have hqtop : Tendsto q atTop atTop :=
      tendsto_atTop.mpr fun N => (eventually_ge_atTop N).mono fun n hn =>
        hn.trans ((Nat.le_succ n).trans (hq n))
    let prop := fun n => (j n : ℝ) / q n
    have hmem (n : ℕ) : prop n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [prop]; positivity,
        div_le_one_of_le₀ (by exact_mod_cast hj n) (Nat.cast_nonneg _)⟩
    obtain ⟨t, ht, r, hr, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    have hsum := hmov (q := q ∘ r) (k := j ∘ r) (hqtop.comp hr.tendsto_atTop) ht.1 hlim
    have htail := tendsto_measure_norm_gt_of_isTightMeasureSet (S := {(P t : Measure ℝ)})
      (isTightMeasureSet_singleton : IsTightMeasureSet {(P t : Measure ℝ)})
    have hsmall := htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))
    obtain ⟨K, hK⟩ := hsmall.exists
    have hK' : (P t : Measure ℝ) {x | K < |x|} < ENNReal.ofReal e := by
      simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, Real.norm_eq_abs] using hK
    have hF : IsClosed {x : ℝ | K + 1 ≤ |x|} := isClosed_le continuous_const continuous_abs
    have hp : (P t : Measure ℝ) {x | K + 1 ≤ |x|} < ENNReal.ofReal e :=
      (measure_mono fun x hx => (lt_add_one K).trans_le hx).trans_lt hK'
    have hupper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hsum hF
    have hevent := eventually_lt_of_limsup_lt (hupper.trans_lt hp) (by isBoundedDefault)
    obtain ⟨n, hn, hnK⟩ := (hevent.and ((tendsto_natCast_atTop_atTop.comp
      hr.tendsto_atTop).eventually_ge_atTop (K + 1))).exists
    have hm : (sumLaw (ν (q (r n))) (j (r n)) : Measure ℝ) {x | (r n : ℝ) < |x|} ≤
        (sumLaw (ν (q (r n))) (j (r n)) : Measure ℝ) {x | K + 1 ≤ |x|} :=
      measure_mono fun x hx => hnK.trans (show (r n : ℝ) < |x| from hx).le
    exact (not_lt_of_ge (ENNReal.toReal_le_of_le_ofReal he.le (hm.trans hn.le))) (hbad (r n))
  obtain ⟨K, hK⟩ := htail
  refine ⟨2 * K, ?_⟩
  filter_upwards [hK] with n hn
  have hmax := maximal_le_two_mul_tail (ν n) n K (fun j hj =>
    remainder_safe (ν n) j (min_le_right _ _) (hn j hj))
  exact hmax.trans (by linarith [hn n le_rfl, min_le_left (η / 2) (1 / 2)])

end BiconditionedTreesMaps.PropBridges
