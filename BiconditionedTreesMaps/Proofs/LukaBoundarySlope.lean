module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryMinimum
import BGW.StableTrees.ExcursionLifetimeScaling
import BGW.StableTrees.StableRegularity
import BGW.Skorokhod.JumpEnumeration
import Mathlib.Data.NNRat.Encodable
import BGW.StableTrees.LadderJumpEstimateAux
public import BGW.Skorokhod.DLocBasic
public import BGW.StableTrees.StableLocalLaw

/-! Regularity of stable paths against lines of finite slope. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.StableTrees
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

private noncomputable def signedPath (σ : ℝ) (f : DLoc) : DLoc :=
  ⟨fun t => σ * f.1 t, f.2.continuous_comp (continuous_const.mul continuous_id)⟩

private theorem measurable_signedPath (σ : ℝ) : Measurable (signedPath σ) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (signedPath σ) (⨆ t,
    MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact (measurable_const.mul (DLoc.measurable_eval t)).comap_le

private theorem measurableSet_strictPassageAbove_lt (x : ℝ) (t : ℝ≥0) :
    MeasurableSet {f : DLoc | DLoc.strictPassageAbove x f < t} :=
  (DLoc.filtration.le t) _ ((DLoc.isStoppingTime_strictPassageAbove x).measurableSet_lt t)

private theorem strictPassageAbove_lt_of_value (f : DLoc) {x : ℝ} {s t : ℝ≥0}
    (hs : s < t) (hx : x < f.1 s) : DLoc.strictPassageAbove x f < t := by
  exact iInf_lt_iff.mpr ⟨s, iInf_lt_iff.mpr ⟨hx, WithTop.coe_lt_coe.mpr hs⟩⟩

/-- Almost surely the stable path exceeds every prescribed line of finite slope
arbitrarily close to zero. Either sign can be used. -/
theorem ae_stableLocalLaw_above_slope {α : ℝ} (hα : 1 < α ∧ α ≤ 2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (lam : ℝ) :
    ∀ᵐ f ∂(stableLocalLaw α : Measure DLoc),
      ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ lam * (t : ℝ) < σ * f.1 t := by
  let P : Measure DLoc := stableLocalLaw α
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let B (n : ℕ) := {f : DLoc | ¬ (DLoc.strictPassageAbove (δ n) (signedPath σ f) < (1 : ℝ≥0))}
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    ((measurableSet_strictPassageAbove_lt (δ n) 1).preimage (measurable_signedPath σ)).compl
  have hδ : Tendsto δ atTop (𝓝 0) := by
    exact (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have hB (n : ℕ) (f : DLoc) : f ∈ B n ↔ ∀ t : ℝ≥0, t < 1 → σ * f.1 t ≤ δ n := by
    constructor
    · intro h t ht
      exact le_of_not_gt fun hval => h (strictPassageAbove_lt_of_value _ ht hval)
    · intro h hf
      obtain ⟨q, hq0, hqt, hval⟩ := (DLoc.strictPassageAbove_lt_iff _ _ _).mp hf
      have ht : Real.toNNReal q < 1 := by
        exact_mod_cast (Real.toNNReal_lt_iff_lt_coe (by exact_mod_cast hq0)).2 hqt
      exact (not_lt_of_ge (h _ ht)) hval
  have hBa : Antitone B := by
    intro m n hmn f hf
    apply (hB m f).mpr
    intro t ht
    apply ((hB n f).mp hf t ht).trans
    exact inv_anti₀ (show 0 < (m : ℝ) + 1 by positivity)
      (show (m : ℝ) + 1 ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hB₀ : P (⋂ n, B n) = 0 := by
    suffices h : ∀ᵐ f ∂P, f ∉ ⋂ n, B n by
      have hh := ae_iff.mp h
      rwa [show {f | ¬ f ∉ ⋂ n, B n} = ⋂ n, B n by ext f; simp] at hh
    have hreg : ∀ᵐ f ∂P, ∃ t : ℝ≥0, 0 < t ∧ t < 1 ∧ 0 < σ * f.1 t := by
      rcases hσ with rfl | rfl
      · filter_upwards [ae_regularAboveAtZero_stableLocalLaw hα] with f hf
        simpa [DLoc.eval] using hf 1 one_pos
      · filter_upwards [ae_regularBelowAtZero_stableLocalLaw hα] with f hf
        simpa [DLoc.eval] using hf 1 one_pos
    filter_upwards [hreg] with f hf
    obtain ⟨t, -, ht, hval⟩ := hf
    obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds hval)).exists
    exact fun hb => not_lt_of_ge ((hB n f).mp (mem_iInter.mp hb n) t ht) hn
  have hbad (ε : ℝ≥0) (hε : 0 < ε) :
      P {f | ∀ t : ℝ≥0, 0 < t → t < ε → σ * f.1 t ≤ lam * (t : ℝ)} = 0 := by
    let A := {f : DLoc | ∀ t : ℝ≥0, 0 < t → t < ε → σ * f.1 t ≤ lam * (t : ℝ)}
    have hbound (n : ℕ) : P A ≤ P (B n) := by
      have hpower : 0 < 1 - 1 / α := by
        rw [sub_pos, div_lt_one (zero_lt_one.trans hα.1)]
        exact hα.1
      have hlim : Tendsto (fun c : ℝ => max lam 0 * c ^ (1 / α - 1)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop hpower).const_mul (max lam 0)
        simpa only [neg_sub, mul_zero] using h
      have hδpos : 0 < δ n := by dsimp [δ]; positivity
      have hεR : 0 < (ε : ℝ) := hε
      obtain ⟨c, hc, hδc⟩ := ((eventually_gt_atTop (max 1 (ε : ℝ)⁻¹)).and
        (hlim.eventually (gt_mem_nhds hδpos))).exists
      have hc0 : 0 < c := zero_lt_one.trans ((le_max_left _ _).trans_lt hc)
      let C : Ioi (0 : ℝ) := ⟨c, hc0⟩
      have hcn : 0 < c.toNNReal := Real.toNNReal_pos.mpr hc0
      have hsub : A ⊆ scaleLoc α C ⁻¹' B n := by
        intro f hf
        apply (hB n _).mpr
        intro t ht
        by_cases ht0 : t = 0
        · -- At zero the scaling argument has no positive time to evaluate.
          have hright : Tendsto (fun u : ℝ≥0 => σ * f.1 u) (𝓝[>] 0) (𝓝 (σ * f.1 0)) :=
            (f.2.isRightContinuous 0).const_mul σ
          have hline : Tendsto (fun u : ℝ≥0 => lam * (u : ℝ)) (𝓝[>] 0) (𝓝 0) := by
            simpa only [NNReal.coe_zero, mul_zero] using
              (NNReal.continuous_coe.continuousAt (x := (0 : ℝ≥0))).tendsto.mono_left
                nhdsWithin_le_nhds |>.const_mul lam
          have hf0 : σ * f.1 0 ≤ 0 := le_of_tendsto_of_tendsto hright hline (by
            filter_upwards [Ioo_mem_nhdsGT hε] with u hu
            exact hf u hu.1 hu.2)
          subst t
          change σ * (c ^ (1 / α) * f.1 (0 / c.toNNReal)) ≤ δ n
          rw [zero_div, mul_left_comm]
          exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hc0.le _) hf0).trans hδpos.le
        · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
          have hte : t / c.toNNReal < ε := by
            have htc : (t : ℝ) < (ε : ℝ) * c := (by exact_mod_cast ht : (t : ℝ) < 1).trans
              (by linarith [(inv_lt_iff_one_lt_mul₀ hεR).mp ((le_max_right _ _).trans_lt hc)])
            apply NNReal.coe_lt_coe.mp
            rw [NNReal.coe_div, Real.coe_toNNReal _ hc0.le]
            exact (div_lt_iff₀ hc0).mpr htc
          have hv := hf (t / c.toNNReal) (div_pos htpos hcn) hte
          change σ * (c ^ (1 / α) * f.1 (t / c.toNNReal)) ≤ δ n
          rw [mul_left_comm]
          calc
            _ ≤ c ^ (1 / α) * (lam * ((t : ℝ) / c)) := by
              exact mul_le_mul_of_nonneg_left (by
                simpa only [NNReal.coe_div, Real.coe_toNNReal _ hc0.le] using hv)
                (Real.rpow_nonneg hc0.le _)
            _ = lam * c ^ (1 / α - 1) * (t : ℝ) := by
              rw [Real.rpow_sub_one hc0.ne']
              ring
            _ ≤ max lam 0 * c ^ (1 / α - 1) * 1 := by
              have hr := Real.rpow_nonneg hc0.le (1 / α - 1)
              exact (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hr) t.2).trans
                (mul_le_mul_of_nonneg_left (by exact_mod_cast ht.le)
                  (mul_nonneg (le_max_right _ _) hr))
            _ ≤ δ n := by simpa only [mul_one] using hδc.le
      calc
        P A ≤ P (scaleLoc α C ⁻¹' B n) := measure_mono hsub
        _ = P (B n) := by
          rw [← Measure.map_apply (measurable_scaleLoc α C) (hBm n),
            map_scaleLoc_stableLocalLaw hα C]
    rw [← nonpos_iff_eq_zero, ← hB₀, hBa.measure_iInter (fun n => (hBm n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf hbound
  have he (n : ℕ) : ∀ᵐ f ∂P, ∃ t : ℝ≥0, 0 < t ∧ t < 1 / ((n : ℝ≥0) + 1) ∧
      lam * (t : ℝ) < σ * f.1 t := by
    rw [ae_iff]
    simpa only [not_exists, not_and, not_lt] using hbad (1 / ((n : ℝ≥0) + 1)) (by positivity)
  filter_upwards [ae_all_iff.mpr he] with f hf
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ≥0) hε
  obtain ⟨t, ht, htn, hs⟩ := hf n
  exact ⟨t, ht, htn.trans hn, hs⟩

private def CrossesSlope (σ lam : ℝ) (f : DLoc) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ lam * (t : ℝ) < σ * f.1 t

private theorem measurableSet_crossesSlope (σ lam : ℝ) :
    MeasurableSet {f : DLoc | CrossesSlope σ lam f} := by
  let F (f : DLoc) : DLoc :=
    ⟨fun t => σ * f.1 t - lam * (t : ℝ),
      (signedPath σ f).2.sub ((continuous_const.mul NNReal.continuous_coe).isCadlag)⟩
  have hm : Measurable F := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap F (⨆ t, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    exact ((measurable_const.mul (DLoc.measurable_eval t)).sub measurable_const).comap_le
  convert DLoc.measurableSet_regularAboveAtZero.preimage hm using 1
  ext f
  change CrossesSlope σ lam f ↔ ∀ ε : ℝ≥0, 0 < ε →
    ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ 0 < σ * f.1 t - lam * (t : ℝ)
  simp only [CrossesSlope, sub_pos]

private theorem ae_crossesSlope_shiftAt {α : ℝ} (hα : 1 < α ∧ α ≤ 2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (lam : ℝ)
    {τ : DLoc → ℝ≥0∞} (hτ : IsStoppingTime DLoc.filtration τ) :
    ∀ᵐ f ∂(stableLocalLaw α : Measure DLoc), τ f < ⊤ → CrossesSlope σ lam (DLoc.shiftAt τ f) := by
  let P : Measure DLoc := stableLocalLaw α
  let S : Set DLoc := {f | τ f < ⊤}
  have hae : ∀ᵐ f ∂((P.restrict S).map (DLoc.shiftAt τ)), CrossesSlope σ lam f := by
    rw [map_shiftAt_restrict_stableLocalLaw hα hτ]
    exact Measure.ae_smul_measure (ae_stableLocalLaw_above_slope hα hσ lam) _
  have hS : MeasurableSet S := hτ.measurableSpace_le _ (DLoc.measurableSet_lt_top_stopped hτ)
  exact (ae_restrict_iff' hS).mp
    (ae_of_ae_map (DLoc.measurable_shiftAt hτ).aemeasurable hae)

private theorem firstJumpAbove_eq_of_lt {f g : DLoc} (q : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    {T : ℝ≥0} (hsize : ∀ s : ℝ≥0, 0 < s → s < T → jumpSize f.1 s = jumpSize g.1 s)
    (hlt : firstJumpAbove q ε f.1 < (T : ℝ≥0∞)) :
    firstJumpAbove q ε g.1 = firstJumpAbove q ε f.1 := by
  have hfin : firstJumpAbove q ε f.1 < ⊤ := hlt.trans (WithTop.coe_lt_top _)
  let r : ℝ≥0 := ENNReal.toNNReal (firstJumpAbove q ε f.1)
  have hr : firstJumpAbove q ε f.1 = (r : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hfin.ne).symm
  have hrt : r < T := by
    rw [hr] at hlt
    exact_mod_cast hlt
  obtain ⟨hqr, hrjump, hrmin⟩ := firstJumpAbove_attained f.2 q hε hr
  have hrpos : 0 < r := q.2.trans_lt hqr
  rw [hr]
  apply le_antisymm
  · rw [firstJumpAbove]
    refine iInf_le_of_le r (iInf_le_of_le ⟨hqr, ?_⟩ le_rfl)
    rw [← hsize r hrpos hrt]
    exact hrjump
  · rw [firstJumpAbove]
    apply le_iInf
    intro s
    apply le_iInf
    intro hs
    have hspos : 0 < s := q.2.trans_lt hs.1
    by_cases hst : s < T
    · have hs' : ε < jumpSize f.1 s := by
        rw [hsize s hspos hst]
        exact hs.2
      exact WithTop.coe_le_coe.mpr (hrmin s hs.1 hs')
    · exact WithTop.coe_le_coe.mpr (hrt.le.trans (le_of_not_gt hst))

/-- Immediately after every jump, a compact stable process crosses a prescribed line
through the post-jump value. The statement also includes the initial time. -/
theorem ae_stableProcessLaw_above_slope {α T : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hT : 0 < T) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (lam : ℝ) :
    ∀ᵐ f : D T ℝ ∂(stableProcessLaw α T : Measure (D T ℝ)),
      ∀ t : Set.Icc (0 : ℝ) T, (t : ℝ) < T →
        ((t : ℝ) = 0 ∨ f t ≠ Function.leftLim (⇑f) t) →
        ∀ ε : ℝ, 0 < ε → ∃ s : Set.Icc (0 : ℝ) T,
          (t : ℝ) < s ∧ (s : ℝ) < t + ε ∧
          lam * ((s : ℝ) - t) < σ * (f s - f t) := by
  let Tn : ℝ≥0 := ⟨T, hT.le⟩
  let J (q : ℚ≥0 × {q : ℚ // 0 < q}) (f : DLoc) :=
    firstJumpAbove (q.1 : ℝ≥0) (q.2 : ℚ) f.1
  have hJ (q : ℚ≥0 × {q : ℚ // 0 < q}) : IsStoppingTime DLoc.filtration (J q) :=
    isStoppingTime_firstJumpAbove q.1 q.2.2
  let A (g : DLoc) :=
    CrossesSlope σ lam (DLoc.shiftAt (fun _ => 0) g) ∧
    ∀ q, J q g < (Tn : ℝ≥0∞) → CrossesSlope σ lam (DLoc.shiftAt (J q) g)
  have hAmeas : MeasurableSet {g | A g} := by
    have h0 : IsStoppingTime DLoc.filtration (fun _ : DLoc => 0) := isStoppingTime_const _ _
    have hm (q : ℚ≥0 × {q : ℚ // 0 < q}) :
        MeasurableSet {g | J q g < (Tn : ℝ≥0∞) →
          CrossesSlope σ lam (DLoc.shiftAt (J q) g)} :=
      ((hJ q).measurable' (measurableSet_Iio (a := (Tn : ℝ≥0∞)))).imp
        (DLoc.measurable_shiftAt (hJ q) (measurableSet_crossesSlope σ lam))
    have hM := MeasurableSet.iInter hm
    convert (DLoc.measurable_shiftAt h0 (measurableSet_crossesSlope σ lam)).inter hM using 1
    ext g
    simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    rfl
  let B (f : D T ℝ) := A (extendToDLoc Tn f)
  have hBmeas : MeasurableSet {f | B f} := hAmeas.preimage (measurable_extendToDLoc Tn)
  have hTransfer (x : DLoc) {τ υ : DLoc → ℝ≥0∞} {t : ℝ≥0} (ht : t < Tn)
      (hτ : τ x = (t : ℝ≥0∞))
      (hυ : υ (extendToDLoc Tn (DLoc.restrict Tn x)) = (t : ℝ≥0∞))
      (hx : CrossesSlope σ lam (DLoc.shiftAt τ x)) :
      CrossesSlope σ lam (DLoc.shiftAt υ (extendToDLoc Tn (DLoc.restrict Tn x))) := by
    intro ε hε
    obtain ⟨s, hs, hsb, hval⟩ := hx (min ε (Tn - t)) (lt_min hε (tsub_pos_of_lt ht))
    have hst : t + s < Tn := by
      have hh := hsb.trans_le (min_le_right _ _)
      rw [lt_tsub_iff_right] at hh
      simpa only [add_comm s t] using hh
    have hfin : τ x < ⊤ := by simp [hτ]
    have hfin' : υ (extendToDLoc Tn (DLoc.restrict Tn x)) < ⊤ := by simp [hυ]
    refine ⟨s, hs, hsb.trans_le (min_le_left _ _), ?_⟩
    change _ < σ * DLoc.eval s (DLoc.shiftAt υ (extendToDLoc Tn (DLoc.restrict Tn x)))
    change _ < σ * DLoc.eval s (DLoc.shiftAt τ x) at hval
    rw [DLoc.eval_shiftAt _ _ hfin, hτ, ENNReal.toNNReal_coe] at hval
    rw [DLoc.eval_shiftAt _ _ hfin', hυ, ENNReal.toNNReal_coe]
    have he (u : ℝ≥0) (hu : u ≤ Tn) : (extendToDLoc Tn (DLoc.restrict Tn x)).1 u = x.1 u := by
      change x.1 (⟨min (u : ℝ) T, _⟩ : ℝ≥0) = x.1 u
      exact congrArg x.1 (Subtype.ext (min_eq_left (show (u : ℝ) ≤ T from hu)))
    change _ < σ * ((extendToDLoc Tn (DLoc.restrict Tn x)).1 (t + s) -
      (extendToDLoc Tn (DLoc.restrict Tn x)).1 t)
    rw [he _ hst.le, he _ ht.le]
    exact hval
  have hsrc : ∀ᵐ x ∂(stableLocalLaw α : Measure DLoc), B (DLoc.restrict Tn x) := by
    have hz := ae_crossesSlope_shiftAt hα hσ lam
      (isStoppingTime_const _ _ : IsStoppingTime DLoc.filtration (fun _ : DLoc => 0))
    have hq := ae_all_iff.mpr (fun q => ae_crossesSlope_shiftAt hα hσ lam (hJ q))
    filter_upwards [hz, hq] with x hx hq
    refine ⟨hTransfer x (by exact hT) (t := 0) rfl rfl (hx ENNReal.zero_lt_top), ?_⟩
    intro q hqT
    have hEq : J q x = J q (extendToDLoc Tn (DLoc.restrict Tn x)) := by
      apply firstJumpAbove_eq_of_lt (q.1 : ℝ≥0) (by exact_mod_cast q.2.2) _ hqT
      intro s hs hsT
      let g := extendToDLoc Tn (DLoc.restrict Tn x)
      have hr := restrict_extendToDLoc Tn (DLoc.restrict Tn x)
      have hleft := leftLim_restrict_ladder Tn g ⟨s, s.2, hsT.le⟩
      have hval := eval_restrict_ladder Tn g ⟨s, s.2, hsT.le⟩
      change Function.leftLim (DLoc.restrict Tn g) _ = _ at hleft
      change DLoc.restrict Tn g _ = _ at hval
      rw [hr, leftLim_restrict_ladder] at hleft
      rw [hr, eval_restrict_ladder] at hval
      change Function.leftLim x.1 s = Function.leftLim g.1 s at hleft
      change x.1 s = g.1 s at hval
      change |g.1 s - Function.leftLim g.1 s| = |x.1 s - Function.leftLim x.1 s|
      rw [hleft, hval]
    have hlt : J q x < (Tn : ℝ≥0∞) := hEq.trans_lt hqT
    have hfin : J q x ≠ ⊤ := (hlt.trans (WithTop.coe_lt_top _)).ne
    let t := (J q x).toNNReal
    have htime : J q x = (t : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
    have ht : t < Tn := by exact_mod_cast htime.symm.trans_lt hlt
    exact hTransfer x ht htime (hEq.symm.trans htime) (hq q (hlt.trans (WithTop.coe_lt_top _)))
  have hb : ∀ᵐ f : D T ℝ ∂(stableProcessLaw α T : Measure (D T ℝ)), B f := by
    change ∀ᵐ f ∂(stableProcessLaw α (Tn : ℝ) : Measure (D (Tn : ℝ) ℝ)), B f
    rw [← map_restrict_stableLocalLaw hα (T := Tn) (by exact hT)]
    exact (ae_map_iff (DLoc.measurable_restrict Tn).aemeasurable hBmeas).mpr hsrc
  filter_upwards [hb] with f hf
  intro t ht hj ε hε
  let tn : ℝ≥0 := ⟨t, t.2.1⟩
  let x := extendToDLoc Tn f
  have htn : tn < Tn := ht
  have hx : ∃ τ : DLoc → ℝ≥0∞, τ x = (tn : ℝ≥0∞) ∧ CrossesSlope σ lam (DLoc.shiftAt τ x) := by
    rcases hj with hz | hj
    · have htz : tn = 0 := Subtype.ext hz
      exact ⟨fun _ => 0, by simp [htz], hf.1⟩
    · have ht0 : 0 < (t : ℝ) := by
        refine lt_of_le_of_ne t.2.1 (fun hz => hj ?_)
        have hbot : IsBot t := fun u => by
          change (t : ℝ) ≤ (u : ℝ)
          rw [← hz]
          exact u.2.1
        exact (leftLim_eq_of_isBot hbot).symm
      have hEq := restrict_extendToDLoc Tn f
      have hjx : x.1 tn ≠ Function.leftLim x.1 tn := by
        have hleft := leftLim_restrict_ladder Tn x t
        have hval := eval_restrict_ladder Tn x t
        rw [show DLoc.restrict Tn x = f from hEq] at hleft hval
        change f t = x.1 tn at hval
        change Function.leftLim f t = Function.leftLim x.1 tn at hleft
        rwa [← hleft, ← hval]
      obtain ⟨q, δ, hδ, hq⟩ := exists_rat_firstJumpAbove_eq x.2 ht0 hjx
      exact ⟨J (q, ⟨δ, hδ⟩), hq, hf.2 (q, ⟨δ, hδ⟩)
        (by rw [show J (q, ⟨δ, hδ⟩) x = _ from hq]; exact_mod_cast htn)⟩
  obtain ⟨τ, hτ, hslope⟩ := hx
  let εn : ℝ≥0 := ⟨ε, hε.le⟩
  obtain ⟨u, hu, hub, hval⟩ := hslope (min εn (Tn - tn))
    (lt_min hε (tsub_pos_of_lt htn))
  have hsT : tn + u < Tn := by
    have hh := hub.trans_le (min_le_right _ _)
    rw [lt_tsub_iff_right] at hh
    simpa only [add_comm u tn] using hh
  let s : Icc (0 : ℝ) T := ⟨tn + u, (tn + u).2, hsT.le⟩
  have hfin : τ x < ⊤ := by simp [hτ]
  change _ < σ * DLoc.eval u (DLoc.shiftAt τ x) at hval
  rw [DLoc.eval_shiftAt _ _ hfin, hτ, ENNReal.toNNReal_coe] at hval
  have he (v : ℝ≥0) (hv : v ≤ Tn) : x.1 v = f ⟨v, v.2, hv⟩ := by
    have h := eval_restrict_ladder Tn x ⟨v, v.2, hv⟩
    rw [show DLoc.restrict Tn x = f from restrict_extendToDLoc Tn f] at h
    exact h.symm
  change _ < σ * (x.1 (tn + u) - x.1 tn) at hval
  rw [he _ hsT.le, he _ htn.le] at hval
  have huR : 0 < (u : ℝ) := hu
  have heR : (u : ℝ) < ε := hub.trans_le (min_le_left _ _)
  refine ⟨s, ?_, ?_, ?_⟩
  · change (t : ℝ) < (t : ℝ) + u
    linarith
  · change (t : ℝ) + u < (t : ℝ) + ε
    linarith
  · change lam * ((t : ℝ) + u - t) < σ * (f s - f t)
    rw [add_sub_cancel_left]
    exact hval

end BiconditionedTreesMaps.LukaBoundary
