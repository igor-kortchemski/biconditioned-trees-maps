module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryDrift
import BGW.StableTrees.StableBridgeMinimum
public import BGW.StableTrees.StableUniqueMinimum

/-! Transfer of generalized minima from strict prefixes to closed bridges. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Skorokhod BGW.StableTrees
open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace BiconditionedTreesMaps.LukaBoundary

/-- A path has a unique generalized minimizer in the interior, and is continuous there. -/
def HasContinuousInteriorMinimum {T : ℝ} (f : D T ℝ) : Prop :=
  ∃ g : Icc (0 : ℝ) T, 0 < (g : ℝ) ∧ (g : ℝ) < T ∧ ContinuousAt f g ∧
    IsGenMinimizer f g ∧ ∀ u, IsGenMinimizer f u → u = g

private theorem prefix_isGenMinimizer {f : D 1 ℝ} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {t : unitInterval} (ht : IsGenMinimizer f t) (hta : (t : ℝ) ≤ a) :
    IsGenMinimizer (restrict (E := ℝ) ha1 f) ⟨t, t.2.1, hta⟩ := by
  have hi := iInf_restrict_eq_of_genMin ha ha1 f ht hta
  unfold IsGenMinimizer genVal
  rw [leftLim_restrict_eq ha ha1 f, hi]
  exact ht

/-- If every dyadic prefix has a unique continuous interior minimum, so does the closed
bridge. The first prefix excludes a global infimum of zero. -/
theorem continuousAt_vervaatD_of_prefix_minima (f : D 1 ℝ)
    (h0 : f ⟨0, le_rfl, zero_le_one⟩ = 0)
    (h1 : f ⟨1, zero_le_one, le_rfl⟩ = 0)
    (hl : Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = 0)
    (hp : ∀ n : ℕ, HasContinuousInteriorMinimum (restrict (E := ℝ)
      (bridgeHorizon_lt_one n).le f)) :
    ContinuousAt vervaatD f := by
  let z : unitInterval := ⟨0, le_rfl, zero_le_one⟩
  let e : unitInterval := ⟨1, zero_le_one, le_rfl⟩
  let f₀ := restrict (E := ℝ) (bridgeHorizon_lt_one 0).le f
  let z₀ : Icc (0 : ℝ) (bridgeHorizon 0) := ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩
  obtain ⟨g₀, hg₀, _, _, _, hu₀⟩ := hp 0
  have hnonpos : (⨅ t, f t) ≤ 0 := (ciInf_le (isBounded_range f).bddBelow z).trans_eq h0
  have hneg : (⨅ t, f t) < 0 := by
    refine lt_of_le_of_ne hnonpos (fun hz => ?_)
    have hzmin : IsGenMinimizer f z := by
      unfold IsGenMinimizer genVal
      rw [leftLim_eq_of_isBot (fun t => t.2.1), min_self, h0, hz]
    have hpre : IsGenMinimizer f₀ z₀ := prefix_isGenMinimizer (bridgeHorizon_pos 0).le
      (bridgeHorizon_lt_one 0).le hzmin (bridgeHorizon_pos 0).le
    have hg : z₀ = g₀ := hu₀ z₀ hpre
    have : (g₀ : ℝ) = 0 := congrArg Subtype.val hg.symm
    exact hg₀.ne' this
  have hends := not_isGenMinimizer_endpoints h0 h1 hl hneg
  have hint (t : unitInterval) (ht : IsGenMinimizer f t) : (t : ℝ) ∈ Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne t.2.1 ?_, lt_of_le_of_ne t.2.2 ?_⟩
    · intro he
      have htz : t = z := Subtype.ext he.symm
      apply hends.1
      change IsGenMinimizer f z
      rwa [← htz]
    · intro he
      have hte : t = e := Subtype.ext he
      apply hends.2
      change IsGenMinimizer f e
      rwa [← hte]
  let v := vervaatTime f
  have hv : IsGenMinimizer f v := min_leftLim_vervaatTime f
  have hvint := hint v hv
  have hcont : ContinuousAt f v := by
    obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge hvint.2
    have hlt : (v : ℝ) < bridgeHorizon (n + 1) :=
      hn.trans_lt (strictMono_bridgeHorizon (Nat.lt_succ_self n))
    let u : Icc (0 : ℝ) (bridgeHorizon (n + 1)) := ⟨v, v.2.1, hlt.le⟩
    obtain ⟨g, _, _, hg, _, hu⟩ := hp (n + 1)
    have hmin : IsGenMinimizer (restrict (E := ℝ) (bridgeHorizon_lt_one (n + 1)).le f) u :=
      prefix_isGenMinimizer (bridgeHorizon_pos (n + 1)).le
        (bridgeHorizon_lt_one (n + 1)).le hv hlt.le
    have hcu := (hu u hmin).symm ▸ hg
    exact continuousAt_of_continuousAt_restrict (bridgeHorizon_pos (n + 1)).le
      (bridgeHorizon_lt_one (n + 1)).le f hlt hcu
  have huniq (t : unitInterval) (ht : IsGenMinimizer f t) : t = v := by
    obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge (max_lt (hint t ht).2 hvint.2)
    have htn : (t : ℝ) ≤ bridgeHorizon n := (le_max_left _ _).trans hn
    have hvn : (v : ℝ) ≤ bridgeHorizon n := (le_max_right _ _).trans hn
    obtain ⟨g, _, _, _, _, hu⟩ := hp n
    let hpre {u : unitInterval} := prefix_isGenMinimizer (f := f) (t := u)
      (bridgeHorizon_pos n).le (bridgeHorizon_lt_one n).le
    exact Subtype.ext (congrArg (fun u : Icc (0 : ℝ) (bridgeHorizon n) => (u : ℝ))
      ((hu _ (hpre ht htn)).trans (hu _ (hpre hv hvn)).symm))
  have hterminal : ContinuousAt f e := by
    rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, (isCadlag f).isRightContinuous _⟩
    change ContinuousWithinAt f (Iio e) e
    unfold ContinuousWithinAt
    rw [show f e = Function.leftLim f e from h1.trans hl.symm]
    exact (isCadlag f).tendsto_nhdsLT_leftLim _
  exact (continuousAt_vervaatD h0 hterminal huniq hvint hcont).1

/-- The drifted-process prefix minimum property suffices for almost-sure Vervaat continuity
of the centered bridge. -/
theorem ae_continuousAt_vervaatD_of_drifted_minima {α : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (lam : ℝ)
    (hp : ∀ n : ℕ, ∀ᵐ f : D (bridgeHorizon n) ℝ
      ∂((stableProcessLaw α (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ)).map
        (subtractDrift lam)), HasContinuousInteriorMinimum f) :
    ∀ᵐ f ∂(centeredStableBridgeLaw α lam : Measure (D 1 ℝ)), ContinuousAt vervaatD f := by
  have hprefix (n : ℕ) :
      ∀ᵐ f ∂(centeredStableBridgeLaw α lam : Measure (D 1 ℝ)),
        HasContinuousInteriorMinimum (restrict (E := ℝ) (bridgeHorizon_lt_one n).le f) :=
    ae_of_ae_map (BGW.Skorokhod.measurable_restrict (bridgeHorizon_lt_one n).le).aemeasurable
      ((centeredStableBridgeLaw_prefix_absolutelyContinuous hα lam
        (bridgeHorizon_pos n) (bridgeHorizon_lt_one n)).ae_le (hp n))
  filter_upwards [ae_endpoints_centeredStableBridgeLaw hα lam, ae_all_iff.mpr hprefix]
    with f hf hfmin
  exact continuousAt_vervaatD_of_prefix_minima f hf.1 hf.2.1 hf.2.2 hfmin

private theorem drifted_window_minima_ne {α T : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hT : 0 < T) (lam : ℝ) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hdT : d ≤ T) :
    ∀ᵐ f : D T ℝ ∂(stableProcessLaw α T : Measure (D T ℝ)),
      genMin (subtractDrift lam f) (window T a b) ≠
        genMin (subtractDrift lam f) (window T c d) := by
  let P := stableProcessLaw α T
  have hP := isStableLevyLaw_stableProcessLaw hα hT
  let hb : 0 ≤ b := ha.trans hab
  let hc : 0 ≤ c := hb.trans hbc.le
  let hbT : b ≤ T := hbc.le.trans (hcd.trans hdT)
  let hcT : c ≤ T := hcd.trans hdT
  let bT : Icc (0 : ℝ) T := ⟨b, hb, hbT⟩
  let cT : Icc (0 : ℝ) T := ⟨c, hc, hcT⟩
  let Z (f : D T ℝ) := f cT - f bT
  let R (f : D T ℝ) := (restrict (E := ℝ) hbT f, shiftIncrement hc hcT f)
  let H (q : D b ℝ × D (T - c) ℝ) :=
    genMin (subtractDrift lam q.1) (window b a b) - q.1 ⟨b, hb, le_rfl⟩ -
      genMin (subtractDrift lam q.2) (window (T - c) 0 (d - c)) + lam * c
  let E : Set (ℝ × (D b ℝ × D (T - c) ℝ)) := {q | q.1 = H q.2}
  have hZ : Measurable Z := (measurable_eval _).sub (measurable_eval _)
  have hR : Measurable R := (BGW.Skorokhod.measurable_restrict hbT).prodMk
    (measurable_shiftIncrement hc hcT)
  have hH : Measurable H := by
    exact ((((measurable_genMinOn a b).comp
      ((measurable_subtractDrift hb lam).comp measurable_fst)).sub
        ((measurable_eval _).comp measurable_fst)).sub
        ((measurable_genMinOn 0 (d - c)).comp
          ((measurable_subtractDrift (sub_nonneg.mpr hcT) lam).comp measurable_snd))).add_const _
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst (hH.comp measurable_snd)
  have hind : IndepFun Z R (P : Measure (D T ℝ)) :=
    hP.indepFun_increment_restrict_shiftIncrement hb hbc hcT
  have hmapZ : Measure.map Z (P : Measure (D T ℝ)) =
      (stableLawAt α (c - b) : Measure ℝ) := hP.map_sub_eval bT cT hbc
  have hgraph : (P : Measure (D T ℝ)) ((fun f => (Z f, R f)) ⁻¹' E) = 0 := by
    rw [← Measure.map_apply (hZ.prodMk hR) hE,
      hind.map_prod_eq_prod_map_map hZ.aemeasurable hR.aemeasurable, Measure.prod_apply_symm hE]
    have hsec (q : D b ℝ × D (T - c) ℝ) : (fun z => (z, q)) ⁻¹' E = {H q} := by
      ext z
      rfl
    simp_rw [hsec, hmapZ, stableLawAt_singleton hα (sub_pos.mpr hbc), lintegral_zero]
  have hae : ∀ᵐ f ∂(P : Measure (D T ℝ)), (Z f, R f) ∉ E :=
    ae_iff.mpr (by rw [show {f | ¬ (Z f, R f) ∉ E} = (fun f => (Z f, R f)) ⁻¹' E by
      ext f; simp]; exact hgraph)
  filter_upwards [hae, hP.ae_continuousAt hα hT cT] with f hne hfc
  intro heq
  apply hne
  have hdcont : ContinuousAt (subtractDrift lam f) cT :=
    hfc.sub ((continuous_const.mul continuous_subtype_val).continuousAt)
  have hleft := genMin_window_eq_restrict ha hab hbT (subtractDrift lam f)
  have hright := genMin_window_eq_of_continuousAt hc hcd hdT (subtractDrift lam f) hcT hdcont
  have hshift : shiftIncrement hc hcT (subtractDrift lam f) =
      subtractDrift lam (shiftIncrement hc hcT f) := by
    ext t
    let u : Icc (0 : ℝ) T := ⟨c + t, add_nonneg hc t.2.1, by linarith [t.2.2]⟩
    change (f u - lam * (c + t)) - (f cT - lam * c) =
      (f u - f cT) - lam * (t : ℝ)
    ring
  have hrestrict : restrict (E := ℝ) hbT (subtractDrift lam f) =
      subtractDrift lam (restrict (E := ℝ) hbT f) := rfl
  rw [hleft, hright, hshift, hrestrict] at heq
  change f cT - f bT = H (R f)
  dsimp only [H, R]
  change _ = (f cT - lam * c) +
    genMin (subtractDrift lam (shiftIncrement hc hcT f)) (window (T - c) 0 (d - c)) at heq
  change _ = genMin (subtractDrift lam (restrict (E := ℝ) hbT f)) (window b a b) -
    f bT - _ + _
  linarith

/-- Linear drift preserves almost-sure uniqueness of the generalized minimizer.
The increment across a gap between candidate minimizers still has an atom-free law
and is independent of the two neighboring path segments. -/
theorem ae_unique_genMinimizer_subtractDrift {α T : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hT : 0 < T) (lam : ℝ) :
    ∀ᵐ f : D T ℝ ∂((stableProcessLaw α T : Measure (D T ℝ)).map (subtractDrift lam)),
      ∃! g, IsGenMinimizer f g := by
  let Q := {q : ℚ × ℚ // 0 ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) < q.2 ∧ (q.2 : ℝ) ≤ T}
  have hne (q : Q) : ∀ᵐ f : D T ℝ
      ∂((stableProcessLaw α T : Measure (D T ℝ)).map (subtractDrift lam)),
      genMin f (window T 0 q.1.1) ≠ genMin f (window T q.1.2 T) := by
    have hm : MeasurableSet {f : D T ℝ | genMin f (window T 0 q.1.1) ≠
        genMin f (window T q.1.2 T)} :=
      (measurableSet_eq_fun (measurable_genMinOn 0 q.1.1)
        (measurable_genMinOn q.1.2 T)).compl
    rw [ae_map_iff (measurable_subtractDrift hT.le lam).aemeasurable hm]
    exact drifted_window_minima_ne hα hT lam le_rfl q.2.1 q.2.2.1 q.2.2.2 le_rfl
  filter_upwards [ae_all_iff.mpr hne] with f hf
  obtain ⟨g, hg⟩ := exists_isGenMinimizer hT.le f
  refine ⟨g, hg, ?_⟩
  intro u hu
  by_contra hgu
  obtain ⟨b, c, hb, hbc, hc, heq⟩ := exists_rat_separation hu hg hgu
  exact hf ⟨(b, c), hb, hbc, hc⟩ heq

end BiconditionedTreesMaps.LukaBoundary
