module

public import BiconditionedTreesMaps.Proofs.LukaBoundarySlope
import BGW.StableTrees.StableContinuousMinimum
import BGW.Skorokhod.ReverseIncrements
public import BiconditionedTreesMaps.Proofs.LukaSmallVervaatLimit
public import BiconditionedTreesMaps.Defs.TreesIIRegimes

/-! Continuity of the Vervaat map for centered stable bridges with arbitrary pin. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.BridgeConvergence BGW.Skorokhod BGW.StableTrees
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
open scoped Topology

namespace BiconditionedTreesMaps.LukaBoundary

private theorem leftLim_subtractDrift {T : ℝ} (lam : ℝ) (f : D T ℝ) (t : Icc (0 : ℝ) T) :
    Function.leftLim (subtractDrift lam f) t = Function.leftLim f t - lam * (t : ℝ) := by
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
    rfl
  · apply leftLim_eq_of_tendsto
    have hc : Tendsto (fun u : Icc (0 : ℝ) T => lam * (u : ℝ)) (𝓝[<] t) (𝓝 (lam * (t : ℝ))) :=
      (continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact ((isCadlag f).tendsto_nhdsLT_leftLim t).sub hc

private theorem reverseIncrements_subtractDrift {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) (f : D T ℝ) :
    reverseIncrements hT (subtractDrift lam f) = subtractDrift lam (reverseIncrements hT f) := by
  ext t
  rw [reverseIncrements_apply, leftLim_subtractDrift]
  let r : Icc (0 : ℝ) T := ⟨T - t, by linarith [t.2.2], by linarith [t.2.1]⟩
  change (f ⟨T, hT, le_rfl⟩ - lam * T) - (Function.leftLim f r - lam * (T - (t : ℝ))) =
    (f ⟨T, hT, le_rfl⟩ - Function.leftLim f r) - lam * (t : ℝ)
  ring

private noncomputable def subtractDriftEquiv {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) : D T ℝ ≃ᵐ D T ℝ where
  toFun := subtractDrift lam
  invFun := subtractDrift (-lam)
  left_inv f := by ext t; change (f t - lam * (t : ℝ)) - (-lam) * (t : ℝ) = _; ring
  right_inv f := by ext t; change (f t - (-lam) * (t : ℝ)) - lam * (t : ℝ) = _; ring
  measurable_toFun := measurable_subtractDrift hT lam
  measurable_invFun := measurable_subtractDrift hT _

private def CrossesFrom (σ : ℝ) {T : ℝ} (f : D T ℝ) : Prop :=
  ∀ t : Icc (0 : ℝ) T, (t : ℝ) < T →
    ((t : ℝ) = 0 ∨ f t ≠ Function.leftLim f t) →
    ∃ s : Icc (0 : ℝ) T, 0 < σ * (f s - f t)

private theorem ae_crossesFrom_subtractDrift {α T : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hT : 0 < T) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (lam : ℝ) :
    ∀ᵐ f ∂(stableProcessLaw α T : Measure (D T ℝ)), CrossesFrom σ (subtractDrift lam f) := by
  filter_upwards [ae_stableProcessLaw_above_slope hα hT hσ (σ * lam)] with f hf
  intro t ht hj
  have hj' : (t : ℝ) = 0 ∨ f t ≠ Function.leftLim f t := hj.imp_right (by
    intro h hEq
    apply h
    rw [leftLim_subtractDrift]
    change f t - lam * (t : ℝ) = Function.leftLim f t - lam * (t : ℝ)
    rw [hEq])
  obtain ⟨s, _, _, hs⟩ := hf t ht hj' 1 zero_lt_one
  refine ⟨s, ?_⟩
  change 0 < σ * ((f s - lam * (s : ℝ)) - (f t - lam * (t : ℝ)))
  linarith only [hs]

/-- Linear drift preserves the almost-sure continuous interior minimum of a stable path. -/
theorem ae_continuousInteriorMinimum_subtractDrift {α T : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hT : 0 < T) (lam : ℝ) :
    ∀ᵐ f : D T ℝ ∂((stableProcessLaw α T : Measure (D T ℝ)).map (subtractDrift lam)),
      HasContinuousInteriorMinimum f := by
  let P : Measure (D T ℝ) := stableProcessLaw α T
  have hP := isStableLevyLaw_stableProcessLaw hα hT
  let R := reverseIncrements hT.le
  let e := subtractDriftEquiv hT.le lam
  have hmap : P.map R = P := congrArg (fun μ : ProbabilityMeasure (D T ℝ) =>
    (μ : Measure (D T ℝ))) (hP.map_reverseIncrements hα hT)
  have hrev : ∀ᵐ f ∂P, CrossesFrom 1 (R (subtractDrift lam f)) := by
    have hm : ∀ᵐ f ∂P.map R, CrossesFrom 1 (subtractDrift lam f) := by
      rw [hmap]
      exact ae_crossesFrom_subtractDrift hα hT (Or.inl rfl) lam
    filter_upwards [ae_of_ae_map (measurable_reverseIncrements hT.le).aemeasurable hm] with f hf
    change CrossesFrom 1 (reverseIncrements hT.le (subtractDrift lam f))
    rw [reverseIncrements_subtractDrift]
    exact hf
  have hmin : ∀ᵐ f ∂P, ∃! g, IsGenMinimizer (subtractDrift lam f) g :=
    ae_of_ae_map (measurable_subtractDrift hT.le lam).aemeasurable
      (ae_unique_genMinimizer_subtractDrift hα hT lam)
  let top : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  change ∀ᵐ f ∂P.map e, HasContinuousInteriorMinimum f
  rw [← e.map_ae P]
  change ∀ᵐ f ∂P, HasContinuousInteriorMinimum (e f)
  filter_upwards [hrev, hmin, ae_crossesFrom_subtractDrift hα hT (σ := -1) (Or.inr rfl) lam,
    hP.ae_continuousAt hα hT top] with f hfR hfmin hfL htop
  let g := subtractDrift lam f
  obtain ⟨u, hu, huniq⟩ := hfmin
  change IsGenMinimizer g u at hu
  have hgTop : ContinuousAt g top :=
    htop.sub ((continuous_const.mul continuous_subtype_val).continuousAt)
  have hu0 : 0 < (u : ℝ) := by
    refine lt_of_le_of_ne u.2.1 fun he => ?_
    have hbot : IsBot u := fun v => by change (u : ℝ) ≤ v; rw [← he]; exact v.2.1
    have hgen : g u = ⨅ s, g s := by
      simpa only [IsGenMinimizer, genVal, leftLim_eq_of_isBot hbot, min_self] using hu
    obtain ⟨s, hs⟩ := hfL u (he ▸ hT) (Or.inl he.symm)
    have hle := ciInf_le (isBounded_range g).bddBelow s
    rw [← hgen] at hle
    linarith
  have huT : (u : ℝ) < T := by
    refine lt_of_le_of_ne u.2.2 fun he => ?_
    have huTop : u = top := Subtype.ext he
    have hgen : g top = ⨅ s, g s := by
      rw [huTop] at hu
      simpa only [IsGenMinimizer, genVal, hgTop.continuousWithinAt.leftLim_eq, min_self] using hu
    let z : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
    obtain ⟨s, hs⟩ := hfR z hT (Or.inl rfl)
    have hz : R g z = 0 := by
      change reverseIncrements hT.le g z = 0
      rw [reverseIncrements_apply]
      have htz : (⟨T - (z : ℝ), by linarith [z.2.2], by linarith [z.2.1]⟩ :
          Icc (0 : ℝ) T) = top := Subtype.ext (sub_zero _)
      rw [htz, hgTop.continuousWithinAt.leftLim_eq, sub_self]
    have hle : R g s ≤ 0 := by
      change reverseIncrements hT.le g s ≤ 0
      rw [reverseIncrements_apply, hgen]
      have h := (iInf_le_genVal g (⟨T - (s : ℝ), by linarith [s.2.2],
        by linarith [s.2.1]⟩ : Icc (0 : ℝ) T)).trans (min_le_left _ _)
      linarith
    change 0 < 1 * (R g s - R g z) at hs
    linarith
  have hucont : ContinuousAt g u := by
    apply continuousAt_of_eq_leftLim
    by_contra hne
    rcases lt_or_gt_of_ne hne with hdown | hup
    · have hgen : g u = ⨅ s, g s := by
        simpa only [IsGenMinimizer, genVal, min_eq_right hdown.le] using hu
      obtain ⟨s, hs⟩ := hfL u huT (Or.inr hne)
      have hle := ciInf_le (isBounded_range g).bddBelow s
      rw [← hgen] at hle
      linarith
    · let v : Icc (0 : ℝ) T := ⟨T - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩
      have hvT : (v : ℝ) < T := by change T - (u : ℝ) < T; linarith
      obtain ⟨hmax, hjump⟩ := reverseIncrements_max_at_upward_jump hT g hu0 huT hup hu
      have hj : R g v ≠ Function.leftLim (R g) v := ne_of_gt hjump
      obtain ⟨s, hs⟩ := hfR v hvT (Or.inr hj)
      have hs' : R g s ≤ R g v := hmax s
      change 0 < 1 * (R g s - R g v) at hs
      linarith
  exact ⟨u, hu0, huT, hucont, hu, huniq⟩

/-- Almost-sure Vervaat continuity holds at every centered stable bridge pin. -/
theorem ae_continuousAt_vervaatD_centered {α : ℝ} (hα : 1 < α ∧ α ≤ 2) (lam : ℝ) :
    ∀ᵐ f ∂(centeredStableBridgeLaw α lam : Measure (D 1 ℝ)), ContinuousAt vervaatD f :=
  ae_continuousAt_vervaatD_of_drifted_minima hα lam fun n =>
    ae_continuousInteriorMinimum_subtractDrift hα (bridgeHorizon_pos n) lam

/-- The discrete Vervaat transfer holds along arbitrary compatible sizes whenever
the limiting bridge law is supported on continuity points of the Vervaat map. -/
theorem lukaPathLimit_vervaat_of_bridge (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (B : ℕ → ℝ)
    (hB : ∀ᶠ j in atTop, 0 < B j)
    (hb : ∀ j, 0 < lukaBridgeTotal θ (n j) (K j))
    {P : ProbabilityMeasure (D 1 ℝ)}
    (hcont : ∀ᵐ f ∂(P : Measure (D 1 ℝ)), ContinuousAt vervaatD f)
    (hlim : Tendsto (fun j => pmfProbability
      ((lukaBridgeLaw θ (n j) (K j) (hb j)).map
        (fun w => stepPath w.val.val (B j)))) atTop (𝓝 P)) :
    LukaPathLimit θ n K h B (P.map vervaatD) := by
  refine ⟨hB, (BGW.Probability.tendsto_map_of_ae_continuousAt hlim
    (fun _ => measurable_vervaatD.aemeasurable) hcont).congr' ?_⟩
  filter_upwards [hB] with j hj
  simpa only [positiveRowScale, hj, ↓reduceIte] using
    LukaSmall.map_vervaatD_lukaBridgeLaw θ (n j) (K j) (h j).1 (h j).2.1 (h j).2.2 (hb j) hj

end BiconditionedTreesMaps.LukaBoundary
