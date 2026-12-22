module

public import BiconditionedTreesMaps.Proofs.LukaSmallPathLimit
import BGW.Probability.SkorokhodRepresentationLift
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.PolishTightness

/-! Independent couplings of the separated finite bridge rows. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.ContinuumTrees BGW.Probability.BridgeConvergence
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BiconditionedTreesMaps.LukaSmall

theorem bridgeD_eq_map_continuous :
    BrownianD.bridgeD 1 = BrownianBridge.law.map ofContinuous := by
  apply ProbabilityMeasure.toMeasure_injective
  change (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) = Measure.map ofContinuous _
  rw [BrownianD.coe_bridgeD]
  simp only [NNReal.coe_one, one_smul]

/-- Retain both the finite row variables and the continuous bridge in a path coupling. -/
theorem exists_bridgeCoupling {A : ℕ → Type} [∀ n, Countable (A n)]
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSingletonClass (A n)]
    (p : ∀ n, PMF (A n)) (F : ∀ n, A n → D 1 ℝ) (hinj : ∀ n, Function.Injective (F n))
    (hlim : Tendsto (fun n => pmfProbability ((p n).map (F n))) atTop (𝓝 (BrownianD.bridgeD 1))) :
    ∃ (η : ProbabilityMeasure (unitInterval × C(unitInterval, ℝ)))
      (X : ∀ n, unitInterval × C(unitInterval, ℝ) → A n),
      (∀ n, Measurable (X n)) ∧
      (∀ n, (η : Measure (unitInterval × C(unitInterval, ℝ))).map (X n) = (p n).toMeasure) ∧
      (η : Measure (unitInterval × C(unitInterval, ℝ))).map Prod.snd = (BrownianBridge.law : Measure C(unitInterval, ℝ)) ∧
      ∀ᵐ ω ∂(η : Measure (unitInterval × C(unitInterval, ℝ))), Tendsto (fun n => F n (X n ω)) atTop (𝓝 (ofContinuous ω.2)) := by
  rw [bridgeD_eq_map_continuous] at hlim
  obtain ⟨η, U, hU, hUlaw, hη, hconv⟩ :=
    BGW.Probability.exists_representation_with_lift _ _ _ measurable_ofContinuous hlim
  have hEmb (n : ℕ) : MeasurableEmbedding (F n) :=
    ⟨hinj n, measurable_of_countable _, fun s _ => ((Set.to_countable s).image (F n)).measurableSet⟩
  let lukaSmallNonempty (n : ℕ) : Nonempty (A n) := ⟨(p n).support_nonempty.choose⟩
  let X (n : ℕ) := (hEmb n).invFun ∘ U n
  have hXm (n : ℕ) : Measurable (X n) := ((hEmb n).measurable_invFun).comp (hU n)
  have hmap (n : ℕ) : (η : Measure (unitInterval × C(unitInterval, ℝ))).map (U n) = (p n).toMeasure.map (F n) :=
    (hUlaw n).trans (PMF.toMeasure_map (F n) (p n) (hEmb n).measurable).symm
  have hleft (n : ℕ) : (hEmb n).invFun ∘ F n = id := funext (hEmb n).leftInverse_invFun
  refine ⟨η, X, hXm, ?_, hη, ?_⟩
  · intro n
    change Measure.map ((hEmb n).invFun ∘ U n) _ = _
    rw [← Measure.map_map (hEmb n).measurable_invFun (hU n), hmap,
      Measure.map_map (hEmb n).measurable_invFun (hEmb n).measurable, hleft, Measure.map_id]
  · have hre (n : ℕ) : ∀ᵐ ω ∂(η : Measure (unitInterval × C(unitInterval, ℝ))), F n (X n ω) = U n ω := by
      have ha : ∀ᵐ u ∂((η : Measure (unitInterval × C(unitInterval, ℝ))).map (U n)), F n ((hEmb n).invFun u) = u := by
        rw [hmap]
        exact (ae_map_iff (hEmb n).measurable.aemeasurable
          (measurableSet_eq_fun ((hEmb n).measurable.comp (hEmb n).measurable_invFun)
            measurable_id)).mpr (Eventually.of_forall fun a =>
              congrArg (F n) ((hEmb n).leftInverse_invFun a))
      exact ae_of_ae_map (hU n).aemeasurable ha
    filter_upwards [ae_all_iff.mpr hre, hconv] with ω hω hc
    exact hc.congr (fun n => (hω n).symm)

theorem map_prod_pmf_toMeasure {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [Countable A] [MeasurableSingletonClass A]
    (p : PMF A) (q : PMF B) (F : A → B → C) (hF : Measurable (fun z : A × B => F z.1 z.2)) :
    (p.toMeasure.prod q.toMeasure).map (fun z : A × B => F z.1 z.2) =
      (p.bind (fun a => q.map (F a))).toMeasure := by
  classical
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), PMF.toMeasure_bind_apply _ _ _ hs,
    lintegral_countable']
  apply tsum_congr
  intro a
  have hFa : Measurable (F a) := hF.comp measurable_prodMk_left
  rw [PMF.toMeasure_map_apply (F a) q s hFa hs,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
  rfl

/-- The two independently sampled inputs to the separated shuffle give a standard
Brownian bridge after the small-endpoint normalization. -/
theorem tendsto_separatedLukaLaw (m K : ℕ → ℕ) (hK : ∀ n, 1 ≤ K n)
    (hmK : ∀ᶠ n in atTop, K n < m n)
    (p : ∀ n, PMF (BGW.Probability.WeightedBridge.Bridge (m n - K n) (K n - 1)))
    (q : ∀ n, PMF (BinaryBridge (m n) (K n))) (B S L : ℕ → ℝ)
    (hS : ∀ n, S n ≠ 0) (hL : ∀ n, L n ≠ 0)
    (hclock : Tendsto (fun n => ((K n : ℝ) + 1) / (m n - K n : ℕ)) atTop (𝓝 0))
    (herror : Tendsto (fun n => ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n|) atTop (𝓝 0))
    (hA : Tendsto (fun n => S n / B n) atTop (𝓝 (Real.sqrt 2)⁻¹))
    (hD : Tendsto (fun n => L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) atTop (𝓝 (Real.sqrt 2)⁻¹))
    (hp : Tendsto (fun n => pmfProbability ((p n).map (fun s =>
      movingWalkPath (K n - 1) (S n) (m n - K n) (extendIncrements s.val))))
      atTop (𝓝 (BrownianD.bridgeD 1)))
    (hq : Tendsto (fun n => pmfProbability ((q n).map (fun l =>
      movingWalkPath (K n) (L n) (m n) (extendIncrements l.1.val)))) atTop (𝓝 (BrownianD.bridgeD 1))) :
    Tendsto (fun n => pmfProbability ((p n).bind (fun s => (q n).map (fun l =>
      stepPath (separatedLukaWord s l.1) (B n))))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
  let A (n : ℕ) := BGW.Probability.WeightedBridge.Bridge (m n - K n) (K n - 1)
  let C (n : ℕ) := BinaryBridge (m n) (K n)
  let lukaCoupleMeasurableA (n : ℕ) : MeasurableSpace (A n) := ⊤
  let lukaCoupleMeasurableC (n : ℕ) : MeasurableSpace (C n) := ⊤
  let lukaCoupleSingletonA (n : ℕ) : MeasurableSingletonClass (A n) := ⟨fun _ => trivial⟩
  let lukaCoupleSingletonC (n : ℕ) : MeasurableSingletonClass (C n) := ⟨fun _ => trivial⟩
  let Fs (n : ℕ) (s : A n) :=
    movingWalkPath (K n - 1) (S n) (m n - K n) (extendIncrements s.val)
  let Fl (n : ℕ) (l : C n) :=
    movingWalkPath (K n) (L n) (m n) (extendIncrements l.1.val)
  have hFs (n : ℕ) : Function.Injective (Fs n) := movingWalkPath_bridge_injective (hS n)
  have hFl (n : ℕ) : Function.Injective (Fl n) :=
    (movingWalkPath_bridge_injective (hL n)).comp Subtype.val_injective
  obtain ⟨η, X, hX, hXlaw, hη, hXconv⟩ :=
    exists_bridgeCoupling (A := A) p Fs hFs hp
  obtain ⟨ν, Y, hY, hYlaw, hν, hYconv⟩ :=
    exists_bridgeCoupling (A := C) q Fl hFl hq
  let Ω := unitInterval × C(unitInterval, ℝ)
  let μ : Measure (Ω × Ω) := (η : Measure Ω).prod (ν : Measure Ω)
  have hprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure ((η : Measure Ω).prod (ν : Measure Ω))
    infer_instance
  let P : ProbabilityMeasure (Ω × Ω) := ⟨μ, hprob⟩
  let G (n : ℕ) (z : A n × C n) := stepPath (separatedLukaWord z.1 z.2.1) (B n)
  let F (n : ℕ) : Ω × Ω → D 1 ℝ := G n ∘ Prod.map (X n) (Y n)
  let Z (w : Ω × Ω) : D 1 ℝ :=
    normalizedBridgeDifference (ofContinuous w.1.2, ofContinuous w.2.2)
  have hG (n : ℕ) : Measurable (G n) := measurable_of_countable (G n)
  have hF (n : ℕ) : Measurable (F n) := (hG n).comp ((hX n).prodMap (hY n))
  have hηD : (η : Measure Ω).map (ofContinuous ∘ Prod.snd) = (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_ofContinuous measurable_snd, hη, bridgeD_eq_map_continuous]
    rfl
  have hνD : (ν : Measure Ω).map (ofContinuous ∘ Prod.snd) = (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_ofContinuous measurable_snd, hν, bridgeD_eq_map_continuous]
    rfl
  have hZm : Measurable Z :=
    measurable_normalizedBridgeDifference.comp
      ((measurable_ofContinuous.comp measurable_snd).prodMap (measurable_ofContinuous.comp measurable_snd))
  have hZ : P.map Z = BrownianD.bridgeD 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (normalizedBridgeDifference ∘
      Prod.map (ofContinuous ∘ Prod.snd) (ofContinuous ∘ Prod.snd)) _ = _
    rw [← Measure.map_map measurable_normalizedBridgeDifference
      ((measurable_ofContinuous.comp measurable_snd).prodMap (measurable_ofContinuous.comp measurable_snd))]
    change (((η : Measure Ω).prod (ν : Measure Ω)).map
      (Prod.map (ofContinuous ∘ Prod.snd) (ofContinuous ∘ Prod.snd))).map normalizedBridgeDifference = _
    rw [← Measure.map_prod_map _ _ (measurable_ofContinuous.comp measurable_snd)
      (measurable_ofContinuous.comp measurable_snd), hηD, hνD, map_normalizedBridgeDifference]
  have hFlaw (n : ℕ) : P.map (F n) = pmfProbability ((p n).bind (fun s =>
      (q n).map (fun l => stepPath (separatedLukaWord s l.1) (B n)))) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (G n ∘ Prod.map (X n) (Y n)) ((η : Measure Ω).prod (ν : Measure Ω)) = _
    rw [← Measure.map_map (hG n) ((hX n).prodMap (hY n)),
      ← Measure.map_prod_map _ _ (hX n) (hY n), hXlaw, hYlaw]
    exact map_prod_pmf_toMeasure (p n) (q n) (fun a b => G n (a, b)) (hG n)
  have hXp : ∀ᵐ w ∂(P : Measure (Ω × Ω)), Tendsto (fun n => movingWalkPath (K n - 1) (S n)
      (m n - K n) (extendIncrements (X n w.1).val)) atTop (𝓝 (ofContinuous w.1.2)) :=
    ae_of_ae_map measurable_fst.aemeasurable (by
      change ∀ᵐ w ∂Measure.map Prod.fst ((η : Measure Ω).prod (ν : Measure Ω)), _
      simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hXconv)
  have hYp : ∀ᵐ w ∂(P : Measure (Ω × Ω)), Tendsto (fun n => movingWalkPath (K n) (L n)
      (m n) (extendIncrements (Y n w.2).1.val)) atTop (𝓝 (ofContinuous w.2.2)) :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      change ∀ᵐ w ∂Measure.map Prod.snd ((η : Measure Ω).prod (ν : Measure Ω)), _
      simpa only [Measure.map_snd_prod, measure_univ, one_smul] using hYconv)
  rw [← hZ]
  refine (BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto P hF hZm ?_).congr hFlaw
  filter_upwards [hXp, hYp] with w hw₁ hw₂
  exact tendsto_stepPath_separated hK hmK (fun n => X n w.1) (fun n => Y n w.2) B S L
    hS hL hclock herror hA hD hw₁ hw₂

end BiconditionedTreesMaps.LukaSmall
