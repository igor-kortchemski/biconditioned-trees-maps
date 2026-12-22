module

public import BiconditionedTreesMaps.Proofs.LukaBulkPathLimit
public import BiconditionedTreesMaps.Proofs.LukaSmallCoupling

/-! Independent couplings with the coefficients of the bulk separated shuffle. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.ContinuumTrees BGW.Probability.BridgeConvergence
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BiconditionedTreesMaps.LukaBulk

open LukaSmall

/-- The two independently sampled inputs to the separated shuffle give a standard
Brownian bridge after the bulk normalization. -/
theorem tendsto_separatedLukaLaw_bulk (m K : ℕ → ℕ) (hK : ∀ n, 1 ≤ K n)
    (hmK : ∀ᶠ n in atTop, K n < m n)
    (p : ∀ n, PMF (BGW.Probability.WeightedBridge.Bridge (m n - K n) (K n - 1)))
    (q : ∀ n, PMF (BinaryBridge (m n) (K n))) (B S L : ℕ → ℝ) (a d : ℝ)
    (had : a ^ 2 + d ^ 2 = 1)
    (hS : ∀ n, S n ≠ 0) (hL : ∀ n, L n ≠ 0)
    (hclockScale : Tendsto (fun n => L n / (m n - K n : ℕ)) atTop (𝓝 0))
    (hclockInv : Tendsto (fun n => ((m n - K n : ℕ) : ℝ)⁻¹) atTop (𝓝 0))
    (herror : Tendsto (fun n => ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n|) atTop (𝓝 0))
    (hA : Tendsto (fun n => S n / B n) atTop (𝓝 a))
    (hD : Tendsto (fun n => L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) atTop (𝓝 d))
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
    bridgeDifference a d (ofContinuous w.1.2, ofContinuous w.2.2)
  have hG (n : ℕ) : Measurable (G n) := measurable_of_countable (G n)
  have hF (n : ℕ) : Measurable (F n) := (hG n).comp ((hX n).prodMap (hY n))
  have hηD : (η : Measure Ω).map (ofContinuous ∘ Prod.snd) = (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_ofContinuous measurable_snd, hη, bridgeD_eq_map_continuous]
    rfl
  have hνD : (ν : Measure Ω).map (ofContinuous ∘ Prod.snd) = (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_ofContinuous measurable_snd, hν, bridgeD_eq_map_continuous]
    rfl
  have hZm : Measurable Z :=
    (measurable_bridgeDifference a d).comp
      ((measurable_ofContinuous.comp measurable_snd).prodMap (measurable_ofContinuous.comp measurable_snd))
  have hZ : P.map Z = BrownianD.bridgeD 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (bridgeDifference a d ∘
      Prod.map (ofContinuous ∘ Prod.snd) (ofContinuous ∘ Prod.snd)) _ = _
    rw [← Measure.map_map (measurable_bridgeDifference a d)
      ((measurable_ofContinuous.comp measurable_snd).prodMap (measurable_ofContinuous.comp measurable_snd))]
    change (((η : Measure Ω).prod (ν : Measure Ω)).map
      (Prod.map (ofContinuous ∘ Prod.snd) (ofContinuous ∘ Prod.snd))).map (bridgeDifference a d) = _
    rw [← Measure.map_prod_map _ _ (measurable_ofContinuous.comp measurable_snd)
      (measurable_ofContinuous.comp measurable_snd), hηD, hνD, map_bridgeDifference a d had]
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
  have hc := tendstoUniformly_maskClock_sub (fun n => Y n w.2) L hmK hL hclockScale hclockInv hw₂
  exact tendsto_stepPath_separated_bulk hK hmK (fun n => X n w.1) (fun n => Y n w.2) B S L a d
    hS hL hc herror hA hD hw₁ hw₂


end BiconditionedTreesMaps.LukaBulk
