module

public import BiconditionedTreesMaps.Proofs.LukaSmallCoupling
public import BiconditionedTreesMaps.Proofs.LukaSmallTimeChange
public import BGW.ContinuumTrees.BrownianD
import BGW.Skorokhod.MeasurableLaws
public import BGW.Skorokhod.ScalingMultiplication
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! Coupling of the separated shuffle with arbitrary scaling coefficients for the two
components (needed for boundary regimes with proportional leaf count). -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Skorokhod BGW.ContinuumTrees BGW.Probability BGW.Probability.BridgeConvergence
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BiconditionedTreesMaps

namespace LukaBoundaryCoupling

open LukaSmall

theorem map_linearCombination_gaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : μ[id] = 0) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (μ.prod μ).map (fun p : E × E => a • p.1 + b • p.2) = μ := by
  let F : E × E →L[ℝ] E :=
    a • (ContinuousLinearMap.fst ℝ E E) + b • (ContinuousLinearMap.snd ℝ E E)
  change (μ.prod μ).map F = μ
  apply Measure.ext_of_charFunDual
  funext L
  have hleft : (L.comp F).comp (ContinuousLinearMap.inl ℝ E E) = a • L := by
    ext x
    simp [F]
  have hright : (L.comp F).comp (ContinuousLinearMap.inr ℝ E E) = b • L := by
    ext x
    simp [F]
  rw [charFunDual_map, charFunDual_prod, hleft, hright]
  simp only [IsGaussian.charFunDual_eq', hμ, map_zero, Complex.ofReal_zero, zero_mul,
    zero_sub, map_smul, smul_apply, smul_eq_mul, ← Complex.exp_add]
  congr 1
  push_cast
  have hab' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  linear_combination (-((covarianceBilinDual μ L L : ℂ) / 2)) * hab'

/-- The spatial combination `t ↦ a p₁(t) + b p₂(t)` of two càdlàg paths. -/
noncomputable def bridgeCombination (a b : ℝ) (p : D 1 ℝ × D 1 ℝ) : D 1 ℝ :=
  ⟨fun t => a * p.1 t + b * p.2 t,
    ((isCadlag p.1).continuous_comp (continuous_const.mul continuous_id)).add
      ((isCadlag p.2).continuous_comp (continuous_const.mul continuous_id))⟩

theorem measurable_bridgeCombination (a b : ℝ) : Measurable (bridgeCombination a b) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (bridgeCombination a b)
    (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (S := Set.univ) dense_univ zero_le_one (Set.mem_univ _),
    MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp, Function.comp_def]
  intro t _
  exact (((measurable_eval t).comp measurable_fst |>.const_mul a).add
    ((measurable_eval t).comp measurable_snd |>.const_mul b)).comap_le

theorem map_bridgeCombination (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((BrownianD.bridgeD 1 : Measure (D 1 ℝ)).prod (BrownianD.bridgeD 1 : Measure (D 1 ℝ))).map
      (bridgeCombination a b) = BrownianD.bridgeD 1 := by
  let ν := (BrownianD.bridgeD 1 : Measure (D 1 ℝ)).prod (BrownianD.bridgeD 1 : Measure (D 1 ℝ))
  let P : ProbabilityMeasure (D 1 ℝ) :=
    ⟨ν.map (bridgeCombination a b), inferInstance⟩
  suffices h : P = BrownianD.bridgeD 1 from congrArg ProbabilityMeasure.toMeasure h
  apply ext_of_finiteDimensional (S := Set.univ) dense_univ zero_le_one (Set.mem_univ _)
  intro J _
  let ev (f : D 1 ℝ) (t : J) := f t.val
  let μ := (BrownianD.bridgeD 1 : Measure (D 1 ℝ)).map ev
  have hev : Measurable ev := Measurable.of_eval fun t => measurable_eval t.val
  have : IsGaussian μ := ((BrownianD.isGaussianProcess_eval_bridgeD 1).hasGaussianLaw J).isGaussian_map
  have hμ : μ[id] = 0 := by
    funext t
    let L : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj t
    change L μ[id] = 0
    rw [← L.integral_comp_id_comm' IsGaussian.integrable_id, integral_map hev.aemeasurable (by fun_prop)]
    exact BrownianD.integral_eval_bridgeD 1 t.val
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map ev (Measure.map (bridgeCombination a b) _) = μ
  rw [Measure.map_map hev (measurable_bridgeCombination a b)]
  have heq : ev ∘ bridgeCombination a b = (fun p : (J → ℝ) × (J → ℝ) =>
      a • p.1 + b • p.2) ∘ Prod.map ev ev := by
    funext p
    funext t
    simp [ev, bridgeCombination]
  rw [heq, ← Measure.map_map (by fun_prop) (hev.prodMap hev), ← Measure.map_prod_map _ _ hev hev]
  exact map_linearCombination_gaussian μ hμ a b hab

/-- The mask clock approaches the identity when the centered mask fluctuations are
small compared with the number of unmasked coordinates. -/
theorem tendstoUniformly_maskClock_of_maskLimit {m K : ℕ → ℕ}
    (l : ∀ n, BinaryBridge (m n) (K n)) (L : ℕ → ℝ)
    (hL : ∀ n, L n ≠ 0) (hN : Tendsto (fun n => m n - K n) atTop atTop)
    (hscale : Tendsto (fun n => L n / (m n - K n : ℕ)) atTop (𝓝 0))
    {g : C(unitInterval, ℝ)}
    (hl : Tendsto (fun n => movingWalkPath (K n) (L n) (m n)
      (extendIncrements (l n).1.val)) atTop (𝓝 (ofContinuous g))) :
    TendstoUniformly (fun n t => maskClock (l n) t) id atTop := by
  let u (n : ℕ) := movingWalkPath (K n) (L n) (m n)
    (extendIncrements (l n).1.val)
  have hsmall := tendstoUniformly_mul_continuous
    (tendstoUniformly_of_tendsto_continuous hl) hscale
  have hinv : Tendsto (fun n => ((m n - K n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp hN)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hN.eventually_gt_atTop 0, Metric.tendsto_nhds.mp hinv _ (half_pos hε),
    Metric.tendstoUniformly_iff.mp hsmall _ (half_pos hε)] with n hn hi hsmalln t
  have hmK : K n < m n := Nat.sub_pos_iff_lt.mp hn
  let N := m n - K n
  let j := maskGridIndex (m n) t
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hn
  have hgrid : |(j.val : ℝ) - (m n : ℝ) * (t : ℝ)| ≤ 1 :=
    Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
  have hp := movingWalkPath_bridge_apply (l n).1 (L n) t j rfl
  have heq : (maskClock (l n) t : ℝ) - (t : ℝ) =
      ((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) / N - (L n / N) * u n t := by
    change u n t = _ at hp
    rw [hp]
    change ((j.val - WeightedBridge.position (l n).1 j : ℕ) : ℝ) / N - _ = _
    rw [Nat.cast_sub (position_le_val (l n) j)]
    field_simp [hNpos.ne', hL n]
    dsimp [N]
    rw [Nat.cast_sub hmK.le]
    ring
  have hfirst : |((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) / N| < ε / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr hNpos.le)] at hi
    rw [abs_div, abs_of_pos hNpos]
    exact (div_le_div_of_nonneg_right hgrid hNpos.le).trans_lt (by rwa [one_div])
  have hsecond : |(L n / N) * u n t| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm, u, N] using hsmalln t
  rw [dist_comm]
  change |(maskClock (l n) t : ℝ) - (t : ℝ)| < ε
  rw [heq]
  exact (abs_sub _ _).trans_lt (by linarith)

private theorem tendstoUniformly_comp_mask {m K : ℕ → ℕ}
    {l : ∀ n, BinaryBridge (m n) (K n)}
    (hclock : TendstoUniformly (fun n t => maskClock (l n) t) id atTop)
    {u : ℕ → D 1 ℝ} {f : C(unitInterval, ℝ)} (hu : Tendsto u atTop (𝓝 (ofContinuous f))) :
    TendstoUniformly (fun n t => u n (maskClock (l n) t)) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hf : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformly_iff.mp hclock δ hδ,
    Metric.tendstoUniformly_iff.mp (tendstoUniformly_of_tendsto_continuous hu) _ (half_pos hε)]
    with n hn hnu t
  exact (dist_triangle _ (f (maskClock (l n) t)) _).trans_lt
    (add_halves ε ▸ add_lt_add (hfδ (hn t)) (hnu _))

/-- Deterministic separation limit with arbitrary coefficients `a` and `-b`. -/
theorem tendsto_stepPath_separated_combination {m K : ℕ → ℕ} (hK : ∀ n, 1 ≤ K n)
    (hmK : ∀ᶠ n in atTop, K n < m n)
    (s : ∀ n, WeightedBridge.Bridge (m n - K n) (K n - 1))
    (l : ∀ n, BinaryBridge (m n) (K n)) (B S L : ℕ → ℝ)
    (hS : ∀ n, S n ≠ 0) (hL : ∀ n, L n ≠ 0)
    (hN : Tendsto (fun n => m n - K n) atTop atTop)
    (hscale : Tendsto (fun n => L n / (m n - K n : ℕ)) atTop (𝓝 0))
    (herror : Tendsto (fun n => ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n|) atTop (𝓝 0))
    (a b : ℝ)
    (hA : Tendsto (fun n => S n / B n) atTop (𝓝 a))
    (hD : Tendsto (fun n => L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) atTop (𝓝 b))
    {f g : C(unitInterval, ℝ)}
    (hs : Tendsto (fun n => movingWalkPath (K n - 1) (S n) (m n - K n)
      (extendIncrements (s n).val)) atTop (𝓝 (ofContinuous f)))
    (hl : Tendsto (fun n => movingWalkPath (K n) (L n) (m n)
      (extendIncrements (l n).1.val)) atTop (𝓝 (ofContinuous g))) :
    Tendsto (fun n => stepPath (separatedLukaWord (s n) (l n).1) (B n)) atTop
      (𝓝 (bridgeCombination a (-b) (ofContinuous f, ofContinuous g))) := by
  let R (n : ℕ) (t : unitInterval) :=
    ((K n : ℝ) / (m n - K n : ℕ) * ((maskGridIndex (m n) t).val - (m n : ℝ) * (t : ℝ)) -
      (maskClock (l n) t : ℝ)) / B n
  have hR : TendstoUniformly R (fun _ => 0) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp herror ε hε] with n hn t
    rw [dist_comm, Real.dist_eq, sub_zero]
    rw [Real.dist_eq, sub_zero] at hn
    have hbound : ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n| < ε :=
      (le_abs_self _).trans_lt hn
    apply lt_of_le_of_lt _ hbound
    have hgrid : |((maskGridIndex (m n) t).val : ℝ) - (m n : ℝ) * (t : ℝ)| ≤ 1 :=
      Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
    have hq : |(maskClock (l n) t : ℝ)| ≤ 1 :=
      (abs_of_nonneg (maskClock (l n) t).2.1).trans_le (maskClock (l n) t).2.2
    dsimp only [R]
    rw [abs_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hgrid (by positivity)) hq
  have hu := (tendstoUniformly_mul_continuous (tendstoUniformly_comp_mask (tendstoUniformly_maskClock_of_maskLimit l L hL hN hscale hl) hs)
    hA).sub (tendstoUniformly_mul_continuous (tendstoUniformly_of_tendsto_continuous hl) hD)
    |>.add hR
  apply tendsto_of_tendstoUniformly_path
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hmK, Metric.tendstoUniformly_iff.mp hu ε hε] with n hn he t
  rw [stepPath_separatedLukaWord (hK n) hn _ _ _ _ _ (hS n) (hL n)]
  have hid : bridgeCombination a (-b) (ofContinuous f, ofContinuous g) t =
      a * f t - b * g t + 0 := by
    change a * f t + (-b) * g t = _
    ring
  rw [hid]
  exact he t

/-- The two independently sampled inputs to the separated shuffle, with arbitrary scaling
coefficients `a, b` satisfying `a² + b² = 1`, give a standard Brownian bridge. -/
theorem tendsto_separatedLukaLaw_combination (m K : ℕ → ℕ) (hK : ∀ n, 1 ≤ K n)
    (hmK : ∀ᶠ n in atTop, K n < m n)
    (p : ∀ n, PMF (WeightedBridge.Bridge (m n - K n) (K n - 1)))
    (q : ∀ n, PMF (BinaryBridge (m n) (K n))) (B S L : ℕ → ℝ)
    (hS : ∀ n, S n ≠ 0) (hL : ∀ n, L n ≠ 0)
    (hN : Tendsto (fun n => m n - K n) atTop atTop)
    (hscale : Tendsto (fun n => L n / (m n - K n : ℕ)) atTop (𝓝 0))
    (herror : Tendsto (fun n => ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n|) atTop (𝓝 0))
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (hA : Tendsto (fun n => S n / B n) atTop (𝓝 a))
    (hD : Tendsto (fun n => L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) atTop (𝓝 b))
    (hp : Tendsto (fun n => pmfProbability ((p n).map (fun s =>
      movingWalkPath (K n - 1) (S n) (m n - K n) (extendIncrements s.val))))
      atTop (𝓝 (BrownianD.bridgeD 1)))
    (hq : Tendsto (fun n => pmfProbability ((q n).map (fun l =>
      movingWalkPath (K n) (L n) (m n) (extendIncrements l.1.val)))) atTop (𝓝 (BrownianD.bridgeD 1))) :
    Tendsto (fun n => pmfProbability ((p n).bind (fun s => (q n).map (fun l =>
      stepPath (separatedLukaWord s l.1) (B n))))) atTop (𝓝 (BrownianD.bridgeD 1)) := by
  let A (n : ℕ) := WeightedBridge.Bridge (m n - K n) (K n - 1)
  let C (n : ℕ) := BinaryBridge (m n) (K n)
  let lukaBoundaryCoupleMeasurableA (n : ℕ) : MeasurableSpace (A n) := ⊤
  let lukaBoundaryCoupleMeasurableC (n : ℕ) : MeasurableSpace (C n) := ⊤
  let lukaBoundaryCoupleSingletonA (n : ℕ) : MeasurableSingletonClass (A n) := ⟨fun _ => trivial⟩
  let lukaBoundaryCoupleSingletonC (n : ℕ) : MeasurableSingletonClass (C n) := ⟨fun _ => trivial⟩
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
    bridgeCombination a (-b) (ofContinuous w.1.2, ofContinuous w.2.2)
  have hG (n : ℕ) : Measurable (G n) := measurable_of_countable (G n)
  have hF (n : ℕ) : Measurable (F n) := (hG n).comp ((hX n).prodMap (hY n))
  have hηD : (η : Measure Ω).map (ofContinuous ∘ Prod.snd) = (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_ofContinuous measurable_snd, hη, bridgeD_eq_map_continuous]
    rfl
  have hνD : (ν : Measure Ω).map (ofContinuous ∘ Prod.snd) = (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_ofContinuous measurable_snd, hν, bridgeD_eq_map_continuous]
    rfl
  have hZm : Measurable Z :=
    (measurable_bridgeCombination a (-b)).comp
      ((measurable_ofContinuous.comp measurable_snd).prodMap
        (measurable_ofContinuous.comp measurable_snd))
  have hab' : a ^ 2 + (-b) ^ 2 = 1 := by simpa [neg_sq] using hab
  have hZ : P.map Z = BrownianD.bridgeD 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (bridgeCombination a (-b) ∘
      Prod.map (ofContinuous ∘ Prod.snd) (ofContinuous ∘ Prod.snd)) _ = _
    rw [← Measure.map_map (measurable_bridgeCombination a (-b))
      ((measurable_ofContinuous.comp measurable_snd).prodMap
        (measurable_ofContinuous.comp measurable_snd))]
    change (((η : Measure Ω).prod (ν : Measure Ω)).map
      (Prod.map (ofContinuous ∘ Prod.snd) (ofContinuous ∘ Prod.snd))).map
        (bridgeCombination a (-b)) = _
    rw [← Measure.map_prod_map _ _ (measurable_ofContinuous.comp measurable_snd)
      (measurable_ofContinuous.comp measurable_snd), hηD, hνD,
      map_bridgeCombination a (-b) hab']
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
  exact tendsto_stepPath_separated_combination hK hmK (fun n => X n w.1) (fun n => Y n w.2)
    B S L hS hL hN hscale herror a b hA hD hw₁ hw₂

end LukaBoundaryCoupling

end BiconditionedTreesMaps
