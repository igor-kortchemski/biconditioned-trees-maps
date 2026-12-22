module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
public import BGW.ContinuumTrees.BridgeConvergence.CriticalDrift
public import BGW.StableTrees.StableDensityAPI

public import BiconditionedTreesMaps.Proofs.PropBridgesTransfer
public import BiconditionedTreesMaps.Proofs.PropBridgesWalkTransport
public import BiconditionedTreesMaps.Proofs.PropBridgesResidual
public import BiconditionedTreesMaps.Proofs.PropBridgesTilt
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxScaling
import BGW.StableTrees.Scalar.StableDensityBounds
import BGW.Skorokhod.Postcomp

/-! Propositions 3.4 and 3.5, stable bridge limits from proportional local limits. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence BGW.Probability.RandomWalk
open BGW.Skorokhod BGW.StableTrees
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

namespace PropBridges

/-- The drifted stable density is the translate of the undrifted stable density. -/
theorem driftedStableDensity_eq_translate (α a drift t y : ℝ) :
    driftedStableDensity α a drift t y =
      stableDensityAt α t (((y - drift * t) / a)) / a := rfl

/-- Shifting the local-limit center by `drift * v n` removes the drift from the density. -/
theorem proportionalWalkLLT_shift_center {w : ℕ → ℝ≥0} {b center v : ℕ → ℝ}
    {α a drift : ℝ} (hv : Tendsto v atTop atTop)
    (hLLT : ProportionalWalkLLT w b center v (driftedStableDensity α a drift)) :
    ProportionalWalkLLT w b (fun n => center n + drift * v n) v
      (fun t y => stableDensityAt α t (y / a) / a) := by
  intro t ht δ hδ
  have hv0 : ∀ᶠ n in atTop, v n ≠ 0 := hv.eventually_ne_atTop 0
  filter_upwards [hLLT t ht δ hδ, hv0] with n hn hvn
  intro k
  have hkeq :
      (k : ℝ) - (center n + drift * v n) * t =
        ((k : ℝ) - center n * t) - drift * t * v n := by ring
  have harg :
      (((k : ℝ) - (center n + drift * v n) * t) / v n) / a =
        ((((k : ℝ) - center n * t) / v n) - drift * t) / a := by
    rw [hkeq]
    field_simp [hvn]
  have hn' := hn k
  unfold driftedStableDensity at hn'
  simpa only [harg] using hn'

/-- Proposition 3.4 target bridge, written as a spatial scaling of the centered stable bridge. -/
theorem driftedStableBridge_three_four (α a drift : ℝ) :
    driftedStableBridge α a drift 0 =
      (centeredStableBridgeLaw α (-drift / a)).map (mulPath a) := by
  simp [driftedStableBridge]

/-- Proposition 3.5 target bridge, written in the form used by the common bridge criterion. -/
theorem driftedStableBridge_three_five (α a drift c : ℝ) :
    driftedStableBridge α a drift c =
      (centeredStableBridgeLaw α ((c - drift) / a)).map (mulPath a) := rfl

/-- The shifted endpoint deviation for Proposition 3.4 tends to `-drift / a`. -/
theorem endpointDeviation_shifted_three_four (x v : ℕ → ℝ) (a drift : ℝ)
    (ha : a ≠ 0) (hv : Tendsto v atTop atTop) :
    Tendsto (fun n => ((x n : ℝ) - (x n + drift * v n)) / (a * v n)) atTop
      (𝓝 (-drift / a)) := by
  have hv0 : ∀ᶠ n in atTop, v n ≠ 0 := hv.eventually_ne_atTop 0
  have hconst : Tendsto (fun _ : ℕ => -drift / a) atTop (𝓝 (-drift / a)) :=
    tendsto_const_nhds
  refine hconst.congr' ?_
  filter_upwards [hv0] with n hvn
  field_simp [hvn, ha]
  ring

/-- The shifted endpoint deviation for Proposition 3.5 tends to `(c - drift) / a`. -/
theorem endpointDeviation_shifted_three_five {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {x : ℕ → ℕ} {v : ℕ → ℝ} {a drift c : ℝ}
    (ha : a ≠ 0) (hv : Tendsto v atTop atTop)
    (hdev : Tendsto (fun n => endpointDeviation bd.law x n / v n) atTop (𝓝 c)) :
    Tendsto (fun n =>
      ((x n : ℝ) - ((n : ℝ) * mean (stepIntegerMeasure bd.law) + drift * v n)) /
        (a * v n)) atTop (𝓝 ((c - drift) / a)) := by
  have hv0 : ∀ᶠ n in atTop, v n ≠ 0 := hv.eventually_ne_atTop 0
  have hlim : Tendsto (fun n => (endpointDeviation bd.law x n / v n - drift) / a)
      atTop (𝓝 ((c - drift) / a)) := (hdev.sub tendsto_const_nhds).div_const a
  refine hlim.congr' ?_
  filter_upwards [hv0] with n hvn
  unfold endpointDeviation
  field_simp [hvn, ha]
  ring


/-- Proposition 3.4: the hypothesis, rewritten with the center shifted by `drift * v n`. -/
theorem proposition_3_4_llt_shifted
    (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (b v : ℕ → ℝ) (α a drift : ℝ)
    (_hspan : WeightSpanOne w) (_hα : 1 < α ∧ α ≤ 2) (_ha : 0 < a)
    (_hbulk : ∀ᶠ n in atTop, (leastPositiveDegree w : ℝ) < endpointRate x n ∧
      ENNReal.ofReal (endpointRate x n) < upperTiltMean w)
    (_hb : MatchesEndpoint w x b) (_hv : Tendsto v atTop atTop)
    (_hLLT : ProportionalWalkLLT w b (fun n => x n) v (driftedStableDensity α a drift)) :
    ProportionalWalkLLT w b (fun n => (x n : ℝ) + drift * v n) v
      (fun t y => stableDensityAt α t (y / a) / a) :=
  proportionalWalkLLT_shift_center _hv _hLLT

/-- Proposition 3.5: the hypothesis, rewritten with the center shifted by `drift * v n`. -/
theorem proposition_3_5_llt_shifted
    (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (ρ : ℝ≥0) (bd : BoundaryStep w ρ)
    (v : ℕ → ℝ) (α a drift c : ℝ)
    (_hspan : WeightSpanOne w) (_hα : 1 < α ∧ α ≤ 2) (_ha : 0 < a)
    (_hm : Integrable (fun k : ℤ => (k : ℝ)) (stepIntegerMeasure bd.law))
    (_hv : Tendsto v atTop atTop)
    (_hLLT : ProportionalWalkLLT w (fun _ => ρ)
      (fun n => (n : ℝ) * mean (stepIntegerMeasure bd.law)) v
      (driftedStableDensity α a drift))
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / v n) atTop (𝓝 c)) :
    ProportionalWalkLLT w (fun _ => ρ)
        (fun n => (n : ℝ) * mean (stepIntegerMeasure bd.law) + drift * v n) v
        (fun t y => stableDensityAt α t (y / a) / a) ∧
      Tendsto (fun n =>
        ((x n : ℝ) - ((n : ℝ) * mean (stepIntegerMeasure bd.law) + drift * v n)) /
          (a * v n)) atTop (𝓝 ((c - drift) / a)) := by
  have ha0 : a ≠ 0 := _ha.ne'
  exact ⟨proportionalWalkLLT_shift_center _hv _hLLT,
    endpointDeviation_shifted_three_five bd ha0 _hv _hdev⟩


private theorem stableDensityAt_lipschitz {α : ℝ} (hα : 1 < α ∧ α ≤ 2) (t : ℝ) :
    ∃ C : ℝ≥0, LipschitzWith C (stableDensityAt α t) := by
  let c := t ^ (-1 / α)
  let A : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  have hlin : LipschitzWith A (fun x : ℝ => c * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    rfl
  exact ⟨_, hlin.comp ((Scalar.lipschitzWith_stableDensity hα).comp hlin)⟩

private theorem stableDensityAt_atBot {α t : ℝ} (hα : 1 < α ∧ α ≤ 2) (_ht : 0 < t) :
    Tendsto (stableDensityAt α t) atBot (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_abs_mul_stableDensity_le hα
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  refine eventually_atBot.2 ⟨-(C / ε + 1), fun x hx => ?_⟩
  have hxneg : x < 0 := by
    linarith [div_nonneg hC₀ hε.le]
  have hxε : C < |x| * ε := by
    rw [abs_of_neg hxneg]
    have h := mul_le_mul_of_nonneg_right hx hε.le
    rw [neg_mul, add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at h
    linarith
  have hbound := hC (t ^ (-1 / α) * x)
  rw [show t ^ (-1 / α) * x * Scalar.stableDensity α (t ^ (-1 / α) * x) =
    x * stableDensityAt α t x by unfold stableDensityAt; ring, abs_mul] at hbound
  rw [Real.dist_eq, sub_zero]
  exact lt_of_mul_lt_mul_left (hbound.trans_lt hxε) (abs_nonneg x)

private theorem fullAtom_limit {p : ℕ → PMF ℕ} {m : ℕ → ℕ} {s c : ℕ → ℝ} {α lam : ℝ}
    (hα : 1 < α ∧ α ≤ 2)
    (hend : Tendsto (fun n => ((m n : ℝ) - c n) / s n) atTop (𝓝 lam))
    (hLLT : ∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |s n * (sumMeasureZ (p n) ⌊(n : ℝ) * t⌋₊ {(k : ℤ)}).toReal -
        stableDensityAt α t (((k : ℝ) - c n * t) / s n)| < ε) :
    Tendsto (fun n => s n * (sumMeasureZ (p n) n {(m n : ℤ)}).toReal) atTop
      (𝓝 (Scalar.stableDensity α lam)) := by
  have herror : Tendsto (fun n => s n * (sumMeasureZ (p n) n {(m n : ℤ)}).toReal -
      stableDensityAt α 1 (((m n : ℝ) - c n) / s n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hLLT 1 zero_lt_one ε hε] with n hn
    simpa [Real.dist_eq] using hn (m n)
  have := herror.add (((stableDensityAt_continuous (t := 1) hα).tendsto lam).comp hend)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, stableDensityAt_one] using this

/-- Bridge convergence from a stable local limit for the normalized step laws. -/
theorem tendsto_bridge_of_normalized_proportionalLLT
    (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (m n))
    (s c : ℕ → ℝ) (hs : ∀ n, 0 < s n) (hscale : Tendsto s atTop atTop)
    {α drift lam : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (hint : ∀ n, Integrable (fun k : ℕ => (k : ℝ)) (movingStepLaw μ θ hθ n).toMeasure)
    (hc : ∀ n, c n = (n : ℝ) * (∫ k : ℕ, (k : ℝ) ∂(movingStepLaw μ θ hθ n).toMeasure) +
      drift * s n)
    (hend : Tendsto (fun n => ((m n : ℝ) - c n) / s n) atTop (𝓝 lam))
    (hLLT : ∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |s n * (sumMeasureZ (movingStepLaw μ θ hθ n) ⌊(n : ℝ) * t⌋₊ {(k : ℤ)}).toReal -
        stableDensityAt α t (((k : ℝ) - c n * t) / s n)| < ε) :
    Tendsto (fun n => movingBridgeLaw μ m s n (hpos n)) atTop
      (𝓝 (centeredStableBridgeLaw α lam)) := by
  let p := movingStepLaw μ θ hθ
  obtain ⟨hctop, hdrift, hmean, hwalk, hinitial⟩ :=
    tendsto_movingWalk_of_proportionalLLT p m s c hs hscale hα hint hc hend hLLT
  refine tendsto_bridge_of_walk_and_residual μ θ m hθ hpos hα hscale hend
    (fullAtom_limit hα hend hLLT) ?_ hwalk hdrift hinitial
  intro a ha
  have haR : (a : ℝ) < 1 := by exact_mod_cast ha.2
  have ht : 0 < 1 - (a : ℝ) := sub_pos.mpr haR
  let d := stableDensityAt α (1 - (a : ℝ))
  obtain ⟨C, hC⟩ := stableDensityAt_lipschitz hα (1 - (a : ℝ))
  have htop : Tendsto (fun n => c n * (1 - (a : ℝ)) / s n) atTop atTop := by
    refine (hctop.const_mul_atTop ht).congr fun n => ?_
    ring
  have hLLT' := sumAtom_int_localLimit p s (fun n => c n * (1 - (a : ℝ))) _
    (Eventually.of_forall hs) htop (stableDensityAt_atBot hα ht) (hLLT _ ht)
  exact sumAtom_complement_localLimit p s (fun n => c n * (1 - (a : ℝ)))
    (show (a : ℝ) ∈ Icc 0 1 from ⟨a.coe_nonneg, haR.le⟩)
    (Eventually.of_forall hs) hC hint hmean hLLT'

private theorem continuous_mulPath_unit (a : ℝ) : Continuous (mulPath (T := 1) a) :=
  D.continuous_postcomp ⟨fun x => a * x, continuous_const.mul continuous_id⟩

end PropBridges

open PropBridges

/-- Proposition 3.5. -/
theorem proposition_3_5_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (ρ : ℝ≥0) (bd : BoundaryStep w ρ) (v : ℕ → ℝ) (α a drift c : ℝ)
    (_hspan : WeightSpanOne w) (_hα : 1 < α ∧ α ≤ 2) (_ha : 0 < a)
    (_hm : Integrable (fun k : ℤ => (k : ℝ)) (stepIntegerMeasure bd.law))
    (_hv : Tendsto v atTop atTop)
    (_hLLT : ProportionalWalkLLT w (fun _ => ρ)
      (fun n => (n : ℝ) * mean (stepIntegerMeasure bd.law)) v (driftedStableDensity α a drift))
    (_hdev : Tendsto (fun n => endpointDeviation bd.law x n / v n) atTop (𝓝 c)) :
    BridgePathLimit w x h v (driftedStableBridge α a drift c) := by
  let μ := bd.law
  let θ : ℕ → ℝ := fun _ => 0
  let hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal) :=
    fun _ => by simpa [θ] using ENNReal.summable_toReal (PMF.tsum_coe_ne_top μ)
  have hp : movingStepLaw μ θ hθ = fun _ => μ := by
    funext n
    exact tiltedStepLaw_zero μ (hθ n)
  let B := fun n => a * positiveRowScale (v n)
  let M := mean (stepIntegerMeasure μ)
  let center := fun n : ℕ => (n : ℝ) * M + (drift / a) * B n
  let lam := (c - drift) / a
  have hv := _hv.eventually_gt_atTop 0
  have hB (n : ℕ) : 0 < B n := mul_pos _ha (by unfold positiveRowScale; split <;> positivity)
  have hBv : ∀ᶠ n in atTop, B n = a * v n :=
    hv.mono fun n hn => by simp [B, positiveRowScale, hn]
  have hscale : Tendsto B atTop atTop := (_hv.const_mul_atTop _ha).congr' (hBv.mono fun _ hn => hn.symm)
  have hi : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure := by
    change Integrable (fun k : ℤ => (k : ℝ))
      (μ.toMeasure.map (fun k : ℕ => (k : ℤ))) at _hm
    simpa only [Function.comp_def, Int.cast_natCast] using
      (integrable_map_measure (measurable_of_countable (fun k : ℤ => (k : ℝ))).aestronglyMeasurable
        (measurable_of_countable (fun k : ℕ => (k : ℤ))).aemeasurable).mp _hm
  have hM : M = ∫ k : ℕ, (k : ℝ) ∂μ.toMeasure := by
    unfold M mean stepIntegerMeasure
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp
  have hc' (n : ℕ) : center n =
      (n : ℝ) * (∫ k : ℕ, (k : ℝ) ∂(movingStepLaw μ θ hθ n).toMeasure) + (drift / a) * B n := by
    rw [hp, ← hM]
  have hend : Tendsto (fun n => ((x n : ℝ) - center n) / B n) atTop (𝓝 lam) := by
    refine ((_hdev.sub_const drift).div_const a).congr' ?_
    filter_upwards [hv, hBv] with n hn hBn
    dsimp only [endpointDeviation, center, M, μ]
    rw [hBn]
    field_simp [_ha.ne', hn.ne']
    ring
  have hnorm := proportionalWalkLLT_normalizedTiltAt _hLLT (fun _ => ρ)
    (Eventually.of_forall fun _ => rfl) (fun _ => bd.mass_ne_zero) (fun _ => bd.mass_ne_top)
  have hLLT' : ∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |B n * (sumMeasureZ (movingStepLaw μ θ hθ n) ⌊(n : ℝ) * t⌋₊ {(k : ℤ)}).toReal -
        stableDensityAt α t (((k : ℝ) - center n * t) / B n)| < ε := by
    intro t ht ε hε
    filter_upwards [hnorm t ht (ε / a) (div_pos hε _ha), hv, hBv] with n hn hvn hBn k
    have harg : ((k : ℝ) - center n * t) / B n =
        ((((k : ℝ) - (n : ℝ) * M * t) / v n) - drift * t) / a := by
      dsimp only [center]
      rw [hBn]
      field_simp [_ha.ne', hvn.ne']
      ring
    let V := stableDensityAt α t ((((k : ℝ) - (n : ℝ) * M * t) / v n - drift * t) / a)
    let P := (sumMeasureZ μ ⌊(n : ℝ) * t⌋₊ {(k : ℤ)}).toReal
    have hh : |v n * P - V / a| < ε / a := hn k
    rw [harg, hp, hBn]
    change |a * v n * P - V| < ε
    rw [show a * v n * P - V = a * (v n * P - V / a) by field_simp,
      abs_mul, abs_of_pos _ha]
    exact (mul_lt_mul_of_pos_left hh _ha).trans_eq (mul_div_cancel₀ _ _ha.ne')
  let hpos := fun n => (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one
    bd.radius_pos bd.mass_ne_zero bd.mass_ne_top n (x n)).2 (h n)
  have hlim := tendsto_bridge_of_normalized_proportionalLLT μ θ x hθ hpos B center hB hscale _hα
    (fun n => by rw [hp]; exact hi) hc' hend hLLT'
  refine ⟨hv, ?_⟩
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    (continuous_mulPath_unit a)
  refine hmap.congr fun n => ?_
  have hscale_eq : B n / positiveRowScale (v n) = a := by
    apply mul_div_cancel_right₀
    exact (ne_of_gt (by unfold positiveRowScale; split <;> positivity))
  rw [← hscale_eq, movingBridgeLaw_map_mulPath μ x B (fun n => positiveRowScale (v n)) (hpos n)
    (hB n).ne']
  exact movingBridgeLaw_normalizedTiltAt w ρ bd.radius_pos bd.mass_ne_zero bd.mass_ne_top
    x (fun n => positiveRowScale (v n)) n (h n)

/-- Proposition 3.4. -/
theorem proposition_3_4_proof (w : ℕ → ℝ≥0) (x : ℕ → ℕ) (h : CompatibleBridges w x)
    (b v : ℕ → ℝ) (α a drift : ℝ)
    (_hspan : WeightSpanOne w) (_hα : 1 < α ∧ α ≤ 2) (_ha : 0 < a)
    (_hbulk : ∀ᶠ n in atTop, (leastPositiveDegree w : ℝ) < endpointRate x n ∧
      ENNReal.ofReal (endpointRate x n) < upperTiltMean w)
    (_hb : MatchesEndpoint w x b) (_hv : Tendsto v atTop atTop)
    (_hLLT : ProportionalWalkLLT w b (fun n => x n) v (driftedStableDensity α a drift)) :
    BridgePathLimit w x h v (driftedStableBridge α a drift 0) := by
  classical
  have hsupport : ∃ k, w k ≠ 0 := by
    by_contra ht
    push Not at ht
    have hh := _hspan 2 0 (fun k hk => (hk.ne' (ht k)).elim)
    norm_num at hh
  obtain ⟨j, hj⟩ := _hb.exists
  let q₀ := Real.toNNReal (b j)
  have hq₀R : (q₀ : ℝ) = b j := Real.coe_toNNReal _ hj.1.1.le
  have hq₀ : 0 < q₀ := by exact_mod_cast (show 0 < (q₀ : ℝ) by rw [hq₀R]; exact hj.1.1)
  have hR₀ : (q₀ : ℝ≥0∞) < weightRadius w := by
    exact hj.1.2
  obtain ⟨hz₀, ht₀⟩ := interior_tilt_mass hsupport hq₀ hR₀
  let q := fun n => if InteriorTilt w (b n) then Real.toNNReal (b n) else q₀
  have hq (n : ℕ) : 0 < q n := by
    dsimp only [q]
    split_ifs with h
    · exact Real.toNNReal_pos.mpr h.1
    · exact hq₀
  have hR (n : ℕ) : (q n : ℝ≥0∞) < weightRadius w := by
    dsimp only [q]
    split_ifs with h
    · exact h.2
    · exact hR₀
  let hz := fun n => (interior_tilt_mass hsupport (hq n) (hR n)).1
  let ht := fun n => (interior_tilt_mass hsupport (hq n) (hR n)).2
  obtain ⟨θ, hθ, hp⟩ := exists_relative_tilts w q₀ hq₀ hz₀ ht₀ q hq hz ht
  let μ := normalizedTiltAt w q₀ hz₀ ht₀
  let p := movingStepLaw μ θ hθ
  have hqeq : ∀ᶠ n in atTop, (q n : ℝ) = b n :=
    _hb.mono fun n hn => by simp [q, hn.1, Real.coe_toNNReal _ hn.1.1.le]
  have hi (n : ℕ) : Integrable (fun k : ℕ => (k : ℝ)) (p n).toMeasure := by
    dsimp only [p]
    rw [hp]
    exact integrable_interior_tilt w (q n) (hR n) (hz n) (ht n)
  have heq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (∫ k : ℕ, (k : ℝ) ∂(p n).toMeasure) = x n := by
    filter_upwards [_hb, hqeq, eventually_ge_atTop 1] with n hn hqn hn₀
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn₀)
    have h := hi n
    dsimp only [p] at h ⊢
    rw [hp] at h ⊢
    rw [integral_eq_tiltMean _ _ _ _ h, hqn, hn.2, endpointRate, max_eq_left hn₀]
    exact mul_div_cancel₀ _ hn0
  let B := fun n => a * positiveRowScale (v n)
  let center := fun n : ℕ => (n : ℝ) * (∫ k : ℕ, (k : ℝ) ∂(p n).toMeasure) + (drift / a) * B n
  let lam := -drift / a
  have hv := _hv.eventually_gt_atTop 0
  have hB (n : ℕ) : 0 < B n := mul_pos _ha (by unfold positiveRowScale; split <;> positivity)
  have hBv : ∀ᶠ n in atTop, B n = a * v n :=
    hv.mono fun n hn => by simp [B, positiveRowScale, hn]
  have hscale : Tendsto B atTop atTop := (_hv.const_mul_atTop _ha).congr'
    (hBv.mono fun _ hn => hn.symm)
  have hend : Tendsto (fun n => ((x n : ℝ) - center n) / B n) atTop (𝓝 lam) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [heq, Eventually.of_forall hB] with n hn hBn
    dsimp only [center, lam]
    rw [hn]
    field_simp [_ha.ne', hBn.ne']
    ring
  have hnorm := proportionalWalkLLT_normalizedTiltAt _hLLT q hqeq hz ht
  have hLLT' : ∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |B n * (sumMeasureZ (p n) ⌊(n : ℝ) * t⌋₊ {(k : ℤ)}).toReal -
        stableDensityAt α t (((k : ℝ) - center n * t) / B n)| < ε := by
    intro t ht' ε hε
    filter_upwards [hnorm t ht' (ε / a) (div_pos hε _ha), hv, hBv, heq] with n hn hvn hBn hcen k
    have harg : ((k : ℝ) - center n * t) / B n =
        ((((k : ℝ) - (x n : ℝ) * t) / v n) - drift * t) / a := by
      dsimp only [center]
      rw [hcen, hBn]
      field_simp [_ha.ne', hvn.ne']
      ring
    let V := stableDensityAt α t ((((k : ℝ) - (x n : ℝ) * t) / v n - drift * t) / a)
    let P := (sumMeasureZ (p n) ⌊(n : ℝ) * t⌋₊ {(k : ℤ)}).toReal
    have hh : |v n * P - V / a| < ε / a := by
      dsimp only [P, p]
      rw [hp]
      exact hn k
    rw [harg, hBn]
    change |a * v n * P - V| < ε
    rw [show a * v n * P - V = a * (v n * P - V / a) by field_simp,
      abs_mul, abs_of_pos _ha]
    exact (mul_lt_mul_of_pos_left hh _ha).trans_eq (mul_div_cancel₀ _ _ha.ne')
  let hpos := fun n => (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one
    hq₀ hz₀ ht₀ n (x n)).2 (h n)
  have hlim := tendsto_bridge_of_normalized_proportionalLLT μ θ x hθ hpos B center hB hscale
    _hα hi (fun _ => rfl) hend hLLT'
  refine ⟨hv, ?_⟩
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    (continuous_mulPath_unit a)
  have hgoal : driftedStableBridge α a drift 0 = (centeredStableBridgeLaw α lam).map (mulPath a) := by
    simp [driftedStableBridge, lam]
  rw [hgoal]
  refine hmap.congr fun n => ?_
  have hscale_eq : B n / positiveRowScale (v n) = a := by
    apply mul_div_cancel_right₀
    exact (ne_of_gt (by unfold positiveRowScale; split <;> positivity))
  rw [← hscale_eq, movingBridgeLaw_map_mulPath μ x B (fun n => positiveRowScale (v n)) (hpos n)
    (hB n).ne']
  exact movingBridgeLaw_normalizedTiltAt w q₀ hq₀ hz₀ ht₀
    x (fun n => positiveRowScale (v n)) n (h n)

end BiconditionedTreesMaps
