module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryBridgeRows
import BGW.Skorokhod.JumpEnumeration
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxScaling
import BGW.Skorokhod.OptionalGaps

/-! Squared jumps under the Vervaat rotation and a spatial dilation. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability.BridgeConvergence MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace BiconditionedTreesMaps.LukaBoundary

private noncomputable def jumpRotation (g : unitInterval) : unitInterval ≃ unitInterval where
  toFun t := if t = 0 then 0 else
    if h : (g : ℝ) + t ≤ 1 then ⟨g + t, add_nonneg g.2.1 t.2.1, h⟩
      else ⟨g + t - 1, by linarith, by linarith [g.2.2, t.2.2]⟩
  invFun t := if t = 0 then 0 else
    if h : (g : ℝ) < t then ⟨t - g, by linarith, by linarith [g.2.1, t.2.2]⟩
      else ⟨1 + t - g, by linarith [g.2.2, t.2.1], by linarith⟩
  left_inv t := by
    have hz (x : unitInterval) : x ≠ 0 → 0 < (x : ℝ) := fun h =>
      lt_of_le_of_ne x.2.1 (fun e => h (Subtype.ext e.symm))
    by_cases h : t = 0
    · simp [h]
    · have hp := hz t h
      simp only [ite_eq_right h]
      split
      · rename_i hgt
        have hne : (⟨(g : ℝ) + t, add_nonneg g.2.1 t.2.1, hgt⟩ : unitInterval) ≠ 0 :=
          fun e => by have he := congrArg Subtype.val e; change (g : ℝ) + t = 0 at he; linarith [g.2.1]
        simp only [ite_eq_right hne, dite_eq_left (lt_add_of_pos_right (g : ℝ) hp)]
        apply Subtype.ext
        dsimp
        ring
      · rename_i hgt
        have hne : (⟨(g : ℝ) + t - 1, by linarith, by linarith [g.2.2, t.2.2]⟩ : unitInterval) ≠ 0 :=
          fun e => by have he := congrArg Subtype.val e; change (g : ℝ) + t - 1 = 0 at he; linarith
        have hle : ¬ (g : ℝ) < g + t - 1 := by linarith [t.2.2]
        simp only [ite_eq_right hne, dite_eq_right hle]
        apply Subtype.ext
        dsimp
        ring
  right_inv t := by
    by_cases h : t = 0
    · simp [h]
    · have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun e => h (Subtype.ext e.symm))
      simp only [ite_eq_right h]
      split
      · rename_i hgt
        have hne : (⟨(t : ℝ) - g, by linarith, by linarith [g.2.1, t.2.2]⟩ : unitInterval) ≠ 0 :=
          fun e => by have he := congrArg Subtype.val e; change (t : ℝ) - g = 0 at he; linarith
        have hle : (g : ℝ) + (t - g) ≤ 1 := by linarith [t.2.2]
        simp only [ite_eq_right hne, dite_eq_left hle]
        apply Subtype.ext
        dsimp
        ring
      · rename_i hgt
        have hne : (⟨1 + (t : ℝ) - g, by linarith [g.2.2, t.2.1], by linarith⟩ : unitInterval) ≠ 0 :=
          fun e => by have he := congrArg Subtype.val e; change 1 + (t : ℝ) - g = 0 at he; linarith [g.2.2]
        have hle : ¬ (g : ℝ) + (1 + t - g) ≤ 1 := by linarith
        simp only [ite_eq_right hne, dite_eq_right hle]
        apply Subtype.ext
        dsimp
        ring

private theorem wrap_time_value (f : D 1 ℝ) :
    (vervaatWrapTime f : ℝ) = 1 - (vervaatTime f : ℝ) := by
  rw [vervaatWrapTime, projIcc_of_mem zero_le_one]
  constructor <;> linarith [(vervaatTime f).2.1, (vervaatTime f).2.2]

private theorem pathJump_vervaatD_rotation (f : D 1 ℝ) (t : unitInterval) :
    pathJump (vervaatD f) t = pathJump f (jumpRotation (vervaatTime f) t) := by
  by_cases ht : t = 0
  · subst t
    have hz : jumpRotation (vervaatTime f) 0 = 0 := by simp [jumpRotation]
    rw [hz]
    simp [pathJump, leftLim_eq_of_isBot (a := (0 : unitInterval)) isBot_bot]
  have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun e => ht (Subtype.ext e.symm))
  have hrw : t = vervaatWrapTime f ↔ (vervaatTime f : ℝ) + t = 1 := by
    constructor
    · intro he
      rw [he, wrap_time_value]
      ring
    · intro he
      apply Subtype.ext
      rw [wrap_time_value]
      linarith
  by_cases hwrap : t = vervaatWrapTime f
  · have he := hrw.mp hwrap
    have hrot : jumpRotation (vervaatTime f) t = ⟨1, zero_le_one, le_rfl⟩ := by
      apply Subtype.ext
      simp [jumpRotation, ht, he]
    rw [hrot, pathJump, hwrap]
    exact vervaatD_wrap_sub_leftLim f (hwrap ▸ hp)
  · have hh : (vervaatTime f : ℝ) + t ≠ 1 := fun e => hwrap (hrw.mpr e)
    have hrot : projIcc 0 1 zero_le_one
        (if (vervaatTime f : ℝ) + t < 1 then (vervaatTime f : ℝ) + t
          else (vervaatTime f : ℝ) + t - 1) = jumpRotation (vervaatTime f) t := by
      by_cases hlt : (vervaatTime f : ℝ) + t < 1
      · have hmem : (vervaatTime f : ℝ) + t ∈ Icc (0 : ℝ) 1 :=
          ⟨add_nonneg (vervaatTime f).2.1 t.2.1, hlt.le⟩
        rw [ite_eq_left hlt, projIcc_of_mem zero_le_one hmem]
        simp [jumpRotation, ht, hlt.le]
      · have hmem : (vervaatTime f : ℝ) + t - 1 ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
        have hh' : ¬ (vervaatTime f : ℝ) + t ≤ 1 := fun hle => hh (le_antisymm hle (le_of_not_gt hlt))
        rw [ite_eq_right hlt, projIcc_of_mem zero_le_one hmem]
        simp [jumpRotation, ht, hh']
    rw [pathJump, vervaatD_jump_of_ne_wrap f t hp hwrap, hrot]
    rfl

private theorem pathJump_mulPath (a : ℝ) (f : D 1 ℝ) (t : unitInterval) :
    pathJump (mulPath a f) t = a * pathJump f t := by
  by_cases ht : t = 0
  · subst t
    simp [pathJump, leftLim_eq_of_isBot (a := (0 : unitInterval)) isBot_bot]
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr ht⟩
    have h := ((isCadlag f).tendsto_nhdsLT_leftLim t).const_mul a
    have he : Function.leftLim (mulPath a f) t = a * Function.leftLim f t :=
      leftLim_eq_of_tendsto h
    change a * f t - Function.leftLim (mulPath a f) t = a * (f t - Function.leftLim f t)
    rw [he, mul_sub]

/-- Rotating preserves total squared jump size. Spatial dilation squares its factor. -/
theorem jumpSquareSum_scaled_vervaat (a : ℝ) (f : D 1 ℝ)
    (hf : Summable (fun t : unitInterval => pathJump f t ^ 2)) :
    Summable (fun t : unitInterval => pathJump (mulPath a (vervaatD f)) t ^ 2) ∧
    jumpSquareSum (mulPath a (vervaatD f)) = a ^ 2 * jumpSquareSum f := by
  let e : unitInterval ≃ unitInterval := jumpRotation (vervaatTime f)
  have he (t : unitInterval) : pathJump (mulPath a (vervaatD f)) t ^ 2 =
      a ^ 2 * pathJump f (e t) ^ 2 := by
    rw [pathJump_mulPath, pathJump_vervaatD_rotation, mul_pow]
  have hsum : Summable ((fun t : unitInterval => pathJump f t ^ 2) ∘ e) :=
    (e.summable_iff (f := fun t => pathJump f t ^ 2)).mpr hf
  refine ⟨(hsum.mul_left _).congr (fun t => (he t).symm), ?_⟩
  unfold jumpSquareSum
  rw [tsum_congr he, tsum_mul_left]
  exact congrArg (fun x : ℝ => a ^ 2 * x) (e.tsum_eq (fun t => pathJump f t ^ 2))

open scoped Classical in
private noncomputable def enumeratedSquare (f : D 1 ℝ) (n : ℕ) : ℝ≥0∞ :=
  if ∀ k < n, unitJumpTimeCover k f ≠ unitJumpTimeCover n f then
    ENNReal.ofReal (pathJump f (unitJumpTimeCover n f) ^ 2)
  else 0

private theorem measurable_enumeratedSquare (n : ℕ) :
    Measurable (fun f => enumeratedSquare f n) := by
  classical
  have hm : MeasurableSet {f : D 1 ℝ | ∀ k < n, unitJumpTimeCover k f ≠ unitJumpTimeCover n f} := by
    have he : {f : D 1 ℝ | ∀ k < n, unitJumpTimeCover k f ≠ unitJumpTimeCover n f} =
        ⋂ k : Fin n, {f | unitJumpTimeCover k f ≠ unitJumpTimeCover n f} := by
      ext f
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h k => h k k.isLt, fun h k hk => h ⟨k, hk⟩⟩
    rw [he]
    exact MeasurableSet.iInter fun k =>
      (measurableSet_eq_fun (unitJumpTimeCover_spec.1 k) (unitJumpTimeCover_spec.1 n)).compl
  have hj : Measurable (fun f => pathJump f (unitJumpTimeCover n f)) :=
    (BGW.Skorokhod.measurable_eval₂.sub measurable_unitLeftLim).comp
      (measurable_id.prodMk (unitJumpTimeCover_spec.1 n))
  exact Measurable.ite hm (ENNReal.measurable_ofReal.comp (hj.pow_const 2)) measurable_const

private theorem tsum_enumeratedSquare (f : D 1 ℝ) :
    ∑' n : ℕ, enumeratedSquare f n = ∑' t : unitInterval, ENNReal.ofReal (pathJump f t ^ 2) := by
  classical
  let i : Function.support (enumeratedSquare f) → unitInterval :=
    fun n => unitJumpTimeCover n.1 f
  have hfirst (n : Function.support (enumeratedSquare f)) :
      ∀ k < n.1, unitJumpTimeCover k f ≠ unitJumpTimeCover n.1 f := by
    by_contra h
    exact n.2 (by simp [enumeratedSquare, h])
  have hi : Function.Injective i := by
    intro m n e
    apply Subtype.ext
    rcases lt_trichotomy m.1 n.1 with h | h | h
    · exact (hfirst n m.1 h e).elim
    · exact h
    · exact (hfirst m n.1 h e.symm).elim
  symm
  apply tsum_eq_tsum_of_ne_zero_bij i hi
  · intro t ht
    have he : f t ≠ Function.leftLim f t := by
      intro he
      simp [pathJump, he] at ht
    let hex := unitJumpTimeCover_spec.2 f t he
    let n := Nat.find hex
    have hn : unitJumpTimeCover n f = t := Nat.find_spec hex
    have hp : ∀ k < n, unitJumpTimeCover k f ≠ unitJumpTimeCover n f :=
      fun k hk e => Nat.find_min hex hk (e.trans hn)
    refine ⟨⟨n, ?_⟩, hn⟩
    change enumeratedSquare f n ≠ 0
    rw [enumeratedSquare, ite_eq_left hp, hn]
    exact ht
  · intro n
    change ENNReal.ofReal (pathJump f (unitJumpTimeCover n.1 f) ^ 2) = enumeratedSquare f n.1
    rw [enumeratedSquare, ite_eq_left (hfirst n)]

private theorem measurableSet_summable_squaredJumps :
    MeasurableSet {f : D 1 ℝ | Summable (fun t : unitInterval => pathJump f t ^ 2)} := by
  have h (f : D 1 ℝ) : Summable (fun t : unitInterval => pathJump f t ^ 2) ↔
      (∑' n, enumeratedSquare f n) ≠ ∞ := by
    rw [tsum_enumeratedSquare]
    have he (t : unitInterval) : ENNReal.ofReal (pathJump f t ^ 2) =
        (Real.toNNReal (pathJump f t ^ 2) : ℝ≥0∞) := (ENNReal.ofNNReal_toNNReal _).symm
    simp only [he]
    rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    simp only [Real.coe_toNNReal _ (sq_nonneg _)]
  exact (Measurable.tsum measurable_enumeratedSquare) (measurableSet_singleton ∞).compl |>.congr
    (by ext f; exact (h f).symm)

theorem scaled_vervaat_squaredJumps_law {Q : ProbabilityMeasure (D 1 ℝ)} (a : ℝ)
    (hQ : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), Summable (fun t : unitInterval => pathJump f t ^ 2)) :
    let E := Q.map (fun f => mulPath a (vervaatD f))
    (∀ᵐ f : D 1 ℝ ∂(E : Measure (D 1 ℝ)), Summable (fun t : unitInterval => pathJump f t ^ 2)) ∧
    E.map jumpSquareSum = (Q.map jumpSquareSum).map (fun x => a ^ 2 * x) := by
  intro E
  have hm : Measurable (fun f => mulPath a (vervaatD f)) :=
    (BGW.Probability.BridgeConvergence.measurable_mulPath a).comp measurable_vervaatD
  constructor
  · change ∀ᵐ f ∂Measure.map (fun f => mulPath a (vervaatD f)) (Q : Measure (D 1 ℝ)), _
    rw [ae_map_iff hm.aemeasurable measurableSet_summable_squaredJumps]
    exact hQ.mono (fun f hf => (jumpSquareSum_scaled_vervaat a f hf).1)
  · apply ProbabilityMeasure.toMeasure_injective
    change Measure.map jumpSquareSum (Measure.map (fun f => mulPath a (vervaatD f)) ↑Q) =
      Measure.map (fun x => a ^ 2 * x) (Measure.map jumpSquareSum (Q : Measure (D 1 ℝ)))
    rw [Measure.map_map measurable_jumpSquareSum hm,
      Measure.map_map (by fun_prop) measurable_jumpSquareSum]
    exact Measure.map_congr (hQ.mono fun f hf => (jumpSquareSum_scaled_vervaat a f hf).2)

end BiconditionedTreesMaps.LukaBoundary
