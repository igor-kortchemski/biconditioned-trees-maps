module

public import BiconditionedTreesMaps.Proofs.LukaBulkGaussian
public import BiconditionedTreesMaps.Proofs.LukaSmallPathLimit

/-! Continuity of the separated shuffle with general bulk coefficients. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability BGW.Probability.BridgeConvergence
open Filter
open scoped Topology

namespace BiconditionedTreesMaps.LukaBulk

open LukaSmall

/-- Uniform convergence of the mask path gives uniform convergence of its random clock. -/
theorem tendstoUniformly_maskClock_sub {m K : ℕ → ℕ}
    (l : ∀ n, BinaryBridge (m n) (K n)) (L : ℕ → ℝ)
    (hmK : ∀ᶠ n in atTop, K n < m n) (hL : ∀ n, L n ≠ 0)
    (hscale : Tendsto (fun n => L n / (m n - K n : ℕ)) atTop (𝓝 0))
    (hinv : Tendsto (fun n => ((m n - K n : ℕ) : ℝ)⁻¹) atTop (𝓝 0))
    {g : C(unitInterval, ℝ)}
    (hl : Tendsto (fun n => movingWalkPath (K n) (L n) (m n)
      (extendIncrements (l n).1.val)) atTop (𝓝 (ofContinuous g))) :
    TendstoUniformly (fun n t => (maskClock (l n) t : ℝ) - t) (fun _ => 0) atTop := by
  have hu := tendstoUniformly_of_tendsto_continuous hl
  have hsecond := tendstoUniformly_mul_continuous hu hscale
  simp only [zero_mul] at hsecond
  have hfirst : TendstoUniformly (fun n t =>
      (((maskGridIndex (m n) t).val : ℝ) - (m n : ℝ) * (t : ℝ)) / (m n - K n : ℕ))
      (fun _ => 0) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hinv ε hε] with n hn t
    rw [Real.dist_eq, sub_zero] at hn
    rw [Real.dist_eq, zero_sub, abs_neg]
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m n - K n : ℕ))]
    have hg := Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg (m n)) t.2.1)
    have hi : |(((maskGridIndex (m n) t).val : ℝ) - (m n : ℝ) * (t : ℝ))| ≤ 1 := hg
    exact (div_le_div_of_nonneg_right hi (by positivity)).trans_lt (by simpa [one_div] using hn)
  have hsum := hfirst.sub hsecond
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hsum ε hε, hmK] with n he hn t
  let j := maskGridIndex (m n) t
  let q := maskClock (l n) t
  have hN : (0 : ℝ) < (m n - K n : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  have hq : (q : ℝ) * (m n - K n : ℕ) = j.val - (WeightedBridge.position (l n).1 j : ℝ) := by
    dsimp only [q, maskClock, j]
    rw [div_mul_cancel₀ _ hN.ne', Nat.cast_sub (position_le_val (l n) j)]
  have hp := movingWalkPath_bridge_apply (l n).1 (L n) t j rfl
  have heq : (q : ℝ) - t =
      ((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) / (m n - K n : ℕ) -
        L n / (m n - K n : ℕ) * movingWalkPath (K n) (L n) (m n)
          (extendIncrements (l n).1.val) t := by
    dsimp only [j]
    rw [hp]
    have hNnat : ((m n - K n : ℕ) : ℝ) = (m n : ℝ) - K n := Nat.cast_sub hn.le
    field_simp [hN.ne', hL n]
    rw [hNnat] at hq ⊢
    linear_combination hq
  rw [Real.dist_eq, heq]
  simpa only [Pi.sub_apply, sub_zero, Real.dist_eq] using he t

/-- Composition with a uniformly convergent random clock preserves continuous limits. -/
theorem tendstoUniformly_maskClock_comp_of_clock {m K : ℕ → ℕ}
    (l : ∀ n, BinaryBridge (m n) (K n))
    (hclock : TendstoUniformly (fun n t => (maskClock (l n) t : ℝ) - t) (fun _ => 0) atTop)
    {u : ℕ → D 1 ℝ} {f : C(unitInterval, ℝ)} (hu : Tendsto u atTop (𝓝 (ofContinuous f))) :
    TendstoUniformly (fun n t => u n (maskClock (l n) t)) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hf : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformly_iff.mp hclock δ hδ,
    Metric.tendstoUniformly_iff.mp (tendstoUniformly_of_tendsto_continuous hu) _ (half_pos hε)]
    with n hnc hnu t
  have hdist : dist (maskClock (l n) t) t < δ := by
    have hh := hnc t
    rw [Real.dist_eq, zero_sub, abs_neg] at hh
    exact hh
  have hfirst := hfδ ((dist_comm t (maskClock (l n) t)).trans_lt hdist)
  have hsecond := hnu (maskClock (l n) t)
  exact (dist_triangle _ (f (maskClock (l n) t)) _).trans_lt (by linarith)

/-- The exact separated-path identity passes to a general linear combination of bridges. -/
theorem tendsto_stepPath_separated_bulk {m K : ℕ → ℕ} (hK : ∀ n, 1 ≤ K n)
    (hmK : ∀ᶠ n in atTop, K n < m n)
    (s : ∀ n, WeightedBridge.Bridge (m n - K n) (K n - 1))
    (l : ∀ n, BinaryBridge (m n) (K n)) (B S L : ℕ → ℝ) (a d : ℝ)
    (hS : ∀ n, S n ≠ 0) (hL : ∀ n, L n ≠ 0)
    (hclock : TendstoUniformly (fun n t => (maskClock (l n) t : ℝ) - t) (fun _ => 0) atTop)
    (herror : Tendsto (fun n => ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n|) atTop (𝓝 0))
    (hA : Tendsto (fun n => S n / B n) atTop (𝓝 a))
    (hD : Tendsto (fun n => L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) atTop (𝓝 d))
    {f g : C(unitInterval, ℝ)}
    (hs : Tendsto (fun n => movingWalkPath (K n - 1) (S n) (m n - K n)
      (extendIncrements (s n).val)) atTop (𝓝 (ofContinuous f)))
    (hl : Tendsto (fun n => movingWalkPath (K n) (L n) (m n)
      (extendIncrements (l n).1.val)) atTop (𝓝 (ofContinuous g))) :
    Tendsto (fun n => stepPath (separatedLukaWord (s n) (l n).1) (B n)) atTop
      (𝓝 (bridgeDifference a d (ofContinuous f, ofContinuous g))) := by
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
  have hu := (tendstoUniformly_mul_continuous (tendstoUniformly_maskClock_comp_of_clock l hclock hs)
    hA).sub (tendstoUniformly_mul_continuous (tendstoUniformly_of_tendsto_continuous hl) hD)
    |>.add hR
  apply tendsto_of_tendstoUniformly_path
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hmK, Metric.tendstoUniformly_iff.mp hu ε hε] with n hn he t
  rw [stepPath_separatedLukaWord (hK n) hn _ _ _ _ _ (hS n) (hL n)]
  have hid : bridgeDifference a d (ofContinuous f, ofContinuous g) t = a * f t - d * g t + 0 := by
    change a * f t - d * g t = _
    ring
  rw [hid]
  exact he t

end BiconditionedTreesMaps.LukaBulk
