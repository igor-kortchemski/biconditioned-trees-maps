module

public import BiconditionedTreesMaps.Proofs.LukaSmallTimeChange
public import BiconditionedTreesMaps.Proofs.LukaSmallGaussian
import BGW.Skorokhod.Continuous

/-! Continuity of the separated shuffle at continuous limiting paths. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability BGW.Probability.BridgeConvergence
open Filter
open scoped Topology

namespace BiconditionedTreesMaps.LukaSmall

theorem tendstoUniformly_of_tendsto_continuous {u : ℕ → D 1 ℝ} {f : C(unitInterval, ℝ)}
    (h : Tendsto u atTop (𝓝 (ofContinuous f))) :
    TendstoUniformly (fun n t => u n t) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_iSup_dist_of_tendsto_ofContinuous h) ε hε]
    with n hn t
  rw [Real.dist_eq, sub_zero] at hn
  calc
    _ ≤ ⨆ t, dist (u n t) (f t) := by
      rw [dist_comm]
      exact le_ciSup (bddAbove_range_dist (u n) (ofContinuous f) (OrderIso.refl _)) t
    _ < ε := (le_abs_self _).trans_lt hn

theorem tendsto_of_tendstoUniformly_path {u : ℕ → D 1 ℝ} {f : D 1 ℝ}
    (h : TendstoUniformly (fun n t => u n t) f atTop) : Tendsto u atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε / 2) (half_pos hε)] with n hn
  exact (dist_le_iSup_dist _ _).trans_lt ((ciSup_le fun t =>
    (dist_comm _ _).trans_le (hn t).le).trans_lt (half_lt_self hε))

theorem tendstoUniformly_mul_continuous {u : ℕ → unitInterval → ℝ} {f : C(unitInterval, ℝ)}
    {a : ℕ → ℝ} {A : ℝ} (hu : TendstoUniformly u f atTop) (ha : Tendsto a atTop (𝓝 A)) :
    TendstoUniformly (fun n t => a n * u n t) (fun t => A * f t) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let M := max (|A| + 1) (‖f‖ + 1)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hδ : 0 < ε / (3 * M) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hu _ hδ,
    Metric.tendsto_nhds.mp ha _ hδ, Metric.tendsto_nhds.mp ha 1 zero_lt_one] with n hn hna hnb t
  have haB : |a n| ≤ M := by
    have hh : |a n - A| < 1 := by simpa [Real.dist_eq] using hnb
    have ht := abs_add_le (a n - A) A
    rw [sub_add_cancel] at ht
    exact (by linarith : |a n| ≤ |A| + 1) |>.trans (le_max_left _ _)
  have hfB : |f t| ≤ M := by
    simpa only [Real.norm_eq_abs] using (f.norm_coe_le_norm t).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right (|A| + 1) (‖f‖ + 1)))
  have ht : |u n t - f t| < ε / (3 * M) := by simpa [Real.dist_eq, abs_sub_comm] using hn t
  have ha' : |a n - A| < ε / (3 * M) := by simpa [Real.dist_eq] using hna
  rw [dist_comm, Real.dist_eq, show a n * u n t - A * f t =
    a n * (u n t - f t) + (a n - A) * f t by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul haB ht.le (abs_nonneg _) hM.le
  have h2 := mul_le_mul ha'.le hfB (abs_nonneg _) hδ.le
  have hδM : ε / (3 * M) * M = ε / 3 := by field_simp
  rw [mul_comm M, hδM] at h1
  rw [hδM] at h2
  linarith

theorem tendstoUniformly_maskClock_comp {m K : ℕ → ℕ} (l : ∀ n, BinaryBridge (m n) (K n))
    (hmK : ∀ᶠ n in atTop, K n < m n)
    (hclock : Tendsto (fun n => ((K n : ℝ) + 1) / (m n - K n : ℕ)) atTop (𝓝 0))
    {u : ℕ → D 1 ℝ} {f : C(unitInterval, ℝ)} (hu : Tendsto u atTop (𝓝 (ofContinuous f))) :
    TendstoUniformly (fun n t => u n (maskClock (l n) t)) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hf : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  filter_upwards [hmK, Metric.tendsto_nhds.mp hclock δ hδ,
    Metric.tendstoUniformly_iff.mp (tendstoUniformly_of_tendsto_continuous hu) _ (half_pos hε)]
    with n hn hnc hnu t
  rw [Real.dist_eq, sub_zero] at hnc
  have hdist : dist (maskClock (l n) t) t < δ :=
    (maskClock_dist_le hn _ _).trans_lt ((le_abs_self _).trans_lt hnc)
  have hfirst := hfδ ((dist_comm t (maskClock (l n) t)).trans_lt hdist)
  have hsecond := hnu (maskClock (l n) t)
  exact (dist_triangle _ (f (maskClock (l n) t)) _).trans_lt (by linarith)

theorem tendsto_stepPath_separated {m K : ℕ → ℕ} (hK : ∀ n, 1 ≤ K n)
    (hmK : ∀ᶠ n in atTop, K n < m n)
    (s : ∀ n, WeightedBridge.Bridge (m n - K n) (K n - 1))
    (l : ∀ n, BinaryBridge (m n) (K n)) (B S L : ℕ → ℝ)
    (hS : ∀ n, S n ≠ 0) (hL : ∀ n, L n ≠ 0)
    (hclock : Tendsto (fun n => ((K n : ℝ) + 1) / (m n - K n : ℕ)) atTop (𝓝 0))
    (herror : Tendsto (fun n => ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n|) atTop (𝓝 0))
    (hA : Tendsto (fun n => S n / B n) atTop (𝓝 (Real.sqrt 2)⁻¹))
    (hD : Tendsto (fun n => L n / B n * ((m n : ℝ) / (m n - K n : ℕ)))
      atTop (𝓝 (Real.sqrt 2)⁻¹))
    {f g : C(unitInterval, ℝ)}
    (hs : Tendsto (fun n => movingWalkPath (K n - 1) (S n) (m n - K n)
      (extendIncrements (s n).val)) atTop (𝓝 (ofContinuous f)))
    (hl : Tendsto (fun n => movingWalkPath (K n) (L n) (m n)
      (extendIncrements (l n).1.val)) atTop (𝓝 (ofContinuous g))) :
    Tendsto (fun n => stepPath (separatedLukaWord (s n) (l n).1) (B n)) atTop
      (𝓝 (normalizedBridgeDifference (ofContinuous f, ofContinuous g))) := by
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
  have hu := (tendstoUniformly_mul_continuous (tendstoUniformly_maskClock_comp l hmK hclock hs)
    hA).sub (tendstoUniformly_mul_continuous (tendstoUniformly_of_tendsto_continuous hl) hD)
    |>.add hR
  apply tendsto_of_tendstoUniformly_path
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hmK, Metric.tendstoUniformly_iff.mp hu ε hε] with n hn he t
  rw [stepPath_separatedLukaWord (hK n) hn _ _ _ _ _ (hS n) (hL n)]
  have hid : normalizedBridgeDifference (ofContinuous f, ofContinuous g) t =
      (Real.sqrt 2)⁻¹ * f t - (Real.sqrt 2)⁻¹ * g t + 0 := by
    change (Real.sqrt 2)⁻¹ * (f t - g t) = _
    ring
  rw [hid]
  exact he t

end BiconditionedTreesMaps.LukaSmall
