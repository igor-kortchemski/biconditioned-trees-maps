module

public import BiconditionedTreesMaps.Proofs.LukaLargeRows
public import BiconditionedTreesMaps.Proofs.LukaLargeGaussian
public import BiconditionedTreesMaps.Proofs.LukaSmallCoupling
import BGW.Probability.SkorokhodRepresentationLift
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.PolishTightness

/-! Coupling and path decomposition for the large-endpoint separated shuffle. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.ContinuumTrees BGW.Probability BGW.Probability.BridgeConvergence
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace BiconditionedTreesMaps

namespace LukaLarge

open LukaSmall

private lemma card_fin_lt {n : ℕ} (k : Fin (n + 1)) :
    (Finset.univ.filter (fun i : Fin n => i.val < k.val)).card = k.val := by
  have h := Finset.card_bij (s := Finset.univ.filter (fun i : Fin n => i.val < k.val))
    (t := (Finset.univ : Finset (Fin k.val)))
    (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k.val))
    (by intro i hi; simp)
    (by intro a ha b hb hab; exact Fin.ext (by simpa using congrArg Fin.val hab))
    (by
      intro b hb
      refine ⟨⟨b.val, by omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · exact Fin.ext rfl)
  simpa using h

private lemma sum_one_sub_eq_card_sub {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, f a ≤ 1) :
    (∑ a ∈ s, (1 - f a)) = s.card - ∑ a ∈ s, f a := by
  have hsum : (∑ a ∈ s, (1 - f a)) + ∑ a ∈ s, f a = s.card := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ a ∈ s, (1 - f a) + f a = 1 := fun a ha => Nat.sub_add_cancel (hf a ha)
    rw [Finset.sum_congr rfl h1]
    simp
  omega

lemma position_complementToK {m K : ℕ} (hKm : K ≤ m) (l' : BinaryBridge m (m - K))
    (j : Fin (m + 1)) :
    WeightedBridge.position (complementToK hKm l').1 j =
      j.val - WeightedBridge.position l'.1 j := by
  unfold WeightedBridge.position
  change (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (1 - l'.1.val i)) =
    j.val - ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), l'.1.val i
  rw [sum_one_sub_eq_card_sub _ _ (fun i _ => l'.2 i), card_fin_lt j]

lemma maskClock_complementToK {m K : ℕ} (hKm : K ≤ m) (l' : BinaryBridge m (m - K))
    (t : unitInterval) :
    ((maskClock (complementToK hKm l') t : unitInterval) : ℝ) =
      (WeightedBridge.position l'.1 (maskGridIndex m t) : ℝ) / ((m - K : ℕ) : ℝ) := by
  unfold maskClock
  have hpos : (maskGridIndex m t).val -
      WeightedBridge.position (complementToK hKm l').1 (maskGridIndex m t) =
      WeightedBridge.position l'.1 (maskGridIndex m t) := by
    rw [position_complementToK hKm l']
    have hle := position_le_val l' (maskGridIndex m t)
    omega
  simp only [hpos]

theorem tendstoUniformly_comp_of_clock {u : ℕ → D 1 ℝ} {f : C(unitInterval, ℝ)}
    {q : ℕ → unitInterval → unitInterval}
    (hu : TendstoUniformly (fun n t => u n t) f atTop)
    (hq : TendstoUniformly (fun n t => (q n t : ℝ)) (fun t => (t : ℝ)) atTop) :
    TendstoUniformly (fun n t => u n (q n t)) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hf : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε / 2) (half_pos hε),
    Metric.tendstoUniformly_iff.mp hq δ hδ] with n hnu hnq t
  have h1 : dist (f (q n t)) (u n (q n t)) < ε / 2 := hnu (q n t)
  have h2 : dist (f (q n t)) (f t) < ε / 2 := hfδ (by
    have hdist : dist (q n t) t < δ := by
      simpa [Subtype.dist_eq, dist_comm] using hnq t
    exact hdist)
  calc
    dist (f t) (u n (q n t))
      ≤ dist (f t) (f (q n t)) + dist (f (q n t)) (u n (q n t)) := dist_triangle _ _ _
    _ = dist (f (q n t)) (f t) + dist (f (q n t)) (u n (q n t)) := by rw [dist_comm (f t)]
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := by ring

theorem movingWalkPath_complementToK {m K : ℕ} (hKm : K ≤ m) (l' : BinaryBridge m (m - K))
    (L : ℝ) (t : unitInterval) :
    movingWalkPath K L m (extendIncrements (complementToK hKm l').1.val) t =
      - movingWalkPath (m - K) L m (extendIncrements l'.1.val) t +
        (((maskGridIndex m t).val : ℝ) - (m : ℝ) * (t : ℝ)) / L := by
  let j := maskGridIndex m t
  have hj : j.val = ⌊(m : ℝ) * (t : ℝ)⌋₊ := rfl
  rw [movingWalkPath_bridge_apply (complementToK hKm l').1 L t j hj,
      movingWalkPath_bridge_apply l'.1 L t j hj]
  have hpos := position_complementToK hKm l' j
  have hle := position_le_val l' j
  have hK' : (K : ℝ) = (m : ℝ) - ((m - K : ℕ) : ℝ) := by
    rw [Nat.cast_sub hKm]
    ring
  rw [hpos, Nat.cast_sub hle, hK']
  ring

theorem tendstoUniformly_maskClock_complement {m K : ℕ → ℕ}
    (hKle : ∀ n, K n ≤ m n) (hmK : ∀ᶠ n in atTop, K n < m n)
    (hm : Tendsto (fun n => (m n : ℝ)) atTop atTop)
    (L : ℕ → ℝ) (hL : ∀ n, L n ≠ 0)
    (hLdiv : Tendsto (fun n => |L n| / ((m n - K n : ℕ) : ℝ)) atTop (𝓝 0))
    (l' : ∀ n, BinaryBridge (m n) (m n - K n))
    {g : C(unitInterval, ℝ)}
    (hg : Tendsto (fun n => movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val))
      atTop (𝓝 (ofContinuous g))) :
    TendstoUniformly (fun n t => ((maskClock (complementToK (hKle n) (l' n)) t : unitInterval) : ℝ))
      (fun t => (t : ℝ)) atTop := by
  have hg_u := tendstoUniformly_of_tendsto_continuous hg
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hC : (0 : ℝ) < ‖g‖ + 1 := by positivity
  have hεC : 0 < ε / (2 * (‖g‖ + 1)) := by positivity
  have h1 : ∀ᶠ n in atTop, ∀ t, dist (g t) (movingWalkPath (m n - K n) (L n) (m n)
      (extendIncrements (l' n).1.val) t) < 1 :=
    Metric.tendstoUniformly_iff.mp hg_u 1 zero_lt_one
  have h2 : ∀ᶠ n in atTop, 1 / (m n : ℝ) < ε / 2 := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (m n : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hm)
    exact hinv.eventually (Iio_mem_nhds (by linarith))
  have h3 : ∀ᶠ n in atTop, |L n| / ((m n - K n : ℕ) : ℝ) < ε / (2 * (‖g‖ + 1)) :=
    hLdiv.eventually (Iio_mem_nhds hεC)
  have hm_pos : ∀ᶠ n in atTop, 0 < m n := by
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    exact_mod_cast hn
  filter_upwards [h1, h2, h3, hmK, hm_pos] with n hn1 hn2 hn3 hnK hmpos t
  let D : ℕ := m n - K n
  have hDpos' : 0 < D := by omega
  have hmpos' : 0 < (m n : ℝ) := by exact_mod_cast hmpos
  let j := maskGridIndex (m n) t
  let q : unitInterval := ⟨(j.val : ℝ) / (m n : ℝ), ⟨by positivity,
    (div_le_one hmpos').2 (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩⟩
  have hqfloor : j.val = ⌊(m n : ℝ) * (q : ℝ)⌋₊ := by
    change j.val = ⌊(m n : ℝ) * ((j.val : ℝ) / (m n : ℝ))⌋₊
    rw [mul_div_cancel₀ _ hmpos'.ne', Nat.floor_natCast]
  have hgq : movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q =
      ((WeightedBridge.position (l' n).1 j : ℝ) - (D : ℝ) * (q : ℝ)) / L n := by
    simpa [D] using movingWalkPath_bridge_apply (l' n).1 (L n) q j hqfloor
  have hposj : ((maskClock (complementToK (hKle n) (l' n)) t : unitInterval) : ℝ) =
      (WeightedBridge.position (l' n).1 j : ℝ) / (D : ℝ) := by
    simpa [D, j] using maskClock_complementToK (hKle n) (l' n) t
  have hLne : L n ≠ 0 := hL n
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hqeq : (WeightedBridge.position (l' n).1 j : ℝ) / (D : ℝ) =
      (q : ℝ) + (L n / (D : ℝ)) *
        (movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q) := by
    rw [hgq]
    field_simp [hDne, hLne]
    ring
  have hg_bound : |movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q| ≤ ‖g‖ + 1 := by
    have hclose : |movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q - g q| < 1 := by
      have h := hn1 q
      rw [Real.dist_eq, abs_sub_comm] at h
      simpa [D, j] using h
    have hgq_bound : |g q| ≤ ‖g‖ := by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm q
    calc
      |movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q|
        = |(movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q - g q) + g q| := by ring_nf
      _ ≤ |movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q - g q| + |g q| :=
          abs_add_le _ _
      _ ≤ 1 + ‖g‖ := add_le_add hclose.le hgq_bound
      _ = ‖g‖ + 1 := by ring
  rw [dist_comm]
  calc
    dist (↑(maskClock (complementToK (hKle n) (l' n)) t) : ℝ) ↑t
      = |(WeightedBridge.position (l' n).1 j : ℝ) / (D : ℝ) - (t : ℝ)| := by
          rw [Real.dist_eq, hposj]
    _ = |((q : ℝ) - (t : ℝ)) + (L n / (D : ℝ)) *
          (movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q)| := by
          rw [hqeq]; ring_nf
    _ ≤ |(q : ℝ) - (t : ℝ)| + |L n / (D : ℝ)| *
          |movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q| := by
          calc
            |((q : ℝ) - (t : ℝ)) + (L n / (D : ℝ)) *
                movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q|
              ≤ |(q : ℝ) - (t : ℝ)| + |(L n / (D : ℝ)) *
                  movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q| :=
                abs_add_le _ _
            _ = |(q : ℝ) - (t : ℝ)| + |L n / (D : ℝ)| *
                  |movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q| := by
                rw [abs_mul]
    _ ≤ 1 / (m n : ℝ) + (|L n| / (D : ℝ)) * (‖g‖ + 1) := by
          have hfirst : |(q : ℝ) - (t : ℝ)| ≤ 1 / (m n : ℝ) := by
            have hqdef : (q : ℝ) = (j.val : ℝ) / (m n : ℝ) := rfl
            rw [hqdef]
            have hfloor : |(j.val : ℝ) - (m n : ℝ) * (t : ℝ)| ≤ 1 :=
              Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
            have heq : (j.val : ℝ) / (m n : ℝ) - (t : ℝ) =
                ((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) / (m n : ℝ) := by
              field_simp [hmpos'.ne']
            rw [heq, abs_div, abs_of_pos hmpos']
            exact div_le_div_of_nonneg_right hfloor hmpos'.le
          have hsecond : |L n / (D : ℝ)| *
              |movingWalkPath D (L n) (m n) (extendIncrements (l' n).1.val) q| ≤
              (|L n| / (D : ℝ)) * (‖g‖ + 1) := by
            have h_LD : |L n / (D : ℝ)| = |L n| / (D : ℝ) := by
              rw [abs_div, abs_of_pos (show (0 : ℝ) < D by exact_mod_cast hDpos')]
            rw [h_LD]
            exact mul_le_mul_of_nonneg_left hg_bound (by positivity)
          exact add_le_add hfirst hsecond
    _ < ε / 2 + (ε / (2 * (‖g‖ + 1))) * (‖g‖ + 1) := by
          apply add_lt_add hn2
          exact mul_lt_mul_of_pos_right hn3 hC
    _ = ε := by field_simp; ring


theorem tendsto_stepPath_separated_add {m K : ℕ → ℕ}
    (hK : ∀ n, 1 ≤ K n) (hKle : ∀ n, K n ≤ m n)
    (hmK : ∀ᶠ n in atTop, K n < m n)
    (s : ∀ n, WeightedBridge.Bridge (m n - K n) (K n - 1))
    (l' : ∀ n, BinaryBridge (m n) (m n - K n))
    (B S L : ℕ → ℝ) (hB : ∀ n, B n ≠ 0) (hS : ∀ n, S n ≠ 0) (hL : ∀ n, L n ≠ 0)
    (a b : ℝ)
    (hmtop : Tendsto (fun n => (m n : ℝ)) atTop atTop)
    (hLdiv : Tendsto (fun n => |L n| / ((m n - K n : ℕ) : ℝ)) atTop (𝓝 0))
    (hR : Tendsto (fun n => ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n|) atTop (𝓝 0))
    (hR2 : Tendsto (fun n => (m n : ℝ) / (|B n| * (m n - K n : ℕ))) atTop (𝓝 0))
    (hA : Tendsto (fun n => S n / B n) atTop (𝓝 a))
    (hDcoeff : Tendsto (fun n => L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) atTop (𝓝 b))
    {f g : C(unitInterval, ℝ)}
    (hs : Tendsto (fun n => movingWalkPath (K n - 1) (S n) (m n - K n)
      (extendIncrements (s n).val)) atTop (𝓝 (ofContinuous f)))
    (hg : Tendsto (fun n => movingWalkPath (m n - K n) (L n) (m n)
      (extendIncrements (l' n).1.val)) atTop (𝓝 (ofContinuous g))) :
    Tendsto (fun n => stepPath (separatedLukaWord (s n) (complementToK (hKle n) (l' n)).1) (B n))
      atTop (𝓝 (bridgeCombination a b (ofContinuous f, ofContinuous g))) := by
  have hclock := tendstoUniformly_maskClock_complement hKle hmK hmtop L hL hLdiv l' hg
  have hfq := tendstoUniformly_comp_of_clock (tendstoUniformly_of_tendsto_continuous hs) hclock
  have ht1 := tendstoUniformly_mul_continuous hfq hA
  have hg_u := tendstoUniformly_of_tendsto_continuous hg
  have ht2 := tendstoUniformly_mul_continuous hg_u hDcoeff
  have ht12 : TendstoUniformly
      (fun n t => (S n / B n) * (movingWalkPath (K n - 1) (S n) (m n - K n)
          (extendIncrements (s n).val) (maskClock (complementToK (hKle n) (l' n)) t)) +
        (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
          (movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t))
      (fun t => a * f t + b * g t) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp ht1 (ε / 2) (half_pos hε),
      Metric.tendstoUniformly_iff.mp ht2 (ε / 2) (half_pos hε)] with n h1 h2 t
    calc
      dist (a * f t + b * g t)
          ((S n / B n) * (movingWalkPath (K n - 1) (S n) (m n - K n)
              (extendIncrements (s n).val) (maskClock (complementToK (hKle n) (l' n)) t)) +
            (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
              (movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t))
        ≤ dist (a * f t) ((S n / B n) * (movingWalkPath (K n - 1) (S n) (m n - K n)
              (extendIncrements (s n).val) (maskClock (complementToK (hKle n) (l' n)) t))) +
          dist (b * g t) ((L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
              (movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t)) :=
          dist_add_add_le _ _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h1 t) (h2 t)
      _ = ε := by ring
  have herr : Tendsto (fun n => ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n| +
      (m n : ℝ) / (|B n| * (m n - K n : ℕ))) atTop (𝓝 0) := by
    simpa using hR.add hR2
  apply tendsto_of_tendstoUniformly_path
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hmK, Metric.tendstoUniformly_iff.mp ht12 (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.1 herr (ε / 2) (half_pos hε))] with n hnK hn12 herrn t
  have herr_bound : ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n| +
      (m n : ℝ) / (|B n| * (m n - K n : ℕ)) < ε / 2 := by
    have hDpos : 0 < (m n - K n : ℕ) := by omega
    have hnonneg : 0 ≤ ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n| +
        (m n : ℝ) / (|B n| * (m n - K n : ℕ)) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at herrn
    exact herrn
  let D := m n - K n
  let l := complementToK (hKle n) (l' n)
  let j := maskGridIndex (m n) t
  let q := maskClock l t
  have hDpos : 0 < D := by omega
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hBpos : (0 : ℝ) < |B n| := abs_pos.mpr (hB n)
  let R : ℝ := (((K n : ℝ) / (D : ℝ)) * ((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) - (q : ℝ)) / B n
  let E : ℝ := R - (L n / B n * ((m n : ℝ) / (D : ℝ))) *
      ((((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) / L n))
  have hdecomp : stepPath (separatedLukaWord (s n) l.1) (B n) t =
      ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
          (extendIncrements (s n).val) q +
        (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
          movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t) + E := by
    have hstep := stepPath_separatedLukaWord (hK n) hnK (s n) l (B n) (S n) (L n) (hS n) (hL n) t
    dsimp only at hstep
    rw [hstep, movingWalkPath_complementToK (hKle n) (l' n) (L n) t]
    dsimp only [E, R, D, l, j, q]
    ring
  have hE_bound : |E| ≤ ((K n : ℝ) / (D : ℝ) + 1) / |B n| +
      (m n : ℝ) / (|B n| * (D : ℝ)) := by
    have hfloor : |(j.val : ℝ) - (m n : ℝ) * (t : ℝ)| ≤ 1 :=
      Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
    have hq0 : 0 ≤ (q : ℝ) := q.2.1
    have hq1 : (q : ℝ) ≤ 1 := q.2.2
    have hDposR' : (0 : ℝ) < (D : ℝ) := hDposR
    have hKnonneg : 0 ≤ (K n : ℝ) / (D : ℝ) := by positivity
    have hterm1 : |R| ≤ ((K n : ℝ) / (D : ℝ) + 1) / |B n| := by
      dsimp only [R]
      rw [abs_div]
      apply div_le_div_of_nonneg_right _ hBpos.le
      calc
        |((K n : ℝ) / (D : ℝ)) * ((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) - (q : ℝ)|
          ≤ |((K n : ℝ) / (D : ℝ)) * ((j.val : ℝ) - (m n : ℝ) * (t : ℝ))| + |(q : ℝ)| :=
            abs_sub _ _
        _ = ((K n : ℝ) / (D : ℝ)) * |(j.val : ℝ) - (m n : ℝ) * (t : ℝ)| + |(q : ℝ)| := by
            rw [abs_mul, abs_of_nonneg hKnonneg]
        _ ≤ ((K n : ℝ) / (D : ℝ)) * 1 + 1 := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hfloor hKnonneg
            · rw [abs_of_nonneg hq0]; exact hq1
        _ = (K n : ℝ) / (D : ℝ) + 1 := by ring
    have hterm2 : |(L n / B n * ((m n : ℝ) / (D : ℝ))) *
        ((((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) / L n))| ≤ (m n : ℝ) / (|B n| * (D : ℝ)) := by
      let x : ℝ := (j.val : ℝ) - (m n : ℝ) * (t : ℝ)
      have hx : |x| ≤ 1 := hfloor
      have hBne : B n ≠ 0 := hB n
      have hLne : L n ≠ 0 := hL n
      have hsimp : (L n / B n * ((m n : ℝ) / (D : ℝ))) * (x / L n) =
          ((m n : ℝ) / (D : ℝ)) * x / B n := by
        field_simp [hLne]
      rw [hsimp]
      calc
        |((m n : ℝ) / (D : ℝ)) * x / B n|
          = |((m n : ℝ) / (D : ℝ))| * |x| / |B n| := by rw [abs_div, abs_mul]
        _ = ((m n : ℝ) / (D : ℝ)) * |x| / |B n| := by
            rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hDposR.le)]
        _ ≤ ((m n : ℝ) / (D : ℝ)) * 1 / |B n| := by
            apply div_le_div_of_nonneg_right _ hBpos.le
            exact mul_le_mul_of_nonneg_left hx (div_nonneg (Nat.cast_nonneg _) hDposR.le)
        _ = (m n : ℝ) / (|B n| * (D : ℝ)) := by
            field_simp [hBpos.ne', hDposR.ne']
    calc
      |E| = |R - (L n / B n * ((m n : ℝ) / (D : ℝ))) *
          ((((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) / L n))| := rfl
      _ ≤ |R| + |(L n / B n * ((m n : ℝ) / (D : ℝ))) *
          ((((j.val : ℝ) - (m n : ℝ) * (t : ℝ)) / L n))| := abs_sub _ _
      _ ≤ (((K n : ℝ) / (D : ℝ) + 1) / |B n|) + (m n : ℝ) / (|B n| * (D : ℝ)) :=
          add_le_add hterm1 hterm2
  have hd : dist (a * f t + b * g t)
      ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
          (extendIncrements (s n).val) q +
        (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
          movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t + E) < ε := by
    calc
      dist (a * f t + b * g t)
          ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
              (extendIncrements (s n).val) q +
            (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
              movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t + E)
        ≤ dist (a * f t + b * g t)
            ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
                (extendIncrements (s n).val) q +
              (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
                movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t) +
          dist ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
                (extendIncrements (s n).val) q +
              (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
                movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t)
            ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
                (extendIncrements (s n).val) q +
              (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
                movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t + E) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          apply add_lt_add (hn12 t)
          have hde : dist ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
                (extendIncrements (s n).val) q +
              (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
                movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t)
              ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
                (extendIncrements (s n).val) q +
              (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
                movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t + E) = |E| := by
            rw [Real.dist_eq]
            have : ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
                (extendIncrements (s n).val) q +
              (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
                movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t) -
              ((S n / B n) * movingWalkPath (K n - 1) (S n) (m n - K n)
                (extendIncrements (s n).val) q +
              (L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) *
                movingWalkPath (m n - K n) (L n) (m n) (extendIncrements (l' n).1.val) t + E) = -E := by ring
            rw [this, abs_neg]
          rw [hde]
          exact lt_of_le_of_lt hE_bound herr_bound
      _ = ε := by ring
  rw [hdecomp]
  simpa [bridgeCombination, ofContinuous] using hd



theorem tendsto_separatedLukaLaw_large {m K : ℕ → ℕ}
    (hK : ∀ n, 1 ≤ K n) (hKle : ∀ n, K n ≤ m n)
    (hmK : ∀ᶠ n in atTop, K n < m n)
    (p : ∀ n, PMF (WeightedBridge.Bridge (m n - K n) (K n - 1)))
    (q : ∀ n, PMF (BinaryBridge (m n) (m n - K n)))
    (B S L : ℕ → ℝ) (hB : ∀ n, B n ≠ 0) (hS : ∀ n, S n ≠ 0) (hL : ∀ n, L n ≠ 0)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (hmtop : Tendsto (fun n => (m n : ℝ)) atTop atTop)
    (hLdiv : Tendsto (fun n => |L n| / ((m n - K n : ℕ) : ℝ)) atTop (𝓝 0))
    (hR : Tendsto (fun n => ((K n : ℝ) / (m n - K n : ℕ) + 1) / |B n|) atTop (𝓝 0))
    (hR2 : Tendsto (fun n => (m n : ℝ) / (|B n| * (m n - K n : ℕ))) atTop (𝓝 0))
    (hA : Tendsto (fun n => S n / B n) atTop (𝓝 a))
    (hDcoeff : Tendsto (fun n => L n / B n * ((m n : ℝ) / (m n - K n : ℕ))) atTop (𝓝 b))
    (hp : Tendsto (fun n => pmfProbability ((p n).map (fun s =>
      movingWalkPath (K n - 1) (S n) (m n - K n) (extendIncrements s.val))))
      atTop (𝓝 (BrownianD.bridgeD 1)))
    (hq : Tendsto (fun n => pmfProbability ((q n).map (fun l' =>
      movingWalkPath (m n - K n) (L n) (m n) (extendIncrements l'.1.val))))
      atTop (𝓝 (BrownianD.bridgeD 1))) :
    Tendsto (fun n => pmfProbability ((p n).bind (fun s => (q n).map (fun l' =>
      stepPath (separatedLukaWord s (complementToK (hKle n) l').1) (B n)))))
      atTop (𝓝 (BrownianD.bridgeD 1)) := by
  let A (n : ℕ) := WeightedBridge.Bridge (m n - K n) (K n - 1)
  let C (n : ℕ) := BinaryBridge (m n) (m n - K n)
  let lukaLargeMeasurableA (n : ℕ) : MeasurableSpace (A n) := ⊤
  let lukaLargeMeasurableC (n : ℕ) : MeasurableSpace (C n) := ⊤
  let lukaLargeSingletonA (n : ℕ) : MeasurableSingletonClass (A n) := ⟨fun _ => trivial⟩
  let lukaLargeSingletonC (n : ℕ) : MeasurableSingletonClass (C n) := ⟨fun _ => trivial⟩
  let Fs (n : ℕ) (s : A n) :=
    movingWalkPath (K n - 1) (S n) (m n - K n) (extendIncrements s.val)
  let Fl (n : ℕ) (l' : C n) :=
    movingWalkPath (m n - K n) (L n) (m n) (extendIncrements l'.1.val)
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
  let G (n : ℕ) (z : A n × C n) :=
    stepPath (separatedLukaWord z.1 (complementToK (hKle n) z.2).1) (B n)
  let F (n : ℕ) : Ω × Ω → D 1 ℝ := G n ∘ Prod.map (X n) (Y n)
  let Z (w : Ω × Ω) : D 1 ℝ :=
    bridgeCombination a b (ofContinuous w.1.2, ofContinuous w.2.2)
  have hG (n : ℕ) : Measurable (G n) := measurable_of_countable (G n)
  have hF (n : ℕ) : Measurable (F n) := (hG n).comp ((hX n).prodMap (hY n))
  have hηD : (η : Measure Ω).map (ofContinuous ∘ Prod.snd) = (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_ofContinuous measurable_snd, hη, bridgeD_eq_map_continuous]
    rfl
  have hνD : (ν : Measure Ω).map (ofContinuous ∘ Prod.snd) = (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_ofContinuous measurable_snd, hν, bridgeD_eq_map_continuous]
    rfl
  have hZm : Measurable Z :=
    (measurable_bridgeCombination a b).comp
      ((measurable_ofContinuous.comp measurable_snd).prodMap
        (measurable_ofContinuous.comp measurable_snd))
  have hZ : P.map Z = BrownianD.bridgeD 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (bridgeCombination a b ∘
      Prod.map (ofContinuous ∘ Prod.snd) (ofContinuous ∘ Prod.snd)) _ = _
    rw [← Measure.map_map (measurable_bridgeCombination a b)
      ((measurable_ofContinuous.comp measurable_snd).prodMap
        (measurable_ofContinuous.comp measurable_snd))]
    change (((η : Measure Ω).prod (ν : Measure Ω)).map
      (Prod.map (ofContinuous ∘ Prod.snd) (ofContinuous ∘ Prod.snd))).map
        (bridgeCombination a b) = _
    rw [← Measure.map_prod_map _ _ (measurable_ofContinuous.comp measurable_snd)
      (measurable_ofContinuous.comp measurable_snd), hηD, hνD,
      map_bridgeCombination a b hab]
  have hFlaw (n : ℕ) : P.map (F n) = pmfProbability ((p n).bind (fun s =>
      (q n).map (fun l' => stepPath (separatedLukaWord s (complementToK (hKle n) l').1) (B n)))) := by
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
  have hYp : ∀ᵐ w ∂(P : Measure (Ω × Ω)), Tendsto (fun n => movingWalkPath (m n - K n) (L n)
      (m n) (extendIncrements (Y n w.2).1.val)) atTop (𝓝 (ofContinuous w.2.2)) :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      change ∀ᵐ w ∂Measure.map Prod.snd ((η : Measure Ω).prod (ν : Measure Ω)), _
      simpa only [Measure.map_snd_prod, measure_univ, one_smul] using hYconv)
  rw [← hZ]
  refine (BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto P hF hZm ?_).congr hFlaw
  filter_upwards [hXp, hYp] with w hw₁ hw₂
  exact tendsto_stepPath_separated_add hK hKle hmK (fun n => X n w.1) (fun n => Y n w.2)
    B S L hB hS hL a b hmtop hLdiv hR hR2 hA hDcoeff hw₁ hw₂


end LukaLarge

end BiconditionedTreesMaps
