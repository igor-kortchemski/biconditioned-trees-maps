module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
import BGW.Skorokhod.CompleteMetricInterpolation

/-! Deterministic path estimates for an excursion with a single macroscopic jump. -/

@[expose] public section

set_option autoImplicit false

open BGW.Skorokhod BGW.Probability.RealWalk Filter Set
open scoped Topology BigOperators

namespace BiconditionedTreesMaps.LukaPositive

/-- Prefix sum of an integer word, viewed as a real number. -/
def prefixLevel (w : List ℤ) (i : ℕ) : ℝ := ((w.take i).sum : ℝ)

private theorem partialSum_prefix (w : List ℤ) (i : ℕ) :
    partialSum (fun k => (w[k]?.getD 0 : ℝ)) i = prefixLevel w i := by
  induction i with
  | zero => simp [partialSum, prefixLevel]
  | succ i ih =>
    rw [partialSum, Finset.sum_range_succ, ← partialSum, ih]
    by_cases h : i < w.length
    · simp only [prefixLevel, List.take_succ_eq_append_getElem h, List.getElem?_eq_getElem h,
        Option.getD_some, List.sum_append, List.sum_singleton, Int.cast_add]
    · have hle : w.length ≤ i := le_of_not_gt h
      simp [prefixLevel, List.take_of_length_le hle, List.take_of_length_le (hle.trans (Nat.le_succ i)),
        List.getElem?_eq_none (by omega : w.length ≤ i)]

/-- Evaluation of the path padded on the left by one unit of time. -/
theorem lukaExtendedPath_apply (w : List ℤ) (s : ℝ) (t : Icc (0 : ℝ) 2) :
    lukaExtendedPath w s t = prefixLevel w (⌊(w.length : ℝ) * (t : ℝ)⌋₊ - w.length) / s := by
  unfold lukaExtendedPath
  rw [realStepPath_apply]
  congr 1
  let k := ⌊(w.length : ℝ) * (t : ℝ)⌋₊
  change partialSum _ k = _
  by_cases hk : w.length ≤ k
  · have he : w.length + (k - w.length) = k := Nat.add_sub_of_le hk
    conv_lhs => rw [← he, partialSum_add]
    rw [show partialSum
        (fun i => if i < w.length then 0 else (w[i - w.length]?.getD 0 : ℝ)) w.length = 0 by
      unfold partialSum
      exact Finset.sum_eq_zero (fun i hi => ite_eq_left (Finset.mem_range.mp hi)),
      zero_add, ← partialSum_prefix]
    unfold partialSum
    apply Finset.sum_congr rfl
    intro i hi
    change (if w.length + i < w.length then 0 else
      (w[w.length + i - w.length]?.getD 0 : ℝ)) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · have hk' : k ≤ w.length := le_of_not_ge hk
    rw [Nat.sub_eq_zero_of_le hk']
    unfold prefixLevel partialSum
    simp only [List.take_zero, List.sum_nil, Int.cast_zero]
    exact Finset.sum_eq_zero (fun i hi => ite_eq_left ((Finset.mem_range.mp hi).trans_le hk'))

/-- The limiting path is a step minus the continuous ramp. -/
theorem lukaCondensationPath_apply (t : Icc (0 : ℝ) 2) :
    lukaCondensationPath t = (if 1 ≤ (t : ℝ) then 1 else 0) - max 0 ((t : ℝ) - 1) := by
  change realStepPath 2 1 1 (fun i => if i = 0 then 1 else 0) t - _ = _
  rw [realStepPath_apply]
  simp only [Nat.cast_one, one_mul, div_one]
  congr 1
  by_cases h : 1 ≤ (t : ℝ)
  · rw [ite_eq_left h]
    have hk : 1 ≤ ⌊(t : ℝ)⌋₊ := (Nat.le_floor_iff t.2.1).mpr (by simpa only [Nat.cast_one] using h)
    obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le hk
    rw [hk', partialSum_add]
    simp [partialSum, blockSum]
  · rw [ite_eq_right h]
    have hk := (Nat.floor_lt_one t.2.1).mpr (lt_of_not_ge h)
    rw [show ⌊(t : ℝ)⌋₊ = 0 by omega]
    simp [partialSum]

/-- A proper prefix before the giant is nonnegative, so a nearly linear
residual forces the giant to occur near the start. -/
theorem giant_index_bound {w : List ℤ} (he : BGW.IsTreeExcursion w) {s E : ℝ}
    (hs : 0 < s) {g : ℕ} (hg : g < w.length)
    (hprefix : ∀ i ≤ w.length, |prefixLevel w i / s -
      ((if g < i then 1 else 0) - (i : ℝ) / w.length)| ≤ E) :
    (g : ℝ) / w.length ≤ E := by
  have hp := hprefix g hg.le
  rw [ite_eq_right (lt_irrefl _), zero_sub] at hp
  have hnonneg : 0 ≤ prefixLevel w g := by
    unfold prefixLevel
    exact_mod_cast he.2.2 g hg
  have hx : 0 ≤ (g : ℝ) / w.length := by positivity
  rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg (div_nonneg hnonneg hs.le) hx)] at hp
  linarith [div_nonneg hnonneg hs.le]

/-- A time change sending the jump at one to an interior point to its right. -/
theorem align_padded_jump {a : ℝ} (ha : 1 ≤ a) (ha' : a < 2) :
    ∃ σ : TimeChange 2,
      (σ ⟨1, by norm_num, by norm_num⟩ : ℝ) = a ∧
      ∀ t, |(σ t : ℝ) - t| ≤ 2 * (a - 1) := by
  let node (a : ℝ) : Fin 3 → ℝ := fun i =>
    if i = 0 then 0 else if i = 1 then a else 2
  have hn {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2) (i : Fin 3) : node b i ∈ Icc 0 2 := by
    fin_cases i <;> simp [node, hb, hb']
  let x (i : Fin 3) : Icc (0 : ℝ) 2 := ⟨node 1 i, hn (by norm_num) (by norm_num) i⟩
  let y (i : Fin 3) : Icc (0 : ℝ) 2 := ⟨node a i, hn (by linarith) ha'.le i⟩
  have hsec : ∀ i j, x i ≤ x j →
      (2 - a) * ((x j : ℝ) - x i) ≤ (y j : ℝ) - y i ∧
        (y j : ℝ) - y i ≤ a * ((x j : ℝ) - x i) := by
    intro i j h
    change node 1 i ≤ node 1 j at h
    fin_cases i <;> fin_cases j
    all_goals norm_num [node] at h
    all_goals norm_num [x, y, node]
    all_goals first | linarith | constructor <;> linarith
  obtain ⟨σ, hσ, hb⟩ := exists_timeChange_of_finite_secant_bounds x y 0 2
    (by norm_num [x, node]) (by norm_num [x, node]) (by norm_num [y, node])
    (by norm_num [y, node]) (sub_pos.mpr ha') (by linarith) hsec
  have hz : (x 0 : ℝ) = 0 := by norm_num [x, node]
  have hyz : (y 0 : ℝ) = 0 := by norm_num [y, node]
  refine ⟨σ, ?_, ?_⟩
  · have hh := congrArg Subtype.val (hσ 1)
    simpa [x, y, node] using hh
  · intro t
    have h := hb (x 0) t (by change (x 0 : ℝ) ≤ t; rw [hz]; exact t.2.1)
    rw [hz, hσ, hyz] at h
    simp only [sub_zero] at h
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr t.2.2)]

private theorem floor_prefix_fraction {n : ℕ} (hn : 0 < n) (t : Icc (0 : ℝ) 2) :
    |((⌊(n : ℝ) * (t : ℝ)⌋₊ - n : ℕ) : ℝ) / n - max 0 ((t : ℝ) - 1)| ≤
      1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht := t.2.1
  let k := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hk : (k : ℝ) ≤ (n : ℝ) * t := Nat.floor_le (mul_nonneg hn'.le ht)
  have hk' : (n : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  change |((k - n : ℕ) : ℝ) / n - max 0 ((t : ℝ) - 1)| ≤ _
  by_cases h : n ≤ k
  · have hl : (1 : ℝ) ≤ t := le_of_mul_le_mul_left (by
      rw [mul_one]
      exact (Nat.cast_le.mpr h).trans hk) hn'
    rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr hl)]
    have hle : ((k : ℝ) - n) / n ≤ (t : ℝ) - 1 := by
      apply (div_le_iff₀ hn').mpr
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    apply (le_div_iff₀ hn').mpr
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  · have hl : (t : ℝ) < 1 := by
      have hh := (Nat.floor_lt (mul_nonneg hn'.le ht)).mp (lt_of_not_ge h)
      exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hh) hn'.le
    simp only [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge h)), Nat.cast_zero, zero_div,
      max_eq_left (sub_nonpos.mpr hl.le), sub_zero, abs_zero]
    exact one_div_nonneg.mpr hn'.le

/-- An excursion with a uniformly linear residual converges in the J₁ metric
after the jump is aligned in the padded time interval. -/
theorem tendsto_extendedPath_of_prefix_estimate
    {w : ℕ → List ℤ} {s E : ℕ → ℝ} {g : ℕ → ℕ}
    (hn : Tendsto (fun j => (w j).length) atTop atTop)
    (hE : Tendsto E atTop (𝓝 0))
    (hgood : ∀ᶠ j in atTop, BGW.IsTreeExcursion (w j) ∧ 0 < s j ∧ g j < (w j).length ∧
      ∀ i ≤ (w j).length, |prefixLevel (w j) i / s j -
        ((if g j < i then 1 else 0) - (i : ℝ) / (w j).length)| ≤ E j) :
    Tendsto (fun j => lukaExtendedPath (w j) (s j)) atTop (𝓝 lukaCondensationPath) := by
  classical
  let lukaPositiveInterval : Nonempty (Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num⟩⟩
  let a (j : ℕ) := 1 + ((g j : ℝ) + 1) / (w j).length
  have hnR : Tendsto (fun j => ((w j).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hInv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR
  have ha : ∀ᶠ j in atTop, 1 ≤ a j ∧ a j - 1 ≤ E j + 1 / (w j).length := by
    filter_upwards [hgood] with j hj
    have hg := giant_index_bound hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    dsimp [a]
    rw [add_sub_cancel_left, add_div]
    linarith
  have ha0 : Tendsto (fun j => a j - 1) atTop (𝓝 0) := by
    have hh := hE.add hInv
    rw [add_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (ha.mono fun _ h => sub_nonneg.mpr h.1) (ha.mono fun _ h => h.2)
  have ha' : ∀ᶠ j in atTop, a j < 2 := by
    filter_upwards [ha0.eventually (gt_mem_nhds zero_lt_one)] with j hj
    change a j - 1 < 1 at hj
    linarith
  let σ (j : ℕ) := if h : 1 ≤ a j ∧ a j < 2 then
    (align_padded_jump h.1 h.2).choose else OrderIso.refl _
  have hσ : ∀ᶠ j in atTop, (σ j ⟨1, by norm_num, by norm_num⟩ : ℝ) = a j ∧
      ∀ t, |(σ j t : ℝ) - t| ≤ 2 * (a j - 1) := by
    filter_upwards [ha, ha'] with j hj hj'
    unfold σ
    rw [dite_eq_left ⟨hj.1, hj'⟩]
    exact (align_padded_jump hj.1 hj').choose_spec
  apply tendsto_iff_exists_timeChange.mpr
  refine ⟨σ, ?_, ?_⟩
  · have hh := ha0.const_mul 2
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) ?_
    exact hσ.mono fun _ hj => ciSup_le hj.2
  · have hb := (hE.add hInv).add (ha0.const_mul 2)
    simp only [add_zero, mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => dist_nonneg) ?_
    filter_upwards [hσ, hgood] with j hj hg
    apply ciSup_le
    intro t
    let u := σ j t
    let n := (w j).length
    let i := ⌊(n : ℝ) * (u : ℝ)⌋₊ - n
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hg.2.2.1)
    have hi : i ≤ n := by
      have hh : ⌊(n : ℝ) * (u : ℝ)⌋₊ ≤ n + n :=
        Nat.floor_le_of_le (by push_cast; nlinarith [u.2.2])
      omega
    have hgu : g j < i ↔ 1 ≤ (t : ℝ) := by
      have hgf : g j < i ↔ n + (g j + 1) ≤ ⌊(n : ℝ) * (u : ℝ)⌋₊ := by
        dsimp only [i]
        omega
      rw [hgf, Nat.le_floor_iff (mul_nonneg hn'.le u.2.1)]
      have hh : (a j : ℝ) ≤ u ↔ 1 ≤ (t : ℝ) := by
        rw [← hj.1]
        exact (σ j).le_iff_le
      rw [← hh]
      change ((n + (g j + 1) : ℕ) : ℝ) ≤ (n : ℝ) * u ↔
        1 + ((g j : ℝ) + 1) / n ≤ (u : ℝ)
      rw [add_comm (1 : ℝ), ← le_sub_iff_add_le, div_le_iff₀ hn']
      push_cast
      rw [sub_mul, one_mul, mul_comm (u : ℝ)]
      constructor <;> intro he <;> linarith only [he]
    have hp := hg.2.2.2 i hi
    have hf := floor_prefix_fraction (Nat.cast_pos.mp hn') u
    have hu : |max 0 ((u : ℝ) - 1) - max 0 ((t : ℝ) - 1)| ≤ 2 * (a j - 1) := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self 0, abs_zero, show (u : ℝ) - 1 - ((t : ℝ) - 1) = (u : ℝ) - t by ring,
        max_eq_right (abs_nonneg _)]
      exact hj.2 t
    rw [Real.dist_eq, lukaExtendedPath_apply, lukaCondensationPath_apply]
    change |prefixLevel (w j) i / s j -
      ((if 1 ≤ (t : ℝ) then 1 else 0) - max 0 ((t : ℝ) - 1))| ≤ _
    simp only [hgu] at hp
    calc
      _ ≤ |prefixLevel (w j) i / s j - ((if 1 ≤ (t : ℝ) then 1 else 0) - (i : ℝ) / n)| +
          |(i : ℝ) / n - max 0 ((u : ℝ) - 1)| +
          |max 0 ((u : ℝ) - 1) - max 0 ((t : ℝ) - 1)| := by
        apply abs_le.mpr
        constructor <;> linarith [neg_abs_le (prefixLevel (w j) i / s j -
          ((if 1 ≤ (t : ℝ) then 1 else 0) - (i : ℝ) / n)),
          le_abs_self (prefixLevel (w j) i / s j -
          ((if 1 ≤ (t : ℝ) then 1 else 0) - (i : ℝ) / n)),
          neg_abs_le ((i : ℝ) / n - max 0 ((u : ℝ) - 1)),
          le_abs_self ((i : ℝ) / n - max 0 ((u : ℝ) - 1)),
          neg_abs_le (max 0 ((u : ℝ) - 1) - max 0 ((t : ℝ) - 1)),
          le_abs_self (max 0 ((u : ℝ) - 1) - max 0 ((t : ℝ) - 1))]
      _ ≤ _ := add_le_add (add_le_add hp hf) hu

private theorem prefixLevel_append_left (l r : List ℤ) {i : ℕ} (hi : i ≤ l.length) :
    prefixLevel (l ++ r) i = prefixLevel l i := by
  simp only [prefixLevel, List.take_append_of_le_length hi]

private theorem prefixLevel_append_right (l r : List ℤ) (i : ℕ) :
    prefixLevel (l ++ r) (l.length + i) = (l.sum : ℝ) + prefixLevel r i := by
  simp only [prefixLevel, List.take_length_add_append, List.sum_append, Int.cast_add]

/-- Every cyclic rotation preserves the one-jump prefix estimate up to the
sum of the errors at the endpoints of the relevant cyclic interval. -/
theorem one_jump_prefix_rotate {w : List ℤ} {s E : ℝ} {g : ℕ}
    (hg : g < w.length) (k : ℕ)
    (h : ∀ i ≤ w.length, |prefixLevel w i / s -
      ((if g < i then 1 else 0) - (i : ℝ) / w.length)| ≤ E) :
    ∃ g' < (w.rotate k).length, ∀ i ≤ (w.rotate k).length,
      |prefixLevel (w.rotate k) i / s -
        ((if g' < i then 1 else 0) - (i : ℝ) / (w.rotate k).length)| ≤ 3 * E := by
  let p := k % w.length
  have hp := Nat.mod_lt k (Nat.zero_lt_of_lt hg)
  let l := w.take p
  let r := w.drop p
  let g' := if p ≤ g then g - p else w.length - p + g
  have hs : l ++ r = w := List.take_append_drop _ _
  have hr : r.length = w.length - p := List.length_drop ..
  have hl : l.length = p := by
    change (w.take p).length = p
    rw [List.length_take, Nat.min_eq_left (show p ≤ w.length from hp.le)]
  have hrot : w.rotate k = r ++ l := List.rotate_eq_drop_append_take_mod
  have hlen : l.length + r.length = w.length := by rw [← List.length_append, hs]
  have h₀ : 0 ≤ E := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  have hg' : g' < (w.rotate k).length := by
    rw [List.length_rotate]
    dsimp [g']
    split <;> omega
  refine ⟨g', hg', ?_⟩
  intro i hi
  rw [List.length_rotate] at hi ⊢
  let U (j : ℕ) : ℝ := prefixLevel w j / s - ((if g < j then 1 else 0) - (j : ℝ) / w.length)
  have hu (j : ℕ) (hj : j ≤ w.length) : |U j| ≤ E := h j hj
  have hpl : prefixLevel w p = (l.sum : ℝ) := rfl
  by_cases hir : i ≤ r.length
  · have hi' : p + i ≤ w.length := by omega
    have hes : prefixLevel (w.rotate k) i = prefixLevel w (p + i) - prefixLevel w p := by
      rw [hrot, prefixLevel_append_left r l hir, ← hs, ← hl, prefixLevel_append_right,
        prefixLevel_append_left l r le_rfl]
      simp only [prefixLevel, List.take_length]
      ring
    have hstep : (if g' < i then (1 : ℝ) else 0) =
        (if g < p + i then 1 else 0) - (if g < p then 1 else 0) := by
      dsimp only [g']
      split_ifs <;> first | omega | norm_num
    have he : prefixLevel (w.rotate k) i / s -
        ((if g' < i then 1 else 0) - (i : ℝ) / w.length) = U (p + i) - U p := by
      rw [hes, hstep]
      simp only [U, Nat.cast_add, add_div, sub_div]
      ring
    rw [he]
    calc
      _ ≤ |U (p + i)| + |U p| := abs_sub _ _
      _ ≤ E + E := add_le_add (hu _ hi') (hu _ hp.le)
      _ ≤ _ := by linarith
  · let j := i - r.length
    have hj : j ≤ l.length := by omega
    have hji : r.length + j = i := by omega
    have hj' : j ≤ w.length := by omega
    have hes : prefixLevel (w.rotate k) i = prefixLevel w w.length - prefixLevel w p +
        prefixLevel w j := by
      have hfull : prefixLevel w w.length = (l.sum : ℝ) + (r.sum : ℝ) := by
        unfold prefixLevel
        rw [List.take_length, ← hs, List.sum_append, Int.cast_add]
      rw [hrot, ← hji, prefixLevel_append_right, hpl, hfull, ← hs, prefixLevel_append_left l r hj]
      ring
    have hstep : (if g' < i then (1 : ℝ) else 0) =
        1 - (if g < p then 1 else 0) + (if g < j then 1 else 0) := by
      dsimp only [g', j]
      split_ifs <;> first | omega | norm_num
    have hidx : (i : ℝ) = (w.length : ℝ) - p + j := by
      rw [← hji, Nat.cast_add, hr, Nat.cast_sub hp.le]
    have he : prefixLevel (w.rotate k) i / s -
        ((if g' < i then 1 else 0) - (i : ℝ) / w.length) =
        U w.length - U p + U j := by
      rw [hes, hstep, hidx]
      simp only [U, ite_eq_left hg, sub_div, add_div]
      ring
    rw [he]
    calc
      _ ≤ |U w.length - U p| + |U j| := abs_add_le _ _
      _ ≤ (E + E) + E := add_le_add
        ((abs_sub _ _).trans (add_le_add (hu _ le_rfl) (hu _ hp.le))) (hu _ hj')
      _ = _ := by ring

/-- For sufficiently long rows, a small one-jump prefix error forces a small
Skorokhod distance, uniformly over words and positive scales. -/
theorem exists_uniform_prefix_tolerance (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∃ m : ℕ, ∀ (w : List ℤ) (s : ℝ), m ≤ w.length → BGW.IsTreeExcursion w →
      0 < s → (∃ g < w.length, ∀ i ≤ w.length, |prefixLevel w i / s -
        ((if g < i then 1 else 0) - (i : ℝ) / w.length)| ≤ η) →
      dist (lukaExtendedPath w s) lukaCondensationPath ≤ ε := by
  classical
  by_contra! h
  let E (j : ℕ) := 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < E j := by dsimp [E]; positivity
  have hh (j : ℕ) := h (E j) (he j) j
  choose w s hn hw hs hg hd using hh
  choose g hgl hpr using hg
  have hn' : Tendsto (fun j => (w j).length) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall hn) tendsto_id
  have hE : Tendsto E atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := tendsto_extendedPath_of_prefix_estimate hn' hE
    (Eventually.of_forall fun j => ⟨hw j, hs j, hgl j, hpr j⟩)
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact (hd j).not_ge hj.le

end BiconditionedTreesMaps.LukaPositive
