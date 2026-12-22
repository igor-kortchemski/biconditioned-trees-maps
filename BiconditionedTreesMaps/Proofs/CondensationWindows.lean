module

public import BiconditionedTreesMaps.Defs.WalksIIRegimes
public import BGW.Probability.OneLargeJump.LocalBigJump
import BiconditionedTreesMaps.Proofs.CondensationStable
import BGW.Analysis.RegularVariation.SlowVariation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Window and moment estimates for condensation

The window decomposition and Potter estimates adapt proofs from BGW's
local big-jump modules (Copyright Igor Kortchemski, Apache-2.0).
-/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.OneLargeJump
open BGW.Analysis.RegularVariation
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.Condensation

noncomputable section

/-- A translated integer law has a single possible atom in each unit window. -/
theorem translatedStepLaw_real_Ioc (ν : Measure ℤ) (γ x : ℝ) :
    (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) =
      ν.real {(⌊x - γ⌋ + 1 : ℤ)} := by
  have hf : Measurable (fun z : ℤ => (z : ℝ) + γ) := by fun_prop
  have hpre : (fun z : ℤ => (z : ℝ) + γ) ⁻¹' Set.Ioc x (x + 1) =
      {(⌊x - γ⌋ + 1 : ℤ)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxz, hzx⟩
      have hfloor : ⌊x - γ⌋ = z - 1 := Int.floor_eq_iff.mpr (by
        constructor <;> push_cast <;> linarith)
      omega
    · rintro rfl
      have hlo := Int.floor_le (x - γ)
      have hhi := Int.lt_floor_add_one (x - γ)
      push_cast
      constructor <;> linarith
  change ((ν.map (fun z : ℤ => (z : ℝ) + γ)) (Set.Ioc x (x + 1))).toReal = _
  rw [Measure.map_apply hf measurableSet_Ioc, hpre, measureReal_def]

/-- Translate a right-tail event back to the integer lattice. -/
theorem translatedStepLaw_real_Ioi (ν : Measure ℤ) (γ x : ℝ) :
    (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioi x) =
      ν.real {z : ℤ | x - γ < (z : ℝ)} := by
  have hf : Measurable (fun z : ℤ => (z : ℝ) + γ) := by fun_prop
  have hpre : (fun z : ℤ => (z : ℝ) + γ) ⁻¹' Set.Ioi x =
      {z : ℤ | x - γ < (z : ℝ)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  change ((ν.map (fun z : ℤ => (z : ℝ) + γ)) (Set.Ioi x)).toReal = _
  rw [Measure.map_apply hf measurableSet_Ioi, hpre, measureReal_def]

private theorem window_index_bounds (γ : ℝ) {x : ℝ} (hx : 2 * (|γ| + 1) ≤ x) :
    let k := (⌊x - γ⌋ + 1 : ℤ).toNat
    (k : ℤ) = ⌊x - γ⌋ + 1 ∧ x / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * x := by
  intro k
  have hlo := Int.lt_floor_add_one (x - γ)
  have hhi := Int.floor_le (x - γ)
  have hk : 0 ≤ (⌊x - γ⌋ + 1 : ℤ) := by
    exact_mod_cast (show 0 ≤ ((⌊x - γ⌋ + 1 : ℤ) : ℝ) by
      push_cast
      linarith [le_abs_self γ, abs_nonneg γ])
  have he : (k : ℤ) = ⌊x - γ⌋ + 1 := Int.toNat_of_nonneg hk
  have he' : (k : ℝ) = (⌊x - γ⌋ : ℝ) + 1 := by exact_mod_cast he
  exact ⟨he, by linarith [le_abs_self γ], by linarith [neg_abs_le γ, abs_nonneg γ]⟩

private theorem atom_bounds (ν : Measure ℤ) {s : ℝ} {L : ℝ → ℝ}
    (hL : ∀ x : ℝ, 0 < x → 0 < L x)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ s)) atTop (𝓝 1)) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧
      (1 / 2 : ℝ) * (L k / (k : ℝ) ^ s) ≤ ν.real {(k : ℤ)} ∧
      ν.real {(k : ℤ)} ≤ 2 * (L k / (k : ℝ) ^ s) := by
  filter_upwards [eventually_gt_atTop 0,
    hlocal.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2))] with k hk he
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb : 0 < L k / (k : ℝ) ^ s := div_pos (hL _ hk') (Real.rpow_pos_of_pos hk' _)
  exact ⟨hk, (le_div_iff₀ hb).mp he.1.le, (div_le_iff₀ hb).mp he.2.le⟩

private theorem atom_power_transfer (ν : Measure ℤ) {s q : ℝ} {L : ℝ → ℝ}
    (hL : ∀ x : ℝ, 0 < x → 0 < L x)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ s)) atTop (𝓝 1)) :
    ∀ᶠ k : ℕ in atTop,
      (1 / 2 : ℝ) * ((k : ℝ) ^ (q - s) * L k) ≤ (k : ℝ) ^ q * ν.real {(k : ℤ)} ∧
      (k : ℝ) ^ q * ν.real {(k : ℤ)} ≤ 2 * ((k : ℝ) ^ (q - s) * L k) := by
  filter_upwards [atom_bounds ν hL hlocal] with k hk
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk.1
  have he : (k : ℝ) ^ q * (L k / (k : ℝ) ^ s) = (k : ℝ) ^ (q - s) * L k := by
    rw [Real.rpow_sub hk']
    ring
  constructor
  · simpa only [mul_left_comm ((k : ℝ) ^ q), he] using
      mul_le_mul_of_nonneg_left hk.2.1 (Real.rpow_nonneg hk'.le q)
  · simpa only [mul_left_comm ((k : ℝ) ^ q), he] using
      mul_le_mul_of_nonneg_left hk.2.2 (Real.rpow_nonneg hk'.le q)

private theorem integrable_positive_rpow_of_local (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {s p : ℝ} {L : ℝ → ℝ} (hp : 0 < p) (hps : p + 1 < s)
    (hL : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ s)) atTop (𝓝 1)) :
    Integrable (fun z : ℤ => (max (z : ℝ) 0) ^ p) ν := by
  let r := (1 + s - p) / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hgap : 0 < s - (p + r) := by dsimp [r]; linarith
  have hl := (SlowVariation.slow_rpow_neg_mul_tendsto_zero hmeas
    (fun x hx => (hL x hx).le) hslow hgap).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => 2 * ((k : ℝ) ^ (p + r - s) * L k)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def, mul_zero] using hl.const_mul (2 : ℝ)
  have hnat : Summable (fun k : ℕ => ν.real {(k : ℤ)} * (max (k : ℝ) 0) ^ p) := by
    apply (Real.summable_nat_rpow.mpr (show -r < -1 by linarith)).of_norm_bounded_eventually_nat
    filter_upwards [atom_power_transfer ν (q := p + r) hL hlocal,
      hlim.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with k he hb hk
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [max_eq_left hk'.le, Real.norm_of_nonneg (by positivity), Real.rpow_neg hk'.le]
    rw [← mul_one ((k : ℝ) ^ r)⁻¹, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hk' r)]
    rw [← mul_assoc, mul_comm ((k : ℝ) ^ r) (ν.real _), mul_assoc, ← Real.rpow_add hk']
    simpa only [mul_comm, add_comm p r] using he.2.trans hb
  have hneg : Summable (fun k : ℕ => ν.real {(-(k : ℤ))} * (max (-(k : ℝ)) 0) ^ p) := by
    apply (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).congr
    intro k
    rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg k)), Real.zero_rpow hp.ne', mul_zero]
  have hint : Summable (fun z : ℤ => ν.real {z} * (max (z : ℝ) 0) ^ p) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro hnat hneg
  have hi : IntegrableOn (fun z : ℤ => (max (z : ℝ) 0) ^ p) (⋃ z : ℤ, {z}) ν := by
    apply integrableOn_iUnion_of_summable_integral_norm (s := fun z : ℤ => {z})
    · intro z
      simp
    · convert hint using 1
      ext z
      simp only [integral_singleton, measureReal_def, smul_eq_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  rw [show (⋃ z : ℤ, {z}) = Set.univ by ext; simp, integrableOn_univ] at hi
  exact hi

private theorem atom_comparison (ν : Measure ℤ) {s : ℝ} {L : ℝ → ℝ} (hs : 1 ≤ s)
    (hL : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ s)) atTop (𝓝 1))
    (D : ℝ) (hD : 1 ≤ D) :
    ∃ K > 0, ∃ N : ℕ, ∀ z w : ℕ, N ≤ z → N ≤ w → (w : ℝ) ≤ D * z →
      ν.real {(z : ℤ)} ≤ K * ν.real {(w : ℤ)} := by
  obtain ⟨C, hC, N₁, hP⟩ := SlowVariation.slow_potter_nat hmeas
    (fun x hx => (hL x hx).le) hslow (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₂, hB⟩ := eventually_atTop.mp (atom_bounds ν hL hlocal)
  refine ⟨4 * C * D ^ (s + 1), by positivity, max N₁ N₂, ?_⟩
  intro z w hz hw hDzw
  obtain ⟨hz0, -, hza⟩ := hB z ((le_max_right _ _).trans hz)
  obtain ⟨hw0, hwa, -⟩ := hB w ((le_max_right _ _).trans hw)
  have hzR : 0 < (z : ℝ) := Nat.cast_pos.mpr hz0
  have hwR : 0 < (w : ℝ) := Nat.cast_pos.mpr hw0
  have hzP := Real.rpow_pos_of_pos hzR s
  have hwP := Real.rpow_pos_of_pos hwR s
  have hcomp : L z / (z : ℝ) ^ s ≤ C * D ^ (s + 1) * (L w / (w : ℝ) ^ s) := by
    by_cases hzw : z ≤ w
    · let t := (w : ℝ) / z
      have ht : 1 ≤ t := (le_div_iff₀ hzR).mpr (by
        rw [one_mul]
        exact_mod_cast hzw)
      have htD : t ≤ D := (div_le_iff₀ hzR).mpr hDzw
      have htpos : 0 < t := zero_lt_one.trans_le ht
      have he : (z : ℝ) * t = w := by dsimp [t]; field_simp
      have hl := (hP z ((le_max_left _ _).trans hz) t ht).1
      rw [he, Real.rpow_neg htpos.le, Real.rpow_one] at hl
      have hLz : L z ≤ C * t * L w := by
        have hc : 0 < C := zero_lt_one.trans hC
        have h := (le_div_iff₀ (hL _ hzR)).mp hl
        field_simp at h
        nlinarith
      have hp : (w : ℝ) ^ s = (z : ℝ) ^ s * t ^ s := by
        rw [← Real.mul_rpow hzR.le htpos.le, he]
      have htp := Real.rpow_le_rpow htpos.le htD (by linarith : 0 ≤ s + 1)
      rw [Real.rpow_add htpos, Real.rpow_one] at htp
      apply (div_le_iff₀ hzP).mpr
      rw [hp, show C * D ^ (s + 1) * (L w / ((z : ℝ) ^ s * t ^ s)) * (z : ℝ) ^ s =
          C * D ^ (s + 1) * L w / t ^ s by
        field_simp [(Real.rpow_pos_of_pos htpos s).ne']]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos htpos s)).mpr
      calc
        _ ≤ (C * t * L w) * t ^ s :=
          mul_le_mul_of_nonneg_right hLz (Real.rpow_nonneg htpos.le _)
        _ = (C * L w) * (t ^ s * t) := by ring
        _ ≤ _ := by
          have hmul := mul_nonneg (zero_lt_one.trans hC).le (hL _ hwR).le
          convert mul_le_mul_of_nonneg_left htp hmul using 1
          ring
    · let t := (z : ℝ) / w
      have ht : 1 ≤ t := (le_div_iff₀ hwR).mpr (by
        rw [one_mul]
        exact_mod_cast le_of_not_ge hzw)
      have htpos : 0 < t := zero_lt_one.trans_le ht
      have he : (w : ℝ) * t = z := by dsimp [t]; field_simp
      have hl := (hP w ((le_max_left _ _).trans hw) t ht).2
      rw [he, Real.rpow_one] at hl
      have hLz : L z ≤ C * t * L w := (div_le_iff₀ (hL _ hwR)).mp hl
      have htP : t ≤ t ^ s := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht hs
      have hp : (z : ℝ) ^ s = (w : ℝ) ^ s * t ^ s := by
        rw [← Real.mul_rpow hwR.le htpos.le, he]
      have h₁ : L z / (z : ℝ) ^ s ≤ C * (L w / (w : ℝ) ^ s) := by
        apply (div_le_iff₀ hzP).mpr
        rw [hp, show C * (L w / (w : ℝ) ^ s) * ((w : ℝ) ^ s * t ^ s) =
          C * L w * t ^ s by field_simp]
        exact hLz.trans (by
          have hmul := mul_nonneg (zero_lt_one.trans hC).le (hL _ hwR).le
          convert mul_le_mul_of_nonneg_left htP hmul using 1
          ring)
      exact h₁.trans (by
        have hD1 := Real.one_le_rpow hD (show 0 ≤ s + 1 by linarith)
        have hc : 0 ≤ C := by linarith
        have hwl : 0 ≤ L w / (w : ℝ) ^ s := (div_pos (hL _ hwR) hwP).le
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD1 hc) hwl])
  calc
    _ ≤ 2 * (L z / (z : ℝ) ^ s) := hza
    _ ≤ 2 * (C * D ^ (s + 1) * (L w / (w : ℝ) ^ s)) := by gcongr
    _ = (4 * C * D ^ (s + 1)) * ((1 / 2) * (L w / (w : ℝ) ^ s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwa (by positivity)

/-- Every power with exponent above the atom exponent dominates the reciprocal window mass. -/
theorem window_power_lower (γ : ℝ)
    {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hθ : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L)
    (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1))
    (hwindow : ∀ x : ℝ, (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) =
      ν.real {(⌊x - γ⌋ + 1 : ℤ)})
    {q : ℝ} (hq : 1 + θ < q) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, B ≤ x ^ q *
      (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) := by
  have hq0 : 0 ≤ q := by linarith [hθ]
  have hmodel := (SlowVariation.slow_rpow_mul_tendsto_atTop hmeas
    (fun x hx => (hpos x hx).le) hslow (sub_pos.mpr hq)).comp
      tendsto_natCast_atTop_atTop
  have hB : ∀ᶠ k : ℕ in atTop, B * (2 : ℝ) ^ q ≤ (k : ℝ) ^ q * ν.real {(k : ℤ)} :=
    ((hmodel.const_mul_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).eventually_ge_atTop _).mp
      ((atom_power_transfer ν (q := q) hpos hlocal).mono fun _ h₁ h₂ =>
        h₂.trans h₁.1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  filter_upwards [eventually_ge_atTop (max (2 * (|γ| + 1)) (2 * (N : ℝ)))] with x hx
  let k := (⌊x - γ⌋ + 1 : ℤ).toNat
  obtain ⟨hcast, hlo, hhi⟩ := window_index_bounds γ ((le_max_left _ _).trans hx)
  have hNk : N ≤ k := by
    have h : 2 * (N : ℝ) ≤ x := (le_max_right _ _).trans hx
    exact_mod_cast (show (N : ℝ) ≤ k by linarith)
  rw [hwindow, ← hcast]
  have hx0 : 0 ≤ x := by linarith [(le_max_left _ _).trans hx, abs_nonneg γ]
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg k) hhi hq0
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0] at hpow
  have hprod := (hN k hNk).trans (mul_le_mul_of_nonneg_right hpow measureReal_nonneg)
  rw [mul_comm B ((2 : ℝ) ^ q), mul_assoc] at hprod
  exact le_of_mul_le_mul_left hprod (Real.rpow_pos_of_pos (by norm_num) q)

/-- Compare unit-window masses at endpoints bounded below by a fixed fraction. -/
theorem window_comparison (γ δ : ℝ)
    {ν : Measure ℤ} {θ : ℝ} {L : ℝ → ℝ}
    (hθ : 1 < θ) (hpos : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L)
    (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} /
      (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1))
    (hwindow : ∀ x : ℝ, (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) =
      ν.real {(⌊x - γ⌋ + 1 : ℤ)})
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K > 0, ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, δ * x - 1 ≤ u →
      (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc u (u + 1)) ≤
        K * (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) := by
  obtain ⟨K, hK, N, hN⟩ := atom_comparison ν (by linarith [hθ])
    hpos hmeas hslow hlocal (8 / δ) (by
      exact (le_div_iff₀ hδ).mpr (by linarith))
  let B := max (2 * (|γ| + 1)) (2 * (N : ℝ) + 1)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * B / δ)] with x hx u hu
  have hxδ : 2 * B ≤ δ * x := by
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hx
  have hB : 1 ≤ B := by linarith [le_max_right (2 * (|γ| + 1)) (2 * (N : ℝ) + 1)]
  have hx0 : 0 ≤ x := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le h.le]
  have hxx : B ≤ x := by linarith [mul_le_of_le_one_left hx0 hδ1]
  have huu : B ≤ u := by linarith
  let z := (⌊u - γ⌋ + 1 : ℤ).toNat
  let w := (⌊x - γ⌋ + 1 : ℤ).toNat
  obtain ⟨hz, hzlo, _⟩ := window_index_bounds γ ((le_max_left _ _).trans huu)
  obtain ⟨hw, hwlo, hwhi⟩ := window_index_bounds γ ((le_max_left _ _).trans hxx)
  have hBN : 2 * (N : ℝ) + 1 ≤ B := le_max_right _ _
  have hNz : N ≤ z := by exact_mod_cast (show (N : ℝ) ≤ z by linarith)
  have hNw : N ≤ w := by exact_mod_cast (show (N : ℝ) ≤ w by linarith)
  have hwz : (w : ℝ) ≤ (8 / δ) * z := by
    have hδz : δ * x ≤ 4 * (z : ℝ) := by linarith
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hδ).mpr (by nlinarith [mul_le_mul_of_nonneg_right hwhi hδ.le])
  rw [hwindow, hwindow, ← hz, ← hw]
  exact hN z w hNz hNw hwz

/-- The union bound for the event that any coordinate exceeds a common threshold. -/
private theorem real_pi_exists_gt_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (m : ℕ) (b : ℝ) :
    (Measure.pi fun _ : Fin m => ρ).real {z | ∃ i, b < z i} ≤
      (m : ℝ) * ρ.real (Set.Ioi b) := by
  have heq : {z : Fin m → ℝ | ∃ i, b < z i} =
      ⋃ i : Fin m, (Function.eval i) ⁻¹' Set.Ioi b := by
    ext z
    simp [Function.eval]
  rw [heq]
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  have hcoord (i : Fin m) :
      (Measure.pi fun _ : Fin m => ρ).real ((Function.eval i) ⁻¹' Set.Ioi b) =
        ρ.real (Set.Ioi b) :=
    congrArg ENNReal.toReal
      ((measurePreserving_eval (μ := fun _ : Fin m => ρ) i).measure_preimage
        measurableSet_Ioi.nullMeasurableSet)
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private def endpointSection {m : ℕ} (G : Set (Fin m → ℝ)) (D : Set ℝ) (x : ℝ) :
    Set (ℝ × (Fin m → ℝ)) :=
  {p | p.2 ∈ G ∧ p.1 ∈ D ∧ p.1 + ∑ i, p.2 i ∈ Set.Ioc x (x + 1)}

private theorem measurableSet_endpointSection {m : ℕ} {G : Set (Fin m → ℝ)} {D : Set ℝ}
    (hG : MeasurableSet G) (hD : MeasurableSet D) (x : ℝ) :
    MeasurableSet (endpointSection G D x) :=
  (hG.preimage measurable_snd).inter ((hD.preimage measurable_fst).inter
    (measurableSet_Ioc.preimage (measurable_fst.add
      (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd))))

private def endpointSectionMass (ρ : Measure ℝ) {m : ℕ} (G : Set (Fin m → ℝ)) (D : Set ℝ)
    (x : ℝ) (r : Fin m → ℝ) : ℝ :=
  ρ.real ((fun a : ℝ => (a, r)) ⁻¹' endpointSection G D x)

private theorem endpointSectionMass_eq (ρ : Measure ℝ) {m : ℕ} {G : Set (Fin m → ℝ)}
    (D : Set ℝ) (x : ℝ) {r : Fin m → ℝ} (hr : r ∈ G) :
    endpointSectionMass ρ G D x r =
      ρ.real (D ∩ Set.Ioc (x - ∑ i, r i) (x - ∑ i, r i + 1)) := by
  unfold endpointSectionMass
  congr 1
  ext a
  simp only [Set.mem_preimage, endpointSection, Set.mem_ofPred_eq, hr, true_and,
    Set.mem_inter_iff, Set.mem_Ioc]
  constructor <;> rintro ⟨hD, hlo, hhi⟩ <;> exact ⟨hD, by linarith, by linarith⟩

private theorem integrable_endpointSectionMass (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {m : ℕ} {G : Set (Fin m → ℝ)} {D : Set ℝ} (hG : MeasurableSet G)
    (hD : MeasurableSet D) (x : ℝ) :
    Integrable (endpointSectionMass ρ G D x) (Measure.pi fun _ : Fin m => ρ) := by
  refine Integrable.of_bound (f := endpointSectionMass ρ G D x) ?_ 1 ?_
  · exact (measurable_measure_prodMk_right (μ := ρ)
      (measurableSet_endpointSection hG hD x)).ennreal_toReal.aestronglyMeasurable
  · exact Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (show 0 ≤ endpointSectionMass ρ G D x r from measureReal_nonneg)]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Integration over the last coordinate gives the endpoint probability for any measurable
restriction on the residual and on the last coordinate. -/
private theorem integral_last_window (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {m : ℕ}
    {G : Set (Fin m → ℝ)} {D : Set ℝ} (hG : MeasurableSet G) (hD : MeasurableSet D)
    (x : ℝ) :
    (Measure.pi fun _ : Fin (m + 1) => ρ).real
        {z | (fun i : Fin m => z i.castSucc) ∈ G ∧ z (Fin.last m) ∈ D ∧
          (∑ i, z i) ∈ Set.Ioc x (x + 1)} =
      ∫ r : Fin m → ℝ, endpointSectionMass ρ G D x r
        ∂(Measure.pi fun _ : Fin m => ρ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have hS := measurableSet_endpointSection hG hD x
  have hpre : e ⁻¹' endpointSection G D x =
      {z | (fun i : Fin m => z i.castSucc) ∈ G ∧ z (Fin.last m) ∈ D ∧
        (∑ i, z i) ∈ Set.Ioc x (x + 1)} := by
    ext z
    change ((fun i => z ((Fin.last m).succAbove i)) ∈ G ∧ z (Fin.last m) ∈ D ∧
      (z (Fin.last m) + ∑ i, z ((Fin.last m).succAbove i)) ∈ Set.Ioc x (x + 1)) ↔ _
    rw [Fin.succAbove_last]
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_castSucc, add_comm (z (Fin.last m))]
  rw [← hpre, measureReal_def,
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) (Fin.last m)).measure_preimage
      hS.nullMeasurableSet, Measure.prod_apply_symm hS]
  exact (integral_toReal (measurable_measure_prodMk_right hS).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm

/-- At a fixed endpoint, split the sum event by the cutoff for the largest step.
The lower bound uses disjoint strict-maximum cells. For the upper bound, the
cost of the exceptional residual is its probability times the window comparison. -/
theorem window_sum_bounds (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {m : ℕ}
    (x b t η K : ℝ) (hbt : b + t ≤ x) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hK : 0 ≤ K)
    (hnear : ∀ s : ℝ, |s| ≤ t →
      |ρ.real (Set.Ioc (x - s) (x - s + 1)) / ρ.real (Set.Ioc x (x + 1)) - 1| ≤ η)
    (hfar : ∀ u : ℝ, b - 1 ≤ u →
      ρ.real (Set.Ioc u (u + 1)) ≤ K * ρ.real (Set.Ioc x (x + 1)))
    (htight : (Measure.pi fun _ : Fin m => ρ).real {r | t < |∑ i, r i|} ≤ η)
    (hmax : (m : ℝ) * ρ.real (Set.Ioi b) ≤ η)
    (hwin : 0 < ρ.real (Set.Ioc x (x + 1)))
    (hsmall : (Measure.pi fun _ : Fin (m + 1) => ρ).real
      {z | (∑ i, z i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, z i ≤ b} ≤
        η * (((m + 1 : ℕ) : ℝ) * ρ.real (Set.Ioc x (x + 1)))) :
    |(Measure.pi fun _ : Fin (m + 1) => ρ).real {z | (∑ i, z i) ∈ Set.Ioc x (x + 1)} /
      (((m + 1 : ℕ) : ℝ) * ρ.real (Set.Ioc x (x + 1))) - 1| ≤ (3 + K) * η := by
  classical
  let P : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ => ρ
  let R : Measure (Fin m → ℝ) := Measure.pi fun _ => ρ
  let H : Set (Fin m → ℝ) := {r | t < |∑ i, r i|}
  let G : Set (Fin m → ℝ) := {r | |∑ i, r i| ≤ t ∧ ∀ i, r i ≤ b}
  let w := ρ.real (Set.Ioc x (x + 1))
  let N : ℝ := (m + 1 : ℕ)
  let E : Set (Fin (m + 1) → ℝ) := {z | (∑ i, z i) ∈ Set.Ioc x (x + 1)}
  let J : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := fun i => {z | z ∈ E ∧ b < z i}
  have hw : 0 < w := hwin
  have hN : 0 < N := by positivity
  have hsum₀ : Measurable (fun r : Fin m → ℝ => ∑ i, r i) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  have hsum : Measurable (fun r : Fin m → ℝ => |∑ i, r i|) := by
    simpa only [Real.norm_eq_abs] using hsum₀.norm
  have hH : MeasurableSet H := measurableSet_lt measurable_const hsum
  have hG : MeasurableSet G := (measurableSet_le hsum measurable_const).inter
    ((MeasurableSet.iInter fun i : Fin m =>
      measurableSet_le (measurable_pi_apply i) (measurable_const (a := b))).congr
      (by ext r; simp only [Set.mem_iInter]; rfl))
  have hGc : R.real Gᶜ ≤ 2 * η := by
    have hsub : Gᶜ ⊆ H ∪ {r | ∃ i, b < r i} := by
      intro r hr
      by_cases h : |∑ i, r i| ≤ t
      · apply Or.inr
        by_contra! hh
        exact hr ⟨h, fun i => le_of_not_gt (fun hi => hh ⟨i, hi⟩)⟩
      · exact Or.inl (lt_of_not_ge h)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
      linarith [real_pi_exists_gt_le ρ m b, htight]))
  have hGmass : 1 - 2 * η ≤ R.real G := by
    rw [measureReal_compl hG, probReal_univ] at hGc
    linarith
  have hnear' (s : ℝ) (hs : |s| ≤ t) :
      (1 - η) * w ≤ ρ.real (Set.Ioc (x - s) (x - s + 1)) ∧
      ρ.real (Set.Ioc (x - s) (x - s + 1)) ≤ (1 + η) * w := by
    have he := abs_le.mp (hnear s hs)
    exact ⟨(le_div_iff₀ hw).mp (by linarith [he.1]),
      (div_le_iff₀ hw).mp (by linarith [he.2])⟩
  have hlower : (1 - 3 * η) * (N * w) ≤ P.real E := by
    have hstrict : ∀ r ∈ Set.univ ∩ G, ∀ a : ℝ, a + ∑ i, r i ∈ Set.Ioc x (x + 1) →
        ∀ j : Fin m, r j < a := by
      intro r hr a ha j
      have h₁ := hr.2.2 j
      have h₂ := (le_abs_self (∑ i, r i)).trans hr.2.1
      exact lt_of_le_of_lt h₁ (by linarith [ha.1])
    have hcell := ArmendarizLoulakis.al_cells_le_map_event ρ MeasurableSet.univ hG x
    rw [ArmendarizLoulakis.al_cell_last_eq_endSet _ _ _ hstrict] at hcell
    let f := endpointSectionMass ρ G Set.univ x
    have hbound : (1 - η) * w * R.real G ≤ ∫ r, f r ∂R := by
      rw [mul_comm ((1 - η) * w), ← smul_eq_mul, ← integral_indicator_const _ hG]
      apply integral_mono ((integrable_const _).indicator hG)
        (integrable_endpointSectionMass ρ hG MeasurableSet.univ x)
      intro r
      by_cases hr : r ∈ G
      · rw [Set.indicator_of_mem hr]
        simpa [f, endpointSectionMass_eq ρ Set.univ x hr] using (hnear' _ hr.1).1
      · rw [Set.indicator_of_notMem hr]
        exact measureReal_nonneg
    have hcell' : N * (∫ r, f r ∂R) ≤ P.real E := by
      rw [show (∫ r, f r ∂R) = _ from
        (integral_last_window ρ hG MeasurableSet.univ x).symm]
      simpa [P, E, N, ArmendarizLoulakis.alEndSet,
        ArmendarizLoulakis.al_residual_last, measureReal_def] using hcell
    calc
      _ ≤ N * ((1 - η) * w * R.real G) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hGmass (mul_nonneg (sub_nonneg.mpr hη1) hw.le)) hN.le)
        have he : 1 - 3 * η ≤ (1 - η) * (1 - 2 * η) := by nlinarith
        convert mul_le_mul_of_nonneg_right he (mul_nonneg hN.le hw.le) using 1
        ring
      _ ≤ N * (∫ r, f r ∂R) := mul_le_mul_of_nonneg_left hbound hN.le
      _ ≤ _ := hcell'
  have hlast : P.real (J (Fin.last m)) ≤ (1 + η) * w + K * w * η := by
    have hmass := integral_last_window ρ (MeasurableSet.univ (α := Fin m → ℝ))
      (measurableSet_Ioi (a := b)) x
    simp only [Set.mem_univ, true_and] at hmass
    change P.real {z | z ∈ E ∧ b < z (Fin.last m)} ≤ _
    rw [show {z | z ∈ E ∧ b < z (Fin.last m)} =
      {z | z (Fin.last m) ∈ Set.Ioi b ∧ (∑ i, z i) ∈ Set.Ioc x (x + 1)} from
        Set.ext fun _ => and_comm]
    change (Measure.pi fun _ : Fin (m + 1) => ρ).real _ ≤ _
    rw [hmass]
    refine (integral_mono
      (integrable_endpointSectionMass ρ MeasurableSet.univ measurableSet_Ioi x)
      ((integrable_const ((1 + η) * w)).add ((integrable_const (K * w)).indicator hH))
      ?_).trans ?_
    · intro r
      let u := x - ∑ i, r i
      rw [endpointSectionMass_eq ρ _ _ (Set.mem_univ r)]
      change ρ.real (Set.Ioi b ∩ Set.Ioc u (u + 1)) ≤
        (1 + η) * w + H.indicator (fun _ => K * w) r
      by_cases hr : r ∈ H
      · rw [Set.indicator_of_mem hr]
        have hbound : ρ.real (Set.Ioi b ∩ Set.Ioc u (u + 1)) ≤ K * w := by
          by_cases hu : b - 1 ≤ u
          · exact (measureReal_mono Set.inter_subset_right).trans (hfar u hu)
          · rw [show Set.Ioi b ∩ Set.Ioc u (u + 1) = ∅ by
                  apply Set.eq_empty_iff_forall_notMem.mpr
                  rintro a ⟨ha, ha'⟩
                  linarith [Set.mem_Ioi.mp ha, ha'.2], measureReal_empty]
            positivity
        linarith [mul_nonneg (show 0 ≤ 1 + η by linarith) hw.le]
      · rw [Set.indicator_of_notMem hr, add_zero]
        exact (measureReal_mono Set.inter_subset_right).trans
          (hnear' _ (le_of_not_gt hr)).2
    · change (∫ r, (1 + η) * w + H.indicator (fun _ => K * w) r ∂R) ≤ _
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hH),
        integral_const, probReal_univ, one_smul, integral_indicator_const _ hH, smul_eq_mul]
      rw [mul_comm (R.real H)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htight (mul_nonneg hK hw.le))
  have heq (i : Fin (m + 1)) : P.real (J i) = P.real (J (Fin.last m)) := by
    let e := Equiv.swap i (Fin.last m)
    have hpre : (fun z : Fin (m + 1) → ℝ => z ∘ e) ⁻¹' J (Fin.last m) = J i := by
      ext z
      change ((∑ j, z (e j)) ∈ Set.Ioc x (x + 1) ∧ b < z (e (Fin.last m))) ↔ _
      rw [Equiv.sum_comp e z]
      simp [J, E, e]
    have hmeas : MeasurableSet (J (Fin.last m)) :=
      (measurableSet_Ioc.preimage
        (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)).inter
        (measurableSet_lt measurable_const (measurable_pi_apply _))
    rw [← hpre]
    exact congrArg ENNReal.toReal
      ((ArmendarizLoulakis.al_measurePreserving_pi_perm ρ e).measure_preimage
        hmeas.nullMeasurableSet)
  have hu : P.real E ≤ η * (N * w) + N * ((1 + η) * w + K * w * η) := by
    let E₀ : Set (Fin (m + 1) → ℝ) := {z | z ∈ E ∧ ∀ i, z i ≤ b}
    have hcover : E ⊆ E₀ ∪ ⋃ i, J i := by
      intro z hz
      by_cases hb : ∀ i, z i ≤ b
      · exact Or.inl ⟨hz, hb⟩
      · obtain ⟨i, hi⟩ := not_forall.mp hb
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hz, lt_of_not_ge hi⟩)
    have hJ := measureReal_iUnion_fintype_le (μ := P) J
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hJ
    exact (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans
      (add_le_add hsmall (hJ.trans (mul_le_mul_of_nonneg_left hlast hN.le))))
  change |P.real E / (N * w) - 1| ≤ _
  have hden : 0 < N * w := mul_pos hN hw
  rw [abs_le]
  constructor
  · have hl := (le_div_iff₀ hden).mpr hlower
    linarith [mul_nonneg hK hη]
  · have hu' : P.real E ≤ (1 + (2 + K) * η) * (N * w) := hu.trans_eq (by ring)
    have hr := (div_le_iff₀ hden).mpr hu'
    linarith



/-- If the atom exponent is below three, the nonnegative step law has infinite second moment. -/
theorem not_integrable_sq_of_index_lt_two {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {θ : ℝ} {L : ℝ → ℝ} (hν : IsLocalRegVaryStepLaw ν θ L) (hθ : θ < 2) :
    ¬ Integrable (fun k : ℤ => (k : ℝ) ^ 2) ν := by
  intro hsq
  have hs : Summable (fun k : ℤ => ν.real {k} * (k : ℝ) ^ 2) := by
    have h := hsq
    rw [← ν.sum_smul_dirac] at h
    simpa only [measureReal_def, Real.norm_of_nonneg (sq_nonneg _)] using h.summable_of_dirac
  have hn : Summable (fun k : ℕ => ν.real {(k : ℤ)} * (((k : ℤ) : ℝ)) ^ 2) := hs.comp_injective (i := fun k : ℕ => (k : ℤ)) Int.ofNat_injective
  let q := (3 + (1 + θ)) / 2
  have hq : 1 + θ < q := by dsimp [q]; linarith
  have hq3 : q < 3 := by dsimp [q]; linarith
  have hL := ((SlowVariation.slow_rpow_mul_tendsto_atTop hν.measurable
    (fun x hx => (hν.pos x hx).le) hν.slowlyVarying (sub_pos.mpr hq)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hbound : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (2 - q) ≤ ν.real {(k : ℤ)} * (k : ℝ) ^ 2 := by
    filter_upwards [hL, atom_power_transfer ν (q := q) hν.pos hν.local_asymp,
      eventually_gt_atTop (0 : ℕ)] with k hk htransfer hk0
    have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hlow : 1 ≤ (k : ℝ) ^ q * ν.real {(k : ℤ)} := by
      exact (show 1 ≤ (1 / 2 : ℝ) * ((k : ℝ) ^ (q - (1 + θ)) * L k) by
        change 2 ≤ (k : ℝ) ^ (q - (1 + θ)) * L k at hk
        linarith).trans htransfer.1
    rw [Real.rpow_sub hkp, Real.rpow_two]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hkp q)).mpr
    calc
      _ = 1 * (k : ℝ) ^ 2 := by ring
      _ ≤ ((k : ℝ) ^ q * ν.real {(k : ℤ)}) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
      _ = _ := by ring
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ (2 - q)) := by
    apply hn.of_norm_bounded_eventually_nat
    filter_upwards [hbound] with k hk
    simpa only [Int.cast_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] using hk
  linarith [Real.summable_nat_rpow.mp hsum]

/-- A positive moment of order below the tail index is finite. -/
theorem nonnegative_moment_of_local {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {θ p : ℝ} {L : ℝ → ℝ} (hν : IsLocalRegVaryStepLaw ν θ L)
    (hp : 0 < p) (hpt : p < θ) :
    Integrable (fun k : ℤ => (max (k : ℝ) 0) ^ p) ν :=
  integrable_positive_rpow_of_local ν hp (by linarith) hν.pos hν.measurable hν.slowlyVarying
    hν.local_asymp

/-- A positive moment bounds the right tail of any translate. -/
theorem translated_tail_le_of_moment {ν : Measure ℤ} [IsProbabilityMeasure ν] {m p : ℝ}
    (hm : 0 ≤ m) (hp : 0 ≤ p) (hint : Integrable (fun k : ℤ => (max (k : ℝ) 0) ^ p) ν)
    {H : ℝ} (hH : 0 < H) :
    (ν.map (fun k : ℤ => (k : ℝ) + (-m))).real (Ioi H) ≤
      (∫ k : ℤ, (max (k : ℝ) 0) ^ p ∂ν) / H ^ p := by
  rw [translatedStepLaw_real_Ioi, le_div_iff₀ (Real.rpow_pos_of_pos hH p), mul_comm]
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg (μ := ν) (f := fun k : ℤ => (max (k : ℝ) 0) ^ p)
    (ae_of_all _ fun k => Real.rpow_nonneg (le_max_right (k : ℝ) 0) p) hint (H ^ p))
  apply mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.rpow_nonneg hH.le p)
  intro k hk
  change H - -m < (k : ℝ) at hk
  exact Real.rpow_le_rpow hH.le (by linarith [le_max_left (k : ℝ) 0]) hp

end

end BiconditionedTreesMaps.Condensation
