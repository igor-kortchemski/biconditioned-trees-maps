module

public import BiconditionedTreesMaps.Proofs.LukaBulkCompression

/-! Tilted moments after affine support compression. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability BGW.Probability.BridgeConvergence
open Filter
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps.LukaBulk

open BulkLLT

namespace LatticeCompression

variable {w : ℕ → ℝ≥0} (c : LatticeCompression w)

private lemma supportRange (f : ℕ → ℝ) (hf : ∀ k, f k ≠ 0 → 0 < w k) :
    Function.support f ⊆ Set.range (fun j => c.i + c.h * j) := by
  intro k hk
  obtain ⟨j, hj⟩ := c.hform k (hf k hk)
  exact ⟨j, hj.symm⟩

private lemma tsum_compress (f : ℕ → ℝ) (hf : ∀ k, f k ≠ 0 → 0 < w k) :
    (∑' j, f (c.i + c.h * j)) = ∑' k, f k := by
  apply Function.Injective.tsum_eq _ (supportRange c f hf)
  intro a b hab
  exact Nat.mul_left_cancel c.hh (Nat.add_left_cancel hab)

private lemma summable_compressed {b : ℝ} (hb : InteriorTilt w b) :
    Summable (fun j => (c.u j : ℝ) * (b ^ c.h) ^ j) := by
  have hs := summable_weight_pow w hb.1 hb.2
  have hi : Function.Injective (fun j => c.i + c.h * j) := by
    intro a b hab
    exact Nat.mul_left_cancel c.hh (Nat.add_left_cancel hab)
  have hc := (hs.comp_injective hi).mul_left (b ^ c.i)⁻¹
  apply hc.congr
  intro j
  simp only [Function.comp_def, c.hu, pow_add, pow_mul]
  field_simp [pow_ne_zero c.i hb.1.ne']

/-- Positive interior tilts descend to the compressed weights. -/
theorem interiorTilt_pow {b : ℝ} (hb : InteriorTilt w b) : InteriorTilt c.u (b ^ c.h) := by
  obtain ⟨r, hbr, hr⟩ := exists_between_lt_weightRadius w hb.1 hb.2
  have hr0 : 0 < r := hb.1.trans hbr
  have hpow : b ^ c.h < r ^ c.h := pow_lt_pow_left₀ hbr hb.1.le c.hh.ne'
  have hs := summable_compressed c ⟨hr0, hr⟩
  have hrle : ENNReal.ofReal (r ^ c.h) ≤ weightRadius c.u := by
    let q : ℝ≥0 := ⟨r ^ c.h, pow_nonneg hr0.le _⟩
    have hnorm : Summable (fun n => ‖(FormalMultilinearSeries.ofScalars ℂ
        fun k => (c.u k : ℂ)) n‖ * (q : ℝ) ^ n) := by
      convert hs using 1
      funext n
      simp only [FormalMultilinearSeries.ofScalars_norm, q, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      change (c.u n : ℝ) * (r ^ c.h) ^ n = (c.u n : ℝ) * (r ^ c.h) ^ n
      rfl
    have hle := FormalMultilinearSeries.le_radius_of_summable _ hnorm
    have hq : (q : ℝ≥0∞) = ENNReal.ofReal (r ^ c.h) := by
      exact (ENNReal.ofReal_coe_nnreal (p := ⟨r ^ c.h, pow_nonneg hr0.le _⟩)).symm
    rw [← hq]
    exact hle
  refine ⟨pow_pos hb.1 _, (ENNReal.ofReal_lt_ofReal_iff (pow_pos hr0 _)).mpr hpow |>.trans_le hrle⟩

private lemma summable_compressed_moment {b : ℝ} (hb : InteriorTilt w b) (p : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ p * (c.u j : ℝ) * (b ^ c.h) ^ j) := by
  exact summable_weight_pow_mul_pow c.u p (pow_pos hb.1 _) (interiorTilt_pow c hb).2

private lemma mass_pow {b : ℝ} (_hb : InteriorTilt w b) :
    (∑' k : ℕ, (w k : ℝ) * b ^ k) = b ^ c.i *
      ∑' j : ℕ, (c.u j : ℝ) * (b ^ c.h) ^ j := by
  rw [← tsum_compress c (fun k => (w k : ℝ) * b ^ k) (fun k hk =>
    pos_iff_ne_zero.mpr fun hw => hk (by simp [hw]))]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [c.hu, pow_add, pow_mul]
  ring

private lemma firstMoment_pow {b : ℝ} (hb : InteriorTilt w b) :
    (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * b ^ k) = b ^ c.i *
      ((c.i : ℝ) * (∑' j : ℕ, (c.u j : ℝ) * (b ^ c.h) ^ j) +
        c.h * ∑' j : ℕ, (j : ℝ) * (c.u j : ℝ) * (b ^ c.h) ^ j) := by
  rw [← tsum_compress c (fun k => (k : ℝ) * (w k : ℝ) * b ^ k) (fun k hk =>
    pos_iff_ne_zero.mpr fun hw => hk (by simp [hw]))]
  rw [show (fun j : ℕ => ((c.i + c.h * j : ℕ) : ℝ) * (w (c.i + c.h * j) : ℝ) *
      b ^ (c.i + c.h * j)) = (fun j : ℕ => b ^ c.i *
        ((c.i : ℝ) * ((c.u j : ℝ) * (b ^ c.h) ^ j) +
          c.h * ((j : ℝ) * (c.u j : ℝ) * (b ^ c.h) ^ j))) from
    funext fun j => by simp only [c.hu, Nat.cast_add, Nat.cast_mul, pow_add, pow_mul]; ring]
  have hs0 := summable_compressed c hb
  have hs1 : Summable (fun j : ℕ => (j : ℝ) * (c.u j : ℝ) * (b ^ c.h) ^ j) := by
    convert summable_compressed_moment c hb 1 using 1; simp only [pow_one]
  rw [tsum_mul_left, (hs0.mul_left (c.i : ℝ)).tsum_add (hs1.mul_left (c.h : ℝ)),
    tsum_mul_left, tsum_mul_left]

private lemma secondMoment_pow {b : ℝ} (hb : InteriorTilt w b) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * (w k : ℝ) * b ^ k) = b ^ c.i *
      ((c.i : ℝ) ^ 2 * (∑' j : ℕ, (c.u j : ℝ) * (b ^ c.h) ^ j) +
        2 * (c.i : ℝ) * c.h * (∑' j : ℕ, (j : ℝ) * (c.u j : ℝ) * (b ^ c.h) ^ j) +
        (c.h : ℝ) ^ 2 * ∑' j : ℕ, (j : ℝ) ^ 2 * (c.u j : ℝ) * (b ^ c.h) ^ j) := by
  rw [← tsum_compress c (fun k => (k : ℝ) ^ 2 * (w k : ℝ) * b ^ k) (fun k hk =>
    pos_iff_ne_zero.mpr fun hw => hk (by simp [hw]))]
  rw [show (fun j : ℕ => ((c.i + c.h * j : ℕ) : ℝ) ^ 2 * (w (c.i + c.h * j) : ℝ) *
      b ^ (c.i + c.h * j)) = (fun j : ℕ => b ^ c.i *
        ((c.i : ℝ) ^ 2 * ((c.u j : ℝ) * (b ^ c.h) ^ j) +
          (2 * (c.i : ℝ) * c.h * ((j : ℝ) * (c.u j : ℝ) * (b ^ c.h) ^ j) +
            (c.h : ℝ) ^ 2 * ((j : ℝ) ^ 2 * (c.u j : ℝ) * (b ^ c.h) ^ j)))) from
    funext fun j => by simp only [c.hu, Nat.cast_add, Nat.cast_mul, pow_add, pow_mul]; ring]
  have hs0 := summable_compressed c hb
  have hs1 : Summable (fun j : ℕ => (j : ℝ) * (c.u j : ℝ) * (b ^ c.h) ^ j) := by
    convert summable_compressed_moment c hb 1 using 1; simp only [pow_one]
  have hs2 := summable_compressed_moment c hb 2
  rw [tsum_mul_left, (hs0.mul_left ((c.i : ℝ) ^ 2)).tsum_add
    ((hs1.mul_left (2 * (c.i : ℝ) * c.h)).add (hs2.mul_left ((c.h : ℝ) ^ 2))),
    (hs1.mul_left (2 * (c.i : ℝ) * c.h)).tsum_add (hs2.mul_left ((c.h : ℝ) ^ 2)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left]
  ring

/-- Mean after affine support compression. -/
theorem tiltMean_pow {b : ℝ} (hb : InteriorTilt w b) :
    tiltMean c.u (b ^ c.h) = (tiltMean w b - c.i) / c.h := by
  have hw : ∃ k, 0 < w k := by
    obtain ⟨k, hk⟩ := exists_pos_weight_of_weightSpanOne c.hspan
    exact ⟨c.i + c.h * k, by simpa [c.hu] using hk⟩
  have hA : 0 < ∑' k : ℕ, (w k : ℝ) * b ^ k := by
    rw [← weightPGF_re_eq_tsum]
    exact weightPGF_re_pos w hb.1 hb.2 hw
  have hmass := mass_pow c hb
  have hfirst := firstMoment_pow c hb
  rw [tiltMean, tiltMean, hmass, hfirst]
  have hb0 : b ^ c.i ≠ 0 := pow_ne_zero _ hb.1.ne'
  have hh : (c.h : ℝ) ≠ 0 := by exact_mod_cast c.hh.ne'
  have hAU : 0 < ∑' j : ℕ, (c.u j : ℝ) * (b ^ c.h) ^ j := by
    have hpos := hA
    rw [hmass] at hpos
    exact (mul_pos_iff_of_pos_left (pow_pos hb.1 _)).mp hpos
  field_simp [hAU.ne', hb0, hh]
  ring

/-- Raw second moment after affine support compression. -/
theorem tiltedRawSecond_pow {b : ℝ} (hb : InteriorTilt w b) :
    tiltedRawSecond c.u (b ^ c.h) =
      (tiltedRawSecond w b - 2 * c.i * tiltMean w b + (c.i : ℝ) ^ 2) / (c.h : ℝ) ^ 2 := by
  have hw : ∃ k, 0 < w k := by
    obtain ⟨k, hk⟩ := exists_pos_weight_of_weightSpanOne c.hspan
    exact ⟨c.i + c.h * k, by simpa [c.hu] using hk⟩
  have hA : 0 < ∑' k : ℕ, (w k : ℝ) * b ^ k := by
    rw [← weightPGF_re_eq_tsum]
    exact weightPGF_re_pos w hb.1 hb.2 hw
  have hmass := mass_pow c hb
  have hfirst := firstMoment_pow c hb
  have hsecond := secondMoment_pow c hb
  simp only [tiltedRawSecond, tiltMean, weightPGF_re_eq_tsum]
  rw [hmass, hfirst, hsecond]
  have hb0 : b ^ c.i ≠ 0 := pow_ne_zero _ hb.1.ne'
  have hh : (c.h : ℝ) ≠ 0 := by exact_mod_cast c.hh.ne'
  have hAU : 0 < ∑' j : ℕ, (c.u j : ℝ) * (b ^ c.h) ^ j := by
    have hpos := hA
    rw [hmass] at hpos
    exact (mul_pos_iff_of_pos_left (pow_pos hb.1 _)).mp hpos
  field_simp [hAU.ne', hb0, hh]
  ring

/-- Variance after affine support compression. -/
theorem tiltedVariance_pow {b : ℝ} (hb : InteriorTilt w b) :
    tiltedVariance c.u (b ^ c.h) = tiltedVariance w b / (c.h : ℝ) ^ 2 := by
  unfold tiltedVariance
  rw [tiltedRawSecond_pow c hb, tiltMean_pow c hb]
  have hh : (c.h : ℝ) ≠ 0 := by exact_mod_cast c.hh.ne'
  field_simp [hh]
  ring

end LatticeCompression

end BiconditionedTreesMaps.LukaBulk
