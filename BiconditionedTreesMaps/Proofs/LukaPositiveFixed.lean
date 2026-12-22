module

public import BiconditionedTreesMaps.Proofs.CondensationBasic
public import BiconditionedTreesMaps.Defs.WalksIIRegimes
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Regular variation estimates for bounded nonleaf lengths. -/

@[expose] public section

set_option autoImplicit false

open BGW.Analysis.RegularVariation Filter Set
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace BiconditionedTreesMaps.LukaPositive

/-- A regularly varying weight at any positive fraction of an endpoint
is bounded by a fixed multiple of the endpoint weight. -/
theorem regularlyVarying_bounded_interval {a : ℕ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hrv : RegularlyVaryingSeq (-β) a) (ha : ∀ᶠ n in atTop, 0 < a n)
    {d : ℝ} (hd : d ∈ Ioc 0 1) :
    ∃ B > 0, ∀ᶠ x : ℕ in atTop, ∀ k : ℕ, d * (x : ℝ) ≤ k → k ≤ x → a k ≤ B * a x := by
  obtain ⟨L, hLpos, hLm, hL, hrat⟩ :=
    Condensation.exists_slowlyVarying_of_regularlyVaryingSeq hβ hrv ha
  obtain ⟨X, hX⟩ := SlowVariation.slow_uniform_convergence hLm
    (fun x hx => (hLpos x hx).le) hL hd.1 hd.2 (ε := 1) one_pos
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((hrat.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2))))
  let B := 8 / d ^ β
  have hdβ := Real.rpow_pos_of_pos hd.1 β
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  have hxTop : Tendsto (fun x : ℕ => d * (x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd.1
  filter_upwards [eventually_gt_atTop (0 : ℕ), hxTop.eventually_ge_atTop (M : ℝ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop X, eventually_ge_atTop M]
    with x hx hMx hxX hxM k hk hkx
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hk' : (0 : ℝ) < k := (mul_pos hd.1 hx').trans_le hk
  have hr : (k : ℝ) / x ∈ Icc d 1 :=
    ⟨(le_div_iff₀ hx').mpr hk, (div_le_one hx').mpr (Nat.cast_le.mpr hkx)⟩
  have hxk := hX x hxX ((k : ℝ) / x) hr
  rw [div_mul_cancel₀ _ hx'.ne'] at hxk
  have hLx := hLpos x hx'
  have hLk := hLpos k hk'
  have hpowx := Real.rpow_pos_of_pos hx' β
  have hpowk := Real.rpow_pos_of_pos hk' β
  have haLx := (lt_div_iff₀ (div_pos hLx hpowx)).mp (hM x hxM).1
  have haLk := (div_lt_iff₀ (div_pos hLk hpowk)).mp
    (hM k (Nat.cast_le.mp (hMx.trans hk))).2
  have hratioL : L k < 2 * L x :=
    (div_lt_iff₀ hLx).mp (by linarith [(abs_lt.mp hxk).2])
  have hrp : d ^ β * (x : ℝ) ^ β ≤ (k : ℝ) ^ β := by
    rw [← Real.mul_rpow hd.1.le hx'.le]
    exact Real.rpow_le_rpow (mul_nonneg hd.1.le hx'.le) hk hβ.le
  calc
    a k ≤ 2 * (L k / (k : ℝ) ^ β) := haLk.le
    _ ≤ 2 * ((2 * L x) / (d ^ β * (x : ℝ) ^ β)) := by
      gcongr
    _ = B * ((1 / 2) * (L x / (x : ℝ) ^ β)) := by
      dsimp [B]
      field_simp [hdβ.ne', hpowx.ne']
      ring
    _ ≤ B * a x := mul_le_mul_of_nonneg_left haLx.le (by dsimp [B]; positivity)

private theorem fixed_length_normalizer_lower (p : PMF ℕ) (m : ℕ) {β : ℝ} (hβ : 0 < β)
    (hrv : RegularlyVaryingSeq (-β) (fun n => (p n).toReal))
    (hpos : ∀ᶠ n in atTop, 0 < (p n).toReal) :
    ∃ C > (0 : ℝ), ∀ᶠ x in atTop, C * (p x).toReal ≤
      (normalizer (stepWeights p) (m + 1) x : ℝ) := by
  obtain ⟨a, ha⟩ := hpos.exists
  let C := (p a).toReal ^ m / 2
  have hC : 0 < C := by dsimp [C]; positivity
  have htop : Tendsto (fun x : ℕ => x - m * a) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k + m * a)] with x hx
    omega
  have hr := (Condensation.regularlyVaryingSeq_add_ratio (neg_lt_zero.mpr hβ) hrv hpos (m * a)).comp htop
  have hp := htop.eventually hpos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hr.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)), hp,
    eventually_ge_atTop (m * a)] with x hx hpx hxa
  change (p (x - m * a + m * a)).toReal / (p (x - m * a)).toReal < 2 at hx
  rw [Nat.sub_add_cancel hxa] at hx
  have hrat := (div_lt_iff₀ hpx).mp hx
  let v : Fin (m + 1) → ℕ := Fin.insertNth 0 (x - m * a) (fun _ => a)
  have hv : ∑ i, v i = x := by
    rw [show v = _ from rfl, Fin.sum_insertNth]
    simp [Nat.sub_add_cancel hxa]
  let b : Bridge (m + 1) x := ⟨v, hv⟩
  have hbound : (weight (stepWeights p) b : ℝ) ≤ normalizer (stepWeights p) (m + 1) x := by
    exact_mod_cast Finset.single_le_sum (f := weight (stepWeights p))
      (fun _ _ => zero_le) (Finset.mem_univ b)
  refine le_trans ?_ hbound
  have hw : (weight (stepWeights p) b : ℝ) = (p (x - m * a)).toReal * (p a).toReal ^ m := by
    simp only [weight, b, NNReal.coe_prod, stepWeights, ENNReal.coe_toNNReal_eq_toReal, v]
    rw [Fin.prod_univ_succAbove _ 0]
    simp
  rw [hw]
  dsimp only [C]
  nlinarith [mul_le_mul_of_nonneg_right hrat.le (pow_nonneg ha.le m)]

private theorem remove_pivot_injective {m x : ℕ} (g : Fin (m + 1)) :
    Function.Injective (fun a : Bridge (m + 1) x => a.val ∘ g.succAbove) := by
  intro a b hab
  have ha := a.property
  have hb := b.property
  rw [Fin.sum_univ_succAbove _ g] at ha hb
  have hsum : (∑ i, a.val (g.succAbove i)) = ∑ i, b.val (g.succAbove i) :=
    congrArg (fun v : Fin m → ℕ => ∑ i, v i) hab
  have hg : a.val g = b.val g := by omega
  apply Subtype.ext
  funext i
  exact Fin.succAboveCases (α := fun i => a.val i = b.val i) g hg (fun i => congrFun hab i) i

private theorem fixed_length_bad_mass_bound (p : PMF ℕ) {m x : ℕ}
    (hx : 0 < normalizer (stepWeights p) (m + 1) x) {B C : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hpx : 0 < (p x).toReal)
    (hlower : C * (p x).toReal ≤ (normalizer (stepWeights p) (m + 1) x : ℝ))
    (hupper : ∀ k : ℕ, (x : ℝ) / (m + 1) ≤ k → k ≤ x → (p k).toReal ≤ B * (p x).toReal)
    (T : ℕ) :
    (law (stepWeights p) (m + 1) x hx).toOuterMeasure {a | T < x - bridgeMaximum a} ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B / C) *
        (Measure.pi (fun _ : Fin m => p.toMeasure)) {v | T < ∑ i, v i} := by
  classical
  let P := law (stepWeights p) (m + 1) x hx
  let Q : Measure (Fin m → ℕ) := Measure.pi fun _ => p.toMeasure
  let D := {v : Fin m → ℕ | T < ∑ i, v i}
  let U (g : Fin (m + 1)) := {a : Bridge (m + 1) x |
    a.val g = bridgeMaximum a ∧ T < x - bridgeMaximum a}
  have hcover : {a : Bridge (m + 1) x | T < x - bridgeMaximum a} ⊆ ⋃ g, U g := by
    intro a ha
    obtain ⟨g, _, hg⟩ := Finset.sup_mem_of_nonempty
      (f := a.val) (Finset.univ_nonempty : (Finset.univ : Finset (Fin (m + 1))).Nonempty)
    exact Set.mem_iUnion.mpr ⟨g, hg, ha⟩
  have hQ (v : Fin m → ℕ) : Q {v} = ∏ i, p (v i) := by
    simp [Q, Measure.pi_singleton, PMF.toMeasure_apply_singleton]
  have hterm (g : Fin (m + 1)) (a : Bridge (m + 1) x) (ha : a ∈ U g) :
      P a ≤ ENNReal.ofReal (B / C) * Q {a.val ∘ g.succAbove} := by
    obtain ⟨hg, _⟩ := ha
    have hgx : a.val g ≤ x :=
      (Finset.single_le_sum (f := a.val) (fun i _ => Nat.zero_le _) (Finset.mem_univ g)).trans_eq a.property
    have hMx : (x : ℝ) / (m + 1) ≤ a.val g := by
      apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mpr
      have hh : x ≤ (m + 1) * a.val g := by
        calc
          x = ∑ i, a.val i := a.property.symm
          _ ≤ ∑ _ : Fin (m + 1), a.val g := Finset.sum_le_sum
            (fun i _ => (Finset.le_sup (f := a.val) (Finset.mem_univ i)).trans_eq hg.symm)
          _ = _ := by simp
      exact_mod_cast (show x ≤ a.val g * (m + 1) by rwa [Nat.mul_comm])
    have hw : (weight (stepWeights p) a : ℝ) =
        (p (a.val g)).toReal * ∏ i : Fin m, (p (a.val (g.succAbove i))).toReal := by
      simp only [weight, NNReal.coe_prod, stepWeights, ENNReal.coe_toNNReal_eq_toReal]
      exact Fin.prod_univ_succAbove _ g
    have hreal : (P a).toReal ≤ (B / C) * (Q {a.val ∘ g.succAbove}).toReal := by
      have hden : 0 < (normalizer (stepWeights p) (m + 1) x : ℝ) := NNReal.coe_pos.mpr hx
      simp only [P, law_apply, ENNReal.coe_toReal, NNReal.coe_div, hw, hQ, ENNReal.toReal_prod,
        Function.comp_apply]
      apply (div_le_iff₀ hden).mpr
      have hb₀ : 0 ≤ ∏ i : Fin m, (p (a.val (g.succAbove i))).toReal :=
        Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      calc
        _ ≤ (B * (p x).toReal) * ∏ i : Fin m, (p (a.val (g.succAbove i))).toReal :=
          mul_le_mul_of_nonneg_right (hupper _ hMx hgx) hb₀
        _ = B / C * (∏ i : Fin m, (p (a.val (g.succAbove i))).toReal) * (C * (p x).toReal) := by
          field_simp [hC.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hlower (mul_nonneg (div_nonneg hB.le hC.le) hb₀)
    have hf := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_toReal (P.apply_ne_top _),
      ENNReal.ofReal_mul (div_nonneg hB.le hC.le),
      ENNReal.ofReal_toReal (measure_ne_top Q _)] at hf
    exact hf
  have hU (g : Fin (m + 1)) : P.toOuterMeasure (U g) ≤ ENNReal.ofReal (B / C) * Q D := by
    rw [PMF.toOuterMeasure_apply, ← Measure.tsum_indicator_apply_singleton Q D MeasurableSet.of_discrete,
      ← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' a : Bridge (m + 1) x, ENNReal.ofReal (B / C) *
          D.indicator (fun v => Q {v}) (a.val ∘ g.succAbove) := by
        apply ENNReal.tsum_le_tsum
        intro a
        by_cases ha : a ∈ U g
        · have hz : a.val ∘ g.succAbove ∈ D := by
            have hh := a.property
            rw [Fin.sum_univ_succAbove _ g, ha.1] at hh
            change T < ∑ i, a.val (g.succAbove i)
            have ht := ha.2
            omega
          simp only [Set.indicator_of_mem ha, Set.indicator_of_mem hz]
          exact hterm g a ha
        · simp only [Set.indicator_of_notMem ha, zero_le]
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (remove_pivot_injective (x := x) g)
        (fun v => ENNReal.ofReal (B / C) * D.indicator (fun k => Q {k}) v)
  calc
    _ ≤ P.toOuterMeasure (⋃ g, U g) := measure_mono hcover
    _ ≤ ∑' g, P.toOuterMeasure (U g) := measure_iUnion_le _
    _ ≤ _ := by
      calc
        _ ≤ ∑' _ : Fin (m + 1), ENNReal.ofReal (B / C) * Q D := ENNReal.tsum_le_tsum hU
        _ = _ := by simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Q, D, mul_assoc]

/-- For a fixed number of increments and a diverging endpoint, the sum of
all increments other than a maximum is tight. -/
theorem tendsto_bad_of_fixed_length_control {w : ℕ → ℝ≥0} {ρ : ℝ≥0}
    (bd : BoundaryStep w ρ) {β : ℝ} (ht : CondensationTail w ρ β)
    {m : ℕ} {x : ℕ → ℕ} (hx : Tendsto x atTop atTop)
    (h : ∀ j, 0 < normalizer w (m + 1) (x j))
    (Bad : ∀ j, Set (Bridge (m + 1) (x j)))
    (hBad : ∀ T : ℕ, ∀ᶠ j in atTop, Bad j ⊆ {a | T < x j - bridgeMaximum a}) :
    Tendsto (fun j => (law w (m + 1) (x j) (h j)).toOuterMeasure (Bad j)) atTop (𝓝 0) := by
  let p := bd.law
  have ha := Condensation.bd_law_eventually_pos bd ht
  have hrv := Condensation.bd_law_regularlyVarying bd ht
  have hβ : 0 < β := zero_lt_two.trans ht.1
  obtain ⟨B, hB, hhigh⟩ := regularlyVarying_bounded_interval hβ hrv ha
    (d := 1 / ((m : ℝ) + 1)) ⟨by positivity, (div_le_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  obtain ⟨C, hC, hlow⟩ := fixed_length_normalizer_lower p m hβ hrv ha
  have hnorm (j : ℕ) : 0 < normalizer (stepWeights p) (m + 1) (x j) :=
    (normalizer_stepWeights_normalizedTiltStepLaw_pos_iff w zero_lt_one bd.radius_pos
      bd.mass_ne_zero bd.mass_ne_top _ _).mpr (h j)
  let Q : Measure (Fin m → ℕ) := Measure.pi fun _ => p.toMeasure
  let D (T : ℕ) := {v : Fin m → ℕ | T < ∑ i, v i}
  have hD : Tendsto (fun T => Q (D T)) atTop (𝓝 0) := by
    have hAnti : Antitone D := fun _ _ hab _ h => lt_of_le_of_lt hab h
    have ht := tendsto_measure_iInter_atTop (μ := Q)
      (fun T => (MeasurableSet.of_discrete : MeasurableSet (D T)).nullMeasurableSet)
      hAnti ⟨0, measure_ne_top Q _⟩
    have he : (⋂ T, D T) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hv' := Set.mem_iInter.mp hv (∑ i, v i)
      exact (lt_irrefl _) (show (∑ i, v i) < ∑ i, v i from hv')
    rw [he, measure_empty] at ht
    exact ht.congr (fun _ => rfl)
  have hDT := ENNReal.Tendsto.const_mul hD
    (a := ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B / C))
    (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top))
  rw [mul_zero] at hDT
  rw [ENNReal.tendsto_nhds_zero] at hDT ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := (hDT ε hε).exists
  filter_upwards [hBad T, hx.eventually ha, hx.eventually hlow, hx.eventually hhigh]
    with j hj hjp hjl hju
  rw [← weightedLaw_normalizedTilt w zero_lt_one bd.radius_pos bd.mass_ne_zero bd.mass_ne_top
    (m + 1) (x j) (h j)]
  refine ((measure_mono hj).trans ?_).trans hT
  exact fixed_length_bad_mass_bound p (hnorm j) hB hC hjp hjl
    (fun k hk hk' => hju k (by rwa [mul_comm (1 / ((m : ℝ) + 1)), mul_one_div]) hk') T

end BiconditionedTreesMaps.LukaPositive
