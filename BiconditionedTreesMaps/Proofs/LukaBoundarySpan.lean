module

public import BiconditionedTreesMaps.Proofs.LukaBoundaryCompress

/-! Maximal lattice compression for nonnegative bridge increments. -/

@[expose] public section

set_option autoImplicit false

open BGW.Probability.WeightedBridge
open scoped NNReal ENNReal BigOperators

namespace BiconditionedTreesMaps.LukaBoundaryCompress

/-- Compressing by the maximal common divisor of the support differences gives span one. -/
theorem exists_compressWeights_spanOne (w : ℕ → ℝ≥0) (i : ℕ)
    (hi : 0 < w i) (hmin : ∀ k, 0 < w k → i ≤ k)
    (hmore : ∃ k, i < k ∧ 0 < w k) :
    ∃ d : ℕ, 0 < d ∧ (∀ k, 0 < w k → ∃ j, k = i + d * j) ∧
      WeightSpanOne (compressWeights w i d) := by
  obtain ⟨k₀, hk₀, hw₀⟩ := hmore
  let S : Set ℕ := {d | ∀ k, 0 < w k → d ∣ k - i}
  have h1 : 1 ∈ S := fun k _ => one_dvd (k - i)
  have hbounded : BddAbove S :=
    ⟨k₀ - i, fun _ hd => Nat.le_of_dvd (Nat.sub_pos_of_lt hk₀) (hd k₀ hw₀)⟩
  let d := sSup S
  have hdS : d ∈ S := Nat.sSup_mem ⟨1, h1⟩ hbounded
  have hd : 0 < d := le_csSup hbounded h1
  have hrepr : ∀ k, 0 < w k → ∃ j, k = i + d * j := by
    intro k hk
    obtain ⟨j, hj⟩ := hdS k hk
    exact ⟨j, by have := hmin k hk; omega⟩
  refine ⟨d, hd, hrepr, ?_⟩
  intro e a he
  have hzero : (e : ℤ) ∣ -a := by
    simpa [compressWeights] using he 0 (by simpa [compressWeights] using hi)
  have hediv : ∀ j, 0 < compressWeights w i d j → e ∣ j := by
    intro j hj
    exact Int.natCast_dvd_natCast.mp (by simpa using dvd_sub (he j hj) hzero)
  have hm : d * e ∈ S := by
    intro k hk
    obtain ⟨j, rfl⟩ := hrepr k hk
    have hj : e ∣ j := hediv j hk
    simpa using Nat.mul_dvd_mul_left d hj
  have hle : d * e ≤ d := le_csSup hbounded hm
  have hepos : 0 < e := by
    by_contra! h
    have heq : e = 0 := by omega
    obtain ⟨j, hj⟩ := hrepr k₀ hw₀
    have hdiv := hediv j (show 0 < w (i + d * j) from hj ▸ hw₀)
    simp [heq] at hdiv
    exact (ne_of_gt hk₀) (by simpa [hdiv] using hj)
  have heone : e = 1 := by
    by_contra h
    have hlt : d * 1 < d * e := Nat.mul_lt_mul_of_pos_left (by omega) hd
    exact (not_lt_of_ge hle) (by simpa using hlt)
  simp [heone]

/-- Expansion embeds the compressed bridges in the original row. -/
def expandBridgeEmbedding {n y i d : ℕ} (hd : 0 < d) :
    Bridge n y ↪ Bridge n (i * n + d * y) :=
  ⟨fun b => expandBridge b i d, by
    intro b c h
    apply Subtype.ext
    funext j
    have hj := congrArg (fun a : Bridge n (i * n + d * y) => a.val j) h
    change i + d * b.val j = i + d * c.val j at hj
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hj)⟩

private theorem mem_range_expand_of_weight_pos {w : ℕ → ℝ≥0} {n y i d : ℕ}
    (hd : 0 < d) (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j)
    (a : Bridge n (i * n + d * y)) (ha : 0 < weight w a) :
    a ∈ Set.range (expandBridgeEmbedding (n := n) (y := y) (i := i) hd) := by
  classical
  have hrepr : ∀ j : Fin n, ∃ k, a.val j = i + d * k := by
    intro j
    apply hs
    exact pos_iff_ne_zero.mpr ((Finset.prod_ne_zero_iff.mp ha.ne') j (Finset.mem_univ _))
  have hy : (i * n + d * y - i * n) / d = y := by
    rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ hd]
  let b : Bridge n y := ⟨(compressBridge a i d hrepr hd).val, by
    rw [(compressBridge a i d hrepr hd).property, hy]⟩
  exact ⟨b, Subtype.ext (expandBridge_compressBridge_val a i d hrepr hd)⟩

/-- A compatible original endpoint lies in the affine image of a compressed endpoint. -/
theorem exists_compressed_endpoint {w : ℕ → ℝ≥0} {n x i d : ℕ}
    (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j)
    (hx : 0 < normalizer w n x) :
    ∃ y : ℕ, x = i * n + d * y := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.sum_pos_iff.mp hx
  have hrepr : ∀ j : Fin n, ∃ k, a.val j = i + d * k := by
    intro j
    apply hs
    exact pos_iff_ne_zero.mpr ((Finset.prod_ne_zero_iff.mp ha.ne') j (Finset.mem_univ _))
  choose b hb using hrepr
  refine ⟨∑ j, b j, ?_⟩
  rw [← a.property]
  simp only [hb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- On an affine lattice the whole row normalizer is recovered by expansion. -/
theorem normalizer_eq_compressWeights {w : ℕ → ℝ≥0} {n i d y : ℕ}
    (hd : 0 < d) (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j) :
    normalizer w n (i * n + d * y) = normalizer (compressWeights w i d) n y := by
  classical
  let e := expandBridgeEmbedding (n := n) (y := y) (i := i) hd
  unfold normalizer
  calc
    _ = ∑ a ∈ Finset.univ.map e, weight w a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      apply nonpos_iff_eq_zero.mp
      apply not_lt.mp
      intro hp
      obtain ⟨b, hb⟩ := mem_range_expand_of_weight_pos hd hs a hp
      exact ha (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, hb⟩)
    _ = _ := by
      rw [Finset.sum_map]
      rfl

/-- The original bridge law is the image of the compressed law under affine expansion. -/
theorem map_law_expandBridge {w : ℕ → ℝ≥0} {n i d y : ℕ}
    (hd : 0 < d) (hs : ∀ k, 0 < w k → ∃ j, k = i + d * j)
    (h : 0 < normalizer w n (i * n + d * y)) :
    let hc : 0 < normalizer (compressWeights w i d) n y :=
      normalizer_eq_compressWeights hd hs ▸ h
    (law (compressWeights w i d) n y hc).map (fun b => expandBridge b i d) =
      law w n (i * n + d * y) h := by
  classical
  intro hc
  ext a
  let e := expandBridgeEmbedding (n := n) (y := y) (i := i) hd
  change ((law (compressWeights w i d) n y hc).map e) a = _
  rw [PMF.map_apply]
  by_cases ha : a ∈ Set.range e
  · obtain ⟨b, rfl⟩ := ha
    rw [tsum_eq_single b]
    · simp only [law_apply, normalizer_eq_compressWeights hd hs]
      rfl
    · intro c hcb
      exact ite_eq_right (fun hbc => hcb (e.injective hbc).symm)
  · have hz : weight w a = 0 := by
      exact nonpos_iff_eq_zero.mp (not_lt.mp (fun hp => ha (mem_range_expand_of_weight_pos hd hs a hp)))
    have hzero : ∀ b : Bridge n y, a ≠ e b := fun b hb => ha ⟨b, hb.symm⟩
    simp [hzero, hz]

end BiconditionedTreesMaps.LukaBoundaryCompress
