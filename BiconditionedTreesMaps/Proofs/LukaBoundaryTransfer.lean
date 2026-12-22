module

public import BiconditionedTreesMaps.Defs.TreesIIRegimes
public import BiconditionedTreesMaps.Proofs.LukaBoundaryCoupling
public import BiconditionedTreesMaps.Proofs.LukaBoundaryMask
public import BiconditionedTreesMaps.Proofs.LukaSmall
public import BiconditionedTreesMaps.Proofs.LukaSmallVervaatLimit
import BGW.Skorokhod.VervaatMeasurable

/-! Transfer from separated boundary bridge limits to Łukasiewicz excursions. -/

@[expose] public section

set_option autoImplicit false

open BGW BGW.Probability BGW.Probability.BridgeConvergence BGW.Skorokhod
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace BiconditionedTreesMaps

namespace LukaBoundaryTransfer

open LukaSmall LukaBoundaryCoupling

lemma lukaBridgeTotal_pos_of_compatible (θ : ℕ → ℝ≥0) {n K : ℕ}
    (hK : 1 ≤ K) (hKn : K ≤ n) (he : 0 < lukaExcursionTotal θ n K) :
    0 < lukaBridgeTotal θ n K := by
  rw [lukaBridgeTotal_eq_mul_lukaExcursionTotal]
  exact mul_pos (by exact_mod_cast (show 0 < n by omega)) he

lemma binaryMask_normalizer_pos (m K : ℕ) (hKm : K ≤ m) :
    0 < WeightedBridge.normalizer binaryMaskWeights m K := by
  classical
  rw [← sum_binaryMaskWeights_eq_normalizer]
  have hcard : (Finset.univ.filter (fun i : Fin m => i.val < K)).card = K := by
    have h := Finset.card_bij
      (s := Finset.univ.filter (fun i : Fin m => i.val < K))
      (t := (Finset.univ : Finset (Fin K)))
      (fun (i : Fin m) (hi : i ∈ Finset.univ.filter (fun i : Fin m => i.val < K)) =>
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin K))
      (by intro i hi; simp)
      (by intro a ha b hb hab; exact Fin.ext (by simpa using congrArg Fin.val hab))
      (by
        intro b hb
        refine ⟨⟨b.val, by omega⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        · exact Fin.ext rfl)
    simpa using h
  let f : Fin m → ℕ := fun i => if i.val < K then 1 else 0
  have hsum : (∑ i : Fin m, f i) = K := by
    rw [Finset.sum_boole]
    simpa [f] using hcard
  let l : BinaryBridge m K := ⟨⟨f, hsum⟩, by intro i; dsimp [f]; split_ifs <;> simp⟩
  refine Finset.sum_pos' (fun l _ => by positivity) ⟨l, Finset.mem_univ _, ?_⟩
  rw [weight_binaryMaskWeights_eq_one_of_le_one]
  · norm_num
  · intro i; exact l.2 i

/-- The separated bridge law bound to the Łukasiewicz bridge law, along arbitrary row sizes. -/
lemma lukaBridgeLaw_map_stepPath_eq_separated (θ : ℕ → ℝ≥0) (m K : ℕ) (hK : 1 ≤ K) (hKm : K ≤ m)
    (hb : 0 < lukaBridgeTotal θ m K) (B : ℝ) :
    ∃ (hs : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ) (m - K) (K - 1))
      (hl : 0 < WeightedBridge.normalizer binaryMaskWeights m K),
      (WeightedBridge.law (nonnegativeLukaWeights θ) (m - K) (K - 1) hs).bind
          (fun s => (binaryMaskLaw m K hl).map
            (fun l : BinaryBridge m K => stepPath (separatedLukaWord s l.1) B)) =
        (lukaBridgeLaw θ m K hb).map
          (fun w : LukaBridge m K => stepPath w.val.val B) := by
  obtain ⟨hs, hl, heq⟩ := lukaBridgeLaw_map_word_eq_separated θ m K hK hKm hb
  refine ⟨hs, hl, ?_⟩
  have hmap := congrArg (fun r : PMF (List ℤ) => r.map (fun x => stepPath x B)) heq
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap

/-- Bridge path limit from the two separated components, for arbitrary spatial scales. -/
theorem lukaBridge_limit_of_separated (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (B S L : ℕ → ℝ)
    (hKlt : ∀ᶠ j in atTop, K j < n j)
    (hS : ∀ j, S j ≠ 0) (hL : ∀ j, L j ≠ 0)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (hN : Tendsto (fun j => n j - K j) atTop atTop)
    (hscale : Tendsto (fun j => L j / (n j - K j : ℕ)) atTop (𝓝 0))
    (herror : Tendsto (fun j => ((K j : ℝ) / (n j - K j : ℕ) + 1) / |B j|) atTop (𝓝 0))
    (hA : Tendsto (fun j => S j / B j) atTop (𝓝 a))
    (hD : Tendsto (fun j => L j / B j * ((n j : ℝ) / (n j - K j : ℕ))) atTop (𝓝 b))
    (hp : Tendsto (fun j => pmfProbability
      ((WeightedBridge.law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1)
          (by
            obtain ⟨hs, _, _⟩ := lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1
              (lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2)
            exact hs)).map
        (fun s => movingWalkPath (K j - 1) (S j) (n j - K j) (extendIncrements s.val))))
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)))
    (hq : Tendsto (fun j => pmfProbability
      ((binaryMaskLaw (n j) (K j) (binaryMask_normalizer_pos (n j) (K j) (h j).2.1)).map
        (fun l => movingWalkPath (K j) (L j) (n j) (extendIncrements l.1.val))))
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1))) :
    Tendsto (fun j => pmfProbability
      ((lukaBridgeLaw θ (n j) (K j)
          (lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2)).map
        (fun w => stepPath w.val.val (B j)))) atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1)) := by
  classical
  -- Choose normalizers for each row.
  have hb (j : ℕ) : 0 < lukaBridgeTotal θ (n j) (K j) :=
    lukaBridgeTotal_pos_of_compatible θ (h j).1 (h j).2.1 (h j).2.2
  have hs (j : ℕ) : 0 < WeightedBridge.normalizer (nonnegativeLukaWeights θ)
      (n j - K j) (K j - 1) := by
    obtain ⟨hs, _, _⟩ := lukaBridgeLaw_eq_separated θ (n j) (K j) (h j).1 (h j).2.1 (hb j)
    exact hs
  have hl (j : ℕ) : 0 < WeightedBridge.normalizer binaryMaskWeights (n j) (K j) :=
    binaryMask_normalizer_pos (n j) (K j) (h j).2.1
  have hclk := tendsto_separatedLukaLaw_combination n K (fun j => (h j).1) hKlt
    (fun j => WeightedBridge.law (nonnegativeLukaWeights θ) (n j - K j) (K j - 1) (hs j))
    (fun j => binaryMaskLaw (n j) (K j) (hl j)) B S L hS hL hN hscale herror a b hab hA hD
    (by simpa only [hs] using hp) (by simpa only [hl] using hq)
  apply hclk.congr'
  filter_upwards with j
  obtain ⟨_, _, heq⟩ := lukaBridgeLaw_map_word_eq_separated θ (n j) (K j) (h j).1 (h j).2.1 (hb j)
  have hmap := congrArg (fun r : PMF (List ℤ) => r.map (fun x => stepPath x (B j))) heq
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using congrArg pmfProbability hmap

/-- Transfer of a Brownian bridge path limit along arbitrary row sizes to the Vervaat
excursion. -/
theorem lukaExcursion_limit_of_bridge (θ : ℕ → ℝ≥0) (n K : ℕ → ℕ)
    (h : CompatibleLukaSizes θ n K) (B : ℕ → ℝ)
    (hB : ∀ᶠ j in atTop, 0 < B j)
    (hb : ∀ j, 0 < lukaBridgeTotal θ (n j) (K j))
    (hlim : Tendsto (fun j => pmfProbability
      ((lukaBridgeLaw θ (n j) (K j) (hb j)).map
        (fun w => stepPath w.val.val (B j))))
      atTop (𝓝 (BGW.ContinuumTrees.BrownianD.bridgeD 1))) :
    Tendsto (fun j => pmfProbability
      ((lukaExcursionLaw θ (n j) (K j) (h j).2.2).map
        (fun e => stepPath e.val.val.val (B j))))
      atTop (𝓝 standardExcursionD) := by
  rw [← bridgeD_map_vervaatD]
  refine (BGW.Probability.tendsto_map_of_ae_continuousAt hlim
    (fun _ => measurable_vervaatD.aemeasurable) ae_continuousAt_vervaatD_bridge).congr' ?_
  filter_upwards [hB] with j hj
  exact map_vervaatD_lukaBridgeLaw θ (n j) (K j) (h j).1 (h j).2.1 (h j).2.2 (hb j) hj

end LukaBoundaryTransfer

end BiconditionedTreesMaps
