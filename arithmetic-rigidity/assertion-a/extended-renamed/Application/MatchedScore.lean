module

public import Application.GaussianPrefixLoss
public import Application.TerminalScore

/-!
# Matching occupied-motion scores to the terminal comparison experiment

The atoms may have coincident observations and a label may occur at many
atoms. The whole history is the first noisy output of the comparison.
-/

public section

open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3800000

variable {K : ℕ → Type} [∀ n, RCLike (K n)]
  {α γ Y : Type} [Fintype α] [Fintype γ] [DecidableEq γ] [DecidableEq Y] {L : ℕ}

/-- The signed sum on the predictive side of the Gaussian comparison
equals the terminal score of the same adaptive tests. The equality also
accounts for the two noise entropy conventions. -/
theorem gaussian_predictive_eq_terminal
    (d : α → ℝ) (t : α → γ) (z : α → Y × Y)
    (S : γ → Finset Y) (Z : Y → Past K L)
    (loc : ∀ n, α → BlockPair (K n))
    (F : ∀ n, γ → Past K n × BlockPair (K n) → ℝ)
    {σ : ℝ} (ht : Function.Surjective t) (hd : ∀ i, 0 < d i) (hd₁ : ∑ i, d i = 1)
    (hz : ∀ i, z i ∈ S (t i) ×ˢ S (t i))
    (hZ : ∀ i, Z (z i).1 = packBlocks K L (fun r => loc r.val i)) (hs : 0 < σ)
    (hf : ∀ n j, Measurable (F n j)) (hb : ∀ n j, ∃ C : ℝ, ∀ x, |F n j x| ≤ C) :
    let h n i (x : Past K n) := gaussianDifference σ (x, packBlocks K n (fun r => loc r.val i))
    let μ n := volume.withDensity (fun x => ENNReal.ofReal (mixtureDensity univ d (h n) x))
    let p n := mixturePosterior univ d (h n)
    let A n x := ∫ y, ∑ j, (∑ b with t b = j, p n x b * gaussianColumns σ (loc n b) y) *
      F n j (x,y)
    let H n := (Module.finrank ℝ (BlockCol (K n)) : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
    let m := fun j => ∑ i with t i = j, d i
    let law := fun j a => (∑ i with t i = j ∧ z i = a, d i) / m j
    let y := fun j => firstOutput (S j) (law j) σ Z
    let Y₀ := fun x => ∑ i, d i * gaussianDifference σ (x, Z (z i).1)
    let hN := (Module.finrank ℝ (Past K L) : ℝ) / 4 * (log (2 * π) + 2 * log σ + 1)
    (∑ i, prefixScore (univ.filter fun b => t b = i) d (h L)) +
      (∑ n ∈ range L, ∫ x, A n x ∂μ n) + (∑ n ∈ range L, H n) - prefixScore univ d (h L) / 2 =
      (∑ j, m j * ∫ x, y j x * (log (y j x) +
        ∑ n : Fin L, F n.val j (readBlock K n x))) + hN -
          (∫ x, Y₀ x * log (Y₀ x)) / 2 := by
  intro h μ p A H m law y Y₀ hN
  let W (n : Fin L) j (x : Past K L) := F n.val j (readBlock K n x)
  have hm (n : Fin L) (j) : Measurable (W n j) :=
    (hf _ j).comp (measurable_readBlock K n)
  have hB (n : Fin L) (j) : ∃ C, ∀ x, |W n j x| ≤ C :=
    (hb n.val j).imp fun _ hu x => hu _
  obtain ⟨h₁,h₂⟩ := gaussian_terminal_score_sum d t z S Z W ht hd hd₁ hz hs hm hB
  have hh : (fun i x => gaussianDifference σ (x, Z (z i).1)) = h L := by
    funext i x
    rw [hZ]

  rw [hh] at h₁ h₂
  have he : (∑ n ∈ range L, ∫ x, A n x ∂μ n) =
      ∑ n : Fin L, ∑ i, d i * ∫ x, h L i x * W n (t i) x := by
    rw [Finset.sum_range]
    exact sum_congr rfl fun n _ =>
      gaussian_prefix_loss n d t (fun b => (hd b).le) loc hs (F n.val) (hf n.val) (hb n.val)
  have hn : ∑ n ∈ range L, H n = hN := past_noise_entropy K L σ
  rw [he,hn,h₂,← h₁]


end PriceEntropy
