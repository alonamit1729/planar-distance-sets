module

public import Application.PackedPrefix
public import Reusable.InformationTheory.SequentialLoss

/-!
# From a predictive score to the same score on the final Gaussian output

The posterior and the history measure refer to the same Gaussian mixture.
Future likelihoods integrate to one, also with repeated labels.
-/

public section

open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3800000

variable {K : ℕ → Type} [∀ n, RCLike (K n)]
  {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq γ] {L : ℕ}

/-- Pull a bounded measurable adaptive score back to the full Gaussian
observation. On the left the past is integrated with its mixture law.
On the right the score depends only on the noisy prefix and label. -/
theorem gaussian_prefix_loss (n : Fin L) (d : α → ℝ) (t : α → γ)
    (hd : ∀ b, 0 ≤ d b) (z : ∀ n, α → BlockPair (K n)) {σ : ℝ} (hs : 0 < σ)
    (F : γ → Past K n.val × BlockPair (K n.val) → ℝ)
    (hm : ∀ j, Measurable (F j)) (hb : ∀ j, ∃ C : ℝ, ∀ u, |F j u| ≤ C) :
    let Z m i := packBlocks K m (fun r => z r.val i)
    let h m i (x : Past K m) := gaussianDifference σ (x, Z m i)
    let μ := volume.withDensity (fun x => ENNReal.ofReal (mixtureDensity univ d (h n.val) x))
    let p := mixturePosterior univ d (h n.val)
    (∫ x, (∫ y, ∑ j, (∑ b with t b = j, p x b * gaussianColumns σ (z n.val b) y) *
      F j (x,y)) ∂μ) =
      ∑ b, d b * ∫ y, h L b y * F (t b) (readBlock K n y) := by
  intro Z h μ p
  let B := fun r => BlockPair (K r)
  let ν := fun r => (volume : Measure (B r))
  let : ∀ r, SigmaFinite (ν r) := fun r => by unfold ν B; infer_instance
  let k := fun r b => gaussianColumns σ (z r b)
  let R m b (x : ∀ i : Fin m, B i.val) := ∏ i : Fin m, k i.val b (x i)
  have hg m b (x : ∀ i : Fin m, B i.val) : h m b (packBlocks K m x) = R m b x :=
    radialGaussian_piProdL2 (fun i : Fin m => BlockCol (K i.val))
      (fun i : Fin m => BlockCol (K i.val)) x (fun r => z r.val b) hs
  have hk (r) (b) : Measurable (k r b) :=
    ((measurable_gaussianColumn σ _).comp measurable_fst).mul
      ((measurable_gaussianColumn σ _).comp measurable_snd)
  let G := fun j (x : (∀ i : Fin n.val, B i.val) × B n.val) => F j (packBlocks K n.val x.1,x.2)
  have H := integral_product_predictive_loss ν n.isLt d t hd k
    (fun _ _ _ _ => (mul_pos (gaussianColumn_pos hs _ _) (gaussianColumn_pos hs _ _)).le)
    (fun r _ => hk r) (fun _ _ _ => integral_gaussianColumns hs _) G
    (fun j => (hm j).comp (((packBlocks K n.val).measurable.comp measurable_fst).prodMk measurable_snd))
    (fun j => (hb j).imp fun _ hu x => hu _)
  refine Eq.trans ?_ (H.2.trans ?_)
  · have he : Measurable (mixtureDensity univ d (h n.val)) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
        ((gaussianDifference_measurable σ).comp (measurable_id.prodMk measurable_const))
    have hr : Measurable (mixtureDensity univ d (R n.val)) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
        (Finset.measurable_fun_prod _ fun j _ => (hk _ i).comp (measurable_pi_apply j))
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul he.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← (volume_packBlocks K n.val).integral_comp',
        integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [p, mixturePosterior,mixtureDensity,hg]
    rfl
  · refine sum_congr rfl fun b _ => congrArg (fun c : ℝ => d b * c) ?_
    rw [← (volume_packBlocks K L).integral_comp']
    simp only [readBlock, MeasurableEquiv.symm_apply_apply,hg]
    rfl

end PriceEntropy
