module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith

/-! # Testing a linear functional at representatives of occupied cells -/
public section

namespace Finset

/-- Suppose the image of the sample under any norm-one scalar functional
has at most `K` points in any closed ball of radius `r`. In cells of
diameter at most `δ`, one test per cell suffices to control a functional
if the tested cells together have mass greater than `K`. Multiplicities
are counted on the sample even when the point map is noninjective. -/
theorem norm_mul_sub_le_of_cell_tests {𝕜 E Y Λ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [DecidableEq Λ]
    (s : Finset Y) (x : Y → E) (l : Y → Λ) (T : Finset Λ)
    (f : E →L[𝕜] 𝕜) (c : 𝕜) {a b δ r K : ℝ} (hb : 0 ≤ b)
    (hsmall : ∀ g : E →L[𝕜] 𝕜, ‖g‖ = 1 → ∀ z : 𝕜,
      ((s.filter fun y => ‖g (x y)-z‖ ≤ r).card:ℝ) ≤ K)
    (hd : ∀ y ∈ s, ∀ t ∈ s, l y = l t → ‖x y - x t‖ ≤ δ)
    (hm : K < T.card*a) (hpop : ∀ i ∈ T, a ≤ ((s.filter fun y => l y = i).card:ℝ))
    (ht : ∀ i ∈ T, ∃ t ∈ s, l t = i ∧ ‖f (x t)-c‖ ≤ b) :
    ‖f‖ * (r-δ) ≤ b := by
  by_contra! hf
  have hp : 0 < ‖f‖ := (norm_nonneg _).lt_of_ne fun e => by
    rw [← e,zero_mul] at hf
    exact (not_lt_of_ge hb) hf
  let u : 𝕜 := (‖f‖:𝕜)⁻¹
  have hu : ‖u‖ = ‖f‖⁻¹ := by
    unfold u
    rw [norm_inv, RCLike.norm_ofReal, abs_of_nonneg hp.le]
  have hunit : ‖u • f‖ = 1 := by rw [norm_smul,hu,inv_mul_cancel₀ hp.ne']
  refine (not_le_of_gt hm) (le_trans ?_ (hsmall (u • f) hunit (u • c)))
  calc
    (T.card:ℝ)*a = ∑ _i ∈ T, a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, ((s.filter fun y => l y = i).card:ℝ) := sum_le_sum hpop
    _ = ((s.filter fun y => l y ∈ T).card:ℝ) := by
      rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    _ ≤ _ := by
      refine Nat.cast_le.mpr (card_le_card (fun y hy => ?_))
      obtain ⟨hys,hyl⟩ := mem_filter.mp hy
      obtain ⟨t,hts,he,hft⟩ := ht _ hyl
      refine mem_filter.mpr ⟨hys,?_⟩
      rw [smul_apply, ← smul_sub, norm_smul, hu, inv_mul_le_iff₀ hp]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f (x t)) _).trans ?_
      rw [← map_sub]
      exact (add_le_add ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (hd y hys t hts he.symm) hp.le)) hft).trans (by linarith only [hf])

end Finset
