module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Estimating a complex multiplier from two separated pairs

The endpoints near a common center may be replaced by the center in the
ratio of two displacements. Separation at both outer endpoints controls
the error relative to the multiplier even for very small multipliers.
-/

public section

namespace Complex

/-- If both outer points are separated from the disk by a factor of
`512 / ε`, the ratio measured from the center approximates the exact
multiplier with relative error at most `ε / 128`. -/
theorem norm_ratio_sub_le_of_separated {x y x' y' c u : ℂ} {r ε : ℝ}
    (hr : 0 < r) (he : 0 < ε) (he' : ε ≤ 1)
    (hx : 512 * r ≤ ε * ‖x-c‖) (hy : ‖y-c‖ ≤ r)
    (hx' : 512 * r ≤ ε * ‖x'-c‖) (hy' : ‖y'-c‖ ≤ r)
    (ha : x'-y' = u*(x-y)) :
    u ≠ 0 ∧ (x'-c)/(x-c) ≠ 0 ∧ ‖(x'-c)/(x-c) - u‖ ≤ ε/128 * ‖u‖ := by
  have h₁ : 512 * r ≤ ‖x-c‖ :=
    hx.trans (mul_le_of_le_one_left (norm_nonneg _) he')
  have h₂ : 512 * r ≤ ‖x'-c‖ :=
    hx'.trans (mul_le_of_le_one_left (norm_nonneg _) he')
  have hp : 0 < ‖x-c‖ := by linarith only [hr,h₁]
  have hp' : 0 < ‖x'-c‖ := by linarith only [hr,h₂]
  have hxy : ‖x-y‖ ≤ ‖x-c‖ + r := by
    rw [show x-y = (x-c) - (y-c) by abel]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hy)
  have hscale : ‖x'-c‖ ≤ 2 * ‖u‖ * ‖x-c‖ := by
    have h : ‖x'-c‖ ≤ ‖u‖ * (‖x-c‖ + r) + r := by
      rw [show x'-c = (x'-y') + (y'-c) by abel, ha]
      refine (norm_add_le _ _).trans (add_le_add ?_ hy')
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
    linarith only [h,h₂,mul_le_mul_of_nonneg_left h₁ (norm_nonneg u),
      mul_nonneg (norm_nonneg u) hp.le]
  have hu : u ≠ 0 := by
    intro heq
    rw [heq, norm_zero, mul_zero, zero_mul] at hscale
    exact hp'.not_ge hscale
  have hne := norm_pos_iff.mp hp
  refine ⟨hu,div_ne_zero (norm_pos_iff.mp hp') hne,?_⟩
  have hdiff : (x'-c) - u*(x-c) = (y'-c) - u*(y-c) := by
    linear_combination ha
  rw [div_sub' hne, mul_comm (x-c) u, hdiff, norm_div, div_le_iff₀ hp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add hy' (mul_le_mul_of_nonneg_left hy (norm_nonneg u))).trans ?_
  linarith only [hx',mul_le_mul_of_nonneg_left hscale he.le,
    mul_le_mul_of_nonneg_left hx (norm_nonneg u),hr]

end Complex
