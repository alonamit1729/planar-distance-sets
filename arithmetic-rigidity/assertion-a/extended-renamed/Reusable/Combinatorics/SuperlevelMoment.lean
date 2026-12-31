module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superlevel estimates from a finite moment
-/

public section

namespace Finset

/-- Markov's inequality at half the threshold, raised to the power three halves.
The normalization need not coincide with the size of the ambient finite space. -/
theorem superlevel_rpow_le {Y : Type*} [Fintype Y] {w : Y → ℝ} {b N : ℝ}
    (hb : 0 < b) (hn : 0 < N) (hw : ∀ y, 0 ≤ w y) :
    b ^ 2 * (((univ.filter fun y => b / 2 ≤ w y).card : ℝ) / N) ^ (3 / 2 : ℝ) ≤
      4 * ((∑ y, w y ^ (4 / 3 : ℝ)) / N) ^ (3 / 2 : ℝ) := by
  let E := univ.filter fun y => b / 2 ≤ w y
  have h : (b / 2) ^ (4 / 3 : ℝ) * ((E.card : ℝ) / N) ≤
      (∑ y, w y ^ (4 / 3 : ℝ)) / N := by
    rw [← mul_div_assoc, mul_comm _ (E.card : ℝ)]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun i _ _ => Real.rpow_nonneg (hw i) (4 / 3 : ℝ)))
    exact sum_le_sum fun i hi => Real.rpow_le_rpow (by positivity) (mem_filter.mp hi).2
      (by norm_num)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 3 / 2)) (by norm_num : (0 : ℝ) ≤ 4))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ b / 2)]
  change b ^ 2 * ((E.card : ℝ) / N) ^ (3 / 2 : ℝ) = _
  norm_num
  ring

end Finset
