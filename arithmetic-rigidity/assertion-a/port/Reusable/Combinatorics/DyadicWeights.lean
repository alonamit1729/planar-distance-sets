module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Dyadic superlevel sets of bounded weights
-/

public section

namespace Finset

private theorem dyadic_cover {B x : ℝ} (hB : 0 < B) (hx : x ≤ B) (m : ℕ) :
    x ≤ B / 2 ^ m + ∑ i ∈ range m, B / 2 ^ i * (if B / 2 ^ (i + 1) ≤ x then 1 else 0) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [sum_range_succ]
    split
    · rw [mul_one]
      linarith only [ih, show 0 ≤ B / 2 ^ (m + 1) by positivity]
    · rename_i h
      rw [mul_zero, add_zero]
      apply (le_of_not_ge h).trans
      apply le_add_of_nonneg_right
      exact sum_nonneg fun i _ => by split <;> positivity

/-- A finite sum of weights bounded above is controlled by the counts
of its first dyadic superlevel sets plus the uniform residual weight. -/
theorem sum_le_dyadic_superlevels {Y : Type*} {w : Y → ℝ} {B : ℝ} {m : ℕ}
    (hB : 0 < B) (hu : ∀ y, w y ≤ B) (s : Finset Y) :
    ∑ y ∈ s, w y ≤ B / 2 ^ m * (s.card : ℝ) +
      ∑ i ∈ range m, (B / 2 ^ i) * ((s.filter fun y => B / 2 ^ (i + 1) ≤ w y).card : ℝ) := by
  refine (sum_le_sum (s := s) fun y _ => dyadic_cover hB (hu y) m).trans_eq ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (s.card : ℝ), sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end Finset
