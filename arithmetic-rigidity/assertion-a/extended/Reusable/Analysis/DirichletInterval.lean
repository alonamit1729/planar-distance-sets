module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation on a centered integer interval

For the exponential with period one, multiplying the interval sum by
twice the absolute frequency gives a uniform bound of one throughout
the principal frequency interval. This form also works at frequency zero.
-/

public section

open Finset
open scoped Real

namespace Complex

private theorem chord_lower {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖exp (↑(2 * π * t) * I) - 1‖ := by
  rw [mul_comm _ I, norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * t / 2 = π * t by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : |π * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hs
  linarith only [hs]

/-- A bound on a shifted Dirichlet sum in the period-one convention.
The form with a product on the left is valid even at zero frequency. -/
theorem norm_sum_exp_shift_mul_abs_le (n : ℕ) (a : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖∑ j : Fin n, exp (↑(2 * π * (((j.val : ℝ) - a) * t)) * I)‖ * (2 * |t|) ≤ 1 := by
  let z := exp (↑(2 * π * t) * I)
  let c := exp (↑(2 * π * (-a * t)) * I)
  have hc : ‖c‖ = 1 := norm_exp_ofReal_mul_I _
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  have he (j : Fin n) :
      exp (↑(2 * π * (((j.val : ℝ) - a) * t)) * I) = c * z ^ j.val := by
    unfold c z
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [← mul_sum, norm_mul, hc, one_mul, Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
  have hu : ‖∑ j ∈ range n, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz, one_pow, norm_one]
    norm_num
  have h := mul_le_mul_of_nonneg_left (chord_lower ht) (norm_nonneg (∑ j ∈ range n, z ^ j))
  change ‖∑ j ∈ range n, z ^ j‖ * (4 * |t|) ≤ _ at h
  linarith only [h.trans hu]

/-- Once the frequency spans half a period on an interval of radius
N, the modulus of the centered sum is at most the radius. -/
theorem norm_sum_exp_centered_le {N : ℕ} {t : ℝ}
    (hN : 1 / 2 ≤ (N : ℝ) * |t|) (ht : |t| ≤ 1 / 2) :
    ‖∑ j : Fin (2 * N + 1), exp (↑(2 * π * (((j.val : ℝ) - N) * t)) * I)‖ ≤ (N : ℝ) := by
  have h := norm_sum_exp_shift_mul_abs_le (2 * N + 1) N ht
  have hl : (1 : ℝ) ≤ 2 * N * |t| := by linarith only [hN]
  have hd := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)
  have hu := mul_le_mul_of_nonneg_left hl (norm_nonneg
    (∑ j : Fin (2 * N + 1), exp (↑(2 * π * (((j.val : ℝ) - N) * t)) * I)))
  linarith only [hd,hu]

/-- The average of the character over the integers from −N to N has
modulus strictly below one half as soon as the frequency spans half
a period over the radius. -/
theorem norm_average_exp_centered_lt_half {N : ℕ} {t : ℝ}
    (hN : 1 / 2 ≤ (N : ℝ) * |t|) (ht : |t| ≤ 1 / 2) :
    ‖(∑ j : Fin (2 * N + 1), exp (↑(2 * π * (((j.val : ℝ) - N) * t)) * I)) /
      ((2 * N + 1 : ℕ) : ℂ)‖ < 1 / 2 := by
  rw [norm_div, norm_natCast, div_lt_iff₀ (by positivity)]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  linarith only [norm_sum_exp_centered_le hN ht]

end Complex
