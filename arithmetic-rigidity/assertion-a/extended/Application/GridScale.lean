module

public import Application.BallBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fine-cell and soft boundary errors in §4

The cost of replacing each noisy atom by a continuous average is localized
to a ball of twice the displacement radius. This section gives explicit
uniform bounds, allowing an extra factor exp(Q⁸) in the tangent tolerance.
-/

public section

open Real MeasureTheory

namespace PriceEntropy

private theorem grid_dimension {Q : ℝ} (hQ : 32 ≤ Q) :
    160 * Q ^ 2 ≤ Q ^ 8 ∧ 8 ≤ Q ^ 8 ∧ 32 * Q ^ 8 ≤ Q ^ 12 := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have h₁ : 160 ≤ Q ^ 6 :=
    le_trans (by norm_num : (160 : ℝ) ≤ 32 ^ 6) (pow_le_pow_left₀ (by norm_num) hQ 6)
  refine ⟨?_, (le_trans (by norm_num : (8:ℝ) ≤ 32) hQ).trans (le_self_pow₀ hq (by decide)), ?_⟩
  · rw [show (8:ℕ) = 6 + 2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
  · rw [show (12:ℕ) = 4 + 8 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (hQ.trans (le_self_pow₀ hq (by decide))) (by positivity)

/-- At the scales of (4.7) the cell diameter is below the support radius.
The integrated error from a kernel with Lipschitz constant exp(Q¹¹)
over the enlarged support is at most exp(−Q). The bound allows for
both the cell diameter and the representative tangent displacement. -/
theorem grid_parameters (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Q J : ℝ}
    (hQ : 32 ≤ Q) (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2) :
    80 * Q ^ 2 * exp (-J) ≤ exp (Q ^ 8) ∧
    exp (Q ^ 11) * ((80 * Q ^ 2 + exp (Q ^ 8)) * exp (-J)) *
      volume.real (Metric.closedBall (0 : X) (2 * exp (Q ^ 8))) ≤ exp (-Q) := by
  obtain ⟨hD, h₈, -⟩ := grid_dimension hQ
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hR : 80 * Q ^ 2 ≤ exp (Q ^ 8) := by linarith only [hD, h₈, add_one_le_exp (Q ^ 8)]
  have he : exp (-J) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    ((show 0 ≤ Q ^ 12 by positivity).trans hJ))
  refine ⟨(mul_le_of_le_one_right (by positivity) he).trans hR, ?_⟩
  have ht : 2 * exp (Q ^ 8) ≤ exp (2 * Q ^ 8) := by
    rw [two_mul (Q ^ 8), exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₈, add_one_le_exp (Q ^ 8)])
      (exp_pos _).le
  have hv : volume.real (Metric.closedBall (0:X) (2 * exp (Q ^ 8))) ≤
      exp (240 * Q ^ 2 * Q ^ 8) :=
    (measureReal_mono (Metric.closedBall_subset_closedBall ht) measure_closedBall_lt_top.ne).trans
      (ball_volume_of_one_le (by linarith only [h₈] : 1 ≤ Q ^ 8) hd)
  have hs : 80 * Q ^ 2 + exp (Q ^ 8) ≤ exp (2 * Q ^ 8) :=
    (show 80 * Q ^ 2 + exp (Q ^ 8) ≤ 2 * exp (Q ^ 8) by linarith only [hR]).trans ht
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (exp_pos _).le) (exp_pos _).le) hv
    measureReal_nonneg (by positivity)) ?_
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  have h₁₀ : 32 * Q ^ 10 ≤ Q ^ 11 := by
    rw [pow_succ Q 10, mul_comm (Q ^ 10)]
    exact mul_le_mul_of_nonneg_right hQ (by positivity)
  have h₁₁ : 32 * Q ^ 11 ≤ Q ^ 12 := by
    rw [pow_succ Q 11, mul_comm (Q ^ 11)]
    exact mul_le_mul_of_nonneg_right hQ (pow_nonneg (zero_le_one.trans hq) _)
  linarith only [hJ, h₁₀, h₁₁, h₈, le_self_pow₀ hq (by decide : (8:ℕ) ≠ 0),
    pow_le_pow_right₀ hq (by decide : (8:ℕ) ≤ 10)]

/-- Both the constant cost and the coefficient of distance in the
softened coarse-box comparison are dominated by the corresponding
scales for Gaussian displacement. -/
theorem grid_soft_coefficients {Q J : ℝ} {D : ℕ} (hQ : 32 ≤ Q) (hJ : Q ^ 12 ≤ J)
    (hd : (D : ℝ) ≤ 80 * Q ^ 2) :
    let σ := exp (J / 8)
    let R := exp (Q ^ 8)
    (D : ℝ) * log (1 + 2 * exp (J / 2) / exp J) ≤ R / σ ∧
      (D : ℝ) / exp (J / 2) ≤ R / σ ^ 2 := by
  intro σ R
  obtain ⟨hD, -, -⟩ := grid_dimension hQ
  have hJ₀ : 0 ≤ J := (show 0 ≤ Q ^ 12 by positivity).trans hJ
  have hR : (D : ℝ) * 2 ≤ R := by
    unfold R
    linarith only [hd, hD, add_one_le_exp (Q ^ 8)]
  have hlog : log (1 + 2 * exp (J / 2) / exp J) ≤ 2 / exp (J / 2) := by
    refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    rw [add_comm, add_sub_cancel_right, div_eq_div_iff (exp_pos _).ne' (exp_pos _).ne',
      mul_assoc, ← exp_add, add_halves]
  constructor
  · refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg D)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div₀ (exp_pos _).le hR (exp_pos _) (exp_le_exp.mpr (by linarith only [hJ₀]))
  · have hσ : σ ^ 2 ≤ exp (J / 2) := by
      unfold σ
      rw [sq, ← exp_add, exp_le_exp]
      linarith only [hJ₀]
    exact div_le_div₀ (exp_pos _).le (by linarith only [hR, Nat.cast_nonneg (α := ℝ) D])
      (by unfold σ; positivity) hσ

end PriceEntropy
