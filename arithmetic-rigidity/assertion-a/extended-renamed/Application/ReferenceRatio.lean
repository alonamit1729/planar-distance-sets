module

public import Application.GaussianTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian replacement in the uniform match law

Price v1, §4.3. Compare the Gaussian at each match to the Gaussian at the
second output coordinate, without dividing by the density on its zero set.
-/

@[expose] public section

open Real Finset

namespace PriceEntropy

/-- Pointwise error budget for a Gaussian shifted by at most `R`. -/
noncomputable def shiftError {X : Type*} [NormedAddCommGroup X] (σ R : ℝ) (u : X × X) :=
  (R * ‖u.1 - u.2‖ + R ^ 2) / σ ^ 2

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S : Finset Y} {Z : Y → X} {w : Y → ℝ} {σ R ρ c : ℝ}

private theorem gaussian_shift_le (hs : 0 < σ) (hr : 0 ≤ R) {u : X × X} {z : X}
    (h : ‖u.2 - z‖ ≤ R) :
    gaussianDifference σ (u.1, z) ≤ exp (shiftError σ R u) * gaussianDifference σ u := by
  have ht := norm_sub_le_norm_sub_add_norm_sub u.1 z u.2
  rw [norm_sub_rev z u.2] at ht
  have hd : ‖u.1 - u.2‖ - ‖u.1 - z‖ ≤ R := by linarith only [ht, h]
  simp only [gaussianDifference, radialGaussian]
  rw [mul_left_comm (exp _), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, shiftError]
  field_simp
  linarith only [sq_nonneg (‖u.1 - u.2‖ - ‖u.1 - z‖), mul_nonneg hr hr,
    mul_le_mul_of_nonneg_left hd (norm_nonneg (u.1 - u.2))]

/-- After Gaussian replacement the common normal factor pulls out of the
uniform mean. Zero weights need no displacement bound. The inequality
also holds for an empty match set, where both sides vanish. -/
theorem uniform_smoothing_le (hs : 0 < σ) (hr : 0 ≤ R) (hρ : 0 ≤ ρ) (hc : 0 < c)
    (u : X × X) (hw : ∀ a ∈ S, 0 ≤ w a) (hsupp : ∀ a ∈ S, w a ≠ 0 → ‖u.2 - Z a‖ ≤ R) :
    (∑ a ∈ S, ((S.card : ℝ)⁻¹) * (gaussianDifference σ (u.1, Z a) * (w a * ρ / c))) ≤
      exp (shiftError σ R u) * gaussianDifference σ u * matchMean S w * ρ / c := by
  calc
    _ ≤ ∑ a ∈ S, ((S.card : ℝ)⁻¹) *
        ((exp (shiftError σ R u) * gaussianDifference σ u) * (w a * ρ / c)) := by
      refine sum_le_sum fun a ha => ?_
      by_cases hz : w a = 0
      · simp [hz]
      have := hw a ha
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (gaussian_shift_le hs hr (hsupp a ha hz)) (by positivity)) (by positivity)
    _ = _ := by
      simp only [matchMean, div_eq_mul_inv, ← mul_sum, ← sum_mul]
      ring

private theorem gaussian_le_shift (hs : 0 < σ) (hr : 0 ≤ R) {u : X × X} {z : X}
    (h : ‖u.2 - z‖ ≤ R) :
    exp (-shiftError σ R u) * gaussianDifference σ u ≤ gaussianDifference σ (u.1, z) := by
  have ht := (norm_sub_le_norm_sub_add_norm_sub u.1 u.2 z).trans (add_le_add_right h _)
  simp only [gaussianDifference, radialGaussian]
  rw [mul_left_comm (exp _), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, shiftError]
  field_simp
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, mul_nonneg hr hr]

/-- The opposite comparison ensures positivity wherever the factored
reference is positive. -/
theorem le_uniform_smoothing (hs : 0 < σ) (hr : 0 ≤ R) (hρ : 0 ≤ ρ) (hc : 0 < c)
    (u : X × X) (hw : ∀ a ∈ S, 0 ≤ w a) (hsupp : ∀ a ∈ S, w a ≠ 0 → ‖u.2 - Z a‖ ≤ R) :
    exp (-shiftError σ R u) * gaussianDifference σ u * matchMean S w * ρ / c ≤
      ∑ a ∈ S, ((S.card : ℝ)⁻¹) * (gaussianDifference σ (u.1, Z a) * (w a * ρ / c)) := by
  calc
    _ = ∑ a ∈ S, ((S.card : ℝ)⁻¹) *
        ((exp (-shiftError σ R u) * gaussianDifference σ u) * (w a * ρ / c)) := by
      simp only [matchMean, div_eq_mul_inv, ← mul_sum, ← sum_mul]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun a ha => ?_
      by_cases hz : w a = 0
      · simp [hz]
      have := hw a ha
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (gaussian_le_shift hs hr (hsupp a ha hz)) (by positivity)) (by positivity)

/-- The full pointwise absolute log error on the positive reference
support in Price v1, §4.3. -/
theorem abs_log_uniform_smoothing (hs : 0 < σ) (hr : 0 ≤ R) (hρ : 0 < ρ) (hc : 0 < c)
    (u : X × X) (hw : ∀ a ∈ S, 0 ≤ w a) (hsupp : ∀ a ∈ S, w a ≠ 0 → ‖u.2 - Z a‖ ≤ R)
    (hF : 0 < matchMean S w) :
    |log (∑ a ∈ S, ((S.card : ℝ)⁻¹) * (gaussianDifference σ (u.1, Z a) * (w a * ρ / c))) -
      (log (gaussianDifference σ u) + log (matchMean S w) + log ρ - log c)| ≤
        shiftError σ R u := by
  have hg : 0 < gaussianDifference σ u := by
    unfold gaussianDifference radialGaussian
    positivity
  have hl := le_uniform_smoothing hs hr hρ.le hc u hw hsupp
  have hu := uniform_smoothing_le hs hr hρ.le hc u hw hsupp
  have hp := lt_of_lt_of_le (by positivity) hl
  have l := Real.log_le_log (by positivity) hl
  have r := Real.log_le_log hp hu
  rw [log_div (by positivity) hc.ne', log_mul (by positivity) hρ.ne',
    log_mul (by positivity) hF.ne', log_mul (by positivity) hg.ne', log_exp] at l
  rw [log_div (by positivity) hc.ne', log_mul (by positivity) hρ.ne',
    log_mul (by positivity) hF.ne', log_mul (by positivity) hg.ne', log_exp] at r
  rw [abs_le]
  constructor <;> linarith only [l, r]

end PriceEntropy
