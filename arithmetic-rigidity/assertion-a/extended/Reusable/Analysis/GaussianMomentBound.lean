module

public import Reusable.Analysis.RadialNormalization

/-!
# A second moment bound by Gaussian dilation

A Gaussian at twice the scale absorbs a quadratic weight in standardized
coordinates. The resulting integral bound depends only on the dimension.
-/

public section

open MeasureTheory

namespace Real

private theorem radialGaussian_quadratic_le {D : ℕ} {c σ : ℝ}
    (hc : 0 ≤ c) (hs : 0 < σ) (r : ℝ) :
    radialGaussian D c σ r * (1 + (r / σ) ^ 2) ≤
      (4 * 2 ^ D) * radialGaussian D c (2 * σ) r := by
  have h : 1 + (r / σ) ^ 2 ≤ 4 * exp (3 * (r / σ) ^ 2 / 8) := by
    linarith only [sq_nonneg (r / σ), add_one_le_exp (3 * (r / σ) ^ 2 / 8)]
  have he : -(r ^ 2) / (2 * σ ^ 2) + 3 * (r / σ) ^ 2 / 8 =
      -(r ^ 2) / (2 * (2 * σ) ^ 2) := by
    field_simp
    ring
  unfold radialGaussian
  refine (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ c / σ ^ D * exp (-(r ^ 2) / (2 * σ ^ 2)))).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add, he, mul_pow]
  field_simp
  rw [mul_comm (2 : ℝ) σ, mul_pow, mul_assoc]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The Gaussian integral with a quadratic weight in the standardized distance is
absolutely convergent and bounded uniformly over all centers and positive scales. -/
theorem integral_radialGaussian_quadratic (z : X) {σ : ℝ} (hs : 0 < σ) :
    let D := Module.finrank ℝ X
    let φ := fun x : X ↦ radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) σ ‖x - z‖
    Integrable (fun x ↦ φ x * (1 + (‖x - z‖ / σ) ^ 2)) volume ∧
      (∫ x, φ x * (1 + (‖x - z‖ / σ) ^ 2)) ≤ 4 * 2 ^ D := by
  intro D φ
  have h₁ := integral_radialGaussian_sub z (mul_pos two_pos hs)
  have hi := (Integrable.of_integral_ne_zero (h₁.trans_ne one_ne_zero)).const_mul
    ((4 : ℝ) * 2 ^ D)
  have hle (x : X) := radialGaussian_quadratic_le (D := D)
    (c := (2 * π) ^ (-(D : ℝ) / 2)) (by positivity) hs ‖x - z‖
  have hf : Integrable (fun x ↦ φ x * (1 + (‖x - z‖ / σ) ^ 2)) volume := by
    refine hi.mono_nonneg ?_ (ae_of_all _ fun x ↦ ?_) (ae_of_all _ hle)
    · unfold φ radialGaussian
      fun_prop
    · unfold φ radialGaussian
      positivity
  refine ⟨hf, (integral_mono hf hi hle).trans_eq ?_⟩
  rw [integral_const_mul, h₁, mul_one]

end Real
