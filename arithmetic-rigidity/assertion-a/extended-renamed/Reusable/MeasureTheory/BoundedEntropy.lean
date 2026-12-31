module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Integrability of the entropy of a bounded density

A positive reference function controls the negative part of `p * log p` through
the tangent inequality for the logarithm. On Euclidean spaces a Gaussian reference
needs only a second moment. Neither function needs to have integral one.
-/

public section

open Real

namespace MeasureTheory

/-- A bounded nonnegative integrable function has finite entropy if its cross-entropy
against some positive integrable reference function is absolutely integrable. -/
theorem integrable_mul_log_of_bounded_of_reference {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} {B : ℝ}
    (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x) (hpB : ∀ᵐ x ∂μ, p x ≤ B) (hp : Integrable p μ)
    (hq₀ : ∀ᵐ x ∂μ, 0 < q x) (hq : Integrable q μ)
    (hpq : Integrable (fun x ↦ p x * log (q x)) μ) :
    Integrable (fun x ↦ p x * log (p x)) μ := by
  refine integrable_of_le_of_le
    (hp.aemeasurable.mul hp.aemeasurable.log).aestronglyMeasurable ?_ ?_
    ((hp.sub hq).add hpq) (hp.mul_const (log B))
  · filter_upwards [hp₀, hq₀] with x hx hy
    change p x - q x + p x * log (q x) ≤ p x * log (p x)
    rcases hx.eq_or_lt with h | h
    · simp [← h, hy.le]
    have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) hx
    rw [log_div hy.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at ht
    linarith only [ht]
  · filter_upwards [hp₀, hpB] with x hx hy
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (log_le_log h hy) hx

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem integrable_exp_neg_norm_sq :
    Integrable (fun x : X ↦ exp (-(‖x‖ ^ 2))) := by
  apply Integrable.of_integral_ne_zero
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := X) zero_lt_one
  simp only [neg_one_mul, div_one] at h
  rw [h]
  exact (rpow_pos_of_pos pi_pos _).ne'

/-- An essentially bounded nonnegative integrable function with finite second
moment on a finite-dimensional real inner product space has finite entropy. -/
theorem integrable_mul_log_of_bounded_secondMoment {p : X → ℝ} {B : ℝ}
    (hp₀ : ∀ᵐ x, 0 ≤ p x) (hpB : ∀ᵐ x, p x ≤ B) (hp : Integrable p)
    (hm : Integrable (fun x ↦ ‖x‖ ^ 2 * p x)) :
    Integrable (fun x ↦ p x * log (p x)) := by
  refine integrable_mul_log_of_bounded_of_reference hp₀ hpB hp
    (ae_of_all _ fun _ ↦ exp_pos _) integrable_exp_neg_norm_sq ?_
  simpa only [log_exp, mul_neg, mul_comm] using! hm.neg

/-- Finite entropy on a product of Euclidean spaces under a uniform upper bound
and integrability of the sum of the two squared norms against the density.
The proof uses a product Gaussian and does not change the norm on the product. -/
theorem integrable_mul_log_of_bounded_secondMoment_prod {p : X × Y → ℝ} {B : ℝ}
    (hp₀ : ∀ᵐ x, 0 ≤ p x) (hpB : ∀ᵐ x, p x ≤ B) (hp : Integrable p)
    (hm : Integrable (fun x ↦ (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) * p x)) :
    Integrable (fun x ↦ p x * log (p x)) := by
  refine integrable_mul_log_of_bounded_of_reference
    (q := fun x ↦ exp (-(‖x.1‖ ^ 2 + ‖x.2‖ ^ 2))) hp₀ hpB hp
    (ae_of_all _ fun _ ↦ exp_pos _) ?_ ?_
  · simp only [neg_add, exp_add]
    exact integrable_exp_neg_norm_sq.mul_prod integrable_exp_neg_norm_sq
  · simpa only [log_exp, mul_neg, mul_comm] using! hm.neg

end MeasureTheory
