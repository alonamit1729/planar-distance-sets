module

public import Reusable.Analysis.GaussianEnvelope
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization of translated radial Gaussians

With the standard volume on a finite-dimensional real inner product space,
the normalization constant is independent of the center and the scale.
-/

public section

open MeasureTheory

namespace Real

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A Gaussian of positive scale centered at `z` has total mass one. -/
theorem integral_radialGaussian_sub (z : X) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : X, radialGaussian (Module.finrank ℝ X)
      ((2 * Real.pi) ^ (-(Module.finrank ℝ X : ℝ) / 2 : ℝ)) σ ‖x - z‖) = 1 := by
  let D := Module.finrank ℝ X
  have hp : 0 < 2 * π := mul_pos (by norm_num) pi_pos
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hexp (x : X) : -(‖x‖ ^ 2) / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
    rw [div_eq_mul_inv, neg_mul, neg_mul, mul_comm]
  have hpow : (σ ^ 2) ^ ((D : ℝ) / 2) = σ ^ D := by
    rw [← rpow_natCast_mul hσ.le, Nat.cast_ofNat, show 2 * ((D : ℝ) / 2) = (D : ℝ) by ring,
      rpow_natCast]
  rw [integral_sub_right_eq_self (fun x : X =>
    radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) σ ‖x‖) z]
  simp only [radialGaussian, hexp]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    div_inv_eq_mul, show π * (2 * σ ^ 2) = 2 * π * σ ^ 2 by ring,
    mul_rpow hp.le (sq_nonneg σ), hpow, neg_div, rpow_neg hp.le,
    div_mul_eq_mul_div, ← mul_assoc, inv_mul_cancel₀ (rpow_pos_of_pos hp _).ne', one_mul,
    div_self (pow_pos hσ D).ne']

end Real
