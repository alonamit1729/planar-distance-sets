module

public import Application.ReferenceRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing tangent and ambient Gaussian log densities

The Gaussian normalization terms cancel for a tangent space of half the
ambient dimension. A bounded displacement of the center leaves an error
controlled by a quadratic function of the original noise.
-/

public section

open Real

namespace PriceEntropy

variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] {σ R : ℝ}

private theorem log_gaussianDifference (hs : 0 < σ) (u : X × X) :
    log (gaussianDifference σ u) =
      (-(Module.finrank ℝ X : ℝ) / 2) * log (2 * π) -
        (Module.finrank ℝ X : ℝ) * log σ + -(‖u.1 - u.2‖ ^ 2) / (2 * σ ^ 2) := by
  unfold gaussianDifference radialGaussian
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_rpow (by positivity), log_pow, log_exp]

private theorem square_shift {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbr : b ≤ r)
    (hr : 0 ≤ R) (h : |a - b| ≤ R) : |a ^ 2 - b ^ 2| ≤ R * (2 * r + R) := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb), mul_comm]
  exact mul_le_mul h (by linarith only [hbr, (abs_le.mp h).2]) (add_nonneg ha hb) hr

private theorem shifted_quadratic_bound {a b r q : ℝ} (hs : 0 < σ) (hr : 0 ≤ R)
    (ha : 0 ≤ a) (ht : a - r ≤ R)
    (h₁ : |a ^ 2 - r ^ 2| ≤ R * (2 * r + R))
    (h₂ : |b ^ 2 - q ^ 2| ≤ R * (2 * r + R)) :
    |(a ^ 2 - 2 * b ^ 2) / (4 * σ ^ 2) - 2 * ((R * a + R ^ 2) / σ ^ 2) -
      (r ^ 2 - 2 * q ^ 2) / (4 * σ ^ 2)| ≤
      (6 * (R / σ + (R / σ) ^ 2)) * (1 + (r / σ) ^ 2) := by
  rw [abs_le] at h₁ h₂
  calc
    _ ≤ (4 * R * r + 5 * R ^ 2) / σ ^ 2 := by
      rw [abs_le]
      constructor <;> field_simp <;>
        linarith only [h₁.1, h₁.2, h₂.1, h₂.2, mul_le_mul_of_nonneg_left ht hr,
          mul_nonneg hr ha, sq_nonneg R]
    _ = 4 * (R / σ) * (r / σ) + 5 * (R / σ) ^ 2 := by field_simp
    _ ≤ _ := by
      have h : r / σ ≤ 1 + (r / σ) ^ 2 := by linarith only [sq_nonneg (r / σ - 1 / 2)]
      have hR : 0 ≤ R / σ := div_nonneg hr hs.le
      linarith only [mul_le_mul_of_nonneg_left h hR, hR, sq_nonneg (R / σ),
        mul_nonneg (sq_nonneg (R / σ)) (sq_nonneg (r / σ)),
        mul_nonneg hR (sq_nonneg (r / σ))]

/-- With a contraction into a space of half the dimension, the difference
of the tangent and half the ambient log densities, corrected by twice the
shift error, differs from the original quadratic noise contrast by at
most a multiple of one plus the standardized squared noise. -/
theorem tangent_displacement (hs : 0 < σ) (hr : 0 ≤ R) (P : X →L[ℝ] T)
    (hp : ∀ x, ‖P x‖ ≤ ‖x‖) (hd : Module.finrank ℝ X = 2 * Module.finrank ℝ T)
    (u : X × X) (z : X) (hz : ‖u.2 - z‖ ≤ R) :
    |(log (gaussianDifference σ (P u.1, P u.2)) - log (gaussianDifference σ u) / 2 -
      2 * shiftError σ R u) -
      ((‖u.1 - z‖ ^ 2 - 2 * ‖P (u.1 - z)‖ ^ 2) / (4 * σ ^ 2))| ≤
      (6 * (R / σ + (R / σ) ^ 2)) * (1 + (‖u.1 - z‖ / σ) ^ 2) := by
  have h : ‖(u.1 - u.2) - (u.1 - z)‖ ≤ R := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact hz
  have h₁ := (abs_norm_sub_norm_le (u.1 - u.2) (u.1 - z)).trans h
  have h₂ := abs_norm_sub_norm_le (P (u.1 - u.2)) (P (u.1 - z))
  rw [← map_sub] at h₂
  have h₃ := h₂.trans ((hp _).trans h)
  have he : log (gaussianDifference σ (P u.1, P u.2)) - log (gaussianDifference σ u) / 2 =
      (‖u.1 - u.2‖ ^ 2 - 2 * ‖P (u.1 - u.2)‖ ^ 2) / (4 * σ ^ 2) := by
    rw [log_gaussianDifference hs, log_gaussianDifference hs, hd, Nat.cast_mul, Nat.cast_ofNat,
      map_sub]
    ring
  rw [he, shiftError]
  exact shifted_quadratic_bound hs hr (norm_nonneg _) (abs_le.mp h₁).2
    (square_shift (norm_nonneg _) (norm_nonneg _) le_rfl hr h₁)
    (square_shift (norm_nonneg _) (norm_nonneg _) (hp _) hr h₃)

end PriceEntropy
