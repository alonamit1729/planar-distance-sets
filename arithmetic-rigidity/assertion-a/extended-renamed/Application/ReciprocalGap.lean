module

public import Application.ReciprocalBlock
import Mathlib.Tactic.Positivity

/-!
# Reciprocal separation for §8.5

Two scalar separations, one per embedding, bound the norm of the
difference on every vector without a loss depending on dimension.
-/

public section
open Real
namespace PriceEntropy
namespace Reciprocal

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

variable {k : Type} [RCLike k]
local notation "V" => BlockCol k

/-- Squared norm of the displacement between two reciprocal maps. -/
theorem norm_action_sub_sq (a b : k) (v : V) :
    ‖action a v - action b v‖ ^ 2 =
      ‖a - b‖ ^ 2 * ‖v 0‖ ^ 2 + ‖a⁻¹ - b⁻¹‖ ^ 2 * ‖v 1‖ ^ 2 := by
  rw [action_apply, action_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖a * v 0 - b * v 0‖ ^ 2 + ‖a⁻¹ * v 1 - b⁻¹ * v 1‖ ^ 2 = _
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, mul_pow, mul_pow]

variable {Y γ : Type} {Q : ℝ}

/-- Transfer two scalar lower and upper bounds on the differences of the
reciprocal multipliers to a pointwise bound on the comparison maps. -/
theorem norm_comparisonMap_block_sub (z : Y → V) (a : γ → k) (ha : ∀ j, a j ≠ 0)
    (hb : ∀ j, ‖a j‖ + ‖(a j)⁻¹‖ ≤ exp (Q ^ 4 / 2)) (j l : γ) {c C : ℝ} (hc : 0 ≤ c)
    (h₁ : c ≤ ‖a j - a l‖) (h₂ : c ≤ ‖(a j)⁻¹ - (a l)⁻¹‖)
    (h₃ : ‖a j - a l‖ ≤ C) (h₄ : ‖(a j)⁻¹ - (a l)⁻¹‖ ≤ C) (v : V) :
    c * ‖v‖ ≤ ‖(block z a ha hb).comparisonMap j v - (block z a ha hb).comparisonMap l v‖ ∧
    ‖(block z a ha hb).comparisonMap j v - (block z a ha hb).comparisonMap l v‖ ≤ C * ‖v‖ := by
  rw [comparisonMap_block,comparisonMap_block]
  have hC := (norm_nonneg _).trans h₃
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [norm_action_sub_sq,mul_pow,EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc h₁ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc h₂ _) (sq_nonneg _))
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_action_sub_sq,mul_pow,EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₃ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₄ _) (sq_nonneg _))

end Reciprocal
end PriceEntropy

