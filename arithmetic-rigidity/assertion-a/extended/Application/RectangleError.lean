module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# The common error in the rectangle estimates of §28
-/

public section
open Real
namespace PriceEntropy

/-- Both the loss from the exceptional population and the exponential tail fit the
same fifth-power error. The estimate also holds when the exceptional set is empty. -/
theorem rectangle_error {N η T : ℝ} (hN : 0 < N) (he : 0 ≤ η) (ht : 5 ≤ T) :
    let δ := η^(1/5:ℝ) + exp (-(T^3))
    0 < δ ∧ η * N ≤ N * δ^5 ∧ exp (-(T^4)) ≤ δ^5 ∧ exp (-(T^4)) ≤ δ := by
  intro δ
  have hp := rpow_nonneg he (1/5:ℝ)
  have hex := exp_pos (-(T^3))
  have hl : exp (-(T^3)) ≤ δ := le_add_of_nonneg_left hp
  have h₁ : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 5).trans ht
  have h₃ := pow_nonneg (zero_le_one.trans h₁) 3
  refine ⟨hex.trans_le hl, ?_, ?_, ?_⟩
  · rw [mul_comm η]
    apply mul_le_mul_of_nonneg_left _ hN.le
    have hη : (η^(1/5:ℝ))^5 = η := by
      rw [← rpow_mul_natCast he]
      norm_num
    exact hη.symm.le.trans (pow_le_pow_left₀ hp (le_add_of_nonneg_right hex.le) 5)
  · apply le_trans _ (pow_le_pow_left₀ hex.le hl 5)
    rw [← exp_nat_mul, Nat.cast_ofNat, exp_le_exp, mul_neg, neg_le_neg_iff, pow_succ' T 3]
    exact mul_le_mul_of_nonneg_right ht h₃
  · apply le_trans _ hl
    rw [exp_le_exp, neg_le_neg_iff, pow_succ' T 3]
    exact le_mul_of_one_le_left h₃ h₁

end PriceEntropy
