module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale estimates for reciprocal prime squares in Price §28
-/

public section
open Real
namespace PriceEntropy

/-- The degree allowance fits the second-moment budget. For the tested primes,
the cutoff at `T^1000` leaves enough room to start a reciprocal-square tail at
the integer just above `exp (T^7)`, with the required exponential saving. -/
theorem prime_tail_scale {T d : ℝ} (ht : 10000 ≤ T) (hd : d ≤ (log T)^3) :
    100*d ≤ T^2 ∧ 100*d / exp (T^7) ≤ exp (-(T^6)) ∧ exp (T^7)+1 ≤ exp (T^1000) := by
  have ht₁ : 1 ≤ T := by linarith only [ht]
  have ht₀ := zero_lt_one.trans_le ht₁
  have ht₂ : 2 ≤ T := by linarith only [ht]
  have hlog : log T ≤ 3 * exp (log T/3) := by linarith only [add_one_le_exp (log T/3)]
  have hpow := pow_le_pow_left₀ (log_nonneg ht₁) hlog 3
  rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, show 3*(log T/3) = log T by ring,
    exp_log ht₀] at hpow
  have hcost : 100*d ≤ T^2 := by
    linarith only [hd, hpow, mul_le_mul_of_nonneg_right ht ht₀.le, ht₀]
  refine ⟨hcost, ?_, ?_⟩
  · have h₆ : T^2 ≤ T^6 := pow_le_pow_right₀ ht₁ (by decide)
    have h₇ : 2*T^6 ≤ T^7 := by
      rw [pow_succ' T 6]
      exact mul_le_mul_of_nonneg_right ht₂ (pow_nonneg ht₀.le _)
    rw [div_le_iff₀ (exp_pos _), ← exp_add]
    linarith only [hcost, h₆, h₇, add_one_le_exp (-(T^6)+T^7)]
  · have h₇ : 1 ≤ T^7 := one_le_pow₀ ht₁
    have h₈ : 2*T^7 ≤ T^8 := by
      rw [pow_succ' T 7]
      exact mul_le_mul_of_nonneg_right ht₂ (pow_nonneg ht₀.le _)
    calc
      _ ≤ exp (T^7) * exp 1 := by
        have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
        have h₁ := one_le_exp (zero_le_one.trans h₇)
        linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (exp_pos (T^7)).le]
      _ ≤ exp (T^8) := by rw [← exp_add, exp_le_exp]; linarith only [h₇, h₈]
      _ ≤ _ := exp_le_exp.mpr (pow_le_pow_right₀ ht₁ (by decide))

end PriceEntropy
