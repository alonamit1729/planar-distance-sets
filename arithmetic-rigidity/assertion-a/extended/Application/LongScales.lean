module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scale comparisons for the long generators in §8.6
-/

public section
open Real

namespace PriceEntropy

/-- The inverse characteristic-polynomial loss costs at most four
additional powers of the scale parameter under the dimension bound.
The initial reading bound is independent of that choice. -/
theorem long_scales_of_powers {a b : ℕ} (ha : 3 ≤ a) (hb : a + 4 ≤ b)
    {Q : ℝ} (hQ : 100 ≤ Q) {d : ℕ} (hd : (d : ℝ) ≤ 40 * Q ^ 2) :
    (d : ℝ) * ((((d : ℝ) + 1) * Real.exp (Q ^ a)) ^ d * 10) ≤
        Real.exp (Q ^ b) / 4 ∧
    10 ≤ Real.exp (-(Q ^ 5100)) * Real.exp (Q ^ 5200) := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have h₀ := zero_le_one.trans hq
  have hexp (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  constructor
  · have h₁ : (d : ℝ) ≤ Q ^ 3 := by
      rw [pow_succ' Q 2]
      exact hd.trans (mul_le_mul_of_nonneg_right (by linarith only [hQ]) (sq_nonneg Q))
    have h₂ : (d : ℝ) + 1 + Q ^ a ≤ 3 * Q ^ a := by
      linarith only [h₁.trans (pow_le_pow_right₀ hq ha),
        one_le_pow₀ hq (n := a)]
    have h₃ : (d : ℝ) * ((d : ℝ) + 1 + Q ^ a) ≤ 3 * Q ^ (3 + a) := by
      apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans
      rw [mul_left_comm, ← pow_add]
    have h₄ : (d : ℝ) + ((d : ℝ) * ((d : ℝ) + 1 + Q ^ a) + 40) ≤ Q ^ b := by
      refine le_trans ?_ (pow_le_pow_right₀ hq (show (3 + a) + 1 ≤ b by omega))
      rw [pow_succ' Q (3 + a)]
      linarith only [h₃, h₁.trans (pow_le_pow_right₀ hq (Nat.le_add_right 3 a)),
        mul_le_mul_of_nonneg_right hQ (pow_nonneg h₀ (3 + a)), one_le_pow₀ hq (n := (3 + a))]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), mul_assoc, mul_assoc,
      show (10 : ℝ) * 4 = 40 by norm_num]
    apply le_trans _ (exp_le_exp.mpr h₄)
    rw [exp_add, exp_add, exp_nat_mul, exp_add]
    exact mul_le_mul (hexp d)
      (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hexp _) (exp_pos _).le) d)
        (hexp 40) (by norm_num) (by positivity))
      (by positivity) (exp_pos _).le
  · rw [← exp_add]
    apply le_trans _ (hexp _)
    have h₁ := pow_le_pow_right₀ hq (by decide : 5101 ≤ 5200)
    rw [pow_succ' Q 5100] at h₁
    linarith only [h₁, mul_le_mul_of_nonneg_right hQ (pow_nonneg h₀ 5100),
      one_le_pow₀ hq (n := 5100)]

/-- The inverse characteristic polynomial bound leaves a quarter turn
of phase on a long generator. The lower frequency cutoff gives an
initial row maximum of at least ten. -/
theorem long_scales {Q : ℝ} (hQ : 100 ≤ Q) {d : ℕ} (hd : (d : ℝ) ≤ 40 * Q ^ 2) :
    (d : ℝ) * ((((d : ℝ) + 1) * Real.exp (Q ^ 2010)) ^ d * 10) ≤
        Real.exp (Q ^ 2200) / 4 ∧
    10 ≤ Real.exp (-(Q ^ 5100)) * Real.exp (Q ^ 5200) :=
  long_scales_of_powers (a := 2010) (b := 2200) (by decide) (by decide) hQ hd

end PriceEntropy

