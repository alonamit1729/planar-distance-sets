module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponential saving after the Euler product in Price §28

The dimension-dependent losses from capacity and the archimedean sum,
and the error in the prime sum, are absorbed by the exceptional saving.
-/

public section
open Real
namespace PriceEntropy

/-- Scalar comparison from (28.10) and (28.11) to the saving in (28.9).
Here `E` is the Euler product bound and `D` bounds the extra relative cost
of designating a tested prime. The estimate is uniform in the mark weight. -/
theorem euler_scale {T n L V μ α E D : ℝ} {d : ℕ} (hT : 100 ≤ T)
    (hn : 0 ≤ n) (hl : 0 < L) (hV : 0 ≤ V) (hv : V ≤ n * exp T)
    (hd : (d:ℝ) ≤ (log T)^3) (he : 0 ≤ E)
    (he' : E ≤ exp (log L - (1-α)*μ + T^3)) (hD : 0 ≤ D) (hD' : D ≤ exp (-(T^6))) :
    (exp ((d:ℝ)*(8*T+4)) * V) * (360^d * (E * (exp (-(T^10)/2) + D))) ≤
      (n * L) * exp (-(1-α)*μ) * exp (-(T^4)) := by
  have h₁ : 1 ≤ T := by linarith only [hT]
  have h₀ := zero_le_one.trans h₁
  have h₂ : 10000 ≤ T^2 :=
    (by norm_num : (10000:ℝ) ≤ 100^2).trans (pow_le_pow_left₀ (by norm_num) hT _)
  have h₃ : T^3 ≤ T^4 := pow_le_pow_right₀ h₁ (by decide)
  have h₄ : T ≤ T^4 := le_self_pow₀ h₁ (by decide)
  have h₆ : 10000 * T^4 ≤ T^6 := by
    rw [show (6:ℕ) = 2+4 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have h₁₀ : 2 * T^6 ≤ T^10 := by
    rw [show (10:ℕ) = 4+6 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hT, h₄]) (by positivity)
  have err : exp (-(T^10)/2) + D ≤ exp T * exp (-(T^6)) := by
    calc
      _ ≤ exp (-(T^6)) + exp (-(T^6)) :=
        add_le_add (exp_le_exp.mpr (by linarith only [h₁₀])) hD'
      _ ≤ _ := by
        rw [← two_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hT, add_one_le_exp T]) (exp_pos _).le
  have hd' : (d:ℝ) ≤ T^3 := hd.trans
    (pow_le_pow_left₀ (log_nonneg h₁) (log_le_self h₀) _)
  have hc := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 8*T+4 by positivity)
  have hu := mul_le_mul_of_nonneg_left
    (log_le_self (by norm_num : (0:ℝ) ≤ 360)) (Nat.cast_nonneg d)
  have hexp : (360:ℝ)^d = exp ((d:ℝ) * log 360) := by
    rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 360)]
  calc
    _ ≤ (exp ((d:ℝ)*(8*T+4)) * V) *
        (360^d * (exp (log L - (1-α)*μ + T^3) * (exp T * exp (-(T^6))))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul he' err (by positivity) (he.trans he'))
          (by positivity)) (mul_nonneg (exp_pos _).le hV)
    _ ≤ (exp ((d:ℝ)*(8*T+4)) * (n * exp T)) *
        (360^d * (exp (log L - (1-α)*μ + T^3) * (exp T * exp (-(T^6))))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (exp_pos _).le) (by positivity)
    _ = n * exp ((d:ℝ)*(8*T+4) + T + ((d:ℝ) * log 360 +
        ((log L - (1-α)*μ + T^3) + (T + -(T^6))))) := by
      rw [hexp]
      simp only [exp_add]
      ring
    _ ≤ n * exp (log L + -(1-α)*μ + -(T^4)) := by
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hn
      linarith only [hc, hu, hd', h₃, h₄, h₆, pow_nonneg h₀ 4]
    _ = _ := by rw [exp_add, exp_add, exp_log hl, ← mul_assoc, ← mul_assoc]

end PriceEntropy
