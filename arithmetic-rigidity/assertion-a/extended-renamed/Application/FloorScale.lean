module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Finite parameter inequalities for the integrated incidence estimate

The volume upper bound is used only through its logarithmic scale. The
Gaussian dilation estimate separates the cost of changing variance from
the cost of displacing a kernel by a bounded distance.
-/

public section

open Real

namespace PriceEntropy

/-- The weighted-moment error integrated over a region of volume `V`
remains bounded even after division by the square root of a positive
floor. The same region has total floor mass at most exp(−q). -/
theorem floor_scale {a b H K u V q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (hua : u + q ≤ a) (hb : b ≤ a)
    (hH : 4 * a + 1 ≤ H) (hk : 0 < K) (hK : 4 * H ≤ Real.log K) (hV : V ≤ Real.exp u) :
    (exp b ^ 2 / √K + exp b ^ 2 * exp (-2 * H)) / √(exp (-a)) * V ≤ 1 ∧
    exp (-a) * V ≤ exp (-q) := by
  have hua' : u ≤ a := by linarith
  have h₁ : exp b ^ 2 / √K / √(exp (-a)) * exp u ≤ exp (-1) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (exp_pos u).ne',
      log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_pow, log_sqrt hk.le, log_sqrt (exp_pos _).le, log_exp, log_exp, log_exp, log_exp]
    push_cast
    linarith
  have h₂ : exp b ^ 2 * exp (-2 * H) / √(exp (-a)) * exp u ≤ exp (-1) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (exp_pos u).ne',
      log_div (by positivity) (by positivity), log_mul (by positivity) (exp_pos _).ne',
      log_pow, log_sqrt (exp_pos _).le, log_exp, log_exp, log_exp, log_exp, log_exp]
    push_cast
    linarith
  have hhalf : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  constructor
  · refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤
      (exp b ^ 2 / √K + exp b ^ 2 * exp (-2 * H)) / √(exp (-a)))).trans ?_
    rw [add_div, add_mul]
    linarith only [h₁, h₂, hhalf]
  · refine (mul_le_mul_of_nonneg_left hV (exp_pos (-a)).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith only [hua]

/-- A variance dilation and a bounded displacement together cost at most
τ nats under the stated finite scale hypotheses. -/
theorem gaussian_dilation {D : ℕ} {ε R σ τ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hD : (D : ℝ) * ε ≤ τ / 2) (hR : R ^ 2 ≤ τ * ε * σ ^ 2) :
    (1 + ε) ^ D * exp (R ^ 2 / (2 * ε * σ ^ 2)) ≤ exp τ := by
  have h₁ : (D : ℝ) * log (1 + ε) ≤ τ / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)) hD
    linarith only [log_le_sub_one_of_pos (show 0 < 1 + ε by positivity)]
  have h₂ : R ^ 2 / (2 * ε * σ ^ 2) ≤ τ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hR]
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (exp_pos _).ne',
    log_pow, log_exp, log_exp]
  linarith only [h₁, h₂]

/-- The logarithmic scales of the two applications in §4. The log volume
bound is that of an enclosing cube in dimension at most `80 Q²`. -/
theorem floor_parameters {Q V L : ℝ} (hQ : 4 ≤ Q) (hV : Q ^ 30 ≤ V) (hL : 0 ≤ L)
    (hVL : V ≤ L ^ (2 / 25 : ℝ)) :
    240 * Q ^ 2 * V + Q ≤ V ^ (13 / 10 : ℝ) ∧
    Q ^ 11 ≤ V ^ (13 / 10 : ℝ) ∧
    4 * V ^ (13 / 10 : ℝ) + 1 ≤ V ^ (3 / 2 : ℝ) ∧
    4 * V ^ (3 / 2 : ℝ) ≤ log (exp (L ^ (3 / 20 : ℝ))) := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hq₀ := zero_le_one.trans hq
  have hv : 1 ≤ V := (one_le_pow₀ hq).trans hV
  have hv₀ := zero_lt_one.trans_le hv
  have hbig : 5 ≤ V ^ (1 / 5 : ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (pow_nonneg hq₀ 30) hV (by norm_num : (0 : ℝ) ≤ 1 / 5))
    rw [← rpow_natCast_mul hq₀]
    norm_num
    exact le_trans (by norm_num : (5 : ℝ) ≤ 4 ^ 6) (pow_le_pow_left₀ (by norm_num) hQ 6)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlog : 241 * Q ^ 2 ≤ V ^ (3 / 10 : ℝ) := by
      refine le_trans ?_ (rpow_le_rpow (pow_nonneg hq₀ 30) hV (by norm_num : (0 : ℝ) ≤ 3 / 10))
      rw [← rpow_natCast_mul hq₀]
      norm_num
      rw [show (9 : ℕ) = 7 + 2 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right
        (le_trans (by norm_num : (241 : ℝ) ≤ 4 ^ 7) (pow_le_pow_left₀ (by norm_num) hQ 7))
        (sq_nonneg _)
    rw [show (13 / 10 : ℝ) = 3 / 10 + 1 by norm_num, rpow_add hv₀, rpow_one]
    have hh : Q ≤ Q ^ 2 * V :=
      (le_self_pow₀ hq (by decide : (2 : ℕ) ≠ 0)).trans (le_mul_of_one_le_right (sq_nonneg Q) hv)
    linarith only [hh, mul_le_mul_of_nonneg_right hlog hv₀.le]
  · exact ((pow_le_pow_right₀ hq (by decide : 11 ≤ 30)).trans hV).trans
      (self_le_rpow_of_one_le hv (by norm_num))
  · rw [show (3 / 2 : ℝ) = 1 / 5 + 13 / 10 by norm_num, rpow_add hv₀]
    have ha := one_le_rpow hv (by norm_num : (0 : ℝ) ≤ 13 / 10)
    linarith only [ha, mul_le_mul_of_nonneg_right hbig (zero_le_one.trans ha)]
  · rw [log_exp, show (3 / 20 : ℝ) = 2 / 25 * (15 / 8) by norm_num, rpow_mul hL]
    refine le_trans ?_ (rpow_le_rpow hv₀.le hVL (by norm_num : (0 : ℝ) ≤ 15 / 8))
    rw [show (15 / 8 : ℝ) = 3 / 8 + 3 / 2 by norm_num, rpow_add hv₀]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (le_trans (by norm_num : (4 : ℝ) ≤ 5) hbig).trans
      (rpow_le_rpow_of_exponent_le hv (by norm_num))

/-- Volume of the enclosing cube at the scales of §4.3. -/
theorem floor_volume {Q V : ℝ} {D : ℕ} (hv : 1 ≤ V) (hd : (D : ℝ) ≤ 80 * Q ^ 2) :
    (2 * exp (2 * V)) ^ D ≤ exp (240 * Q ^ 2 * V) := by
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_pow, log_mul (by norm_num) (exp_pos _).ne',
    log_exp, log_exp]
  have hlog := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left (show log 2 + 2 * V ≤ 3 * V by linarith)
    (Nat.cast_nonneg D)) ?_
  linarith only [mul_le_mul_of_nonneg_right hd (zero_le_one.trans hv)]

/-- Explicit admissible dilation at the support and smoothing scales of §4.
The variance is `exp (J/8)^2` and the support radius is `exp (Q^8)`. -/
theorem gaussian_parameters {Q J : ℝ} {D : ℕ} (hQ : 4 ≤ Q) (hJ : Q ^ 12 ≤ J)
    (hd : (D : ℝ) ≤ 80 * Q ^ 2) :
    (D : ℝ) * exp (-(Q ^ 8)) ≤ exp (-Q) / 2 ∧
    exp (Q ^ 8) ^ 2 ≤ exp (-Q) * exp (-(Q ^ 8)) * exp (J / 8) ^ 2 := by
  have hq : 1 ≤ Q := by linarith
  have hq₂ : Q ≤ Q ^ 2 := le_self_pow₀ hq (by decide)
  have hq₈ : Q ≤ Q ^ 8 := le_self_pow₀ hq (by decide)
  constructor
  · have hq₆ : 161 ≤ Q ^ 6 :=
      le_trans (by norm_num : (161 : ℝ) ≤ 4 ^ 6) (pow_le_pow_left₀ (by norm_num) hQ 6)
    have hs := mul_le_mul_of_nonneg_right hq₆ (sq_nonneg Q)
    rw [← pow_add] at hs
    norm_num at hs
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), div_mul_eq_mul_div, ← exp_add]
    linarith only [hd, hs, hq₂, add_one_le_exp (-Q + Q ^ 8)]
  · have hq₄ : 16 ≤ Q ^ 4 :=
      le_trans (by norm_num : (16 : ℝ) ≤ 4 ^ 4) (pow_le_pow_left₀ (by norm_num) hQ 4)
    have hs := mul_le_mul_of_nonneg_right hq₄ (show 0 ≤ Q ^ 8 by positivity)
    rw [← pow_add] at hs
    norm_num at hs
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
    push_cast
    linarith only [hs, hJ, hq₈]

end PriceEntropy
