module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Accumulated costs of the §7 chart induction

The threshold is independent of the sample size and the length of the
initial segment of the embedding list already treated. The comparison
allowance can therefore be fixed once, before normalizing any chart.
-/

public section

open Filter Real
namespace PriceEntropy

/-- The losses of the initial common coordinate choice and at most `r`
steps of bounded extension, grid extraction, reconditioning and cell
trimming fit the terminal point allowance. Four cubic charges per
embedding fit one additional comparison coefficient. -/
theorem eventually_chart_budget :
    ∀ᶠ L : ℝ in atTop, ∀ n r : ℝ, 0 ≤ n → 0 ≤ r → r ≤ (log L)^10 →
      1 ≤ log L ∧ (log L)^3 ≤ L^(1/100:ℝ) ∧
      r*n^2*exp (-(log L)^3) ≤ n^2/L^(1/10:ℝ) ∧
      4*r*n^3 ≤ L^(4/25:ℝ)*n^3 ∧
      r*(n/L^(3/50:ℝ)) + r*(n/L^(3/100:ℝ) +
        (n/L^(3/20:ℝ) + n/L^(3/200:ℝ) + n*exp (-10*(log L)^100))) ≤ n/L^(1/100:ℝ) ∧
      n/L^(1/100:ℝ) ≤ n/8 := by
  have ho := isLittleO_log_rpow_rpow_atTop ((10:ℕ):ℝ) (by norm_num : (0:ℝ) < 1/200)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually
      (eventually_ge_atTop (8:ℝ)), ho.bound (by norm_num : (0:ℝ) < 1/5)] with L hL hw ht hs
  intro n r hn hr hr'
  have hl := zero_lt_one.trans_le hL
  rw [rpow_natCast, norm_of_nonneg (pow_nonneg (zero_le_one.trans hw) _),
    norm_of_nonneg (rpow_nonneg hl.le _)] at hs
  have hs₅ : 5*r ≤ L^(1/200:ℝ) := by linarith only [hr',hs]
  have hrpow : r ≤ L^(1/200:ℝ) := by linarith only [hr,hs₅]
  have he : L ≤ exp ((log L)^3) :=
    (exp_log hl).symm.trans_le (exp_le_exp.mpr (le_self_pow₀ hw (by decide : 3 ≠ 0)))
  refine ⟨hw, ?_, ?_, ?_, ?_, div_le_div_of_nonneg_left hn (by norm_num) ht⟩
  · have hw' : (log L)^10 ≤ L^(1/200:ℝ) := by
      linarith only [hs, pow_nonneg (zero_le_one.trans hw) 10]
    exact (pow_le_pow_right₀ hw (by decide : 3 ≤ 10)).trans
      (hw'.trans (rpow_le_rpow_of_exponent_le hL (by norm_num)))
  · rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm r, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (mul_le_mul_of_nonneg_right hrpow (by positivity : 0 ≤ L^(1/10:ℝ))).trans
    rw [← rpow_add hl]
    exact (rpow_le_self_of_one_le hL (by norm_num)).trans he
  · exact mul_le_mul_of_nonneg_right ((show 4*r ≤ L^(1/200:ℝ) by
      linarith only [hr,hs₅]).trans (rpow_le_rpow_of_exponent_le hL (by norm_num))) (by positivity)
  · have hc (a : ℝ) (ha : 3/200 ≤ a) : n/L^a ≤ n/L^(3/200:ℝ) :=
      div_le_div_of_nonneg_left hn (by positivity) (rpow_le_rpow_of_exponent_le hL ha)
    have hx : n*exp (-10*(log L)^100) ≤ n/L^(3/200:ℝ) := by
      rw [neg_mul, exp_neg, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left hn (by positivity)
      apply (rpow_le_self_of_one_le hL (by norm_num)).trans
      apply he.trans
      rw [exp_le_exp]
      linarith only [pow_le_pow_right₀ hw (by decide : 3 ≤ 100), pow_nonneg
        (zero_le_one.trans hw) 100]
    have hb : 5*r*(n/L^(3/200:ℝ)) ≤ n/L^(1/100:ℝ) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
        mul_comm _ n, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hn
      apply (mul_le_mul_of_nonneg_right hs₅ (by positivity : 0 ≤ L^(1/100:ℝ))).trans
      rw [← rpow_add hl]
      exact rpow_le_rpow_of_exponent_le hL (by norm_num)
    apply le_trans _ hb
    rw [← mul_add]
    have hcost := add_le_add (hc (3/50) (by norm_num))
      (add_le_add (hc (3/100) (by norm_num))
        (add_le_add (add_le_add (hc (3/20) (by norm_num))
          (le_refl (n/L^(3/200:ℝ)))) hx))
    linarith only [mul_le_mul_of_nonneg_left hcost hr]

end PriceEntropy
