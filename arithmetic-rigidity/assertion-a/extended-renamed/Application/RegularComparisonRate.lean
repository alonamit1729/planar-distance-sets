module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint loss of points, segments and comparisons in §7 -/

public section
open Filter Real
namespace PriceEntropy

/-- The point and probability losses admit one threshold independent of
the population size. The comparison allowance uses exponent `0.16` to
include the successive restrictions of the motion family. -/
theorem eventually_regular_comparison_rate {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {n r p d u : ℝ}, 2 ≤ n → 0 ≤ r → r ≤ (log L)^10 →
      0 ≤ d → 0 ≤ u → n-p ≤ r*(n/L^(3/50:ℝ)) → d ≤ r*n^2*exp (-(log L)^3) →
      u ≤ A*L^(4/25:ℝ)*n^3 →
      n-p ≤ n/L^(1/20:ℝ) ∧
      8*(n-p)/n + 4*d/n^2 + 2*√(u/(n^3*(L^(9/20:ℝ)))) ≤ 1/L^(1/20:ℝ) ∧
      1/L^(1/20:ℝ) ≤ 1/2 := by
  have ho := isLittleO_log_rpow_rpow_atTop ((10:ℕ):ℝ) (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually
      (eventually_ge_atTop (max 2 (16*√A))),
    ho.bound (by norm_num : (0:ℝ) < 1/16)] with L hL hw ht hs
  intro n r p d u hn hr hr' _ _ hp hd hu
  have hn₀ := zero_lt_two.trans_le hn
  have hl := zero_lt_one.trans_le hL
  have hsmall (x : ℝ) (hx : 16*x ≤ L^(1/100:ℝ)) :
      x/L^(3/50:ℝ) ≤ 1/L^(1/20:ℝ)/16 := by
    rw [le_div_iff₀ (by norm_num), div_mul_eq_mul_div, mul_comm x 16,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ L^(1/20:ℝ))).trans
    rw [← rpow_add hl]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hr₁ : r/L^(3/50:ℝ) ≤ 1/L^(1/20:ℝ)/16 := by
    rw [rpow_natCast, norm_of_nonneg (pow_nonneg (zero_le_one.trans hw) _),
      norm_of_nonneg (rpow_nonneg hl.le _)] at hs
    exact hsmall r (by linarith only [hr',hs])
  have hp₁ : (n-p)/n ≤ 1/L^(1/20:ℝ)/16 := by
    apply le_trans _ hr₁
    rw [div_le_iff₀ hn₀,div_mul_eq_mul_div,mul_div_assoc]
    exact hp
  have hd₁ : d/n^2 ≤ 1/L^(1/20:ℝ)/16 := by
    have he : L^(3/50:ℝ) ≤ exp ((log L)^3) :=
      (rpow_le_self_of_one_le hL (by norm_num)).trans
        ((exp_log hl).symm.trans_le (exp_le_exp.mpr (le_self_pow₀ hw (by decide : 3 ≠ 0))))
    apply le_trans _ hr₁
    rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div]
    rw [exp_neg,← div_eq_mul_inv] at hd
    exact hd.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) he)
  have hu₁ : √(u/(n^3*(L^(9/20:ℝ)))) ≤ 1/L^(1/20:ℝ)/16 := by
    have hu' : u/(n^3*(L^(9/20:ℝ))) ≤ A*L^(4/25:ℝ)/(L^(9/20:ℝ)) := by
      refine (div_le_div_of_nonneg_right hu (by positivity)).trans_eq ?_
      rw [mul_comm _ (n^3),mul_div_mul_left _ _ (pow_pos hn₀ 3).ne']
    apply le_trans _ (hsmall (√A) ((le_max_right _ _).trans ht))
    refine sqrt_le_iff.mpr ⟨by positivity,hu'.trans ?_⟩
    rw [div_pow,sq_sqrt hA,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA
    rw [← rpow_mul_natCast hl.le,← rpow_add hl]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hpos : 0 ≤ 1/L^(1/20:ℝ) := by positivity
  refine ⟨?_,?_,?_⟩
  · have h : (n-p)/n ≤ 1/L^(1/20:ℝ) := by linarith only [hp₁,hpos]
    rw [div_le_iff₀ hn₀,div_mul_eq_mul_div,one_mul] at h
    exact h
  · rw [mul_div_assoc,mul_div_assoc]
    linarith only [hp₁,hd₁,hu₁,hpos]
  · exact div_le_div_of_nonneg_left zero_le_one zero_lt_two
      (((le_max_left _ _).trans ht).trans (rpow_le_rpow_of_exponent_le hL (by norm_num)))

end PriceEntropy
