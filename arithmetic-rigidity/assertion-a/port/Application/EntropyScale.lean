module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the error term in the endpoint entropy estimate

For an event preimage error of order `K^(-1/3)`, the square root from the
collision estimate leaves enough room for a finite, explicit cutoff. The
asymptotic result is uniform over the base size tending to infinity and
does not require monotonicity of the entropy cost.
-/

public section

open Real Filter Asymptotics

namespace PriceEntropy

/-- Explicit sufficient inequalities for absorbing the endpoint entropy error.
The loss is linear in the cost `A`, uniformly in `n` and the cutoff `K`. -/
theorem entropy_scale {D K n A : ℝ} (hd : 1 ≤ D) (hn : 2 ≤ n) (hK : 1 ≤ K)
    (ha : 1 ≤ A) (hA : A ≤ Real.log K / 6)
    (hL : 12 * Real.log (2 * Real.log (2 * n)) ≤ Real.log K) :
    (Real.log (Real.exp A * D) / 2 + 1) / (3 / 8) +
      Real.sqrt (Real.exp A * D) * Real.sqrt (K ^ (-(1 / 3) : ℝ)) * Real.log (n ^ 2) ≤
    (4 + 2 * Real.log D + Real.sqrt D) * A := by
  have hp : 0 < K := zero_lt_one.trans_le hK
  have hdp : 0 < D := zero_lt_one.trans_le hd
  have hnp : 0 < n := by linarith
  have hL' : 0 < 2 * log (2 * n) := mul_pos (by norm_num) (log_pos (by linarith))
  have hdecay : √(exp A) * √(K ^ (-(1 / 3) : ℝ)) ≤ (2 * log (2 * n))⁻¹ := by
    have hy := rpow_pos_of_pos hp (-(1 / 3) : ℝ)
    rw [sqrt_eq_rpow, sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), rpow_def_of_pos hy,
      rpow_def_of_pos hp, log_exp, log_exp, ← exp_add]
    conv_rhs => rw [← exp_log hL', ← exp_neg]
    rw [exp_le_exp]
    linarith
  have he : √(exp A) * √(K ^ (-(1 / 3) : ℝ)) * log (n ^ 2) ≤ 1 := by
    have hlog : 0 ≤ log (n ^ 2) := log_nonneg (by nlinarith)
    refine (mul_le_mul_of_nonneg_right hdecay hlog).trans ?_
    rw [inv_mul_le_iff₀ hL', mul_one, log_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (log_le_log hnp (by linarith)) (by norm_num)
  have hm : (log (exp A * D) / 2 + 1) / (3 / 8) ≤ (4 + 2 * log D) * A := by
    rw [log_mul (exp_pos _).ne' hdp.ne', log_exp]
    nlinarith [log_nonneg hd]
  rw [sqrt_mul (exp_pos A).le, add_mul (4 + 2 * log D)]
  apply add_le_add hm
  rw [mul_comm (√(exp A)), mul_assoc, mul_assoc]
  rw [mul_assoc] at he
  exact mul_le_mul_of_nonneg_left (he.trans ha) (sqrt_nonneg _)

/-- The two finite hypotheses on logarithms above, together with any fixed lower bound
on the cutoff, eventually hold at `K = exp(L^(3/20))` when `L = log(2n)` and
`A = o(L^(3/20))`, along arbitrary size sequences. -/
theorem eventually_entropy_scale_conditions (C : ℝ) {ι : Type*} {l : Filter ι} {n A : ι → ℝ}
    (hn : Tendsto n l atTop)
    (hA : A =o[l] fun i => log (2 * n i) ^ (3 / 20 : ℝ)) :
    ∀ᶠ i in l, let K := exp (log (2 * n i) ^ (3 / 20 : ℝ))
               2 ≤ n i ∧ 8 * C ≤ K ∧ A i ≤ log K / 6 ∧
                 12 * log (2 * log (2 * n i)) ≤ log K := by
  let L (i : ι) := log (2 * n i)
  have hL : Tendsto L l atTop :=
    tendsto_log_atTop.comp (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 20)).comp_tendsto hL
  have hK : Tendsto (fun i => exp (L i ^ (3 / 20 : ℝ))) l atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 20)).comp hL)
  filter_upwards [hK.eventually (eventually_ge_atTop (8 * C)), hn.eventually (eventually_ge_atTop 2), hL.eventually (eventually_ge_atTop 2),
    hA.bound (by norm_num : (0 : ℝ) < 1 / 6),
    hsmall.bound (by norm_num : (0 : ℝ) < 1 / 24)] with i hki hni hLi hai hsi
  have hl : 0 < L i := by linarith
  have hpow : 0 ≤ L i ^ (3 / 20 : ℝ) := by positivity
  change ‖A i‖ ≤ 1 / 6 * ‖L i ^ (3 / 20 : ℝ)‖ at hai
  change ‖log (L i)‖ ≤ 1 / 24 * ‖L i ^ (3 / 20 : ℝ)‖ at hsi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow] at hai hsi
  change 2 ≤ n i ∧ 8 * C ≤ exp (L i ^ (3 / 20 : ℝ)) ∧ A i ≤ log (exp (L i ^ (3 / 20 : ℝ))) / 6 ∧
    12 * log (2 * L i) ≤ log (exp (L i ^ (3 / 20 : ℝ)))
  rw [log_exp]
  refine ⟨hni, hki, ?_, ?_⟩
  · linarith only [le_abs_self (A i), hai]
  · rw [log_mul (by norm_num) hl.ne']
    linarith only [log_le_log (by norm_num) hLi, le_abs_self (log (L i)), hsi]

end PriceEntropy
