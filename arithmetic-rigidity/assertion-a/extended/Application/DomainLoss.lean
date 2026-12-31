module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Losses from sublists and exceptional domains in Price §28

The slack is measured on the logarithmic scale. The exponential decay of
the match count at large slack absorbs the fortieth power in the fifth moment.
-/

@[expose] public noncomputable section
open Real
namespace PriceEntropy

/-- Positive part of the logarithm of the ratio of domain volume to match count. -/
def domainSlack (M k : ℝ) : ℝ := max (log (M/k)) 0

/-- The loss `E_f` in (28.8), where `s` is the slack and `t` is the sum
of the reciprocals of the norms at the marked indices. -/
def domainError (T s t : ℝ) : ℝ := (1+s/T^100)^8 * exp (2*t)

/-- The loss is nonnegative, even on arguments outside the label set. -/
theorem domain_error_nonneg (T s t : ℝ) : 0 ≤ domainError T s t := by
  unfold domainError
  positivity

/-- In (28.8), the loss in the reciprocal sum on passing to a sublist
can be paid by the stated factors, with `q` the ratio of logarithmic sizes. -/
theorem sublist_cost {T s t μ ν q C : ℝ}
    (hT : 2 ≤ T) (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : 0 < q) (hc : 1 ≤ C)
    (hd : μ - ν ≤ 10*log (1+s/T^100) + log q + 2*t + log C) :
    exp (-3*ν/4) ≤ C * exp (-3*μ/4) * (q^(3/4:ℝ) * domainError T s t) := by
  have hT₀ : 0 < T := by linarith only [hT]
  have h₁ : 1 ≤ 1 + s/T^100 := le_add_of_nonneg_right (by positivity)
  rw [domainError, rpow_def_of_pos hq, ← exp_log (zero_lt_one.trans_le hc),
    ← exp_log (zero_lt_one.trans_le h₁), ← exp_nat_mul, Nat.cast_ofNat,
    ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [hd, log_nonneg h₁, log_nonneg hc, ht]

/-- A uniform loss bound for the nonexceptional domains preceding (28.9). -/
theorem domain_error_le {T s t : ℝ} (hT : 2 ≤ T)
    (hs : 0 ≤ s) (hsmall : s ≤ T^10) (ht : t ≤ 1) : domainError T s t ≤ exp 10 := by
  have h₁ : 1 ≤ T := by linarith only [hT]
  have h₀ := zero_lt_one.trans_le h₁
  have h : s/T^100 ≤ 1 := div_le_one_of_le₀
    (hsmall.trans (pow_le_pow_right₀ h₁ (by decide))) (by positivity)
  have h₂ : 1 + s/T^100 ≤ exp 1 := by linarith only [h, add_one_le_exp 1]
  unfold domainError
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ 8) (exp_pos _).le).trans
  rw [← exp_nat_mul, Nat.cast_ofNat, ← exp_add, exp_le_exp]
  linarith only [ht]

private theorem domain_pow_le {T s : ℝ} (hT : 2 ≤ T) (hs : 0 ≤ s) :
    (1+s/T^100)^40 ≤ exp (s/2) := by
  have h₁ : 1 ≤ T := by linarith only [hT]
  have h₀ := zero_lt_one.trans_le h₁
  have h₈₀ : 80 ≤ T^100 :=
    (by norm_num : (80:ℝ) ≤ 2^7).trans ((pow_le_pow_left₀ (by norm_num) hT 7).trans
      (pow_le_pow_right₀ h₁ (by decide)))
  have he : 1 + s/T^100 ≤ exp (s/T^100) := (add_comm _ _).trans_le (add_one_le_exp _)
  apply (pow_le_pow_left₀ (by positivity) he 40).trans
  rw [← exp_nat_mul, Nat.cast_ofNat, exp_le_exp, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₈₀ hs]

private theorem match_count_with_slack {k M H : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hH : 0 ≤ H) (hcap : k ≤ exp H * M) :
    k * exp (domainSlack M k) ≤ exp H * M := by
  rcases le_total (log (M/k)) 0 with h | h
  · rwa [domainSlack, max_eq_right h, exp_zero, mul_one]
  · rw [domainSlack, max_eq_left h, exp_log (div_pos hM hk), mul_div_cancel₀ _ hk.ne']
    exact le_mul_of_one_le_left hM.le (one_le_exp hH)

/-- The pointwise saving in the transition from (28.9) to (28.10).
The bound `k ≤ exp H * M` applies also when the slack is zero. For large
slack one keeps half the exponential saving after taking the fifth power. -/
theorem domain_loss_fifth {T k M H t : ℝ} (hT : 2 ≤ T) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 ≤ H) (hcap : k ≤ exp H * M) (ht : 0 ≤ t)
    (he : T^10 < domainSlack M k ∨ 1 < t) :
    k * domainError T (domainSlack M k) t ^ 5 ≤
      exp H * M * exp (10*t) * (exp (-(T^10)/2) + t) := by
  let s := domainSlack M k
  have hs : 0 ≤ s := le_max_right _ _
  have htail : exp (-s/2) ≤ exp (-(T^10)/2) + t := by
    rcases he with h | h
    · exact (exp_le_exp.mpr (by change T^10 < s at h; linarith only [h])).trans
        (le_add_of_nonneg_right ht)
    · exact ((exp_le_one_iff.mpr (by linarith only [hs])).trans h.le).trans
        (le_add_of_nonneg_left (exp_pos _).le)
  rw [domainError, mul_pow, ← pow_mul, ← exp_nat_mul, Nat.cast_ofNat,
    show 5*(2*t) = 10*t by ring, ← mul_assoc]
  calc
    _ ≤ k * exp (s/2) * exp (10*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (domain_pow_le hT hs) hk.le)
        (exp_pos _).le
    _ = k * exp s * exp (-s/2) * exp (10*t) := by
      rw [mul_assoc k (exp s) (exp (-s/2)), ← exp_add, show s + -s/2 = s/2 by ring]
    _ ≤ exp H * M * (exp (-(T^10)/2) + t) * exp (10*t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (match_count_with_slack hk hM hH hcap) htail (exp_pos _).le
          (mul_pos (exp_pos _) hM).le) (exp_pos _).le
    _ = _ := mul_right_comm _ _ _

end PriceEntropy
