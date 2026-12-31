module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform projection parameters for §7.2

When the dimension and the number of embeddings are allowed to grow,
the logarithmic projection scale still fits inside the prescribed disk
range. The same comparison of powers covers the losses for exceptional
segments and for the common set of points.
-/

public section

open Filter Real

namespace PriceEntropy

/-- One threshold in `L` works in all dimensions through the number of
embeddings, and for all population sizes in the last two inequalities. -/
theorem eventually_projection_parameters :
    ∀ᶠ L : ℝ in atTop, ∀ {d r : ℕ}, 1 ≤ d → d ≤ r → (r : ℝ) ≤ (log L)^10 →
      let W := log L
      let h := W^100
      let H := W^200
      let H₁ := 1000 * (r : ℝ)^2 * H
      10 ≤ h ∧ h ≤ H ∧ (d : ℝ) ≤ H ∧ 100 * (d : ℝ)^2 * H ≤ H₁ ∧
      2071 * W^3 ≤ H₁ ∧ W^3 ≤ H₁ ∧ H₁ ≤ L^(1/100 : ℝ) ∧
      1100 * (d : ℝ) * H₁ ≤ W^300 ∧ (r : ℝ) * exp (-W^3) ≤ 1/L^(1/20 : ℝ) ∧
      ∀ n : ℝ, 0 ≤ n → (d : ℝ)^2 * (2*n/L^(3/100 : ℝ)) ≤ n/L^(1/50 : ℝ) ∧
        n/L^(1/50 : ℝ) ≤ n/4 := by
  have ho := isLittleO_log_rpow_rpow_atTop ((221 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2071 : ℝ)),
    ho.bound zero_lt_one] with L hL hw hs
  intro d r hd hdr hr W h H H₁
  change 2071 ≤ W at hw
  change (r : ℝ) ≤ W^10 at hr
  have hW : 1 ≤ W := by linarith only [hw]
  have hW₀ := zero_le_one.trans hW
  have hl := zero_lt_one.trans_le hL
  have hsmall : W^221 ≤ L^(1/100 : ℝ) := by
    rw [rpow_natCast, norm_of_nonneg (pow_nonneg hW₀ _),
      norm_of_nonneg (rpow_nonneg hl.le _), one_mul] at hs
    exact hs
  have hgap {a b c : ℝ} (hc : c ≤ L^(1/100 : ℝ)) (hab : 1/100 + a ≤ b) :
      c * L^a ≤ L^b := by
    apply (mul_le_mul_of_nonneg_right hc (rpow_nonneg hl.le _)).trans
    rw [← rpow_add hl]
    exact rpow_le_rpow_of_exponent_le hL hab
  have hdr' : (d : ℝ) ≤ r := Nat.cast_le.mpr hdr
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast hd.trans hdr
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hdr' 2
  have hr₂ : (r : ℝ)^2 ≤ W^20 := by
    rw [show 20 = 10 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
  have hH : 0 ≤ H := pow_nonneg hW₀ _
  have hlow : H ≤ H₁ := le_mul_of_one_le_left hH
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hr₁))
  have hhigh : H₁ ≤ W^221 := by
    calc
      _ ≤ W * W^20 * W^200 := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith only [hw]) hr₂ (sq_nonneg _) hW₀) hH
      _ = _ := by rw [← pow_succ', ← pow_add]
  refine ⟨?_, pow_le_pow_right₀ hW (by decide : 100 ≤ 200),
    (hdr'.trans hr).trans (pow_le_pow_right₀ hW (by decide : 10 ≤ 200)), ?_, ?_,
    (pow_le_pow_right₀ hW (by decide : 3 ≤ 200)).trans hlow, hhigh.trans hsmall, ?_, ?_, ?_⟩
  · exact (show 10 ≤ W by linarith only [hw]).trans (le_self_pow₀ hW (by decide : 100 ≠ 0))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hsq (sq_nonneg _)
      (by norm_num)) hH
  · calc
      _ ≤ W * W^3 := mul_le_mul_of_nonneg_right hw (pow_nonneg hW₀ _)
      _ = W^4 := (pow_succ' W 3).symm
      _ ≤ H₁ := (pow_le_pow_right₀ hW (by decide : 4 ≤ 200)).trans hlow
  · calc
      _ ≤ W * W^10 * W^221 := mul_le_mul
        (mul_le_mul (by linarith only [hw]) (hdr'.trans hr) (Nat.cast_nonneg _) hW₀)
        hhigh (hH.trans hlow) (by positivity)
      _ = W^232 := by rw [← pow_succ', ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hW (by decide)
  · rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity), one_mul]
    have hr' := (hr.trans (pow_le_pow_right₀ hW (by decide : 10 ≤ 221))).trans hsmall
    calc
      _ ≤ L^(1 : ℝ) := hgap hr' (by norm_num)
      _ = exp W := (rpow_one L).trans (exp_log hl).symm
      _ ≤ _ := exp_le_exp.mpr (le_self_pow₀ hW (by decide))
  · intro n hn
    have hpair : (d : ℝ)^2 * 2 ≤ L^(1/100 : ℝ) := by
      calc
        _ ≤ W^20 * W := mul_le_mul (hsq.trans hr₂) (by linarith only [hw])
          zero_le_two (pow_nonneg hW₀ _)
        _ = W^21 := (pow_succ W 20).symm
        _ ≤ _ := (pow_le_pow_right₀ hW (by decide : 21 ≤ 221)).trans hsmall
    have h₄ : 4 ≤ L^(1/50 : ℝ) := by
      calc
        _ ≤ W := by linarith only [hw]
        _ ≤ W^221 := le_self_pow₀ hW (by decide)
        _ ≤ _ := hsmall.trans (rpow_le_rpow_of_exponent_le hL (by norm_num))
    refine ⟨?_, div_le_div_of_nonneg_left hn (by norm_num) h₄⟩
    rw [← mul_div_assoc, ← mul_assoc, mul_comm _ n,
      div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgap hpair (by norm_num)) hn

end PriceEntropy
