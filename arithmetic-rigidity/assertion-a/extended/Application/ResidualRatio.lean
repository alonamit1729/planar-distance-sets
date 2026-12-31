module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative accuracy of the residual ratio in §7.4 -/

public section

open Real

namespace PriceEntropy

/-- On matches with large residuals the quotient is nonzero and tracks
the multiplier. A single bounded value of the affine error controls its
constant term, and the lower bound on the multiplier gives relative accuracy. -/
theorem residual_ratio {W : ℝ} (hw : 10 ≤ W)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V →L[ℂ] ℂ) (c u : ℂ) (v v₀ : V) (w w' : ℂ)
    (hu : u ≠ 0) (hl : |log ‖u‖| ≤ 2071*W^3)
    (hv : ‖v‖ ≤ 1) (hv₀ : ‖v₀‖ ≤ 1)
    (hf : ‖f‖ ≤ 2*(1+‖u‖)*exp (W^400)) (hc : ‖f v₀+c‖ ≤ 1+‖u‖)
    (hact : w' = u*w + (f v+c))
    (hw₁ : exp (5*W^400) < ‖w‖) (hw₂ : exp (5*W^400) < ‖w'‖) :
    w'/w ≠ 0 ∧ ‖w'/w-u‖ ≤ exp (-1035*W^3)/128 * ‖u‖ := by
  have hW : 1 ≤ W := by linarith only [hw]
  have hW₀ := zero_le_one.trans hW
  have hu₀ := norm_pos_iff.mpr hu
  have hw₀ := (exp_pos _).trans hw₁
  have hn := norm_pos_iff.mp hw₀
  refine ⟨div_ne_zero (norm_pos_iff.mp ((exp_pos _).trans hw₂)) hn, ?_⟩
  have herr : ‖f v + c‖ ≤ 5*(1+‖u‖)*exp (W^400) := by
    have hdist : ‖v-v₀‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hv, hv₀])
    have hlin : ‖f (v-v₀)‖ ≤ ‖f‖*2 :=
      (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
    have hexp : 1+‖u‖ ≤ (1+‖u‖)*exp (W^400) :=
      le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))
    rw [show f v+c = f (v-v₀) + (f v₀+c) by rw [map_sub]; ring]
    exact (norm_add_le _ _).trans (by linarith only [hlin, hc, hf, hexp])
  have hrel : 1+‖u‖ ≤ 2*(exp (2071*W^3)*‖u‖) := by
    have h₁ : 1 ≤ exp (2071*W^3)*‖u‖ := by
      have h : 0 ≤ 2071*W^3 + log ‖u‖ := by linarith only [(abs_le.mp hl).1]
      simpa only [exp_add, exp_log hu₀] using one_le_exp_iff.mpr h
    have h₂ : ‖u‖ ≤ exp (2071*W^3)*‖u‖ :=
      le_mul_of_one_le_left hu₀.le (one_le_exp_iff.mpr (by positivity))
    linarith only [h₁, h₂]
  have hgap : 10000*W^3 ≤ W^400 := by
    have h₄ : 10000 ≤ W^4 := (show (10000 : ℝ) ≤ 10^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hw 4)
    apply (mul_le_mul_of_nonneg_right h₄ (pow_nonneg hW₀ 3)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hW (by decide)
  have hscale : 1280 * exp (2071*W^3) * exp (W^400) ≤ exp (-1035*W^3) * ‖w‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hw₁.le (exp_pos _).le)
    rw [← exp_add, ← log_le_iff_le_exp (by positivity), log_mul (by positivity) (exp_pos _).ne',
      log_mul (by norm_num) (exp_pos _).ne', log_exp, log_exp]
    linarith only [hgap, one_le_pow₀ hW (n := 3), log_le_self (by norm_num : (0 : ℝ) ≤ 1280)]
  rw [hact, add_div, mul_div_cancel_right₀ _ hn, add_sub_cancel_left, norm_div,
    div_le_iff₀ hw₀]
  calc
    _ ≤ 5*(1+‖u‖)*exp (W^400) := herr
    _ ≤ 5*(2*(exp (2071*W^3)*‖u‖))*exp (W^400) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrel (by norm_num)) (exp_pos _).le
    _ = 1280 * exp (2071*W^3) * exp (W^400) * (‖u‖/128) := by ring
    _ ≤ exp (-1035*W^3) * ‖w‖ * (‖u‖/128) := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by ring

end PriceEntropy
