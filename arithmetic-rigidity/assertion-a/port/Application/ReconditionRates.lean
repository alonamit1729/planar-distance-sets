module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform scales for reconditioning in §7.3

The contraction compensates for the errors from all coordinates at once.
The number of steps is large enough for the required growth and still
small enough for the total deletion bound.
-/

public section

open Filter Real

namespace PriceEntropy

/-- Simultaneous error, growth and loss bounds for the reconditioning
iteration over all dimensions through the embedding count. -/
theorem eventually_recondition_rates :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (log L)^10 →
      let W := log L
      let R := W^400
      let B := exp (W^350)
      let C := exp (W^330)
      let N := ⌈W^82⌉₊
      0 ≤ W ∧ 1 ≤ B ∧ 0 < C ∧ 1 ≤ exp (10*R) ∧
      exp R * exp (20*R) ≤ exp (W^600) ∧
      C * (m * B^m * exp (W^300 - R) + (m : ℝ)/B * 1) ≤ 1 ∧
      30*(m : ℝ)*R + (m : ℝ)*log 2 < N * log C ∧
      (N : ℝ) / L^(1/50 : ℝ) ≤ 1/L^(3/200 : ℝ) ∧ 8 ≤ L^(3/200 : ℝ) := by
  have ho := isLittleO_log_rpow_rpow_atTop ((83 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/200)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
    ho.bound zero_lt_one] with L hL hw hs
  intro m hm hm' W R B C N
  change 100 ≤ W at hw
  change (m : ℝ) ≤ W^10 at hm'
  have hL₀ := zero_lt_one.trans_le hL
  have hW : 1 ≤ W := by linarith only [hw]
  have hW₀ := zero_le_one.trans hW
  have hR : 0 ≤ R := pow_nonneg hW₀ _
  have hB : 0 < B := exp_pos _
  have hC : 0 < C := exp_pos _
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.mpr hm)
  have hsmall : W^83 ≤ L^(1/200 : ℝ) := by
    rw [rpow_natCast, norm_of_nonneg (pow_nonneg hW₀ _),
      norm_of_nonneg (rpow_nonneg hL₀.le _), one_mul] at hs
    exact hs
  have gap {a b : ℕ} (hab : a < b) : 100*W^a ≤ W^b := by
    apply (mul_le_mul_of_nonneg_right hw (pow_nonneg hW₀ a)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hW hab
  refine ⟨hW₀, one_le_exp_iff.mpr (pow_nonneg hW₀ _), hC, one_le_exp_iff.mpr (by positivity),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← exp_add, exp_le_exp]
    dsimp only [R]
    linarith only [gap (by decide : 400 < 600), pow_nonneg hW₀ 400]
  · have hmul : (m : ℝ) * W^350 ≤ W^360 := by
      apply (mul_le_mul_of_nonneg_right hm' (pow_nonneg hW₀ 350)).trans_eq
      rw [← pow_add]
    have herr : (m : ℝ) * B^m * exp (W^300 - R) ≤ m/B := by
      rw [div_eq_mul_inv, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hm₀.le
      dsimp only [B, R]
      rw [← exp_nat_mul, ← exp_add, ← exp_neg, exp_le_exp]
      linarith only [hmul, gap (by decide : 360 < 400), pow_nonneg hW₀ 360,
        pow_le_pow_right₀ hW (by decide : 300 ≤ 360),
        pow_le_pow_right₀ hW (by decide : 350 ≤ 360)]
    rw [mul_one]
    apply (mul_le_mul_of_nonneg_left (add_le_add_left herr _) hC.le).trans
    rw [← two_mul, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hB, one_mul]
    dsimp only [B, C]
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_exp, log_mul (by norm_num) hm₀.ne']
    linarith only [log_le_self (by norm_num : (0 : ℝ) ≤ 2), log_le_self hm₀.le, hm',
      gap (by decide : 330 < 350), pow_le_pow_right₀ hW (by decide : 10 ≤ 330),
      one_le_pow₀ hW (n := 330)]
  · have hmul : (m : ℝ) * R ≤ W^410 := by
      apply (mul_le_mul_of_nonneg_right hm' hR).trans_eq
      dsimp only [R]
      rw [← pow_add]
    have hsteps : W^412 ≤ (N : ℝ) * log C := by
      dsimp only [C]
      rw [log_exp]
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (show W^82 ≤ (N : ℝ) from Nat.le_ceil _) (pow_nonneg hW₀ 330))
      rw [← pow_add]
    have hlog := mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0 : ℝ) ≤ 2)) hm₀.le
    linarith only [hmul, hsteps, hlog, hm', gap (by decide : 410 < 412),
      pow_le_pow_right₀ hW (by decide : 10 ≤ 410), one_le_pow₀ hW (n := 410)]
  · have hN : (N : ℝ) ≤ W^83 := by
      have hh : (N : ℝ) < W^82+1 := Nat.ceil_lt_add_one (pow_nonneg hW₀ _)
      linarith only [hh, gap (by decide : 82 < 83), one_le_pow₀ hW (n := 82)]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    apply (mul_le_mul_of_nonneg_right (hN.trans hsmall) (by positivity : 0 ≤ L^(3/200 : ℝ))).trans
    rw [← rpow_add hL₀]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  · calc
      8 ≤ W := by linarith only [hw]
      _ ≤ W^83 := le_self_pow₀ hW (by decide)
      _ ≤ L^(1/200 : ℝ) := hsmall
      _ ≤ _ := rpow_le_rpow_of_exponent_le hL (by norm_num)

end PriceEntropy
