module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The anisotropic grid scales in §7.1

The degree, cell count and accumulated errors have simultaneous bounds
uniform in the dimension. All finite power comparisons are made in
`W = log L`. Only the passage to the comparison budget uses a limit.
-/

public section

open Filter Real

namespace PriceEntropy

private theorem anisotropic_gap {W : ℝ} (hw : 10000 ≤ W) {a b : ℕ} (hab : a < b) :
    10000 * W^a ≤ W^b := by
  have hW : 1 ≤ W := by linarith only [hw]
  apply (mul_le_mul_of_nonneg_right hw (pow_nonneg (zero_le_one.trans hW) a)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hW hab

private theorem anisotropic_grid_bound {W : ℝ} {m : ℕ}
    (hw : 10000 ≤ W) (hm : 1 ≤ (m : ℝ)) (hm' : (m : ℝ) ≤ W^10)
    (hlog : log m ≤ 10*W) :
    let u := exp (2071*W^3)
    let U := 8*(m : ℝ)*u
    (2*((U+1)*(2*(m : ℝ))+2)+2)^(2*m) ≤ exp (W^20) := by
  intro u U
  have hW : 1 ≤ W := by linarith only [hw]
  have hW₀ := zero_le_one.trans hW
  have hu : 1 ≤ u := one_le_exp_iff.mpr (by positivity)
  have hu₀ := zero_lt_one.trans_le hu
  have hm₀ := zero_lt_one.trans_le hm
  have hbase : 2*((U+1)*(2*(m : ℝ))+2)+2 ≤ exp (W^4) := by
    calc
      _ ≤ 42*(m : ℝ)^2*u := by
        have hbig : (m : ℝ) ≤ (m : ℝ)^2*u :=
          (le_self_pow₀ hm (by decide : 2 ≠ 0)).trans
            (le_mul_of_one_le_right (sq_nonneg _) hu)
        dsimp only [U]
        linarith only [hm, hbig]
      _ ≤ _ := by
        apply (log_le_iff_le_exp (by positivity)).mp
        rw [log_mul (by positivity) hu₀.ne', log_mul (by norm_num) (by positivity),
          log_pow, Nat.cast_ofNat, show log u = 2071*W^3 from log_exp _]
        linarith only [hlog, hW, le_self_pow₀ hW (by decide : 3 ≠ 0),
          log_le_self (by norm_num : (0 : ℝ) ≤ 42), anisotropic_gap hw (by decide : 3 < 4)]
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  apply (pow_le_pow_left₀ (by positivity) hbase (2*m)).trans
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, exp_le_exp]
  calc
    _ ≤ 2*W^10*W^4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm' zero_le_two) (pow_nonneg hW₀ _)
    _ = 2*W^14 := by rw [mul_assoc, ← pow_add]
    _ ≤ _ := by linarith only [pow_nonneg hW₀ 14, anisotropic_gap hw (by decide : 14 < 20)]

private theorem anisotropic_comparison_bound {W : ℝ} {m : ℕ}
    (hw : 10000 ≤ W) (hm : (m : ℝ) ≤ W^10) :
    W^20 + 2*(m : ℝ)*(log 4 + (10*W^400 + m*W^650)) ≤ W^671 := by
  have hW : 1 ≤ W := by linarith only [hw]
  have hW₀ := zero_le_one.trans hW
  have hf : (m : ℝ)*W^650 ≤ W^660 := by
    apply (mul_le_mul_of_nonneg_right hm (pow_nonneg hW₀ 650)).trans_eq
    rw [← pow_add]
  have hcost : log 4 + (10*W^400 + m*W^650) ≤ 15*W^660 := by
    linarith only [hf, log_le_self (by norm_num : (0 : ℝ) ≤ 4),
      pow_le_pow_right₀ hW (by decide : 400 ≤ 660), one_le_pow₀ hW (n := 660)]
  calc
    _ ≤ W^20 + 2*(m : ℝ)*(15*W^660) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hcost (by positivity)) _
    _ ≤ W^20 + 2*W^10*(15*W^660) :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm zero_le_two) (by positivity)) _
    _ = W^20 + 30*W^670 := by ring
    _ ≤ _ := by linarith only [pow_le_pow_right₀ hW (by decide : 20 ≤ 670),
      pow_nonneg hW₀ 670, anisotropic_gap hw (by decide : 670 < 671)]

/-- Simultaneous parameter inequalities for the grid in §7.1. The last
bound covers all word scales through `exp (W^600)`. -/
theorem eventually_anisotropic_rates :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (log L)^10 →
      let W := log L
      let R := W^400
      let F := W^650
      let u := exp (2071*W^3)
      let U := 8*(m : ℝ)*u
      let b := exp (W^20)
      0 ≤ W ∧ 1 ≤ u ∧ 2*u*(m*exp (20*R-F)) ≤ 1 ∧
      (2*((U+1)*(2*(m : ℝ))+2)+2)^(2*m) ≤ b ∧
      b*exp (2*(m : ℝ)*(log 4+(10*R+m*F))) ≤ exp (L^(3/20 : ℝ)) ∧
      (10*L*1*b)^100 ≤ exp (W^40) ∧ b ≤ exp (W^100/100) ∧
      20*R ≤ W^600 ∧ exp (20*R)^m * exp (W^600) ≤ exp F := by
  have ho := isLittleO_log_rpow_rpow_atTop ((671 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 3/20)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (10000 : ℝ)),
    ho.bound zero_lt_one] with L hL hw hs
  intro m hm hm' W R F u U b
  change 10000 ≤ W at hw
  change (m : ℝ) ≤ W^10 at hm'
  have hW : 1 ≤ W := by linarith only [hw]
  have hW₀ := zero_le_one.trans hW
  have hL₀ := zero_lt_one.trans_le hL
  have hm₁ : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hlog : log m ≤ 10*W := by
    apply (log_le_log hm₀ hm').trans
    rw [log_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (log_le_self hW₀) (by norm_num)
  have hu : 1 ≤ u := one_le_exp_iff.mpr (by positivity)
  have hu₀ := zero_lt_one.trans_le hu
  refine ⟨hW₀, hu, ?_, anisotropic_grid_bound hw hm₁ hm' hlog, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← exp_zero, ← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hu₀.ne', log_mul hm₀.ne' (exp_pos _).ne',
      show log u = 2071*W^3 from log_exp _, log_exp]
    dsimp only [R,F]
    linarith only [log_le_self (by norm_num : (0 : ℝ) ≤ 2), hlog, hW,
      le_self_pow₀ hW (by decide : 3 ≠ 0), pow_le_pow_right₀ hW (by decide : 3 ≤ 400),
      anisotropic_gap hw (by decide : 400 < 650)]
  · have hsmall : W^671 ≤ L^(3/20 : ℝ) := by
      rw [rpow_natCast, norm_of_nonneg (pow_nonneg hW₀ _),
        norm_of_nonneg (rpow_nonneg hL₀.le _), one_mul] at hs
      exact hs
    dsimp only [b]
    rw [← exp_add, exp_le_exp]
    exact (anisotropic_comparison_bound hw hm').trans hsmall
  · have hb : 0 < b := exp_pos _
    rw [mul_one, ← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_ofNat,
      log_mul (by positivity) hb.ne', log_mul (by norm_num) hL₀.ne',
      show log b = W^20 from log_exp _]
    change 100 * (log 10 + W + W^20) ≤ W^40
    linarith only [log_le_self (by norm_num : (0 : ℝ) ≤ 10), hW,
      le_self_pow₀ hW (by decide : 20 ≠ 0), anisotropic_gap hw (by decide : 20 < 40)]
  · apply exp_le_exp.mpr
    linarith only [pow_nonneg hW₀ 20, anisotropic_gap hw (by decide : 20 < 100)]
  · dsimp only [R]
    linarith only [pow_nonneg hW₀ 400, anisotropic_gap hw (by decide : 400 < 600)]
  · rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    have hprod : (m : ℝ)*(20*R) ≤ 20*W^410 := by
      dsimp only [R]
      apply (mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 20*W^400)).trans_eq
      ring
    dsimp only [F]
    linarith only [hprod, pow_le_pow_right₀ hW (by decide : 410 ≤ 600),
      pow_nonneg hW₀ 600, anisotropic_gap hw (by decide : 600 < 650)]

end PriceEntropy
