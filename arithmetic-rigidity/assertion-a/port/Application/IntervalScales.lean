module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform scales for the many-interval argument in §8.4 -/

public section
open Filter Real
namespace PriceEntropy

/-- We allow the full §7 dimension range. To absorb the dimension
squared in the projection test we use the exponent 4021. -/
theorem eventually_interval_scales :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℕ}, (d:ℝ) ≤ (log L)^10 →
      let W := log L
      let h := W^100
      let H := 2*W^4000
      let H₁ := W^4021
      10 ≤ h ∧ h ≤ H ∧ (d:ℝ) ≤ H ∧ 100*(d:ℝ)^2*H ≤ H₁ ∧
      2071*W^3 ≤ H₁ ∧ W^3 ≤ H₁ ∧ H₁ ≤ L^(1/100:ℝ) ∧
      1100*(d:ℝ)*H₁ ≤ W^4040 ∧ W^4040 + W^400 ≤ W^5000 ∧
      2 ≤ exp (W^4000) ∧ 4 ≤ exp (W^200) ∧
      ∀ n : ℝ, 0 ≤ n → (d:ℝ)^2*(14*n/L^(1/400:ℝ)) ≤ n/4 := by
  have ho := isLittleO_log_rpow_rpow_atTop ((4021:ℕ):ℝ) (by norm_num : (0:ℝ)<1/400)
  filter_upwards [ho.bound zero_lt_one, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2071:ℝ))] with L hs hl hw
  intro d hd W h H H₁
  change 2071 ≤ W at hw
  change (d:ℝ) ≤ W^10 at hd
  have hw' : 1 ≤ W := by linarith only [hw]
  have hw₀ := zero_le_one.trans hw'
  have hl' := zero_lt_one.trans_le hl
  have hhi : H₁ ≤ L^(1/400:ℝ) := by
    rw [rpow_natCast,norm_of_nonneg (pow_nonneg hw₀ _),one_mul,
      norm_of_nonneg (rpow_nonneg hl'.le _)] at hs
    exact hs
  have hsq : (d:ℝ)^2 ≤ W^20 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2
  have hh : 10 ≤ h := (show 10 ≤ W by linarith only [hw]).trans
    (le_self_pow₀ hw' (by decide : 100 ≠ 0))
  have h₀ : W^4000 ≤ H := le_mul_of_one_le_left (pow_nonneg hw₀ _) one_le_two
  refine ⟨hh,(pow_le_pow_right₀ hw' (by decide : 100 ≤ 4000)).trans h₀,
    (hd.trans (pow_le_pow_right₀ hw' (by decide : 10 ≤ 4000))).trans h₀,?_,?_,
    pow_le_pow_right₀ hw' (by decide : 3 ≤ 4021),
    hhi.trans (rpow_le_rpow_of_exponent_le hl (by norm_num)),?_,?_,?_,?_,?_⟩
  · calc
      _ = 200*(d:ℝ)^2*W^4000 := by unfold H; ring
      _ ≤ W*W^20*W^4000 := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith only [hw]) hsq (sq_nonneg _) hw₀) (pow_nonneg hw₀ _)
      _ = H₁ := by rw [← pow_succ',← pow_add]
  · exact (mul_le_mul_of_nonneg_right hw (pow_nonneg hw₀ 3)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ hw' (by decide : 4 ≤ 4021))
  · calc
      _ ≤ W*W^10*W^4021 := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith only [hw]) hd (Nat.cast_nonneg _) hw₀) (pow_nonneg hw₀ _)
      _ = W^4032 := by rw [← pow_succ',← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hw' (by decide)
  · calc
      _ ≤ 2*W^4040 := by
        rw [two_mul]
        exact add_le_add le_rfl (pow_le_pow_right₀ hw' (by decide))
      _ ≤ W*W^4040 := mul_le_mul_of_nonneg_right (by linarith only [hw]) (pow_nonneg hw₀ _)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hw' (by decide)
  · exact (show 2 ≤ W^4000+1 by linarith only [one_le_pow₀ hw' (n:=4000)]).trans
      (add_one_le_exp _)
  · have he := le_self_pow₀ hw' (by decide : 200 ≠ 0)
    exact (show 4 ≤ W^200+1 by linarith only [he,hw]).trans (add_one_le_exp _)
  · intro n hn
    have hm : 56*(d:ℝ)^2 ≤ L^(1/400:ℝ) := by
      refine (mul_le_mul (show 56 ≤ W by linarith only [hw]) hsq (sq_nonneg _) hw₀).trans ?_
      rw [← pow_succ']
      exact (pow_le_pow_right₀ hw' (by decide : 21 ≤ 4021)).trans hhi
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hm hn]

end PriceEntropy
