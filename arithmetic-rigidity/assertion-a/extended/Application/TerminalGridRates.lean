module

public import Application.AnisotropicRates
public import Reusable.Analysis.GridLogCount
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform terminal grid scales in §8.4 -/

public section
open Real Filter Finset
namespace PriceEntropy

private theorem terminal_degree {W : ℝ} (hw : 20 ≤ W) {d : ℕ}
    (hd : (d:ℝ) ≤ W^10) :
    (2*((exp (W^5)+1)*d+2)+2)^d ≤ exp (W^20) := by
  have hw' : 1 ≤ W := by linarith only [hw]
  have h0 : 0 ≤ W := zero_le_one.trans hw'
  have h1 := one_le_exp (pow_nonneg h0 5)
  have hd' : (d:ℝ) ≤ exp (10*W) := by
    rw [show (10:ℝ) = (10:ℕ) by norm_num,exp_nat_mul]
    refine hd.trans (pow_le_pow_left₀ h0 ?_ _)
    linarith only [add_one_le_exp W]
  have hb : 2*((exp (W^5)+1)*d+2)+2 ≤ exp (W^6) := by
    have hu := one_le_exp (by positivity : 0 ≤ 10*W)
    have hr : 1 ≤ exp (W^5)*exp (10*W) := one_le_mul_of_one_le_of_one_le h1 hu
    have ht : 10*exp (W^5)*exp (10*W) ≤ exp (W^6) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 10 ≤ exp 10 by linarith only [add_one_le_exp 10]) (exp_pos _).le)
          (exp_pos _).le).trans ?_
      rw [← exp_add,← exp_add,exp_le_exp]
      have h := mul_le_mul_of_nonneg_right hw (pow_nonneg h0 5)
      rw [← pow_succ'] at h
      change 20*W^5 ≤ W^6 at h
      linarith only [h,hw,le_self_pow₀ hw' (by decide : 5 ≠ 0)]
    linarith only [ht,hr,hd',mul_le_mul_of_nonneg_right h1 (exp_pos (10*W)).le,
      mul_le_mul_of_nonneg_left hd' (exp_pos (W^5)).le]
  refine (pow_le_pow_left₀ (by positivity) hb _).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  refine (mul_le_mul_of_nonneg_right hd (pow_nonneg h0 _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hw' (by decide)

set_option maxHeartbeats 950000 in
/-- A common threshold suffices for all shifts, dimensions and scales
in the two terminal regimes. -/
theorem eventually_terminal_grid_rates :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset Y)
      (v : Y → EuclideanSpace ℝ ι) (o : ι → ℝ) (T : ℝ),
      let W := log L
      let V := exp (W^5)
      let b := exp (W^20)
      let f := fun y => gridIndex o (exp (-T)) (v y)
      1 ≤ Fintype.card ι → (Fintype.card ι:ℝ) ≤ W^10 →
      W^5100 ≤ T → T ≤ L^(1/100:ℝ) → (∀ y ∈ S, ‖v y‖ ≤ exp T) →
      (2*((V+1)*(Fintype.card ι:ℝ)+2)+2)^Fintype.card ι ≤ b ∧
      b*(S.image f).card ≤ exp (L^(3/20:ℝ)) ∧ (10*L*1*b)^100 ≤ exp (W^40) ∧
      V ≤ exp (W^100) ∧ exp (W^100/100) ≤ exp (W^100) := by
  have ho := isLittleO_log_rpow_rpow_atTop ((20:ℕ):ℝ) (by norm_num : (0:ℝ)<1/100)
  filter_upwards [eventually_anisotropic_rates, ho.bound zero_lt_one,
    eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop (20:ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually
      (eventually_ge_atTop 10)] with L hr hs hl hw ht
  intro Y ι _ _ S v o T W V b f hm hd hlo hhi hv
  change 20 ≤ W at hw
  have hw' : 1 ≤ W := by linarith only [hw]
  have h0 := zero_le_one.trans hw'
  have hl' := zero_lt_one.trans_le hl
  have hT := (pow_nonneg h0 _).trans hlo
  obtain ⟨_,_,_,_,_,hcost,_⟩ := hr _ hm hd
  refine ⟨terminal_degree hw hd,?_,hcost,exp_le_exp.mpr
    (pow_le_pow_right₀ hw' (by decide)), exp_le_exp.mpr (by linarith only [pow_nonneg h0 100])⟩
  by_cases h : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h, (exp_pos _).le]
  have hn : 0 < ((S.image f).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h.image _))
  have hlog := S.log_card_image_gridIndex_le (fun x i => v x i) o (B:=T) (T:=T)
    (add_nonneg hT hT) (fun x hx i => by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ i).trans (hv x hx))
  unfold b
  rw [← log_le_iff_le_exp (mul_pos (exp_pos _) hn),log_mul (exp_pos _).ne' hn.ne',log_exp]
  refine (add_le_add le_rfl hlog).trans ?_
  rw [rpow_natCast,norm_of_nonneg (pow_nonneg h0 _),one_mul,
    norm_of_nonneg (rpow_nonneg hl'.le _)] at hs
  change W^20 ≤ L^(1/100:ℝ) at hs
  let p := L^(1/100:ℝ)
  change 10 ≤ p at ht
  have hp : 1 ≤ p := by linarith only [ht]
  have hc : (Fintype.card ι:ℝ) ≤ p := hd.trans ((pow_le_pow_right₀ hw'
    (by decide : 10 ≤ 20)).trans hs)
  have hlt : log 4 + (T+T) ≤ 3*p := by linarith only [ht,hhi,log_le_self (by norm_num : (0:ℝ)≤4)]
  calc
    _ ≤ p + p*(3*p) := add_le_add hs (mul_le_mul hc hlt
      (add_nonneg (log_nonneg (by norm_num)) (add_nonneg hT hT)) (zero_le_one.trans hp))
    _ ≤ p^3 := by
      have hu := mul_le_mul_of_nonneg_right ht (sq_nonneg p)
      rw [← pow_succ'] at hu
      change 10*p^2 ≤ p^3 at hu
      linarith only [hu,le_self_pow₀ hp (by decide : 2 ≠ 0),sq_nonneg p]
    _ ≤ _ := by
      unfold p
      rw [← rpow_mul_natCast hl'.le]
      exact rpow_le_rpow_of_exponent_le hl (by norm_num)

end PriceEntropy
