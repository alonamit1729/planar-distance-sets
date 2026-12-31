module

public import Reusable.Analysis.GridLogCount
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper size and removal costs for terminal source cells -/
public section
open Real Finset
namespace PriceEntropy

/-- The terminal label count fits under the middle cutoff, uniformly over grid shifts. -/
theorem terminal_population {Q L T : ℝ} {d : ℕ} {Y E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset Y) (z : Y → E) (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ)
    (hS : S.Nonempty) (hl : 1 ≤ L) (hd : (d:ℝ) ≤ 40 * Q^2) (hq : 100 ≤ Q)
    (ht : 8 ≤ T) (hh : 40*Q^2 + Q^5100 ≤ T) (hT : T ≤ L^(1/1000 : ℝ))
    (hz : ∀ x ∈ S, ‖z x‖ ≤ exp (T/2)) :
    ((S.image fun x => gridIndex a (exp (-T)) (e (z x))).card:ℝ) ≤ exp (L^(3/20 : ℝ)) := by
  have hv (x : Y) (hx : x ∈ S) (i) : |(e (z x)) i| ≤ exp (T/2) := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (e (z x)) i).trans ((e.norm_map _).le.trans (hz x hx))
  have he := log_card_image_gridIndex_le S (fun x => (e (z x)).ofLp) a
    (T:=T) (show 0 ≤ T/2 + T by linarith) hv
  rw [Fintype.card_fin] at he
  have hq' : 1 ≤ Q := by linarith only [hq]
  have hb : 40*Q^2 ≤ Q^5100 := by
    refine (mul_le_mul_of_nonneg_right (show 40 ≤ Q by linarith only [hq]) (sq_nonneg Q)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hq' (by decide)
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr (hS.image _)))).mp
  apply he.trans
  calc
    _ ≤ d * (2*T) := mul_le_mul_of_nonneg_left
      (by linarith only [ht, log_le_self (by norm_num : (0:ℝ) ≤ 4)]) (Nat.cast_nonneg _)
    _ = 2*d*T := by ring
    _ ≤ L^(1/1000:ℝ) * L^(1/1000:ℝ) := mul_le_mul (by linarith only [hd,hh,hb,hT]) hT
      (by linarith only [ht]) (by positivity)
    _ ≤ _ := by rw [← rpow_add (zero_lt_one.trans_le hl)]
                exact rpow_le_rpow_of_exponent_le hl (by norm_num)

/-- A common quadratic logarithmic energy factor fits the cell test budget. -/
theorem terminal_removal_cost {L : ℝ} (hl : 0 < L) (hq : 100 ≤ log L) :
    4*L^2*exp (-(log L ^ 100)) ≤ 1/64 := by
  have hq' : 1 ≤ log L := by linarith only [hq]
  rw [← log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity) (exp_pos _).ne',
    log_mul (by norm_num) (by positivity), log_pow,log_exp, one_div,log_inv,Nat.cast_ofNat]
  have he : 100*log L ≤ log L^100 :=
    (mul_le_mul_of_nonneg_right hq (zero_le_one.trans hq')).trans
      (by rw [← sq]; exact pow_le_pow_right₀ hq' (by decide))
  linarith only [hq,he,log_le_self (by norm_num : (0:ℝ)≤4),log_le_self (by norm_num : (0:ℝ)≤64)]

end PriceEntropy
