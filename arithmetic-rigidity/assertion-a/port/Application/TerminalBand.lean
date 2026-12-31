module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a band of cell masses to the terminal label count

For the retuned §6.2 exponent, the polynomial width of the band costs
only a logarithmic error in the logarithm of the label count. The count
bound required before removal is also uniform in the sample.
-/
public section
open Finset Real Filter
namespace PriceEntropy

/-- The singleton budget for the retuned crossing scale. -/
theorem eventually_band_size (F : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, 324 * (100 * L^F * exp (L^(2/25:ℝ))) ≤ exp (L^(3/20:ℝ)) := by
  have h := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3/20)
  filter_upwards [eventually_ge_atTop (32400:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/100)).eventually (eventually_ge_atTop 2),
    h.bound (by positivity : 0 < (2 * (F + 1))⁻¹)] with L hL hpow hlog
  have hl : 1 ≤ L := by linarith only [hL]
  have hp := zero_lt_one.trans_le hl
  rw [Real.norm_of_nonneg (log_nonneg hl), Real.norm_of_nonneg (rpow_nonneg hp.le _),
    le_inv_mul_iff₀ (by positivity)] at hlog
  have hsq : 2 * L^(2/25:ℝ) ≤ L^(3/20:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ L^(2/25:ℝ))).trans_eq ?_
    rw [← rpow_add hp]
    norm_num
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
    log_mul (by norm_num) (by positivity), log_mul (by positivity) (exp_pos _).ne',
    log_mul (by norm_num) (by positivity),log_rpow hp,log_exp]
  have hconst := log_le_log (by norm_num : (0:ℝ)<32400) hL
  rw [show (32400:ℝ) = 324*100 by norm_num, log_mul (by norm_num) (by norm_num)] at hconst
  linarith only [hlog,hsq,hconst]

/-- A lower bound on each occupied label mass controls the total
label count. An upper bound also forces many labels in every large subset,
even if some of its fibers were cut. -/
theorem terminal_counts_of_band {Y G : Type*} [DecidableEq G]
    (S : Finset Y) (f : Y → G) {n L F H : ℝ}
    (hn : 0 < n) (hs : (S.card : ℝ) ≤ n) (hL : 100 ≤ L)
    (hband : ∀ i ∈ S.image f,
      let m := ((S.filter fun x => f x = i).card : ℝ) / n
      exp (-H) / (100 * L^F) ≤ m ∧ m ≤ exp (-H) * L^F) :
    ((S.image f).card : ℝ) ≤ 100 * L^F * exp H ∧
      ∀ E ⊆ S, n ≤ 4 * E.card → |log (E.image f).card - H| ≤ (F + 1) * log L := by
  have hp : 0 < L := by linarith only [hL]
  have hsum (A : Finset Y) :
      (∑ i ∈ A.image f, ((A.filter fun x => f x = i).card : ℝ) / n) = A.card / n := by
    rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise
      (show Set.MapsTo f ↑A ↑(A.image f) from fun _ h => mem_image_of_mem _ h)]
  have h₁ : ((S.image f).card : ℝ) ≤ 100 * L^F * exp H := by
    have h := (sum_le_sum fun i hi => (hband i hi).1).trans
      ((hsum S).le.trans ((div_le_one hn).mpr hs))
    rw [sum_const,nsmul_eq_mul,exp_neg] at h
    field_simp at h
    linarith only [h]
  refine ⟨h₁,?_⟩
  intro E hE he
  have h₂ : (1:ℝ)/4 ≤ ((E.image f).card : ℝ) * (exp (-H) * L^F) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ((le_div_iff₀ hn).mpr ?_) ((hsum E).ge.trans ?_)
    · linarith only [he]
    exact sum_le_sum fun i hi => (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hE))) hn.le).trans
        (hband i (image_mono f hE hi)).2
  have h₃ := (Nat.cast_le.mpr (card_le_card (image_mono f hE))).trans h₁
  have he' : 0 < (E.card : ℝ) := by linarith only [he,hn]
  have hx : 0 < ((E.image f).card : ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ((card_pos.mp (Nat.cast_pos.mp he')).image _))
  have hu := log_le_log hx h₃
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) (by positivity),
    log_rpow hp, log_exp] at hu
  have hl := log_le_log (by norm_num : (0:ℝ) < 1/4) h₂
  rw [log_div (by norm_num) (by norm_num), log_one, log_mul hx.ne' (by positivity),
    log_mul (exp_pos _).ne' (by positivity), log_exp, log_rpow hp] at hl
  apply abs_le.mpr
  constructor
  · linarith only [hl,log_le_log (by norm_num : (0:ℝ)<4) (by linarith : (4:ℝ) ≤ L)]
  · linarith only [hu,log_le_log (by norm_num : (0:ℝ)<100) hL]

end PriceEntropy
