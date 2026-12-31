module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The degree scales and the aggregate deficit in §8.7
-/

public section
open Real Filter Asymptotics
namespace PriceEntropy

/-- The log-log choice of scale satisfies the growth hypotheses of the
affine obstruction for any rank at least the squared scale. -/
theorem degree_scales {ι : Type*} {l : Filter ι} {L : ι → ℝ} {r : ι → ℕ}
    (hl : Tendsto L l atTop) (hr : ∀ᶠ i in l, log (L i) ^ 2 ≤ (r i : ℝ)) :
    (∀ᶠ i in l, log (L i) ^ 30 ≤ L i ^ (2 / 25 : ℝ)) ∧
    (fun i => 2 * log (L i) + log (L i ^ (2 / 25 : ℝ))) =o[l] (fun i => (r i : ℝ)) := by
  have hq := tendsto_log_atTop.comp hl
  constructor
  · have h := isLittleO_log_rpow_rpow_atTop 30 (by norm_num : (0 : ℝ) < 2 / 25)
    filter_upwards [hl.eventually (h.bound one_pos),hl.eventually (eventually_gt_atTop 0)]
      with i hi hi'
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_pos (rpow_pos_of_pos hi' _)] at hi
    rw [← rpow_natCast, Nat.cast_ofNat]
    exact
      (le_abs_self _).trans hi
  · refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [hr,hl.eventually (eventually_gt_atTop 0),
      hq.eventually (eventually_ge_atTop (3 / ε)),hq.eventually (eventually_ge_atTop 1)]
      with i hi hli hqi hqi'
    change 3 / ε ≤ log (L i) at hqi
    change 1 ≤ log (L i) at hqi'
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,log_rpow hli,abs_of_nonneg (by
      have h := zero_le_one.trans hqi'
      positivity)]
    have hx := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hqi) (zero_le_one.trans hqi')
    linarith only [hx,hqi',mul_le_mul_of_nonneg_left hi hε.le]

/-- An aggregate loss no larger than the depth divided by the twelfth
power of the scale is absorbed by the strict deficit, even when only
one full step is present. The constant 4 covers two continuity errors. -/
theorem eventually_degree_rate (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℝ in atTop, ∀ (m r : ℕ) (J T err : ℝ), 0 < m → q ^ 2 ≤ (r : ℝ) →
      J ≤ 2 * q ^ 12 → T ≤ 2 * ((m : ℝ) + 1) * J → err ≤ T / q ^ 12 →
      err + 4 + c * (2 * q) ≤ (m : ℝ) * (r * δ) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((12 + 2 * |c|) / δ)]
    with q hq hq'
  intro m r J T err hm hr hJ hT he
  have hq₀ := zero_lt_one.trans_le hq
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h₁ : err ≤ 8 * m := by
    refine he.trans ((div_le_iff₀ (by positivity : 0 < q ^ 12)).mpr ?_)
    have h := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2 * ((m : ℝ) + 1) by positivity)
    linarith only [hT,h,mul_le_mul_of_nonneg_right hm' (pow_pos hq₀ 12).le]
  have h₂ : (12 + 2 * |c|) * q ≤ r * δ := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hq') hq₀.le,
      mul_le_mul_of_nonneg_right hr hδ.le]
  have h₃ : 4 + c * (2 * q) ≤ (m : ℝ) * (4 + 2 * |c| * q) :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_right (le_abs_self c) hq₀.le])
      (le_mul_of_one_le_left (by positivity : 0 ≤ 4 + 2 * |c| * q) hm')
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg m)]

end PriceEntropy

