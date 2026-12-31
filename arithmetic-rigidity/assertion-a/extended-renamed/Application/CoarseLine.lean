module

public import Reusable.Combinatorics.DyadicLine
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A long progression from the coarse label data of §6.2
-/

public section
open scoped Pointwise
open Finset Real Filter

namespace PriceEntropy

private theorem coarse_budget (C : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      let b := ⌈2 * L ^ (1/40 : ℝ)⌉₊ + 1
      1 ≤ L ∧ 1 ≤ (log L)^2 ∧ C * log L ≤ (log L)^2 ∧
      100000 * (b : ℝ)^3 * ((log L)^2 + log (2*b))^2 <
        L ^ (2/25 : ℝ) - C * log L := by
  have ho := isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/200)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop (max C 8)),
      ho.bound (by norm_num : (0 : ℝ) < 1/100000000)] with L hL hW h
  intro b
  have hL₀ := zero_lt_one.trans_le hL
  have hw : 8 ≤ log L := (le_max_right _ _).trans hW
  have hw₁ : 1 ≤ log L := by linarith only [hw]
  have hw₀ := zero_lt_one.trans_le hw₁
  rw [rpow_natCast, norm_of_nonneg (pow_nonneg hw₀.le _),
      norm_of_nonneg (rpow_nonneg hL₀.le _)] at h
  have hC := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hW) hw₀.le
  rw [← sq] at hC
  refine ⟨hL,one_le_pow₀ hw₁,hC,?_⟩
  let t := L ^ (1/40 : ℝ)
  have ht : 1 ≤ t := one_le_rpow hL (by norm_num)
  have ht₀ := zero_lt_one.trans_le ht
  have hb : (b : ℝ) ≤ 4 * t := by
    change (((⌈2*t⌉₊ + 1 : ℕ) : ℝ)) ≤ 4 * t
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ht,Nat.ceil_lt_add_one (show 0 ≤ 2*t by positivity)]
  have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b from Nat.le_add_left _ _)
  have hlog : 0 ≤ log (2*b) :=
    log_nonneg (by linarith only [hb₁])
  have hl : log (2*b) ≤ (log L)^2 := by
    have ha : 2*(b : ℝ) ≤ 8*t := by linarith only [hb]
    refine (log_le_log (by positivity) ha).trans ?_
    rw [log_mul (by norm_num) ht₀.ne', log_rpow hL₀]
    linarith only [hw,log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8),
      mul_le_mul_of_nonneg_right hw hw₀.le]
  have he : L ^ (2/25 : ℝ) = t^3 * L ^ (1/200 : ℝ) := by
    unfold t
    rw [← rpow_mul_natCast hL₀.le, ← rpow_add hL₀]
    norm_num
  have hw4 : (log L)^2 ≤ t^3 * (log L)^4 :=
    (pow_le_pow_right₀ hw₁ (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))
  rw [he]
  calc
    _ ≤ 100000 * (4*t)^3 * (2 * (log L)^2)^2 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hb _) (by norm_num))
        (pow_le_pow_left₀ (by positivity) (by linarith only [hl]) _) (by positivity)
        (by positivity)
    _ = 25600000 * (t^3 * (log L)^4) := by ring
    _ < _ := by
      linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg ht₀.le 3), hw4,hC,
        show 0 < t^3 * (log L)^4 by positivity]

/-- Coarse labels with the enlarged exponent 0.08 and polynomial
difference bound have a progression of log length at least L^0.025
in twice their difference set. The implicit data constant C is fixed
before the threshold. The group and labels may vary with L. -/
theorem eventually_coarse_line (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {G : Type*} [AddCommGroup G] [DecidableEq G],
      ∀ X : Finset G, |log X.card - L ^ (2/25 : ℝ)| ≤ C * log L →
        ((X-X).card : ℝ) ≤ L ^ C * X.card →
        ∃ v : G, v ≠ 0 ∧ ∃ M : ℕ, L ^ (1/40 : ℝ) ≤ log M ∧
          ∀ n : ℤ, |n| ≤ (M : ℤ) → n • v ∈ (2 : ℕ) • (X-X) := by
  filter_upwards [coarse_budget C] with L h
  intro G _ _ X hx hk
  obtain ⟨hL,hκ,hC,hcost⟩ := h
  have hL₀ := zero_lt_one.trans_le hL
  let t := L ^ (1/40 : ℝ)
  let a := ⌈2*t⌉₊
  have hsize : 100000 * (((a+1 : ℕ) : ℝ))^3 *
      ((log L)^2 + log (2*((a+1 : ℕ) : ℝ)))^2 < log X.card := by
    exact lt_of_lt_of_le hcost (by linarith only [(abs_le.mp hx).1])
  have hdiff : ((X-X).card : ℝ) ≤ exp ((log L)^2) * X.card := by
    rw [rpow_def_of_pos hL₀, mul_comm (log L)] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hC) (Nat.cast_nonneg _))
  obtain ⟨v,hv,hm⟩ := exists_line_of_small_difference X (a+1) hκ
    (Nat.succ_pos _) hdiff hsize
  refine ⟨v,hv,2^a,?_,fun n hn => hm n (hn.trans_lt ?_)⟩
  · rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have hlo : 1/2 ≤ log 2 := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    change t ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg a),
      show 2*t ≤ (a : ℝ) from Nat.le_ceil _]
  · rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    linarith only [show (0 : ℤ) < 2^a by positivity]

end PriceEntropy
