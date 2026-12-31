module

public import Application.SpatialInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated spatial multiplicities in §2.6

Truncation at half the square root of the line count leaves room to round
a real threshold up to an admissible integer. The linear error term can
then be absorbed into the inverse-square term.
-/

public section

open Finset

namespace PriceEntropy

/-- External spatial rich-point estimate for integer multiplicities in the
middle range, with the coplanarity cap expressed by `PlaneCap`. -/
@[expose] def SpatialMiddleRich (D : ℝ) : Prop :=
  ∀ (L : Finset (ℂ × ℂ)) (P : Finset (ℂ × ℝ)) (s : ℝ) (j : ℕ),
    let M : ℝ := L.card
    1 ≤ s → PlaneCap L s → 12 ≤ j → (j : ℝ) ≤ Real.sqrt M →
    (∀ p ∈ P, j ≤ through L p) →
    (P.card : ℝ) ≤ D * (M ^ (3 / 2 : ℝ) / (j : ℝ) ^ 2 + M * s / (j : ℝ) ^ 3 + M / j)

/-- The inverse-square and inverse-cube tail of truncated spatial multiplicity.
The bound is uniform in real thresholds above twelve and includes empty line sets. -/
theorem SpatialMiddleRich.truncated {D : ℝ} (h : SpatialMiddleRich D) (hd : 1 ≤ D)
    (L : Finset (ℂ × ℂ)) (P : Finset (ℂ × ℝ)) {s : ℝ} (hs : 1 ≤ s) (hp : PlaneCap L s) :
    let M : ℝ := L.card
    ∀ r : ℝ, 12 < r →
      ((P.filter fun p => r ≤ min (through L p : ℝ) (Real.sqrt M / 2)).card : ℝ) ≤
        (2 * D * M ^ (3 / 2 : ℝ)) / r ^ 2 + (D * M * s) / r ^ 3 := by
  intro M r hr
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hr₀ : 0 < r := by linarith
  have hd₀ := zero_le_one.trans hd
  have hs₀ := zero_le_one.trans hs
  let T := P.filter fun p => r ≤ min (through L p : ℝ) (Real.sqrt M / 2)
  change (T.card : ℝ) ≤ _
  by_cases hcut : r ≤ Real.sqrt M / 2
  · let j := ⌈r⌉₊
    have hrj : r ≤ (j : ℝ) := Nat.le_ceil _
    have hj : 12 ≤ j := by exact_mod_cast hr.le.trans hrj
    have hj' : (j : ℝ) ≤ Real.sqrt M := by
      have hc : (j : ℝ) < r + 1 := Nat.ceil_lt_add_one hr₀.le
      linarith only [hr, hc, hcut]
    have hT : ∀ p ∈ T, j ≤ through L p := fun _ ht =>
      Nat.ceil_le.mpr (le_min_iff.mp (mem_filter.mp ht).2).1
    have h₂ := div_le_div_of_nonneg_left (Real.rpow_nonneg hM (3 / 2 : ℝ))
      (pow_pos hr₀ 2) (pow_le_pow_left₀ hr₀.le hrj 2)
    have h₃ := div_le_div_of_nonneg_left (mul_nonneg hM hs₀)
      (pow_pos hr₀ 3) (pow_le_pow_left₀ hr₀.le hrj 3)
    have h₁ : M / j ≤ M ^ (3 / 2 : ℝ) / r ^ 2 := by
      calc
        M / j ≤ M / r := div_le_div_of_nonneg_left hM hr₀ hrj
        _ = M * r / r ^ 2 := by rw [sq, mul_div_mul_right _ _ hr₀.ne']
        _ ≤ M * Real.sqrt M / r ^ 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hrj.trans hj') hM) (sq_nonneg r)
        _ = _ := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add_of_nonneg hM (by norm_num) (by norm_num), Real.rpow_one,
            Real.sqrt_eq_rpow]
    refine (h L T s j hs hp hj hj' hT).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₂ h₃) h₁) hd₀).trans_eq ?_)
    ring
  · have he : T = ∅ := filter_eq_empty_iff.mpr fun _ _ ht => hcut (le_min_iff.mp ht).2
    rw [he, card_empty, Nat.cast_zero]
    positivity

end PriceEntropy
