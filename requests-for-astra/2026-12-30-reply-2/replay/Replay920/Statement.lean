import Mathlib

/-!
# Price's Assertion A with the exponent 9/20, and with every constant, stated with Mathlib alone

Written by Claude, 30 December 2026. Lean 4.37.1, Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.

This file imports Mathlib and nothing from the project PriceEntropy24. So no definition, notation or
instance of that project can enter the statements below: every symbol in them is Mathlib's.

`AssertionA920`: for all large `n`, every set of `n` points of the plane with at most
`n / (log 2n)^(9/20)` distinct distances is mapped by a direct similarity `z ↦ a z + b` into a subfield
of `ℂ` that is stable under complex conjugation and has degree at most `100 (log log 2n)²` over `ℚ`.
Price's Assertion A has `√(log 2n) = (log 2n)^(1/2)` in place of `(log 2n)^(9/20)`, so this is a
stronger statement: it covers more sets.

`AssertionAEveryConstant`: for every real `C`, for all large `n` (how large may depend on `C`), the
same conclusion for sets with at most `C n / √(log 2n)` distinct distances. The bound `100` on the
degree does not depend on `C`.
-/

namespace Replay920

/-- Assertion A with the threshold `n / (log 2n)^(9/20)`. The power is the real power `Real.rpow`. -/
def AssertionA920 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℂ, P.card = n →
    ((P.offDiag.image fun s : ℂ × ℂ => dist s.1 s.2).card : ℝ)
        ≤ (n : ℝ) / Real.log (2 * (n : ℝ)) ^ ((9 : ℝ) / 20) →
    ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ F) ∧
      (∀ t ∈ F, (starRingEnd ℂ) t ∈ F) ∧ FiniteDimensional ℚ F ∧
      (Module.finrank ℚ F : ℝ) ≤ 100 * Real.log (Real.log (2 * (n : ℝ))) ^ 2

/-- Assertion A with the threshold `C n / √(log 2n)`, for every real constant `C`. -/
def AssertionAEveryConstant : Prop :=
  ∀ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℂ, P.card = n →
    ((P.offDiag.image fun s : ℂ × ℂ => dist s.1 s.2).card : ℝ)
        ≤ C * (n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ))) →
    ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ F) ∧
      (∀ t ∈ F, (starRingEnd ℂ) t ∈ F) ∧ FiniteDimensional ℚ F ∧
      (Module.finrank ℚ F : ℝ) ≤ 100 * Real.log (Real.log (2 * (n : ℝ))) ^ 2

/-- The second statement follows from the first, because `(log 2n)^(1/20)` tends to infinity.
This proof uses Mathlib alone. -/
theorem everyConstant_of_920 (h : AssertionA920) : AssertionAEveryConstant := by
  intro C
  have hL : Filter.Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hp : Filter.Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ)) ^ ((1 : ℝ) / 20))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hL
  filter_upwards [h, hp.eventually_ge_atTop C, hL.eventually_gt_atTop 0] with n hn hc hl
  intro P hP hd
  refine hn P hP (hd.trans ?_)
  have hs : Real.sqrt (Real.log (2 * (n : ℝ))) =
      Real.log (2 * (n : ℝ)) ^ ((9 : ℝ) / 20) * Real.log (2 * (n : ℝ)) ^ ((1 : ℝ) / 20) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hl]
    norm_num
  have ha : 0 < Real.log (2 * (n : ℝ)) ^ ((9 : ℝ) / 20) := Real.rpow_pos_of_pos hl _
  have hb : 0 < Real.log (2 * (n : ℝ)) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hl _
  rw [hs, div_le_div_iff₀ (mul_pos ha hb) ha]
  nlinarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg n) ha.le)]

end Replay920

#print axioms Replay920.everyConstant_of_920
