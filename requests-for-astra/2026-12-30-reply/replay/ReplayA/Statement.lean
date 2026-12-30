import Mathlib

/-!
# Price's Assertion A, stated with Mathlib alone

Written by Claude, 30 December 2026. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

This file imports Mathlib and nothing from the project PriceEntropy24. So no definition, notation or
instance of that project can enter the statement below: every symbol in it is Mathlib's.

The statement is Assertion A of Price's manuscript (Hexagon 2612.03581v1), with the constants of the
archived theorem `PriceEntropy.assertion_A`: for all large `n`, every set of `n` points of the plane
with at most `n / √(log 2n)` distinct distances is mapped by a direct similarity `z ↦ a z + b` into a
subfield of `ℂ` that is stable under complex conjugation and has degree at most `100 (log log 2n)²`
over `ℚ`.
-/

namespace ReplayA

/-- Price's Assertion A. The distances of `P` are the values `dist p q` over ordered pairs of
distinct points; `starRingEnd ℂ` is complex conjugation. -/
def PriceAssertionA : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℂ, P.card = n →
    ((P.offDiag.image fun s : ℂ × ℂ => dist s.1 s.2).card : ℝ)
        ≤ (n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ))) →
    ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ F) ∧
      (∀ t ∈ F, (starRingEnd ℂ) t ∈ F) ∧ FiniteDimensional ℚ F ∧
      (Module.finrank ℚ F : ℝ) ≤ 100 * Real.log (Real.log (2 * (n : ℝ))) ^ 2

end ReplayA
