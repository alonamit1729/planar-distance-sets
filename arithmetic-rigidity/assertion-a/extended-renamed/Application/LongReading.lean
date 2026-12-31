module

public import Application.ContractedReading
public import Application.LongScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A resonant long generator for every frequency in the middle band
-/

public section

open Finset Module Real WithLp Filter
open scoped RealInnerProductSpace
namespace PriceEntropy
variable {d : ℕ} {ι : Type}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- A long reading at a general contraction scale `H`. The inverse
norm and generator thresholds use separate exponents. -/
theorem exists_long_reading_of_powers {a b : ℕ} (ha : 3 ≤ a) (hb : a + 4 ≤ b)
    {H : ℝ} (hH : 0 < H)
    (D : V ≃L[ℝ] V) (N : ι → ℕ) (β : ι → V) {Q T : ℝ}
    (hQ : 100 ≤ Q) (hd : (d : ℝ) ≤ 40 * Q ^ 2)
    (hD : ‖D.toContinuousLinearMap‖ ≤ exp (-(H)))
    (hR : ‖D.symm.toContinuousLinearMap‖ ≤ exp (Q^a))
    (hN : ∀ i, exp (Q ^ b) ≤ N i)
    (hβ : ∀ i, (N i : ℝ) * ‖β i‖ ≤ exp T)
    (hl : ∀ u : V, ‖u‖ ≠ 0 →
      ∃ i, exp (-(Q ^ 5100)) * ‖u‖ ≤ (N i : ℝ) * |⟪u, β i⟫|)
    (u : V) (h₀ : exp (Q ^ 5200) ≤ ‖u‖) (h₁ : ‖u‖ ≤ exp (2 * T)) :
    ∃ i, ∃ j : Fin (⌈3 * T / H⌉₊ + 1),
      10 ≤ (N i : ℝ) * |⟪u, (D.toLinearEquiv.toLinearMap ^ j.val) (β i)⟫| ∧
      |⟪u, (D.toLinearEquiv.toLinearMap ^ j.val) (β i)⟫| ≤ 1 / 4 := by
  obtain ⟨i,hi⟩ := hl u ((exp_pos _).trans_le h₀).ne'
  obtain ⟨h,h'⟩ := long_scales_of_powers ha hb hQ hd
  have hp : 0 < Q := by linarith only [hQ]
  refine ⟨i,exists_last_reading D (innerₗ V u) (β i)
    (one_le_exp (by positivity)) hR ?_ ?_ (contracted_reading_lt D u (β i)
      hH hD h₁ (hβ i))⟩
  · rw [finrank_euclideanSpace_fin]
    exact h.trans (div_le_div_of_nonneg_right (hN i) (by norm_num))
  · exact h'.trans ((mul_le_mul_of_nonneg_left h₀ (exp_pos _).le).trans hi)

/-- From (8.5), the lower half of (8.7) and a step vector bound to a
single progression factor with definite cancellation. No independence
of the generators, properness or size of a short generator is used. -/
theorem exists_long_reading
    (D : V ≃L[ℝ] V) (N : ι → ℕ) (β : ι → V) {Q T : ℝ}
    (hQ : 100 ≤ Q) (hd : (d : ℝ) ≤ 40 * Q ^ 2)
    (hD : ‖D.toContinuousLinearMap‖ ≤ exp (-(Q^2000)))
    (hR : ‖D.symm.toContinuousLinearMap‖ ≤ exp (Q^2010))
    (hN : ∀ i, exp (Q ^ 2200) ≤ N i)
    (hβ : ∀ i, (N i : ℝ) * ‖β i‖ ≤ exp T)
    (hl : ∀ u : V, ‖u‖ ≠ 0 →
      ∃ i, exp (-(Q ^ 5100)) * ‖u‖ ≤ (N i : ℝ) * |⟪u, β i⟫|)
    (u : V) (h₀ : exp (Q ^ 5200) ≤ ‖u‖) (h₁ : ‖u‖ ≤ exp (2 * T)) :
    ∃ i, ∃ j : Fin (⌈3 * T / Q ^ 2000⌉₊ + 1),
      10 ≤ (N i : ℝ) * |⟪u, (D.toLinearEquiv.toLinearMap ^ j.val) (β i)⟫| ∧
      |⟪u, (D.toLinearEquiv.toLinearMap ^ j.val) (β i)⟫| ≤ 1 / 4 := by
  have hp : 0 < Q := by linarith only [hQ]
  exact exists_long_reading_of_powers (a := 2010) (b := 2200) (by decide) (by decide)
    (H := Q ^ 2000) (by positivity) D N β hQ hd hD hR hN hβ hl u h₀ h₁

end PriceEntropy

