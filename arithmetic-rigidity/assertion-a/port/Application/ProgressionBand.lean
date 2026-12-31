module

public import Application.ProgressionFourier
public import Application.LongReading
public import Application.DegreeFourier
import Mathlib.Tactic.Linarith

/-!
# The full middle-frequency estimate of §8.6 on the law of progression choices
-/

public section
open Finset Module Real WithLp Filter
open scoped RealInnerProductSpace Pointwise
namespace PriceEntropy
variable {d : ℕ} {ι : Type}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable [Fintype ι] [DecidableEq ι]

/-- Check the middle band estimate for every sample count p. The
discrete phase-cover argument can consume the unnormalized form. -/
theorem progression_band
    (D : V ≃L[ℝ] V) (N : ι → ℕ) (β : ι → V) {Q T : ℝ}
    (hQ : 100 ≤ Q) (hd : (d : ℝ) ≤ 40 * Q ^ 2)
    (hD : ‖D.toContinuousLinearMap‖ ≤ exp (-(Q^2000)))
    (hR : ‖D.symm.toContinuousLinearMap‖ ≤ exp (Q^2010))
    (hN : ∀ i, exp (Q ^ 2200) ≤ N i)
    (hβ : ∀ i, (N i : ℝ) * ‖β i‖ ≤ exp T)
    (hl : ∀ u : V, ‖u‖ ≠ 0 →
      ∃ i, exp (-(Q ^ 5100)) * ‖u‖ ≤ (N i : ℝ) * |⟪u, β i⟫|)
    (p : ℕ) (u : V) (h₀ : exp (Q ^ 5200) ≤ ‖u‖) (h₁ : ‖u‖ ≤ exp (2 * T)) :
    let κ := Fin (⌈3 * T / Q ^ 2000⌉₊ + 1)
    let A := fun j : κ => D.toLinearEquiv.toLinearMap ^ j.val
    ‖∑ a : ProgressionArray κ N p,
      Complex.exp (↑(2 * π * ⟪u, progressionImage N β A p a⟫) * Complex.I)‖ ≤
        (Fintype.card (ProgressionArray κ N p) : ℝ) / 2 ^ p := by
  intro κ A
  obtain ⟨i,j,hi,hj⟩ := exists_long_reading D N β hQ hd hD hR hN hβ hl u h₀ h₁
  exact norm_progression_sum_le N β A (innerₗ V u) p j i
    (le_trans (by norm_num : (1 : ℝ)/2 ≤ 10) hi) (hj.trans (by norm_num))

/-- A shorter contraction scale for a dyadic progression. The Fourier
estimate holds with the same frequency window and sample count as
`progression_band`, but with more levels and shorter generators. -/
theorem progression_band_short
    (D : V ≃L[ℝ] V) (N : ι → ℕ) (β : ι → V) {Q T : ℝ}
    (hQ : 100 ≤ Q) (hd : (d : ℝ) ≤ 40 * Q ^ 2)
    (hD : ‖D.toContinuousLinearMap‖ ≤ exp (-(Q^300)))
    (hR : ‖D.symm.toContinuousLinearMap‖ ≤ exp (Q^310))
    (hN : ∀ i, exp (Q ^ 315) ≤ N i)
    (hβ : ∀ i, (N i : ℝ) * ‖β i‖ ≤ exp T)
    (hl : ∀ u : V, ‖u‖ ≠ 0 →
      ∃ i, exp (-(Q ^ 5100)) * ‖u‖ ≤ (N i : ℝ) * |⟪u, β i⟫|)
    (p : ℕ) (u : V) (h₀ : exp (Q ^ 5200) ≤ ‖u‖) (h₁ : ‖u‖ ≤ exp (2 * T)) :
    let κ := Fin (⌈3 * T / Q ^ 300⌉₊ + 1)
    let A := fun j : κ => D.toLinearEquiv.toLinearMap ^ j.val
    ‖∑ a : ProgressionArray κ N p,
      Complex.exp (↑(2 * π * ⟪u, progressionImage N β A p a⟫) * Complex.I)‖ ≤
        (Fintype.card (ProgressionArray κ N p) : ℝ) / 2 ^ p := by
  intro κ A
  have hp : 0 < Q := by linarith only [hQ]
  obtain ⟨i,j,hi,hj⟩ := exists_long_reading_of_powers (a := 310) (b := 315)
    (by decide) (by decide) (H := Q ^ 300) (by positivity) D N β hQ hd hD hR hN hβ hl u h₀ h₁
  exact norm_progression_sum_le N β A (innerₗ V u) p j i
    (le_trans (by norm_num : (1 : ℝ)/2 ≤ 10) hi) (hj.trans (by norm_num))

omit [DecidableEq ι] in
/-- Collapse the independent copies to one bounded integer coefficient
per level and generator, without changing the image. -/
theorem progressionImage_coeffs {κ : Type*} [Fintype κ]
    (N : ι → ℕ) (β : ι → V) (A : κ → V →ₗ[ℝ] V) (p : ℕ)
    (a : ProgressionArray κ N p) :
    ∃ c : κ → ι → ℤ, (∀ j i, |c j i| ≤ (p : ℤ) * N i) ∧
      progressionImage N β A p a = ∑ j, A j (∑ i, (c j i : ℝ) • β i) := by
  let c (j : κ) (i : ι) (l : Fin p) : ℤ := ((a j l i).val : ℤ) - N i
  refine ⟨fun j i => ∑ l, c j i l,?_,?_⟩
  · intro j i
    refine (abs_sum_le_sum_abs ..).trans ?_
    have hh (l : Fin p) : |c j i l| ≤ (N i : ℤ) := by
      have := (a j l i).isLt
      unfold c
      rw [abs_le]
      omega
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun l _ => hh l)
  · unfold progressionImage
    refine sum_congr rfl fun j _ => congrArg (A j) ?_
    rw [sum_comm]
    simp only [c,Int.cast_sum,Int.cast_sub,Int.cast_natCast,sum_smul]

end PriceEntropy

