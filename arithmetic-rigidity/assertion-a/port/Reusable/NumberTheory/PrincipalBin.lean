module

public import Reusable.NumberTheory.IdealCapacity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Packing generators of one fractional ideal in a logarithmic box

Fix the integer parts of all scaled logarithms of the absolute values at
complex embeddings. Any generator in this box then bounds every other
generator coordinatewise, up to a factor of three. The product of the
reference absolute values equals the ideal norm, so the scales and the
choice of ideal disappear from the packing bound.
-/

public section

open Finset Module Real
open scoped nonZeroDivisors

namespace FractionalIdeal

private theorem le_three_mul_of_floor_log_eq {u t r : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hr : 0 < r)
    (he : ⌊log (u * r)⌋ = ⌊log (t * r)⌋) : u ≤ 3 * t := by
  have hf := Int.lt_floor_add_one (log (u * r))
  rw [he] at hf
  have h := exp_strictMono (hf.trans_le (add_le_add_left (Int.floor_le (log (t * r))) 1))
  rw [exp_log (mul_pos hu hr), exp_add, exp_log (mul_pos ht hr)] at h
  apply le_of_mul_le_mul_right _ hr
  rw [mul_assoc, mul_comm (3 : ℝ)]
  exact h.le.trans (mul_le_mul_of_nonneg_left exp_one_lt_three.le (mul_pos ht hr).le)

/-- In one unit-width logarithmic box, the number of distinct generators of a
fixed fractional ideal is bounded by `18 ^ d`, with `d` the field degree.
The positive scale in each embedding can be chosen independently. -/
theorem card_le_of_log_bin {R K X : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra ℚ K] [Module.Finite ℚ K]
    (s : Finset X) (z : X → K) (r : (K →ₐ[ℚ] ℂ) → ℝ) (J : FractionalIdeal R⁰ K)
    (v : (K →ₐ[ℚ] ℂ) → ℤ) (hz : Set.InjOn z s) (hne : ∀ x ∈ s, z x ≠ 0)
    (hr : ∀ σ, 0 < r σ) (hJ : ∀ x ∈ s, spanSingleton R⁰ (z x) = J)
    (hv : ∀ x ∈ s, ∀ σ, ⌊log (‖σ (z x)‖ * r σ)⌋ = v σ) :
    (s.card : ℝ) ≤ 18 ^ finrank ℚ K := by
  by_cases hs : 2 ≤ s.card
  swap
  · have h₁ : (s.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : s.card ≤ 1)
    exact h₁.trans (one_le_pow₀ (by norm_num))
  obtain ⟨x₀, hx₀, _⟩ := one_lt_card.mp hs
  have hpos (x : X) (hx : x ∈ s) (σ : K →ₐ[ℚ] ℂ) : 0 < ‖σ (z x)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (hne x hx))
  have hJ₀ : J ≠ 0 := by
    rw [← hJ x₀ hx₀]
    exact spanSingleton_ne_zero_iff.mpr (hne x₀ hx₀)
  have hden : ∀ x ∈ s, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ 1 ∧ (m : K) * z x ∈ J := by
    intro x hx
    refine ⟨1, Nat.one_pos, by rw [Nat.cast_one], ?_⟩
    rw [Nat.cast_one, one_mul, ← hJ x hx]
    exact mem_spanSingleton_self _ _
  have hpt (x : X) (hx : x ∈ s) (σ : K →ₐ[ℚ] ℂ) : ‖σ (z x)‖ ≤ 3 * ‖σ (z x₀)‖ :=
    le_three_mul_of_floor_log_eq (hpos x hx σ) (hpos x₀ hx₀ σ) (hr σ)
      ((hv x hx σ).trans (hv x₀ hx₀ σ).symm)
  have hprod : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ (z x₀)‖) = (J.absNorm : ℝ) := by
    rw [← hJ x₀ hx₀, absNorm_span_singleton, ← norm_prod, ← Algebra.norm_eq_prod_embeddings,
      eq_ratCast, Complex.norm_ratCast, ← Rat.cast_abs]
  have hN : (J.absNorm : ℝ) ≠ 0 := by exact_mod_cast (absNorm_eq_zero_iff.not.mpr hJ₀)
  have hp := (embedding_capacity z (fun σ => 3 * ‖σ (z x₀)‖) hs hz hJ₀
    (fun σ => mul_pos (by norm_num) (hpos x₀ hx₀ σ)) hden hpt).2
  apply hp.trans_eq
  rw [one_pow, mul_one, prod_mul_distrib, prod_const, card_univ, AlgHom.card, hprod,
    mul_div_cancel_right₀ _ hN, ← mul_pow, show (6 : ℝ) * 3 = 18 by norm_num]

end FractionalIdeal
