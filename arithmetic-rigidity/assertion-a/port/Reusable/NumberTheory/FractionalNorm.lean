module

public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A lower bound for the product of conjugates in a fractional ideal

Inclusion reverses the absolute norm on nonzero fractional ideals. Applying
this to a principal ideal gives a lower bound in the Archimedean embedding.
Each conjugate complex embedding contributes its own factor.
-/

public section

open scoped nonZeroDivisors

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The absolute norm is antitone on nonzero fractional ideals.
The nonzero condition is needed because the absolute norm of zero is zero. -/
theorem absNorm_le_absNorm_of_le {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (h : I ≤ J) :
    absNorm J ≤ absNorm I := by
  have hJ : J ≠ 0 := fun he => hI (le_zero_iff.mp (h.trans he.le))
  have hi := mul_le_mul_right h J⁻¹
  rw [inv_mul_cancel₀ hJ, le_one_iff_exists_coeIdeal] at hi
  obtain ⟨A,hA⟩ := hi
  have hne : (A : FractionalIdeal R⁰ K) ≠ 0 := hA.symm ▸ mul_ne_zero (inv_ne_zero hJ) hI
  have hn : Ideal.absNorm A ≠ 0 := by
    have hne' := mt absNorm_eq_zero_iff.mp hne
    rwa [coeIdeal_absNorm, Nat.cast_eq_zero] at hne'
  rw [← mul_inv_cancel_left₀ hJ I, ← hA, map_mul, coeIdeal_absNorm]
  exact le_mul_of_one_le_right (absNorm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

/-- The product of the absolute values of all complex embeddings of a nonzero
member of a fractional ideal is at least the absolute norm of the ideal. -/
theorem absNorm_le_prod_norm_embeddings [Algebra ℚ K] [Module.Finite ℚ K]
    {I : FractionalIdeal R⁰ K} {x : K} (hx : x ∈ I) (h : x ≠ 0) :
    (absNorm I : ℝ) ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := by
  have hle := absNorm_le_absNorm_of_le (spanSingleton_ne_zero_iff.mpr h)
    (spanSingleton_le_iff_mem.mpr hx)
  rw [absNorm_span_singleton] at hle
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast,
    ← Rat.cast_abs]
  exact_mod_cast hle

end FractionalIdeal
