module

public import Reusable.NumberTheory.FractionalNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Archimedean separation with different denominators

A single bound handles a pair of elements with unrelated integer
denominators. The radii can differ at each complex embedding.
-/

public section
open scoped nonZeroDivisors
open Finset Module
namespace FractionalIdeal

/-- Bound the absolute norm using a pair of points that become members
of the ideal after multiplication by two positive natural numbers.
Here `D` bounds the displacement after dividing by the given radii. -/
theorem absNorm_le_of_cleared_sub {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra ℚ K] [Module.Finite ℚ K] {I : FractionalIdeal R⁰ K} {x y : K} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hx : (m:K)*x ∈ I) (hy : (n:K)*y ∈ I) (h : x ≠ y)
    (r : (K →ₐ[ℚ] ℂ) → ℝ) {D : ℝ} (hD : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x - σ y‖ ≤ D * r σ) :
    (absNorm I : ℝ) ≤ ((m:ℝ)*n*D)^finrank ℚ K * ∏ σ, r σ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have ha : (m:K)*n*(x-y) ∈ I := by
    rw [show (m:K)*n*(x-y) = n • ((m:K)*x) - m • ((n:K)*y) by rw [nsmul_eq_mul,nsmul_eq_mul]; ring]
    exact (I : Submodule R K).sub_mem ((I : Submodule R K).nsmul_mem hx _)
      ((I : Submodule R K).nsmul_mem hy _)
  have hb : (m:K)*n*(x-y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne'))
      (sub_ne_zero.mpr h)
  calc
    _ ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ ((m:K)*n*(x-y))‖ := absNorm_le_prod_norm_embeddings ha hb
    _ ≤ ∏ σ : K →ₐ[ℚ] ℂ, ((m:ℝ)*n*D) * r σ := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => ?_)
      rw [map_mul,map_mul,map_natCast,map_natCast,map_sub,norm_mul,norm_mul,
        Complex.norm_natCast,Complex.norm_natCast,mul_assoc ((m:ℝ)*n) D]
      exact mul_le_mul_of_nonneg_left (hD σ) (by positivity)
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,AlgHom.card]

end FractionalIdeal
