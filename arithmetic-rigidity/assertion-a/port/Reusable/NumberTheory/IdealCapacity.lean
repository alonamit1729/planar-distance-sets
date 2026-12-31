module

public import Reusable.NumberTheory.IdealPacking
import Mathlib.Tactic.NormNum

/-!
# Volume and cardinality bounds for a fractional ideal with varying denominators

Two distinct points guarantee that at least one is nonzero. The norm of that point
after clearing its own denominator gives a lower bound on the normalized product
of radii. Thus packing with twice each radius is applicable without an independent
volume hypothesis.
-/

public section
open Finset Module
open scoped nonZeroDivisors
namespace FractionalIdeal

/-- For at least two distinct points with individual denominators at most `B`,
bound the product of the embedding radii divided by the ideal norm from below,
and the cardinality from above in terms of this product. Every complex embedding
is counted separately, with no compatibility required of conjugate radii. -/
theorem embedding_capacity {R K Y : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra ℚ K] [Module.Finite ℚ K] {I : FractionalIdeal R⁰ K}
    {s : Finset Y} (z : Y → K) (r : (K →ₐ[ℚ] ℂ) → ℝ) {B : ℝ}
    (hs : 2 ≤ s.card) (hz : Set.InjOn z s) (hI : I ≠ 0) (hr : ∀ σ, 0 < r σ)
    (hden : ∀ i ∈ s, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ B ∧ (m:K)*z i ∈ I)
    (hpt : ∀ i ∈ s, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ r σ) :
    let d := finrank ℚ K
    let M := (∏ σ, r σ) / (I.absNorm:ℝ)
    (B^d)⁻¹ ≤ M ∧ (s.card:ℝ) ≤ (6*B^2)^d * M := by
  intro d M
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨i, hi, hzi⟩ : ∃ i ∈ s, z i ≠ 0 := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hs
    by_cases h : z i = 0
    · exact ⟨j, hj, fun he => hij (hz hi hj (h.trans he.symm))⟩
    · exact ⟨i, hi, h⟩
  obtain ⟨m, hm, hmb, hmz⟩ := hden i hi
  have hB : 1 ≤ B := le_trans (by exact_mod_cast Nat.one_le_of_lt hm : (1:ℝ) ≤ m) hmb
  have hB₀ := zero_lt_one.trans_le hB
  have hN : 0 < (I.absNorm:ℝ) := by
    exact_mod_cast (absNorm_nonneg I).lt_of_ne (Ne.symm (mt absNorm_eq_zero_iff.mp hI))
  have hlow : 1 ≤ B^d * M := by
    unfold M
    rw [← mul_div_assoc, one_le_div hN]
    calc
      _ ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ ((m:K)*z i)‖ := absNorm_le_prod_norm_embeddings hmz
        (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hzi)
      _ ≤ ∏ σ, B * r σ := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => ?_
        rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
        exact mul_le_mul hmb (hpt i hi σ) (norm_nonneg _) hB₀.le
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, AlgHom.card]
  refine ⟨(inv_le_iff_one_le_mul₀' (pow_pos hB₀ d)).mpr hlow, ?_⟩
  let V := (2*B^2)^d * M
  have hV : 1 ≤ V := by
    rw [show V = (2*B)^d * (B^d*M) by
      unfold V
      rw [← mul_assoc, ← mul_pow, mul_assoc, ← sq]]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hB)) hlow
  have hvol : (B*B)^d * (∏ σ, 2*r σ) ≤ V * (I.absNorm:ℝ) := by
    unfold V M
    rw [mul_assoc _ (_ / _), div_mul_cancel₀ _ hN.ne', prod_mul_distrib, prod_const,
      card_univ, AlgHom.card, ← mul_assoc, ← mul_pow, mul_comm (B*B), ← sq]
  have hdiam : ∀ i ∈ s, ∀ j ∈ s, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i) - σ (z j)‖ ≤ 2*r σ := by
    intro i hi j hj σ
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hpt i hi σ) (hpt j hj σ))
  have hp := card_le_of_embedding_diameters z (fun σ => 2*r σ) hI hz
    (fun σ => mul_pos (by norm_num) (hr σ)) hB₀.le hV hvol hden hdiam
  apply hp.trans_eq
  unfold V
  rw [← mul_assoc, ← mul_pow, ← mul_assoc, show (3:ℝ)*2 = 6 by norm_num]

end FractionalIdeal
