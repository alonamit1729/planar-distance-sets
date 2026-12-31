module

public import Mathlib.Analysis.Complex.Basic

/-! # Complex embeddings intertwining inversion and conjugation -/

public section
open scoped ComplexConjugate

/-- Nonzero elements inverted by a field endomorphism have modulus one
in any complex embedding for which that endomorphism acts as conjugation.
There is no algebraicity or finite-degree assumption on the field. -/
theorem RingHom.norm_eq_one_of_star_eq_comp {F : Type*} [Field F]
    (σ : F →+* ℂ) (e : F →+* F) (h : star σ = σ.comp e)
    {x : F} (hx : x ≠ 0) (he : e x = x⁻¹) : ‖σ x‖ = 1 := by
  have hc : conj (σ x) = σ (e x) := RingHom.congr_fun h x
  have hs : σ x ≠ 0 := (map_eq_zero_iff σ σ.injective).not.mpr hx
  have hh := Complex.mul_conj (σ x)
  rw [hc,he,map_inv₀,mul_inv_cancel₀ hs,Complex.normSq_eq_norm_sq] at hh
  have h₁ : ‖σ x‖^2 = 1 := Complex.ofReal_injective (hh.symm.trans Complex.ofReal_one.symm)
  exact (sq_eq_one_iff.mp h₁).resolve_right (ne_of_gt (neg_one_lt_zero.trans_le (norm_nonneg _)))
