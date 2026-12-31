module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity

/-!
# Identifying a positive definite matrix from projective data

A positive definite matrix of fixed nonzero determinant is determined by
the ratios of inverse powers of the form on a set of projective representatives.
-/

public section

open RCLike
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {K n U : Type*} [RCLike K] [Fintype n] [DecidableEq n]
  {A B : Matrix n n K}

omit [DecidableEq n] in
private theorem le_of_hermitian_eq (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : ∀ x, star x ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ (B *ᵥ x)) : A ≤ B := by
  apply Matrix.le_iff.mpr
  apply PosSemidef.of_dotProduct_mulVec_nonneg (hb.sub ha)
  intro x
  rw [sub_mulVec, dotProduct_sub, he, sub_self]

omit [DecidableEq n] in
private theorem form_real (ha : A.PosDef) (x : n → K) :
    (↑(re (star x ⬝ᵥ (A *ᵥ x))) : K) = star x ⬝ᵥ (A *ᵥ x) := by
  apply RCLike.ext
  · rw [ofReal_re]
  · rw [ofReal_im, (RCLike.nonneg_iff.mp (ha.posSemidef.dotProduct_mulVec_nonneg x)).2]

/-- Positive definite matrices with equal nonzero determinant agree if their
quadratic forms are positively proportional on projective representatives. -/
theorem PosDef.eq_of_proportional_on_representatives [Nonempty n]
    (ha : A.PosDef) (hb : B.PosDef) (hd : A.det = B.det) (hd' : B.det ≠ 0)
    (d : U → n → K) (hspan : ∀ x : n → K, x ≠ 0 → ∃ u t, x = (t : K) • d u)
    {r : ℝ} (hr : 0 < r)
    (he : ∀ u, re (star (d u) ⬝ᵥ (A *ᵥ d u)) = r * re (star (d u) ⬝ᵥ (B *ᵥ d u))) :
    A = B := by
  have hsc (u : U) : star (d u) ⬝ᵥ (A *ᵥ d u) = star (d u) ⬝ᵥ (((r : K) • B) *ᵥ d u) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← form_real ha (d u), he,
      ofReal_mul, form_real hb]
  have hfull (x : n → K) : star x ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ (((r : K) • B) *ᵥ x) := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨u, t, rfl⟩ := hspan x hx
    rw [star_smul, mulVec_smul, mulVec_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, hsc]
  have hher : ((r : K) • B).IsHermitian := hb.isHermitian.smul (by simp [IsSelfAdjoint])
  have hAB : A = (r : K) • B := le_antisymm
    (le_of_hermitian_eq ha.isHermitian hher hfull)
    (le_of_hermitian_eq hher ha.isHermitian fun x => (hfull x).symm)
  rw [hAB, det_smul] at hd
  have hp : (r : K) ^ Fintype.card n = 1 := mul_right_cancel₀ hd' (hd.trans (one_mul _).symm)
  have hr1 : r = 1 := by
    apply (pow_left_inj₀ hr.le zero_le_one (Fintype.card_pos (α := n)).ne').mp
    apply RCLike.ofReal_injective (K := K)
    rw [ofReal_pow, hp, one_pow, ofReal_one]
  simpa [hr1] using hAB

/-- A nonzero natural inverse power of a positive definite quadratic form,
specified up to scale on projective representatives, identifies the matrix
once its nonzero determinant is fixed. -/
theorem PosDef.eq_of_inverse_power_ratios [Nonempty n]
    (ha : A.PosDef) (hb : B.PosDef) (hd : A.det = B.det) (hd' : B.det ≠ 0)
    (d : U → n → K) (hne : ∀ u, d u ≠ 0)
    (hspan : ∀ x : n → K, x ≠ 0 → ∃ u t, x = (t : K) • d u)
    {k : ℕ} (hk : k ≠ 0) (v : U)
    (he : ∀ u, (re (star (d u) ⬝ᵥ (A *ᵥ d u)) ^ k)⁻¹ *
        (re (star (d v) ⬝ᵥ (B *ᵥ d v)) ^ k)⁻¹ =
      (re (star (d v) ⬝ᵥ (A *ᵥ d v)) ^ k)⁻¹ *
        (re (star (d u) ⬝ᵥ (B *ᵥ d u)) ^ k)⁻¹) : A = B := by
  have pa (u) := ha.re_dotProduct_pos (hne u)
  have pb (u) := hb.re_dotProduct_pos (hne u)
  apply ha.eq_of_proportional_on_representatives hb hd hd' d hspan (div_pos (pa v) (pb v))
  intro u
  have h := he u
  rw [← mul_inv, ← mul_inv] at h
  have h := inv_injective h
  rw [← mul_pow, ← mul_pow,
    pow_left_inj₀ (mul_pos (pa u) (pb v)).le (mul_pos (pa v) (pb u)).le hk] at h
  rw [div_mul_eq_mul_div, eq_div_iff (pb v).ne']
  exact h

end Matrix
