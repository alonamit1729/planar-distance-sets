module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# Lower bound for the stretch of a two-dimensional linear map

The image of a vector and its conjugate perpendicular span a parallelogram
whose determinant is the determinant of the map times the squared norm
of the vector. Cauchy–Schwarz bounds this by the product of the image
norms. No invertibility hypothesis is needed.
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace Matrix

variable {K : Type*} [RCLike K]

local notation "V" => EuclideanSpace K (Fin 2)

private noncomputable def perpColumn (u : V) : V := !₂[-conj (u 1), conj (u 0)]

private theorem norm_perpColumn (u : V) : ‖perpColumn u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [perpColumn, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_comm]

private theorem perpColumn_inner (u v : V) :
    ⟪perpColumn u, v⟫_K = u 0 * v 1 - u 1 * v 0 := by
  simp [perpColumn, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  ring

/-- For a real or complex two-by-two matrix, its determinant bounds
the product of the stretch in any given direction and the operator norm. -/
theorem norm_det_mul_norm_le_norm_apply_mul_opNorm_fin_two (B : Matrix (Fin 2) (Fin 2) K)
    (u : V) : ‖B.det‖ * ‖u‖ ≤ ‖B.toEuclideanLin u‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  by_cases hu : u = 0
  · simp [hu]
  have he : ⟪perpColumn (B.toEuclideanLin u), B.toEuclideanLin (perpColumn u)⟫_K =
      B.det * (↑(‖u‖ ^ 2) : K) := by
    rw [perpColumn_inner, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      RCLike.ofReal_add, RCLike.ofReal_pow, RCLike.ofReal_pow, ← RCLike.mul_conj, ← RCLike.mul_conj]
    simp [perpColumn, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have h := norm_inner_le_norm (𝕜 := K) (perpColumn (B.toEuclideanLin u))
    (B.toEuclideanLin (perpColumn u))
  rw [he, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _),
    norm_perpColumn, sq, ← mul_assoc] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have ht := B.toEuclideanLin.toContinuousLinearMap.le_opNorm (perpColumn u)
  rw [norm_perpColumn] at ht
  exact ht

end Matrix
