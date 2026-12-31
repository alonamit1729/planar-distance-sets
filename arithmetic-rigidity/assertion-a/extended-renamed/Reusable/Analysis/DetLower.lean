module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# A lower bound on a linear contraction via its determinant

For a contraction, the product of all singular values never exceeds any one of
them. We use the eigenvalues of the squared absolute value to avoid square roots.
-/

public section

open Module Finset
namespace LinearMap

/-- A linear contraction in a finite-dimensional inner product space is bounded
below by the norm of its determinant, including in dimension zero. -/
theorem norm_det_mul_norm_le_of_contracting {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] E)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (x : E) : ‖LinearMap.det A‖ * ‖x‖ ≤ ‖A x‖ := by
  let T := A.adjoint.comp A
  have hT : T.IsSymmetric := A.isSymmetric_adjoint_comp_self
  let n := finrank 𝕜 E
  have hd : finrank 𝕜 E = n := rfl
  let b := hT.eigenvectorBasis hd
  let μ := hT.eigenvalues hd
  -- The spectrum of the Gram operator lies in [0, 1].
  have he (u : E) : inner 𝕜 u (T u) = (‖A u‖ : 𝕜) ^ 2 := by
    rw [show T u = A.adjoint (A u) from rfl, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  have hev (i : Fin n) : T (b i) = (μ i : 𝕜) • b i := hT.apply_eigenvectorBasis hd i
  have heμ (i : Fin n) : μ i = ‖A (b i)‖ ^ 2 := by
    apply RCLike.ofReal_injective (K := 𝕜)
    have hh := he (b i)
    rw [hev i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one,
       RCLike.ofReal_one, one_pow, mul_one] at hh
    rw [RCLike.ofReal_pow]
    exact hh
  have hnonneg (i) : 0 ≤ μ i := (sq_nonneg _).trans_eq (heμ i).symm
  have hle (i) : μ i ≤ 1 := by
    rw [heμ]
    simpa only [b.norm_eq_one, one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hA (b i)) 2
  -- Its determinant is therefore a lower bound for each eigenvalue.
  have hdet : ‖LinearMap.det A‖ ^ 2 = ∏ i, μ i := by
    have hstar : LinearMap.det A.adjoint = (starRingEnd 𝕜) (LinearMap.det A) := by
      rw [← det_toMatrix b.toBasis, toMatrix_adjoint, Matrix.det_conjTranspose, det_toMatrix,
        RCLike.star_def]
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [RCLike.ofReal_pow, RCLike.ofReal_prod, ← RCLike.conj_mul, ← hstar, ← det_comp]
    exact hT.det_eq_prod_eigenvalues hd
  have hl (i) : ‖LinearMap.det A‖ ^ 2 ≤ μ i := by
    rw [hdet, ← univ.mul_prod_erase μ (mem_univ i)]
    apply mul_le_of_le_one_right (hnonneg i)
    exact prod_le_one₀ (fun j _ => hnonneg j) (fun j _ => hle j)
  -- Expand the quadratic form in an orthonormal eigenbasis.
  have hs : ‖A x‖ ^ 2 = ∑ i, μ i * ‖inner 𝕜 (b i) x‖ ^ 2 := by
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [RCLike.ofReal_pow, ← he, ← b.sum_inner_mul_inner x (T x), RCLike.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    have hu : inner 𝕜 (b i) (T x) = (μ i : 𝕜) * inner 𝕜 (b i) x := by
      rw [← b.repr_apply_apply, ← b.repr_apply_apply]
      exact hT.eigenvectorBasis_apply_self_apply hd x i
    rw [hu, RCLike.ofReal_mul, RCLike.ofReal_pow, ← RCLike.conj_mul, inner_conj_symm, mul_left_comm]
  rw [← sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _), mul_pow,
       ← b.sum_sq_norm_inner_right x, hs, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)

end LinearMap
