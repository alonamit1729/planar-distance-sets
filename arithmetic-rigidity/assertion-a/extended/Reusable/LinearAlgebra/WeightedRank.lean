module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A Frobenius bound for the dimension of a fixed subspace

For a square array over the reals or complexes, the sum of squared entry norms
bounds the dimension of every subspace it fixes pointwise. No normality or
self-adjointness is needed.
-/

public section

namespace Submodule
open Module WithLp

/-- The dimension of a subspace fixed pointwise by an array is at most the
square of its Frobenius norm. Apply Bessel's inequality to each conjugated
row against an orthonormal basis of the subspace, then sum over the rows. -/
theorem finrank_le_sum_sq_norm_of_fixed {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (W : Submodule 𝕜 (ι → 𝕜)) (a : ι → ι → 𝕜)
    (h : ∀ v ∈ W, ∀ i, v i = ∑ j, a i j * v j) :
    (finrank 𝕜 W : ℝ) ≤ ∑ i, ∑ j, ‖a i j‖ ^ 2 := by
  let e : (ι → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 ι := (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
  let V := W.map e.toLinearMap
  let b := stdOrthonormalBasis 𝕜 V
  let u : Fin (finrank 𝕜 V) → EuclideanSpace 𝕜 ι := V.subtypeₗᵢ ∘ b
  have hu : Orthonormal 𝕜 u := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have hm (k) : (u k).ofLp ∈ W := by
    obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp (b k).property
    change e v = u k at he
    rw [← he]
    exact hv
  have bound (i : ι) : (∑ k, ‖(u k).ofLp i‖ ^ 2) ≤ ∑ j, ‖a i j‖ ^ 2 := by
    let r : EuclideanSpace 𝕜 ι := toLp 2 (star (a i))
    have hi (k) : Inner.inner 𝕜 r (u k) = (u k).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, h _ (hm k) i]
      simp only [r, star_star, dotProduct]
    calc
      _ = ∑ k, ‖Inner.inner 𝕜 (u k) r‖ ^ 2 := by
        simp_rw [norm_inner_symm (u _) r, hi]
      _ ≤ ‖r‖ ^ 2 := hu.sum_inner_products_le r
      _ = _ := by simp [EuclideanSpace.norm_sq_eq, r]
  calc
    (finrank 𝕜 W : ℝ) = ∑ k, ‖u k‖ ^ 2 := by
      simp [hu.norm_eq_one, V, e.finrank_map_eq]
    _ = ∑ i, ∑ k, ‖(u k).ofLp i‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => bound i

end Submodule
