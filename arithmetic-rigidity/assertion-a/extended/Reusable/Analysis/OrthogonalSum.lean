module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Orthogonal splitting of a finite Hilbert sum

Regroup the first and second components of a family of orthogonal
splittings. The two families need not have the same dimensions.
-/

@[expose] public section

open WithLp

namespace LinearIsometryEquiv

variable {I : Type*} [Fintype I] {Z B C : I → Type*}
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, InnerProductSpace ℝ (Z i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, NormedAddCommGroup (C i)] [∀ i, InnerProductSpace ℝ (C i)]

/-- Orthogonally identify the sum of split spaces with the product of
the two separate Hilbert sums. -/
noncomputable def sumSplittings (e : ∀ i, Z i ≃ₗᵢ[ℝ] WithLp 2 (B i × C i)) :
    PiLp 2 Z ≃ₗᵢ[ℝ] WithLp 2 (PiLp 2 B × PiLp 2 C) where
  toFun x := toLp 2 (toLp 2 fun i => (e i (x i)).fst, toLp 2 fun i => (e i (x i)).snd)
  invFun y := toLp 2 fun i => (e i).symm (toLp 2 (y.fst i, y.snd i))
  left_inv x := PiLp.ext fun i => (e i).symm_apply_apply _
  right_inv y := by
    apply ofLp_injective 2
    apply Prod.ext <;> apply PiLp.ext <;> intro i <;> simp
  map_add' x y := by
    apply ofLp_injective 2
    apply Prod.ext <;> apply PiLp.ext <;> intro i <;> simp
  map_smul' r x := by
    apply ofLp_injective 2
    apply Prod.ext <;> apply PiLp.ext <;> intro i <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (prod_norm_sq_eq_of_L2 (e i (x i))).symm.trans
      (congrArg (· ^ 2) ((e i).norm_map _))

end LinearIsometryEquiv
