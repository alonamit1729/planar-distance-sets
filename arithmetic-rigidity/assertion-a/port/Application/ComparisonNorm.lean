module

public import Application.TangentFrame
import Reusable.Analysis.DetLower
import Reusable.Analysis.NormPerturbation

/-!
# Uniform norm bound on the comparison action

The restricted endpoint maps are contractions by orthogonality. The left
determinant lower bound therefore controls the inverse, uniformly in the
block dimension and in the number of summands.
-/

public section
open Real
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000

variable {Y γ : Type} {Q : ℝ}

/-- The comparison graph map obeys the inverse determinant bound at each block. -/
theorem PointBlock.norm_comparisonMap_le {k : Type} [RCLike k] (p : PointBlock k Y γ Q)
    (j : γ) (x : BlockCol k) : ‖p.comparisonMap j x‖ ≤ exp (Q^4) * ‖x‖ := by
  let D := endpointAlong (p.u j) (matrixLeft p.basis)
  let R := endpointAlong (p.u j) (matrixRight p.basis)
  let e := D.equivOfDetNeZero (abs_pos.mp ((exp_pos _).trans_le (p.left_det j)))
  have pair (t : BlockCol k) : ‖D t‖^2 + ‖R t‖^2 = ‖t‖^2 := by
    refine (p.orthogonal (alongDirection (p.u j) t)).trans ?_
    simp only [alongDirection, norm_smul, p.unit j, mul_one]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hD (t : BlockCol k) : ‖D t‖ ≤ ‖t‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (pair t)
  have hR (t : BlockCol k) : ‖R t‖ ≤ ‖t‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (pair t)
  have hd : exp (-(Q^4)) ≤ ‖LinearMap.det D‖ := by
    rw [Real.norm_eq_abs]
    exact p.left_det j
  change ‖R (e.symm x)‖ ≤ _
  refine (hR _).trans ?_
  have hb := (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
    (D.norm_det_mul_norm_le_of_contracting hD (e.symm x))
  change exp (-(Q^4)) * ‖e.symm x‖ ≤ ‖e (e.symm x)‖ at hb
  rw [e.apply_symm_apply, exp_neg] at hb
  exact (inv_mul_le_iff₀ (exp_pos _)).mp hb

/-- The operator norm of the comparison action has the same bound for every
prefix length and motion, with no loss from taking the direct sum. -/
theorem norm_comparisonSlope_le {K : ℕ → Type} [∀ n, RCLike (K n)]
    (p : ∀ n, PointBlock (K n) Y γ Q) (L : ℕ) (j : γ) :
    ‖comparisonSlope p L j‖ ≤ exp (Q^4) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le fun x => ?_
  refine (PiLp.norm_bounds_of_forall_coord (c := 0) (x := x) (y := comparisonSlope p L j x)
    le_rfl (exp_pos _).le ?_).2
  exact fun i => ⟨by rw [zero_mul]; exact norm_nonneg _, (p i.val).norm_comparisonMap_le j (x i)⟩

end PriceEntropy
