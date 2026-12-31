module

public import Reusable.Analysis.CharpolyBound

/-!
# Backward observability bound by Cayley–Hamilton

Control an arbitrary linear observation at the start of a backward
orbit by the next d readings. The estimate does not use any norm bound
on the observation map or any spanning property of its inputs.
-/

public section

open Finset Module

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- In dimension d the estimate uses exactly the observations at
times 1 through d. It also works for a noninvertible transition if
the displayed finite backward orbit exists. -/
theorem norm_of_backward_orbit_le (T : E →L[𝕜] E) (x : ℕ → E) (φ : E →ₗ[𝕜] F)
    {R B : ℝ} (hR : 1 ≤ R) (hT : ‖T‖ ≤ R)
    (hx : ∀ i < finrank 𝕜 E, T (x (i+1)) = x i)
    (hφ : ∀ i, 0 < i → i ≤ finrank 𝕜 E → ‖φ (x i)‖ ≤ B) :
    ‖φ (x 0)‖ ≤ finrank 𝕜 E * (((finrank 𝕜 E + 1 : ℝ) * R) ^ finrank 𝕜 E * B) := by
  let d := finrank 𝕜 E
  let A := T.toLinearMap
  have horb (i : ℕ) (hi : i ≤ d) : (A ^ i) (x d) = x (d-i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,ih (by omega)]
      exact (congrArg T (congrArg x (show d - i = d - (i+1) + 1 by omega))).trans
        (hx (d - (i+1)) (by change _ < d; omega))
  have hlead : A.charpoly.coeff d = 1 := by
    simpa only [A.charpoly_natDegree] using A.charpoly_monic.coeff_natDegree
  have h := A.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range,A.charpoly_natDegree,sum_range_succ,hlead,one_smul] at h
  have h' := congrArg (fun U : End 𝕜 E => φ (U (x d))) h
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    map_add,map_sum,map_smul,LinearMap.zero_apply,map_zero] at h'
  rw [horb d le_rfl,Nat.sub_self] at h'
  rw [eq_neg_of_add_eq_zero_right h',norm_neg]
  let C := ((d + 1 : ℝ) * R) ^ d
  have hv (i : ℕ) (hi : i ∈ range d) :
      ‖A.charpoly.coeff i • φ ((A ^ i) (x d))‖ ≤ C * B := by
    have hi' := mem_range.mp hi
    rw [horb i hi'.le,norm_smul]
    exact mul_le_mul (T.norm_charpoly_coeff_le hR hT hi'.le)
      (hφ (d-i) (by omega) (Nat.sub_le ..)) (norm_nonneg _) (by
        unfold C
        exact pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hR)) _)
  simpa only [sum_const,card_range,nsmul_eq_mul] using norm_sum_le_of_le _ hv

end ContinuousLinearMap
