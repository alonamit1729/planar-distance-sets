module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Coefficient bounds for a characteristic polynomial from principal minors

These estimates need neither a splitting field nor a bound for eigenvalues.
-/

public section
open Finset Module

namespace Matrix
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedField 𝕜]
  (M : Matrix ι ι 𝕜) {R : ℝ}

/-- The elementary Leibniz bound on a determinant in terms of an entry bound. -/
theorem norm_det_le_factorial_mul_pow (h : ∀ i j, ‖M i j‖ ≤ R) :
    ‖M.det‖ ≤ (Fintype.card ι).factorial * R ^ Fintype.card ι := by
  rw [det_apply']
  have hbound (σ : Equiv.Perm ι) :
      ‖(↑(Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, M (σ i) i‖ ≤ R ^ Fintype.card ι := by
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
    rw [norm_mul,hsign,one_mul,norm_prod]
    simpa using prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg (M (σ i) i))
      (fun i _ => h (σ i) i)
  simpa only [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul] using
    norm_sum_le_of_le univ (fun σ _ => hbound σ)

/-- Each coefficient is bounded by the number of principal minors
of the appropriate order times their common Leibniz bound. -/
theorem norm_charpoly_coeff_sub_le (h : ∀ i j, ‖M i j‖ ≤ R)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ‖M.charpoly.coeff (Fintype.card ι - k)‖ ≤
      (Fintype.card ι).choose k * ((k.factorial : ℝ) * R ^ k) := by
  rw [charpoly_coeff_eq_sum_minors M k hk,norm_mul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul]
  have hb (s : Finset ι) (hs : s ∈ univ.powersetCard k) :
      ‖(M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det‖ ≤
        (k.factorial : ℝ) * R ^ k := by
    simpa only [Fintype.card_coe,(mem_powersetCard.mp hs).2] using
      (M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).norm_det_le_factorial_mul_pow
        (fun i j => h i j)
  simpa only [sum_const,card_powersetCard,card_univ,nsmul_eq_mul] using
    norm_sum_le_of_le _ hb

end Matrix

namespace ContinuousLinearMap
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A uniform bound for the coefficients of the characteristic
polynomial of a real or complex operator of norm at most R. -/
theorem norm_charpoly_coeff_le (T : E →L[𝕜] E) {R : ℝ} (hR : 1 ≤ R)
    (h : ‖T‖ ≤ R) {i : ℕ} (hi : i ≤ finrank 𝕜 E) :
    ‖T.toLinearMap.charpoly.coeff i‖ ≤ ((finrank 𝕜 E + 1 : ℝ) * R) ^ finrank 𝕜 E := by
  let d := finrank 𝕜 E
  let k := d - i
  let b := stdOrthonormalBasis 𝕜 E
  let M := LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap
  have hm (j l : Fin d) : ‖M j l‖ ≤ R := by
    unfold M
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
    refine (PiLp.norm_apply_le _ _).trans ?_
    rw [b.repr.norm_map,OrthonormalBasis.coe_toBasis]
    exact (T.le_opNorm (b l)).trans (by rw [b.norm_eq_one,mul_one]; exact h)
  have hc := M.norm_charpoly_coeff_sub_le hm (show k ≤ Fintype.card (Fin d) by
    rw [Fintype.card_fin]; exact Nat.sub_le ..)
  rw [Fintype.card_fin,show d - k = i from Nat.sub_sub_self hi] at hc
  rw [← T.toLinearMap.charpoly_toMatrix b.toBasis]
  refine hc.trans ?_
  have h₁ : 1 ≤ ((d : ℝ) + 1) * R :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg d)) hR
  refine le_trans ?_ (pow_le_pow_right₀ h₁ (show k ≤ d from Nat.sub_le ..))
  rw [← mul_assoc,mul_comm _ (k.factorial : ℝ),← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hR) k)
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg d)
    (le_add_of_nonneg_right zero_le_one) k)
  exact_mod_cast d.descFactorial_le_pow k

end ContinuousLinearMap
