module

public import Reusable.Analysis.TotallyReal
public import Reusable.LinearAlgebra.DiagonalWordAction
import Reusable.LinearAlgebra.ConjugateRealForm

/-!
# Bounds for words in diagonal coordinates on a real form

A complex extension of a real row can have very large norm. For words
preserving the real form, evaluate first on that form. This loses no
condition number of either the diagonalization or the extension.
-/

public section
open Finset
open scoped ComplexConjugate

variable {E ι γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype γ]

/-- In separating conjugate coordinates intertwining a family of bounded
real actions with diagonal ones, a real functional is represented by a
single complex row. Its word bounds on the real form depend only on
the original real norms. No injectivity of the actions is needed. -/
theorem ContinuousLinearMap.exists_real_diagonalWords_row
    (f : E →L[ℝ] ℝ) (A : E →ₗ[ℝ] (ι → ℂ)) (hi : Function.Injective A)
    (hc : ∀ i, ∃ j, ∀ x, A x j = conj (A x i))
    (M : γ → E →L[ℝ] E) (u : γ → ι → ℂ)
    (ha : ∀ j x, A (M j x) = u j * A x)
    {B : ℝ} (hM : ∀ j, ‖M j‖ ≤ B) (hB : 1 ≤ B) :
    ∃ a : ι → ℂ, (∀ x, a ⬝ᵥ A x = (f x : ℂ)) ∧
      ∀ k, ∀ w ∈ diagonalWords u k, ∀ x,
        ‖(a*w) ⬝ᵥ A x‖ ≤ ‖f‖ * (B^k * ‖x‖) := by
  obtain ⟨g,hg⟩ := f.exists_extension_along_totally_real A
    (A.eq_zero_of_conjugate_coordinates hi LinearMap.id Function.injective_id hc)
  obtain ⟨a,h⟩ := ContinuousLinearMap.exists_comp_eq_dotProduct
    (ContinuousLinearMap.id ℂ (ι → ℂ)) g
  have he (x : E) : a ⬝ᵥ A x = (f x : ℂ) := (h (A x)).symm.trans (hg x)
  refine ⟨a,he,?_⟩
  intro k
  induction k with
  | zero =>
    intro w hw x
    rw [diagonalWords, mem_singleton] at hw
    rw [hw, mul_one, he, Complex.norm_real, pow_zero, one_mul]
    exact f.le_opNorm x
  | succ k ih =>
    intro w hw x
    rw [diagonalWords] at hw
    rcases mem_union.mp hw with hw | hw
    · exact (ih w hw x).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hB (Nat.le_succ k)) (norm_nonneg _)) (norm_nonneg _))
    obtain ⟨⟨v,j⟩,hp,rfl⟩ := mem_image.mp hw
    change ‖(a * (v * u j)) ⬝ᵥ A x‖ ≤ _
    have eq : (a * (v * u j)) ⬝ᵥ A x = (a * v) ⬝ᵥ A (M j x) := by
      simp only [ha, dotProduct, Pi.mul_apply, mul_assoc]
    rw [eq, pow_succ, mul_assoc]
    refine (ih v (mem_product.mp hp).1 (M j x)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((M j).le_of_opNorm_le (hM j) x)
        (pow_nonneg (zero_le_one.trans hB) k)) (norm_nonneg _)

