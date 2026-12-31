module

public import Reusable.LinearAlgebra.DiagonalWords
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Norm bounds for words in simultaneous diagonal coordinates

An intertwining map transports products of diagonal multipliers to products
of bounded operators. The bound on a row applied to such a product depends
only on the operator norms and the norm of the transported vector. In
particular, the intertwining map need not be invertible.
-/

public section

variable {τ V : Type*} [Fintype τ] [SeminormedAddCommGroup V]

/-- The pullback of a scalar functional to a finite product is an ordinary
bilinear dot product with a single row, without conjugation. -/
theorem ContinuousLinearMap.exists_comp_eq_dotProduct
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V]
    (T : (τ → 𝕜) →L[𝕜] V) (f : V →L[𝕜] 𝕜) :
    ∃ a : τ → 𝕜, ∀ z, f (T z) = a ⬝ᵥ z := by
  classical
  obtain ⟨a, ha⟩ := (dotProductEquiv 𝕜 τ).surjective (f.comp T).toLinearMap
  exact ⟨a, fun z => (LinearMap.congr_fun ha z).symm⟩

namespace Finset

variable {γ : Type*} [Fintype γ] [NormedSpace ℂ V]
variable (T : (τ → ℂ) →L[ℂ] V) (M : γ → V →L[ℂ] V) (u : γ → τ → ℂ)
  {B : ℝ} {k : ℕ} {w : τ → ℂ}

/-- Each letter increases the norm of the transported vector by at most
`B`. The condition `1 ≤ B` accounts for words of length strictly below `k`. -/
theorem norm_diagonalWords_action_le
    (hact : ∀ j x, M j (T x) = T (u j * x)) (hM : ∀ j, ‖M j‖ ≤ B) (hB : 1 ≤ B)
    (hw : w ∈ diagonalWords u k) (D : τ → ℂ) :
    ‖T (w * D)‖ ≤ B ^ k * ‖T D‖ := by
  induction k generalizing w with
  | zero =>
    rw [diagonalWords, mem_singleton] at hw
    rw [hw, one_mul, pow_zero, one_mul]
  | succ k ih =>
    rw [diagonalWords] at hw
    rcases mem_union.mp hw with hw | hw
    · exact (ih hw).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hB (Nat.le_succ k)) (norm_nonneg _))
    obtain ⟨⟨v, j⟩, hp, rfl⟩ := mem_image.mp hw
    change ‖T (v * u j * D)‖ ≤ _
    rw [mul_comm v, mul_assoc, ← hact, pow_succ', mul_assoc]
    exact ((M j).le_opNorm _).trans (mul_le_mul (hM j) (ih (mem_product.mp hp).1)
      (norm_nonneg _) (zero_le_one.trans hB))

/-- A row pulled back through `T` can be evaluated after any diagonal word
at a cost bounded using the ambient operator norms. -/
theorem norm_diagonalWords_dotProduct_le
    (hact : ∀ j x, M j (T x) = T (u j * x)) (hM : ∀ j, ‖M j‖ ≤ B) (hB : 1 ≤ B)
    (f : V →L[ℂ] ℂ) (a : τ → ℂ) (ha : ∀ z, f (T z) = a ⬝ᵥ z)
    (hw : w ∈ diagonalWords u k) (D : τ → ℂ) :
    ‖(a * w) ⬝ᵥ D‖ ≤ B ^ k * ‖f‖ * ‖T D‖ := by
  have he : (a * w) ⬝ᵥ D = a ⬝ᵥ (w * D) := by simp only [dotProduct, Pi.mul_apply, mul_assoc]
  rw [he, ← ha, mul_comm (B ^ k), mul_assoc]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_diagonalWords_action_le T M u hact hM hB hw D) (norm_nonneg _))

/-- A common affine translation cancels in differences of displacements.
The four-point error on the transported sample bounds the error in every
row from the diagonal word orbit. -/
theorem norm_diagonalWords_sub_sub_le {Y : Type*}
    (hact : ∀ j x, M j (T x) = T (u j * x)) (hM : ∀ j, ‖M j‖ ≤ B) (hB : 1 ≤ B)
    (f : V →L[ℂ] ℂ) (a : τ → ℂ) (ha : ∀ z, f (T z) = a ⬝ᵥ z)
    (hw : w ∈ diagonalWords u k) (Z : Y → τ → ℂ) (v : Y → V) (c : V)
    (hv : ∀ x, v x = T (Z x) + c) (x s y t : Y) :
    let g := fun p => (a * w) ⬝ᵥ Z p
    ‖(g x - g s) - (g y - g t)‖ ≤ B ^ k * ‖f‖ * ‖(v x - v s) - (v y - v t)‖ := by
  simpa only [hv, add_sub_add_right_eq_sub, map_sub, dotProduct_sub] using
    norm_diagonalWords_dotProduct_le T M u hact hM hB f a ha hw ((Z x - Z s) - (Z y - Z t))

end Finset
