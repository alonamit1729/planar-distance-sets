module

public import Reusable.Algebra.ProductExpectation
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Basic.Complex.BigOperators

/-!
# Characteristic functions of finite sums of independent variables

Assignments range over a Cartesian product of finite types, each with
uniform weight. Families may have repeated images. The factor c allows
different frequency conventions.
-/

public section
open Finset
open scoped BigOperators

namespace Complex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The characteristic function of a sum of independent finite variables
is the product of their characteristic functions. -/
theorem expect_exp_sum_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (x : ∀ i, α i → E)
    (ξ : E →ₗ[ℝ] ℝ) (c : ℝ) :
    (𝔼 a : ∀ i, α i, exp (↑(c * ξ (∑ i, x i (a i))) * I)) =
      ∏ i, 𝔼 t, exp (↑(c * ξ (x i t)) * I) := by
  rw [Fintype.prod_expect]
  apply expect_congr rfl
  intro a _
  rw [map_sum,mul_sum,Complex.ofReal_sum,sum_mul,exp_sum]

/-- Cancellation in any one component bounds the entire characteristic
function. No nonemptiness assumption is needed. -/
theorem norm_expect_exp_sum_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (x : ∀ i, α i → E)
    (ξ : E →ₗ[ℝ] ℝ) (c : ℝ) (j : ι) :
    ‖𝔼 a : ∀ i, α i, exp (↑(c * ξ (∑ i, x i (a i))) * I)‖ ≤
      ‖𝔼 t, exp (↑(c * ξ (x j t)) * I)‖ := by
  rw [expect_exp_sum_pi x ξ c,Complex.norm_prod,←prod_erase_mul _ _ (mem_univ j)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Fintype.expect_eq_sum_div_card, Complex.norm_div, Complex.norm_natCast]
  cases isEmpty_or_nonempty (α i) with
  | inl h => simp
  | inr h =>
    rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), one_mul]
    apply (norm_sum_le _ _).trans
    simp only [norm_exp_ofReal_mul_I, sum_const, card_univ, nsmul_eq_mul, mul_one, le_refl]

/-- The characteristic function of p independent copies, including p = 0. -/
theorem expect_exp_sum_fin {α : Type*} [Fintype α] (x : α → E)
    (ξ : E →ₗ[ℝ] ℝ) (c : ℝ) (p : ℕ) :
    (𝔼 a : Fin p → α, exp (↑(c * ξ (∑ l, x (a l))) * I)) =
      (𝔼 t, exp (↑(c * ξ (x t)) * I)) ^ p := by
  rw [expect_exp_sum_pi (α := fun _ : Fin p => α) (fun _ => x),prod_const,
    card_univ,Fintype.card_fin]

/-- Independent copies at each level amplify cancellation in any one
source coordinate at any one level. Each level may apply a different
linear transformation. The number p of copies may vanish. -/
theorem norm_expect_exp_sum_copies_le_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {α : ι → Type*} [∀ i, Fintype (α i)] (x : ∀ i, α i → E)
    (D : κ → E →ₗ[ℝ] E) (ξ : E →ₗ[ℝ] ℝ) (c : ℝ) (p : ℕ) (j : κ) (i : ι) :
    ‖𝔼 a : κ → Fin p → ∀ i, α i, exp (↑(c * ξ (∑ k, D k (∑ l, ∑ s, x s (a k l s)))) * I)‖ ≤
      ‖𝔼 t, exp (↑(c * ξ (D j (x i t))) * I)‖ ^ p := by
  let y (a : ∀ i, α i) := ∑ i, x i (a i)
  let z (k : κ) (a : Fin p → ∀ i, α i) := D k (∑ l, y (a l))
  apply (norm_expect_exp_sum_pi_le (α := fun _ => Fin p → ∀ i, α i) z ξ c j).trans
  change ‖𝔼 a : Fin p → ∀ i, α i, exp (↑(c * (ξ.comp (D j)) (∑ l, y (a l))) * I)‖ ≤ _
  rw [expect_exp_sum_fin y (ξ.comp (D j)) c p,Complex.norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_expect_exp_sum_pi_le x (ξ.comp (D j)) c i) p

end Complex

