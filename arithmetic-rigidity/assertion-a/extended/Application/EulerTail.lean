module

public import Application.EulerSum
import Mathlib.Tactic.Linarith

/-!
# The two local error bounds in Price (28.11)

The coefficient of the first-order term changes at a tested prime.
Designating one prime in the support contributes only a quadratic term.
-/

public section

open Real IsDedekindDomain
open scoped nonZeroDivisors

namespace PriceEntropy.PrimePairs

private theorem exp_cost_le {c : ℝ} (hc : 0 ≤ c) (ht : c ≤ 1/20) :
    exp (10*c) ≤ 1 + 20*c := by
  rw [← neg_neg (10*c), exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h : 1 ≤ (1 + 20*c) * (-(10*c) + 1) := by
    nlinarith only [mul_le_mul_of_nonneg_right ht hc]
  exact h.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith only [hc]))

private theorem geometric_estimates {r c a α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hr₀ : 0 ≤ r) (hr : r ≤ 1/2) (hc : 0 ≤ c) (ht : c ≤ 1/20) (he : c = 0 ∨ c = r)
    (ha : a = α * exp (10*c) ∨ (c = 0 ∧ a = 1)) :
    a * r / (1-r) ≤ r - (1-α)*c + 100*r^2 ∧ c * a * r / (1-r) ≤ 100*c^2 := by
  have hb : a * r ≤ r - (1-α)*c + 20*r^2 ∧ a ≤ 2 := by
    rcases ha with rfl | ⟨rfl, rfl⟩
    · have h : α * exp (10*c) ≤ α + 20*c := by
        apply (mul_le_mul_of_nonneg_left (exp_cost_le hc ht) hα).trans
        linarith only [mul_le_mul_of_nonneg_right hα' hc]
      refine ⟨?_, by linarith only [h, hα', ht]⟩
      rcases he with e | e
      · rw [e, mul_zero, exp_zero, mul_one]
        linarith only [mul_le_mul_of_nonneg_right hα' hr₀, sq_nonneg r]
      · rw [e] at h ⊢
        linarith only [mul_le_mul_of_nonneg_right h hr₀]
    · constructor <;> linarith only [sq_nonneg r]
  have hd : 0 < 1-r := by linarith only [hr]
  constructor
  · have h : a*r/(1-r) ≤ a*r + 4*r^2 := by
      rw [div_le_iff₀ hd]
      linarith only [mul_le_mul_of_nonneg_right hb.2 (sq_nonneg r),
        mul_le_mul_of_nonneg_right hr (sq_nonneg r)]
    linarith only [h, hb.1, sq_nonneg r]
  · rw [div_le_iff₀ hd]
    rcases he with rfl | rfl
    · simp
    · linarith only [mul_le_mul_of_nonneg_right hb.2 (sq_nonneg c),
        mul_le_mul_of_nonneg_right ht (sq_nonneg c), sq_nonneg c]

variable {R ι κ : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ}

/-- The geometric tail retains the first-order saving on the tested primes.
The cost of designating one of them is bounded by its squared reciprocal
times an absolute constant. -/
theorem tail_bounds (P : PrimePairs I T ι) (v : κ → HeightOneSpectrum R)
    {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (j : (ι × Bool) ⊕ κ)
    (hr : P.reciprocal v j ≤ 1/2) (ht : P.pairCost j ≤ 1/20)
    (he : P.pairCost j = 0 ∨ P.pairCost j = P.reciprocal v j) :
    P.geom v α j ≤ P.reciprocal v j - (1-α)*P.pairCost j + 100*(P.reciprocal v j)^2 ∧
    P.pairCost j * P.pairFactor α j * P.reciprocal v j / (1-P.reciprocal v j) ≤
      100*(P.pairCost j)^2 := by
  refine geometric_estimates hα hα' (div_nonneg zero_le_one (Nat.cast_nonneg _))
    hr (P.pairCost_nonneg j) ht he ?_
  cases j
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, rfl⟩

end PriceEntropy.PrimePairs
