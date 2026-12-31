module

public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Factoring a finite expectation over independent coordinates
-/

public section
open scoped BigOperators

namespace Fintype

/-- Average a product over all assignments to finite coordinates.
This works even when one of the coordinate types is empty, using
the zero convention for the average on the empty set. -/
theorem prod_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {K : Type*} [Semifield K] [CharZero K]
    (f : ∀ i, α i → K) :
    ∏ i, 𝔼 a, f i a = 𝔼 a : ∀ i, α i, ∏ i, f i (a i) := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

end Fintype

