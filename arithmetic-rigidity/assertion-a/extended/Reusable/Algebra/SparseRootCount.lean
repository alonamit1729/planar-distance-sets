module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Zeros of a linear combination of distinct monomials

The index set need not be an interval of exponents. No linear order on
the integral domain and no infinitude assumption are necessary.
-/

public section
namespace Polynomial

/-- A finite set of common evaluation points where a nontrivial sum of
distinct powers vanishes has cardinality at most the exponent bound. -/
theorem card_le_of_sum_mul_pow_eq_zero {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (a : ι → R) (e : ι → ℕ) {d : ℕ}
    (he : Set.InjOn e s) (hd : ∀ i ∈ s, e i ≤ d) (ha : ∃ i ∈ s, a i ≠ 0)
    (T : Finset R) (hT : ∀ t ∈ T, ∑ i ∈ s, a i * t ^ e i = 0) :
    T.card ≤ d := by
  let p : R[X] := ∑ i ∈ s, monomial (e i) (a i)
  obtain ⟨i, hi, hai⟩ := ha
  have hc : p.coeff (e i) = a i := by
    unfold p
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i hi]
    · simp [coeff_monomial]
    · intro j hj hji
      have hne : e j ≠ e i := fun h => hji (he hj hi h)
      simp [coeff_monomial, hne]
  have hp : p ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hc
    exact hai hc.symm
  have hdeg : p.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le s _ fun j hj => (natDegree_monomial_le _).trans (hd j hj)
  refine (card_le_degree_of_subset_roots (p := p) ?_).trans hdeg
  intro t ht
  rw [mem_roots hp, IsRoot.def]
  simpa only [p, eval_finsetSum, eval_monomial] using hT t ht

end Polynomial
