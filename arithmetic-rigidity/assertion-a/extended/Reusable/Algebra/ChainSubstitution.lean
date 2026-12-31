module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Univariate degree after affine substitution -/

public section
namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Substituting univariate polynomials of degree at most one for all the variables
does not increase total degree. The coefficient ring is allowed to change. -/
theorem natDegree_eval₂Hom_le_totalDegree (p : MvPolynomial σ R) (f : R →+* S)
    (g : σ → Polynomial S) (hg : ∀ i, (g i).natDegree ≤ 1) :
    (eval₂Hom (Polynomial.C.comp f) g p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [← support_sum_monomial_coeff p, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [eval₂Hom_monomial, RingHom.comp_apply]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add, Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hm)
  exact Polynomial.natDegree_pow_le.trans
    ((Nat.mul_le_mul_left (m i) (hg i)).trans_eq (mul_one _))

end MvPolynomial

