module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative

/-! # The chain rule for a polynomial path -/

public section
namespace MvPolynomial

/-- Evaluate a polynomial along a polynomial path and differentiate by contracting
the partial derivatives with the velocity of the path. -/
theorem derivative_aeval_eq_sum {σ R : Type*} [Fintype σ] [CommRing R]
    (u : σ → Polynomial R) (f : MvPolynomial σ R) :
    Polynomial.derivative (aeval u f) =
      ∑ i, aeval u (pderiv i f) * Polynomial.derivative (u i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, Polynomial.derivative_mul, hp,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    simp [pderiv_X, Pi.single_apply, mul_right_comm, mul_ite, ite_mul]

end MvPolynomial
