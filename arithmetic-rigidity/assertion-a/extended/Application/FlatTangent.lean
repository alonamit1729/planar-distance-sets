module

public import Application.ChainCut
import Reusable.Algebra.FlatPullback

/-! # First and second derivatives along a line on an algebraic surface -/

public section
namespace PriceEntropy.Wall
open MvPolynomial

/-- The derivative of the height parametrization contracts the gradient
of the defining polynomial with the line direction. -/
theorem cut_derivative (G : MvPolynomial (Fin 3) ℝ) (l : ℂ × ℂ) :
    Polynomial.derivative (cut l G) =
      ∑ i, cut l (pderiv i G) * Polynomial.C (dir l i) := by
  unfold cut
  rw [derivative_aeval_eq_sum]
  simp

/-- The direction of a line on a surface is tangent at every point. -/
theorem tangent (G : MvPolynomial (Fin 3) ℝ) (l : ℂ × ℂ) (t : ℝ) (h : cut l G = 0) :
    ∑ i, eval (coord (pt l t)) (pderiv i G) * dir l i = 0 := by
  have d := cut_derivative G l
  rw [h, map_zero] at d
  have e := congrArg (Polynomial.eval t) d.symm
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, cut_eval,
    Polynomial.eval_zero] using e

/-- The second directional derivative vanishes along each such line. -/
theorem tangent_sq (G : MvPolynomial (Fin 3) ℝ) (l : ℂ × ℂ) (t : ℝ) (h : cut l G = 0) :
    (∑ i, (∑ j, eval (coord (pt l t)) (pderiv j (pderiv i G)) * dir l j) * dir l i) = 0 := by
  have d := cut_derivative G l
  rw [h, map_zero] at d
  have e := congrArg (Polynomial.eval t) (congrArg Polynomial.derivative d.symm)
  simpa only [map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero,
    add_zero, cut_derivative, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, cut_eval, map_zero, Polynomial.eval_zero] using e

end PriceEntropy.Wall
