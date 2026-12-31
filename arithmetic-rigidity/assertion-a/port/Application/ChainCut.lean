module

public import Application.WallData
import Mathlib.Tactic.FinCases

/-! # Evaluation on a nonhorizontal affine line -/

public section
namespace PriceEntropy.Wall

open MvPolynomial

/-- Restricting to the line then substituting a height agrees with evaluating
at the spatial point at that height. -/
theorem cut_eval (l : ℂ × ℂ) (G : MvPolynomial (Fin 3) ℝ) (t : ℝ) :
    (cut l G).eval t = eval (coord (pt l t)) G := by
  unfold cut
  have h : (fun i => Polynomial.eval t (Polynomial.C (coord (l.1, 0) i) +
      Polynomial.X * Polynomial.C (dir l i))) = coord (pt l t) := by
    funext i
    fin_cases i <;> simp [dir, coord, pt] <;> exact mul_comm _ _
  rw [← h]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, aeval_X, map_mul, eval_X]

end PriceEntropy.Wall

