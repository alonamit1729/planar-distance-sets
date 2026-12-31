module
public import Application.FlatTangent
public import Reusable.Algebra.SurfaceJet
import Mathlib.Tactic.Ring

/-! # Restriction of a tangential jet step to a contained line -/

public section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface
local notation "A" => MvPolynomial (Fin 3) ℝ

private theorem cut_along (l : ℂ × ℂ) (P : A) :
    cut l (along (dir l) P) = Polynomial.derivative (cut l P) := by
  rw [cut_derivative, along, cut, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, aeval_C, mul_comm]
  rfl

/-- Along a contained line the cleared jet step is a univariate derivative
with a correction for the denominator of the previous jet. -/
theorem cut_step (G : A) (a : Fin 3) (l : ℂ × ℂ) (gl : cut l G = 0) (n : ℕ) (P : A) :
    cut l (step G a (dir l) n P) =
      (cut l (pderiv a G)) ^ 2 * Polynomial.derivative (cut l P) -
        2 * (n : Polynomial ℝ) * cut l (pderiv a G) *
          Polynomial.derivative (cut l (pderiv a G)) * cut l P := by
  have hm (f g : A) : cut l (f * g) = cut l f * cut l g := map_mul (aeval _) _ _
  have hs (f g : A) : cut l (f - g) = cut l f - cut l g := map_sub (aeval _) _ _
  have hn (m : ℕ) : cut l m = (m : Polynomial ℝ) := map_natCast (aeval _) m
  have ht : cut l 2 = 2 := by simpa using hn 2
  simp only [step, tang, hm, hs, cut_along, ht, hn, gl, map_zero]
  ring

end PriceEntropy.Wall
