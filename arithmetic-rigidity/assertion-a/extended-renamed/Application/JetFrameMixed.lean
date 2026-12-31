module
public import Application.JetFrameLinear
import all Application.JetFrameLinear
import all Reusable.Algebra.JetSymmetry
import Mathlib.Tactic.Ring

/-! # Mixed second jet of a linear form normal to the surface -/

public section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface Finset

private theorem eval_along_along (G : MvPolynomial (Fin 3) ℝ) (p : ℂ × ℝ) (l k : ℂ × ℂ) :
    eval (coord p) (along (dir l) (along (dir k) G)) = mixed G p l k := by
  simp only [along, map_sum, pderiv_C_mul, map_mul, eval_C, mul_sum, mixed]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pderiv_comm]
  ring

private theorem centered_second {G : MvPolynomial (Fin 3) ℝ} {p : ℂ × ℝ} {l k : ℂ × ℂ}
    (hl : pt l p.2 = p) (hk : pt k p.2 = p) (gl : cut l G = 0) (gk : cut k G = 0)
    (a : Fin 3) (u : Fin 3 → ℝ) (hu : u ⬝ᵥ dir k = 0) :
    eval (coord p) (jet G a [dir l, dir k] (centered p u)) =
      -(eval (coord p) (pderiv a G)) ^ 3 * (mixed G p l k) * u a := by
  have h : jet G a [dir k] (centered p u) =
      pderiv a G * (0 - along (dir k) G * C (u a)) := by
    simp only [jet_cons, jet_nil, step, tang, centered_along, hu, map_zero,
      List.length_nil, Nat.cast_zero, zero_mul, mul_zero, sub_zero, centered_deriv]
  have hz : along (dir l) (0 : MvPolynomial (Fin 3) ℝ) = 0 := by simp [along]
  rw [jet_cons, h, step, tang, along_mul, along_sub', along_mul]
  simp only [map_mul, map_sub, map_add, along_tangent hl gl, along_tangent hk gk,
    eval_along_along, eval_C, hz, map_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  ring

end PriceEntropy.Wall
