module
public import Application.TwoPivotData
public import Application.FlatTangent
public import Reusable.Algebra.SurfaceJet
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Centered affine functions in the two tangent directions -/

public section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface Finset

private noncomputable def centered (p : ℂ × ℝ) (u : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  ∑ i, C (u i) * (X i + C (-(coord p i)))

private theorem centered_deg (p : ℂ × ℝ) (u : Fin 3 → ℝ) :
    (centered p u).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; exact Nat.zero_le _))

private theorem centered_eval (p : ℂ × ℝ) (u : Fin 3 → ℝ) :
    eval (coord p) (centered p u) = 0 := by
  simp [centered]

private theorem centered_deriv (p : ℂ × ℝ) (u : Fin 3 → ℝ) (a : Fin 3) :
    pderiv a (centered p u) = C (u a) := by
  simp [centered, pderiv_X, Pi.single_apply]

private theorem centered_along (p : ℂ × ℝ) (u v : Fin 3 → ℝ) :
    along v (centered p u) = C (u ⬝ᵥ v) := by
  simp only [along, centered_deriv, dotProduct, map_sum, map_mul, mul_comm]

private theorem centered_cut {p : ℂ × ℝ} {l : ℂ × ℂ} {u : Fin 3 → ℝ}
    (hp : pt l p.2 = p) (hu : u ⬝ᵥ dir l = 0) : cut l (centered p u) = 0 := by
  have h : Polynomial.derivative (cut l (centered p u)) = 0 := by
    rw [cut_derivative]
    simp only [centered_deriv, cut, aeval_C, Polynomial.algebraMap_apply, ← map_mul, ← map_sum]
    change Polynomial.C (u ⬝ᵥ dir l) = 0
    rw [hu, map_zero]
  have h' := Polynomial.eq_C_of_derivative_eq_zero h
  have h'' := cut_eval l (centered p u) p.2
  rw [h', Polynomial.eval_C, hp, centered_eval] at h''
  rw [h', h'', map_zero]

private theorem along_tangent {G : MvPolynomial (Fin 3) ℝ} {p : ℂ × ℝ} {l : ℂ × ℂ}
    (hp : pt l p.2 = p) (hl : cut l G = 0) :
    eval (coord p) (along (dir l) G) = 0 := by
  have ht := tangent G l p.2 hl
  rw [hp] at ht
  simpa only [along, map_sum, map_mul, eval_C, mul_comm] using ht

private theorem centered_first {G : MvPolynomial (Fin 3) ℝ} {p : ℂ × ℝ} {l : ℂ × ℂ}
    (hp : pt l p.2 = p) (hl : cut l G = 0) (a : Fin 3) (u : Fin 3 → ℝ) :
    eval (coord p) (jet G a [dir l] (centered p u)) =
      (eval (coord p) (pderiv a G)) ^ 2 * (u ⬝ᵥ dir l) := by
  simp only [jet_cons, jet_nil, step, List.length_nil, Nat.cast_zero, mul_zero, zero_mul,
    sub_zero, tang, centered_along, map_mul, map_sub, along_tangent hp hl,
    eval_C, pow_two, mul_assoc]

end PriceEntropy.Wall
