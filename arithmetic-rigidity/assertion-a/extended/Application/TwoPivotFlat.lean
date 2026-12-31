module
public import Application.TwoPivotData
public import Application.WallPlane
import all Application.FlatAt
import all Application.WallPlane
import Reusable.LinearAlgebra.FlatPlane
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Two intersecting lines with zero mixed derivative

Both directions are isotropic. If their mixed pairing is zero, the
normalized midpoint is also isotropic, so the three-direction argument
applies to the Hessian without a third line on the surface.
-/

public section
namespace PriceEntropy.Wall
open MvPolynomial Finset

private theorem pair_bilin (G : MvPolynomial (Fin 3) ℝ) (p : ℂ × ℝ) (l k : ℂ × ℂ) :
    (hess G p).toBilin' (dir l) (dir k) = mixed G p l k := by
  rw [Matrix.toBilin'_apply', dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec, hess, Matrix.of_apply, sum_mul, mixed]

/-- The two derivative directions in the mixed Hessian may be interchanged. -/
theorem mixed_comm (G : MvPolynomial (Fin 3) ℝ) (p : ℂ × ℝ) (l k : ℂ × ℂ) :
    mixed G p l k = mixed G p k l := by
  rw [← pair_bilin, ← pair_bilin]
  exact (LinearMap.BilinForm.isSymm_iff.mp
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr (hess_symm G p))).eq _ _

private theorem pair_wronskian {G : MvPolynomial (Fin 3) ℝ} {p : ℂ × ℝ}
    {l k : ℂ × ℂ} {a : Fin 3} (hne : l ≠ k) (hp : pt l p.2 = p) (hp' : pt k p.2 = p)
    (hl : cut l G = 0) (hk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (hm : mixed G p l k = 0) (b : Fin 3) :
    (Polynomial.wronskian (cut l (pderiv a G)) (cut l (pderiv b G))).eval p.2 = 0 := by
  let N (i : Fin 3) := eval (coord p) (pderiv i G)
  let g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ N
  let e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1
  have ge (i : Fin 3) : g (e i) = N i := by
    change N ⬝ᵥ Pi.single i 1 = N i
    rw [dotProduct_single, mul_one]
  have gn : g ≠ 0 := by
    intro hz
    exact ha ((ge a).symm.trans (by rw [hz]; rfl))
  have gl : g (dir l) = 0 := by
    have hz := tangent G l p.2 hl
    rw [hp] at hz
    exact hz
  have gk : g (dir k) = 0 := by
    have hz := tangent G k p.2 hk
    rw [hp'] at hz
    exact hz
  let u := (2 : ℝ)⁻¹ • (dir l + dir k)
  have hd := dir_ne (hp.trans hp'.symm) hne
  have hu : (2 : ℝ) • u = dir l + dir k := smul_inv_smul₀ two_ne_zero _
  have hlu : dir l ≠ u := by
    intro he
    rw [← he, two_smul] at hu
    exact hd (add_left_cancel hu)
  have hku : dir k ≠ u := by
    intro he
    rw [← he, two_smul] at hu
    exact hd (add_right_cancel hu.symm)
  let h : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  have h1 : h (dir l) = 1 := rfl
  have h2 : h (dir k) = 1 := rfl
  have h3 : h u = 1 := by
    unfold u
    rw [map_smul, map_add, h1, h2, smul_eq_mul, one_add_one_eq_two,
      inv_mul_cancel₀ two_ne_zero]
  have gu : g u = 0 := by simp [u, gl, gk]
  have hB := Matrix.isSymm_toBilin'_iff_isSymm.mpr (hess_symm G p)
  have hy : g (N a • e b - N b • e a) = 0 := by
    rw [map_sub, map_smul, map_smul, ge, ge, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have hsq1 := hess_sq G l hp hl
  have hsq2 := hess_sq G k hp' hk
  have hsq3 : (hess G p).toBilin' u u = 0 := by
    have hkl : (hess G p).toBilin' (dir k) (dir l) = 0 := by
      rw [pair_bilin, mixed_comm, hm]
    have hlk := (pair_bilin G p l k).trans hm
    simp [u, hsq1, hsq2, hlk, hkl]
  have hv := (LinearMap.BilinForm.isSymm_iff.mp hB).vanishes_on_plane_of_three
    (by simp) gn h hd hlu hku h1 h2 h3 gl gk gu hsq1 hsq2 hsq3 _ _ hy gl
  rw [Matrix.toBilin'_apply', sub_dotProduct, smul_dotProduct, smul_dotProduct] at hv
  simp only [e, single_dotProduct, one_mul, smul_eq_mul] at hv
  rw [Polynomial.wronskian, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    hess_mul G l hp, hess_mul G l hp, cut_eval, cut_eval, hp,
    mul_comm _ (eval (coord p) (pderiv b G))]
  exact hv

private theorem pair_normal {G : MvPolynomial (Fin 3) ℝ} {p : ℂ × ℝ}
    {w : ℂ × ℂ → Fin 3 → ℝ} {l : ℂ × ℂ} {a : Fin 3}
    (hp : pt l p.2 = p) (hl : cut l G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (hw : ∀ b, eval (coord p) (pderiv b G) = w l b * eval (coord p) (pderiv a G)) :
    Valid w l ∧ label w l = (normal (w l), normal (w l) p) := by
  have ht := tangent G l p.2 hl
  rw [hp] at ht
  have hz : ∑ b, w l b * dir l b = 0 := by
    apply mul_right_cancel₀ ha
    rw [zero_mul, ← ht, sum_mul]
    apply sum_congr rfl
    intro b _
    rw [hw b, mul_right_comm]
  constructor
  · refine ⟨normal_ne (i := a) ?_, normal_const _ l hz⟩
    intro h
    apply ha
    rw [hw a, h, zero_mul]
  · refine Prod.ext rfl ?_
    change normal (w l) (l.1,0) = normal (w l) p
    rw [← normal_const _ l hz p.2, hp]

end PriceEntropy.Wall
