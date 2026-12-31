module

public import Application.FlatTangent
import Reusable.LinearAlgebra.FlatPlane
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Flat incidences on the zero set

At a regular point, three lines through it on the surface determine three
distinct isotropic directions for the Hessian on the tangent plane.
Testing on the coordinate syzygies of the gradient yields the Wronskians.
-/

public section
namespace PriceEntropy.Wall
open MvPolynomial

private theorem dir_ne {l m : ℂ × ℂ} {t : ℝ} (he : pt l t = pt m t) (hn : l ≠ m) :
    dir l ≠ dir m := by
  intro h
  have h₂ : l.2 = m.2 := Complex.ext (congrFun h 0) (congrFun h 1)
  have h₁ : l.1 + t * l.2 = m.1 + t * m.2 := congrArg Prod.fst he
  rw [h₂] at h₁
  exact hn (Prod.ext (add_right_cancel h₁) h₂)

private noncomputable def hess (G : MvPolynomial (Fin 3) ℝ) (p : ℂ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => eval (coord p) (pderiv j (pderiv i G))

private theorem hess_symm (G : MvPolynomial (Fin 3) ℝ) (p : ℂ × ℝ) :
    (hess G p).IsSymm := by
  ext i j
  exact congrArg (eval (coord p)) (pderiv_comm i j G)

private theorem hess_mul (G : MvPolynomial (Fin 3) ℝ) (l : ℂ × ℂ)
    {p : ℂ × ℝ} (hp : pt l p.2 = p) (i : Fin 3) :
    (Polynomial.derivative (cut l (pderiv i G))).eval p.2 =
      (hess G p).mulVec (dir l) i := by
  rw [cut_derivative, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, cut_eval, Polynomial.eval_C, hp]
  rfl

private theorem hess_sq (G : MvPolynomial (Fin 3) ℝ) (l : ℂ × ℂ)
    {p : ℂ × ℝ} (hp : pt l p.2 = p) (hl : cut l G = 0) :
    (hess G p).toBilin' (dir l) (dir l) = 0 := by
  rw [Matrix.toBilin'_apply', dotProduct_comm]
  have hz := tangent_sq G l p.2 hl
  rw [hp] at hz
  exact hz

/-- At a common regular point of at least three distinct lines lying on a
surface, all Wronskians against a nonzero component of the gradient vanish
on each of these lines at that height. -/
theorem flat_at (G : MvPolynomial (Fin 3) ℝ) (p : ℂ × ℝ) (J : Finset (ℂ × ℂ))
    (hj : 3 ≤ J.card) (hp : ∀ l ∈ J, pt l p.2 = p) (hg : ∀ l ∈ J, cut l G = 0)
    (a : Fin 3) (ha : eval (coord p) (pderiv a G) ≠ 0) (l : ℂ × ℂ) (hl : l ∈ J)
    (b : Fin 3) :
    (Polynomial.wronskian (cut l (pderiv a G)) (cut l (pderiv b G))).eval p.2 = 0 := by
  classical
  have hcard : 1 < (J.erase l).card := by rw [Finset.card_erase_of_mem hl]; omega
  obtain ⟨m, hm, n, hn, hmn⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hml, hm⟩ := Finset.mem_erase.mp hm
  obtain ⟨hnl, hn⟩ := Finset.mem_erase.mp hn
  let N (i : Fin 3) := eval (coord p) (pderiv i G)
  let g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ N
  let e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1
  have ge (i : Fin 3) : g (e i) = N i := by
    change N ⬝ᵥ Pi.single i 1 = N i
    rw [dotProduct_single, mul_one]
  have gn : g ≠ 0 := by
    intro hz
    exact ha ((ge a).symm.trans (by rw [hz]; rfl))
  have gt (k : ℂ × ℂ) (hk : k ∈ J) : g (dir k) = 0 := by
    have hz := tangent G k p.2 (hg k hk)
    rw [hp k hk] at hz
    exact hz
  let h : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  have hB := Matrix.isSymm_toBilin'_iff_isSymm.mpr (hess_symm G p)
  have hy : g (N a • e b - N b • e a) = 0 := by
    rw [map_sub, map_smul, map_smul, ge, ge, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have hv := (LinearMap.BilinForm.isSymm_iff.mp hB).vanishes_on_plane_of_three
    (by simp) gn h
    (dir_ne ((hp l hl).trans (hp m hm).symm) hml.symm)
    (dir_ne ((hp l hl).trans (hp n hn).symm) hnl.symm)
    (dir_ne ((hp m hm).trans (hp n hn).symm) hmn)
    rfl rfl rfl (gt l hl) (gt m hm) (gt n hn)
    (hess_sq G l (hp l hl) (hg l hl))
    (hess_sq G m (hp m hm) (hg m hm))
    (hess_sq G n (hp n hn) (hg n hn))
    _ _ hy (gt l hl)
  rw [Matrix.toBilin'_apply', sub_dotProduct, smul_dotProduct, smul_dotProduct] at hv
  simp only [e, single_dotProduct, one_mul, smul_eq_mul] at hv
  rw [Polynomial.wronskian, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    hess_mul G l (hp l hl), hess_mul G l (hp l hl), cut_eval, cut_eval, hp l hl,
    mul_comm _ (eval (coord p) (pderiv b G))]
  exact hv

end PriceEntropy.Wall
