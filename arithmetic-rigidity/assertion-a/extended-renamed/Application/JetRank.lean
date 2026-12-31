module

public import Application.JetContact
import Application.QuadricBasisRange
import Application.JetFrame
import Application.JetAxisPure
import Reusable.Algebra.JetSymmetryProduct
import Reusable.LinearAlgebra.TriangularKernel
import Mathlib.Tactic.NormNum

/-!
# The selected nine contact equations at a nonflat crossing

In centered affine coordinates with normalized first and mixed jets,
the tests on 1, x, y, x², xy, y², xz, yz and z² form a triangular
system with diagonal 1, 1, 1, 2, 1, 2, 2, 2 and 4.
-/

public section

namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface Module
local notation "A" => MvPolynomial (Fin 3) ℝ
local notation "Q" => Fin 10 → ℝ

private theorem second_axis_zero {G z : A} {p : ℂ × ℝ} {l : ℂ × ℂ}
    (hl : pt l p.2 = p) (gl : cut l G = 0) (cl : cut l z = 0) (a : Fin 3) :
    eval (coord p) (jet G a [dir l, dir l] z) = 0 := by
  have e := cut_eval l (jet G a (List.replicate 2 (dir l)) z) p.2
  rw [hl, cut_jet_replicate _ _ _ gl, cl] at e
  simpa using e.symm

private noncomputable def rows (G : A) (a : Fin 3) (p : ℂ × ℝ) (u v : Fin 3 → ℝ) :
    List ((Fin 10 → ℝ) →ₗ[ℝ] ℝ) :=
  [row G a p [u,u,v,v], row G a p [u,v,v], row G a p [u,u,v],
   row G a p [v,v], row G a p [u,v], row G a p [u,u],
   row G a p [v], row G a p [u], row G a p []]

private theorem jet_pivots {G : A} {a : Fin 3} {p : ℂ × ℝ} {l k : ℂ × ℂ}
    (hne : l ≠ k) (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (gl : cut l G = 0) (gk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (hm : mixed G p l k ≠ 0) :
    LinearMap.HasKernelPivots (rows G a p (dir l) (dir k)) := by
  obtain ⟨x,y,z,hx,hy,hz,x0,y0,z0,xu,xv,yu,yv,zu,zv,zuv,_,_,zl,zk⟩ :=
    exists_jet_frame hne hl hk gl gk ha hm
  have zuu := second_axis_zero hl gl zl a
  have zvv := second_axis_zero hk gk zk a
  obtain ⟨qzz,hzz⟩ := exists_quad_product z z hz hz
  obtain ⟨qyz,hyz⟩ := exists_quad_product y z hy hz
  obtain ⟨qxz,hxz⟩ := exists_quad_product x z hx hz
  obtain ⟨qyy,hyy⟩ := exists_quad_product y y hy hy
  obtain ⟨qxy,hxy⟩ := exists_quad_product x y hx hy
  obtain ⟨qxx,hxx⟩ := exists_quad_product x x hx hx
  obtain ⟨qy,hy'⟩ := exists_quad_of_totalDegree_le y (hy.trans (by decide))
  obtain ⟨qx,hx'⟩ := exists_quad_of_totalDegree_le x (hx.trans (by decide))
  obtain ⟨q1,h1⟩ := exists_quad_of_totalDegree_le 1 (by simp)
  unfold rows
  refine ⟨⟨qzz,?_⟩, ⟨qyz,?_⟩, ⟨qxz,?_⟩, ⟨qyy,?_⟩, ⟨qxy,?_⟩, ⟨qxx,?_⟩,
    ⟨qy,?_⟩, ⟨qx,?_⟩, ⟨q1,?_⟩, True.intro⟩
  all_goals
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, row_apply, hzz, hyz, hxz, hyy, hxy, hxx, hy', hx', h1,
      jet_mul_four, jet_mul_three, jet_mul_two, jet_mul_one, jet_nil,
      map_add, map_mul, x0, y0, z0, xu, xv, yu, yv, zu, zv, zuv, zuu, zvv,
      zero_mul, mul_zero, add_zero, zero_add, mul_one]
    norm_num

/-- The selected nine tests on ambient quadrics have a one-dimensional
common kernel at every nonflat crossing, without a rank assumption. -/
theorem jet_rank {G : A} {a : Fin 3} {p : ℂ × ℝ} {l k : ℂ × ℂ}
    (hne : l ≠ k) (hl : pt l p.2 = p) (hk : pt k p.2 = p)
    (gl : cut l G = 0) (gk : cut k G = 0) (ha : eval (coord p) (pderiv a G) ≠ 0)
    (hm : mixed G p l k ≠ 0) :
    ∃ q : Q, q ≠ 0 ∧ BasicJet G a p l k q ∧
      ∀ r, BasicJet G a p l k r → ∃ c : ℝ, r = c • q := by
  have he (q : Q) : (∀ f ∈ rows G a p (dir l) (dir k), f q = 0) ↔
      BasicJet G a p l k q := by
    simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, BasicJet]
    constructor <;> rintro ⟨a,b,c,d,e,f,g,h,i⟩ <;> exact ⟨i,h,g,f,e,d,c,b,a⟩
  obtain ⟨q,hq,hb,hs⟩ := LinearMap.exists_generator_of_kernel_pivots _
    (by rw [finrank_pi, Fintype.card_fin]; rfl) (jet_pivots hne hl hk gl gk ha hm)
  exact ⟨q,hq,(he q).mp hb,fun r hr => hs r ((he r).mpr hr)⟩

end PriceEntropy.Wall
