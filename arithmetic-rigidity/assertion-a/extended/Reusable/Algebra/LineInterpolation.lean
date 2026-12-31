module
public import Reusable.Algebra.LineInterpolationDimension
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Reusable.Algebra.ChainSubstitution
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Simultaneous polynomial vanishing on a family of affine lines

A degree bound `d` allows at most `d + 1` linear conditions per line.
Impose these on the coefficients of each restriction. This works over
finite fields as well, where vanishing as a function need not imply
polynomial vanishing.
-/

public section
namespace MvPolynomial

/-- If the dimension of the space of polynomials of total degree at most
`d` exceeds `d + 1` times the number of lines, there is a nonzero polynomial
in that space restricting identically to zero on all the lines. Repeated
lines and constant parametrizations are allowed. -/
theorem exists_ne_zero_aeval_eq_zero_of_card_mul_lt_choose
    {σ ι K : Type*} [Fintype σ] [Fintype ι] [Field K]
    (a : ι → σ → Polynomial K) (ha : ∀ i j, (a i j).natDegree ≤ 1) {d : ℕ}
    (h : Fintype.card ι * (d + 1) < (Fintype.card σ + d).choose d) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ p.totalDegree ≤ d ∧ ∀ i, aeval (a i) p = 0 := by
  let S := restrictTotalDegree σ K d
  let T : S →ₗ[K] (ι × Fin (d + 1) → K) := LinearMap.pi fun j =>
    (Polynomial.lcoeff K j.2).comp ((aeval (a j.1)).toLinearMap.comp S.subtype)
  have hn : ¬Function.Injective T := by
    intro hi
    have hdim := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hdim
    exact h.not_ge ((finrank_restrictTotalDegree σ K d).symm.trans_le hdim)
  obtain ⟨p, hp, hp0⟩ : ∃ p : S, p ≠ 0 ∧ T p = 0 := by
    by_contra! he
    apply hn
    intro x y hxy
    exact sub_eq_zero.mp (by_contra fun hne => he _ hne (by rw [map_sub, hxy, sub_self]))
  have hd := (mem_restrictTotalDegree σ d p.val).mp p.property
  refine ⟨p.val, fun he => hp (Subtype.ext he), hd, fun i => ?_⟩
  have hr : (aeval (a i) p.val).natDegree ≤ d :=
    (natDegree_eval₂Hom_le_totalDegree p.val (RingHom.id K) (a i) (ha i)).trans hd
  refine (Polynomial.ext_iff_natDegree_le hr (by simp)).mpr fun k hk => ?_
  rw [Polynomial.coeff_zero]
  exact congrFun hp0 (i, ⟨k, Nat.lt_succ_of_le hk⟩)

end MvPolynomial
