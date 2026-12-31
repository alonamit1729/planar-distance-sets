module
public import Reusable.Topology.OddBisection
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Algebra.Monoid

/-! # Finite polynomial bisection with prescribed monomials -/

public section
namespace Real
open MvPolynomial Finset

/-- Given more distinct monomials than point families, a nonzero
combination simultaneously bisects each finite family under the odd-map
zero principle. The sample index need not inject into the point coordinates. -/
theorem exists_bisect_monomials
    {I J X σ : Type} [Fintype I] [Fintype J] (hn : Fintype.card J < Fintype.card I)
    (e : I → σ →₀ ℕ) (he : Function.Injective e) {d : ℕ}
    (hd : ∀ i, (e i).sum (fun _ => id) ≤ d)
    (P : J → Finset X) (z : X → σ → ℝ) :
    ∃ F : MvPolynomial σ ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧ ∀ j,
      2 * ((P j).filter fun p => 0 < eval (z p) F).card ≤ (P j).card ∧
      2 * ((P j).filter fun p => eval (z p) F < 0).card ≤ (P j).card := by
  classical
  let F (x : I → ℝ) : MvPolynomial σ ℝ := ∑ i, monomial (e i) (x i)
  let f (p : X) (x : I → ℝ) := eval (z p) (F x)
  have hc (p : X) : Continuous (f p) := by
    unfold f F
    simp only [map_sum, eval_monomial]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have ho (p : X) (x : I → ℝ) : f p (-x) = - f p x := by
    simp [f, F, sum_neg_distrib]
  obtain ⟨x, hx, hy⟩ := exists_bisect_odd hn P f hc ho
  refine ⟨F x, ?_, ?_, hy⟩
  · intro hz
    apply hx
    funext i
    have hcoeff : (F x).coeff (e i) = x i := by
      simp [F, coeff_monomial, he.eq_iff]
    simp [hz] at hcoeff
    exact hcoeff.symm
  · exact totalDegree_finsetSum_le fun i _ => (totalDegree_monomial_le _ _).trans (hd i)

end Real
