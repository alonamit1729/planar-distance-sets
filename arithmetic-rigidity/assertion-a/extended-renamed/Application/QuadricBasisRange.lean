module

public import Application.QuadricBasis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The real quadric basis spans exactly the polynomials of degree at most two -/

public section
namespace PriceEntropy.Wall
open MvPolynomial

/-- Every ambient coefficient vector yields a polynomial of total degree at most two. -/
theorem quad_degree (q : Fin 10 → ℝ) : (quad q).totalDegree ≤ 2 := by
  have hx (i : Fin 3) (a : ℝ) :
      (C a * X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  have hx' (i : Fin 3) (a b : ℝ) :
      (C a + C b * X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) (hx _ _))
  change (quadricValue (fun i => C (q i)) (X 0) (X 1) (X 2)).totalDegree ≤ 2
  unfold quadricValue
  repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hx _ _) (totalDegree_X _).le)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hx' _ _ _) (totalDegree_X _).le)
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hx' _ _ _) (totalDegree_X _).le)
  · simp
  · exact (hx _ _).trans (by decide)
  · exact (totalDegree_mul _ _).trans (by simp)

/-- A nonzero ambient coefficient vector defines a proper zero set.
Test the origin, the six signed axis vectors and the three pair sums. -/
theorem quad_ne (q : Fin 10 → ℝ) (h : q ≠ 0) :
    ∃ x y s : ℝ, quadricValue q x y s ≠ 0 := by
  by_contra! hn
  have h0 := hn 0 0 0
  have hx := hn 1 0 0
  have hx' := hn (-1) 0 0
  have hy := hn 0 1 0
  have hy' := hn 0 (-1) 0
  have hz := hn 0 0 1
  have hz' := hn 0 0 (-1)
  have hxy := hn 1 1 0
  have hxz := hn 1 0 1
  have hyz := hn 0 1 1
  simp [quadricValue] at h0 hx hx' hy hy' hz hz' hxy hxz hyz
  apply h
  funext i
  simp only [Pi.zero_apply]
  fin_cases i <;> linarith!

private theorem monomial_mem_quad (s : Fin 3 →₀ ℕ) (a : ℝ)
    (hs : (s.sum fun _ e => e) ≤ 2) : monomial s a ∈ quad.range := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hs
  rw [LinearMap.mem_range, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  have hc : (s 0 = 2 ∧ s 1 = 0 ∧ s 2 = 0) ∨ (s 0 = 1 ∧ s 1 = 1 ∧ s 2 = 0) ∨
      (s 0 = 0 ∧ s 1 = 2 ∧ s 2 = 0) ∨ (s 0 = 1 ∧ s 1 = 0 ∧ s 2 = 0) ∨
      (s 0 = 1 ∧ s 1 = 0 ∧ s 2 = 1) ∨ (s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 0) ∨
      (s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 1) ∨ (s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0) ∨
      (s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 1) ∨ (s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 2) := by omega
  rcases hc with ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ |
    ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩
  · exact ⟨Pi.single 0 a, by simp [quad, quadricValue, u, v, w]⟩
  · exact ⟨Pi.single 1 a, by simp [quad, quadricValue, u, v, w, mul_assoc]⟩
  · exact ⟨Pi.single 2 a, by simp [quad, quadricValue, u, v, w]⟩
  · exact ⟨Pi.single 3 a, by simp [quad, quadricValue, u, v, w]⟩
  · exact ⟨Pi.single 4 a, by simp [quad, quadricValue, u, v, w, mul_assoc, mul_comm]⟩
  · exact ⟨Pi.single 5 a, by simp [quad, quadricValue, u, v, w]⟩
  · exact ⟨Pi.single 6 a, by simp [quad, quadricValue, u, v, w, mul_assoc, mul_comm]⟩
  · exact ⟨Pi.single 7 a, by simp [quad, quadricValue, u, v, w]⟩
  · exact ⟨Pi.single 8 a, by simp [quad, quadricValue, u, v, w]⟩
  · exact ⟨Pi.single 9 a, by simp [quad, quadricValue, u, v, w]⟩

/-- All spatial polynomials of total degree at most two admit the fixed ambient basis. -/
theorem exists_quad_of_totalDegree_le (P : MvPolynomial (Fin 3) ℝ) (hp : P.totalDegree ≤ 2) :
    ∃ q, quad q = P := by
  rw [← LinearMap.mem_range, P.as_sum]
  exact quad.range.sum_mem fun s hs => monomial_mem_quad s _ ((le_totalDegree hs).trans hp)

/-- In particular a product of affine forms is represented in the same coordinates. -/
theorem exists_quad_product (P Q : MvPolynomial (Fin 3) ℝ) (hp : P.totalDegree ≤ 1)
    (hq : Q.totalDegree ≤ 1) : ∃ q, quad q = P * Q :=
  exists_quad_of_totalDegree_le _ ((totalDegree_mul _ _).trans (Nat.add_le_add hp hq))

end PriceEntropy.Wall
