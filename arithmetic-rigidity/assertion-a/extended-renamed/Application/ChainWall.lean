module

public import Application.ChainCut
public import Mathlib.Algebra.MvPolynomial.Degrees
import Reusable.Algebra.ChainSubstitution
import Reusable.Algebra.ChainDerivative

/-! # Coordinate differentiation and line degrees on the partition surface

One chain suffices for all spatial points and all lines. No point-dependent
choice of direction and no genericity argument is required.
-/

public section
namespace PriceEntropy.Wall

open MvPolynomial

/-- A nonhorizontal affine line cuts the partition polynomial in a univariate
polynomial of at most the original degree, including the zero restriction. -/
theorem cut_degree (l : ℂ × ℂ) (G : MvPolynomial (Fin 3) ℝ) :
    (cut l G).natDegree ≤ G.totalDegree := by
  let g := fun i => Polynomial.C (coord (l.1, 0) i) +
    Polynomial.X * Polynomial.C (dir l i)
  have hg (i) : (g i).natDegree ≤ 1 := by
    refine Polynomial.natDegree_add_le _ _ |>.trans (max_le ?_ ?_)
    · simp
    · refine Polynomial.natDegree_mul_le.trans ?_
      simp
  exact natDegree_eval₂Hom_le_totalDegree G (RingHom.id ℝ) g hg

/-- A single derivative sequence for the partition polynomial ending at a
nonzero constant and controlling every intermediate partial degree. -/
theorem exists_chain (F : MvPolynomial (Fin 3) ℝ) (h : F ≠ 0) :
    ∃ (G : ℕ → MvPolynomial (Fin 3) ℝ) (a : ℕ → Fin 3) (N : ℕ) (c : ℝ),
      G 0 = F ∧ (∀ i, i < N → G (i + 1) = pderiv (a i) (G i)) ∧ G N = C c ∧
      c ≠ 0 ∧ (∀ i, i ≤ N → (G i).totalDegree ≤ F.totalDegree) ∧
      (∀ i, i < N → ∀ b, (pderiv b (G i)).totalDegree ≤ F.totalDegree) := by
  obtain ⟨G, a, hg, hs, hd, c, hc, hc'⟩ := exists_pderiv_chain h
  have deg (i) (hi : i ≤ F.totalDegree) : (G i).totalDegree ≤ F.totalDegree :=
    (Nat.le_add_right _ i).trans_eq (hd i hi).2
  refine ⟨G, a, F.totalDegree, c, hg, fun i _ => hs i, hc, hc', deg, ?_⟩
  intro i hi b
  exact (totalDegree_pderiv_le' b _).trans ((Nat.sub_le _ _).trans (deg i hi.le))

end PriceEntropy.Wall

