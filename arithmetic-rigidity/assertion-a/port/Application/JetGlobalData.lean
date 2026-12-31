module
public import Application.TwoPivotData
public import Application.QuadricBasis

/-! # Uniform covering property for nonflat line intersections -/

@[expose] public section
namespace PriceEntropy.Wall
open MvPolynomial

/-- Line-wise exceptional heights and fixed ambient quadrics for nonflat
intersections. Agreement of the equation and pivot is required only at
the crossings to which the property is applied. -/
def QuadricCover (C : ℕ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∀ (G : ℂ × ℂ → MvPolynomial (Fin 3) ℝ) (a : ℂ × ℂ → Fin 3)
      (L : Finset (ℂ × ℂ)),
    (∀ l ∈ L, (G l).totalDegree ≤ d ∧ cut l (G l) = 0) →
    ∃ (T : ℂ × ℂ → Finset ℝ) (q : ℂ × ℂ → Fin 10 → ℝ),
      (∀ l ∈ L, (T l).card ≤ C*d) ∧
      ∀ (p : ℂ × ℝ) (l) (_ : l ∈ L) (k) (_ : k ∈ L), l ≠ k →
        pt l p.2 = p → pt k p.2 = p → p.2 ∉ T l → p.2 ∉ T k →
        G l = G k → a l = a k → eval (coord p) (pderiv (a l) (G l)) ≠ 0 →
        mixed (G l) p l k ≠ 0 →
        q l ≠ 0 ∧ q k ≠ 0 ∧ cut l (quad (q l)) = 0 ∧ cut k (quad (q k)) = 0 ∧
        (∃ c : ℝ, c ≠ 0 ∧ q l = c • q k)

end PriceEntropy.Wall
