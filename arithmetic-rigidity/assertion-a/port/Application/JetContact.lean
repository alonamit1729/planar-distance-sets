module
public import Reusable.Algebra.JetLinear
public import Application.QuadricBasis
public import Application.TwoPivotData

/-! # Contact of a fixed ambient quadric with a hypersurface -/
@[expose] public noncomputable section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface
local notation "A" => MvPolynomial (Fin 3) ℝ
local notation "Q" => Fin 10 → ℝ

variable (G : A) (a : Fin 3) (p : ℂ × ℝ)

/-- A directional test of the ten ambient coefficients. -/
def row (s : List (Fin 3 → ℝ)) : (Fin 10 → ℝ) →ₗ[ℝ] ℝ :=
  (sample G a (coord p) s).comp quad

theorem row_apply (s : List (Fin 3 → ℝ)) (q : Q) :
    row G a p s q = eval (coord p) (jet G a s (quad q)) :=
  sample_apply _ _ _ _ _

/-- Nine selected tests on a pair of crossing directions. -/
def BasicJet (l k : ℂ × ℂ) (q : Q) : Prop :=
  row G a p [] q = 0 ∧ row G a p [dir l] q = 0 ∧ row G a p [dir k] q = 0 ∧
  row G a p [dir l,dir l] q = 0 ∧ row G a p [dir l,dir k] q = 0 ∧
  row G a p [dir k,dir k] q = 0 ∧ row G a p [dir l,dir l,dir k] q = 0 ∧
  row G a p [dir l,dir k,dir k] q = 0 ∧ row G a p [dir l,dir l,dir k,dir k] q = 0

/-- Vanishing through order n along the surface. -/
def Contact (n : ℕ) (q : Q) : Prop :=
  ∀ s : List (Fin 3 → ℝ), s.length ≤ n → row G a p s q = 0

/-- The differentiated contact equations in a line direction.
The vector r contains the pivot-squared multiple of the ambient rate. -/
def Variation (l : ℂ × ℂ) (n : ℕ) (q r : Q) : Prop :=
  ∀ s : List (Fin 3 → ℝ), s.length ≤ n →
    row G a p s r + row G a p (dir l :: s) q = 0

/-- Every contact through order n has a first variation along this line. -/
def Lifts (l : ℂ × ℂ) (n : ℕ) : Prop :=
  ∀ q, Contact G a p n q → ∃ r, Variation G a p l n q r

/-- Projective stationarity at fourth order along one ruling direction. -/
def Stationary (l : ℂ × ℂ) : Prop :=
  ∀ q r, q ≠ 0 → Contact G a p 4 q → Variation G a p l 4 q r → ∃ c : ℝ, r = c • q

end PriceEntropy.Wall
