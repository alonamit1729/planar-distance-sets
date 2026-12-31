module
public import Application.SpatialInput
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Polynomial.Wronskian

/-! # Real coordinates and polynomial restrictions for the spatial incidence estimate -/
@[expose] public noncomputable section
namespace PriceEntropy.Wall
open MvPolynomial
/-- Real triples with height last. -/
def coord (p : ℂ × ℝ) : Fin 3 → ℝ := ![p.1.re, p.1.im, p.2]
/-- Direction with height component one. -/
def dir (l : ℂ × ℂ) : Fin 3 → ℝ := coord (l.2, 1)
/-- Spatial line at a given height. -/
def pt (l : ℂ × ℂ) (t : ℝ) : ℂ × ℝ := (l.1 + (t : ℂ) * l.2, t)
/-- The restriction in the affine height parameter. -/
def cut (l : ℂ × ℂ) (F : MvPolynomial (Fin 3) ℝ) : Polynomial ℝ :=
  aeval (fun i => Polynomial.C (coord (l.1, 0) i) +
    Polynomial.X * Polynomial.C (dir l i)) F
end PriceEntropy.Wall
