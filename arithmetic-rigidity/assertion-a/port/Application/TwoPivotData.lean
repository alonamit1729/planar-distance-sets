module
public import Application.WallData

/-! # Mixed derivative at a spatial crossing -/
@[expose] public noncomputable section
namespace PriceEntropy.Wall
open MvPolynomial

/-- The Hessian of the defining equation paired with the two line directions. -/
def mixed (G : MvPolynomial (Fin 3) ℝ) (p : ℂ × ℝ) (l k : ℂ × ℂ) : ℝ :=
  ∑ i, ∑ j, eval (coord p) (pderiv j (pderiv i G)) * dir k j * dir l i

end PriceEntropy.Wall
