module

public import Application.TwoRichQuadric
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-! # Ambient coefficients of real quadrics in three variables -/

@[expose] public noncomputable section

namespace PriceEntropy.Wall
open MvPolynomial

/-- The ten fixed coefficients of a spatial quadric, in the order
used by the incidence cap. Coordinates are independent of the base point. -/
def quad : (Fin 10 → ℝ) →ₗ[ℝ] MvPolynomial (Fin 3) ℝ where
  toFun q := quadricValue (fun i => C (q i)) (X 0) (X 1) (X 2)
  map_add' q r := by
    simp only [quadricValue, Pi.add_apply, map_add]
    ring
  map_smul' a q := by
    simp only [RingHom.id_apply, quadricValue, Pi.smul_apply, smul_eq_mul, map_mul,
      MvPolynomial.smul_eq_C_mul]
    ring

/-- The fixed ambient basis is compatible with the real quadric cap. -/
theorem quad_eval (q : Fin 10 → ℝ) (x : Fin 3 → ℝ) :
    eval x (quad q) = quadricValue q (x 0) (x 1) (x 2) := by
  simp [quad, quadricValue]

end PriceEntropy.Wall
