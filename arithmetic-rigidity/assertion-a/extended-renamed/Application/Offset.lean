module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Canonical normal offsets of a pair of columns
-/

@[expose] public section

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)

/-- Pair of coordinates in the direction perpendicular to the unit representative
`u`. Conjugation in the Hermitian transpose cancels that in the perpendicular. -/
noncomputable def offset (u : V) (y : V × V) : V :=
  !₂[-u 1 * y.1 0 + u 0 * y.1 1, -u 1 * y.2 0 + u 0 * y.2 1]

/-- The offset is continuous in the two input columns. -/
theorem continuous_offset (u : V) : Continuous (offset u) := by
  unfold offset
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => K)).comp ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

end PriceEntropy
