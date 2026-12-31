module

public import Application.AssertionA
public import Application.SpatialSummation
public import Application.EqualCapIncidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Assertion A with the spatial input restricted to the middle range -/

public section
open Filter Finset Real Module
open scoped ComplexConjugate
namespace PriceEntropy

/-- Price v1, Assertion A with three explicit incidence inputs. Complex graph
incidences supply both §2.5 and the high-multiplicity part of §2.6. The
spatial estimates are needed only at two and the integer middle levels. -/
theorem assertion_A_of_rich_points {B D K : ℝ}
    (hb : 1 ≤ B) (g : ComplexGraphIncidence B)
    (hd : 1 ≤ D) (mid : SpatialMiddleRich D)
    (hk : 0 ≤ K) (two : EqualCapTwoRich K) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ((P.offDiag.image (fun s => dist s.1 s.2)).card:ℝ) ≤ n / ((log (2*(n:ℝ)))^(9/20:ℝ)) →
      ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a*z+b ∈ F) ∧
        (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2 := by
  exact assertion_A_of_incidence (by nlinarith only [hb,hd]) (mid.spatial hd g hb)
    (two.spatial hk) (by positivity) (g.rich hb)

end PriceEntropy
