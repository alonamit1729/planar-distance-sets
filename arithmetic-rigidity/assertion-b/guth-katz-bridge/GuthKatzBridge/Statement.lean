import Mathlib

/-!
# The bound of Guth and Katz for rich motions, as our Lean project states it

This file imports Mathlib and nothing else. The two definitions are copied line for line from
`arithmetic-rigidity/lean/ArithmeticRigidity/AssertionB/SmallMatches.lean` (`matchSet`) and
`arithmetic-rigidity/lean/ArithmeticRigidity/AssertionB/RichMotions.lean` (`RichMotionTail`) of
`alonamit1729/planar-distance-sets`.
-/

open Finset
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Field

variable {K : Type*} [Field K] [DecidableEq K]

/-- The points of `P` that the motion `z ↦ u z + t` maps into `P`. -/
def matchSet (P : Finset K) (u t : K) : Finset K := P.filter (fun z => u * z + t ∈ P)

end Field

/-- **The bound of Guth and Katz for rich motions**, as a property of a finite set `Q` of
complex numbers and a constant `C`: for every real `r ≥ 2`, at most `C |Q|³ / r²` motions
`z ↦ u z + t` with `|u| = 1` map at least `r` points of `Q` into `Q`. -/
def RichMotionTail (Q : Finset ℂ) (C : ℝ) : Prop :=
  ∀ (S : Finset (ℂ × ℂ)) (r : ℝ), 2 ≤ r →
    (∀ m ∈ S, ‖m.1‖ = 1 ∧ r ≤ (#(matchSet Q m.1 m.2) : ℝ)) →
      (#S : ℝ) ≤ C * (#Q : ℝ) ^ 3 / r ^ 2

end ArithmeticRigidity.AssertionB
