module

public import Application.UniformSegments

/-!
# The two choices of motion for an equal-length comparison

The same pair of ordered, nondegenerate segments has two labels, one for each
orientation. We conjugate only the source when constructing a reversing label.
-/

@[expose] public noncomputable section

open Finset InformationTheory
open scoped ComplexConjugate

namespace PriceEntropy

variable {Y : Type*} [Fintype Y]

/-- Compare ordered segments of equal length inside one configuration. -/
def wholePairs (x : Y → ℂ) :=
  sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength x)

/-- The source of a direct motion is conjugated for a reversing comparison. -/
def orientSource (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

/-- Multiplier and translation matching the source and target segments, in order. -/
def orientMotion (x : Y → ℂ) (b : Bool) (q : ↥(wholePairs x)) : ℂ × ℂ :=
  let u := (x q.val.2.2 - x q.val.2.1) /
    (orientSource b (x q.val.1.2) - orientSource b (x q.val.1.1))
  (u, x q.val.2.1 - u * orientSource b (x q.val.1.1))

/-- Distinct labels realized by pairs of segments in this orientation. -/
def orientLabels (x : Y → ℂ) (b : Bool) := univ.image (orientMotion x b)

/-- Matches counted on the original indices for the chosen orientation. -/
def orientMatches (x : Y → ℂ) (b : Bool) (a : ℂ × ℂ) :=
  univ.filter fun p : Y × Y => x p.2 = a.1 * orientSource b (x p.1) + a.2

/-- Number of matched points for a realized label. -/
def orientCount (x : Y → ℂ) (b : Bool) (a : ℂ × ℂ) : ℕ :=
  (orientMatches x b a).card

end PriceEntropy
