/-
# Part IV, Proposition `nc:prop:F`: summary of the `PFW` package

* `PFWOrbit.lean`: patterns ⇔ local orbits (`pat_eq_iff_orbitP`).
* `PFWAverage.lean`: `patternAverage_of : OrbitsOccur K 𝔞 → PF.PatternAverage K 𝔞`.
* `PFWGroup.lean`: `Γ⁺`, `κ`, characters, `γ⁺`; statements `HeckeThick` (L), `XiAvgStep`,
  `Unfold`, `Approx` (P).
* `PFWWithin.lean`: `withinPattern_of : HeckeThick K 𝔞 → XiAvgStep K 𝔞 → Unfold K 𝔞 →
  Approx K 𝔞 → PF.WithinPattern K 𝔞`.

Here: `propFTypical_of`, `propositionF_of` (Proposition F from these statements,
`PF.PatternCount` and the hypotheses of the sieve section).

Remaining hypotheses of Proposition F after this package:
(L) `HeckeThick`; (P) `XiAvgStep`, `Unfold`, `Approx`, `OrbitsOccur`, `PF.PatternCount`;
and those of Step 7 (`Sieve.FibreMajorant`, `Sieve.SplitMertens`, `LemmaR`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.PFWWithin

open NumberField
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace PFW

open PartIII PF

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **Steps 1-6 of Proposition `nc:prop:F`** from the statements of this package. -/
theorem propFTypical_of (hHecke : HeckeThick K 𝔞) (hX : XiAvgStep K 𝔞) (hU : Unfold K 𝔞)
    (hA : Approx K 𝔞) (hC : PatternCount K 𝔞) (hO : OrbitsOccur K 𝔞) :
    FibF.PropFTypical K 𝔞 :=
  propFTypical_of_steps K 𝔞 (withinPattern_of K 𝔞 hHecke hX hU hA) hC (patternAverage_of K 𝔞 hO)

/-- **Proposition `nc:prop:F`** from the statements of this package and the hypotheses of the
sieve section. -/
theorem propositionF_of {CG : ℝ} (hCG : 0 ≤ CG) (hHecke : HeckeThick K 𝔞)
    (hX : XiAvgStep K 𝔞) (hU : Unfold K 𝔞) (hA : Approx K 𝔞) (hC : PatternCount K 𝔞)
    (hO : OrbitsOccur K 𝔞) (hMaj : Sieve.FibreMajorant K 𝔞 CG) (hM : Sieve.SplitMertens K)
    (hLR : LemmaR K 𝔞) : PropositionF K 𝔞 :=
  propositionF_of_steps K 𝔞 hCG (withinPattern_of K 𝔞 hHecke hX hU hA) hC
    (patternAverage_of K 𝔞 hO) hMaj hM hLR

end PFW
end PartIV
end ArithmeticRigidity
