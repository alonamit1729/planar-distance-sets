/-
# Part IV: Proposition N without the hypothesis on `Haar¹`

`FibP.propositionN_final` (`FibProps.lean`) with `HaarOneNeZero K` discharged by
`HaarOne.haarOneNeZero` (`HaarOne.lean`).

* **`propositionN : NormKneserInf K 𝔞 → FibrePropsAFin K 𝔞 → RegularAE K 𝔞 → PropositionN K 𝔞`**.

Remaining hypotheses: (P) `NormKneserInf` (Theorem `nc:thm:NKinf`), `FibM.FibrePropsAFin`
(Lemma `cm:lem:fibreprops`(a) at the finite places), `FibN.RegularAE` (Lemma `cm:lem:local`(d)).

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.HaarOne
import ArithmeticRigidity.PartIV.FibProps

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace HaarOne

open PartIII

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- **Proposition `nc:prop:N`** (Proposition N) from Theorem `nc:thm:NKinf` and the two local
facts at the finite places. -/
theorem propositionN (hNK : NormKneserInf K 𝔞) (hfin : FibM.FibrePropsAFin K 𝔞)
    (hreg : FibN.RegularAE K 𝔞) : PropositionN K 𝔞 :=
  FibP.propositionN_final hNK (haarOneNeZero K) hfin hreg

end HaarOne
end PartIV
end ArithmeticRigidity
