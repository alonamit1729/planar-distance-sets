/-
# Part IV, Step 2 of Proposition `nc:prop:onecell`, truncated: `EQW.TwistTrunc`, proved

Package `EQV*`; see the header of `EQVFinal.lean` for the proof and the list of files.

`twistTrunc : EQLiterature K → LemChar K → LemDirichlet K → LemWeak K 𝔞 → EQW.TwistTrunc K 𝔞`
(axioms `propext`, `Classical.choice`, `Quot.sound`): the premise `hTT` of
`EQW.chain_weak_step2_step3_of` and `EQW.chain_of`. No hypothesis is left in this package.

It combines `twistTrunc_of` (`EQVFinal.lean`) with `truncRiemann_of_core` (`EQVRiemann.lean`),
`EQT.core` (`EQTFinal.lean`, package `EQT*`) and `phiLocal` (`EQVLocal.lean`).
`step2 : … → EQO.TwistNegligible K 𝔞` is Step 2 itself, with the tails `EQW.TailsZ` as a premise.
-/
import ArithmeticRigidity.PartIV.EQVFinal
import ArithmeticRigidity.PartIV.EQVRiemann
import ArithmeticRigidity.PartIV.EQVLocal

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQV

open PartIII EQ EQS EQO EQW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- `TruncRiemann` from the cited theorems and Lemmas `nc:lem:dirichlet`, `nc:lem:weak`. -/
theorem truncRiemann (hL : EQLiterature K) (hD : LemDirichlet K) (hW : LemWeak K 𝔞) :
    TruncRiemann K 𝔞 :=
  truncRiemann_of_core (EQT.core hL hD hW)

/-- **`EQW.TwistTrunc`**: Step 2 of the proof of Proposition `nc:prop:onecell` for
`G_{α_∞} 1[ζ ≥ ζ₀]`, from the cited theorems and Lemmas `nc:lem:char`, `nc:lem:dirichlet`,
`nc:lem:weak` (on characters). -/
theorem twistTrunc (hL : EQLiterature K) (hCh : LemChar K) (hD : LemDirichlet K)
    (hW : LemWeak K 𝔞) : TwistTrunc K 𝔞 :=
  twistTrunc_of hL hCh hD hW (truncRiemann hL hD hW) (phiLocal K)

/-- **Step 2 of the proof of Proposition `nc:prop:onecell`** (`EQO.TwistNegligible`), given the
tails (`EQW.TailsZ`). -/
theorem step2 (hL : EQLiterature K) (hCh : LemChar K) (hD : LemDirichlet K) (hW : LemWeak K 𝔞)
    (hZ : TailsZ K 𝔞) : TwistNegligible K 𝔞 :=
  twistNegligible_of (twistTrunc hL hCh hD hW) hZ

end
end EQV
end PartIV
end ArithmeticRigidity
