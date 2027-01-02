/-
# Part IV: fifth assembly (after round fifteen)

All ten (P) fields of `Asm4.PartIVPaperSteps4 K` are now theorems (`paperSteps4`), so
Theorem `nc:thm:main` (lower bound) for a field `K : CField` follows from literature statements
only: `Asm5.ncMainAt_of_literature : Asm4.PartIVLiterature4 K → PartIII.NcMainAt K`.
The literature is `EQ.EQLiterature K` (the cited theorems (D), (H), (N), (WA), (P), (SW) of
Section `nc:sub:cited`) and `Hecke.HeckeMertensWeak K.K`.
No step of the paper is left as a hypothesis in Part IV.

`Remaining5` is the complete list of hypotheses for the theorems of Part I: literature for
Part II (`common`, `gauss`, `eis`), for the gap (`gap`), the three statements that mention no
ring and no field (`general`), and the statements for the other fields (`partIVLit`); the
corollaries below additionally take Hypothesis P or G (Price, Goel) and Bernays' theorem, as in
`Asm4Summary.lean`.

Since 2 January 2027 the list leaves out two statements that follow from the others: Prachar's
theorem for `ℤ[ω]` follows from Delange's theorem (`Eis.pracharTheorem_of_delange`, with
`EQ.delangeTauberianHalf_of_delange`), and the separation of points by the characters of a
compact abelian group follows from their density (`PFU.compactAbelianSeparates_of_charactersDense`).
The list and Bernays' theorem together hold 28 different statements (see `LITERATURE-CHECK.md`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.Asm4Summary
import ArithmeticRigidity.PartIV.EQCMain
import ArithmeticRigidity.PartIV.EQNMain
import ArithmeticRigidity.PartIV.EQXDich
import ArithmeticRigidity.PartIV.EQXTails
import ArithmeticRigidity.PartIV.EQTFinal
import ArithmeticRigidity.PartIV.EQVMain
import ArithmeticRigidity.PartIV.KDLMain
import ArithmeticRigidity.PartIV.DelangeHalf
import ArithmeticRigidity.PartII.Eis.PracharFinal

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Asm5

open PartIII

variable {K : CField}

/-- Every step of the paper listed in `Asm4.PartIVPaperSteps4 K` is proved. -/
theorem paperSteps4 (K : CField) : Asm4.PartIVPaperSteps4 K where
  lemChar := fun hL => EQC.lemChar hL
  normIffEta := fun 𝔞 h𝔞 hL => EQN.normIffEta_of_literature K 𝔞 hL h𝔞
  tildeExists := fun _ => EQX.tildeExists K
  weakDich := fun _ _ hL hB hC hCh hD => EQX.weakDich hL hB hC hCh hD
  chiSgn := fun _ _ _ hC => EQX.chiSgn hC
  sgnNe := EQX.sgnNe K
  weakTrunc := fun _ _ hL hD hW => EQT.weakTrunc hL hD hW
  twistTrunc := fun _ _ hL hCh hD hW => EQV.twistTrunc hL hCh hD hW
  tailsZ := fun _ _ _ hD => EQX.tailsZ hD
  kapDense := fun _ h𝔞 => KDL.kapDense h𝔞

variable (K) in
/-- **Theorem `nc:thm:main` (lower bound) for the field `K`, from literature only.** -/
theorem ncMainAt_of_literature (L : Asm4.PartIVLiterature4 K) : PartIII.NcMainAt K :=
  Asm4.ncMainAt_of_remaining K L (paperSteps4 K)

variable (K) in
/-- Consequently `MS*(K, κ')` for every `κ' < κ_K`. -/
theorem msstar_of_literature (L : Asm4.PartIVLiterature4 K) {κ' : ℝ}
    (hκ' : κ' < kappa K) : MSstar K κ' :=
  Asm4.msstar_of_remaining K L (paperSteps4 K) hκ'

end Asm5
end PartIV

namespace Asm5

open PartII Complex

attribute [local instance] PartIII.numberField_K PartIII.numberField_F

variable {K : CField}

/-- The classical statements used for `ℤ[ω]`, without Prachar's theorem, which follows from
Delange's theorem. -/
structure EisLiterature5 : Prop where
  landau : Eis.Classical.LandauTheorem
  heckeMertens : Eis.Classical.HeckeMertensRayClasses
  mertens3 : Eis.HRProof.MertensOneModThree
  hecke : Eis.PropFProof.HeckeEquidistribution
  pit : Eis.PropFProof.EisPrimeIdealTheorem

/-- The classical statements of Part IV that mention no ring and no field: Delange's theorem,
and the extension and the density of the characters of locally compact abelian groups. -/
structure GeneralLiterature5 : Prop where
  delange : PartIV.EQ.Delange
  charExt : PartIV.EQ.CharacterExtension
  charDense : PartIV.EQ.CharactersDense

/-- The classical statements of Part IV that mention the field `K`. -/
structure FieldLiterature5 (K : CField) : Prop where
  heckeF : PartIV.EQ.HeckeL K.F
  zetaF : PartIV.EQ.HeckeZeta K.F
  heckeK : PartIV.EQ.HeckeL K.K
  zetaK : PartIV.EQ.HeckeZeta K.K
  hasse : PartIV.EQ.HasseNormTheorem K
  symbols : PartIV.EQ.LocalSymbols K
  product : PartIV.EQ.SymbolProductFormula K
  weakApprox : PartIV.EQ.WeakApproximation K
  heckeMertens : PartIV.Hecke.HeckeMertensWeak K.K

/-- The list of Part IV for the field `K`, from its two parts. -/
theorem FieldLiterature5.toPartIVLiterature4 (g : GeneralLiterature5) (f : FieldLiterature5 K) :
    PartIV.Asm4.PartIVLiterature4 K where
  eq :=
    { delange := g.delange, heckeF := f.heckeF, zetaF := f.zetaF, heckeK := f.heckeK,
      zetaK := f.zetaK, hasse := f.hasse, symbols := f.symbols, product := f.product,
      weakApprox := f.weakApprox, charExt := g.charExt, charDense := g.charDense }
  heckeMertens := f.heckeMertens

/-- The list for `ℤ[ω]` with Prachar's theorem, which Delange's theorem gives. -/
theorem EisLiterature5.toEisLiterature (e : EisLiterature5) (g : GeneralLiterature5) :
    EisLiterature where
  landau := e.landau
  prachar := Eis.pracharTheorem_of_delange (PartIV.EQ.delangeTauberianHalf_of_delange g.delange)
  heckeMertens := e.heckeMertens
  mertens3 := e.mertens3
  hecke := e.hecke
  pit := e.pit

/-- The complete list of hypotheses for Theorems A and B: literature only. -/
structure Remaining5 : Prop where
  common : CommonLiterature
  general : GeneralLiterature5
  gauss : GaussLiterature
  eis : EisLiterature5
  gap : GapLiterature
  partIVLit : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → FieldLiterature5 K

theorem remaining4 (h : Remaining5) : Asm4.Remaining4 where
  common := h.common
  gauss := h.gauss
  eis := h.eis.toEisLiterature h.general
  gap := h.gap
  partIVLit := fun K h1 h2 => (h.partIVLit K h1 h2).toPartIVLiterature4 h.general
  partIVSteps := fun K _ _ => PartIV.Asm5.paperSteps4 K

/-- **Theorems A and B** (`qr:thm:MSall`, `qr:thm:gap`) from literature only. -/
theorem inputs_of_literature (h : Remaining5) :
    DenseSubsetBound PartIII.kappaMin ∧ DenseSubsetBoundGeneral PartIII.kappaMin ∧
      Gap PartIII.kappaMin :=
  Asm4.inputs_of_remaining (remaining4 h)

/-- **Theorem C** (rigidity below `0.9 c_□`) from literature and Hypothesis P. -/
theorem theoremC_of_literature (h : Remaining5) (hP : PriceHypothesis) :
    RigidityBelow' (0.9 * cSq) :=
  Asm4.theoremC_of_remaining (remaining4 h) hP

/-- **Theorem D**, the rigidity statement, from literature and Hypothesis G. -/
theorem theoremD_of_literature (h : Remaining5) (hG : GoelHypothesis) : RigidityBelow cSq :=
  Asm4.theoremD_of_remaining (remaining4 h) hG

end Asm5
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity
#print axioms PartIV.Asm5.paperSteps4
#print axioms PartIV.Asm5.ncMainAt_of_literature
#print axioms PartIV.EQ.delangeTauberianHalf_of_delange
#print axioms PartIV.PFU.compactAbelianSeparates_of_charactersDense
#print axioms Asm5.FieldLiterature5.toPartIVLiterature4
#print axioms Asm5.EisLiterature5.toEisLiterature
#print axioms Asm5.remaining4
#print axioms Asm5.inputs_of_literature
#print axioms Asm5.theoremC_of_literature
#print axioms Asm5.theoremD_of_literature
end AxiomCheck
