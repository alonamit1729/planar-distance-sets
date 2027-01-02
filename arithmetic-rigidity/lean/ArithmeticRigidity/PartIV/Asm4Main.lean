/-
# Part IV: fourth assembly (after round thirteen, written in round fourteen)

`Asm4.ncMainAt_of_remaining : PartIVLiterature4 K → PartIVPaperSteps4 K → PartIII.NcMainAt K`:
Theorem `nc:thm:main` (lower bound) for a field `K : CField`, from the statements that are not
proved in Lean after round thirteen, each once:

* `PartIVLiterature4 K` (L): two fields (the first is the structure `EQ.EQLiterature K` of
  eleven cited theorems); until 2 January 2027 a third field assumed `PFU.CompactAbelianSeparates`,
  which now follows from `EQ.CharactersDense` (`CharactersSeparate.lean`);
* `PartIVPaperSteps4 K` (P): ten steps of the paper, one open statement per field.

It is proved by constructing the structures `Asm3.PartIVLiterature3 K`,
`Asm3.PartIVPaperSteps3 K` of the third assembly (`Asm3Main.lean`): `literature3`, `paperSteps3`.
The inventory, with paper labels and files, is in the header of
`ArithmeticRigidity/PartIV/Asm4Summary.lean`.

## What replaced the fields of `Asm3.PartIVLiterature3`, `Asm3.PartIVPaperSteps3`

| old field | now |
|---|---|
| (L) `mertensK`, `windowsExist`, `thickChar`, `heckeThick` | `Hecke.consequences_of_weak` (`HeckeMain.lean`) from (L) `Hecke.HeckeMertensWeak K.K` |
| (P) `lemDirichlet` | proved from (L) `eq`: `EQE.lemDirichlet_of_literature` (`EQEDir.lean`) |
| (P) `d1Form`, `primeSum` | proved from (L) `eq.zetaK`, `eq.heckeK`: `EQE.d1Form` (`EQED1.lean`), `EQE.primeSum` (`EQEPrimeSum.lean`) |
| (P) `latticeCount` | proved: `EQL.latticeCount` (`EQLatCount.lean`) |
| (P) `cellMeasure` | `EQL.cellMeasureEq_of_normIffEta` (`EQLatDens.lean`) from (P) `normIffEta` |
| (P) `lemWeak` | `EQW.lemWeak_of` (`EQWWeak.lean`) from (P) `tildeExists`, `weakDich`, `chiSgn`, `sgnNe` (and (L) `eq.weakApprox`) |
| (P) `step2` | `EQW.twistNegligible_of` (`EQWSteps.lean`) from (P) `twistTrunc`, `tailsZ` |
| (P) `step3` | `EQW.step3Limits_of` (`EQWSteps.lean`) from (P) `weakTrunc`, `tailsZ` |
| (P) `unfold` | proved: `PFU.unfold` (`PFUUnfold.lean`) |
| (P) `approx` | `PFU.approx'` (`PFUMain.lean`) from `PFU.CompactAbelianSeparates`, which `PFU.compactAbelianSeparates_of_charactersDense` (`CharactersSeparate.lean`) proves from (L) `eq.charDense` |
| (P) `xiAvgStep` | `PFX.xiAvgStep_of_kapDense` (`PFXMain.lean`) from (P) `kapDense` |
| (P) `orbitsOccur` | `PFO.orbitsOccur_of_thickChar` (`PFOMain.lean`) from `thickChar`, i.e. from (L) `heckeMertens` |
| (P) `lemChar` | unchanged |

## Remarks

1. Every (P) field is stated with all the premises that the reductions allow (the cited
   theorems `EQ.EQLiterature K` and the earlier lemmas of the chain), and for `𝔞 ≠ 0` where it
   depends on `𝔞` or one of its premises does. A proof of the conclusion without the premises
   proves the field. `EQO.LemDirichlet K`, `EQO.LemHasseB K`, `EQO.LemHasseC K 𝔞` are theorems
   given `EQ.EQLiterature K` (`EQE.lemDirichlet_of_literature`, `EQO.hasseB`, `EQO.hasseC`), so
   as premises they add nothing to `EQ.EQLiterature K`; they are listed because the reductions
   pass them on.
2. `EQW.WeakDich K`, `EQW.ChiSgn K` do not depend on `𝔞`; their fields are quantified over
   `𝔞 ≠ 0` only because the premise `EQO.LemHasseC K 𝔞` does.
3. `EQW.WeakTrunc K 𝔞`, `EQW.TailsZ K 𝔞` have `𝔞 ≠ 0` as their own first hypothesis
   (`EQWSteps.lean`); `EQW.TwistTrunc K 𝔞`, `EQL.NormIffEta K 𝔞`, `PFX.KapDense K 𝔞` do not.
4. Proposition `nc:prop:F` has no (P) hypothesis left except `kapDense`; Lemma
   `nc:lem:integral`(b), Lemma `nc:lem:dirichlet` and Theorem `nc:thm:E` have none
   (`integralB`, `lemDirichlet`, `theoremE`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.Asm3Main
import ArithmeticRigidity.PartIV.HeckeMain
import ArithmeticRigidity.PartIV.EQEFinal
import ArithmeticRigidity.PartIV.EQLatDens
import ArithmeticRigidity.PartIV.EQWSteps
import ArithmeticRigidity.PartIV.CharactersSeparate
import ArithmeticRigidity.PartIV.PFUMain
import ArithmeticRigidity.PartIV.PFXMain
import ArithmeticRigidity.PartIV.PFOMain

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Asm4

open PartIII

attribute [local instance] numberField_K numberField_F

/-- **(L) The statements of the literature that Part IV uses** for the field `K` (fourth
assembly; inventory in `Asm4Summary.lean`). -/
structure PartIVLiterature4 (K : CField) : Prop where
  /-- The cited theorems of Section `nc:sub:cited`: (D), (H) for `F` and `K`, (N), (LC), (WA),
  (P), (SW). -/
  eq : EQ.EQLiterature K
  /-- (M) and (H) of Section `nc:sub:cited` in Mertens form, for `K`: Mertens' theorem for the
  prime ideals of `K` (Landau 1903; Rosen 1999), and `∑_{N𝔓 ≤ y, 𝔓 ∤ 𝔪} υ(𝔓)/N𝔓 = o(log log y)`
  for a Grössencharacter `υ` modulo `𝔪` that is not a power of the norm (Hecke; `nc:eq:PIT` by
  partial summation). Gives `nc:eq:Ppr` (both formulas) and `nc:eq:Ppsi`. -/
  heckeMertens : Hecke.HeckeMertensWeak K.K

/-- **(P) The steps of the paper that are not yet proved in Lean**, for the field `K` (fourth
assembly). One open statement per field; the hypotheses of each field are the premises that
the reductions provide. -/
structure PartIVPaperSteps4 (K : CField) : Prop where
  /-- Lemma `nc:lem:char`, from the cited theorems. -/
  lemChar : EQ.EQLiterature K → EQO.LemChar K
  /-- Lemma `nc:lem:localnorms`, the description of the sets `N(𝔞_v) ∖ {0}` on `𝔫₀` (used in
  Lemma `nc:lem:cellmeasure`), from the cited theorems. -/
  normIffEta : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQL.NormIffEta K 𝔞
  /-- The extension `ω̃` of a character of `𝕋_F` to `I_F` (proof of Lemma `nc:lem:weak`), from
  the cited theorems. -/
  tildeExists : EQ.EQLiterature K → EQW.TildeExists K
  /-- The case distinction in the proof of Lemma `nc:lem:weak`(i), from the cited theorems and
  Lemmas `nc:lem:hasse`(b), (c), `nc:lem:char`, `nc:lem:dirichlet`. -/
  weakDich : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQO.LemHasseB K → EQO.LemHasseC K 𝔞 → EQO.LemChar K →
    EQO.LemDirichlet K → EQW.WeakDich K
  /-- `χ((a)) = sgn_E(a)` for `r = 0` (Lemma `nc:lem:hasse`(c), first statement, as used in
  Lemma `nc:lem:weak`), from the cited theorems and Lemma `nc:lem:hasse`(c). -/
  chiSgn : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQO.LemHasseC K 𝔞 → EQW.ChiSgn K
  /-- `sgn_E ≠ 1` for `r = 0` (proof of Lemma `nc:lem:weak`(i)). -/
  sgnNe : EQW.SgnNe K
  /-- Lemma `nc:lem:weak`(i), (iii) for `G_1 1[ζ ≥ ζ₀]` (Step 3 of the proof of Proposition
  `nc:prop:onecell`), from the cited theorems and Lemmas `nc:lem:dirichlet`, `nc:lem:weak` (on
  characters). -/
  weakTrunc : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQO.LemDirichlet K → EQO.LemWeak K 𝔞 → EQW.WeakTrunc K 𝔞
  /-- Step 2 of the proof of Proposition `nc:prop:onecell` for `G_{α_∞} 1[ζ ≥ ζ₀]`, from the
  cited theorems and Lemmas `nc:lem:char`, `nc:lem:dirichlet`, `nc:lem:weak` (on characters). -/
  twistTrunc : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQO.LemChar K → EQO.LemDirichlet K → EQO.LemWeak K 𝔞 →
    EQW.TwistTrunc K 𝔞
  /-- Lemma `nc:lem:G0`(a), (c) (the tails `ζ < ζ₀`), from Lemma `nc:lem:dirichlet`. -/
  tailsZ : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQO.LemDirichlet K → EQW.TailsZ K 𝔞
  /-- Step 1, first claim, of the proof of `nc:prop:F`: `κ(K^{1,(M)})` is dense in `Γ⁺`. -/
  kapDense : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PFX.KapDense K 𝔞

variable {K : CField}

/-! ## The literature -/

/-- `nc:eq:Ppr`, `nc:eq:PIT` for the characters of `𝒢^{(M)}`, `nc:eq:Ppsi`: the forms in which
the paper uses (M) and (H) for `K`. -/
theorem heckeConsequences (L : PartIVLiterature4 K) : Hecke.Consequences K :=
  Hecke.consequences_of_weak K L.heckeMertens

/-- The literature of the third assembly from that of the fourth. -/
theorem literature3 (L : PartIVLiterature4 K) : Asm3.PartIVLiterature3 K where
  eq := L.eq
  mertensK := (heckeConsequences L).mertensK
  windowsExist := (heckeConsequences L).windowsExist
  thickChar := (heckeConsequences L).thickChar
  heckeThick := fun 𝔞 _ => (heckeConsequences L).heckeThick 𝔞

/-! ## Section `nc:sec:EQ` -/

/-- **Lemma `nc:lem:dirichlet`**, from the literature alone. -/
theorem lemDirichlet (L : PartIVLiterature4 K) : EQO.LemDirichlet K :=
  EQE.lemDirichlet_of_literature K L.eq

/-- **Lemma `nc:lem:integral`(b)**, from the literature alone. -/
theorem integralB (L : PartIVLiterature4 K) : EQS.IntegralB K :=
  EQI.integralB_of_primeSum K L.eq.delange (EQE.d1Form K L.eq.zetaK)
    (fun γ _ => EQE.primeSum K L.eq.heckeK L.eq.zetaK γ)

section Sections

variable (L : PartIVLiterature4 K) (P : PartIVPaperSteps4 K)
  {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0)

include P h𝔞 in
/-- The fields `weak`, `step2`, `step3` of `EQO.Chain K 𝔞`. -/
theorem weakStep2Step3 :
    (EQ.EQLiterature K → EQO.LemHasseB K → EQO.LemHasseC K 𝔞 → EQO.LemChar K →
      EQO.LemDirichlet K → EQO.LemWeak K 𝔞) ∧
    (EQ.EQLiterature K → EQO.LemChar K → EQO.LemDirichlet K → EQO.LemWeak K 𝔞 →
      EQO.TwistNegligible K 𝔞) ∧
    (EQ.EQLiterature K → EQO.LemDirichlet K → EQO.LemWeak K 𝔞 → EQO.Step3Limits K 𝔞) :=
  ⟨fun hL hB hC hCh hD =>
      EQW.lemWeak_of (P.tildeExists hL) (P.weakDich 𝔞 h𝔞 hL hB hC hCh hD) (EQW.allDich hCh hD)
        (EQW.omegaDet hL.weakApprox) (P.chiSgn 𝔞 h𝔞 hL hC) P.sgnNe hC hD,
    fun hL hCh hD hW =>
      EQW.twistNegligible_of (P.twistTrunc 𝔞 h𝔞 hL hCh hD hW) (P.tailsZ 𝔞 h𝔞 hL hD),
    fun hL hD hW => EQW.step3Limits_of (P.weakTrunc 𝔞 h𝔞 hL hD hW) (P.tailsZ 𝔞 h𝔞 hL hD)⟩

include P in
/-- **Lemma `nc:lem:cellmeasure`**, from the cited theorems and (P) `normIffEta`. -/
theorem cellMeasure (hL : EQ.EQLiterature K) : EQO.CellMeasureEq K 𝔞 :=
  EQL.cellMeasureEq_of_normIffEta fun h => P.normIffEta 𝔞 h hL

include P h𝔞 in
/-- The chain of `EQOChain.lean` (Lemmas `nc:lem:char`, `nc:lem:dirichlet`, `nc:lem:weak`,
Steps 2, 3 of `nc:prop:onecell`, the lattice point count, Lemma `nc:lem:cellmeasure`). -/
theorem chain : EQO.Chain K 𝔞 where
  char := P.lemChar
  dirichlet := fun hL => EQE.lemDirichlet_of_literature K hL
  weak := (weakStep2Step3 P h𝔞).1
  step2 := (weakStep2Step3 P h𝔞).2.1
  step3 := (weakStep2Step3 P h𝔞).2.2
  lattice := EQL.latticeCount K 𝔞
  cellMeasure := cellMeasure P

include L P h𝔞 in
/-- **Lemma `nc:lem:weak`** (on the characters of `𝕋_F`). -/
theorem lemWeak : EQO.LemWeak K 𝔞 :=
  (weakStep2Step3 P h𝔞).1 L.eq (EQO.hasseB K L.eq.symbols L.eq.product)
    (EQO.hasseC K 𝔞 L.eq.symbols L.eq.product) (P.lemChar L.eq)
    (lemDirichlet L)

include L P h𝔞 in
/-- **Proposition `nc:prop:onecell`**. -/
theorem oneCell : EQS.OneCell K 𝔞 :=
  EQO.oneCell_of_chain K 𝔞 L.eq (chain P h𝔞)

include L P h𝔞 in
/-- **Theorem `nc:thm:EQ`** (for every constant `c` in `nc:eq:balanced`). -/
theorem theoremEQ (c : ℝ) : TheoremEQ K 𝔞 c :=
  EQS.theoremEQ_of' K 𝔞 c (oneCell L P h𝔞) (integralB L)

/-! ## Sections `nc:sec:E`, `nc:sec:F` -/

include L h𝔞 in
/-- **Theorem `nc:thm:E`**, from the literature alone. -/
theorem theoremE : TheoremE K 𝔞 :=
  Asm3.theoremE (literature3 L) h𝔞

include L P h𝔞 in
/-- Steps 1 to 6, first half, of the proof of `nc:prop:F`. -/
theorem withinPattern : PF.WithinPattern K 𝔞 :=
  PFW.withinPattern_of K 𝔞 ((heckeConsequences L).heckeThick 𝔞)
    (PFX.xiAvgStep_of_kapDense K 𝔞 (P.kapDense 𝔞 h𝔞)) (PFU.unfold K 𝔞)
    (PFU.approx' K 𝔞 (PFU.compactAbelianSeparates_of_charactersDense L.eq.charDense))

include L in
/-- Step 6, second half, of the proof of `nc:prop:F`, from the literature alone. -/
theorem patternAverage (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :
    PF.PatternAverage K 𝔞 :=
  PFO.patternAverage_of_thickChar K 𝔞 (heckeConsequences L).thickChar

end Sections

/-- The steps of the third assembly from the literature and the steps of the fourth. -/
theorem paperSteps3 (L : PartIVLiterature4 K) (P : PartIVPaperSteps4 K) :
    Asm3.PartIVPaperSteps3 K where
  lemChar := P.lemChar
  lemDirichlet := fun hL => EQE.lemDirichlet_of_literature K hL
  lemWeak := fun _ h𝔞 => (weakStep2Step3 P h𝔞).1
  step2 := fun _ h𝔞 => (weakStep2Step3 P h𝔞).2.1
  step3 := fun _ h𝔞 => (weakStep2Step3 P h𝔞).2.2
  latticeCount := fun 𝔞 _ => EQL.latticeCount K 𝔞
  cellMeasure := fun _ _ => cellMeasure P
  d1Form := fun hL => EQE.d1Form K hL.zetaK
  primeSum := fun hL γ _ => EQE.primeSum K hL.heckeK hL.zetaK γ
  xiAvgStep := fun 𝔞 h𝔞 => PFX.xiAvgStep_of_kapDense K 𝔞 (P.kapDense 𝔞 h𝔞)
  unfold := fun 𝔞 _ => PFU.unfold K 𝔞
  approx := fun 𝔞 _ =>
    PFU.approx' K 𝔞 (PFU.compactAbelianSeparates_of_charactersDense L.eq.charDense)
  orbitsOccur := fun 𝔞 _ => PFO.orbitsOccur_of_thickChar K 𝔞 (heckeConsequences L).thickChar

/-- **Proposition `nc:prop:F`**. -/
theorem propositionF (L : PartIVLiterature4 K) (P : PartIVPaperSteps4 K)
    {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0) : PropositionF K 𝔞 :=
  Asm3.propositionF (literature3 L) (paperSteps3 L P) h𝔞

variable (K) in
/-- **Theorem `nc:thm:main` (lower bound) for the field `K`, from the statements that remain
unproved** after round thirteen: the literature `PartIVLiterature4 K` and the steps
`PartIVPaperSteps4 K` of the paper. -/
theorem ncMainAt_of_remaining (L : PartIVLiterature4 K) (P : PartIVPaperSteps4 K) :
    PartIII.NcMainAt K :=
  Asm3.ncMainAt_of_remaining K (literature3 L) (paperSteps3 L P)

variable (K) in
/-- Consequently `MS*(K, κ')` for every `κ' < κ_K`. -/
theorem msstar_of_remaining (L : PartIVLiterature4 K) (P : PartIVPaperSteps4 K) {κ' : ℝ}
    (hκ' : κ' < kappa K) : MSstar K κ' :=
  msstar_of_ncMainAt K (ncMainAt_of_remaining K L P) hκ'

end Asm4
end PartIV
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIV
#print axioms Asm4.heckeConsequences
#print axioms Asm4.literature3
#print axioms Asm4.lemDirichlet
#print axioms Asm4.integralB
#print axioms Asm4.weakStep2Step3
#print axioms Asm4.cellMeasure
#print axioms Asm4.chain
#print axioms Asm4.lemWeak
#print axioms Asm4.oneCell
#print axioms Asm4.theoremEQ
#print axioms Asm4.theoremE
#print axioms Asm4.withinPattern
#print axioms Asm4.patternAverage
#print axioms Asm4.paperSteps3
#print axioms Asm4.propositionF
#print axioms Asm4.ncMainAt_of_remaining
#print axioms Asm4.msstar_of_remaining
end AxiomCheck
