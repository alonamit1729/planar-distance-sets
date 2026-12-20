/-
# Part IV: second assembly (after round twelve)

`Asm2.ncMainAt_of_remaining : PartIVLiterature2 K → PartIVPaperSteps2 K → PartIII.NcMainAt K`:
Theorem `nc:thm:main` (lower bound) for a field `K : CField`, from the statements that are not
proved in Lean after round twelve, each once:

* `PartIVLiterature2 K` (L): five fields (the first is the structure `EQ.EQLiterature K` of
  eleven cited theorems);
* `PartIVPaperSteps2 K` (P): eight steps of the paper (six of them for every nonzero fractional
  ideal `𝔞` of `K`).

The inventory, with paper labels and files, is in the header of
`ArithmeticRigidity/PartIV/Asm2Summary.lean`.

## What replaced the fields of `Asm.PartIVLiterature`, `Asm.PartIVPaperSteps` (`AsmMain.lean`)

| old field | now |
|---|---|
| (L) `unitNormsWild` | proved: `NKLevel.unitNormsWild`, `NKLevel.normKneserLevel` (`WildMain.lean`) |
| `limitStep` | proved: `Lim.limitStep` (`LimMuhat.lean`) |
| `nkinfAdelic` | `Adl.nkinfAdelicStep` (`AdlFinal.lean`) from (P) `Adl.NormClassCount K` |
| `eqStep1`, `eqStep2` | `EQS.theoremEQ_of'` (`EQSFinal.lean`) from (P) `EQS.OneCell K 𝔞`, `EQS.IntegralB K` |
| `lemmaRBalanced` | `LemR.lemmaR_of_blocks` (`LemRParams.lean`) from (L) `LemR.BlockMertens K`, `LemR.VLower K`, (P) `LemR.Dichotomy`, `LemR.CaseII`, and `Asm2.splitPair` (`Asm2Split.lean`, proved here) |
| `fibreMajorant` | proved: `LemG.fibreMajorant` (`LemGFibre.lean`) |
| `lemmaX` | proved from (L) `Sieve.SplitMertens K`: `LemX.lemmaX` (`LemXMain.lean`) |
| `haarOneNeZero` | proved: `HaarOne.haarOneNeZero` (`HaarOne.lean`) |
| `fibrePropsAFin`, `regularAE`, `normSetOpen`, `sigmaLocMap` | proved: `Loc.*` (`LocOrbit.lean`, `LocRegular.lean`, `LocSigma.lean`) |
| `propFTypical` | `PF.propFTypical_of_steps` (`PFTypical.lean`) from (P) `PF.WithinPattern`, `PF.PatternCount`, `PF.PatternAverage` |
| `propFExceptional` | proved from Lemma R, Lemma G, `SplitMertens`: `PF.propFExceptional` (`PFExceptional.lean`) |

## Remarks

1. `EQS.OneCell K 𝔞` and `EQS.IntegralB K` are asked for only as consequences of
   `EQ.EQLiterature K` (fields `oneCell`, `integralB`); `EQ.EQLiterature K` is used for nothing
   else. So the eleven cited theorems are in the list only because the proofs of these two steps
   will need (some of) them.
2. The constant of `nc:eq:balanced` matters only in `LemR.Dichotomy K 𝔞 (Geo.balConst K)` and
   `LemR.CaseII K 𝔞 (Geo.balConst K)`.
3. `LemR.SplitPair K` (two primes above a split prime, each of norm `N𝔭`) is no longer a
   hypothesis: `Asm2.splitPair`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.AsmMain
import ArithmeticRigidity.PartIV.LimMuhat
import ArithmeticRigidity.PartIV.WildMain
import ArithmeticRigidity.PartIV.LocFinal
import ArithmeticRigidity.PartIV.HaarFinal
import ArithmeticRigidity.PartIV.LemGFibre
import ArithmeticRigidity.PartIV.LemXMain
import ArithmeticRigidity.PartIV.PFExceptional
import ArithmeticRigidity.PartIV.PFTypical
import ArithmeticRigidity.PartIV.LemRParams
import ArithmeticRigidity.PartIV.EQSFinal
import ArithmeticRigidity.PartIV.AdlFinal
import ArithmeticRigidity.PartIV.Asm2Split

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Asm2

open PartIII

attribute [local instance] numberField_K numberField_F

/-- **(L) The statements of the literature that Part IV uses** for the field `K` (second
assembly; inventory in `Asm2Summary.lean`). -/
structure PartIVLiterature2 (K : CField) : Prop where
  /-- The cited theorems of Section `nc:sub:cited`: (D), (H) for `F` and `K`, (N), (LC), (WA),
  (P), (SW). -/
  eq : EQ.EQLiterature K
  /-- `nc:eq:Ppr`, second formula: Mertens' theorem for the split primes of `F`. -/
  splitMertens : Sieve.SplitMertens K
  /-- `nc:eq:Ppr`, first formula (Hecke): windows of large mass exist. -/
  windowsExist : Sieve.WindowsExist K
  /-- `cm:eq:Vlower`: `V_𝒬 ≥ c (log 2z)^{-2g}` (Mertens' theorem for `ℚ`). -/
  vLower : LemR.VLower K
  /-- Primes of `F` in blocks `[w, w²]` (proof of `cm:lem:splitsieve`; Mertens for `ℚ`). -/
  blockMertens : LemR.BlockMertens K

/-- **(P) The steps of the paper that are not yet proved in Lean**, for the field `K` (second
assembly). -/
structure PartIVPaperSteps2 (K : CField) : Prop where
  /-- Lemma `nc:lem:localnorms` (measures), upper bound, at finite level. -/
  normClassCount : Adl.NormClassCount K
  /-- Lemma `cm:lem:dich` (item 3 of the proof of `nc:lem:R`). -/
  dichotomy : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    LemR.Dichotomy K 𝔞 (Geo.balConst K)
  /-- Case (II) of the proof of `nc:eq:R2` (items 5, 6, 7 of the proof of `nc:lem:R`). -/
  caseII : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    LemR.CaseII K 𝔞 (Geo.balConst K)
  /-- Proposition `nc:prop:onecell`, from the cited theorems. -/
  oneCell : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQS.OneCell K 𝔞
  /-- Lemma `nc:lem:integral`(b), from the cited theorems. -/
  integralB : EQ.EQLiterature K → EQS.IntegralB K
  /-- Steps 1, 3, 4, 5 and the first half of Step 6 of the proof of `nc:prop:F`. -/
  withinPattern : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    PF.WithinPattern K 𝔞
  /-- `nc:eq:patterns` (Steps 2, 3, 5 of the proof of `nc:prop:F`). -/
  patternCount : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    PF.PatternCount K 𝔞
  /-- The average over the patterns (second half of Step 6 of the proof of `nc:prop:F`). -/
  patternAverage : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    PF.PatternAverage K 𝔞

variable {K : CField}

section Sections

variable (L : PartIVLiterature2 K) (P : PartIVPaperSteps2 K)
  {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0)

include L P h𝔞

/-- Lemma `nc:lem:R` (all radii). -/
theorem lemmaR : LemmaR K 𝔞 :=
  LemR.lemmaR_of_blocks K h𝔞 (splitPair K) L.blockMertens L.vLower (P.dichotomy 𝔞 h𝔞)
    (P.caseII 𝔞 h𝔞)

/-- Theorem `nc:thm:E`. -/
theorem theoremE : TheoremE K 𝔞 :=
  LemX.theoremE K 𝔞 (lemmaR L P h𝔞) L.windowsExist L.splitMertens

/-- Proposition `nc:prop:F`. -/
theorem propositionF : PropositionF K 𝔞 :=
  PF.propositionF_of_steps K 𝔞 (by positivity) (P.withinPattern 𝔞 h𝔞) (P.patternCount 𝔞 h𝔞)
    (P.patternAverage 𝔞 h𝔞) (LemG.fibreMajorant K 𝔞) L.splitMertens (lemmaR L P h𝔞)

/-- Theorem `nc:thm:EQ` (for every constant `c` in `nc:eq:balanced`). -/
theorem theoremEQ (c : ℝ) : TheoremEQ K 𝔞 c :=
  EQS.theoremEQ_of' K 𝔞 c (P.oneCell 𝔞 h𝔞 L.eq) (P.integralB L.eq)

omit L in
/-- Theorem `nc:thm:NKinf`. -/
theorem normKneserInf : NormKneserInf K 𝔞 :=
  Adl.normKneserInf h𝔞 P.normClassCount (NKLevel.normKneserLevel K)

end Sections

variable (K) in
/-- **Theorem `nc:thm:main` (lower bound) for the field `K`, from the statements that remain
unproved** after round twelve: the literature `PartIVLiterature2 K` and the steps
`PartIVPaperSteps2 K` of the paper. -/
theorem ncMainAt_of_remaining (L : PartIVLiterature2 K) (P : PartIVPaperSteps2 K) :
    PartIII.NcMainAt K :=
  Arch.ncMainAt_of_sections'' K (Geo.balancing K) (NKLevel.normKneserLevel K)
    (fun _ h𝔞 => Geo.boxCount K h𝔞 _)
    (fun _ h𝔞 => Geo.step0 K h𝔞 _)
    (fun _ h𝔞 => theoremE L P h𝔞)
    (fun _ h𝔞 => propositionF L P h𝔞)
    (fun _ h𝔞 => theoremEQ L P h𝔞 _)
    (fun 𝔞 _ => Sieve.reductionLemma K 𝔞)
    (fun 𝔞 _ => Geo.orbitCount K 𝔞)
    (fun 𝔞 _ => FibM.fibrePropsA_of (HaarOne.haarOneNeZero K) (Loc.fibrePropsAFin K 𝔞))
    (fun 𝔞 _ => FibM.fibrePropsB K 𝔞)
    (fun 𝔞 _ => Loc.fibrePropsC K 𝔞)
    (fun _ _ => Lim.limitStep _)
    (fun _ _ => EQ.lemmaTStep K _ _)
    (fun _ _ => FibP.propNStep (Loc.regularAE K _))
    (fun _ h𝔞 => Adl.nkinfAdelicStep h𝔞 P.normClassCount)

variable (K) in
/-- Consequently `MS*(K, κ')` for every `κ' < κ_K`. -/
theorem msstar_of_remaining (L : PartIVLiterature2 K) (P : PartIVPaperSteps2 K) {κ' : ℝ}
    (hκ' : κ' < kappa K) : MSstar K κ' :=
  msstar_of_ncMainAt K (ncMainAt_of_remaining K L P) hκ'

end Asm2
end PartIV
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIV
#print axioms Asm2.ncMainAt_of_remaining
#print axioms Asm2.msstar_of_remaining
end AxiomCheck
