/-
# Part IV: third assembly (after round thirteen)

`Asm3.ncMainAt_of_remaining : PartIVLiterature3 K → PartIVPaperSteps3 K → PartIII.NcMainAt K`:
Theorem `nc:thm:main` (lower bound) for a field `K : CField`, from the statements that are not
proved in Lean after round thirteen, each once:

* `PartIVLiterature3 K` (L): five fields (the first is the structure `EQ.EQLiterature K` of
  eleven cited theorems);
* `PartIVPaperSteps3 K` (P): thirteen steps of the paper, one open statement per field (the
  seven fields of `EQO.Chain` are separate fields here).

The inventory, with paper labels and files, is in the header of
`ArithmeticRigidity/PartIV/Asm3Summary.lean`.

## What replaced the fields of `Asm2.PartIVLiterature2`, `Asm2.PartIVPaperSteps2` (`Asm2Main.lean`)

| old field | now |
|---|---|
| (L) `splitMertens` | `Mert.splitMertens_of` (`MertSplit.lean`) from (L) `Mert.MertensK K` |
| (L) `vLower`, `blockMertens` | proved: `Mert.vLower`, `Mert.blockMertens` (`MertField.lean`) |
| (P) `normClassCount` | proved: `NCC.normClassCount` (`NCCMain.lean`) |
| (P) `dichotomy` | proved: `Dich.dichotomy` (`DichMain.lean`) |
| (P) `caseII` | proved: `CaseII.caseII` (`CaseIIMain.lean`) |
| (P) `oneCell` | `EQO.oneCell_of_chain` (`EQOChain.lean`) from the seven fields of `EQO.Chain K 𝔞`: here `lemChar`, `lemDirichlet`, `lemWeak`, `step2`, `step3`, `latticeCount`, `cellMeasure` |
| (P) `integralB` | `EQI.integralB_of_primeSum` (`EQIFinal.lean`) from (L) `Delange` and (P) `d1Form`, `primeSum` |
| (P) `patternCount` | `PFC.patternCount_of_thickChar` (`PFCMain.lean`) from (L) `PFC.ThickChar K` |
| (P) `withinPattern` | `PFW.withinPattern_of` (`PFWWithin.lean`) from (L) `PFW.HeckeThick K 𝔞`, (P) `xiAvgStep`, `unfold`, `approx` |
| (P) `patternAverage` | `PFW.patternAverage_of` (`PFWAverage.lean`) from (P) `orbitsOccur` |

## Remarks

1. Nine of the thirteen (P) fields are implications: `lemChar`, `lemDirichlet`, `cellMeasure`,
   `d1Form`, `primeSum` from `EQ.EQLiterature K`; `lemWeak`, `step2`, `step3` from
   `EQ.EQLiterature K` and earlier lemmas of the chain; `xiAvgStep` from `PFW.HeckeThick K 𝔞`
   (it is `PFW.HeckeThick K 𝔞 → PFW.XiAvg K 𝔞` by definition). A proof of the conclusion
   without the premise proves the field.
2. `EQ.EQLiterature K` is used directly only through `delange` (Lemma `nc:lem:integral`(b)) and
   `hasse`, `symbols`, `product` (Lemma `nc:lem:hasse`, Steps 1 and 4 of `nc:prop:onecell`); its
   other fields are in the list only as premises of (P) fields.
3. `lemWeak`, `cellMeasure` are stated in `EQOLemmas.lean`, `EQOStep4.lean` under `𝔞 ≠ 0`
   themselves; all fields indexed by `𝔞` are asked here for `𝔞 ≠ 0` only.
4. Lemma `nc:lem:R` and Theorem `nc:thm:NKinf` have no hypothesis left (`lemmaR`,
   `NCC.normKneserInf`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.Asm2Main
import ArithmeticRigidity.PartIV.NCCMain
import ArithmeticRigidity.PartIV.DichMain
import ArithmeticRigidity.PartIV.CaseIIMain
import ArithmeticRigidity.PartIV.MertSplit
import ArithmeticRigidity.PartIV.PFCThick
import ArithmeticRigidity.PartIV.PFWMain
import ArithmeticRigidity.PartIV.EQIFinal
import ArithmeticRigidity.PartIV.EQOChain

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Asm3

open PartIII

attribute [local instance] numberField_K numberField_F

/-- **(L) The statements of the literature that Part IV uses** for the field `K` (third
assembly; inventory in `Asm3Summary.lean`). -/
structure PartIVLiterature3 (K : CField) : Prop where
  /-- The cited theorems of Section `nc:sub:cited`: (D), (H) for `F` and `K`, (N), (LC), (WA),
  (P), (SW). -/
  eq : EQ.EQLiterature K
  /-- Mertens' theorem for the prime ideals of `K` (Landau 1903; Rosen 1999); gives
  `nc:eq:Ppr`, second formula. -/
  mertensK : Mert.MertensK K
  /-- `nc:eq:Ppr`, first formula (Hecke): windows of large mass exist. -/
  windowsExist : Sieve.WindowsExist K
  /-- `nc:eq:PIT` for the characters of `𝒢^{(M)}`: the sets `𝒫_χ` are thick (Step 2 of the
  proof of `nc:prop:F`). -/
  thickChar : PFC.ThickChar K
  /-- `nc:eq:Ppsi` (Hecke, for Grössencharacters of `K` of arbitrary infinity type): the sets
  `𝒫_ψ` are thick (Step 2 of the proof of `nc:prop:F`). -/
  heckeThick : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    PFW.HeckeThick K 𝔞

/-- **(P) The steps of the paper that are not yet proved in Lean**, for the field `K` (third
assembly). One open statement per field; "from" lists the premises of the field. -/
structure PartIVPaperSteps3 (K : CField) : Prop where
  /-- Lemma `nc:lem:char`, from the cited theorems. -/
  lemChar : EQ.EQLiterature K → EQO.LemChar K
  /-- Lemma `nc:lem:dirichlet`, from the cited theorems. -/
  lemDirichlet : EQ.EQLiterature K → EQO.LemDirichlet K
  /-- Lemma `nc:lem:weak` (on the characters of `𝕋_F`), from the cited theorems and Lemmas
  `nc:lem:hasse`(b), (c), `nc:lem:char`, `nc:lem:dirichlet`. -/
  lemWeak : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQO.LemHasseB K → EQO.LemHasseC K 𝔞 → EQO.LemChar K →
    EQO.LemDirichlet K → EQO.LemWeak K 𝔞
  /-- Step 2 of the proof of Proposition `nc:prop:onecell`, from the cited theorems and Lemmas
  `nc:lem:char`, `nc:lem:dirichlet`, `nc:lem:weak`. -/
  step2 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQO.LemChar K → EQO.LemDirichlet K → EQO.LemWeak K 𝔞 →
    EQO.TwistNegligible K 𝔞
  /-- Step 3 of the proof of Proposition `nc:prop:onecell` (up to "Comparing"), from the cited
  theorems and Lemmas `nc:lem:dirichlet`, `nc:lem:weak`. -/
  step3 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQO.LemDirichlet K → EQO.LemWeak K 𝔞 → EQO.Step3Limits K 𝔞
  /-- Lattice points of `𝔫₀` in a dilated cell (Step 3 of the proof of `nc:prop:onecell`,
  "Comparing"). -/
  latticeCount : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQO.LatticeCount K 𝔞
  /-- Lemma `nc:lem:cellmeasure`, from the cited theorems. -/
  cellMeasure : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    EQ.EQLiterature K → EQO.CellMeasureEq K 𝔞
  /-- `𝒟₁(s) = (s-1)^{-1/2} g₁(s)` (proof of Lemma `nc:lem:dirichlet`(a)), from the cited
  theorems. -/
  d1Form : EQ.EQLiterature K → EQI.D1Form K
  /-- The density of `𝒬_γ`, in logarithmic form (proof of Lemma `nc:lem:integral`(b)), from the
  cited theorems. -/
  primeSum : EQ.EQLiterature K → ∀ γ : EQS.Ggrp K, γ ≠ 1 → EQI.PrimeSum K γ
  /-- `nc:eq:xiavg` (Steps 2 to 5 of the proof of `nc:prop:F`), from `nc:eq:Ppsi`. -/
  xiAvgStep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    PFW.XiAvgStep K 𝔞
  /-- `nc:eq:unfold` (Step 1 of the proof of `nc:prop:F`). -/
  unfold : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PFW.Unfold K 𝔞
  /-- `nc:eq:approx` (Step 4 of the proof of `nc:prop:F`). -/
  approx : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PFW.Approx K 𝔞
  /-- Every family of local orbits occurs (Step 3 and the second half of Step 6 of the proof of
  `nc:prop:F`). -/
  orbitsOccur : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    PFW.OrbitsOccur K 𝔞

variable {K : CField}

/-- The chain of `EQOChain.lean` from the flattened fields. -/
theorem chain (P : PartIVPaperSteps3 K)
    {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0) : EQO.Chain K 𝔞 where
  char := P.lemChar
  dirichlet := P.lemDirichlet
  weak := P.lemWeak 𝔞 h𝔞
  step2 := P.step2 𝔞 h𝔞
  step3 := P.step3 𝔞 h𝔞
  lattice := P.latticeCount 𝔞 h𝔞
  cellMeasure := P.cellMeasure 𝔞 h𝔞

/-- **Lemma `nc:lem:R`** (all radii), without hypotheses. -/
theorem lemmaR {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0) :
    LemmaR K 𝔞 :=
  Mert.lemmaR K h𝔞 (Dich.dichotomy K h𝔞 _)
    (CaseII.caseII h𝔞 _ (Asm2.splitPair K) (Mert.splitSieve' K h𝔞) (Mert.vLower K))

/-- **Lemma `nc:lem:fibreprops`(a)**, without hypotheses. -/
theorem fibrePropsA (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) : FibrePropsA K 𝔞 :=
  FibM.fibrePropsA_of (HaarOne.haarOneNeZero K) (Loc.fibrePropsAFin K 𝔞)

/-- **Proposition `nc:prop:N`**, without hypotheses. -/
theorem propositionN {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0) :
    PropositionN K 𝔞 :=
  Loc.propNStep K 𝔞 (NCC.normKneserInf h𝔞) (fibrePropsA 𝔞)

/-- `nc:eq:Ppr`, second formula. -/
theorem splitMertens (L : PartIVLiterature3 K) : Sieve.SplitMertens K :=
  Mert.splitMertens_of K L.mertensK

section Sections

variable (L : PartIVLiterature3 K) (P : PartIVPaperSteps3 K)
  {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0)

include L h𝔞 in
/-- Theorem `nc:thm:E`, from the literature alone. -/
theorem theoremE : TheoremE K 𝔞 :=
  LemX.theoremE K 𝔞 (lemmaR h𝔞) L.windowsExist (splitMertens L)

include L P h𝔞 in
/-- Proposition `nc:prop:F`. -/
theorem propositionF : PropositionF K 𝔞 :=
  PFW.propositionF_of K 𝔞 (by positivity) (L.heckeThick 𝔞 h𝔞) (P.xiAvgStep 𝔞 h𝔞)
    (P.unfold 𝔞 h𝔞) (P.approx 𝔞 h𝔞) (PFC.patternCount_of_thickChar K 𝔞 L.thickChar)
    (P.orbitsOccur 𝔞 h𝔞) (LemG.fibreMajorant K 𝔞) (splitMertens L) (lemmaR h𝔞)

include L P h𝔞 in
/-- Proposition `nc:prop:onecell`. -/
theorem oneCell : EQS.OneCell K 𝔞 :=
  EQO.oneCell_of_chain K 𝔞 L.eq (chain P h𝔞)

include L P in
/-- Lemma `nc:lem:integral`(b). -/
theorem integralB : EQS.IntegralB K :=
  EQI.integralB_of_primeSum K L.eq.delange (P.d1Form L.eq) (P.primeSum L.eq)

include L P h𝔞 in
/-- Theorem `nc:thm:EQ` (for every constant `c` in `nc:eq:balanced`). -/
theorem theoremEQ (c : ℝ) : TheoremEQ K 𝔞 c :=
  EQS.theoremEQ_of' K 𝔞 c (oneCell L P h𝔞) (integralB L P)

end Sections

/-- The structures of the second assembly from those of the third (so every corollary of
`Asm2Main.lean`, `Asm2Summary.lean` applies). -/
theorem literature2 (L : PartIVLiterature3 K) : Asm2.PartIVLiterature2 K where
  eq := L.eq
  splitMertens := splitMertens L
  windowsExist := L.windowsExist
  vLower := Mert.vLower K
  blockMertens := Mert.blockMertens K

theorem paperSteps2 (L : PartIVLiterature3 K) (P : PartIVPaperSteps3 K) :
    Asm2.PartIVPaperSteps2 K where
  normClassCount := NCC.normClassCount K
  dichotomy := fun _ h𝔞 => Dich.dichotomy K h𝔞 _
  caseII := fun _ h𝔞 =>
    CaseII.caseII h𝔞 _ (Asm2.splitPair K) (Mert.splitSieve' K h𝔞) (Mert.vLower K)
  oneCell := fun _ h𝔞 _ => oneCell L P h𝔞
  integralB := fun _ => integralB L P
  withinPattern := fun 𝔞 h𝔞 =>
    PFW.withinPattern_of K 𝔞 (L.heckeThick 𝔞 h𝔞) (P.xiAvgStep 𝔞 h𝔞) (P.unfold 𝔞 h𝔞)
      (P.approx 𝔞 h𝔞)
  patternCount := fun 𝔞 _ => PFC.patternCount_of_thickChar K 𝔞 L.thickChar
  patternAverage := fun 𝔞 h𝔞 => PFW.patternAverage_of K 𝔞 (P.orbitsOccur 𝔞 h𝔞)

variable (K) in
/-- **Theorem `nc:thm:main` (lower bound) for the field `K`, from the statements that remain
unproved** after round thirteen: the literature `PartIVLiterature3 K` and the steps
`PartIVPaperSteps3 K` of the paper. -/
theorem ncMainAt_of_remaining (L : PartIVLiterature3 K) (P : PartIVPaperSteps3 K) :
    PartIII.NcMainAt K :=
  Arch.ncMainAt_of_sections'' K (Geo.balancing K) (NKLevel.normKneserLevel K)
    (fun _ h𝔞 => Geo.boxCount K h𝔞 _)
    (fun _ h𝔞 => Geo.step0 K h𝔞 _)
    (fun _ h𝔞 => theoremE L h𝔞)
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
    (fun _ h𝔞 => Adl.nkinfAdelicStep h𝔞 (NCC.normClassCount K))

variable (K) in
/-- Consequently `MS*(K, κ')` for every `κ' < κ_K`. -/
theorem msstar_of_remaining (L : PartIVLiterature3 K) (P : PartIVPaperSteps3 K) {κ' : ℝ}
    (hκ' : κ' < kappa K) : MSstar K κ' :=
  msstar_of_ncMainAt K (ncMainAt_of_remaining K L P) hκ'

end Asm3
end PartIV
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIV
#print axioms Asm3.lemmaR
#print axioms Asm3.fibrePropsA
#print axioms Asm3.propositionN
#print axioms Asm3.theoremE
#print axioms Asm3.propositionF
#print axioms Asm3.theoremEQ
#print axioms Asm3.paperSteps2
#print axioms Asm3.ncMainAt_of_remaining
#print axioms Asm3.msstar_of_remaining
end AxiomCheck
