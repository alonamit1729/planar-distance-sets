/-
# Part IV: assembly of the packages of round ten

`ncMainAt_of_remaining : PartIVLiterature K → PartIVPaperSteps K → PartIII.NcMainAt K`:
Theorem `nc:thm:main` (lower bound) for a field `K : CField`, from exactly the statements that
are not yet proved in Lean, each once:

* `PartIVLiterature K` (L): four statements of the literature (the first is itself the
  structure `EQ.EQLiterature K` of eleven cited theorems);
* `PartIVPaperSteps K` (P): fourteen steps of the paper (ten of them for every nonzero
  fractional ideal `𝔞` of `K`).

The exact inventory, with paper labels and files, is in the header of
`ArithmeticRigidity/PartIV/AsmSummary.lean`.

The section-level statements of `SettingStatements.lean` are obtained on the way, each from
the part of the two structures that it needs (`theoremE`, `propositionF`, `theoremEQ`, `lemmaT`,
`fibrePropsA`, `fibrePropsC`, `normKneserLevel`, `normKneserInf`, `propositionN`, `propLimit`,
`ncMainBalanced`).

## Mismatches between the packages (all bookkeeping; no bridging lemma had to be proved)

1. The constant `c` of `nc:eq:balanced`. `ncMainAt_of_sections''` needs one `c` with
   `Balancing K c`, and `BoxCount`, `Step0`, `TheoremEQ`, `LemmaTStep`, `LimitStep` for the same
   `c`. `Geo.balancing` gives `c = Geo.balConst K`; `Geo.boxCount`, `Geo.step0`, `EQ.lemmaTStep`
   and `EQ.theoremEQ_of_literature` hold for every `c`. So the only place where the constant
   matters is the remaining step `LimitStep K 𝔞 (Geo.balConst K)`.
2. Lemma R. `TheoremE` is proved from `Sieve.LemmaR K 𝔞` (all radii); the remaining step is
   `Sieve.LemmaRBalanced K 𝔞 (Geo.balConst K)` (balanced radii, the same constant as in 1), and
   `Sieve.lemmaR_of_balConst` passes from one to the other.
3. `C_Λ`. `Sieve.theoremE` needs `Sieve.LemmaX K 𝔞 CΛ` with `CΛ = 2 * Geo.logConst K.K` (the
   constant of `Sieve.reducedRep`); this is the form in which Lemma X is a field of
   `PartIVPaperSteps`.
4. `C_G`. `Sieve.theoremE` needs `Sieve.FibreMajorant K 𝔞 CG` for some `CG ≥ 0`; the field is
   `∃ CG, 0 ≤ CG ∧ Sieve.FibreMajorant K 𝔞 CG`.
5. `𝔞 ≠ 0`. `Geo.boxCount` and `Geo.step0` need `𝔞 ≠ 0` (the statements are false for `𝔞 = 0`),
   and the skeleton asks for the sections only for `𝔞 ≠ 0`. All fields of `PartIVPaperSteps`
   that mention `𝔞` are therefore asked for `𝔞 ≠ 0` only.
6. `PropNStep` (`SettingMain.lean`) omits `RegularAE` (`FibPropN.lean`, ISSUES 1); here
   `FibP.propNStep` supplies it, so `RegularAE` is a field of `PartIVPaperSteps`.
7. `EQ.Step1`, `EQ.Step2` are implications from `EQ.EQLiterature K`, and `Arch.NKinfAdelicStep`
   is an implication from the finite levels (`Arch.NKinfFiniteLevel K`, proved from
   `NKLevel.UnitNormsWild K`); `LimitStep` is an implication from eight section-level statements.
   Their premises are supplied here, so nothing is assumed twice.

## ISSUES (for the author)

No mathematical gap was found in the skeleton: every hypothesis of `ncMainAt_of_sections''` is
either a theorem of one of the packages or follows from the two structures by the lemmas of the
packages. Three remarks on what the remaining hypotheses contain.

1. `EQ.LocalBridge` (P) and `EQ.HasseIntegral` (`EQFinal.lean`) are not used: the proof of
   Theorem `nc:thm:EQ` goes through `EQ.Step1`, `EQ.Step2` only. Likewise `OddRam`
   (`nc:lem:oddram`) is not used.
2. The existence of the objects of `SettingAdelic.lean` that are only characterised (`normHatP`,
   `haarOne`, `sigmaP`, `snP`) is hidden in the (P) steps that use them: `Arch.NKinfAdelicStep`
   (false if the continuous extension of the norm did not exist, `ArchNKinf.lean`, ISSUES 2),
   `FibM.HaarOneNeZero`, `FibM.FibrePropsAFin`, `FibN.RegularAE`, `FibP.SigmaLocMap`. Whoever
   proves these has to construct the objects first.
3. `FibF.PropFExceptional` and `PropositionF` (ii) count with `Set.ncard` (`0` for an infinite
   set); the finiteness needed is part of `LimitStep` (`FibPropF.lean`, ISSUES).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.ArchNKinf
import ArithmeticRigidity.PartIV.NKLevelMain
import ArithmeticRigidity.PartIV.NKLevelTame
import ArithmeticRigidity.PartIV.GeoStep0
import ArithmeticRigidity.PartIV.GeoOrbit
import ArithmeticRigidity.PartIV.EQFinal
import ArithmeticRigidity.PartIV.SieveMain
import ArithmeticRigidity.PartIV.FibProps
import ArithmeticRigidity.PartIV.FibSection
import ArithmeticRigidity.PartIV.FibPropF

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Asm

open PartIII

attribute [local instance] numberField_K numberField_F

/-- **(L) The statements of the literature that Part IV uses** for the field `K`, beyond those
of Part III (see the inventory in `AsmSummary.lean`). -/
structure PartIVLiterature (K : CField) : Prop where
  /-- The cited theorems of Section `nc:sub:cited`: (D), (H) for `F` and `K`, (N), (LC), (WA),
  (P), (SW). -/
  eq : EQ.EQLiterature K
  /-- `nc:eq:Ppr`, second formula: Mertens' theorem for the split primes of `F`. -/
  splitMertens : Sieve.SplitMertens K
  /-- `nc:eq:Ppr`, first formula (Hecke): windows of large mass exist. -/
  windowsExist : Sieve.WindowsExist K
  /-- (LC) at the ramified primes above 2: `[𝒪_v^× : N 𝒪_{K,v}^×] = 2`, at finite level. -/
  unitNormsWild : NKLevel.UnitNormsWild K

/-- **(P) The steps of the paper (Part IV, and the local lemmas of Part III that it quotes)
that are not yet proved in Lean**, for the field `K`. -/
structure PartIVPaperSteps (K : CField) : Prop where
  /-- Steps 1 to 3 of the proof of Proposition `nc:prop:limit`. -/
  limitStep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    LimitStep K 𝔞 (Geo.balConst K)
  /-- Theorem `nc:thm:NKinf`, the finite places: from the finite levels to `𝔞̂`, `𝔫̂₀`. -/
  nkinfAdelic : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    Arch.NKinfAdelicStep K 𝔞
  /-- Step 1 of the proof of Theorem `nc:thm:EQ`. -/
  eqStep1 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → EQ.Step1 K 𝔞
  /-- Step 2 of the proof of Theorem `nc:thm:EQ` (Lemma `nc:lem:integral`). -/
  eqStep2 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → EQ.Step2 K 𝔞
  /-- Lemma `nc:lem:R` for balanced radii. -/
  lemmaRBalanced : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    Sieve.LemmaRBalanced K 𝔞 (Geo.balConst K)
  /-- Lemma `nc:lem:fibre`(c) (Lemma G) in the form `nc:eq:majorant`. -/
  fibreMajorant : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    ∃ CG : ℝ, 0 ≤ CG ∧ Sieve.FibreMajorant K 𝔞 CG
  /-- Lemma `nc:lem:X`, with `C_Λ = 2 · Geo.logConst K`. -/
  lemmaX : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    Sieve.LemmaX K 𝔞 (2 * Geo.logConst K.K)
  /-- "The measure on the norm one group" (Section `nc:sub:fibre`): `Haar¹` exists. -/
  haarOneNeZero : FibM.HaarOneNeZero K
  /-- Lemma `nc:lem:fibreprops`(a) at the finite places (`cm:lem:fibreprops`(a)). -/
  fibrePropsAFin : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    FibM.FibrePropsAFin K 𝔞
  /-- After `nc:eq:sigmabox`: `𝗇_p`-almost every `δ` is a regular norm (`cm:lem:local`(d)). -/
  regularAE : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibN.RegularAE K 𝔞
  /-- Lemma `cm:lem:local`: the set of regular local norms is open. -/
  normSetOpen : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    FibP.NormSetOpen K 𝔞
  /-- The local step of Lemma `cm:lem:fibreprops`(c). -/
  sigmaLocMap : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    FibP.SigmaLocMap K 𝔞
  /-- Steps 1 to 6 of the proof of Proposition `nc:prop:F`. -/
  propFTypical : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    FibF.PropFTypical K 𝔞
  /-- Step 7 of the proof of Proposition `nc:prop:F`. -/
  propFExceptional : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 →
    FibF.PropFExceptional K 𝔞

variable {K : CField}

/-! ## The section-level statements, each from what it needs -/

section Sections

variable (P : PartIVPaperSteps K)
  {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0)

include P h𝔞

/-- Lemma `nc:lem:R` (all radii). -/
theorem lemmaR : LemmaR K 𝔞 := Sieve.lemmaR_of_balConst (P.lemmaRBalanced 𝔞 h𝔞)

/-- `nc:eq:C4` (Lemma `nc:lem:count`). -/
theorem countingBound (L : PartIVLiterature K) : CountingBound K 𝔞 := by
  obtain ⟨CG, hCG, hMaj⟩ := P.fibreMajorant 𝔞 h𝔞
  exact Sieve.countingBound_of_balanced hCG hMaj L.splitMertens (P.lemmaRBalanced 𝔞 h𝔞)

/-- Theorem `nc:thm:E`. -/
theorem theoremE (L : PartIVLiterature K) : TheoremE K 𝔞 := by
  obtain ⟨CG, hCG, hMaj⟩ := P.fibreMajorant 𝔞 h𝔞
  exact Sieve.theoremE_of_balanced hCG (P.lemmaRBalanced 𝔞 h𝔞) hMaj L.windowsExist
    (P.lemmaX 𝔞 h𝔞) L.splitMertens

/-- Proposition `nc:prop:F`. -/
theorem propositionF : PropositionF K 𝔞 :=
  FibF.propositionF_of K 𝔞 (P.propFTypical 𝔞 h𝔞) (P.propFExceptional 𝔞 h𝔞)

/-- Theorem `nc:thm:EQ` (for every constant `c` in `nc:eq:balanced`). -/
theorem theoremEQ (L : PartIVLiterature K) (c : ℝ) : TheoremEQ K 𝔞 c :=
  EQ.theoremEQ_of_literature K 𝔞 c L.eq (P.eqStep1 𝔞 h𝔞) (P.eqStep2 𝔞 h𝔞)

/-- Lemma `nc:lem:T`. -/
theorem lemmaT (L : PartIVLiterature K) (c : ℝ) : LemmaT K 𝔞 c := EQ.lemmaTStep K 𝔞 c (theoremEQ P h𝔞 L c)

/-- Lemma `nc:lem:fibreprops`(a). -/
theorem fibrePropsA : FibrePropsA K 𝔞 :=
  FibM.fibrePropsA_of P.haarOneNeZero (P.fibrePropsAFin 𝔞 h𝔞)

/-- Lemma `nc:lem:fibreprops`(c). -/
theorem fibrePropsC : FibrePropsC K 𝔞 :=
  FibS.fibrePropsC_final K 𝔞 (P.normSetOpen 𝔞 h𝔞) (P.sigmaLocMap 𝔞 h𝔞)

/-- Theorem `nc:thm:NKinf`. -/
theorem normKneserInf (L : PartIVLiterature K) : NormKneserInf K 𝔞 :=
  P.nkinfAdelic 𝔞 h𝔞 (Arch.nkinfFiniteLevel K (NKLevel.normKneserLevel_of_wild K L.unitNormsWild))

/-- Proposition `nc:prop:N`. -/
theorem propositionN (L : PartIVLiterature K) : PropositionN K 𝔞 :=
  FibP.propositionN_final (normKneserInf P h𝔞 L) P.haarOneNeZero (P.fibrePropsAFin 𝔞 h𝔞)
    (P.regularAE 𝔞 h𝔞)

/-- Proposition `nc:prop:limit` (for the constant `Geo.balConst K`). -/
theorem propLimit (L : PartIVLiterature K) : PropLimit K 𝔞 (Geo.balConst K) :=
  P.limitStep 𝔞 h𝔞 (theoremE P h𝔞 L) (propositionF P h𝔞) (lemmaT P h𝔞 L _)
    (Sieve.reductionLemma K 𝔞) (Geo.orbitCount K 𝔞) (FibM.fibrePropsB K 𝔞)
    (fibrePropsC P h𝔞) (Geo.boxCount K h𝔞 _)

/-- Theorem `nc:thm:main` for the ideal `𝔞` and balanced radii. -/
theorem ncMainBalanced (L : PartIVLiterature K) : NcMainBalanced K 𝔞 (Geo.balConst K) :=
  ncMainBalanced_of_limit K 𝔞 (Arch.signatureAgrees K) h𝔞 (Geo.boxCount K h𝔞 _)
    (Geo.step0 K h𝔞 _) (propLimit P h𝔞 L) (propositionN P h𝔞 L)

end Sections

/-- Theorem `cm:thm:NK` (norm Kneser inequality at finite level), from (LC) at the ramified
primes above 2. -/
theorem normKneserLevel (L : PartIVLiterature K) : NormKneserLevel K :=
  NKLevel.normKneserLevel_of_wild K L.unitNormsWild

/-! ## The main theorem -/

variable (K) in
/-- **Theorem `nc:thm:main` (lower bound) for the field `K`, from the statements that remain
unproved**: the literature `PartIVLiterature K` and the steps `PartIVPaperSteps K` of the
paper. Everything else in the proof is proved in Lean. -/
theorem ncMainAt_of_remaining (L : PartIVLiterature K) (P : PartIVPaperSteps K) :
    PartIII.NcMainAt K :=
  Arch.ncMainAt_of_sections'' K (Geo.balancing K) (normKneserLevel L)
    (fun _ h𝔞 => Geo.boxCount K h𝔞 _)
    (fun _ h𝔞 => Geo.step0 K h𝔞 _)
    (fun _ h𝔞 => theoremE P h𝔞 L)
    (fun _ h𝔞 => propositionF P h𝔞)
    (fun _ h𝔞 => theoremEQ P h𝔞 L _)
    (fun 𝔞 _ => Sieve.reductionLemma K 𝔞)
    (fun 𝔞 _ => Geo.orbitCount K 𝔞)
    (fun _ h𝔞 => fibrePropsA P h𝔞)
    (fun 𝔞 _ => FibM.fibrePropsB K 𝔞)
    (fun _ h𝔞 => fibrePropsC P h𝔞)
    (fun 𝔞 h𝔞 => P.limitStep 𝔞 h𝔞)
    (fun 𝔞 _ => EQ.lemmaTStep K 𝔞 _)
    (fun 𝔞 h𝔞 => FibP.propNStep (P.regularAE 𝔞 h𝔞))
    (fun 𝔞 h𝔞 => P.nkinfAdelic 𝔞 h𝔞)

variable (K) in
/-- Consequently `MS*(K, κ')` for every `κ' < κ_K` (the first assertion of Theorem
`qr:thm:MSall` at `K`). -/
theorem msstar_of_remaining (L : PartIVLiterature K) (P : PartIVPaperSteps K) {κ' : ℝ}
    (hκ' : κ' < kappa K) : MSstar K κ' :=
  msstar_of_ncMainAt K (ncMainAt_of_remaining K L P) hκ'

end Asm
end PartIV
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIV
#print axioms Asm.ncMainAt_of_remaining
#print axioms Asm.msstar_of_remaining
#print axioms Asm.ncMainBalanced
#print axioms Asm.propLimit
#print axioms Asm.propositionN
#print axioms Asm.theoremE
end AxiomCheck
