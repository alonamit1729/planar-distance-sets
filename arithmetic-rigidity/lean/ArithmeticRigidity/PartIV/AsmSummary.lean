import ArithmeticRigidity.Summary
import ArithmeticRigidity.PartIII.GapAll
import ArithmeticRigidity.PartIV.AsmMain
import ArithmeticRigidity.PartI.CorollaryEFull

/-!
# The whole paper from the statements that remain unproved: the inventory

This file states the results of the paper (Theorems A, B, C, D, Corollary E) as deductions
from one structure of hypotheses, `Remaining`, which lists every statement that is used and not
proved in Lean. Each is a `def … : Prop` (or a `structure` of such) in the file named below.
Nothing else is assumed: `#print axioms` of every theorem of this file gives
`propext`, `Classical.choice`, `Quot.sound` (checked at the end of the file).

(L) = a statement of the literature. (P) = a step of our paper that is not yet formalized.

## A. Hypotheses of `inputs_of_remaining` (Theorems A and B: `DenseSubsetBound κ`,
##    `DenseSubsetBoundGeneral κ`, `Gap κ` for `κ = PartIII.kappaMin`)

### A1. (L) Part II, both rings: `CommonLiterature` (`Summary.lean`), 3 statements

| field | statement | paper | defined in |
|---|---|---|---|
| `halberstamRichert` | `PartII.HRProof.HalberstamRichertInequality` | proof of `ds:lem:HR` (Hall–Tenenbaum, Thm 01) | `PartII/ReductionProofs.lean` |
| `mertensProduct` | `PartII.LemmaRProof.MertensProduct` | `ds:sec:proofR` (Mertens' third theorem with remainder) | `PartII/LemmaRProof.lean` |
| `bessel` | `PartII.LemmaRProof.BesselDecay` | `ds:sec:proofR` (`|J₁(x)| ≤ x^{-1/2}`) | `PartII/LemmaRProof.lean` |

(Until 2 January 2027 there was a fourth field, the fundamental lemma of the sieve. It is now proved
in `PartII/SieveFundamentalLemma.lean`, in a corrected form, because the printed one is false.)

### A2. (L) Part II, `ℤ[i]`: `GaussLiterature` (`Summary.lean`), 6 statements

| field | statement | paper | defined in |
|---|---|---|---|
| `landau` | `PartII.Classical.LandauTheorem` | Landau, constant `(π/4) c_□` | `PartII/Classical.lean` |
| `prachar` | `PartII.Classical.PracharTheorem` | `ds:lem:normsAP` (Prachar) | `PartII/Classical.lean` |
| `heckeMertens` | `PartII.Classical.HeckeMertensRayClasses` | Hecke's prime ideal theorem in ray classes, Mertens form | `PartII/Classical.lean` |
| `mertens4` | `PartII.HRProof.MertensOneModFour` | Mertens for `p ≡ 1 (4)`, upper bound | `PartII/ReductionProofs.lean` |
| `hecke` | `PartII.PropFProof.HeckeEquidistribution` | before the proof of `ds:prop:F` (Hecke) | `PartII/PropFProof.lean` |
| `pit` | `PartII.PropFProof.GaussPrimeIdealTheorem` | prime ideal theorem for `ℚ(i)` | `PartII/PropFProof.lean` |

### A3. (L) Part II, `ℤ[ω]`: `EisLiterature` (`Summary.lean`), 6 statements

| field | statement | defined in |
|---|---|---|
| `landau` | `PartII.Eis.Classical.LandauTheorem` (constant `(π/(2√3)) c_△`) | `PartII/Eis/Classical.lean` |
| `prachar` | `PartII.Eis.Classical.PracharTheorem` | `PartII/Eis/Classical.lean` |
| `heckeMertens` | `PartII.Eis.Classical.HeckeMertensRayClasses` | `PartII/Eis/Classical.lean` |
| `mertens3` | `PartII.Eis.HRProof.MertensOneModThree` | `PartII/Eis/HRProof.lean` |
| `hecke` | `PartII.Eis.PropFProof.HeckeEquidistribution` | `PartII/Eis/PropFProof.lean` |
| `pit` | `PartII.Eis.PropFProof.EisPrimeIdealTheorem` | `PartII/Eis/PropFProof.lean` |

### A4. (L) The gap `κ_K ≥ 1.066` (Theorem `qr:thm:gap` (b), (c)): `GapLiterature` (this file), 4

| field | statement | paper | defined in |
|---|---|---|---|
| `chevalley` | `PartIII.NonCM.ChevalleyAmbiguous` | (Ch), ambiguous class number formula | `PartIII/GapNonCM.lean` |
| `xi` | `PartIII.NonCM.XiMonotone` | (Ξ), `ξ_F(1) ≤ ξ_F(2)` | `PartIII/GapNonCM.lean` |
| `zetaTwo` | `PartIII.NonCM.DedekindZetaTwoLe` | `ζ_F(2) ≤ ζ(2)^{[F:ℚ]}` | `PartIII/GapNonCM.lean` |
| `dedekind` | `PartIII.DedekindRamified` | Dedekind's discriminant theorem (ramified primes divide `𝔡`) | `PartIII/GapCM.lean` |

### A5. (L) Part IV, for each field `K` other than `ℚ(i)`, `ℚ(ω)`:
###     `PartIV.Asm.PartIVLiterature K` (`PartIV/AsmMain.lean`), 4 fields

| field | statement | paper | defined in |
|---|---|---|---|
| `eq` | `PartIV.EQ.EQLiterature K` (11 statements, next table) | Section `nc:sub:cited` | `PartIV/EQFinal.lean` |
| `splitMertens` | `PartIV.Sieve.SplitMertens K` | `nc:eq:Ppr`, second formula | `PartIV/SieveClassical.lean` |
| `windowsExist` | `PartIV.Sieve.WindowsExist K` | `nc:eq:Ppr`, first formula (Hecke: the split primes with a principal prime above them have divergent `∑ 1/N𝔭`) | `PartIV/SieveWindow.lean` |
| `unitNormsWild` | `PartIV.NKLevel.UnitNormsWild K` | (LC) of `part3.tex` at the ramified primes above 2, at finite level | `PartIV/NKLevelTame.lean` |

The fields of `EQ.EQLiterature K` (all defined in `PartIV/EQClassical.lean`):

| field | statement | paper |
|---|---|---|
| `delange` | `EQ.Delange` | (D), Delange's Tauberian theorem |
| `heckeF`, `heckeK` | `EQ.HeckeL K.F`, `EQ.HeckeL K.K` | (H), `L(s, υ)` entire, no zero on `Re s = 1` |
| `zetaF`, `zetaK` | `EQ.HeckeZeta K.F`, `EQ.HeckeZeta K.K` | (H), `ζ_k`: simple pole at 1, no zero on `Re s = 1` |
| `hasse` | `EQ.HasseNormTheorem K` | (N), Hasse's norm theorem for `K/F` |
| `symbols` | `EQ.LocalSymbols K` | (N) with (LC), the local symbols at the finite places |
| `product` | `EQ.SymbolProductFormula K` | (N), product formula |
| `weakApprox` | `EQ.WeakApproximation K` | (WA) |
| `charExt` | `EQ.CharacterExtension` | (P), extension of characters (Pontryagin) |
| `charDense` | `EQ.CharactersDense` | (SW), characters are dense in `C(G)`, `G` compact abelian |

### A6. (P) Part IV, for each field `K` other than `ℚ(i)`, `ℚ(ω)`:
###     `PartIV.Asm.PartIVPaperSteps K` (`PartIV/AsmMain.lean`), 14 fields.
###     "∀ 𝔞" means: for every nonzero fractional ideal `𝔞` of `K`.

| field | statement | paper | defined in |
|---|---|---|---|
| `limitStep` | ∀ 𝔞, `PartIV.LimitStep K 𝔞 (Geo.balConst K)` | Steps 1 to 3 of the proof of `nc:prop:limit` (from `nc:thm:E`, `nc:prop:F`, `nc:lem:T`, `nc:lem:red`, `nc:lem:orbit`, `nc:lem:fibreprops`(b),(c), the box count) | `PartIV/SettingMain.lean` |
| `nkinfAdelic` | ∀ 𝔞, `PartIV.Arch.NKinfAdelicStep K 𝔞` | `nc:thm:NKinf`, the finite places: from the finite levels (`cm:thm:NK`) to `𝔞̂`, `𝔫̂₀` | `PartIV/ArchNKinf.lean` |
| `eqStep1` | ∀ 𝔞, `PartIV.EQ.Step1 K 𝔞` | Step 1 of the proof of `nc:thm:EQ`, with `nc:lem:localnorms`, `nc:lem:hasse`, `nc:lem:char`, `nc:lem:dirichlet`, `nc:lem:weak`, `nc:lem:G0`, `nc:lem:cellmeasure`, `nc:prop:onecell` | `PartIV/EQFinal.lean` |
| `eqStep2` | ∀ 𝔞, `PartIV.EQ.Step2 K 𝔞` | Step 2 of the proof of `nc:thm:EQ` (`nc:lem:integral`, `nc:eq:group`, `nc:lem:G0`(c)) | `PartIV/EQFinal.lean` |
| `lemmaRBalanced` | ∀ 𝔞, `PartIV.Sieve.LemmaRBalanced K 𝔞 (Geo.balConst K)` | `nc:lem:R` for balanced radii (= the proof of `cm:lem:R`) | `PartIV/SieveEquiv.lean` |
| `fibreMajorant` | ∀ 𝔞, ∃ `CG ≥ 0`, `PartIV.Sieve.FibreMajorant K 𝔞 CG` | `nc:lem:fibre`(c) (Lemma G), form `nc:eq:majorant` | `PartIV/SieveClassical.lean` |
| `lemmaX` | ∀ 𝔞, `PartIV.Sieve.LemmaX K 𝔞 (2 * Geo.logConst K.K)` | `nc:lem:X` | `PartIV/SieveWindow.lean` |
| `haarOneNeZero` | `PartIV.FibM.HaarOneNeZero K` | Section `nc:sub:fibre`, "The measure on the norm one group" (existence of `Haar¹`; uses `nc:lem:U1`(b)) | `PartIV/FibMeasure.lean` |
| `fibrePropsAFin` | ∀ 𝔞, `PartIV.FibM.FibrePropsAFin K 𝔞` | `nc:lem:fibreprops`(a) at the finite places (`cm:lem:fibreprops`(a), `cm:lem:local`(e)) | `PartIV/FibMeasure.lean` |
| `regularAE` | ∀ 𝔞, `PartIV.FibN.RegularAE K 𝔞` | after `nc:eq:sigmabox`: the complement of `𝒟_Ψ` is a null set (`cm:lem:local`(d)) | `PartIV/FibPropN.lean` |
| `normSetOpen` | ∀ 𝔞, `PartIV.FibP.NormSetOpen K 𝔞` | `cm:lem:local` (the regular local norms are an open set), used in `nc:lem:fibreprops`(c) | `PartIV/FibProps.lean` |
| `sigmaLocMap` | ∀ 𝔞, `PartIV.FibP.SigmaLocMap K 𝔞` | the local step of `cm:lem:fibreprops`(c) (`part3.tex`, lines 1274-1281) | `PartIV/FibProps.lean` |
| `propFTypical` | ∀ 𝔞, `PartIV.FibF.PropFTypical K 𝔞` | Steps 1 to 6 of the proof of `nc:prop:F` | `PartIV/FibPropF.lean` |
| `propFExceptional` | ∀ 𝔞, `PartIV.FibF.PropFExceptional K 𝔞` | Step 7 of the proof of `nc:prop:F` | `PartIV/FibPropF.lean` |

`Geo.balConst K = exp (Geo.logConst K.K)` is the constant of `nc:eq:balanced` proved in
`PartIV/GeoBalancing.lean`. `limitStep`, `nkinfAdelic`, `eqStep1`, `eqStep2` are implications
(their premises are proved or are in the list); the other ten are plain statements.

## B. Further hypotheses of the final theorems (Part I)

| hypothesis | used in | paper | defined in |
|---|---|---|---|
| `GoelHypothesis` | Theorem D, Corollary E | Hypothesis `qr:hyp:G` (Goel, Theorem 6.1) | `Inputs.lean` |
| `PriceHypothesis` | Theorem C, Corollary E on Hypothesis P | Hypothesis `qr:hyp:P` (Price's manuscript) | `Price.lean` |
| (L) `PartI.BernaysTheorem` | upper bounds, exact-`k` construction | Bernays 1912, constant `(π/(2√3)) c_△` | `PartI/Lattice.lean` |

Landau's theorem for `ℤ[i]`, which Theorem D and Corollary E also use, is the field
`gauss.landau` of A2.

## What is proved from this (all in Lean, no `sorry`)

Everything else: Part II for `ℤ[i]` and `ℤ[ω]`; in Part III the reduction to the two quadratic
fields, the gap (CM and non-CM cases, the regulator bounds); in Part IV the two-set
inequalities, `nc:thm:NKinf` at finite level in every signature, `cm:thm:NK` at finite level
(up to `UnitNormsWild`), balancing, the box count, Step 0, the orbit count, Lemma `nc:lem:red`,
Lemma `nc:lem:count`, Theorem `nc:thm:E` (from the listed steps), Lemma `nc:lem:T` and Step 3 of
`nc:thm:EQ`, `nc:lem:fibreprops`(b) and the archimedean halves of (a), (c), Proposition
`nc:prop:N` (from the listed steps), the reduction of `nc:prop:F` to its two halves, and the
last step of the proof of `nc:thm:main`; Part I (Theorems C, D, Corollary E from the inputs).

Not used anywhere: `PartIV.EQ.LocalBridge`, `EQ.HasseIntegral`, `OddRam` (`nc:lem:oddram`),
`PartIII.NonCM.PackingRegulator`/`MinkowskiRegulator` (both proved).
-/

namespace ArithmeticRigidity

open PartII Complex

/-- **(L) The four statements of the literature used for the gap** `κ_K ≥ 1.066`
(Theorem `qr:thm:gap` (b), (c)); see `PartIII/GapAll.lean`. -/
structure GapLiterature : Prop where
  chevalley : PartIII.NonCM.ChevalleyAmbiguous
  xi : PartIII.NonCM.XiMonotone
  zetaTwo : PartIII.NonCM.DedekindZetaTwoLe
  dedekind : PartIII.DedekindRamified

/-- **Everything that Theorems A and B rest on and that is not proved in Lean**: the
literature of Part II (`common`, `gauss`, `eis`), of the gap (`gap`) and of Part IV (`partIVLit`),
and the steps of Part IV that are not yet formalized (`partIVSteps`). The inventory is in the
header of this file. -/
structure Remaining : Prop where
  common : CommonLiterature
  gauss : GaussLiterature
  eis : EisLiterature
  gap : GapLiterature
  partIVLit : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm.PartIVLiterature K
  partIVSteps : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm.PartIVPaperSteps K

/-- Theorem `nc:thm:main` (lower bound) at every field other than `ℚ(ω)`, `ℚ(i)`. -/
theorem ncMainAt_of_remaining
    (hL : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm.PartIVLiterature K)
    (hP : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm.PartIVPaperSteps K) :
    ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIII.NcMainAt K :=
  fun K h1 h2 => PartIV.Asm.ncMainAt_of_remaining K (hL K h1 h2) (hP K h1 h2)

/-- The statement `OtherFields` of `Summary.lean` (Parts III and IV) from the gap literature
and the remaining statements of Part IV. -/
theorem otherFields_of_remaining (g : GapLiterature)
    (hL : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm.PartIVLiterature K)
    (hP : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm.PartIVPaperSteps K) : OtherFields :=
  PartIII.otherFields g.chevalley g.xi g.zetaTwo g.dedekind (ncMainAt_of_remaining hL hP)

/-- **Theorems A and B** (`qr:thm:MSall`, `qr:thm:gap`): the three inputs of the rigidity
theorems of Part I, for the function `κ = PartIII.kappaMin`, from the complete list of
remaining hypotheses. -/
theorem inputs_of_remaining' (c : CommonLiterature) (e : EisLiterature) (g : GaussLiterature)
    (gap : GapLiterature)
    (hL : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm.PartIVLiterature K)
    (hP : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm.PartIVPaperSteps K) :
    DenseSubsetBound PartIII.kappaMin ∧ DenseSubsetBoundGeneral PartIII.kappaMin ∧
      Gap PartIII.kappaMin :=
  inputs_of_literature_and_other_fields c g e (otherFields_of_remaining gap hL hP)

/-- The same, with the hypotheses in one structure. -/
theorem inputs_of_remaining (h : Remaining) :
    DenseSubsetBound PartIII.kappaMin ∧ DenseSubsetBoundGeneral PartIII.kappaMin ∧
      Gap PartIII.kappaMin :=
  inputs_of_remaining' h.common h.eis h.gauss h.gap h.partIVLit h.partIVSteps

/-! ## The final theorems of Part I from the complete list -/

/-- **Theorem C** (rigidity below `0.9 c_□` on Hypothesis P). -/
theorem theoremC_of_remaining (h : Remaining) (hP : PriceHypothesis) :
    RigidityBelow' (0.9 * cSq) :=
  PriceDeduction.theoremC_of_inputs hP _ (inputs_of_remaining h).2.1 (inputs_of_remaining h).2.2

/-- **Theorem D** (`qr:thm:introD`), the rigidity statement: on Hypothesis G, rigidity for
every `c < c_□`. -/
theorem theoremD_of_remaining (h : Remaining) (hG : GoelHypothesis) : RigidityBelow cSq :=
  theoremD_of_inputs hG _ (inputs_of_remaining h).1 (inputs_of_remaining h).2.2

/-- **Theorem D** (`qr:thm:introD`), the statements about constants
(`PartI.theoremD_full_of_inputs`): rigidity below `c_□`; `c_□` is sharp; both bounds for
`min_{|P| = n} D(P)`; both bounds for `g(k)`. -/
theorem theoremD_full_of_remaining (h : Remaining) (hG : GoelHypothesis)
    (hBer : PartI.BernaysTheorem) :
    RigidityBelow cSq ∧
    (∀ c' : ℝ, cSq < c' → ¬ RigidityBelow c') ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card →
      (cTri - ε) * P.card / Real.sqrt (Real.log P.card) ≤ D P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ P : Finset ℂ, P.card = n ∧
      (D P : ℝ) ≤ (cTri + ε) * n / Real.sqrt (Real.log n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (P.card : ℝ) ≤ (1 / cTri + ε) * k * Real.sqrt (Real.log k)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ Q : Finset ℂ, D Q = k ∧
      (1 / cTri - ε) * k * Real.sqrt (Real.log k) ≤ Q.card) :=
  PartI.theoremD_full_of_inputs hG _ (inputs_of_remaining h).1 (inputs_of_remaining h).2.2 hBer
    h.gauss.landau

/-- **Theorem `qr:thm:spectrum`** for `κ = PartIII.kappaMin`. -/
theorem spectrum_of_remaining (h : Remaining) (hG : GoelHypothesis) {c : ℝ} (hc0 : 0 < c) :
    ∃ 𝒦 : Set CField, 𝒦.Finite ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (n₀ : ℕ) (M : ℝ),
      ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
        ∃ K ∈ 𝒦, PartIII.kappaMin K ≤ c ∧ ∃ a b : ℂ, a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ K.K) ∧
          ∃ S ⊆ P, (1 - ε) * P.card ≤ S.card ∧
            ∀ z ∈ S, a * z + b ∈ intBox K.K (M * (P.card : ℝ) ^ (1 / (K.degree : ℝ))) :=
  PartI.spectrum_of_inputs hG _ (inputs_of_remaining h).1 hc0

/-- **Corollary `qr:cor:sharpconstant`(a)**: below `1.066` the field is `ℚ(ω)` or `ℚ(i)`. -/
theorem two_fields_of_remaining (h : Remaining) (hG : GoelHypothesis) {c : ℝ}
    (hc : c < 1.066) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
      ∃ a b : ℂ, a ≠ 0 ∧ ((∀ z ∈ P, a * z + b ∈ Qω) ∨ (∀ z ∈ P, a * z + b ∈ Qi)) :=
  PartI.two_fields_of_inputs hG _ (inputs_of_remaining h).1 (inputs_of_remaining h).2.2 hc

/-- **Corollary E** (`qr:cor:introE`, `qr:cor:exactk`) on Hypothesis G, all statements
(`PartI.corollaryE_full_of_inputs`). -/
theorem corollaryE_full_of_remaining (h : Remaining) (hG : GoelHypothesis)
    (hBer : PartI.BernaysTheorem) :
    (∀ ϑ : ℝ, cTri / cSq < ϑ → PartI.CorollaryEMain ϑ) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P = k ∧
        ∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) ∧
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P ≤ k ∧
        ∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card)) ∧
    (∀ ϑ : ℝ, ϑ < cTri / cSq → ¬ PartI.CorollaryEMain ϑ) :=
  PartI.corollaryE_full_of_inputs hG _ (inputs_of_remaining h).1 (inputs_of_remaining h).2.2
    hBer h.gauss.landau

/-- **Corollary E on Hypothesis P** (`PartI.corollaryE_price_full_of_inputs`). -/
theorem corollaryE_price_full_of_remaining (h : Remaining) (hP : PriceHypothesis)
    (hBer : PartI.BernaysTheorem) :
    (∀ ϑ : ℝ, cTri / (0.9 * cSq) < ϑ → PartI.CorollaryEMain ϑ) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P = k ∧
        ∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) ∧
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P ≤ k ∧
        ∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card)) :=
  PartI.corollaryE_price_full_of_inputs hP _ (inputs_of_remaining h).2.1
    (inputs_of_remaining h).2.2 hBer

end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity
#print axioms ncMainAt_of_remaining
#print axioms otherFields_of_remaining
#print axioms inputs_of_remaining'
#print axioms inputs_of_remaining
#print axioms theoremC_of_remaining
#print axioms theoremD_of_remaining
#print axioms theoremD_full_of_remaining
#print axioms spectrum_of_remaining
#print axioms two_fields_of_remaining
#print axioms corollaryE_full_of_remaining
#print axioms corollaryE_price_full_of_remaining
end AxiomCheck
