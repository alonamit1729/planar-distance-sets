import ArithmeticRigidity.PartIV.AsmSummary
import ArithmeticRigidity.PartIV.Asm2Main

/-!
# The whole paper from the statements that remain unproved: the inventory after round twelve

This file states the results of the paper (Theorems A, B, C, D, Corollary E) as deductions
from one structure of hypotheses, `Asm2.Remaining2`, which lists every statement that is used
and not proved in Lean. Each is a `def … : Prop` (or a `structure` of such) in the file named
below. Nothing else is assumed: `#print axioms` of every theorem of this file gives
`propext`, `Classical.choice`, `Quot.sound` (checked at the end of the file).
It replaces the inventory of `AsmSummary.lean` (round eleven); sections A1 to A4 and B are
unchanged, A5 and A6 are new.

(L) = a statement of the literature. (P) = a step of our paper that is not yet formalized.

## A. Hypotheses of `Asm2.inputs_of_remaining` (Theorems A and B: `DenseSubsetBound κ`,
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

### A4. (L) The gap `κ_K ≥ 1.066` (Theorem `qr:thm:gap` (b), (c)): `GapLiterature` (`PartIV/AsmSummary.lean`), 4

| field | statement | paper | defined in |
|---|---|---|---|
| `chevalley` | `PartIII.NonCM.ChevalleyAmbiguous` | (Ch), ambiguous class number formula | `PartIII/GapNonCM.lean` |
| `xi` | `PartIII.NonCM.XiMonotone` | (Ξ), `ξ_F(1) ≤ ξ_F(2)` | `PartIII/GapNonCM.lean` |
| `zetaTwo` | `PartIII.NonCM.DedekindZetaTwoLe` | `ζ_F(2) ≤ ζ(2)^{[F:ℚ]}` | `PartIII/GapNonCM.lean` |
| `dedekind` | `PartIII.DedekindRamified` | Dedekind's discriminant theorem (ramified primes divide `𝔡`) | `PartIII/GapCM.lean` |

### A5. (L) Part IV, for each field `K` other than `ℚ(i)`, `ℚ(ω)`:
###     `PartIV.Asm2.PartIVLiterature2 K` (`PartIV/Asm2Main.lean`), 5 fields

| field | statement | paper | defined in | meaning |
|---|---|---|---|---|
| `eq` | `PartIV.EQ.EQLiterature K` (11 statements, next table) | Section `nc:sub:cited` | `PartIV/EQFinal.lean` | the cited theorems of Section `nc:sec:EQ` |
| `splitMertens` | `PartIV.Sieve.SplitMertens K` | `nc:eq:Ppr`, second formula | `PartIV/SieveClassical.lean` | `∑_{𝔭 split, N𝔭 ≤ y} 1/N𝔭 = ½ log log y + O_K(1)` for `y ≥ 3` |
| `windowsExist` | `PartIV.Sieve.WindowsExist K` | `nc:eq:Ppr`, first formula (Hecke) | `PartIV/SieveWindow.lean` | for every `P₁ ≥ 5` and `ϰ₀` there is a window with this `P₁` and mass `ϰ ≥ ϰ₀` |
| `vLower` | `PartIV.LemR.VLower K` | `cm:eq:Vlower` (Mertens for `ℚ`) | `PartIV/LemRSieve.lean` | `V_𝒬 ≥ c (log 2z)^{-[K:ℚ]}` if all primes of `𝒬` have norm `≤ z` |
| `blockMertens` | `PartIV.LemR.BlockMertens K` | proof of `cm:lem:splitsieve`, "The quantities `G_j` and `V_j`" (Mertens for `ℚ`) | `PartIV/LemRParams.lean` | there are `w₀ ≥ 4`, `G`, `N₀`: at most `N₀` primes of `F` have norm `< w₀`, and `∑ 1/N𝔭 ≤ G` over primes of `F` with norm in `[w, w²]`, `w ≥ w₀` |

The fields of `EQ.EQLiterature K` (all defined in `PartIV/EQClassical.lean`). The structure is
used only as the premise of the two (P) steps `oneCell`, `integralB` of A6:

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
###     `PartIV.Asm2.PartIVPaperSteps2 K` (`PartIV/Asm2Main.lean`), 8 fields.
###     "∀ 𝔞" means: for every nonzero fractional ideal `𝔞` of `K`.

| field | statement | paper | defined in | meaning |
|---|---|---|---|---|
| `normClassCount` | `PartIV.Adl.NormClassCount K` | `nc:lem:localnorms` (measures), upper bound, at finite level | `PartIV/AdlCount.lean` | for every rational prime `p` and `ε > 0` there is `j` with `#N(𝒪_K/p^j) ≤ (∏_{v ∣ p} d_v + ε) #(𝒪_F/p^j)`, `d_v = 1, q_v/(q_v+1), 1/2` (split, inert, ramified) |
| `dichotomy` | ∀ 𝔞, `PartIV.LemR.Dichotomy K 𝔞 (Geo.balConst K)` | `cm:lem:dich` (item 3 of the proof of `nc:lem:R`) | `PartIV/LemRMinor.lean` | for balanced radii and every `φ`: the type I sums over `N𝔠 ≤ D₀ 𝓎^{1/(4[K:ℚ])}` are `≤ C 𝓎/(log 𝓎)^{[K:ℚ]+1}`, or `φ` is in case (II) (close to `t ∈ K` of small conductor) |
| `caseII` | ∀ 𝔞, `PartIV.LemR.CaseII K 𝔞 (Geo.balConst K)` | items 5, 6, 7 of the proof of `nc:lem:R` | `PartIV/LemRMinor.lean` | `nc:eq:R2` for balanced radii and `φ` outside the major arcs in case (II) |
| `oneCell` | ∀ 𝔞, `EQ.EQLiterature K → PartIV.EQS.OneCell K 𝔞` | `nc:prop:onecell` | `PartIV/EQSCells.lean` | the norms in `λ𝒟` in one residue class mod `m^N 𝔫₀` outside the tail number `(𝗇(C) Leb(𝒟) + o(1)) (β_K/covol 𝔫₀) 𝒶(λ^g)` |
| `integralB` | `EQ.EQLiterature K → PartIV.EQS.IntegralB K` | `nc:lem:integral`(b) | `PartIV/EQSExc.lean` | for `γ ≠ 1` in `𝒢` and `n ≥ 0`: `#{𝔪 ∈ S : N𝔪 ≤ y, 𝗉_γ(𝔪) < n} ≤ C y (log(2+y))^{-1/2-1/(4|𝒢|)}` |
| `withinPattern` | ∀ 𝔞, `PartIV.PF.WithinPattern K 𝔞` | Steps 1, 3, 4, 5 (`nc:eq:xiavg`) and the first half of Step 6 of the proof of `nc:prop:F` | `PartIV/PFTypical.lean` | for typical `ν` the orbits of one pattern `π` are equidistributed: the average of `H` over `Φ^π_ν` is within `ε` of the orbit integral `I_π` |
| `patternCount` | ∀ 𝔞, `PartIV.PF.PatternCount K 𝔞` | `nc:eq:patterns` (Steps 2, 3, 5 of the proof of `nc:prop:F`) | `PartIV/PFTypical.lean` | for typical `ν` every pattern that occurs has the same share of the orbits: `| |Φ^π_ν/U¹|/r_*(ν) - 1/n_π | ≤ η/n_π` |
| `patternAverage` | ∀ 𝔞, `PartIV.PF.PatternAverage K 𝔞` | second half of Step 6 of the proof of `nc:prop:F` (`nc:eq:sigmabox`, Definition `nc:def:fibre`) | `PartIV/PFTypical.lean` | `I_π` depends only on the pattern, is bounded, and its average over the patterns is `Ψ_H(t_R(ν), ν)` |

`Geo.balConst K = exp (Geo.logConst K.K)` is the constant of `nc:eq:balanced` proved in
`PartIV/GeoBalancing.lean`. `oneCell` and `integralB` are implications from the cited theorems
(A5, `eq`); the other six are plain statements.

Proved outright since `AsmSummary.lean` and therefore no longer in the list:
(L) `NKLevel.UnitNormsWild`; (P) `LimitStep`, `Sieve.FibreMajorant` (Lemma G),
`FibM.HaarOneNeZero`, `FibM.FibrePropsAFin`, `FibN.RegularAE`, `FibP.NormSetOpen`,
`FibP.SigmaLocMap`, `EQS.RangePos`, `LemR.SplitPair` (`PartIV/Asm2Split.lean`).
Proved from entries of the list: `Sieve.LemmaX` (from `splitMertens`), `LemR.SplitSieve` (from
`blockMertens`), `Sieve.LemmaRBalanced` and `LemmaR` (from `blockMertens`, `vLower`, `dichotomy`,
`caseII`), `FibF.PropFExceptional` (from Lemma R and `splitMertens`), `FibF.PropFTypical` (from
`withinPattern`, `patternCount`, `patternAverage`), `EQ.Step1`, `EQ.Step2` (from `oneCell`,
`integralB`), `Arch.NKinfAdelicStep` (from `normClassCount`).

### A7. Literature inside the (P) entries of A6

Three (P) entries are steps of the paper whose proofs in the paper themselves cite the
literature. A proof of them in Lean will therefore need (L) hypotheses; these are the cited
theorems of Section `nc:sub:cited` (in A5 they occur only as the premise of `oneCell`,
`integralB`) or the following:

| entry | literature its proof in the paper uses | source |
|---|---|---|
| `normClassCount` | at ramified `𝔭 ∣ 2` only: the norms of the units of `𝒪_{K,v}` have index at least 2 in `𝒪_v^×` (local class field theory, (LC)); split, inert and odd ramified primes need none | header of `PartIV/AdlCount.lean` |
| `withinPattern` | (H) for the Grössencharacters `ψ'` of `K` with arbitrary infinity type (`nc:eq:Ppsi`); (WA) and Hilbert 90; (P), (SW) | header of `PartIV/PFTypical.lean` |
| `patternCount` | (H) for the characters of `𝒢^{(M)}` | header of `PartIV/PFTypical.lean` |

`dichotomy`, `caseII`, `patternAverage` cite nothing. So the count "(P): 8" below counts
statements of the paper, not statements that are free of literature.

## B. Further hypotheses of the final theorems (Part I)

| hypothesis | used in | paper | defined in |
|---|---|---|---|
| `GoelHypothesis` | Theorem D, Corollary E | Hypothesis `qr:hyp:G` (Goel, Theorem 6.1) | `Inputs.lean` |
| `PriceHypothesis` | Theorem C, Corollary E on Hypothesis P | Hypothesis `qr:hyp:P` (Price's manuscript) | `Price.lean` |
| (L) `PartI.BernaysTheorem` | upper bounds, exact-`k` construction | Bernays 1912, constant `(π/(2√3)) c_△` | `PartI/Lattice.lean` |

Landau's theorem for `ℤ[i]`, which Theorem D and Corollary E also use, is the field
`gauss.landau` of A2.

## Count

(L): 3 + 6 + 6 + 4 statements in A1 to A4, and 11 + 4 = 15 for each field `K` in A5; Bernays'
theorem in B. (P): 8 for each field `K` in A6. Hypotheses G and P (B) are neither.
-/

namespace ArithmeticRigidity
namespace Asm2

open PartII Complex

/-- **Everything that Theorems A and B rest on and that is not proved in Lean** (after round
twelve): the literature of Part II (`common`, `gauss`, `eis`), of the gap (`gap`) and of Part IV
(`partIVLit`), and the steps of Part IV that are not yet formalized (`partIVSteps`). The
inventory is in the header of this file. -/
structure Remaining2 : Prop where
  common : CommonLiterature
  gauss : GaussLiterature
  eis : EisLiterature
  gap : GapLiterature
  partIVLit : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm2.PartIVLiterature2 K
  partIVSteps : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm2.PartIVPaperSteps2 K

/-- Theorem `nc:thm:main` (lower bound) at every field other than `ℚ(ω)`, `ℚ(i)`. -/
theorem ncMainAt_of_remaining
    (hL : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm2.PartIVLiterature2 K)
    (hP : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm2.PartIVPaperSteps2 K) :
    ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIII.NcMainAt K :=
  fun K h1 h2 => PartIV.Asm2.ncMainAt_of_remaining K (hL K h1 h2) (hP K h1 h2)

/-- The statement `OtherFields` of `Summary.lean` (Parts III and IV) from the gap literature
and the remaining statements of Part IV. -/
theorem otherFields_of_remaining (g : GapLiterature)
    (hL : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm2.PartIVLiterature2 K)
    (hP : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm2.PartIVPaperSteps2 K) : OtherFields :=
  PartIII.otherFields g.chevalley g.xi g.zetaTwo g.dedekind (ncMainAt_of_remaining hL hP)

/-- **Theorems A and B** (`qr:thm:MSall`, `qr:thm:gap`): the three inputs of the rigidity
theorems of Part I, for the function `κ = PartIII.kappaMin`, from the complete list of
remaining hypotheses. -/
theorem inputs_of_remaining' (c : CommonLiterature) (e : EisLiterature) (g : GaussLiterature)
    (gap : GapLiterature)
    (hL : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm2.PartIVLiterature2 K)
    (hP : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm2.PartIVPaperSteps2 K) :
    DenseSubsetBound PartIII.kappaMin ∧ DenseSubsetBoundGeneral PartIII.kappaMin ∧
      Gap PartIII.kappaMin :=
  inputs_of_literature_and_other_fields c g e (otherFields_of_remaining gap hL hP)

/-- The same, with the hypotheses in one structure. -/
theorem inputs_of_remaining (h : Remaining2) :
    DenseSubsetBound PartIII.kappaMin ∧ DenseSubsetBoundGeneral PartIII.kappaMin ∧
      Gap PartIII.kappaMin :=
  inputs_of_remaining' h.common h.eis h.gauss h.gap h.partIVLit h.partIVSteps

/-! ## The final theorems of Part I from the complete list -/

/-- **Theorem C** (rigidity below `0.9 c_□` on Hypothesis P). -/
theorem theoremC_of_remaining (h : Remaining2) (hP : PriceHypothesis) :
    RigidityBelow' (0.9 * cSq) :=
  PriceDeduction.theoremC_of_inputs hP _ (inputs_of_remaining h).2.1 (inputs_of_remaining h).2.2

/-- **Theorem D** (`qr:thm:introD`), the rigidity statement: on Hypothesis G, rigidity for
every `c < c_□`. -/
theorem theoremD_of_remaining (h : Remaining2) (hG : GoelHypothesis) : RigidityBelow cSq :=
  theoremD_of_inputs hG _ (inputs_of_remaining h).1 (inputs_of_remaining h).2.2

/-- **Theorem D** (`qr:thm:introD`), the statements about constants
(`PartI.theoremD_full_of_inputs`): rigidity below `c_□`; `c_□` is sharp; both bounds for
`min_{|P| = n} D(P)`; both bounds for `g(k)`. -/
theorem theoremD_full_of_remaining (h : Remaining2) (hG : GoelHypothesis)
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
theorem spectrum_of_remaining (h : Remaining2) (hG : GoelHypothesis) {c : ℝ} (hc0 : 0 < c) :
    ∃ 𝒦 : Set CField, 𝒦.Finite ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (n₀ : ℕ) (M : ℝ),
      ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
        ∃ K ∈ 𝒦, PartIII.kappaMin K ≤ c ∧ ∃ a b : ℂ, a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ K.K) ∧
          ∃ S ⊆ P, (1 - ε) * P.card ≤ S.card ∧
            ∀ z ∈ S, a * z + b ∈ intBox K.K (M * (P.card : ℝ) ^ (1 / (K.degree : ℝ))) :=
  PartI.spectrum_of_inputs hG _ (inputs_of_remaining h).1 hc0

/-- **Corollary `qr:cor:sharpconstant`(a)**: below `1.066` the field is `ℚ(ω)` or `ℚ(i)`. -/
theorem two_fields_of_remaining (h : Remaining2) (hG : GoelHypothesis) {c : ℝ}
    (hc : c < 1.066) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
      ∃ a b : ℂ, a ≠ 0 ∧ ((∀ z ∈ P, a * z + b ∈ Qω) ∨ (∀ z ∈ P, a * z + b ∈ Qi)) :=
  PartI.two_fields_of_inputs hG _ (inputs_of_remaining h).1 (inputs_of_remaining h).2.2 hc

/-- **Corollary E** (`qr:cor:introE`, `qr:cor:exactk`) on Hypothesis G, all statements
(`PartI.corollaryE_full_of_inputs`). -/
theorem corollaryE_full_of_remaining (h : Remaining2) (hG : GoelHypothesis)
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
theorem corollaryE_price_full_of_remaining (h : Remaining2) (hP : PriceHypothesis)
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

end Asm2
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity
#print axioms Asm2.ncMainAt_of_remaining
#print axioms Asm2.otherFields_of_remaining
#print axioms Asm2.inputs_of_remaining'
#print axioms Asm2.inputs_of_remaining
#print axioms Asm2.theoremC_of_remaining
#print axioms Asm2.theoremD_of_remaining
#print axioms Asm2.theoremD_full_of_remaining
#print axioms Asm2.spectrum_of_remaining
#print axioms Asm2.two_fields_of_remaining
#print axioms Asm2.corollaryE_full_of_remaining
#print axioms Asm2.corollaryE_price_full_of_remaining
end AxiomCheck
