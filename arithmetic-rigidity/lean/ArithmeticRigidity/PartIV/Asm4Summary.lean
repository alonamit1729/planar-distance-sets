import ArithmeticRigidity.PartIV.Asm3Summary
import ArithmeticRigidity.PartIV.Asm4Main

/-!
# Parts III and IV: status at the start of round fourteen (20 December 2026)

This file states the results of the paper (Theorems A, B, C, D, Corollary E, Theorem
`qr:thm:spectrum`, Corollary `qr:cor:sharpconstant`(a)) as deductions from one structure of
hypotheses, `Asm4.Remaining4`, which lists every statement that is used and not proved in Lean.
Each is a `def … : Prop` (or a `structure` of such) in the file named below. Nothing else is
assumed: `#print axioms` of every theorem of this file gives `propext`, `Classical.choice`,
`Quot.sound` (checked at the end of the file, together with every theorem named in Section C).
It replaces the inventory of `Asm3Summary.lean`: A1 to A4 and B are unchanged; A5 to A7 and C
take in the packages of round thirteen (`Hecke*`, `EQE*`, `EQLat*`, `EQW*`, `PFU*`, `PFX*`,
`PFO*`). The packages of round fourteen (`EQC*`, `EQN*`, `EQX*`, `EQT*`, `KDL*`, `KDG*`), which
work on the ten (P) statements of A6, are not used and not described here.

(L) = a statement of the literature. (P) = a step of our paper that is not yet formalized.
"∀ 𝔞" means: for every nonzero fractional ideal `𝔞` of `K`. Labels: `qr:` Part I, `ds:` Part II,
`cm:` Part III, `nc:` Part IV of the paper (`hexagon/part1.tex` … `part4.tex`).

## A. Hypotheses of `Asm4.inputs_of_remaining` (Theorems A and B: `DenseSubsetBound κ`,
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

(`prachar` follows from Delange's theorem, the statement of the field `eq.delange` of A5:
`PartII.Eis.pracharTheorem_of_delange` with `PartIV.EQ.delangeTauberianHalf_of_delange`
(`PartII/Eis/PracharFinal.lean`, `PartIV/DelangeHalf.lean`). Since 2 January 2027 the list of the
final theorems, `Asm5.Remaining5` (`PartIV/Asm5Main.lean`), leaves it out: its field `eis` is
`Asm5.EisLiterature5`, the five other statements of this table.)

### A4. (L) The gap `κ_K ≥ 1.066` (Theorem `qr:thm:gap` (b), (c)): `GapLiterature` (`PartIV/AsmSummary.lean`), 4

| field | statement | paper | defined in |
|---|---|---|---|
| `chevalley` | `PartIII.NonCM.ChevalleyAmbiguous` | (Ch), ambiguous class number formula | `PartIII/GapNonCM.lean` |
| `xi` | `PartIII.NonCM.XiMonotone` | (Ξ), `ξ_F(1) ≤ ξ_F(2)` | `PartIII/GapNonCM.lean` |
| `zetaTwo` | `PartIII.NonCM.DedekindZetaTwoLe` | `ζ_F(2) ≤ ζ(2)^{[F:ℚ]}` | `PartIII/GapNonCM.lean` |
| `dedekind` | `PartIII.DedekindRamified` | Dedekind's discriminant theorem (ramified primes divide `𝔡`) | `PartIII/GapCM.lean` |

### A5. (L) Part IV, for each field `K` other than `ℚ(i)`, `ℚ(ω)`:
###     `PartIV.Asm4.PartIVLiterature4 K` (`PartIV/Asm4Main.lean`), 2 fields

| field | statement | paper | defined in | meaning |
|---|---|---|---|---|
| `eq` | `PartIV.EQ.EQLiterature K` (11 statements, next table) | Section `nc:sub:cited`: (D), (H), (N), (WA), (P), (SW) | `PartIV/EQFinal.lean` | the cited theorems of Section `nc:sec:EQ` |
| `heckeMertens` | `PartIV.Hecke.HeckeMertensWeak K.K` | (M) and (H) of Section `nc:sub:cited` for `K`; (ii) is `nc:eq:PIT` after partial summation | `PartIV/HeckeStatement.lean` | (i) `∑_{𝔓 prime of K, N𝔓 ≤ y} 1/N𝔓 = log log y + O_K(1)` for `y ≥ 3` (Landau 1903; Rosen 1999); (ii) for an ideal `𝔪 ≠ 0` of `𝒪_K`, a Grössencharacter `υ` modulo `𝔪` (`EQ.IsGrossen`: `υ((α)) = ω_f(α) ω_∞(α)` for `α` prime to `𝔪`) that is not `𝔠 ↦ N𝔠^{it}` on the ideals prime to `𝔪`, and every `ε > 0`: `|∑_{N𝔓 ≤ y, 𝔓 ∤ 𝔪} υ(𝔓)/N𝔓| ≤ ε log log y + C_ε` for `y ≥ 3` (Hecke) |

(Until 2 January 2027 there was a third field, `compactAbelian`, the statement
`PartIV.PFU.CompactAbelianSeparates` (`PartIV/PFUDual.lean`): for a compact Hausdorff abelian
topological group `A` and `a ≠ 1` in `A` there is a continuous homomorphism `χ : A → S¹` with
`χ(a) ≠ 1`. It is now proved from the statement of `eq.charDense`
(`PFU.compactAbelianSeparates_of_charactersDense`, `PartIV/CharactersSeparate.lean`): a continuous
function that is 0 at `a` and 1 at `1` is within 1/3 of a combination of characters, which is
impossible if every character takes the same value at `a` and at `1`.)

`heckeMertens` replaces the four fields `mertensK`, `windowsExist`, `thickChar`, `heckeThick` of
`Asm3.PartIVLiterature3 K`: each is proved from it (`Hecke.mertensK`, `Hecke.windowsExist`,
`Hecke.thickChar`, `Hecke.heckeThick`; together `Hecke.consequences_of_weak`), by showing that
the character in question is a Grössencharacter and not a power of the norm. Part (ii) asks for
`o(log log y)` only, which is what the prime ideal theorem `nc:eq:PIT` in the form `o(y/log y)`
gives by partial summation: `Hecke.heckeMertensWeak_of_PIT` proves `HeckeMertensWeak k` from
(i) and `EQ.HeckePIT k`. (The bound `O(1)`, `Hecke.HeckeMertens`, is true and needs a remainder
term; no proof here uses it.) `PFW.Approx K 𝔞` (`nc:eq:approx`), which was (P), is proved
(`PFU.approx'`) from `PFU.CompactAbelianSeparates`, hence from `eq.charDense`.

The fields of `EQ.EQLiterature K` (all defined in `PartIV/EQClassical.lean`):

| field | statement | paper | used directly by a Lean proof |
|---|---|---|---|
| `delange` | `EQ.Delange` | (D), Delange's Tauberian theorem | yes (`EQI.integralB_of_primeSum`, `EQE.lemDirichlet`) |
| `heckeF` | `EQ.HeckeL K.F` | (H), `L(s, υ)` entire, no zero on `Re s = 1`, for `F` | yes (`EQE.lemDirichlet`, part (b)) |
| `zetaF` | `EQ.HeckeZeta K.F` | (H), `ζ_F`: simple pole at 1, no zero on `Re s = 1` | yes (`EQE.lemDirichlet`, part (c)) |
| `heckeK` | `EQ.HeckeL K.K` | (H) for `K` | yes (`EQE.primeSum`) |
| `zetaK` | `EQ.HeckeZeta K.K` | (H), `ζ_K` | yes (`EQE.d1Form`, `EQE.primeSum`, `EQE.lemDirichlet`) |
| `hasse` | `EQ.HasseNormTheorem K` | (N), Hasse's norm theorem for `K/F` | yes (`EQO.hasseA`) |
| `symbols` | `EQ.LocalSymbols K` | (N), the local symbols at the finite places | yes (`EQO.hasseA/B/C`, `locConst`, `etaRamSurj`) |
| `product` | `EQ.SymbolProductFormula K` | (N), product formula | yes (`EQO.hasseA/B/C`) |
| `weakApprox` | `EQ.WeakApproximation K` | (WA) | yes (`EQW.omegaDet`, in `EQW.lemWeak_of`) |
| `charExt` | `EQ.CharacterExtension` | (P), extension of characters (Pontryagin) | no |
| `charDense` | `EQ.CharactersDense` | (SW), characters are dense in `C(G)`, `G` compact abelian | yes (`PFU.compactAbelianSeparates_of_charactersDense`, for `PFU.approx'`) |

Found by `grep` for `.delange`, …, `.charDense` in `lean/ArithmeticRigidity` (the packages of
round fourteen excluded). Since `Asm3Summary.lean`, `heckeF`, `zetaF`, `heckeK`, `zetaK`,
`weakApprox` moved from "no" to "yes", and `charDense` did on 2 January 2027. "no" means: the field occurs only as part of the premise
`EQ.EQLiterature K` of (P) fields of A6 (`charExt` is what the paper uses for `lemChar` and
`tildeExists`, `charDense` for `weakTrunc` and `twistTrunc`; `EQW.riemann_of_characters`, the
abstract form of the passage from characters to Riemann integrable functions, is proved from
`EQ.CharactersDense`, and is not yet applied).

### A6. (P) Part IV, for each field `K` other than `ℚ(i)`, `ℚ(ω)`:
###     `PartIV.Asm4.PartIVPaperSteps4 K` (`PartIV/Asm4Main.lean`), 10 fields

"Lit" abbreviates the premise `EQ.EQLiterature K`. `EQO.LemHasseB K`, `EQO.LemHasseC K 𝔞`,
`EQO.LemDirichlet K` are theorems given Lit (`EQO.hasseB`, `EQO.hasseC`,
`EQE.lemDirichlet_of_literature`); as premises they add nothing to Lit.

| field | statement | paper | defined in | meaning |
|---|---|---|---|---|
| `lemChar` | Lit → `EQO.LemChar K` | Lemma `nc:lem:char` | `PartIV/EQOLemmas.lean` | (i) a local character `α` on a finite set `V'` of primes of `F` is `α(ν) = α_∞(ν) ξ((ν))`, `ξ` a character of `I_F`; (ii) if `υ((ν)) = α(ν) ω_∞(ν)` for `ν` prime to `V'`, then `υ` restricted to `I^{V'}` is a Grössencharacter, and if it is `N^{it}` then it is trivial, `ω_∞ = 1`, `α` unramified |
| `normIffEta` | ∀ 𝔞, Lit → `EQL.NormIffEta K 𝔞` | Lemma `nc:lem:localnorms`, the description of the sets `N(𝔞_v) ∖ {0}` (used in the proof of Lemma `nc:lem:cellmeasure`) | `PartIV/EQLatMeasure.lean` | for a rational prime `p` and `0 ≠ ν₀ ∈ 𝔫₀`: `ν₀ ∈ N(𝔞_p)` (the image of the norm on `𝔞 ⊗ ℤ_p`) if and only if, for every prime `v ∣ p` of `F`, `ν₀` is a local norm at `v` (`η_v(ν₀) = 1`) when `v` is ramified and `v(ν₀) - v(𝔫₀)` is even when `v` is inert |
| `tildeExists` | Lit → `EQW.TildeExists K` | proof of Lemma `nc:lem:weak` ("extend it to `I_F` by (P)") | `PartIV/EQWWeak.lean` | for a character `ω` of `𝕋_F` (a continuous character of `F_ℝ^×`, trivial on `ℝ_{>0}` and on the units) there is a character `υ` of `I_F` with `υ((a)) = ω(a)` for `0 ≠ a ∈ 𝒪_F` |
| `weakDich` | ∀ 𝔞, Lit → `EQO.LemHasseB K` → `EQO.LemHasseC K 𝔞` → `EQO.LemChar K` → `EQO.LemDirichlet K` → `EQW.WeakDich K` | the case distinction in the proof of Lemma `nc:lem:weak`(i) | `PartIV/EQWWeak.lean` | for `V`, `a`, a character `υ` of `I_F` and a character `ω` of `𝕋_F` with `υ((a)) = ω(a)`: `υ = 1`, or `r = 0` and `υ = χ`, or `∑_{𝔪 ∈ S_a, N𝔪 ≤ y} υ(𝔪) = o(y/√(log y))` |
| `chiSgn` | ∀ 𝔞, Lit → `EQO.LemHasseC K 𝔞` → `EQW.ChiSgn K` | Lemma `nc:lem:hasse`(c), first statement, in the form used in the proof of Lemma `nc:lem:weak` | `PartIV/EQWWeak.lean` | if `r = 0` (no ramified prime): `χ` (`EQO.chiF`) is a character of `I_F`, `sgn_E` (`EQO.sgnEinf`) is a continuous character of `F_ℝ^×`, and `χ((a)) = sgn_E(a)` for `0 ≠ a ∈ 𝒪_F` |
| `sgnNe` | `EQW.SgnNe K` | proof of Lemma `nc:lem:weak`(i): "The two cases are different, since `sgn_E ≠ 1`" | `PartIV/EQWWeak.lean` | if `r = 0`: there is `x ∈ F_ℝ^×` with `sgn_E(x) ≠ 1` (that is, `e ≥ 1`) |
| `weakTrunc` | ∀ 𝔞, Lit → `EQO.LemDirichlet K` → `EQO.LemWeak K 𝔞` → `EQW.WeakTrunc K 𝔞` | Step 3 of the proof of Proposition `nc:prop:onecell`: Lemma `nc:lem:weak`(i), (iii) for `f = G_1 1[ζ ≥ ζ₀]`, with `nc:eq:group` and Lemma `nc:lem:G0`(b) | `PartIV/EQWSteps.lean` | for a cell `𝒟` there is `c > 0` such that for every `ζ > 0` there is `I(ζ)` with `#{ν ∈ 𝔫₀ ∩ λ𝒟 : |N(ν/λ)| ≥ ζ, 𝔪_ν ∈ S_a} = (d_a b_K (1 + 1[r = 0]) I(ζ)/h + o(1)) y/√(log y)` and `#{ν ∈ 𝔫₀ ∩ λ𝒟 : |N(ν/λ)| ≥ ζ} = (ρ_F I(ζ)/h + o(1)) y`, `y = c λ^g` |
| `twistTrunc` | ∀ 𝔞, Lit → `EQO.LemChar K` → `EQO.LemDirichlet K` → `EQO.LemWeak K 𝔞` → `EQW.TwistTrunc K 𝔞` | Step 2 of the proof of Proposition `nc:prop:onecell`: Lemma `nc:lem:weak`(ii) for `f = G_{α_∞} 1[ζ ≥ ζ₀]`, with Lemma `nc:lem:char`(i) and `nc:eq:group` | `PartIV/EQWSteps.lean` | for a pair `(φ, J)` with neither `φ η_J` nor `φ η_{Ram ∖ J}` unramified and every `ζ > 0`: the part `|N(ν/λ)| ≥ ζ` of the twisted sum over a cell is `o(λ^g/√(log λ^g))` |
| `tailsZ` | ∀ 𝔞, Lit → `EQO.LemDirichlet K` → `EQW.TailsZ K 𝔞` | Lemma `nc:lem:G0`(a), (c) (the tails `ζ < ζ₀`), with `nc:eq:group` | `PartIV/EQWSteps.lean` | for a cell `𝒟` there is `δ(ζ) → 0` (`ζ → 0+`) with `#{ν ∈ 𝔫₀ ∩ λ𝒟 : |N(ν/λ)| < ζ, 𝔪_ν ∈ S_a} ≤ δ(ζ) λ^g/√(log λ^g)` and `#{ν ∈ 𝔫₀ ∩ λ𝒟 : |N(ν/λ)| < ζ} ≤ δ(ζ) λ^g` for large `λ` |
| `kapDense` | ∀ 𝔞, `PFX.KapDense K 𝔞` | Step 1, first claim, of the proof of `nc:prop:F` | `PartIV/PFXKappa.lean` | for every `M ≥ 1`: `κ(K^{1,(M)})` is dense in `Γ⁺ = K¹_ℝ × ∏_{p ∣ M} 𝒪¹_{K,p}` |

How they enter (`PartIV/Asm4Main.lean`): `lemChar` is a field of `EQO.Chain K 𝔞`; `normIffEta`
gives Lemma `nc:lem:cellmeasure` (`EQL.cellMeasureEq_of_normIffEta`); `tildeExists`, `weakDich`,
`chiSgn`, `sgnNe` give Lemma `nc:lem:weak` on characters (`EQW.lemWeak_of`); `weakTrunc`,
`tailsZ` give Step 3 (`EQW.step3Limits_of`); `twistTrunc`, `tailsZ` give Step 2
(`EQW.twistNegligible_of`); `kapDense` gives `nc:eq:xiavg` (`PFX.xiAvgStep_of_kapDense`).
`weakDich`, `chiSgn` do not depend on `𝔞`; they are quantified over `𝔞` because the premise
`EQO.LemHasseC K 𝔞` is. `EQW.WeakTrunc K 𝔞`, `EQW.TailsZ K 𝔞` have `𝔞 ≠ 0` as their own first
hypothesis. `sgnNe`, `kapDense` have no premise.

Gone from the list of `Asm3.PartIVPaperSteps3 K`: `lemDirichlet`, `d1Form`, `primeSum` (proved
from Lit), `latticeCount`, `unfold` (proved), `approx` (proved from (L) `charDense`),
`orbitsOccur` (proved from `heckeMertens`), `cellMeasure`, `lemWeak`, `step2`, `step3`,
`xiAvgStep` (reduced to the entries above).

### A7. Literature inside the (P) entries of A6

What the proof in the paper of each (P) entry cites, and what is already in Lean (from the
headers of the files named in A6 and the reports of round thirteen; a proof in Lean may need
fewer or other inputs):

| entry | literature and earlier results that its proof uses |
|---|---|
| `lemChar` | (P) extension of characters (Pontryagin), twice; (WA) weak approximation |
| `normIffEta` | (N)/(LC) in the form `EQ.LocalSymbols K` (the local norms at a ramified `v` contain `1 + 𝔭_v^f`; multiplicativity); approximation of local solutions (`EQS.exists_approx`, (WA) for `K`); the range of the `p`-adic norm map is closed (inside `EQL.normDensityGe`) |
| `tildeExists` | (P) `EQ.CharacterExtension` on the discrete group `I_F` (or: the class group is finite and the circle is divisible) |
| `weakDich` | Lemmas `nc:lem:char`(ii) (for `υ` and for `υχ`), `nc:lem:hasse`(b), (c) (hence (N)), `nc:lem:dirichlet`(b); "every ideal class contains ideals prime to `V`" |
| `chiSgn` | (N) through Lemma `nc:lem:hasse`(c) (`EQO.hasseC1` gives `χ((a)) = sgn_E(a)` for `EQO.sgnE`; missing are the multiplicativity of `EQO.chiF` and the bridge from `sgnE` to `sgnEinf`) |
| `sgnNe` | none (`K ⊄ ℝ`, so `F` has a Euclidean place) |
| `weakTrunc` | (SW) (from characters to bounded functions with null set of discontinuities; abstract form `EQW.riemann_of_characters`, proved from `EQ.CharactersDense`); Lemmas `nc:lem:weak`(i), (iii), `nc:lem:G0`(b), `nc:eq:group`. The convergence of `I(ζ)` as `ζ → 0` is not part of it (`EQW.trunc_limit`) |
| `twistTrunc` | (SW) (`EQW.riemann_twist_of_characters`); Lemmas `nc:lem:char`(i), (ii), `nc:lem:dirichlet`(b), `nc:lem:weak`(ii), `nc:lem:G0`(b), `nc:eq:group` |
| `tailsZ` | none beyond Lemma `nc:lem:dirichlet`(a), (c) (geometry of numbers; `EQS.tails` is the case `ζ₀ = 1`) |
| `kapDense` | (WA) for `K`; Hilbert 90 at the places above `M` and at infinity (`u ↦ τu/u` is onto `K¹_ℝ × ∏ K¹_v`) |

The gap recorded in `Asm3Summary.lean` (`EQ.HeckeZeta`, `EQ.HeckeL` assert no zero on
`Re s = 1` only) is closed: the absence of zeros for `Re s > 1` is proved from the Euler product
(`EQE.hecke_ne_zero`, `EQE.hecke_euler`), and the holomorphic logarithm near `Re s ≥ 1` is
`EQE.log_extend`.

## B. Further hypotheses of the final theorems (Part I)

| hypothesis | used in | paper | defined in |
|---|---|---|---|
| `GoelHypothesis` | Theorem D, Corollary E | Hypothesis `qr:hyp:G` (Goel, Theorem 6.1) | `Inputs.lean` |
| `PriceHypothesis` | Theorem C, Corollary E on Hypothesis P | Hypothesis `qr:hyp:P` (Price's manuscript) | `Price.lean` |
| (L) `PartI.BernaysTheorem` | upper bounds, exact-`k` construction | Bernays 1912, constant `(π/(2√3)) c_△` | `PartI/Lattice.lean` |

Landau's theorem for `ℤ[i]`, which Theorem D and Corollary E also use, is the field
`gauss.landau` of A2.

## Count

(L): 3 + 6 + 6 + 4 statements in A1 to A4, and 11 + 1 = 12 for each field `K` in A5 (13 until
2 January 2027, when `compactAbelian` was proved from `charDense`); Bernays' theorem in B. (P): 10 for each field
`K` in A6 (`sgnNe` and `kapDense` without premise, the other eight are implications from (L)
statements and from earlier lemmas of the same chain). Hypotheses G and P (B) are neither.

## C. Parts III and IV: what is proved

All names are relative to `ArithmeticRigidity`. Every theorem named here was checked with
`#print axioms` (end of this file): `propext`, `Classical.choice`, `Quot.sound` only. Rows marked
"(13)" are new since `Asm3Summary.lean` (packages of round thirteen).

### C1. Proved outright (no hypothesis (L) or (P)); `K : CField` arbitrary

Part IV, Sections 2 to 10 (the lower bound of Theorem `nc:thm:main`):

| theorem | paper |
|---|---|
| `PartIV.Arch.signatureAgrees`, `PartIII.NonCM.signature_facts`, `PartIII.finrank_K_eq` | Section `nc:sub:setting`: `[K:F] = 2`, the places of `K` over those of `F`, `r₁(K) = 2l`, `r₂(K) = e + 2s` |
| `PartIV.Geo.balancing` | `nc:eq:balanced` (balanced radii; Dirichlet's unit theorem) |
| `PartIV.Geo.boxCount` (`𝔞 ≠ 0`) | Section `nc:sub:reductions`: lattice points of `𝔞` in boxes |
| `PartIV.Geo.fibreFinite` | Lemma `nc:lem:fibre`(b): `Φ_ν` is a finite union of orbits of `U¹` |
| `PartIV.Geo.orbitCount` | Lemma `nc:lem:orbit`, in the form `nc:eq:Lc` |
| `PartIV.LemG.fibreMajorant` | Lemma `nc:lem:fibre`(c) (Lemma G, = `cm:lem:G`), form `nc:eq:majorant` |
| `PartIV.Sieve.reducedRep`, `PartIV.Sieve.windowReduced`, `PartIV.Sieve.orbitGen` | reduced representatives (`nc:eq:reducedsize`); the window factorisation with reduced representatives (Lemma `nc:lem:reduced`, `nc:eq:21`, `nc:eq:22`); Lemma `nc:lem:orbit` in the form `nc:eq:Lc` for arbitrary radii |
| `PartIV.Sieve.reductionLemma` | Lemma `nc:lem:red` (with Lemma `nc:lem:identity`) |
| `PartIV.Asm2.splitPair` | a split prime of `F` has two primes of `K` above it, each of norm `N𝔭` |
| `PartIV.Mert.blockMertens`, `PartIV.Mert.vLower` | proof of `cm:lem:splitsieve` ("The quantities `G_j` and `V_j`"); `cm:eq:Vlower` |
| `PartIV.Mert.splitSieve'` (`𝔞 ≠ 0`) | Lemma `cm:lem:splitsieve` (item 0 of the proof of `nc:lem:R`) |
| `PartIV.Mert.r1Balanced'` (`𝔞 ≠ 0`) | `nc:eq:R1` for balanced radii |
| `PartIV.Dich.reduced_basis`, `PartIV.Dich.one_lattice` | reduced bases of ideal lattices with their dual bases (in place of `cm:lem:lattice`(b)); Lemma `cm:lem:onelattice` (with `κ N𝔟 ≤ x(Y)`, see `DichMain.lean`, ISSUES 2) |
| `PartIV.Dich.dichotomy` (`𝔞 ≠ 0`) | Lemma `cm:lem:dich` (item 3 of the proof of `nc:lem:R`) |
| `PartIV.CaseII.classSums`, `archSum`, `ramanujanSum`, `PartIV.CaseII.caseII` (from `splitPair`, `splitSieve'`, `vLower`) | items 5, 6, 7 of the proof of `nc:lem:R` (case (II) of `nc:eq:R2`) |
| **`PartIV.Asm3.lemmaR`** (`𝔞 ≠ 0`) | **Lemma `nc:lem:R`** (Lemma R, all radii) |
| `PartIV.TwoSet.thm_twoset`, `PartIV.TwoSet.prop_geomean` (`twoSetEuclidean`, `twoSetLorentzian`, `twoSetComplex`) | Theorem `nc:lem:twoset` (a), (b), (c) with the equality cases; Proposition `nc:prop:geomean` |
| `PartIV.Arch.thm_NKinf_level` | Theorem `nc:thm:NKinf` at the infinite places, at a finite level |
| `PartIV.NKLevel.unitNormsInert`, `PartIV.NKLevel.unitNormsWild`, **`PartIV.NKLevel.normKneserLevel`** | (LC) at finite level (inert; ramified, tame and wild); **Theorem `cm:thm:NK`** for every `K/F` |
| `PartIV.NCC.normClassCount` | Lemma `nc:lem:localnorms` (= `cm:lem:local`(a)), measures, upper bound, at finite level |
| **`PartIV.NCC.normKneserInf`** (`𝔞 ≠ 0`), `PartIV.NCC.nkinfAdelicStep` | **Theorem `nc:thm:NKinf`** |
| `PartIV.HaarOne.haarOneNeZero` | Section `nc:sub:fibre`: existence of `Haar¹` on `K¹_ℝ` (with Lemma `nc:lem:U1`(b)) |
| `PartIV.Loc.regularAE`, `PartIV.Loc.normSetOpen`, `PartIV.Loc.fibrePropsAFin`, `PartIV.Loc.sigmaLocMap` | Lemma `cm:lem:local`(d), (e); Lemma `cm:lem:fibreprops`(a), (c), local steps |
| `PartIV.FibM.sigmaBoxFinite` | `nc:eq:sigmabox` (finiteness) |
| `PartIV.Asm3.fibrePropsA`, `PartIV.FibM.fibrePropsB`, `PartIV.Loc.fibrePropsC` | Lemma `nc:lem:fibreprops`(a), (b), (c) |
| **`PartIV.Asm3.propositionN`** (`𝔞 ≠ 0`) (`PartIV.Loc.propNStep`) | **Proposition `nc:prop:N`** |
| `PartIV.Geo.step0` (`𝔞 ≠ 0`) | Step 0 of the proof of Proposition `nc:prop:limit` |
| `PartIV.Lim.muHatStep`, `PartIV.Lim.step1`, `PartIV.Lim.limitStep` | Steps 1 to 3 of the proof of Proposition `nc:prop:limit` (`nc:eq:Hk`, `nc:eq:transfer`, Lemma `cm:lem:transfer`) |
| `PartIV.EQS.localBridge`, `PartIV.EQS.rangePos`, `PartIV.EQI.normLocallyConstant` | local norms: bridge to the adelic model, positive Haar measure, local constancy (for `nc:lem:cellmeasure`, Step 1 of `nc:thm:EQ`) |
| `PartIV.EQI.eulerFactor`, `PartIV.EQI.SNorm_eq_SPaper`, `PartIV.EQI.rankin` | proof of Lemma `nc:lem:integral`(b): the Euler product of the generating series, the set `S`, Rankin's trick |
| `PartIV.EQO.ramCount` | `|Ram| = r` |
| `PartIV.PFC.exists_K1_counts` | second claim of Step 1 of the proof of `nc:prop:F` (without weak approximation) |
| (13) `PartIV.EQL.latticeCount`, `PartIV.EQL.idealLattice_count`, `PartIV.EQL.covolume_n0` (`𝔞 ≠ 0`), `PartIV.EQL.absNorm_n0`, `PartIV.EQL.tendsto_real_of_nat` | Step 3 of the proof of `nc:prop:onecell`, "Comparing": `#(𝔫₀ ∩ λ𝒟) = (Leb(𝒟) + o(1)) λ^g/covol(𝔫₀)`; lattice points of an ideal lattice in real dilates of a bounded set with null frontier; `covol(𝔫₀)`; `N_{F/ℚ}(𝔫₀) = N_{K/ℚ}(𝔞)` |
| (13) `PartIV.EQL.localNorms` (`𝔞 ≠ 0`), `PartIV.EQL.normDensityGe`, `PartIV.EQL.qIdealCard`, `PartIV.EQL.card_units_quotient`, `PartIV.EQL.not_split_of_ram` | Lemma `nc:lem:localnorms`, the measures (`PartIV.LocalNorms K 𝔞` of `SettingStatements.lean`); `|G'|` (before Lemma `nc:lem:cellmeasure`); `#(𝒪_F/I)^× = N(I) ∏_{v ⊇ I} (1 - 1/Nv)` |
| (13) `PartIV.EQE.ideal_euler_exp`, `PartIV.EQE.hecke_euler`, `PartIV.EQE.hecke_ne_zero`, `PartIV.EQE.log_extend`, `PartIV.EQE.count_ideals`, `PartIV.EQE.absNorm_Pov`, `PartIV.EQE.inert_iff` | Euler products over ideals (for the proofs of Lemmas `nc:lem:dirichlet`, `nc:lem:integral`(b)); `L(s, υ) ≠ 0` for `Re s > 1`; holomorphic logarithm near `Re s ≥ 1`; `#{𝔪 : N𝔪 ≤ y} = (ρ_F + o(1)) y` (Lemma `nc:lem:dirichlet`(c), first half); norms of the primes of `K` above a non-split prime |
| (13) `PartIV.EQW.thetaChar_eq`, `PartIV.EQW.idealSum_theta`, `PartIV.EQW.trunc_limit` | `nc:eq:thetachar`, `nc:eq:mxi` (proof of Lemma `nc:lem:weak`); the limit `ζ₀ → 0` in Step 3 of `nc:prop:onecell` |
| (13) `PartIV.PFU.unfold`, `PartIV.PFU.GU_comm`, `PartIV.PFU.intC_char`, `PartIV.PFU.density` | `nc:eq:unfold` (Step 1 of the proof of `nc:prop:F`); `Γ⁺` is commutative; `∫_{Γ_nc} ξ = 0` for `ξ ≠ 1`; Stone–Weierstrass on a coset space (Step 4) |
| (13) `PartIV.PFX.kap_mul`, `PartIV.PFX.exists_extension`, `PartIV.PFX.psiExt_principal` | `κ` is multiplicative on `K^{1,(M)}`; extension of characters of subgroups of the ideal group; `ξ̃((s)) = ξ(κ(s))` (Step 5 of the proof of `nc:prop:F`) |
| (13) `PartIV.PFO.exists_approx`, `PartIV.PFO.orbitsOccur_of_patternsOccur` | Lemma `cm:lem:local`(e) as used in Step 6; "every family of local orbits occurs" from "every pattern occurs" |

Part IV, Section `nc:sec:kappa` (the constant `κ_K` for fields that are not CM), and the gap:

| theorem | paper |
|---|---|
| `PartIII.kappa_sq`, `PartIII.kappa_sq_classNumberForm` | the class number form of `κ_K²` (Lemma `qr:lem:51` for CM fields) |
| `PartIII.multipliable_eulerE`, `PartIII.eulerERamified` | the Euler product `E` converges |
| `PartIII.unitNormIndexCM` | the unit index step of Remark `qr:rem:shortgap` |
| `PartIII.quarticCyclotomicResidue` | `√d_F/ρ_F ≥ 3.5` for the real quadratic subfield `F` of a quartic CM field with `w ≥ 8` (`ℚ(ζ₈)`, `ℚ(ζ₅)`, `ℚ(ζ₁₂)`); used in the CM gap |
| `PartIII.Reg.rank_K_eq`, `PartIII.Reg.isZLattice_posLattice` | `rank 𝒪_K^× = rank 𝒪_F^× + |S|` (`|S| = l + s`); Lemma `nc:lem:U1`(a): `pos(U¹)` is a lattice of full rank |
| `PartIII.NonCM.unitNormIndexFinite`, `PartIII.Reg.regulator_relation` | Lemma `nc:lem:reg` (a) in part, (b) (as `≤`) |
| `PartIII.NonCM.one_le_prod_sub_one` | Lemma `nc:lem:avoid` |
| `PartIII.Reg.packingCovolume`, `PartIII.Reg.packingRegulator` | Theorem `nc:thm:packing` (with Lemma `nc:lem:vol`) |
| `PartIII.Reg.covolume_posLatticePlus_le`, `PartIII.Reg.avoid_plus` | Lemma `nc:lem:plus` (a), (b) |
| `PartIII.Reg.regOne_ge_minkowski`, `PartIII.Reg.minkowskiRegulator` | first part of the proof of Theorem `nc:thm:l1` (Minkowski) |

### C2. Proved from the literature of A4, A5 only (no (P) hypothesis)

| theorem | from | paper |
|---|---|---|
| `PartIII.gapOther` | A4 | Theorem `qr:thm:gap` (b), (c) with the constant `1.066`: `κ_K ≥ 1.066` for `K ≠ ℚ(ω), ℚ(i)` (CM fields: `PartIII.cmGap_of_four`, the first sentence of Theorem `qr:thm:C`, by the class number form, the genus bound from (Ch) and the residue bound from (Ξ), see `PartIII/GapCM*.lean`; fields that are not CM: Theorem `nc:thm:kappa` in the weak form `κ_K² ≥ 1.186`, `PartIII.NonCM.nonCMGapWeak_of` with `Reg.packingRegulator`, `Reg.minkowskiRegulator`) |
| `PartIII.NonCM.residueBound`, `PartIII.NonCM.kappa_sq_ge` | A4 (`xi`, `zetaTwo`) | Lemma `nc:lem:residue`, Proposition `nc:prop:23` |
| (13) `PartIV.Hecke.mertensK`, `PartIV.Hecke.splitMertens` | `heckeMertens` (i) | (M); `nc:eq:Ppr`, second formula |
| (13) `PartIV.Hecke.windowsExist` | `heckeMertens` | `nc:eq:Ppr`, first formula (windows of large mass exist) |
| (13) `PartIV.Hecke.charMertens`, `PartIV.Hecke.thickChar` | `heckeMertens` | `nc:eq:PIT` for the characters of `𝒢^{(M)}`; `nc:eq:Ppsi` for `ψ = χ` |
| (13) `PartIV.Hecke.heckeThick` | `heckeMertens` | `nc:eq:Ppsi` for `ψ = χ ξ̃` (Grössencharacters of `K` with arbitrary infinity type) |
| (13) `PartIV.Hecke.consequences_of_weak`, `PartIV.Hecke.heckeMertensWeak_of_PIT`, `PartIV.Hecke.HeckeMertens.weak` | `heckeMertens`; Mertens (i) and `EQ.HeckePIT` | the six statements above together; the weak form from `nc:eq:PIT` |
| `PartIV.LemX.lemmaX` | `heckeMertens` (through `Hecke.mertensK`) | Lemma `nc:lem:X` |
| `PartIV.LemX.countingBound` (with `Asm3.lemmaR`) | `heckeMertens` | Lemma `nc:lem:count` (`nc:eq:C4`) |
| **`PartIV.Asm4.theoremE`** | `heckeMertens` | **Theorem `nc:thm:E`** |
| `PartIV.PF.propFExceptional` (with `LemG.fibreMajorant`, `Asm3.lemmaR`) | `heckeMertens` | Step 7 of the proof of `nc:prop:F` |
| `PartIV.PFC.patternCount_of_thickChar`, `PartIV.PFC.patternsOccur_of_thickChar` | `heckeMertens` (through `Hecke.thickChar`) | `nc:eq:patterns` (Steps 2, 3, 5 of the proof of `nc:prop:F`); "every pattern occurs" |
| (13) `PartIV.PFO.orbitsOccur_of_thickChar`, `PartIV.PFO.patternAverage_of_thickChar`, `PartIV.Asm4.patternAverage` | `heckeMertens` | "every family of local orbits occurs"; Step 6, second half, of the proof of `nc:prop:F` |
| `PartIV.PFU.compactAbelianSeparates_of_charactersDense` | `EQ.CharactersDense` (the statement of `eq.charDense`) | the characters of a compact abelian group separate its points (2 January 2027) |
| (13) `PartIV.PFU.ncSeparates`, `PartIV.PFU.approx'` (`PartIV.PFU.approx`) | `PFU.CompactAbelianSeparates`, hence `eq.charDense` | the characters of `Γ_nc` separate points; `nc:eq:approx` (Step 4 of the proof of `nc:prop:F`) |
| `PartIV.EQO.hasseA`, `hasseB`, `hasseC`, `PartIV.EQO.etaRamSurj`, `PartIV.EQO.locConst` | `eq.hasse`, `eq.symbols`, `eq.product` | Lemma `nc:lem:hasse` (a), (b), (c); `η_Ram` not trivial on units; `η_v` locally constant |
| (13) `PartIV.EQE.d1Form`, `PartIV.EQE.d1Value` | `eq.zetaK` | `𝒟₁(s) = (s-1)^{-1/2} g₁(s)`, `g₁(1) = √(ρ_K E)` (proof of Lemma `nc:lem:dirichlet`(a)) |
| (13) `PartIV.EQE.primeSum` | `eq.heckeK`, `eq.zetaK` | the density of `𝒬_γ`, logarithmic form (proof of Lemma `nc:lem:integral`(b)) |
| (13) **`PartIV.EQE.integralB`**, `PartIV.Asm4.integralB`, `PartIV.EQE.step2` | `eq.delange`, `eq.heckeK`, `eq.zetaK` | **Lemma `nc:lem:integral`(b)**; Step 2 of the proof of Theorem `nc:thm:EQ` |
| (13) **`PartIV.EQE.lemDirichlet`**, `PartIV.EQE.lemDirichlet_of_literature`, `PartIV.Asm4.lemDirichlet` (`PartIV.EQE.dirichletA`, `dirichletB`, `PartIV.EQE.hecke_small`) | `eq.delange`, `eq.heckeF`, `eq.zetaF`, `eq.zetaK` | **Lemma `nc:lem:dirichlet`** (a), (b), (c) |
| (13) `PartIV.EQW.omegaDet` | `eq.weakApprox` | a continuous character of `F_ℝ^×` is determined by its values on `𝒪_F ∖ {0}` (proof of Lemma `nc:lem:weak`) |
| (13) `PartIV.EQW.riemann_of_characters`, `PartIV.EQW.riemann_twist_of_characters` | `EQ.CharactersDense` (the statement of `eq.charDense`) | the passage from characters to functions of Riemann type in Lemma `nc:lem:weak` (abstract form; not yet applied) |

### C3. Proved reductions (implications between statements; all hypotheses explicit)

| theorem | statement | paper |
|---|---|---|
| `PartIII.msstar_of_ncMainAt` | `NcMainAt K → MS*(K, κ')` for `κ' < κ_K` | `qr:thm:MSall`, first assertion, from `nc:thm:main` |
| `PartIII.otherFields` | A4 and `NcMainAt` at the other fields give `MS*(K, κ')`, `κ' < 1.066` | Theorems A, B at the fields other than `ℚ(ω)`, `ℚ(i)` |
| `PartIV.EQ.lemmaTStep` | `TheoremEQ K 𝔞 c → LemmaT K 𝔞 c` | Lemma `nc:lem:T` |
| `PartIV.EQS.theoremEQ_of'` | `OneCell K 𝔞 → IntegralB K → TheoremEQ K 𝔞 c` | Theorem `nc:thm:EQ` (Steps 1, 2, 3 of its proof; `nc:eq:group`, Lemma `nc:lem:G0`(a), (c), Lemma `nc:lem:integral`(a) are proved inside) |
| `PartIV.EQO.oneCell_of_chain` (`oneCell_of_steps`, `countSa_of_limits`, `untwistedCountU_of_countSa`) | `EQLiterature K → Chain K 𝔞 → OneCell K 𝔞` | Proposition `nc:prop:onecell`: Steps 1 and 4 of its proof, and the end of Step 3 |
| `PartIV.EQI.integralB_of_primeSum` (`qProdForm_of_primeSum`) | `Delange → D1Form K → (∀ γ ≠ 1, PrimeSum K γ) → IntegralB K` | Lemma `nc:lem:integral`(b) (both premises are now proved from (L): C2) |
| `PartIV.PFW.withinPattern_of` | `HeckeThick → XiAvgStep → Unfold → Approx → PF.WithinPattern K 𝔞` | Step 6, first half, of the proof of `nc:prop:F` |
| `PartIV.PFW.patternAverage_of` (`pat_eq_iff_orbitP`) | `OrbitsOccur K 𝔞 → PF.PatternAverage K 𝔞` | Step 6, second half |
| `PartIV.PF.propFTypical_of_steps`, `PartIV.FibF.propositionF_of` | `WithinPattern → PatternCount → PatternAverage → PropFTypical`; `PropFTypical → PropFExceptional → PropositionF` | the combination at the end of Step 6; Proposition `nc:prop:F` from its two halves |
| `PartIV.Lim.propLimit` | `TheoremE → PropositionF → LemmaT → … → PropLimit K 𝔞 c` | Proposition `nc:prop:limit` |
| `PartIV.Arch.ncMainAt_of_sections''` | the section-level results give `NcMainAt K` | proof of Theorem `nc:thm:main` (lower bound) |
| (13) `PartIV.EQL.cellMeasureEq_of_normIffEta` | `NormIffEta K 𝔞 → EQO.CellMeasureEq K 𝔞` | Lemma `nc:lem:cellmeasure` |
| (13) `PartIV.EQW.allDich` | `LemChar K → LemDirichlet K → AllDich K` | the case distinction in Lemma `nc:lem:weak`(iii) |
| (13) `PartIV.EQW.lemWeak_of` (`weak_i`, `weak_ii`, `weak_iii`) | `TildeExists → WeakDich → AllDich → OmegaDet → ChiSgn → SgnNe → LemHasseC K 𝔞 → LemDirichlet K → EQO.LemWeak K 𝔞` | Lemma `nc:lem:weak` on the characters of `𝕋_F` |
| (13) `PartIV.EQW.step3Limits_of`, `PartIV.EQW.twistNegligible_of` | `WeakTrunc → TailsZ → EQO.Step3Limits K 𝔞`; `TwistTrunc → TailsZ → EQO.TwistNegligible K 𝔞` | Steps 3 and 2 of the proof of `nc:prop:onecell` (the truncation at `ζ₀` and the limit `ζ₀ → 0`) |
| (13) `PartIV.EQW.chain_weak_step2_step3_of`, `PartIV.EQW.chain_of`, `PartIV.Asm4.chain` | the seven (P) statements of `EQW*` give the fields `weak`, `step2`, `step3` of `EQO.Chain K 𝔞` | |
| (13) `PartIV.PFX.kapSep_of_kapDense`, `PartIV.PFX.xiAvgStep_of_kapSep`, `PartIV.PFX.xiAvgStep_of_kapDense` (`PartIV.PFX.xiAvg_of`) | `KapDense K 𝔞 → PFW.XiAvgStep K 𝔞` | `nc:eq:xiavg` (Steps 2 to 5 of the proof of `nc:prop:F`) |
| **`PartIV.Asm4.lemWeak`**, **`PartIV.Asm4.propositionF`**, **`PartIV.Asm4.theoremEQ`**, **`PartIV.Asm4.ncMainAt_of_remaining`** (`PartIV.Asm4.literature3`, `PartIV.Asm4.paperSteps3`) | from A5 and A6 | **Lemma `nc:lem:weak`, Proposition `nc:prop:F`, Theorem `nc:thm:EQ`, Theorem `nc:thm:main` (lower bound)** |

### C4. Where the open results stand

* Theorem `nc:thm:E`: no (P) hypothesis; (L) `heckeMertens`.
* Proposition `nc:prop:F`: one (P) statement, `kapDense` (the first claim of Step 1); (L)
  `heckeMertens`, `eq.charDense`. Steps 1 (`nc:eq:unfold`), 4 (`nc:eq:approx`), 5
  (`nc:eq:xiavg` given `kapDense`), 6 and 7 are done.
* Theorem `nc:thm:EQ`: nine (P) statements. Done given (L): Lemmas `nc:lem:hasse`,
  `nc:lem:dirichlet`, `nc:lem:integral`, the lattice point count, Steps 1 and 4 of
  `nc:prop:onecell`, Lemma `nc:lem:localnorms` (measures). Open: Lemma `nc:lem:char`
  (`lemChar`); in Lemma `nc:lem:cellmeasure` the description of the local norms (`normIffEta`);
  in Lemma `nc:lem:weak` on characters the four statements `tildeExists`, `weakDich`, `chiSgn`,
  `sgnNe`; in Steps 2 and 3 of `nc:prop:onecell` the passage from characters to the functions
  `G 1[ζ ≥ ζ₀]` (`weakTrunc`, `twistTrunc`; the torus `𝕋_F` does not exist as a type yet) and
  the tails (`tailsZ`).
* Everything else on the chain to `nc:thm:main` (Lemma R, norm Kneser, Proposition N, the limit
  theorem, the two-set inequalities) has no hypothesis at all.

### C5. Remarks on the paper and on the Lean statements recorded in round thirteen

(Details in the ISSUES blocks of the files named.) No error was found in the paper.

* `PartIV/PFXKappa.lean`: `PFW.XiAvgStep K 𝔞` (`HeckeThick → XiAvg`) cannot be proved as it was
  stated: `nc:eq:xiavg` needs that no character `ξ ≠ 1` of `Γ_nc` is trivial on
  `κ(K^{1,(M)})`, which is the density claim of Step 1; the paper uses it there (line 2697), the
  Lean list of hypotheses was one short. Hence the field `kapDense`.
* `PartIV/HeckeMain.lean`: `nc:eq:PIT` in the form `o(y/log y)` gives
  `∑ υ(𝔓)/N𝔓 = o(log log y)`, not `O(1)`; all proofs use the weak form. The conductor of the
  Grössencharacter behind `nc:eq:Ppsi` is a power of `M` that depends on `ξ`.
* `PartIV/EQWSteps.lean`, `EQWWeak.lean`: (D) is not used in Lemma `nc:lem:weak` except through
  Lemma `nc:lem:dirichlet`; Lemma `nc:lem:char`(ii) is applied to `υχ` although `χ` is a
  character of `I^{Ram}` only (extend it by `1`); "since `sgn_E ≠ 1`" uses `e ≥ 1` without
  saying so; the convergence of `∫ G_1 1[ζ ≥ ζ₀] d𝗆` as `ζ₀ → 0` follows from the tail bound.
* `PartIV/EQEFinal.lean`: the Lean proof of Lemma `nc:lem:dirichlet`(a) uses
  `𝒟₁² = ζ_K e^h` and never `ζ_K = ζ_F L(·, χ)`; the hypotheses `V ⊆ Σ₁`, `V ⊆ Σ₂`,
  `Ram ⊆ Σ₂` of `EQO.LemDirichlet`(b) are not used; `EQI.PrimeSum K γ` holds for `γ = 1` too.
* `PartIV/PFUMain.lean`: Step 4 of the proof of `nc:prop:F` reuses the letter `𝖣`, and uses
  `∫_{Γ_nc} ξ = 0` for `ξ ≠ 1` silently; reducedness is not needed there.

### C6. Not formalized, and not needed for the theorems of this file

(`lean/PARTS-III-IV-PLAN.md`, Section 1.) Sharpness in Theorem A and `qr:thm:MSall`; Proposition
`nc:prop:D`; Theorem `cm:thm:main` and Corollary `cm:cor:MSstar` as theorems (Part III is used
only through the lemmas that Part IV transfers); the values `κ_{ℚ(i)} = c_□`,
`κ_{ℚ(√-3)} = c_△` (`qr:thm:gap`(a); `κ = PartIII.kappaMin` has these values by definition); the
refined constants of Theorem B (`1.307` etc.) and Lemma `nc:lem:oddram`; Theorem `qr:thm:C` by
the paper's route (Louboutin, nine PARI/GP values); the explicit constant in `nc:eq:sigmabox`
and in Lemma `nc:lem:orbit`. Stated and not used by the theorems of this file:
`PartIV.LocalNorms` (Lemma `nc:lem:localnorms` for the Haar measure; now proved for `𝔞 ≠ 0`,
`EQL.localNorms`; the chain to `nc:thm:main` uses the finite-level count
`NCC.normClassCount`), `PartIV.HasseIntegral` (`SettingStatements.lean`),
`PartIII.NonCM.OddRam` (Lemma `nc:lem:oddram`; not proved), `Hecke.HeckeMertens` (the `O(1)`
form), `EQ.HeckePIT`.
-/

namespace ArithmeticRigidity
namespace Asm4

open PartII Complex

/-- **Everything that Theorems A and B rest on and that is not proved in Lean** (at the start
of round fourteen): the literature of Part II (`common`, `gauss`, `eis`), of the gap (`gap`)
and of Part IV (`partIVLit`), and the steps of Part IV that are not yet formalized
(`partIVSteps`). The inventory is in the header of this file. -/
structure Remaining4 : Prop where
  common : CommonLiterature
  gauss : GaussLiterature
  eis : EisLiterature
  gap : GapLiterature
  partIVLit : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm4.PartIVLiterature4 K
  partIVSteps : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm4.PartIVPaperSteps4 K

/-- The hypotheses of the third assembly follow from those of the fourth. -/
theorem remaining3 (h : Remaining4) : Asm3.Remaining3 where
  common := h.common
  gauss := h.gauss
  eis := h.eis
  gap := h.gap
  partIVLit := fun K h1 h2 => PartIV.Asm4.literature3 (h.partIVLit K h1 h2)
  partIVSteps := fun K h1 h2 =>
    PartIV.Asm4.paperSteps3 (h.partIVLit K h1 h2) (h.partIVSteps K h1 h2)

/-- Theorem `nc:thm:main` (lower bound) at every field other than `ℚ(ω)`, `ℚ(i)`. -/
theorem ncMainAt_of_remaining
    (hL : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm4.PartIVLiterature4 K)
    (hP : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm4.PartIVPaperSteps4 K) :
    ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIII.NcMainAt K :=
  fun K h1 h2 => PartIV.Asm4.ncMainAt_of_remaining K (hL K h1 h2) (hP K h1 h2)

/-- The statement `OtherFields` of `Summary.lean` (Parts III and IV) from the gap literature
and the remaining statements of Part IV. -/
theorem otherFields_of_remaining (g : GapLiterature)
    (hL : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm4.PartIVLiterature4 K)
    (hP : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm4.PartIVPaperSteps4 K) : OtherFields :=
  PartIII.otherFields g.chevalley g.xi g.zetaTwo g.dedekind (ncMainAt_of_remaining hL hP)

/-- **Theorems A and B** (`qr:thm:MSall`, `qr:thm:gap`): the three inputs of the rigidity
theorems of Part I, for the function `κ = PartIII.kappaMin`, from the complete list of
remaining hypotheses. -/
theorem inputs_of_remaining' (c : CommonLiterature) (e : EisLiterature) (g : GaussLiterature)
    (gap : GapLiterature)
    (hL : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm4.PartIVLiterature4 K)
    (hP : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → PartIV.Asm4.PartIVPaperSteps4 K) :
    DenseSubsetBound PartIII.kappaMin ∧ DenseSubsetBoundGeneral PartIII.kappaMin ∧
      Gap PartIII.kappaMin :=
  inputs_of_literature_and_other_fields c g e (otherFields_of_remaining gap hL hP)

/-- The same, with the hypotheses in one structure. -/
theorem inputs_of_remaining (h : Remaining4) :
    DenseSubsetBound PartIII.kappaMin ∧ DenseSubsetBoundGeneral PartIII.kappaMin ∧
      Gap PartIII.kappaMin :=
  inputs_of_remaining' h.common h.eis h.gauss h.gap h.partIVLit h.partIVSteps

/-! ## The final theorems of Part I from the complete list -/

/-- **Theorem C** (rigidity below `0.9 c_□` on Hypothesis P). -/
theorem theoremC_of_remaining (h : Remaining4) (hP : PriceHypothesis) :
    RigidityBelow' (0.9 * cSq) :=
  Asm3.theoremC_of_remaining (remaining3 h) hP

/-- **Theorem D** (`qr:thm:introD`), the rigidity statement: on Hypothesis G, rigidity for
every `c < c_□`. -/
theorem theoremD_of_remaining (h : Remaining4) (hG : GoelHypothesis) : RigidityBelow cSq :=
  Asm3.theoremD_of_remaining (remaining3 h) hG

/-- **Theorem D** (`qr:thm:introD`), the statements about constants
(`PartI.theoremD_full_of_inputs`): rigidity below `c_□`; `c_□` is sharp; both bounds for
`min_{|P| = n} D(P)`; both bounds for `g(k)`. -/
theorem theoremD_full_of_remaining (h : Remaining4) (hG : GoelHypothesis)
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
  Asm3.theoremD_full_of_remaining (remaining3 h) hG hBer

/-- **Theorem `qr:thm:spectrum`** for `κ = PartIII.kappaMin`. -/
theorem spectrum_of_remaining (h : Remaining4) (hG : GoelHypothesis) {c : ℝ} (hc0 : 0 < c) :
    ∃ 𝒦 : Set CField, 𝒦.Finite ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (n₀ : ℕ) (M : ℝ),
      ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
        ∃ K ∈ 𝒦, PartIII.kappaMin K ≤ c ∧ ∃ a b : ℂ, a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ K.K) ∧
          ∃ S ⊆ P, (1 - ε) * P.card ≤ S.card ∧
            ∀ z ∈ S, a * z + b ∈ intBox K.K (M * (P.card : ℝ) ^ (1 / (K.degree : ℝ))) :=
  Asm3.spectrum_of_remaining (remaining3 h) hG hc0

/-- **Corollary `qr:cor:sharpconstant`(a)**: below `1.066` the field is `ℚ(ω)` or `ℚ(i)`. -/
theorem two_fields_of_remaining (h : Remaining4) (hG : GoelHypothesis) {c : ℝ}
    (hc : c < 1.066) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
      ∃ a b : ℂ, a ≠ 0 ∧ ((∀ z ∈ P, a * z + b ∈ Qω) ∨ (∀ z ∈ P, a * z + b ∈ Qi)) :=
  Asm3.two_fields_of_remaining (remaining3 h) hG hc

/-- **Corollary E** (`qr:cor:introE`, `qr:cor:exactk`) on Hypothesis G, all statements
(`PartI.corollaryE_full_of_inputs`). -/
theorem corollaryE_full_of_remaining (h : Remaining4) (hG : GoelHypothesis)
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
  Asm3.corollaryE_full_of_remaining (remaining3 h) hG hBer

/-- **Corollary E on Hypothesis P** (`PartI.corollaryE_price_full_of_inputs`). -/
theorem corollaryE_price_full_of_remaining (h : Remaining4) (hP : PriceHypothesis)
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
  Asm3.corollaryE_price_full_of_remaining (remaining3 h) hP hBer

end Asm4
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity
#print axioms Asm4.remaining3
#print axioms Asm4.ncMainAt_of_remaining
#print axioms Asm4.otherFields_of_remaining
#print axioms Asm4.inputs_of_remaining'
#print axioms Asm4.inputs_of_remaining
#print axioms Asm4.theoremC_of_remaining
#print axioms Asm4.theoremD_of_remaining
#print axioms Asm4.theoremD_full_of_remaining
#print axioms Asm4.spectrum_of_remaining
#print axioms Asm4.two_fields_of_remaining
#print axioms Asm4.corollaryE_full_of_remaining
#print axioms Asm4.corollaryE_price_full_of_remaining
end AxiomCheck

/-! ## Check of Section C of the header: every theorem named there -/
section ProvedCheck
open ArithmeticRigidity
-- C1, Part IV
#print axioms PartIV.Arch.signatureAgrees
#print axioms PartIII.NonCM.signature_facts
#print axioms PartIII.finrank_K_eq
#print axioms PartIV.Geo.balancing
#print axioms PartIV.Geo.boxCount
#print axioms PartIV.Geo.fibreFinite
#print axioms PartIV.Geo.orbitCount
#print axioms PartIV.LemG.fibreMajorant
#print axioms PartIV.Sieve.reducedRep
#print axioms PartIV.Sieve.windowReduced
#print axioms PartIV.Sieve.orbitGen
#print axioms PartIV.Sieve.reductionLemma
#print axioms PartIV.Asm2.splitPair
#print axioms PartIV.Mert.blockMertens
#print axioms PartIV.Mert.vLower
#print axioms PartIV.Mert.splitSieve'
#print axioms PartIV.Mert.r1Balanced'
#print axioms PartIV.Dich.reduced_basis
#print axioms PartIV.Dich.one_lattice
#print axioms PartIV.Dich.dichotomy
#print axioms PartIV.CaseII.classSums
#print axioms PartIV.CaseII.archSum
#print axioms PartIV.CaseII.ramanujanSum
#print axioms PartIV.CaseII.caseII
#print axioms PartIV.Asm3.lemmaR
#print axioms PartIV.TwoSet.thm_twoset
#print axioms PartIV.TwoSet.prop_geomean
#print axioms PartIV.twoSetEuclidean
#print axioms PartIV.twoSetLorentzian
#print axioms PartIV.twoSetComplex
#print axioms PartIV.Arch.thm_NKinf_level
#print axioms PartIV.NKLevel.unitNormsInert
#print axioms PartIV.NKLevel.unitNormsWild
#print axioms PartIV.NKLevel.normKneserLevel
#print axioms PartIV.NCC.normClassCount
#print axioms PartIV.NCC.normKneserInf
#print axioms PartIV.NCC.nkinfAdelicStep
#print axioms PartIV.HaarOne.haarOneNeZero
#print axioms PartIV.Loc.regularAE
#print axioms PartIV.Loc.normSetOpen
#print axioms PartIV.Loc.fibrePropsAFin
#print axioms PartIV.Loc.sigmaLocMap
#print axioms PartIV.FibM.sigmaBoxFinite
#print axioms PartIV.Asm3.fibrePropsA
#print axioms PartIV.FibM.fibrePropsB
#print axioms PartIV.Loc.fibrePropsC
#print axioms PartIV.Asm3.propositionN
#print axioms PartIV.Loc.propNStep
#print axioms PartIV.Geo.step0
#print axioms PartIV.Lim.muHatStep
#print axioms PartIV.Lim.step1
#print axioms PartIV.Lim.limitStep
#print axioms PartIV.EQS.localBridge
#print axioms PartIV.EQS.rangePos
#print axioms PartIV.EQI.normLocallyConstant
#print axioms PartIV.EQI.eulerFactor
#print axioms PartIV.EQI.SNorm_eq_SPaper
#print axioms PartIV.EQI.rankin
#print axioms PartIV.EQO.ramCount
#print axioms PartIV.PFC.exists_K1_counts
-- C1, the constant
#print axioms PartIII.kappa_sq
#print axioms PartIII.kappa_sq_classNumberForm
#print axioms PartIII.multipliable_eulerE
#print axioms PartIII.eulerERamified
#print axioms PartIII.unitNormIndexCM
#print axioms PartIII.quarticCyclotomicResidue
#print axioms PartIII.Reg.rank_K_eq
#print axioms PartIII.Reg.isZLattice_posLattice
#print axioms PartIII.NonCM.unitNormIndexFinite
#print axioms PartIII.Reg.regulator_relation
#print axioms PartIII.NonCM.one_le_prod_sub_one
#print axioms PartIII.Reg.packingCovolume
#print axioms PartIII.Reg.packingRegulator
#print axioms PartIII.Reg.covolume_posLatticePlus_le
#print axioms PartIII.Reg.avoid_plus
#print axioms PartIII.Reg.regOne_ge_minkowski
#print axioms PartIII.Reg.minkowskiRegulator
-- C2
#print axioms PartIII.gapOther
#print axioms PartIII.cmGap_of_four
#print axioms PartIII.NonCM.nonCMGapWeak_of
#print axioms PartIII.NonCM.residueBound
#print axioms PartIII.NonCM.kappa_sq_ge
#print axioms PartIV.Mert.splitMertens_of
#print axioms PartIV.LemX.lemmaX
#print axioms PartIV.LemX.countingBound
#print axioms PartIV.PF.propFExceptional
#print axioms PartIV.PFC.patternCount_of_thickChar
#print axioms PartIV.PFC.patternsOccur_of_thickChar
#print axioms PartIV.EQO.hasseA
#print axioms PartIV.EQO.hasseB
#print axioms PartIV.EQO.hasseC
#print axioms PartIV.EQO.etaRamSurj
#print axioms PartIV.EQO.locConst
-- C3
#print axioms PartIII.msstar_of_ncMainAt
#print axioms PartIII.otherFields
#print axioms PartIV.EQ.lemmaTStep
#print axioms PartIV.EQS.theoremEQ_of'
#print axioms PartIV.EQO.oneCell_of_chain
#print axioms PartIV.EQO.oneCell_of_steps
#print axioms PartIV.EQO.countSa_of_limits
#print axioms PartIV.EQO.untwistedCountU_of_countSa
#print axioms PartIV.EQI.integralB_of_primeSum
#print axioms PartIV.EQI.qProdForm_of_primeSum
#print axioms PartIV.PFW.withinPattern_of
#print axioms PartIV.PFW.patternAverage_of
#print axioms PartIV.PFW.pat_eq_iff_orbitP
#print axioms PartIV.PF.propFTypical_of_steps
#print axioms PartIV.FibF.propositionF_of
#print axioms PartIV.Lim.propLimit
#print axioms PartIV.Arch.ncMainAt_of_sections''
-- new since `Asm3Summary.lean` (rows marked (13))
#print axioms PartIV.EQL.latticeCount
#print axioms PartIV.EQL.idealLattice_count
#print axioms PartIV.EQL.covolume_n0
#print axioms PartIV.EQL.absNorm_n0
#print axioms PartIV.EQL.tendsto_real_of_nat
#print axioms PartIV.EQL.localNorms
#print axioms PartIV.EQL.normDensityGe
#print axioms PartIV.EQL.qIdealCard
#print axioms PartIV.EQL.card_units_quotient
#print axioms PartIV.EQL.not_split_of_ram
#print axioms PartIV.EQE.ideal_euler_exp
#print axioms PartIV.EQE.hecke_euler
#print axioms PartIV.EQE.hecke_ne_zero
#print axioms PartIV.EQE.log_extend
#print axioms PartIV.EQE.count_ideals
#print axioms PartIV.EQE.absNorm_Pov
#print axioms PartIV.EQE.inert_iff
#print axioms PartIV.EQW.thetaChar_eq
#print axioms PartIV.EQW.idealSum_theta
#print axioms PartIV.EQW.trunc_limit
#print axioms PartIV.PFU.unfold
#print axioms PartIV.PFU.GU_comm
#print axioms PartIV.PFU.intC_char
#print axioms PartIV.PFU.density
#print axioms PartIV.PFX.kap_mul
#print axioms PartIV.PFX.exists_extension
#print axioms PartIV.PFX.psiExt_principal
#print axioms PartIV.PFO.exists_approx
#print axioms PartIV.PFO.orbitsOccur_of_patternsOccur
#print axioms PartIV.Hecke.mertensK
#print axioms PartIV.Hecke.splitMertens
#print axioms PartIV.Hecke.windowsExist
#print axioms PartIV.Hecke.charMertens
#print axioms PartIV.Hecke.thickChar
#print axioms PartIV.Hecke.heckeThick
#print axioms PartIV.Hecke.consequences_of_weak
#print axioms PartIV.Hecke.heckeMertensWeak_of_PIT
#print axioms PartIV.Hecke.HeckeMertens.weak
#print axioms PartIV.Asm4.theoremE
#print axioms PartIV.PFO.orbitsOccur_of_thickChar
#print axioms PartIV.PFO.patternAverage_of_thickChar
#print axioms PartIV.Asm4.patternAverage
#print axioms PartIV.PFU.compactAbelianSeparates_of_charactersDense
#print axioms PartIV.PFU.ncSeparates
#print axioms PartIV.PFU.approx'
#print axioms PartIV.PFU.approx
#print axioms PartIV.EQE.d1Form
#print axioms PartIV.EQE.d1Value
#print axioms PartIV.EQE.primeSum
#print axioms PartIV.EQE.integralB
#print axioms PartIV.Asm4.integralB
#print axioms PartIV.EQE.step2
#print axioms PartIV.EQE.lemDirichlet
#print axioms PartIV.EQE.lemDirichlet_of_literature
#print axioms PartIV.Asm4.lemDirichlet
#print axioms PartIV.EQE.dirichletA
#print axioms PartIV.EQE.dirichletB
#print axioms PartIV.EQE.hecke_small
#print axioms PartIV.EQW.omegaDet
#print axioms PartIV.EQW.riemann_of_characters
#print axioms PartIV.EQW.riemann_twist_of_characters
#print axioms PartIV.EQL.cellMeasureEq_of_normIffEta
#print axioms PartIV.EQW.allDich
#print axioms PartIV.EQW.lemWeak_of
#print axioms PartIV.EQW.weak_i
#print axioms PartIV.EQW.weak_ii
#print axioms PartIV.EQW.weak_iii
#print axioms PartIV.EQW.step3Limits_of
#print axioms PartIV.EQW.twistNegligible_of
#print axioms PartIV.EQW.chain_weak_step2_step3_of
#print axioms PartIV.EQW.chain_of
#print axioms PartIV.Asm4.chain
#print axioms PartIV.PFX.kapSep_of_kapDense
#print axioms PartIV.PFX.xiAvgStep_of_kapSep
#print axioms PartIV.PFX.xiAvgStep_of_kapDense
#print axioms PartIV.PFX.xiAvg_of
#print axioms PartIV.Asm4.lemWeak
#print axioms PartIV.Asm4.propositionF
#print axioms PartIV.Asm4.theoremEQ
#print axioms PartIV.Asm4.ncMainAt_of_remaining
#print axioms PartIV.Asm4.literature3
#print axioms PartIV.Asm4.paperSteps3
end ProvedCheck
