# Parts III and IV: status after round thirteen (20 December 2026)

This file states the results of the paper (Theorems A, B, C, D, Corollary E, Theorem
`qr:thm:spectrum`, Corollary `qr:cor:sharpconstant`(a)) as deductions from one structure of
hypotheses, `Asm3.Remaining3`, which lists every statement that is used and not proved in Lean.
Each is a `def … : Prop` (or a `structure` of such) in the file named below. Nothing else is
assumed: `#print axioms` of every theorem of this file gives `propext`, `Classical.choice`,
`Quot.sound` (checked at the end of the file, together with every theorem named in Section C).
It replaces the inventory of `Asm2Summary.lean` (round twelve); A1 to A4 and B are unchanged,
A5 to A7 and C are new.

(L) = a statement of the literature. (P) = a step of our paper that is not yet formalized.
"∀ 𝔞" means: for every nonzero fractional ideal `𝔞` of `K`. Labels: `qr:` Part I, `ds:` Part II,
`cm:` Part III, `nc:` Part IV of the paper (`hexagon/part1.tex` … `part4.tex`).

## A. Hypotheses of `Asm3.inputs_of_remaining` (Theorems A and B: `DenseSubsetBound κ`,
##    `DenseSubsetBoundGeneral κ`, `Gap κ` for `κ = PartIII.kappaMin`)

### A1. (L) Part II, both rings: `CommonLiterature` (`Summary.lean`), 4 statements

| field | statement | paper | defined in |
|---|---|---|---|
| `halberstamRichert` | `PartII.HRProof.HalberstamRichertInequality` | proof of `ds:lem:HR` (Hall–Tenenbaum, Thm 01) | `PartII/ReductionProofs.lean` |
| `fundamentalLemma` | `PartII.LemmaRProof.FundamentalLemma` | `ds:sec:proofR` (Iwaniec–Kowalski, Lemma 6.3) | `PartII/LemmaRProof.lean` |
| `mertensProduct` | `PartII.LemmaRProof.MertensProduct` | `ds:sec:proofR` (Mertens' product, I–K (6.36)) | `PartII/LemmaRProof.lean` |
| `bessel` | `PartII.LemmaRProof.BesselDecay` | `ds:sec:proofR` (`|J₁(x)| ≤ x^{-1/2}`) | `PartII/LemmaRProof.lean` |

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
###     `PartIV.Asm3.PartIVLiterature3 K` (`PartIV/Asm3Main.lean`), 5 fields

| field | statement | paper | defined in | meaning |
|---|---|---|---|---|
| `eq` | `PartIV.EQ.EQLiterature K` (11 statements, next table) | Section `nc:sub:cited`: (D), (H), (N), (WA), (P), (SW) | `PartIV/EQFinal.lean` | the cited theorems of Section `nc:sec:EQ` |
| `mertensK` | `PartIV.Mert.MertensK K` | (M) of Section `nc:sub:cited` (Landau 1903; Rosen 1999) | `PartIV/MertSplit.lean` | `∑_{𝔓 prime of K, N𝔓 ≤ y} 1/N𝔓 = log log y + O_K(1)` for `y ≥ 3` |
| `windowsExist` | `PartIV.Sieve.WindowsExist K` | `nc:eq:Ppr`, first formula (a consequence of (H) for the class group characters of `K`) | `PartIV/SieveWindow.lean` | for every `P₁ ≥ 5` and `ϰ₀` there is a window (finite set of split primes `𝔭` with `𝔓` principal, norms in `[P₁, P₂]`) with this `P₁` and mass `ϰ ≥ ϰ₀` |
| `thickChar` | `PartIV.PFC.ThickChar K` | `nc:eq:Ppsi`, first statement, for `ψ = χ` (a consequence of `nc:eq:PIT`, i.e. of (H), for the class group character `𝔠 ↦ χ(τ𝔠/𝔠)` of `K`) | `PartIV/PFCMain.lean` | for `M ≥ 1` and every character `χ ≠ 1` of `𝒢^{(M)}`: `∑_{𝔭 ∈ 𝒫_χ, N𝔭 ≤ y} 1/N𝔭 ≥ (1/7) log log y - C_χ`, `𝒫_χ` = split `𝔭 ∤ M` with `Re χ([τ𝔓/𝔓]) ≤ 1/2` |
| `heckeThick` | ∀ 𝔞, `PartIV.PFW.HeckeThick K 𝔞` | `nc:eq:Ppsi`, first statement, for `ψ = χ ξ̃` (a consequence of (H) for Grössencharacters of `K` with arbitrary infinity type) | `PartIV/PFWGroup.lean` | for a character `ψ` of the ideals of `K` that is `ξ ∘ κ` on the principal ideals `(s)`, `s ∈ K^{1,(M)}` (`ξ` a continuous character of `Γ⁺`), and is not trivial on `𝒥^{(M)}`: the set `𝒫_ψ` of split `𝔭 ∤ M` with `Re ψ(τ𝔓/𝔓) ≤ 1/2` satisfies the same bound |

`windowsExist`, `thickChar`, `heckeThick` are not theorems of the literature word for word: they
are the forms in which the paper uses Hecke's theorem (H), and the (short, classical) derivations
from (H) (partial summation; the characters in question are Grössencharacters) are not
formalized. `mertensK` replaces `Sieve.SplitMertens K` (`nc:eq:Ppr`, second formula), which is now
proved from it (`Mert.splitMertens_of`).

The fields of `EQ.EQLiterature K` (all defined in `PartIV/EQClassical.lean`):

| field | statement | paper | used directly by a Lean proof |
|---|---|---|---|
| `delange` | `EQ.Delange` | (D), Delange's Tauberian theorem | yes (`EQI.integralB_of_primeSum`) |
| `heckeF`, `heckeK` | `EQ.HeckeL K.F`, `EQ.HeckeL K.K` | (H), `L(s, υ)` entire, no zero on `Re s = 1` | no |
| `zetaF`, `zetaK` | `EQ.HeckeZeta K.F`, `EQ.HeckeZeta K.K` | (H), `ζ_k`: simple pole at 1, no zero on `Re s = 1` | no |
| `hasse` | `EQ.HasseNormTheorem K` | (N), Hasse's norm theorem for `K/F` | yes (`EQO.hasseA`) |
| `symbols` | `EQ.LocalSymbols K` | (N), the local symbols at the finite places | yes (`EQO.hasseA/B/C`, `locConst`, `etaRamSurj`) |
| `product` | `EQ.SymbolProductFormula K` | (N), product formula | yes (`EQO.hasseA/B/C`) |
| `weakApprox` | `EQ.WeakApproximation K` | (WA) | no |
| `charExt` | `EQ.CharacterExtension` | (P), extension of characters (Pontryagin) | no |
| `charDense` | `EQ.CharactersDense` | (SW), characters are dense in `C(G)`, `G` compact abelian | no |

"no" means: the field occurs only as part of the premise `EQ.EQLiterature K` of (P) fields of A6.

### A6. (P) Part IV, for each field `K` other than `ℚ(i)`, `ℚ(ω)`:
###     `PartIV.Asm3.PartIVPaperSteps3 K` (`PartIV/Asm3Main.lean`), 13 fields

"Lit" abbreviates the premise `EQ.EQLiterature K`.

| field | statement | paper | defined in | meaning |
|---|---|---|---|---|
| `lemChar` | Lit → `EQO.LemChar K` | Lemma `nc:lem:char` | `PartIV/EQOLemmas.lean` | (i) a local character `α` on a finite set `V'` of primes of `F` is `α(ν) = α_∞(ν) ξ((ν))`, `ξ` a character of `I_F`; (ii) if `υ((ν)) = α(ν) ω_∞(ν)` for `ν` prime to `V'`, then `υ` restricted to `I^{V'}` is a Grössencharacter, and if it is `N^{it}` then it is trivial, `ω_∞ = 1`, `α` unramified |
| `lemDirichlet` | Lit → `EQO.LemDirichlet K` | Lemma `nc:lem:dirichlet` | `PartIV/EQOLemmas.lean` | (a) `#{𝔪 ∈ S_a : N𝔪 ≤ y} = (d_a b_K + o(1)) y/√(log y)`; (b) `∑_{𝔪 ∈ S_a, N𝔪 ≤ y} υ(𝔪) = o(y/√(log y))` if neither `υ` nor `υχ` is `N^{it}`; (c) `#{𝔪 : N𝔪 ≤ y} = (ρ_F + o(1)) y` and `∑_{N𝔪 ≤ y} υ(𝔪) = o(y)` |
| `lemWeak` | ∀ 𝔞, Lit → `EQO.LemHasseB K` → `EQO.LemHasseC K 𝔞` → `EQO.LemChar K` → `EQO.LemDirichlet K` → `EQO.LemWeak K 𝔞` | Lemma `nc:lem:weak`, for the test functions `ω(ϑ) 1_{[0, ζ₀]}(ζ)`, `ω` a character of `𝕋_F` | `PartIV/EQOLemmas.lean` | equidistribution of `θ(𝔪)`, `𝔪 ∈ S_a` in the ideal class of `𝔫₀⁻¹`: (i) main term `(d_a b_K/h)(1[ω = 1] + 1[r = 0, ω = sgn_E]) y/√(log y)`; (ii) twisted sums are `o(y/√(log y))`; (iii) the same over all ideals, main term `(ρ_F/h) 1[ω = 1] y` |
| `step2` | ∀ 𝔞, Lit → `EQO.LemChar K` → `EQO.LemDirichlet K` → `EQO.LemWeak K 𝔞` → `EQO.TwistNegligible K 𝔞` | Step 2 of the proof of Proposition `nc:prop:onecell` | `PartIV/EQOStep4.lean` | a pair `(φ, J)` with neither `φ η_J` nor `φ η_{Ram ∖ J}` unramified contributes `o(λ^g/√(log λ))` to the count in a cell |
| `step3` | ∀ 𝔞, Lit → `EQO.LemDirichlet K` → `EQO.LemWeak K 𝔞` → `EQO.Step3Limits K 𝔞` | Step 3 of the proof of Proposition `nc:prop:onecell`, up to "Comparing" | `PartIV/EQOStep3.lean` | for a cell `𝒟` there are `c > 0`, `I_𝒟` with `#{ν ∈ 𝔫₀ ∩ λ𝒟 : 𝔪_ν ∈ S_a} = (d_a b_K (1 + 1[r = 0]) I_𝒟/h + o(1)) y/√(log y)` and `#(𝔫₀ ∩ λ𝒟) = (ρ_F I_𝒟/h + o(1)) y`, `y = c λ^g` |
| `latticeCount` | ∀ 𝔞, `EQO.LatticeCount K 𝔞` | Step 3 of the proof of Proposition `nc:prop:onecell`, "Comparing" | `PartIV/EQOStep3.lean` | `#(𝔫₀ ∩ λ𝒟) = (Leb(𝒟) + o(1)) λ^g/covol(𝔫₀)` for a cell `𝒟`, `covol(𝔫₀) = 2^{-s} √|d_F| N𝔞` |
| `cellMeasure` | ∀ 𝔞, Lit → `EQO.CellMeasureEq K 𝔞` | Lemma `nc:lem:cellmeasure` | `PartIV/EQOStep4.lean` | `𝗇_M(C(a, c)) = d_a 2^{|Ram ∩ V|}/|G'|` if `η_v = 1` on the cell for all `v ∈ Ram ∩ V`, and `0` otherwise |
| `d1Form` | Lit → `EQI.D1Form K` | proof of Lemma `nc:lem:dirichlet`(a) (used in the proof of Lemma `nc:lem:integral`(b)) | `PartIV/EQIChain.lean` | `𝒟₁(s) = ∑_{𝔪 ∈ S} N𝔪^{-s} = (s-1)^{-1/2} g₁(s)`, `g₁` holomorphic near `Re s ≥ 1`, `g₁(1) ≠ 0` |
| `primeSum` | Lit → ∀ `γ ≠ 1` in `𝒢`, `EQI.PrimeSum K γ` | proof of Lemma `nc:lem:integral`(b) (the density of `𝒬_γ`) | `PartIV/EQISum.lean` | `∑_{𝔭 ∈ 𝒬_γ} N𝔭^{-s} = κ_γ log(1/(s-1)) + H(s)`, `H` holomorphic near `Re s ≥ 1` |
| `xiAvgStep` | ∀ 𝔞, `PFW.XiAvgStep K 𝔞` (= `PFW.HeckeThick K 𝔞 → PFW.XiAvg K 𝔞`) | `nc:eq:xiavg` (Step 5 of the proof of `nc:prop:F`, with Steps 2, 3, 4 behind it) | `PartIV/PFWGroup.lean` | for finitely many characters `ξ` of `Γ_nc` and `η > 0`: for typical `ν` and `ξ ≠ 1`, `|∑_{d U¹ ∈ Φ^π_ν/U¹} ξ(κ(d/d₀))| ≤ η |Φ^π_ν/U¹|` |
| `unfold` | ∀ 𝔞, `PFW.Unfold K 𝔞` | `nc:eq:unfold` (Step 1 of the proof of `nc:prop:F`) | `PartIV/PFWGroup.lean` | for `h₀` continuous with compact support on `Γ⁺` and `h(γ) = ∑_{u ∈ U¹} h₀(γ κ(u))`: `∫_{Γ_nc} h = ∫_{Γ⁺} h₀ dγ⁺` |
| `approx` | ∀ 𝔞, `PFW.Approx K 𝔞` | `nc:eq:approx` (Step 4 of the proof of `nc:prop:F`) | `PartIV/PFWGroup.lean` | uniform approximation of the functions `h_𝗑` on `Γ_nc` by combinations of finitely many characters, with bounded coefficients, the coefficient of `1` within `ε/4` of `∫ h_𝗑` |
| `orbitsOccur` | ∀ 𝔞, `PFW.OrbitsOccur K 𝔞` | Step 5 of the proof of `nc:prop:F` ("In particular every pattern occurs", from `nc:eq:patterns`), with the count of local orbits used in Step 6 (Lemma `cm:lem:local`(e)) | `PartIV/PFWAverage.lean` | for typical `ν ∈ 𝒩_𝔞`, every family of orbits of `𝒪¹_{K,p}` in `N⁻¹(ν) ∩ 𝔞_p`, `p ∣ M`, is the family of orbits of some `d ∈ Φ_ν` |

The first seven are the fields of `EQO.Chain K 𝔞` (`PartIV/EQOChain.lean`). `EQO.LemHasseB K`,
`EQO.LemHasseC K 𝔞` (Lemma `nc:lem:hasse`(b), (c)) are proved from (N); they are premises of
`lemWeak` only because the paper's proof uses them. `latticeCount`, `unfold`, `approx`,
`orbitsOccur` have no premise.

### A7. Literature inside the (P) entries of A6

What the proof in the paper of each (P) entry cites (from the headers of the files named in A6,
whose authors read the paper's proofs; a proof in Lean may need fewer or other inputs):

| entry | literature and earlier results that its proof in the paper uses |
|---|---|
| `lemChar` | (P) extension of characters (Pontryagin); (WA) weak approximation |
| `lemDirichlet` | (H) for Grössencharacters of `F` and for `ζ_F`, `ζ_K` (`𝒟₁² = ζ_F L(·, χ) ℋ₁`); (D) Delange |
| `lemWeak` | Lemmas `nc:lem:hasse`(b), (c) (hence (N)), `nc:lem:char`(ii), `nc:lem:dirichlet`; (P) according to the doc comment of `EQO.LemWeak`; the paper's passage to general test functions by (SW) is not in this field (in Lean it is inside `step2`, `step3`) |
| `step2` | (SW) (from characters to bounded functions with null set of discontinuities); Lemmas `nc:lem:char`, `nc:lem:dirichlet`(b), `nc:lem:weak`(ii), `nc:lem:G0`, `nc:eq:group` |
| `step3` | (SW); Lemmas `nc:lem:dirichlet`(a), (c), `nc:lem:weak`(i), (iii), `nc:lem:G0`, `nc:eq:group` |
| `latticeCount` | none (a bounded set with null boundary; in Mathlib for integer dilations, with `covolume_fractionalIdeal`) |
| `cellMeasure` | (N) (identification of "`ν₀ ∈ N(𝔞_p)`" with `η_v(ν₀) = 1`, `v(𝔪_{ν₀})` even); Lemma `nc:lem:localnorms` (local densities `1`, `q/(q+1)`, `1/2`, in Lean: `NCC*`, `Loc*`) |
| `d1Form` | (H): `ζ_K` (or `ζ_F` and `L(·, χ)`) has a simple pole at `1` and no zero on `Re s = 1`; Euler products |
| `primeSum` | (H) for the characters of the class group of `K` (`EQ.HeckeL K.K`, `EQ.HeckeZeta K.K`); Euler products |
| `xiAvgStep` | (H) only through its premise `nc:eq:Ppsi` (`heckeThick` of A5); (P) (the extension `ξ̃` of `ξ ∘ κ` from `𝒫^{1,(M)}` to `𝒥^{(M)}`, Step 5); (WA) for `K` and Hilbert 90 (the image of `κ` is dense in `Γ⁺`, Step 1); `nc:eq:orth` |
| `unfold` | none (Haar measure on `Γ⁺`, a fundamental domain `𝖣 × Γ_f` of the discrete cocompact subgroup `κ(U¹)`; Lemma `nc:lem:U1`(b)) |
| `approx` | (SW) for the compact abelian group `Γ_nc` (the characters separate points: Pontryagin duality), applied to the compact family `{h_𝗑}` in `C(Γ_nc)` |
| `orbitsOccur` | (H) through `nc:eq:patterns` (in Lean: `thickChar` of A5 and `PFC.patternsOccur_of_thickChar`, which is proved); Lemma `cm:lem:local`(e) |

A known gap between the cited theorems as formalized and what `d1Form`, `primeSum` need
(`PartIV/EQIFinal.lean`, ISSUES 1(d)): `EQ.HeckeZeta`, `EQ.HeckeL` assert no zero on `Re s = 1`
only; the absence of zeros for `Re s > 1` (absolutely convergent Euler product) has to be proved
or added.

## B. Further hypotheses of the final theorems (Part I)

| hypothesis | used in | paper | defined in |
|---|---|---|---|
| `GoelHypothesis` | Theorem D, Corollary E | Hypothesis `qr:hyp:G` (Goel, Theorem 6.1) | `Inputs.lean` |
| `PriceHypothesis` | Theorem C, Corollary E on Hypothesis P | Hypothesis `qr:hyp:P` (Price's manuscript) | `Price.lean` |
| (L) `PartI.BernaysTheorem` | upper bounds, exact-`k` construction | Bernays 1912, constant `(π/(2√3)) c_△` | `PartI/Lattice.lean` |

Landau's theorem for `ℤ[i]`, which Theorem D and Corollary E also use, is the field
`gauss.landau` of A2.

## Count

(L): 4 + 6 + 6 + 4 statements in A1 to A4, and 11 + 4 = 15 for each field `K` in A5; Bernays'
theorem in B. (P): 13 for each field `K` in A6 (each is one statement of the paper; nine of them
are implications from (L) statements or from earlier entries). Hypotheses G and P (B) are
neither.

## C. Parts III and IV: what is proved

All names are relative to `ArithmeticRigidity`. Every theorem named here was checked with
`#print axioms` (end of this file): `propext`, `Classical.choice`, `Quot.sound` only.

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
| `PartIV.Mert.splitMertens_of`, `PartIV.Asm3.splitMertens` | `mertensK` | `nc:eq:Ppr`, second formula |
| `PartIV.LemX.lemmaX` | `mertensK` | Lemma `nc:lem:X` |
| `PartIV.LemX.countingBound` (with `Asm3.lemmaR`) | `mertensK` | Lemma `nc:lem:count` (`nc:eq:C4`) |
| **`PartIV.Asm3.theoremE`** | `mertensK`, `windowsExist` | **Theorem `nc:thm:E`** |
| `PartIV.PF.propFExceptional` (with `LemG.fibreMajorant`, `Asm3.lemmaR`) | `mertensK` | Step 7 of the proof of `nc:prop:F` |
| `PartIV.PFC.patternCount_of_thickChar`, `PartIV.PFC.patternsOccur_of_thickChar` | `thickChar` | `nc:eq:patterns` (Steps 2, 3, 5 of the proof of `nc:prop:F`); "every pattern occurs" |
| `PartIV.EQO.hasseA`, `hasseB`, `hasseC`, `PartIV.EQO.etaRamSurj`, `PartIV.EQO.locConst` | `eq.hasse`, `eq.symbols`, `eq.product` | Lemma `nc:lem:hasse` (a), (b), (c); `η_Ram` not trivial on units; `η_v` locally constant |

### C3. Proved reductions (implications between statements; all hypotheses explicit)

| theorem | statement | paper |
|---|---|---|
| `PartIII.msstar_of_ncMainAt` | `NcMainAt K → MS*(K, κ')` for `κ' < κ_K` | `qr:thm:MSall`, first assertion, from `nc:thm:main` |
| `PartIII.otherFields` | A4 and `NcMainAt` at the other fields give `MS*(K, κ')`, `κ' < 1.066` | Theorems A, B at the fields other than `ℚ(ω)`, `ℚ(i)` |
| `PartIV.EQ.lemmaTStep` | `TheoremEQ K 𝔞 c → LemmaT K 𝔞 c` | Lemma `nc:lem:T` |
| `PartIV.EQS.theoremEQ_of'` | `OneCell K 𝔞 → IntegralB K → TheoremEQ K 𝔞 c` | Theorem `nc:thm:EQ` (Steps 1, 2, 3 of its proof; `nc:eq:group`, Lemma `nc:lem:G0`(a), (c), Lemma `nc:lem:integral`(a) are proved inside) |
| `PartIV.EQO.oneCell_of_chain` (`oneCell_of_steps`, `countSa_of_limits`, `untwistedCountU_of_countSa`) | `EQLiterature K → Chain K 𝔞 → OneCell K 𝔞` | Proposition `nc:prop:onecell`: Steps 1 and 4 of its proof, and the end of Step 3 |
| `PartIV.EQI.integralB_of_primeSum` (`qProdForm_of_primeSum`) | `Delange → D1Form K → (∀ γ ≠ 1, PrimeSum K γ) → IntegralB K` | Lemma `nc:lem:integral`(b) |
| `PartIV.PFW.withinPattern_of` | `HeckeThick → XiAvgStep → Unfold → Approx → PF.WithinPattern K 𝔞` | Step 6, first half, of the proof of `nc:prop:F` |
| `PartIV.PFW.patternAverage_of` (`pat_eq_iff_orbitP`) | `OrbitsOccur K 𝔞 → PF.PatternAverage K 𝔞` | Step 6, second half |
| `PartIV.PF.propFTypical_of_steps`, `PartIV.FibF.propositionF_of` | `WithinPattern → PatternCount → PatternAverage → PropFTypical`; `PropFTypical → PropFExceptional → PropositionF` | the combination at the end of Step 6; Proposition `nc:prop:F` from its two halves |
| `PartIV.Lim.propLimit` | `TheoremE → PropositionF → LemmaT → … → PropLimit K 𝔞 c` | Proposition `nc:prop:limit` |
| `PartIV.Arch.ncMainAt_of_sections''` | the section-level results give `NcMainAt K` | proof of Theorem `nc:thm:main` (lower bound) |
| **`PartIV.Asm3.propositionF`**, **`PartIV.Asm3.theoremEQ`**, **`PartIV.Asm3.ncMainAt_of_remaining`** | from A5 and A6 | **Proposition `nc:prop:F`, Theorem `nc:thm:EQ`, Theorem `nc:thm:main` (lower bound)** |

### C4. Where the three open results stand

* Theorem `nc:thm:EQ`: open are Lemmas `nc:lem:char`, `nc:lem:dirichlet`, `nc:lem:weak`,
  `nc:lem:cellmeasure`, Steps 2 and 3 of `nc:prop:onecell` (with Lemma `nc:lem:G0`, the analytic
  half of `nc:eq:group` and (SW) inside), the lattice point count, and the two analytic inputs
  of `nc:lem:integral`(b).
* Proposition `nc:prop:F`: open are `nc:eq:unfold`, `nc:eq:approx`, `nc:eq:xiavg` (given
  `nc:eq:Ppsi`) and "every family of local orbits occurs"; Step 7 and `nc:eq:patterns` are done
  given (L).
* Everything else on the chain to `nc:thm:main` (Lemma R, Theorem E given (L), norm Kneser,
  Proposition N, the limit theorem, the two-set inequalities) has no (P) hypothesis left.

### C5. Not formalized, and not needed for the theorems of this file

(`lean/PARTS-III-IV-PLAN.md`, Section 1.) Sharpness in Theorem A and `qr:thm:MSall`; Proposition
`nc:prop:D`; Theorem `cm:thm:main` and Corollary `cm:cor:MSstar` as theorems (Part III is used
only through the lemmas that Part IV transfers); the values `κ_{ℚ(i)} = c_□`,
`κ_{ℚ(√-3)} = c_△` (`qr:thm:gap`(a); `κ = PartIII.kappaMin` has these values by definition); the
refined constants of Theorem B (`1.307` etc.) and Lemma `nc:lem:oddram`; Theorem `qr:thm:C` by
the paper's route (Louboutin, nine PARI/GP values); the explicit constant in `nc:eq:sigmabox`
and in Lemma `nc:lem:orbit`. Stated and not used by the theorems of this file:
`PartIV.LocalNorms` (Lemma `nc:lem:localnorms` for the Haar measure; not proved, the finite-level
count `NCC.normClassCount` is used instead), `PartIV.HasseIntegral` (`SettingStatements.lean`),
`PartIII.NonCM.OddRam` (Lemma `nc:lem:oddram`; not proved).
