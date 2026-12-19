# Parts III and IV in Lean: what the rigidity theorems need, and a plan

Written 19 December 2026 (about 23:00 UTC), from the paper in `../hexagon/` (`part1.tex` labels `qr:`,
`part2.tex` `ds:`, `part3.tex` `cm:`, `part4.tex` `nc:`) and the Lean files as they stood then.
Line counts of the paper are lines of the `.tex` files (about 70 lines to a page of the 182-page PDF).
Statements about Mathlib are from a grep of `.lake/packages/mathlib` (v4.37.1), not from memory.

New Lean files that go with this plan: `ArithmeticRigidity/PartIII/Statements.lean` (444 lines) and
`ArithmeticRigidity/PartIII/Quadratic.lean` (249 lines); no `sorry`, axioms `propext`,
`Classical.choice`, `Quot.sound`; `lake build ArithmeticRigidity.PartIII.Quadratic` passes. They are
not yet imported by `ArithmeticRigidity.lean` (existing files were not edited).

## 1. Summary

1. The final Lean theorems (`theoremD`, `erdos_fishburn_strong_large_k`, `theoremC`, Corollary E) use
   Parts II to IV only through two `sorry`s:
   `paper_dense_subsets_and_gap : ∃ κ, DenseSubsetBound κ ∧ Gap κ` (`Inputs.lean`) and
   `paper_dense_subsets_general : ∃ κ, DenseSubsetBoundGeneral κ ∧ Gap κ` (`Price.lean`).
   **The function `κ` is existentially quantified.** So the Lean target is weaker than Theorems A and B
   of the paper: it needs no sharpness, and it does not need the value of `κ_K`, only lower bounds with
   the constants `c_△` at `ℚ(ω)`, `c_□` at `ℚ(i)` and `1.066` at every other field.
   `PartIII.inputs_of_minimal` proves exactly this: the three inputs follow from
   `MS*(ℚ(ω), κ')` for `κ' < c_△`, `MS*(ℚ(i), κ')` for `κ' < c_□`, and `MS*(K, κ')` for `κ' < 1.066`
   and every other `K`. The first two are now proved from the Main Theorems of Part II
   (`PartIII.msstar_Qi`, `msstar_Qω` in `Quadratic.lean`), so
   ```lean
   theorem inputs_of_partII_and_other_fields (hG : MainTheoremGauss) (hE : MainTheoremEisenstein)
       (hother : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → ∀ κ' : ℝ, κ' < 1.066 → MSstar K κ') :
       DenseSubsetBound kappaMin ∧ DenseSubsetBoundGeneral kappaMin ∧ Gap kappaMin
   ```
   **The single remaining statement about Parts III and IV is `hother`.**
2. **Part IV is needed in full generality** (every signature `(e, l, s)`, every ideal class for
   Theorem C; the ideal `𝒪_K` and equal radii for Theorem D). Goel's list `𝒦_C` is a finite set of
   conjugation-stable non-real number fields about which nothing else is known (`GoelHypothesis` has
   `∃ 𝒦 : Set CField, 𝒦.Finite`), so one cannot restrict to CM fields, to bounded degree, or to a known
   list. A proof for CM fields only would discharge nothing.
3. **Not needed for the Lean target:** Theorem `qr:thm:A` (norms in boxes), Theorem `qr:thm:B`
   (distances of full model sets), Theorem `qr:thm:PCM` and all of Section `qr:sub:EQ`, the table of
   `c_K` and the scans of Section `qr:sub:values`, Proposition `nc:prop:D` (diamonds, sharpness),
   Theorem `cm:thm:main` and Corollary `cm:cor:MSstar` *as theorems* (Part III is a second proof for CM
   fields), and the evaluation `κ_{ℚ(i)} = c_□`, `κ_{ℚ(√-3)} = c_△` (Theorem `qr:thm:gap`(a)) if `κ` is
   chosen as in item 1. Of Part III only the lemmas that Part IV cites "by transfer" are needed
   (list in Section 3 below); that is most of its text.
4. **Needed:** the lower bound of Theorem `nc:thm:main` for every field other than the two quadratic
   ones (about 4,000 lines of the paper: Part IV Sections 2 to 9, and the lemmas of Part III and
   Part II they cite), and a lower bound `κ_K ≥ 1.066` for these fields: Theorem `qr:thm:C` for CM
   fields (or Remark `qr:rem:shortgap` plus one field, see Section 4) and Theorem `nc:thm:kappa` for
   the others.
5. There is no route that avoids the constant `κ_K`: the proof of `nc:thm:main` produces
   `κ_K = β_K · (geometric factors)`, where `β_K` is the density of relative norms (Hecke, Delange,
   Hasse), and the comparison with `1.066` is then a statement about class numbers, regulators and
   discriminants. Without the sharp factors `2^l 6^s` the bounds do not reach `c_□` (Remark
   `nc:rem:rests`), so the sharp two-set inequalities of Section `nc:sub:twoset` are needed as well.
6. Size, honestly: the `ℤ[i]` case took about 32,000 lines for 1,640 lines of paper (Part II,
   Sections 2 to 7), i.e. about 20 lines of Lean per line of paper, in a completely explicit setting
   (`ZMod m × ZMod m`, `ℤ_[p]`, `GaussianInt`). The general theorem is about 4,000 lines of paper in a
   setting where Mathlib has the objects but few of the theorems. My estimate is **120,000 to 200,000
   lines and 50 to 80 worker-sessions** for `nc:thm:main` relative to the classical theorems, plus
   **15,000 to 30,000 lines and 8 to 12 sessions** for the two lower bounds for `κ_K`. This is four to
   seven times Part II. It cannot be finished in a 24-hour extension. What can be finished quickly is
   in Section 6.

## 2. What the Lean inputs transcribe, and where they differ from the paper

| Lean | paper | remarks |
|---|---|---|
| `DenseSubsetBound κ` (`Inputs.lean`) | Theorem A (`qr:thm:introA`), first assertion, for `𝔞 = 𝒪_K` and all radii equal to `R`: then `∏_σ R_σ = R^{[K:ℚ]}`, `N𝔞 = 1` | faithful; `intBox K R` is Goel's `B_K` |
| `MSstar K κ` (`Price.lean`) | Definition `qr:def:MSstar` | faithful (`κ` any real; `𝔞 ≠ 0`) |
| `DenseSubsetBoundGeneral κ` | first assertion of Theorem `qr:thm:MSall`: `MS*(K, κ')` for all `κ' < κ_K` | faithful |
| `Gap κ` | Theorem B (`qr:thm:introB` = `qr:thm:gap`), first sentence | faithful as three conjuncts on a function `κ` |

Places where the Lean inputs do not say what the paper's theorems say (none makes a Lean theorem
false; all make the Lean inputs *weaker* than the paper):

1. **`κ` is not the paper's `κ_K`.** The inputs are asserted as `∃ κ, …`. Nothing in the existing
   files defines `κ_K` (formula `qr:eq:kappaintro`). Consequence: the `sorry`s are implied by, but do
   not imply, Theorems A and B. `Statements.lean` now defines the paper's constant (`PartIII.kappa`) and
   proves both routes: `paper_inputs_of_partIV` (inputs for the paper's `κ_K`) and `inputs_of_minimal`
   (inputs for a `κ` with values `c_△`, `c_□`, `1.066`).
2. **Sharpness is absent.** The second assertion of Theorem A ("`κ_K` cannot be replaced by a larger
   one"), "`MS*(K_0, κ)` fails for `κ > κ_{K_0}`" in `qr:thm:MSall`, and the refinements of Theorem B
   (`c_K ≥ 1.118, 1.089, …`, `κ_K² ≥ 1.307`) are not in the inputs, and no Lean theorem uses them
   (sharpness at `ℚ(i)`, `ℚ(ω)` enters `TheoremDFull.lean` through Landau's and Bernays's theorems).
3. **Dependence of `n₁` on the ideal class only** (Theorem A, remark after `qr:def:MSstar`) is not in
   `MSstar`; `PriceDeduction.lean` proves the uniformity it needs itself.
4. `DenseSubsetBound κ` is not literally a special case of `DenseSubsetBoundGeneral κ` when `κ_K < 0`
   and `τ > 1` (then `(1 - τ) κ_K > 0`). For `κ ≥ 0` it is: `denseSubsetBound_of_general` (new, proved).
   This deduction was missing; with it the two `sorry`s reduce to one.
5. `Gap` asks for `1.066 ≤ κ_K`, but the three headline theorems use less: `theoremD_of_inputs` and
   `theoremC_of_inputs` use `c_□ ≤ κ_K` for `K ≠ ℚ(ω)` (the latter literally: `field_step` takes
   `hgap : ∀ K, K.K ≠ Qω → cSq ≤ κ K`). Only `two_fields_of_inputs` (Corollary `qr:cor:sharpconstant`(a),
   "for `c < 1.066` the field is `ℚ(√-3)` or `ℚ(i)`") and the remark on proportions in
   `CorollaryEFull.lean` use the number `1.066`. This matters for the cost of the CM gap (Section 4).

`Statements.lean` (ISSUES block there) expresses `κ_K` with primes of `K` instead of primes of `F`:
`r` = number of primes `𝔓` of `𝒪_K` on whose residue field conjugation acts trivially, and
`E = ∏_{𝔓 = conj 𝔓} (1 - N𝔓⁻¹)⁻¹`; `L(1,χ) = ρ_K/ρ_F` with Mathlib's `dedekindZeta_residue` (which is
defined by the class number formula and proved to be the residue); `|d_F| N𝔡 = |d_K|/|d_F|`. I checked
the definition by hand at `ℚ(i)`: it gives `(4/π) 2^{-1/2} ∏_{p≡3(4)} (1-p⁻²)^{-1/2} = c_□`.

## 3. The chain for the lower bound (`DenseSubsetBound`, `DenseSubsetBoundGeneral`)

`qr:thm:introA` (first assertion) ⇐ `qr:thm:MSall` (first assertion) ⇐ `nc:thm:main` by a change of
normalisation (`δ = δ' √|d_K| (2π)^{-e-2s} 4^{-l}`, `τ₀ = 1 - κ/κ_K`; proved in Lean:
`msstar_of_ncMainAt`). The paper's own dependency statement is Section `qr:sub:depends`; the list of
what Part IV imports is Section `nc:sub:status`. The proof of `nc:thm:main`:

| step | labels | paper lines | what it is | classical theorems |
|---|---|---|---|---|
| setting, units, orbit count | `nc:lem:U1`, `nc:lem:orbit` (Part IV §2) | 285 | `U¹ = {u : u τu = 1}` has rank `k = l+s`; points of one `U¹`-orbit in a box | Dirichlet unit theorem, Kronecker |
| **norms by type** | `nc:thm:EQ`, with `nc:lem:hasse`, `nc:lem:dirichlet`, `nc:lem:weak`, `nc:prop:onecell`, `nc:lem:integral`, `nc:lem:T` (§3) | 710 | number of relative norms of elements of `𝔞` in a cell, with signs/arguments at infinity and local conditions at finite places; the constant `β_K` | **Hecke** (Grössencharacters of `F` and `K`, arbitrary infinity type: entire, no zero on `Re s = 1`), **Delange** (exponent `1/2`), **Hasse norm theorem** with local norm residue symbols |
| algebra of fibres | `nc:lem:fibre`, `nc:lem:reduced`; `cm:lem:fibre`, `cm:lem:fibreideals`, `cm:lem:G`, `cm:lem:window` (§4; Part III §3) | 145 + 180 | fibres `Φ_ν = {d ∈ 𝔞 : N d = ν}` as sets of ideals; window factorisation | Hilbert 90, unique factorisation of ideals, reduced bases |
| sieve and Lemma R | `nc:lem:R`, `nc:lem:count`, `nc:lem:X`; `cm:lem:comb`, `cm:lem:mainterms`, `cm:lem:splitsieve`, `cm:lem:lattice`, `cm:lem:onelattice`, `cm:lem:dich`, `cm:lem:R`, `cm:lem:X` (§5; Part III §4) | 185 + 470 | block sieve for split primes; exponential sums over sifted ideal lattices ("the largest of the transfers") | Mertens for `K` and for `ℚ` (with remainder `O(1/log y)`), prime ideal theorem, reduced bases (Hermite/LLL) |
| identity, reduction | `nc:lem:identity`, `nc:lem:red`; `cm:lem:red`, `ds:lem:red`, `ds:lem:HR` (§6) | 80 | circle-method identity for the number of pairs at squared distance `ν`, modulo `U¹` | Halberstam–Richert (as in Part II) |
| Theorem E | `nc:thm:E`; `cm:thm:E` (§7; Part III §5) | 210 + 150 | fibre sums on minor arcs | — (uses Lemma R, Lemma X) |
| two-set inequalities | `nc:lem:twoset`, `nc:lem:sections`, `nc:lem:line`, `nc:lem:hyp`, `nc:prop:geomean` (§8.1) | 360 | sharp constants `1` (Lorentzian) and `6/π` (complex) for `(x,y) ↦ xy`; new | Brunn–Minkowski in the plane (in Lean: `PartII/BrunnMinkowski.lean`) and on the line |
| norm Kneser, fibre measure, Prop. N | `nc:thm:NKinf`, `nc:def:fibre`, `nc:lem:fibreprops`, `nc:prop:N`; `cm:def:local`, `cm:lem:local`, `cm:thm:NK`, `cm:lem:fibreprops`, `cm:prop:N`; `ds:lem:Linf`, `ds:thm:NK` (§8.2–8.4; Part III §6.1, 6.2, 6.4) | 220 + 250 | local norm measures at all finite places, Kneser inequality on the adelic group | index of the local norm group of a quadratic extension of local fields; Lebesgue differentiation |
| Proposition F | `nc:prop:F`; Steps 2, 3, 5, 7 of `cm:prop:F`; `cm:lem:T` (§9; Part III §6.3) | 285 + 250 | equidistribution of fibres on `K¹_ℝ × Γ_f / U¹` | Hecke (prime ideal theorem with Grössencharacters), weak approximation, extension of characters, Stone–Weierstrass on compact abelian groups |
| limit theorem, proof | `nc:prop:limit`, proof of `nc:thm:main`; Steps 0, 1 of `cm:sub:compact`, `cm:lem:transfer` (§10; Part III §7) | 235 + 270 | compactness argument (ineffective) | Prokhorov, Lebesgue differentiation |

Total: about 2,700 lines of Part IV (lines 320 to 3032) and about 1,300 lines of Part III, plus the
places where these cite Part II "word for word". Not on the chain: Part IV §11 (`nc:prop:D`).
The asymptotic count of norms is used in exactly three places (Lemma `nc:lem:count`, the last line of
`nc:lem:X`, Step 7 of `nc:prop:F`) and in the limit theorem.

What Mathlib v4.37.1 has for the classical theorems:

| theorem | Mathlib | status for us |
|---|---|---|
| number fields, `𝓞 K`, infinite places, embeddings, discriminant, class group finite, units (Dirichlet), regulator | yes (`NumberTheory/NumberField/*`) | usable |
| class number formula | yes: `NumberField.dedekindZeta_residue` (defined by the formula), `tendsto_sub_one_mul_dedekindZeta_nhdsGT`; ideals of bounded norm `Ideal/Asymptotics.lean` | usable; `dedekindZeta` is only the Dirichlet series for `Re s > 1` (no continuation, no Euler product, no functional equation) |
| CM fields | yes (`CMField.lean`): `IsCMField`, `complexConj`, `indexRealUnits ∈ {1,2}`, `regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv` (`R_K/R_F = 2^{g-1}/Q`) | exactly what Lemma `qr:lem:51` needs |
| Hecke characters and `L`-functions | only definitions (`HeckeLFunction.lean`: characters of the idele class group, the formal Euler factors) | Hecke's theorem (continuation, non-vanishing on `Re s = 1`) and the prime ideal theorem are **absent**: hypotheses |
| Delange's Tauberian theorem | Wiener–Ikehara only (`LSeries/WienerIkehara.lean`, the case of a simple pole) | exponent `1/2` **absent**: hypothesis (`PartII.Classical.DelangeTauberianHalf` exists) |
| Hasse norm theorem, norm residue symbols, local class field theory | absent (no Artin map, no local norm index) | hypothesis; the unramified and tamely ramified quadratic cases can be proved by hand as in `PropFHaar.lean` |
| Chevalley's ambiguous class number formula | absent | hypothesis (only the inequality `h_K ≥ h_F 2^{t-1}/[U : U ∩ N K^×]` is used) |
| monotonicity of the completed zeta function (`Ξ`), functional equation of `ζ_K` | absent (only `ζ_ℚ`) | hypothesis |
| Louboutin's bounds (L1), (L2) | absent | avoidable (Section 4) |
| Mertens for number fields | absent (for `ℚ` Part II has hypotheses) | hypothesis |
| Minkowski's convex body theorem | yes (`MeasureTheory/Group/GeometryOfNumbers.lean`, `CanonicalEmbedding/ConvexBody.lean`) | usable |
| Kronecker (conjugates of absolute value 1) | yes (`NumberField.Embeddings.pow_eq_one_of_norm_eq_one`) | usable |
| Hilbert 90 | yes (`GroupCohomology/Hilbert90.lean`) | usable |
| weak approximation | yes for absolute values (`Analysis/AbsoluteValue/Equivalence.lean`, `InfinitePlace`) | usable |
| adeles, completions at finite places | yes (`AdeleRing.lean`, `FiniteAdeleRing.lean`, `Completion/*`); Haar measure on them: generic only | the local norm measures must be built |
| relative discriminant | absent as such; `differentIdeal`, `Ideal.relNorm` exist | avoid: `|d_F| N𝔡 = |d_K|/|d_F|` |
| Stone–Weierstrass | yes; density of characters on a compact abelian group: not as a theorem | small proof or hypothesis |
| Brunn–Minkowski | no; in the project for the plane (`PartII/BrunnMinkowski.lean`) | usable |
| reduced bases (Hermite) | no | short proof or hypothesis |

## 4. The chain for the gap (`Gap`)

`Gap κ` for the paper's `κ_K` is `qr:thm:gap` (a), (b), (c).

(a) `κ_{ℚ(√-3)} = c_△`, `κ_{ℚ(i)} = c_□`: 12 lines of the paper, but in Lean it needs the class number,
regulator, roots of unity and discriminant of the two fields and the splitting of primes in them
(about 2,000 to 3,000 lines each). **Avoidable**: with the `κ` of `inputs_of_minimal` these two values
are true by definition.

(b) CM fields, `c_K ≥ 1.066` (`qr:thm:C`, proof `qr:sub:proofC`, about 130 lines): Lemma `qr:lem:51`
(class number form of `c_K²`; class number formula for `K` and `F`, `R_K/R_F = 2^{g-1}/Q`, both in
Mathlib), Lemma `qr:lem:52` (genus bound `h⁻ ≥ 2^{r-1}`, from Chevalley), Lemma `qr:lem:53`
(`√d_F/ρ_F ≥ 1`, from Louboutin (L1)), Louboutin's (L2) for `g = 2, w = 6`, a case analysis on the
number `w` of roots of unity (`φ(w) | 2g`), and **nine values of `c_K` for cyclotomic fields computed
with PARI/GP** (conductors 12, 5, 8, 7, 9, 15, 16, 20, 24). The nine values need class numbers and
regulators of fields of degree up to 8; without `native_decide` this is the most expensive item of the
whole gap, and (L1), (L2) are not in Mathlib.

A cheaper route, which I checked against the numbers in the paper: **Remark `qr:rem:shortgap`** proves
`c_K² ≥ (48/π²)^g T J/(π w)` from the class number formula, Chevalley (in the sharpened form
`h⁻ ≥ Q 2^{r-1}`) and the residue bound `ρ_F ≤ 2√d_F ζ_F(2)/π^g` (Lemma `nc:lem:residue`, from (Ξ)),
with no table and no computation. Its cases give `c_K² ≥ 1.2510` (`g = 1`), `> 1.254` (`g = 2`,
`w ≤ 10`), `> 2.03` (`g = 3`), `> 5.93` (`g = 4`), `> 4.33` (`g ≥ 5`), all above `1.066² = 1.1364`, and
`> 1.019` in the one remaining case `g = 2`, `w = 12`, which is the single field `ℚ(ζ₁₂)`. So:

* for the headline theorems (`theoremD`, `theoremC`, Corollary E), which need only `κ_K ≥ c_□`, the
  remark suffices (`CMGapWeak` in `Statements.lean`), if `Gap` is weakened as in Section 2, item 5;
* for `Gap` as it stands (`1.066`), the remark plus **one** field: for `ℚ(ζ₁₂)` the class number form
  gives `c_K² = (128/π³) h_K E/(Q h_F² R_F) ≥ 128/(2π³ log(2+√3)) = 1.567` from `h_F = 1` for
  `ℚ(√3)` (Minkowski bound, in Mathlib), `R_F ≤ log(2+√3)`, `Q ≤ 2`, `h_K ≥ 1`, `E ≥ 1`. (This
  computation is mine, not the paper's; it replaces the nine certified values. It should be checked
  again before it is relied on.)

(c) Fields that are not CM, `κ_K² ≥ 1.307` (`nc:thm:kappa`, Part IV §12, 585 lines):
`nc:lem:reg` (relative regulator), `nc:lem:chev`, `nc:prop:23` (class number form of `m_K`),
`nc:lem:residue`, `nc:lem:vol`, `nc:lem:avoid`, `nc:thm:packing` (packing bound for the lattice of
units of relative norm one), `nc:thm:l0`, `nc:lem:plus`, `nc:thm:l1`. Classical: class number formula
(Mathlib), Chevalley (absent; the paper says its exact form matters and "has to be checked at a
source"), (Ξ) (absent), Minkowski (Mathlib), Kronecker (Mathlib). Hasse's theorem enters only through
`nc:lem:oddram`, which raises the bound for `l = 0` from `1.2369` to `1.533`; since
`1.2369 > 1.1364`, the Lean target does not need it. This section is independent of the rest of
Part IV and is self-contained mathematics about one number; it is a good parallel package.

## 5. Effort

Reference: Part II for `ℤ[i]`, Sections 2 to 7 (1,640 lines of paper), is 32,000 lines of Lean in
about 12 worker-sessions, relative to ten classical statements; the port to `ℤ[ω]` is at 16,000 lines
and not finished.

| component | paper lines | Lean lines (estimate) | sessions | risk |
|---|---|---|---|---|
| A. statements, `κ_K`, deductions of the inputs (done: `Statements.lean`) | 100 | 444 (done) | done | — |
| B. `MS*` at `ℚ(i)`, `ℚ(ω)` for all ideals and radii from the Main Theorems of Part II (Remark `qr:rem:quadraticMS`) (done: `Quadratic.lean`) | 15 | 250 (done) | done | — |
| C. Gap, CM fields: `qr:lem:51`, genus bound, residue bound, Remark `qr:rem:shortgap`, `ℚ(ζ₁₂)` | 200 | 8,000–15,000 | 4–6 | medium: bounds for `w`, `ζ_F(2) ≤ ζ(2)^g`, the different at primes above 2 |
| D. Gap, non-CM fields: Part IV §12 | 585 | 12,000–20,000 | 5–8 | medium: relative regulator, packing in `K¹_ℝ` |
| E. general infrastructure for `K/F`: conjugation on `𝓞_K`, places of the three kinds, model sets and windows, `U¹`, completions `𝓞_{F,v}`, local norm sets and measures | — | 10,000–15,000 | 5 | medium |
| F. norms by type, `nc:thm:EQ`, from Hecke, Delange, Hasse | 710 | 25,000–40,000 | 10–15 | **high**: Grössencharacters in ideal form, Dirichlet series with prescribed valuations, uniformity in the shape of the box |
| G. sieve and Lemma R for ideal lattices (`cm:lem:comb` … `cm:lem:R`, `nc:lem:R`) | 655 | 20,000–30,000 | 8–12 | medium (Part II has the model: about 5,600 lines for Lemma R over `ℤ[i]`) |
| H. fibres, Theorem E, Lemma X (`nc:lem:fibre` … `nc:thm:E`) | 765 | 15,000–25,000 | 6–10 | medium |
| I. two-set inequalities (`nc:lem:twoset`, `nc:prop:geomean`) | 360 | 6,000–10,000 | 3–4 | low–medium: real analysis only; independent of everything else |
| J. norm Kneser at all places, fibre measure, Propositions N and F | 1,000 | 25,000–40,000 | 10–15 | **high**: harmonic analysis on `K¹_ℝ × Γ_f / U¹`, infinite Haar measure on a hyperbola |
| K. limit theorem and proof of `nc:thm:main` | 505 | 10,000–15,000 | 4–6 | medium (Part II Section 7 is the model: 4,000 lines) |

Sum for the lower bound (E to K): 110,000 to 175,000 lines, 46 to 67 sessions, if nothing goes wrong;
my range in the summary (120,000 to 200,000; 50 to 80) allows for the proofs "by transfer", which are
shorter in the paper than they will be in Lean. C and D add 20,000 to 35,000 lines. The classical
hypotheses that remain at the end: Hecke (two forms), Delange, Hasse with local symbols, Mertens for
`K`, Chevalley, (Ξ), Halberstam–Richert, and the ones Part II already has.

A cheaper intermediate result, in the style of `Final.mainTheoremGauss_final`: prove `nc:thm:main`
**relative to `nc:thm:EQ`** (and Lemma R, Proposition F) as hypotheses stated in Lean. That removes F
and the hardest parts of G and J from the first pass (about 40%), and leaves a statement "Theorem
`nc:thm:main` from three results of the paper and the classical theorems", as was done for `ℤ[i]` in
round five.

## 6. Recommended order and the first three work packages

Order: A (done) → B (done) → C and D and I in parallel (independent of each other and of the main proof) →
E → K, H, G, J against stated hypotheses → F.

Reason for the order: B, C, D reduce the two `sorry`s of `Inputs.lean`/`Price.lean` to the single
statement "`nc:thm:main` for every field other than `ℚ(i)`, `ℚ(ω)`", with the gap machine-checked
relative to Chevalley and (Ξ). They are finite, they test the definition of `κ_K` in
`Statements.lean` against Mathlib's class number formula, and they do not depend on design decisions
for the main proof.

**Done in this session (B): `PartIII/Quadratic.lean`.** `msstar_Qi`, `msstar_Qω`: `MS*` at the two
quadratic fields for all ideals and radii from `MainTheoremGauss`, `MainTheoremEisenstein`, by
(i) invariance of `MS*` under `𝔞 ↦ α𝔞` (`msstar_of_one`), (ii) `𝒪_K` principal
(`isPrincipalIdealRing_Qi` from Mathlib's discriminant bound, `isPrincipalIdealRing_Qω` from
`three_pid`), (iii) a quadratic field has two embeddings (`radii_eq_of_degree_two`),
(iv) `denseSubsetBound_gauss`, `denseSubsetBound_eisenstein` of `PartII/Reduction.lean`. With
`Final.mainTheoremGauss_of_literature` the `ℚ(i)` part of both `sorry`s is machine-checked relative
to the literature.

The next three packages:

**Package 1 (C): `PartIII/ClassNumberForm.lean`, `PartIII/GapCM.lean`.**
Goal: `PartIII.CMGap` (or first `CMGapWeak`) from
```lean
def ChevalleyQuadratic : Prop   -- (Ch) of nc:sub:cited for K/F, as the inequality
                                -- h_K * 2 * [𝓞_F^× : 𝓞_F^× ∩ N(K^×)] ≥ h_F * 2 ^ (r + e)
def XiMonotone : Prop           -- (Ξ): ξ_F(1) ≤ ξ_F(2) for every number field F
```
Steps: Lemma `qr:lem:51` for `PartIII.kappa` (uses `dedekindZeta_residue_def` for `K` and `F` and
`IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv`; first show that a `CField`
with `IsCM` is an `IsCMField` with `K⁺ = K.F`); `h⁻ ≥ Q 2^{r-1}`; Lemma `nc:lem:residue` for totally
real `F`; `ζ_F(2) ≤ ζ(2)^g`; `N𝔡_𝔭 ≥ N𝔭` (odd) and `≥ N𝔭²` (even), where the definition of `r` and
`E` by primes of `K` has to be matched with the different; the case analysis on `w`; `ℚ(ζ₁₂)`.
Sub-goal worth a first session on its own, because it validates `kappa`: Lemma `qr:lem:51`.

**Package 2 (D): `PartIII/GapNonCM.lean`** (several files).
Goal: `PartIII.NonCMGap` (or the weaker `1.066 ≤ kappa K`, which does not need `nc:lem:oddram`)
from `ChevalleyQuadratic` and `XiMonotone`. Steps in the order of Part IV §12: `nc:lem:reg`,
`nc:lem:chev`, `nc:prop:23`, `nc:lem:residue`, `nc:lem:vol`, `nc:lem:avoid`, `nc:thm:packing`,
`nc:thm:l0`, `nc:lem:plus`, `nc:thm:l1`. Mathlib: Minkowski, Kronecker, the unit lattice and regulator.

**Package 3 (I): `PartIV/TwoSet.lean`.**
Goal: Theorem `nc:lem:twoset` (b), (c): for nonempty compact `W, W' ⊂ ℝ²`,
`Leb {(x-x')(y-y')} ≥ min(|W|, |W'|)`, and for nonempty compact `W, W' ⊂ ℂ²` the planar measure of
`{(z₁-z₁')(z₂-z₂')}` is at least `(6/π) min(|W|, |W'|)`; part (a) is `ds:lem:Linf`, already in
`PartII/NormKneser.lean`. Then Proposition `nc:prop:geomean` if `nc:thm:NKinf` needs it. Inputs: none
(`PartII/BrunnMinkowski.lean` has Brunn–Minkowski in the plane; the case of the line is proved in the
paper where it is used). Pure real analysis, independent of every other package, and it is the new
mathematics of Part IV that makes the constant reach `c_□`; a good candidate for an early check of
the paper.

Decision for Alon/the coordinator before C starts: keep `Gap` with `1.066` (then C includes `ℚ(ζ₁₂)`,
and the Lean proof of the CM gap differs from the paper's proof of Theorem `qr:thm:C`, which uses the
nine PARI/GP values and Louboutin), or add a weaker `Gap'` with `c_□ ≤ κ_K` for the three headline
theorems and keep `1.066` only for Corollary `qr:cor:sharpconstant`(a).

## 7. What `Statements.lean` and `Quadratic.lean` contain

Definitions: `realSubfield`, `CField.F`, `sigE`, `sigL`, `sigS`, `IsCM`, `IsConjStablePrime`,
`IsRamifiedPrime`, `numRam`, `eulerE`, `residueK`, `residueF`, `LOneChi`, `betaK`, `kappa`;
statements (`def … : Prop`): `NcMainAt K`, `NcMain` (Theorem `nc:thm:main`, lower bound),
`KappaAtQω`, `KappaAtQi`, `CMGap`, `CMGapWeak`, `NonCMGap`.

Proved: `msstar_of_ncMainAt` (`nc:thm:main` ⇒ `MS*(K, κ')`, `κ' < κ_K`),
`denseSubsetBoundGeneral_of_ncMain`, `gap_of_statements`, `denseSubsetBound_of_general`,
`paper_inputs_of_partIV` (all three inputs for the paper's `κ_K`), `Qi_ne_Qω`, `gap_kappaMin`,
`inputs_of_minimal`, `inputs_of_partII_and_partIV` (all three inputs from `MS*` at the two quadratic
fields, `nc:thm:main` at the other fields, `CMGap` and `NonCMGap`). `Quadratic.lean` adds
`msstar_of_one`, `msstar_Qi`, `msstar_Qω` and `inputs_of_partII_and_other_fields`.

Not proved, and to be checked when Package 1 (C) starts: that `eulerE` converges, that `numRam` and
`eulerE` agree with the paper's `r` and `E` over primes of `F`, and that `sigE`, `sigL`, `sigS` are
the numbers of places of the three kinds (they are by `r₁(K) = 2l`, `r₁(F) = e + l`, `r₂(F) = s`).
