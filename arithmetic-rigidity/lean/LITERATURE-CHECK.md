# Check of the literature statements used by the Lean development

First version 21 December 2026; second version 2 January 2027, with one sentence corrected the same day after a
second reading, and with the count updated the same day, when two statements left the list.

Theorems C and D and Corollary E are proved in Lean from a list of classical theorems that the project states
and does not prove: the structure `Asm5.Remaining5`, and for Corollary E also Bernays' theorem
`PartI.BernaysTheorem`. They also use results of Price and Goel, which are treated in a section of their own
below. Anything follows from a false assumption, so the Lean theorems say something only if every statement of
the list is true. For this check each statement was compared with a published theorem and its conditions, and it
was also tested in the cases that a printed text may pass over, such as modulus 1, primes that divide the
modulus, imprimitive characters and small ranges.

## Result

1. **One statement was false, and it has been repaired.** Until 2 January 2027 the list contained the fundamental
   lemma of the sieve as Iwaniec and Kowalski print it (*Analytic Number Theory*, Lemma 6.3). The printed lemma is
   false in part of its range. The version of this file of 21 December 2026 reported no mismatch, because the
   Lean statement did agree with the book. The corrected lemma is now proved in Lean, so it has left the list.
   The section on the sieve lemma below gives the details.
2. **The other 30 statements agree with their sources.** For 28 of them a source was read, on 21 December 2026 or
   on 2 January 2027. The other two need no source: an estimate of a Bessel function is proved below, and Prachar's
   theorem for `ℤ[ω]` is proved in Lean from Delange's theorem. No comparison rests on memory any more, and no
   further error was found.
3. **A second reader found no false statement either.** On 2 January 2027 GPT-6.3 Astra, an AI model developed by
   OpenAI, read the 30 statements in the form in which they were sent to it, as S1 to S30 of
   [`Statements.lean`](../../requests-for-astra/2027-01-02/1-statements/Statements.lean), before it read this table,
   and it judged all 30 true as stated. For the statements about `ℤ[i]` and `ℤ[ω]` it gave arguments of its own,
   which do not rely on the sources named here, and its finite checks of them pass when they are run here. It also
   refereed the corrected sieve lemma and its proof, and recommended them with minor clarifications, which the note
   now has. It found one sentence of this file imprecise, in the row of `Classical.PracharTheorem`, and that
   sentence is corrected. The record is in
   [`../../requests-for-astra/2027-01-02-reply/`](../../requests-for-astra/2027-01-02-reply).
4. **Two of the 30 have left the list.** Prachar's theorem for `ℤ[ω]` and the separation of points by the
   characters of a compact abelian group are proved in Lean from other statements of the list, and since
   2 January 2027 `Remaining5` no longer states them. So 28 different statements remain. The tables below keep a
   row for each of the 30.

The comparison was made by sessions of Claude and read a second time by GPT-6.3 Astra, and no human has checked
it. It compares statements and does not check the proofs in the sources.

## How the statements are counted

`Remaining5` has 30 fields: 3 in `CommonLiterature`, 3 in `GeneralLiterature5` (Delange's theorem and the
extension and the density of characters, which mention no ring and no field), 6 in `GaussLiterature`, 5 in
`EisLiterature5`, 4 in `GapLiterature`, and 9 in `FieldLiterature5 K`, for every field `K` other than `ℚ(i)` and
`ℚ(ω)`. With Bernays' theorem there are 31. Three of these repeat others: `HeckeL` and `HeckeZeta` are assumed
both for `K` and for its subfield `F = K ∩ ℝ`, and Landau's theorem for `ℤ[ω]` is Bernays' theorem. So there are
28 different statements.

Until 2 January 2027 the list had 32 fields and 30 different statements. Two of them left it that day, because
they are proved in Lean from others.

- Prachar's theorem for `ℤ[ω]` follows from Delange's theorem: `Eis.pracharTheorem_of_delange` proves it from
  Delange's theorem for the exponent 1/2, and `EQ.delangeTauberianHalf_of_delange` (`PartIV/DelangeHalf.lean`)
  derives that case from `EQ.Delange`.
- The separation of points by the characters of a compact abelian group, `PFU.CompactAbelianSeparates`, follows
  from their density, `EQ.CharactersDense` (`PFU.compactAbelianSeparates_of_charactersDense` in
  `PartIV/CharactersSeparate.lean`). The second reading pointed this out and proved that the two statements are
  equivalent.

The second reading also showed that `Hecke.HeckeMertensWeak` follows on paper from `EQ.HeckeL` and `EQ.HeckeZeta`,
even with a bounded error. This deduction is not in Lean, and the statement stays in the list. Its part (i),
Mertens' theorem for the prime ideals of `K` with a bounded error, needs more than the Tauberian theorems at hand
(Delange's theorem in the list and Mathlib's Wiener–Ikehara theorem give asymptotic equivalence only), for
example a count of the ideals of bounded norm with an error term, which neither this project nor Mathlib has.

## The sieve lemma

Iwaniec and Kowalski print the estimate of Lemma 6.3 for all `z ≤ y`, where `y` is the level of the sieve (`D` in
Lean). They deduce it from their Theorem 6.1, which covers `z ≤ y^(1/β)` with `β = 9κ + 1`, and they apply that
theorem with `κ + 1` in place of `κ`, so their deduction covers `z^(9κ + 10) ≤ y` and no more. Near `z = y` the
estimate is false. `PartII/SieveLemmaAsPrinted.lean` proves the negation of the printed statement in
Lean: take `κ = 1`, a large prime `q`, `z = y = 2q`, and a density `g` that is supported on the two primes 2 and
`q`. The sign conditions force the lower weights to be −1 at 2 and at `q`, and the weight at `2q` vanishes, so the
lower sieve sum is close to −1/2, while the product that it should approximate tends to 0.

The corrected lemma, `LemmaRProof.FundamentalLemma`, has the same wording except for two points. The sign
conditions are claimed only for `n` dividing `P(D)`, because a prime `n ≥ D` violates the printed condition, and the
estimate is claimed only for `z ≥ 2` with `z^(9k + 10) ≤ D`, where `k` is `κ` rounded up to an integer. It is proved
in `PartII/SieveFundamentalLemma.lean` with the weights of the beta sieve, and the proof depends only on the three
standard axioms. The note [`sieve-lemma.pdf`](../sieve-lemma/sieve-lemma.pdf) gives the counterexample and the
proof in words. Lemma R uses the lemma with `κ = 2`, hence for `z^28 ≤ D`. This is why Lemma R is now stated for
`0 < γ ≤ 1/560` instead of `γ ≤ 1/20`. The theorems above it use only small `γ`, and their statements have not
changed.

A published source with a correct range is D. Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 19.1
(p. 195). It takes `D = y^u` with `u ≥ 1 + 2/(e^(0.53/κ) − 1)`, which is about 7.6 for `κ = 2`, and `D` large in terms
of `κ` and of the constant `C` of the dimension condition. Its error term is `O(u^(−u/2))`, with a constant that
depends on `κ` and `C`, and its weights may depend on the set of primes. Its dimension condition (Axiom 2, p. 187) is the same as ours:
`∏ (1 − ν(p)/p)^(−1) ≤ (log y₂/log y₁)^κ (1 + C/log y₁)`, the product over the sifting primes in `(y₁, y₂]`, for
`3/2 ≤ y₁ ≤ y₂`. Lean has the primes `w ≤ p < z` with `2 ≤ w < z`, and moving the end points a little turns one form
into the other with the same constant.

## The 30 statements

The letter in the last column says how the Lean statement is related to the source. **S** means that the source
states it, or states something more general. **D** means that it follows from what the source states by the short
argument given in the table. **P** means that it is proved in this file. **L** means that it is proved in Lean from
another statement of the list. The two rows marked **L** are the statements that have left the list.

### Statements that do not mention a ring (`CommonLiterature`)

| Lean statement | source | comparison | |
|---|---|---|---|
| `HRProof.HalberstamRichertInequality` | R. R. Hall, G. Tenenbaum, *Divisors*, Theorem 01, (0.5) to (0.7), p. 2 | The statements are the same: `f` is nonnegative and multiplicative, (0.5) is assumed for all `y ≥ 0`, and the conclusion holds for `x > 1`. Lean bounds the double sum (0.6) through its finite partial sums, which is equivalent because the terms are nonnegative. The proof at the end of this file confirms it for every `x > 1`. | S |
| `LemmaRProof.MertensProduct` | H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I*, Theorem 2.7(e), pp. 50–52 | The book has `∏_{p ≤ x} (1 − 1/p)^(−1) = e^(C₀) log x + O(1)` for `x ≥ 2`. The Lean inequality, for the primes `w ≤ p < z` with `2 ≤ w < z`, is the quotient of this formula at `z` and at `w`. For bounded `w` it holds as soon as `K` is large enough. | D |
| `LemmaRProof.BesselDecay` | none needed | The bound `abs(J(β, Y)) ≤ Y (abs(β) √Y)^(−3/2)` is proved at the end of this file with the constant `2/π` in place of 1. The conventions `e(t) = exp(2πit)`, `⟨β, u⟩ = Re(β ū)` and `N(u) = abs(u)²` were checked. | P |

### Statements about `ℤ[i]` and `ℤ[ω]` (`GaussLiterature`, `EisLiterature5`) and Bernays' theorem

| Lean statement | source | comparison | |
|---|---|---|---|
| `Classical.LandauTheorem` for `ℤ[i]` | Landau 1908; P. Moree, R. Osburn, arXiv math/0604163, Section 2 and its table | The constant is the Landau–Ramanujan constant `0.7642236536 = (π/4) c_□`. | S |
| `PartI.BernaysTheorem`, and `Eis.Classical.LandauTheorem`, which is the same statement | Bernays 1912; Moree–Osburn, (2.3), Theorem 4 and the table in Section 4 | The constant is `C(X² + XY + Y²) = 0.6389094054 = (π/(2√3)) c_△`. V. Blomer and A. Granville, Duke Math. J. 135 (2006), pp. 261 and 268, give a second source: with `K = 1/2` in their (1.5) and (1.6), `κ_D = (1/(g√π)) L(1, χ_{−D})^(1/2) ∏_{p ∣ D} (1 − 1/p)^(−1/2) ∏_{p inert} (1 − p^(−2))^(−1/2)`. For `D = 3` this gives `κ² = P₃/(2√3)`, which is the square of the Lean limit, and for `D = 4` it gives Landau's `b² = P₄/2`. | S |
| `Classical.PracharTheorem` for `ℤ[i]` | Prachar 1953, as stated by H. Iwaniec, Acta Arith. 29 (1976), (1.1) on p. 69 and p. 70 | Iwaniec has `B(x, k, l) ~ B_k x/√(log x)` with `B_k = B (4,k)/((2,k) k) ∏ (1 + 1/p)`, the product over the primes `p ≡ 3 (mod 4)` that divide `k`. The Lean limit is `B_k/B`. He assumes `(k, l) = 1` and `l ≡ 1 (mod (4, k))`. If 4 divides the modulus and `c` is not 1 modulo 4, the Lean value is 0, which is elementary because an odd sum of two squares is 1 modulo 4. If 4 does not divide the modulus, the second condition is automatic. For the moduli 1, 2, 3, 4, 5 and 8 the densities of the classes prime to the modulus add up to the share of the sums of two squares that are prime to it: 1, 1/2, 8/9, 1/2, 4/5 and 1/2. | S |
| `Eis.Classical.PracharTheorem` for `ℤ[ω]` | none needed | `Eis.pracharTheorem_of_delange` proves it for all moduli from Delange's theorem for the exponent 1/2, which is a case of `EQ.Delange`, and from Mathlib's Dirichlet L-functions. J. Schlitt, arXiv 2308.13959v2, Theorem 1.1, confirms it when the modulus is prime to 6. Since 2 January 2027 `Remaining5` no longer states it. | L |
| `Classical.HeckeMertensRayClasses` for `ℤ[i]` and for `ℤ[ω]` (2 statements) | M. Rosen, *A generalization of Mertens' theorem*, J. Ramanujan Math. Soc. 14 (1999), Theorem 4 with equation (29), and p. 12, which quotes Landau, Math. Z. 2 (1918), Satz LXXXIII | For a nontrivial character `χ` of finite order the sum of `χ(P)/N(P)` over `N(P) ≤ x` is bounded, and for the trivial character it is `log log x + O(1)`. The orthogonality relations for the characters of the ray class group modulo `m` give the sum over one ray class. Let `u` be the number of residue classes modulo `m` that contain units of the ring. There are `φ/u` ray classes, and a prime ideal in the ray class of `w` has `4/u` generators that are congruent to `w`. This gives the factor `4/φ`, and in the same way `6/φ` for `ℤ[ω]`. Lean states only the lower bound that is used. The primes of degree 2 and the ramified primes contribute `O(1)`. The moduli 1 and 2, for which units coincide, were checked separately. | D |
| `HRProof.MertensOneModFour`, `Eis.HRProof.MertensOneModThree` (2 statements) | Rosen, Lemma 2.4, for `ℚ(i)` and `ℚ(ω)` | The sum of `1/N(P)` over `N(P) ≤ x` is `log log x + O(1)`. A prime `p ≡ 1` modulo 4, or modulo 3, has two prime ideals of norm `p` above it, and the other primes contribute `O(1)`. So the sum of `1/p` over these `p ≤ x` is `½ log log x + O(1)`, and Lean keeps the upper bound for `x ≥ 2`. | D |
| `PropFProof.HeckeEquidistribution`, `Eis.PropFProof.HeckeEquidistribution` (2 statements) | S. Lang, *Algebraic Number Theory*, XV §5, Theorem 5 (p. 316) and Example 2 (p. 318) | Theorem 5 says that the sum of `χ(P)` over `N(P) ≤ x` is `o(x/log x)` for a Hecke character `χ` that is not trivial on the ideles of norm 1. The Lean character is `ψ((α)) = χ(α) (α/abs(α))^ℓ` with a character `χ` modulo `M`, and it is assumed to be nontrivial. It equals 1 at every positive integer that is 1 modulo `M`, so it is not a power of the norm, and so it satisfies the condition of the theorem. Lean sums over prime elements, so its sum is 4 times, or 6 times, the sum over prime ideals. An imprimitive character changes finitely many terms. | D |
| `PropFProof.GaussPrimeIdealTheorem`, `Eis.PropFProof.EisPrimeIdealTheorem` (2 statements) | Lang, XV §5, Theorem 4 (p. 315) | The number of prime ideals of norm at most `x` is asymptotic to `x/log x`. The limits 4 and 6 in Lean count generators. | S |

### The gap `κ_K ≥ 1.066` (`GapLiterature`)

| Lean statement | source | comparison | |
|---|---|---|---|
| `NonCM.ChevalleyAmbiguous` | S. Lang, *Cyclotomic Fields I and II*, Chapter 13 §4, Lemma 4.1 (p. 307) | For a cyclic extension `K/F` the lemma says that the number of ideal classes fixed by the Galois group is `h(F) e(K/F) / ([K:F] (E_F : N K^* ∩ E_F))`, where `e(K/F)` is the product of the ramification indices over all places of `F`, the archimedean ones included. For degree 2 this is `h_F 2^(r+e−1)/index`, with `r` ramified primes and `e` real places that become complex. Because `h_K` is at least this number, `h_F 2^(r+e) ≤ 2 h_K · index`, which is the Lean inequality. | S |
| `NonCM.XiMonotone` | Lang, *Algebraic Number Theory*, XIII §3, Theorems 2 and 3 (pp. 259–260) | Theorem 3 writes the completed zeta function as `F_k(s) = λ/(s(s − 1))` plus a sum of integrals that are positive for real `s`, with `λ = 2^(r₁) hR/w`. At `s = 2` this gives `λ ≤ 2 F_k(2)`. The left side of the Lean inequality is `λ`, by the formula for the residue in Theorem 2, and its right side is `2 F_k(2)`. No information about the zeros is needed. | D |
| `NonCM.DedekindZetaTwoLe` | Lang, VIII §2, p. 160 (the Euler product for `Re s > 1`) | For a prime `p` the Euler factors at 2 of the primes above `p` are at most `(1 − p^(−2))^(−1)` each, and there are at most `[F:ℚ]` of them. The product over `p` gives `ζ_F(2) ≤ ζ(2)^[F:ℚ]`. | D |
| `DedekindRamified` | Lang, III §1, Proposition 5 (p. 60); III §2, Proposition 8 (p. 62); III §3, Proposition 14 (p. 66); I §7, Corollary 3 of Proposition 21 (p. 26) | Lean calls a prime of `K` ramified if complex conjugation acts trivially modulo it, which means that the inertia group has order 2 and, by the corollary, that the ramification index is 2. By Proposition 8 such a prime divides the different of `K/F`. By Propositions 5 and 14 the norm of this different is `abs(d_K)/d_F²`. So the product of the norms of the ramified primes is at most `abs(d_K)/d_F²`. | D |

### Part IV (`GeneralLiterature5`, and `FieldLiterature5 K` for the other fields)

| Lean statement | source | comparison | |
|---|---|---|---|
| `EQ.Delange` | Delange 1954, Theorem III; G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Theorem II.7.28(i) | The case `a = 1`, `q = 0`, `ω = ϖ − 1 > −1` of Tenenbaum's theorem gives `A(x) ~ (g(1)/Γ(ϖ)) x (log x)^(ϖ−1)`. The Lean hypotheses are stronger than his: `g` and `h` are holomorphic at every point of `Re s ≥ 1`, and the formula holds for all `Re s > 1`. Lean writes `Re g(1)`, and `g(1)` is real under the hypotheses. | S |
| `EQ.HeckeL` (used for `K` and for `F`) | Lang, *Algebraic Number Theory*, XIV §7, Theorem 12, XIV §8, Theorem 14, and XV §4, Theorem 3 (p. 314); J. Neukirch, *Algebraic Number Theory*, VII (6.1), (6.11) to (6.14) (pp. 480–483) and (8.5) | By Theorems 12 and 14, `L(s, χ)` is entire unless `χ` is a power of the norm, and by Theorem 3 of Chapter XV it has no zero on `Re s = 1` if `χ` is not trivial on the ideles of norm 1. Lang's characters are characters of the idele class group, and the Lean definition `EQ.IsGrossen` is that of a Größencharakter modulo `𝔪` as in Neukirch (6.1). Neukirch (6.14) says that the two notions correspond to each other; the first version of this file had no source for this step. Lean also asks for values of absolute value 1 at the ideals that are not prime to `𝔪`, and it uses only the values at the ideals prime to `𝔪`. The Lean series omits the Euler factors at the primes that divide `𝔪`, and these factors vanish only on `Re s = 0`. The modulus 1 and imprimitive characters were checked. | S |
| `EQ.HeckeZeta` (used for `K` and for `F`) | Neukirch, VII (5.11); Lang, XV §4, Theorem 2 (p. 313) | The zeta function continues analytically to `ℂ` without the point 1, where it has a simple pole. It has no zero on the line `Re s = 1`, because Theorem 2 applies to the character `N^(it)` with `t ≠ 0`, as in Lang's proof of his Theorem 3. | S |
| `EQ.HasseNormTheorem` | Neukirch, VI (4.5); also Lang, IX §6 | For a cyclic extension an element of `K^*` is a norm if and only if it is a norm in every completion. Lean has the quadratic case. It writes the local condition as the solvability of `x² + N(δ) y² = a` over `F_v`, which always holds when `v` splits, and as positivity at the real places of `F` that become complex in `K`. | S |
| `EQ.LocalSymbols` | Lang, IX §3, Lemma 4, and VII §4 (p. 148) | For a quadratic extension of p-adic fields the norms have index 2. In the inert case they are the elements of even valuation. In the ramified case they do not contain all units, and they contain a neighbourhood of 1. This includes the primes above 2. | D |
| `EQ.SymbolProductFormula` | Lang, X §3, and XI §4, Theorem 3 | The Artin map on ideles is trivial on `k^*`, and its restriction to `k_v^*` has the local norms as its kernel. For a quadratic extension the number of places at which `a` is not a local norm is therefore finite and even. Lean assumes `a ≠ 0`. | D |
| `EQ.WeakApproximation` | Lang, II §1, Theorem 1 (pp. 35–37) | The theorem of Artin and Whaples says that `F` is dense in a finite product of its completions. Lean takes all archimedean places and a finite set of primes. | S |
| `EQ.CharacterExtension` | W. Rudin, *Fourier Analysis on Groups*, Theorem 2.1.4 (p. 36) | A continuous character of a closed subgroup of a locally compact abelian group extends to the group. The hypotheses are the same. Rudin's groups are Hausdorff, and Lean assumes this too. | S |
| `EQ.CharactersDense` | Rudin, Section 1.5.2 (p. 24) | The trigonometric polynomials are uniformly dense in the continuous functions on a compact abelian group. | S |
| `PFU.CompactAbelianSeparates` | Rudin, Section 1.5.2 (p. 24) | The continuous characters of a compact abelian group separate its points. `PFU.compactAbelianSeparates_of_charactersDense` proves it in Lean from `EQ.CharactersDense`: a continuous function that is 0 at a point `a ≠ 1` and 1 at `1` is within 1/3 of a combination of characters, so some character takes different values at `a` and at `1`. Since 2 January 2027 `Remaining5` no longer states it. | L |
| `Hecke.HeckeMertensWeak` | Rosen, Lemma 2.4; Lang, XV §5, Theorems 4 and 5 (pp. 315–316) | Part (i) is Rosen's lemma with a weaker error term. Part (ii) follows from Lang's two theorems by partial summation, and this deduction is proved in Lean (`Hecke.heckeMertensWeak_of_PIT`). Lean excludes the characters that are powers of the norm on the ideals prime to `𝔪`. | D |

## Price and Goel

These statements are not in the list, because they are recent results and not classical ones.

- Hypothesis P (`PriceHypothesis`) is the form in which Theorem C uses Price's Assertions A, B and C (Hexagon
  2612.03581v1). It is not a literal quotation. (P1) is Assertion A. (P2) and (P3) are Assertions B and C with the
  constants that his proofs give (see `Price.lean` and Remark `qr:rem:readings` of the paper). (P1) is a theorem of
  this project since 31 December 2026 (`price_P1`). (P2) and (P3) were proved in Lean 4.35.0 from Price's own Lean
  library on 1 January 2027 ([`../price-library/`](../price-library)).
- Hypothesis G (`GoelHypothesis`) is Theorem 6.1 of Goel, Hexagon 2612.04101v1, with the finite list of his
  Theorem 4.10. It was compared with the text in `sources/`. Lean lets the field depend on `ε`, which is weaker
  than Goel's statement. It follows in Lean from `GoelInputA`, which is Goel's Propositions 3.9 and 4.5, and these were
  proved in Lean 4.35.0 on 2 January 2027
  ([`../price-library/every-ratio/`](../price-library/every-ratio)).

## Two short proofs

**The inequality of Halberstam and Richert.** Let `f`, `A`, `B` and `x > 1` be as in the theorem, and let all sums run
over `n ≤ x` or `m ≤ x`. Write `log x = log n + log(x/n)`. Because `log(x/n) ≤ x/n`, the sum of `f(n) log(x/n)` is at
most `x Σ f(n)/n`. For the other part write `log n` as the sum of `log p^ν` over the prime powers `p^ν` that divide `n`
exactly, and put `n = m p^ν`. Then

`Σ f(n) log n ≤ Σ f(m) Σ_{p ≤ x/m} f(p) log p + Σ f(m) Σ_{p^ν ≤ x/m, ν ≥ 2} f(p^ν) log p^ν`.

By (0.5) the first inner sum is at most `A x/m`. In the second one `1 ≤ (x/m)/p^ν`, so by (0.6) it is at most `B x/m`.
Together `log x · Σ f(n) ≤ (A + B + 1) x Σ f(n)/n`, which is (0.7).

**The decay of `J(β, Y)`.** Let `R = √Y` and `t = abs(β) R > 0`. Integration over the lines perpendicular to `β`, followed
by an integration by parts, gives

`J(β, Y) = 4R² ∫₀¹ √(1 − s²) cos(2πts) ds = (2R²/(πt)) ∫₀¹ h(s) sin(2πts) ds`, with `h(s) = s/√(1 − s²)`.

The function `h` increases from 0 to infinity. Cut `[0, 1]` at the multiples of `1/(2t)`. The integrals over consecutive
pieces alternate in sign, and their absolute values increase, except possibly for the last piece, which may be shorter.
So the absolute value of the whole integral is at most the larger of the absolute values of its last two terms. Each of these is at most the
integral of `h` over the last interval of length `1/(2t)`, if `t ≥ 1/2`. That integral is `√(1/t − 1/(4t²)) ≤ t^(−1/2)`.
If `t < 1/2`, the whole integral is at most `∫₀¹ h = 1 ≤ t^(−1/2)`. So `abs(J(β, Y)) ≤ (2/π) Y t^(−3/2)`, and the Lean
statement has the constant 1. (Numerically, the supremum of `√x abs(J₁(x))` is 0.825, which gives the constant 0.33.)

## Other sources read for this check

- R. W. K. Odoni, J. Number Theory 10 (1978), 324–333. Theorem S gives an asymptotic expansion, with leading term
  `c x (log x)^(α−1)`, for the number of principal ideals `(α)` of the base field with norm at most `x` that are relative
  norms of elements of a full module. Here `α` in the exponent is the density of the primes that are norms, which is 1/2
  for a quadratic extension. The ideals are ordered by their norm. The theorem has no boxes, no uniformity in the
  shape, no value of the constant, and nothing on dense subsets. So for Theorem `qr:thm:A` the exponent and the existence of an
  asymptotic formula over norm balls are Odoni's, and the form for boxes with the constant `β_K` is not in his paper.
- P. Bernays, *Über die Darstellung von positiven, ganzen Zahlen durch die primitiven, binären quadratischen Formen
  einer nicht-quadratischen Diskriminante*, Dissertation, Göttingen, 1912. The title is taken from Moree–Osburn [1] and
  Odoni [2]. The thesis itself was not read.

## Limits of this check

1. The check compares statements. It does not check the proofs in the sources, and the sieve lemma shows that a
   printed statement can be wrong. This is why each statement was also tested in edge cases.
2. The Lean statements are formulations of the theorems. For example, a Größencharakter is a function on integral
   ideals that satisfies `EQ.IsGrossen`. Whether a formulation is faithful was judged by reading, and it was not proved.
3. The papers of Landau (1908, 1918), Bernays (1912), Prachar (1953) and Delange (1954) were not read. The later
   sources named in the table quote them.
