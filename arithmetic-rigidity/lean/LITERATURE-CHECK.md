# Check of the literature statements used by the Lean development (21 December 2026)

Scope: every hypothesis of the final theorems (`Asm5.Remaining5`, Hypotheses P and G, Bernays).
Method: each Lean `def … : Prop` was read and compared with the classical statement.
Status column: **S** = compared with a source that was read for this check; **M** = compared with
the standard formulation as known to the checking session (no printed source at hand), with the
sanity checks named; nothing in column M counts as checked "word for word".
Result: **no mismatch found.** Caveats are listed at the end.

| Lean statement | classical statement and reference (numbering from memory unless S) | status |
|---|---|---|
| `PartI.BernaysTheorem` | Bernays 1912; constant C(X^2+XY+Y^2) = 0.6389094054 = (pi/(2 sqrt 3)) c_tri | **S**: Moree–Osburn, arXiv math/0604163, (2.3), Thm 4, P(-3), table in Section 4. Second source: Blomer–Granville, Duke Math. J. 135 (2006), p. 261 (Bernays, pp. 91–92 of the thesis: N_f(x) ~ kappa_D x/sqrt(log x) for every form of fundamental discriminant -D) and p. 268 (error term O_D(x/(log x)^{1/2+delta}), kappa_D = a_{1/2} in (1.5)). Putting K = 1/2 in (1.5), (1.6) gives kappa_D = (1/(g sqrt pi)) L(1,chi_{-D})^{1/2} prod_{p divides D} (1-1/p)^{-1/2} prod_{p inert} (1-p^{-2})^{-1/2}; for D = 3 this is kappa^2 = P_3/(2 sqrt 3), exactly the square of the Lean limit; for D = 4 it gives Landau's b^2 = P_4/2 |
| `PartII.Classical.LandauTheorem` | Landau 1908; Landau–Ramanujan constant 0.7642236536 = (pi/4) c_sq | **S**: Moree–Osburn, Section 2 and table |
| `PartII.Eis.Classical.LandauTheorem` | same as Bernays for D = -3 | **S** (as above) |
| `GoelHypothesis` | Goel, Hexagon 2612.04101v1, Thm 6.1 with the finite list of Thm 4.10 | **S**: text in `sources/`; Lean lets the field depend on epsilon (weaker than Goel) |
| `PriceHypothesis` | Price, Hexagon 2612.03581v1, Assertions A, B, C | **not literal**: (P1) is Assertion A; (P2), (P3) are B, C with constants read from the proofs (stated in `Price.lean` and in Remark `qr:rem:readings`) |
| `HRProof.HalberstamRichertInequality` | Hall–Tenenbaum, *Divisors*, Thm 01, (0.5)-(0.7) | **S**: page 2 of the book (sent by Alon, 21 Dec): f non-negative multiplicative, (0.5) for y >= 0, (0.6), conclusion (0.7) for x > 1; the Lean statement is the same (the double sum (0.6) is stated for all finite partial sums) |
| `LemmaRProof.FundamentalLemma` | Iwaniec–Kowalski, Fundamental Lemma 6.3, (6.43)-(6.48) | **S**: page 159 of the book (sent by Alon, 21 Dec). Same statement; Lean is weaker in two harmless ways: (6.46) only for n dividing P(D), and K >= 0 is assumed. The dimension condition is (6.47), as in Lean and in the paper's quotation (part2.tex, "Sieve weights") |
| `LemmaRProof.MertensProduct` | Mertens' third theorem with remainder O(1/log x), in the shape (6.35)/(6.47) for g(p) = 1/p, kappa = 1 | M. **Label corrected**: an earlier doc comment and this table cited "Iwaniec–Kowalski (6.36)", which in the book (page 158) is the formula K = 1 + K'/log z, not this inequality. The book does not state the inequality for the primes; the paper cites "Mertens' theorem" for it, correctly |
| `LemmaRProof.BesselDecay` | disc transform sqrt(Y) J_1(2 pi b sqrt Y)/b and x^{1/2} J_1(x) bounded by 1 | M; numerical: sup x^{1/2} abs(J_1(x)) = 0.8250 on (0, 2000] |
| `Classical.PracharTheorem` (both rings) | Prachar 1953; constant (4,q)/((2,q) q) prod_{p divides q, p = 3 mod 4} (1+1/p) as in Iwaniec, Acta Arith. 29 (1976) | **S** for Z[i]: Iwaniec p. 69 (1.1), B(x,k,l) ~ B_k x/sqrt(log x), with B_k = B (4,k)/((2,k) k) prod_{p divides k, p = -1 mod 4} (1+1/p) on p. 70; the Lean limit is B_k/B. Iwaniec assumes (k,l) = 1 and l = 1 mod (4,k); the Lean value 0 for 4 divides M, c not 1 mod 4 is elementary (an odd sum of two squares is 1 mod 4), and for 4 not dividing M the condition is automatic. Z[omega] analogue (`Eis/Classical.lean`): **partly S**: J. Schlitt, *Biases towards the zero residue class for quadratic forms in arithmetic progressions*, arXiv 2308.13959v2, Thm 1.1 (and Thm 2.1): for a form f of fundamental discriminant D, (q, 2D) = 1 and (a, q) = 1, B_f(x; q, a) = (1/q) prod_{p divides q, (D/p) = -1} (1 + 1/p) B_f(x) + O(x/(log x)^{2/3}). For D = -3 this is the Lean limit when gcd(M, 6) = 1. Not in a source: M divisible by 2 or 3 (the same Delange argument with the characters of conductor 3; the formula passes the checks M = 2, 3, 4): M. Iwaniec p. 70 only remarks that his sieve extends to (D/p) = -1 |
| `Classical.HeckeMertensRayClasses`, `MertensOneModFour`, `mertens3` | Mertens in progressions; prime elements equidistributed in (O/m)^x | M; total mass 4 log log x checked |
| `PropFProof.HeckeEquidistribution`, `GaussPrimeIdealTheorem` (and Eis) | Hecke, Math. Z. 1 (1918), 6 (1920); prime ideal theorem (limit 4, resp. 6, counts generators) | M |
| `NonCM.ChevalleyAmbiguous` | Chevalley's ambiguous class number formula, as h_K >= h_F 2^{t-1}/[E : E cap N K^x] | **S**: Lang, *Cyclotomic Fields I and II*, Ch. 13 §4, Lemma 4.1 (p. 307): for K/F cyclic, \|C_K^G\| = h(F) e(K/F) / ([K:F] (E_F : N K^* cap E_F)), e(K/F) the product of the ramification indices over all places of F, archimedean ones included. For [K:F] = 2 this is h_F 2^{r+e-1}/index with r ramified primes and e real places that become complex; with h_K >= \|C_K^G\| it is exactly the Lean inequality h_F 2^{r+e} <= 2 h_K index |
| `NonCM.XiMonotone` | s(s-1) Lambda_F(s) is increasing for real s >= 1 (Hadamard product, zeros have real part < 1) | M (argument re-derived) |
| `NonCM.DedekindZetaTwoLe` | Euler product comparison | M (elementary) |
| `DedekindRamified` | d_K = d_F^2 N(disc), ramified primes divide the relative discriminant | M |
| `EQ.Delange` (and the unused `PartII.Classical.DelangeTauberianHalf`) | Delange 1954, Thm III; Tenenbaum, Thm II.7.28 | **S**: Tenenbaum Thm II.7.28 (i) with a = 1, q = 0, omega = varpi - 1 > -1 (so not a negative integer): A(x) ~ g_0(1)/Gamma(varpi) x (ln x)^{varpi-1}. The Lean hypotheses are stronger (g, h analytic on all of Re s >= 1 and the identity on all of Re s > 1, where Tenenbaum needs F holomorphic on the line away from s = 1 and the shape only near s = 1), so the Lean statement is a special case. Lean writes Re g(1); g(1) is real under the hypotheses |
| `EQ.IsGrossen` | Neukirch, ANT, VII (6.1) | **S**: (6.1) and p. 471 read; chi((a)) = chi_f(a) chi_inf(a) for integers a prime to m, chi_f a character of (o/m)^*, chi_inf of R^* = (k tensor R)^*. Lean asks in addition that upsilon be defined, multiplicative and of modulus one on all nonzero integral ideals; only its values prime to m are used |
| `EQ.HeckeL` | Neukirch VII (8.5); Lang, *Algebraic Number Theory*, XIV §7 Thm 12, §8 Thm 14, XV §4 Thm 3 | **S**. Neukirch (8.5): continuation of the completed partial series, holomorphic when m != 1 or p != 0. Lang XIV Thm 12: zeta(f, c) is holomorphic on all quasi-characters except c = 1 and c = norm, and Thm 14 identifies zeta(g_chi, chi, s) with Lambda(s, chi) up to a constant; so Lambda(s, chi), hence L(s, chi), is entire unless chi is a power norm^{it} (this covers m = 1, p = 0). Lang XV §4 Thm 3: for chi nontrivial on J^0, L(s, chi) has no zero on the line 1 + it. Translation steps not read at a source: idelic Hecke characters (Lang) versus Groessencharacters mod m (Neukirch (6.1)); Lean's series omits the finitely many Euler factors at primes dividing m (they vanish only on Re s = 0) |
| `EQ.HeckeZeta` | Neukirch VII (5.11); Lang XV §4 Thm 2 | **S**: (5.11) read: continuation to C minus {1}, simple pole at s = 1. No zero on Re s = 1, s != 1: Lang XV §4 Thm 2 (L(1, chi) != 0 for a Hecke character chi != chi_0) applied to chi = norm^{it}, t != 0, as in the proof of his Thm 3 |
| `EQ.HasseNormTheorem` | Neukirch VI (4.5) | **S**: (4.5) read: for L/K cyclic, x in K^* is a norm iff it is a norm in every completion. Lean is the quadratic case K/F, with the local condition written as x^2 + N(delta) y^2 = a over F_v (the norm form of K tensor F_v; universal at split v) and positivity at the real places of F that become complex in K |
| `EQ.LocalSymbols`, `EQ.SymbolProductFormula` | Lang IX §3 Lemma 4; VII §4 (p. 148); X §3; XI §4 Thm 3 | **S, as deductions**. Local: Lemma 4 gives (k^* : N K^*) = [K:k] and (U_k : N U_K) = e for cyclic K/k of p-adic fields; p. 148: units are norms in unramified extensions and the norm group contains a disc around 1. For degree 2: inert, norms = even valuation; ramified, a subgroup of index 2 not containing all units and containing a neighbourhood of 1 (dyadic primes included). Product formula: the idelic Artin map is trivial on k^* (X §3) and its restriction to k_v^* has kernel the local norms (XI §4 Thm 3); for [K:k] = 2 the number of places where a is not a local norm is therefore finite and even. Hasse's norm theorem is also Lang IX §6 |
| `EQ.WeakApproximation` | weak approximation theorem | M |
| `EQ.CharacterExtension`, `EQ.CharactersDense`, `PFU.CompactAbelianSeparates` | Hewitt–Ross I, (24.12), (22.17); Peter–Weyl / Stone–Weierstrass | M |
| `Hecke.HeckeMertensWeak` | (i) Mertens for prime ideals (Landau 1903; Rosen 1999); (ii) Hecke, from the prime ideal theorem with Grössencharacters | (i) **S**: Rosen 1999, Lemma 2.4: sum_{NP <= x} 1/NP = log log x + B_K + O_K(1/log x), which is stronger than the Lean clause (log log y + O(1) for y >= 3). Rosen derives it from Landau's prime ideal theorem with remainder (his Theorem 2.2, Landau Satz 190). (ii) **S**: Lang XV §5 Thm 4 (n(P_x) ~ x/log x) and Thm 5 (for chi nontrivial on J^0, the sum of chi(p) over primes of norm <= x outside S is o(x/log x)) are the two clauses of `EQ.HeckePIT`; `Hecke.heckeMertensWeak_of_PIT` (Lean, proved) deduces (ii) from it |

Other sources read for this check:
- Odoni, J. Number Theory 10 (1978) 324–333 (sent by Alon, 21 Dec). Theorem S: the number of
  principal ideals (alpha) of the base field with norm <= x that are relative norms of elements of
  a full module has an asymptotic expansion with leading term c x (log x)^{alpha-1}, alpha the
  density of primes that are norms (1/2 for a quadratic extension). Ordered by ideal norm; no
  boxes, no uniformity in the shape, constant not evaluated; nothing on dense subsets. So for
  Theorem `qr:thm:A` the exponent and the existence of an asymptotic over norm balls are
  Odoni's; the box form with the constant beta_K is not in his paper. The paragraph of the paper
  that says the paper "could not be consulted" should be replaced by this in v3.
- Bernays' thesis title (from Moree–Osburn [1] and Odoni [2]): P. Bernays, *Über die Darstellung
  von positiven, ganzen Zahlen durch die primitiven, binären quadratischen Formen einer
  nicht-quadratischen Diskriminante*, Dissertation, Göttingen, 1912.

Caveats.
1. Column M is one reader's memory of the sources, plus sanity checks; a second reading with the
   books open is still owed for those rows.
2. The Lean statements are *formulations* (for example a Grössencharacter is a function on
   integral ideals with a pair (omega_f, omega_inf)); faithfulness of the formulation was judged,
   not proved.
3. Price's Assertions B and C are not used literally (see the row above).
