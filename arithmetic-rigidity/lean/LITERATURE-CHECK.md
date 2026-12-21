# Check of the literature statements used by the Lean development (21 December 2026)

Scope: every hypothesis of the final theorems (`Asm5.Remaining5`, Hypotheses P and G, Bernays).
Method: each Lean `def … : Prop` was read and compared with the classical statement.
Status column: **S** = compared with a source that was read for this check; **M** = compared with
the standard formulation as known to the checking session (no printed source at hand), with the
sanity checks named; nothing in column M counts as checked "word for word".
Result: **no mismatch found.** Caveats are listed at the end.

| Lean statement | classical statement and reference (numbering from memory unless S) | status |
|---|---|---|
| `PartI.BernaysTheorem` | Bernays 1912; constant C(X^2+XY+Y^2) = 0.6389094054 = (pi/(2 sqrt 3)) c_tri | **S**: Moree–Osburn, arXiv math/0604163, (2.3), Thm 4, P(-3), table in Section 4 |
| `PartII.Classical.LandauTheorem` | Landau 1908; Landau–Ramanujan constant 0.7642236536 = (pi/4) c_sq | **S**: Moree–Osburn, Section 2 and table |
| `PartII.Eis.Classical.LandauTheorem` | same as Bernays for D = -3 | **S** (as above) |
| `GoelHypothesis` | Goel, Hexagon 2612.04101v1, Thm 6.1 with the finite list of Thm 4.10 | **S**: text in `sources/`; Lean lets the field depend on epsilon (weaker than Goel) |
| `PriceHypothesis` | Price, Hexagon 2612.03581v1, Assertions A, B, C | **not literal**: (P1) is Assertion A; (P2), (P3) are B, C with constants read from the proofs (stated in `Price.lean` and in Remark `qr:rem:readings`) |
| `HRProof.HalberstamRichertInequality` | Hall–Tenenbaum, *Divisors*, Thm 01, (0.5)-(0.7) | **S**: page 2 of the book (sent by Alon, 21 Dec): f non-negative multiplicative, (0.5) for y >= 0, (0.6), conclusion (0.7) for x > 1; the Lean statement is the same (the double sum (0.6) is stated for all finite partial sums) |
| `LemmaRProof.FundamentalLemma` | Iwaniec–Kowalski, Lemma 6.3 (Lean asks the sign condition only for n dividing P(D): weaker) | M |
| `LemmaRProof.MertensProduct` | Iwaniec–Kowalski (6.36) | M |
| `LemmaRProof.BesselDecay` | disc transform sqrt(Y) J_1(2 pi b sqrt Y)/b and x^{1/2} J_1(x) bounded by 1 | M; numerical: sup x^{1/2} abs(J_1(x)) = 0.8250 on (0, 2000] |
| `Classical.PracharTheorem` (both rings) | Prachar 1953; constant (4,q)/((2,q) q) prod_{p divides q, p = 3 mod 4} (1+1/p) as in Iwaniec, Acta Arith. 29 (1976) | M; densities sum correctly for q = 3, 4 |
| `Classical.HeckeMertensRayClasses`, `MertensOneModFour`, `mertens3` | Mertens in progressions; prime elements equidistributed in (O/m)^x | M; total mass 4 log log x checked |
| `PropFProof.HeckeEquidistribution`, `GaussPrimeIdealTheorem` (and Eis) | Hecke, Math. Z. 1 (1918), 6 (1920); prime ideal theorem (limit 4, resp. 6, counts generators) | M |
| `NonCM.ChevalleyAmbiguous` | Chevalley's ambiguous class number formula, as h_K >= h_F 2^{t-1}/[E : E cap N K^x] | M |
| `NonCM.XiMonotone` | s(s-1) Lambda_F(s) is increasing for real s >= 1 (Hadamard product, zeros have real part < 1) | M (argument re-derived) |
| `NonCM.DedekindZetaTwoLe` | Euler product comparison | M (elementary) |
| `DedekindRamified` | d_K = d_F^2 N(disc), ramified primes divide the relative discriminant | M |
| `EQ.Delange` | Delange 1954, Thm III; Tenenbaum, Thm II.7.28 | M |
| `EQ.IsGrossen`, `EQ.HeckeL`, `EQ.HeckeZeta` | Neukirch, ANT, VII (6.1) (definition), VII (8.5); nonvanishing on Re s = 1 | M; the imprimitive Euler factors do not vanish on Re s = 1 |
| `EQ.HasseNormTheorem`, `EQ.LocalSymbols`, `EQ.SymbolProductFormula` | Hasse norm theorem (cyclic case); local norm index e at units; product formula for the quadratic Hilbert symbol | M; ramified clause "[U_F : N U_K] = 2" holds at dyadic primes too |
| `EQ.WeakApproximation` | weak approximation theorem | M |
| `EQ.CharacterExtension`, `EQ.CharactersDense`, `PFU.CompactAbelianSeparates` | Hewitt–Ross I, (24.12), (22.17); Peter–Weyl / Stone–Weierstrass | M |
| `Hecke.HeckeMertensWeak` | (i) Mertens for prime ideals (Landau 1903; Rosen 1999); (ii) Hecke, from the prime ideal theorem with Grössencharacters | M |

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
