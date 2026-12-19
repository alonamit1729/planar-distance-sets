# D, phase 11: MS_CM written as a paper

Date: 2026-12-19. Author: subagent D (sieves, Hecke characters).
Output: `paper/dense-subsets-cm.tex` and `.pdf` (30 pages, clean build, two overfull boxes under 3pt).
Scripts: `code/D/p11/sieve_check.py`, log `code/D/p11/sieve_check.log`.
Nobody but its author has read the paper yet. Everything below is the author's own assessment.

## 1. What is proved

**Theorem 1.1 (MS_CM).** Let K be a CM field of degree 2g, a a fractional ideal, delta > 0,
tau_0 in (0,1). There is n_1 = n_1(K, [a], delta, tau_0) such that for every R in R^g_{>0} and every
S inside M(a,R) with

    |S| >= max( n_1 , delta (2 pi)^g prod R_j^2 / (sqrt|d_K| N a) )

one has D(S) >= (1 - tau_0) c_K |S| / sqrt(log |S|).

Uniform in the shape of R (some R_j may be small, others large). n_1 is ineffective (compactness).

**Corollary 1.2.** MS*(K_0, kappa) of [QR, Definition 10.1] holds for every CM field K_0 and every
kappa < c_{K_0}. With [QR, Theorem 7.3] (c_K >= 0.9730 for every CM field other than Q(sqrt -3)),
MS*(K_0, kappa_0) holds for all CM K_0 != Q(sqrt -3) and every kappa_0 < 0.9730, for example 0.97.
The Conditional Main Theorem needs 0.783.

**What this gives for [QR, Theorem 11.1].** The hypothesis MS* is supplied for CM fields only. So the
conclusion available is: K(P) = Q(sqrt -3), or K(P) is not a CM field. Non-CM fields are not touched
by this paper (Section 8 of the paper says so).

## 2. Status: proved, conditional, open

Proved in the paper, with full proofs:
- fibre algebra (Lemma G, window factorisation with principal window primes), Section 3;
- a self-contained Brun-Hooley block sieve for prime ideals, with explicit level and error, Section 4;
- type I sums over ideal lattices (differencing and a dichotomy), Lemma R, Section 4;
- Theorem E for CM fields (minor arcs), Section 5;
- Proposition F (fibres at fixed level: norm-one torus, class group characters, Groessencharacters
  mod M, Fejer kernels in g angles), Lemma T, the norm Kneser inequality with g archimedean places,
  Proposition N, Section 6;
- reduction, compactness Steps 0 to 3, transfer lemma, the constant, Section 7.

Conditional on two named inputs from [QR]:
- **Input A** = [QR, Theorem 7.1], norms in boxes. Typeset and proved in [QR].
- **Input EQ** = the equidistribution statement in [QR, Theorem 9.11(a)] (norms in boxes in residue
  classes). Its proof exists only in the campaign notes `journal/E-phase6-cm-periodic.md`, section 2.3.
  It is not typeset anywhere. I did not re-prove it. This is the one untypeset dependency.

Also used: [QR, Theorem 7.3] for the uniform value of kappa_0 (not for Theorem 1.1 itself), and
classical theorems listed in Section 2 of the paper (Hecke's prime ideal theorem for Groessencharacters,
Mertens for number fields, Hilbert 90, weak approximation, Minkowski reduction). The classical
citations are given by author and book; page and theorem numbers were not checked at the source and
are flagged so in the paper.

Open: MS for non-CM number fields; an effective n_1.

## 3. The audit gaps (journal/R-phase8-general-fields-audit.md) and how each is closed

| Gap | How closed |
|---|---|
| Fundamental lemma of the sieve for prime ideals was cited without a checked source | Replaced by a self-contained Brun-Hooley sieve: blocks z_j = z^(2^-j), k_j = b + 2(j-1), level D_b = w_0^(g w_0) z^(2b+6), relative error eps_b = Lambda_g(b) e^(Lambda_g(b)). Lemmas comb, mainterms, splitsieve. No citation needed. |
| Sieve dimension and lower bound for V_Q | No dimension hypothesis is used. Only V_Q >= c (log 2z)^(-2g), which follows from Mertens for K, is needed. |
| Class group and unit bookkeeping | Section 3: the fibre of a norm is described through ideals; window primes are made principal by passing to a power; units act on M(a,R) and the counts are unit-invariant. Proposition F works on the ray class group G^(M), not on elements. |
| Hecke equidistribution of fibres for g >= 2 | Proposition F, Steps 2 to 5: pattern classes via weak approximation on the norm-one torus, orthogonality over characters of G^(M) times g angle frequencies, each nontrivial term a Groessencharacter mod M, Fejer smoothing in g angles. |
| Uniformity in theta (the frequency) | Lemma R treats all frequencies by a dichotomy (major: near a rational with denominator <= H = (log y)^(4g+1); minor: differencing saves Delta = y^(1/10)). Theorem E is stated uniformly. |
| Slow convergence, order of limits | Parameters are fixed in the order tau_0, delta, then b, w_0, M, then z, then R. Written out at the start of Section 7. The result is ineffective and says so. |
| Proposition N and Steps 0, 1, 3 only sketched | All written out in Sections 6 and 7. |

## 4. Where a referee should look first

1. Input EQ. Read `journal/E-phase6-cm-periodic.md` section 2.3 against the statement of Input EQ in
   Section 2 of the paper. If it fails, Lemma T fails and with it the constant c_K.
2. Lemma R, case (II) (frequency near a rational with small denominator): the splitting into residue
   classes mod M a, the cell integral with the Bessel bound, and the error term Err.
3. The block sieve: Lemma comb (0 <= theta^+ - rho <= E) and the level computation 2b+6.
   Numerically checked (no violations in 300 block structures and 2000 main-term instances).
4. Proposition F, Steps 2 to 5: that each nontrivial term really is a Groessencharacter of conductor
   dividing M, and the bound |E_p| <= sqrt3/2 at ramified and inert primes.
5. Theorem NK_inf: the induction over archimedean places inside the class of sets of level M with
   compact windows. The constant (4/pi)^g is attained by polydiscs.
6. The places where [DS] is cited "with the substitutions listed": Lemma 2.1, 3.1, 3.2, 3.7, 7.1 of
   [DS]. I checked each by reading the [DS] proof with the substitution, not by rewriting it.

## 5. Numerical checks (code/D/p11)

- combinatorial sieve inequality: 0 violations;
- main-term bounds: 0 violations, max ratio 1.0;
- level exponent sum (b + 2j - 1) 2^(-(j-1)) = 2b + 6;
- Lambda_1(20) = 9.07e-13, Lambda_2(40) = 6.44e-23, Lambda_3(40) = 2.27e-14;
- Z[i], R = 400, Q = {5,13,17,29,37,41}: sifted proportion 0.40584 against V_Q = 0.40576;
- sup sqrt(x) |J_1(x)| on (0,200) = 0.825 < 1 (used in the cell integral).

These test pieces of the sieve only. Nothing tests Proposition F, Lemma T or the final constant
numerically for g >= 2.

## 6. Probabilities (author's)

- Theorem 1.1 is true: 0.90.
- Input EQ is correct as stated: 0.85.
- The written proof is complete and correct given Inputs A and EQ (no gap a referee would call
  serious): 0.70.
- Some repairable error exists in Lemma R case (II) or Proposition F bookkeeping: 0.35.
- Corollary 1.2 follows from Theorem 1.1 as written (matching [QR, Definition 10.1] exactly): 0.90.

## 7. Not done

- Input EQ not typeset or re-proved.
- No second reader.
- Classical citations not checked at source.
- No file other than the paper, this note and code/D/p11 was changed. No git commands were run.
