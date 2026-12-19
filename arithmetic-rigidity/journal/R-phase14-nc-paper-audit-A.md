# R, phase 14, audit A: `paper/dense-subsets-nc.tex`, Sections 1 to 5

Referee R (independent), 19 Dec 2026. Read line by line: Sections 1 to 5 (lines 100 to 1605), and
`paper/dense-subsets-cm.tex` Sections 2 to 4 and Lemma 5.2 against the transfers. The paper was not edited.
Scripts and logs: `code/R/phase14a/` (`eqtest.gp`, `runA.gp`, `runB.gp`, `allA.gp`, `allB.gp`, `runA.log`, `runB.log`;
`gp -q allA.gp < /dev/null`, about 3.5 minutes each).

## 1. Verdicts

| statement | verdict |
|---|---|
| Sect. 1.1, 2.1 to 2.3: volumes, covolumes, (2.1), `vol T_c`, dual lattice, (2.3), balancing | correct (all recomputed) |
| Lemma 2.1 (U^1, rank k), Lemma 2.2 (orbit count), (2.6) | correct |
| (H), (D), (N) as quoted | statements are the standard ones; see fix 2 for (D) |
| Lemma 3.1 (local norm sets, measures 1, q/(q+1), 1/2) | correct |
| Lemma 3.3 (Hasse; chi((nu)) = eta_Ram sgn_E; r = 0) | correct |
| Lemma 3.5 (local characters are Grössencharacters; N^{it} only trivially) | correct |
| Lemma 3.6 (Dirichlet series over S_a; (3.4); constant b, d_a) | correct |
| Lemma 3.7 (weak convergence; exceptional pairs; coefficient 1/h when r = 0) | correct |
| Lemma 3.8 (G_{h0}; null discontinuities; tails) | correct |
| Lemma 3.9, Proposition 3.10 (one local cell; 2^{-r} 2^{[r>=1]} (1+[r=0]) = 2^{1-r}) | correct |
| Lemma 3.11 (integrality) | correct |
| Theorem 3.2 (norms by type), Steps 1 to 3 | correct; proof complete given (H), (D), (N), (P), (WA), (SW) |
| Lemma 3.12 (types of norms) | correct after fix 1 (wording) |
| Lemma 4.1 (a), (b); (c) = Lemma G by transfer of [DS-CM] Lemma 3.3 | correct (transfer reread: uses only (b) and finiteness of G) |
| (4.1), Lemma 4.2 (window factorisation, reduced representatives, (4.2), (4.3)) | correct |
| Lemma 5.1 (Lemma R with interval factors) | correct; transfer reread line by line, see Section 3 |
| Lemma 5.2 (counting lemma), (5.5) | correct after fix 3 (x_1) |
| Lemma 5.3 (exceptional norms) by transfer of [DS-CM] Lemma 5.2 | correct |
| Theorem 1.1 | statement consistent with Sections 2 to 5; proof is in the other half |
| Proposition 1.2 | statement only: the constants 2^{-l}6^{-s}, 2^l 6^s m_K, 4^l 16^s m_K recomputed from Theorem 3.2 and the volumes: correct |
| Corollary 1.3 | (a) correct given Theorem 1.1 (delta = delta' sqrt|d_K| (2 pi)^{-e-2s} 4^{-l} checked); (b), (c) correct given the cited bounds; MS* matches Definition 10.1 of QR; statement numbers 10.1, 11.1, (12.1), 12.3, 12.4, 12.5 and the [DS-CM] numbers 3.3, 3.4, 4.1 to 4.8, (4.11), 5.2 checked by emulating the counters |

## 2. Section 3: what was checked, in the order of the request

- **Parametrisation when U^1 is infinite.** The proof never parametrises elements of K. It counts nu in n_0 (a
  lattice in F ⊗ R) through pairs (integral ideal m of F in the class of n_0^{-1}, generator of m n_0 modulo U),
  and decides "nu is a norm from K^×" by Hasse: m in S (even valuation at inert primes), eta_v(nu) = 1 at
  ramified v, positivity at Euclidean places. U^1 plays no role. Only Lemma 3.11 touches K (class group of K).
- **Which characters detect type.** Characters omega of the compact group T_F = F^1_R / U (signs at all real
  places, arguments at complex places of F, and the non-compact directions), extended to I_F: these are
  Grössencharacters of F modulo (1), trivial on units by construction. Local conditions: characters phi of
  prod_v O_v^×/(1+p_v^{k_v}) and the eta_J; Lemma 3.5(i) splits off a factor at infinity (extension from the discrete
  subgroup U), so that alpha(nu) = alpha_inf(nu) xi((nu)); the product xi psi omega~ is a Grössencharacter modulo an
  ideal supported on V ∪ Ram (Lemma 3.5(ii)). Checked that it is N^{it} only when alpha is unramified, by weak
  approximation. No character of K is used for the type.
- **Norms rather than elements; exponent 1/2.** D_1^2 = zeta_F L(chi) H_1, H_1(1) = E, Delange with exponent 1/2:
  b = sqrt(rho_F L(1,chi) E / pi). Checked against Landau–Ramanujan for Q(i) (beta = 0.7642).
- **Genus theory at ramified primes.** 2^{-r} sum_J eta_J, with eta_J = eta_{Ram\J} on S (product formula).
  Main terms: exactly the pairs (phi_J, J) and (phi_{J'}, Ram\J'), J, J' ⊆ Ram ∩ V; disjoint for r ≥ 1.
- **No ramified prime.** chi((nu)) = sgn_E(nu), e even, second main term omega = sgn_E with coefficient
  chi(n_0)/h = 1/h; factor (1 + sgn_E) cancels against cells being positive at Euclidean places. Correct.
- **Normalisation of beta.** I_D obtained by comparing with the count of all lattice points: correct;
  result beta_K Leb(D) / covol(n_0), covol(n_0) = 2^{-s} sqrt|d_F| N a.
- **Uniformity.** Only over balanced R with a fixed cell, by sandwiching between finitely many cells
  c^0 D^±. Correct. (For unbalanced R one must first apply a unit, which changes signs and arguments; the paper
  says so at lines 470 to 473.)
- **Local conditions.** Lemma 3.9 and Step 4 of Proposition 3.10 give sn_M(C(a,c)) = d_a 2^{|Ram ∩ V|}/|G'| on the
  cells with eta_v = 1; tail in the valuation bounded by q^{-L/2}. Correct.

## 3. Lemma 5.1 against [DS-CM] Section 4, line by line

Read [DS-CM] Lemmas 4.1 to 4.8 with their proofs and replaced, at every line, C^g by K_R = R^{2g}, the
polydisc by B(Y), the pairing by Tr(theta z).

- 4.1 to 4.3: no field structure beyond P a ∩ P~ a = p a and at most g primes of F above p. Unchanged.
- 4.5(b): AM–GM with weights n_sigma gives |y|^2 ≥ g (N b)^{1/g}: correct. Dual basis: <theta,z> = (iota theta)·z with
  iota = identity (real), 2·conjugation (complex); b^# = iota^{-1} b^†, |iota^{-1}| ≤ 1: correct.
- 4.6: only uses that phi − sum t_k b_k^# pairs integrally with the b_i; (c a)^* = c^{-1} a^*: correct.
- 4.7 (the unverified item): t_c in c^{-1} a^*, differences in (c c')^{-1} a^* (a fractional ideal, so the length
  bound of 4.5(b) applies); all t_c equal one t in K; t in c^{-1}a^* iff f_a(t) | c; number of c in C_A divisible by
  f is at most tau_K(2A/N f); N f < H^2. **Correct**; the conjugations of [DS-CM] disappear consistently, and
  the definition of f_a(t) in Section 2.1 (line 440) matches.
- 4.8: CRT, cell-by-cell comparison, J factorises; real factor sin(2 pi eta Y)/(pi eta), bound 2Y min(1, 1/(|eta|Y));
  complex factor as (4.11). Ramanujan sum: psi trivial on d a iff f | d; bound 2^g N f^{-1/2}. Conclusion with
  K_1^{-1}. Correct. Sieve of "dimension" 1 for norms (density 2/Np − 1/Np^2 over split primes of density 1/2),
  level D_b^2 ≤ sy^{1/10}: unchanged.

## 4. Numerics (not part of a proof)

`eqtest.gp`: all nu in O_F with t_R(nu) in a cell, norm test by the global Hilbert symbol (h_K = 1, so norms from
K^× in O_F are norms from O_K); beta computed from class number formulas and an Euler product to 3000.

| field | cell | x | norms | count / prediction | count / (beta · sum of 1/sqrt(log|N nu|) over lattice points of the cell) |
|---|---|---|---|---|---|
| A: F = Q(2^{1/3}), K = F(sqrt −3), (1,0,1), beta = 0.63890 | (0,1] × {|v| ≤ 1, 0 < arg ≤ pi/2}, X = (300, 106.07) | 3.375e6 | 89 953 | 1.0701 | 0.99105 |
| A | (0.3,0.9] × {0.4 < |v| ≤ 1, 2 < arg ≤ 2 + 0.7 pi}, X = (37.5, 300) | 3.375e6 | 61 323 | 1.0338 | 0.99086 |
| B: F = Q(sqrt 2), K = F(sqrt(1+sqrt 2)), (1,1,0), beta = 0.95256 | (0,1] × (0,1], X = (3000, 750) | 2.25e6 | 211 769 | 1.0688 | 0.98732 |
| B | (0.2,1] × (−1,−0.3], X = (500, 4500) | 2.25e6 | 114 023 | 1.0276 | 0.98830 |

- The raw ratio depends on the cell at relative order 1/log x (cells that reach 0 contain more norms of small
  |N nu|, where the density 1/sqrt(log) is larger). With the local density the two cells agree to 2·10^{-4} (A)
  and 10^{-3} (B), across a change of argument sector, of sign at the Lorentzian place and of shape.
- Unit residue classes (valuation 0), share of each class times number of classes: A: p_3^2 (ramified) 3 of 6
  classes occur, 0.9996 to 1.0004; p_5 (inert) 0.999 to 1.002; p_31 (split) 0.985 to 1.014 (30 classes);
  p_2^3 (inert) 0.999 to 1.004. B: p_2^5 (ramified) 8 of 16 classes occur, 0.9986 to 1.003; p_7 (split) 0.998 to
  1.002; p_7' (inert) 0.999 to 1.001; (3) 0.998 to 1.002; p_17 0.996 to 1.004. Same in both cells.
- Valuation proportions approach d_v(a) slowly, from the same side as in N's run (v = 0 at p_2 in B: 0.486, 0.487
  against 0.5).

## 5. Fixes (line numbers of `paper/dense-subsets-nc.tex`)

1. **Line 1260.** "a neighbourhood base of open cells": polar rectangles (line 640) are half-open, so no cell is
   open when s ≥ 1. Write "of cells that are neighbourhoods of the point" (or allow open polar rectangles at
   lines 640 to 642). No mathematical change.
2. **Lines 566 to 569, (D).** Add the hypothesis g(1) ≠ 0 (it is part of Delange's theorem as usually stated). It
   holds in all three uses: line 859 (g_1(1) > 0, d_a ≠ 0), line 872, line 1192.
3. **Line 1573.** x_1 := Y_0 does not give z = x^{gamma_1} ≥ 2, which Lemma 5.1 requires. Take
   x_1 = max(Y_0, 2^{1/gamma_1}).
4. **Lines 1274 to 1276.** "differences between signs and shapes ... are far smaller than the Delange
   correction" is true for signs, arguments and unit residue classes, not for shapes: two cells at the same x
   differ by 3.5% (A) and 4% (B) in the raw ratio. Say "between signs", and add that cells with a different
   distribution of |N t| differ at relative order 1/log x.
5. **Line 555, (H).** Say that the sum defining L(s, omega) is over integral ideals prime to m.
6. **Notation clashes (cosmetic).** Line 1158: k (also l+s, line 148); lines 1151 and 1543: omega_gamma, omega^z
   beside characters omega; line 1171: g_1 (also the function of line 857); lines 518, 527: w = |mu_K| beside
   elements w of K_R; E (line 177) beside the expectation (line 1569); b (line 805) beside b in B_W and the sieve
   parameter.
7. **Line 118 and 203.** "quoted from memory": (H) in the generality used (arbitrary infinity type, imprimitive,
   non-vanishing on Re s = 1), (D) with a non-integral exponent and an additive holomorphic term, and (N) are
   stated correctly as far as I can judge without a library; they should still be checked at a source before
   the paper is circulated.

## 6. Probabilities

| statement | probability |
|---|---|
| Theorem 3.2 true as stated | 0.97 |
| Section 3 is a complete proof of it given (H), (D), (N), (P), (WA), (SW) | 0.92 |
| Lemma 5.1 correct | 0.95 |
| Lemmas 4.1, 4.2, 5.2, 5.3 correct | 0.96 |
| Corollary 1.3 (a) to (c) follow from Theorem 1.1 and the cited bounds | 0.98 |

## 7. Not done

Sections 6 to 12 (the other referee). The classical theorems were not checked at a source. Theorem 3.2 was not
tested with r = 0 and s ≥ 1 together, nor with h_F > 1 or a nontrivial group G (Lemma 3.11).
