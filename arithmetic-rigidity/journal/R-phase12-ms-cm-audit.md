# R, phase 12: referee audit of `paper/dense-subsets-cm.tex` (MS_CM)

Date: 2026-12-19. Referee: subagent R (sieves, Hecke characters, equidistribution).
Object: `paper/dense-subsets-cm.tex` (30 pp), author's note `journal/D-phase11-ms-cm.md`.
Read in full, every proof re-derived line by line. Also read: `paper/quadratic-rigidity.tex` ([QR]) Sections 7.1-7.6,
9.1, 9.3, Definition 10.1, Theorem 11.1, Remark 11.2, Corollary 11.3; `paper/dense-subsets.tex` ([DS]) Lemmas 3.1,
3.2, 3.7, 6.2, Proposition 6.5; `journal/E-phase6-cm-periodic.md` Sections 1-2 (all of 2.3);
`journal/R-phase7-cm-periodic-audit.md` Sections 0-2.
Scripts and logs: `code/R/phase12/` (`checks_g1.py`, `zeta8_subsets.py`, with `.log`).
The `.tex` and `.pdf` were NOT changed: I found no error whose fix I am certain is needed.

## 0. Verdict in one paragraph

I could not break the theorem and I found no gap in the written proof. Every lemma of the paper is correct as
written, given the classical theorems of its Section 2.2 and the two named inputs. Input EQ is correct: I re-derived
its proof (E-phase6, Section 2.3) and the earlier audit R-phase7 did cover exactly that statement (row "LG_CM (c),
incl. 2.3": CORRECT). The uniformity in the shape of R is real: it comes from the action of the units of F, which is
an exact symmetry of every object in the proof (confirmed numerically to the last digit in Q(zeta_8)). The one
remaining weakness is editorial, not mathematical: Input EQ is still not typeset in any paper.

## 1. Verdict per statement

| Statement | Verdict | What I checked |
|---|---|---|
| Sec. 2 conventions: covolume, dual lattice, denominators f_a(t), major arcs, unit equivariance (2.5), balanced boxes | correct | `(ca)^* = cbar^{-1} a^*`; `t in (ca)^*` iff `f_a(t) | cbar`; `S_{u^2 nu}(theta) = S_nu(theta u)`; the log-unit lattice has full rank, so every box is U-equivalent to a balanced one |
| Lemma 3.1 (fibre, mu_K, K^1) | correct | Kronecker; Hilbert 90 |
| Lemma 3.2 (fibre as ideals) | correct | |
| Lemma 3.3 (Lemma G) | correct | counting subsets with cardinality divisible by m_h; 0 violations numerically (disc -4, -20, -23, both classes) |
| Lemma 3.4 (window factorisation) | correct | unique factorisation of ideals, units of norm 1 are roots of unity; 0 violations numerically incl. non-principal ambient ideal |
| Lemma 4.1 (combinatorial inequalities) | correct | `u_j = C(omega-1,k)`, telescoping, uniqueness of the index l; 0 violations in my own random test |
| Lemma 4.2 (main terms) | correct | independence of blocks, `V_j <= U_j <= V_j + e_j` |
| Lemma 4.3 (sieve for split primes) | correct | blocks `[w,w^2]`, level `2b+6`, `G_j <= 2g`, `V_j^{-1} <= e^{3g}`, `Lambda <= Lambda_g(b)`; from sets of primes to ideals `(P, Pbar, p)` with signs |
| (4.3) `V_Q >= c (log 2z)^{-2g}` | correct, and sufficient | see Section 3 below |
| Lemma 4.5 (ideal lattices) | correct | |
| Lemma 4.6 (one lattice) | correct | |
| Lemma 4.7 (dichotomy) | correct | exponents: `2H y^{-1/2g}` against `c y^{-1/(10g)}`; `N f < 2H (log y)^{2g-1} <= H^2` |
| Lemma 4.8 (Lemma R), (4.5) | correct | |
| Lemma 4.8, (4.6), case (I) | correct | |
| Lemma 4.8, (4.6), case (II) | correct | decoupling `rho_Q = 1_R rho_Q'`; `V_Q = V_Q' |R|/M^{2g}`; cosets of `M c a`; cell integral; Bessel formula and both bounds; Err is `O(M H y^{1-1/2g+1/20g} log^{2g-1})`; Ramanujan sum `|c_R|/|R| = prod 1/(NP-1)` (verified numerically: 1/4, 1/16, 0); conclusion uses the particular t produced by the dichotomy, which is legitimate because the major arcs quantify over all t |
| Theorem 5.1 (Theorem E) incl. Lemma 5.2 | correct | Cauchy-Schwarz; majorant from Lemma G; `E V_Q`; passage `theta bbar in M(Q_1,K_1;X/m) => theta in M(Q,K;X)`; order of choices; the three cases of Lemma 5.2 |
| Lemma 6.2 (local facts) | correct | I re-derived [DS] Lemma 3.1 and 3.2 over an arbitrary nonarchimedean local field with residue cardinality q: nothing uses Q_p. Wild (dyadic) ramification is fine: only `[O_v^x : N(O_{K,v}^x)] = 2` and `N(pi_K)` a uniformiser are used |
| Theorem 6.3 (NK, finite places) | correct | [DS] Theorem 3.3 = [QR] Theorem 9.2; induction uses only the two-set lemma on the new factor |
| Theorem 6.4 (NK with g archimedean places) | correct | induction on e inside "level M, compact windows"; upper semicontinuity of section measure; layer cake; [DS] Lemma 3.7 |
| Lemma 6.6 (fibre measure) | correct | [DS] Lemma 6.2 with the substitutions listed; `N(1+M O_{K,v})` is open |
| Proposition 6.7 (Proposition F), Steps 1-7 | correct | weak approximation includes the archimedean places; pattern classes `g_pi`; (6.1); `psi'` is a Groessencharacter mod M (finite part is `alpha -> xi_f(alphabar/alpha mod M)`, a character of `(O_K/M)^x`); `psi' = N^{it}` forces `psi = 1`; density `>= 1/6` of `P_psi`; `|E_p| <= sqrt3/2` (e=1) and `<= 2/3` (e>=2); nontriviality of every element of Psi; Fejer step; exceptional set |
| Lemma 6.8 (types of norms) | correct given Inputs A, EQ | |
| Proposition 6.9 (Proposition N) | correct | [DS] Proposition 6.5 re-read; engulfing constant `3^{2g}`; `N(Z_j - Z_j)` is a product over `v not| M_j` |
| Lemma 7.1 (reduction) | correct | the proof given in the paper is complete by itself |
| Section 7.2 Steps 0-3, Lemma 7.2, the constant | correct | `lambda <= m`; first hypothesis of Lemma 7.1 (`n | k!`, `|<xi,u>| <= g K eta_k`); Markov; `2 - 1/4 - 1/2 - 1 = 1/4`; `(Leb x n_M)(V_k') >= (Leb x n)(V)`; final ratio equals `(2/pi)^g sqrt(d_F N d_{K/F}) beta_K = c_K` |
| Corollary 1.2 | correct | see Section 5 |

## 2. The inputs

**Input A = [QR] Theorem 7.1.** Typeset and audited (phase 5). I re-read the proof (Lemmas 7.x: local description,
ramified symbols as Groessencharacters up to the angle, Dirichlet series and Delange, weak convergence, tails, fixed
direction, integrality, uniformity in the shape). No objection. The unit group is handled correctly there: elements
are grouped by ideal and the generators in the box are counted by a lattice-point function on the torus H/Lambda.
Sanity check of the constant: for Q(i) the formula gives the Landau-Ramanujan constant and c = 0.9730; for
Q(zeta_8) I get c_K = 2.22 by hand, and the exact counts give 2.14 (n = 2241) and 2.13 (n = 5945), below and close,
as for Z[i] at such sizes.

**Input EQ = equidistribution clause of [QR] Theorem 9.11(a).** Verdict: correct. Its proof is E-phase6 Section 2.3
(Lemma 2.1, Lemma 2.2, Proposition 2.3, tails, uniformity). I re-derived it:
- the cell detector and the expansion over characters rho of `prod O_v^x/(1+p_v^{k'})` and subsets T of Ram;
- Lemma 2.2: a finite-order local character is, on totally positive elements, an angle character times an ideal
  character; the resulting ideal character is a Groessencharacter whose finite part is rho on local units;
- the factorisation `(D^{(V)})^2 = L_1 L_2 H`, prime by prime;
- the list of main terms (`rho = rho_T'`, `T in {T', Ram \ T'}`), which is where Hilbert reciprocity
  (`eta_Ram = 1` on the norm ideals) enters and is treated correctly; the main terms are evaluated directly as
  `kappa(e,T') Y_e(X)`, so no hidden pole question remains;
- the density `d_e` and the sum to `nu_m(C(e,c)) A'_a(X)`; the case r = 0;
- uniformity in the shape through the finite-index subgroup of units with `eps^2 = 1` mod the cell moduli.
The statement used in the paper (Omega compact open in `n_{0,M}`, uniform in X) is the special case
`m = M O_F`, `nu(boundary) = 0` of (c). R-phase7 audited exactly (c) including Section 2.3 and its verdict was
CORRECT; so the earlier audit did cover Input EQ. Dependencies of the proof: [QR] Lemmas 7.5-7.8 (lem:32-35 in the
source), Hecke for Groessencharacters of F, Delange, Hasse. It remains untypeset: that is the only open item.

## 3. The block sieve: what is claimed, and whether it is strong enough

Claimed (Lemma 4.3): for any set Q of split primes of norm <= z and even b there are weights supported on ideals of
norm <= `D_b^2 = w_0^{2g w_0} z^{4b+12}` with `0 <= theta^+ - rho_Q <= E` pointwise, main term of `theta^+` in
`[V_Q, (1+eps_b) V_Q]`, main term of E in `[0, eps_b V_Q]`, `eps_b -> 0` superexponentially in b. This is a
fundamental lemma (relative accuracy eps_b at level `z^{O(b)}`), proved correctly. No dimension hypothesis is used:
the role of the dimension is played by `G_j <= 2g` and `V_j^{-1} <= e^{3g}` on the blocks `[w, w^2]`, which need
only Mertens for rational primes.
Is it strong enough? Yes. The proof never needs the true size of `V_Q` (which is `(log z)^{-1}` for the full set
of split primes, random subsets in between). `V_Q` appears on both sides of (4.5) and (4.6); a lower bound is
needed only to absorb (a) power-saving remainders `O(y^{1-1/4g})`, (b) the type I bound `y (log y)^{-2g-1}` of
case (I). For both, `V_Q >= c (log 2z)^{-2g}` suffices, and `H = (log y)^{4g+1}` was chosen for that. The sizes
that matter for the constant (`E V_Q <= C / sqrt(log z)`, and the gain `e^{-kappa/4}`, `(log z)^{-1/14}`) come
from Mertens for split primes (3.2), not from the sieve.

## 4. Units, class group, ramified and dyadic primes, uniformity in R

- **Units of F (rank g-1).** They do not act on a fibre (`N(ud) = u^2 nu`); only mu_K does. They act on boxes:
  `u M(a,R) = M(a,(|sigma_j u| R_j))`, a similarity of the physical plane. Hypothesis and conclusion of Theorem 1.1
  are invariant, so one may take R balanced; all lattice-point counts in the paper (Lemma 4.5(c), (7.2)) are then
  for boxes with comparable sides. No step needs `R_j` comparable, or `log R_j` comparable, for the original R.
  Numerical confirmation (`zeta8_subsets.log`): the model sets with R = (5.5,5.5), (13.28,2.28), (32.06,0.94)
  have identical n = 2241 and D = 1728, and the same holds for every subset defined by unit-invariant conditions.
- **Counting norms as elements.** `A_a(X)` counts elements of F in a box, not ideals; a unit orbit meets the box
  about `(log)^{g-1}` times. Inputs A and EQ handle this through Groessencharacters of F (angle characters). The
  paper itself never counts norms except through the two inputs and through Lemma G (sums over y in a, weight
  `1/r(N y)`), which is exact.
- **Unit index [O_K^x : mu_K U] = 2.** Irrelevant: only `U` and `mu_K` are used; the group `G = J/P^1` already
  contains all unit information.
- **Class number > 1.** Window primes with principal prime factors make the count identity (3.3) exact; the class
  condition stays in the factor y where only the lower bound of Lemma G is used. In Proposition F the class group
  enters through the finite group `G^{(M)}` and its characters. Checked by hand and numerically (disc -20, -23).
- **Ramified and dyadic primes.** Lemma 6.2 holds for every quadratic etale algebra over a local field. In Lemma R
  a split prime of norm 2 is allowed (`g(p) = 3/4 < 1`); frequencies with such denominators are major, as the
  remark after Lemma 4.8 says.
- **Order of limits.** tau_0, delta -> counterexample sequence -> limit F -> c_0 -> eps -> (Q,K,x_0) -> k (with
  M = k!, k >= Q) -> exceptional set of Proposition F for H_k -> i. Each object depends only on earlier ones.
  Inside Theorem E: eps_1 (with gamma_1) -> window -> (Q,K,x_0). Consistent. Ineffective, as stated.

## 5. c_K and Corollary 1.2

`c_K` in (1.1) is literally the constant of [QR] Theorem 7.2 (`thm:B`). The final computation of Section 7.2
produces `beta_K 4^g sqrt|d_K| / ((2 pi)^g sqrt d_F) = c_K`. [QR] Definition 10.1 asks: for every a and delta'
there is n_1 such that for all radii (equal at conjugate embeddings) and all S in M(a,R) with
`|S| >= max(n_1, delta' prod_sigma R_sigma / N a)`, `D(S) >= kappa |S|/sqrt(log |S|)`. With
`prod_sigma R_sigma = prod_j R_j^2`, `delta = delta' sqrt|d_K| / (2 pi)^g`, `tau_0 = 1 - kappa/c_K` this is
Theorem 1.1 word for word. So Corollary 1.2 gives MS*(K_0,kappa) exactly as defined, for every CM K_0 and
kappa < c_{K_0}; with [QR] Theorem 7.3, MS*(K_0, kappa_0) for all CM K_0 other than Q(sqrt -3) and kappa_0 < 0.9730.
[QR] Theorem 11.1 uses MS*(kappa_0) for all conjugation-stable non-real fields; the paper supplies the CM ones only
and says so. What follows is [QR] Corollary 11.3 with its second hypothesis discharged (through Remark 11.2(3)).

## 6. Attempts to break the theorem

- Coset of a sublattice / ideal: equality case of NK; `N(M a_v)` has measure `M^{-2g}` in total, same as the density.
- Union of residue classes: covered by NK (Theorem 6.3); strict gain except for the known ties.
- Thin sub-box: a sub-box of density delta has `R'_j >= sqrt(delta) R_j`, so it is not thin; and model sets of all
  shapes have the same constant.
- Unit-orbit shaped sets (hyperbolic cross, union of polydiscs `u_i M(a,r)`): Reinhardt windows; Brunn-Minkowski in
  each coordinate gives more distances, not fewer.
- Exact counts in Q(zeta_8) = Q(sqrt2, i), g = 2 (`zeta8_subsets.log`), `D sqrt(log n)/n`: model set 2.14 (n=2241),
  2.13 (n=5945); ideal coset 2.10; complement of the ideal 2.08; sub-polydisc 2.10; thin sub-box 2.04; hyperbolic
  cross 2.36; classes mod 2: 3.3 to 4.4; random half 4.1. Nothing below a model set of the same cardinality beyond
  the finite-size drift (smaller model sets have smaller ratios). Limit c_K = 2.22.
- g = 1, h > 1 (disc -20, -23, non-principal ambient ideals): Lemma G and the window identity, 0 violations.
None of this is evidence for the constant when `G` is non-trivial (slow convergence), as the paper says.

## 7. Minor remarks (no change made)

1. Input EQ should be typeset (an appendix of two pages: E-phase6 Section 2.3 with [QR] Lemmas 7.5-7.8). Until
   then the paper correctly states it as a named input.
2. Classical citations (Hecke, Mertens for K, LLL, local class field theory) are standard and correctly stated;
   their page numbers are still unchecked, as the paper says.
3. Lemma 4.8, Err: the term `y^{1/9} M^{2g}` for y = 0 is generous (0 is in R only if no prime of Q divides M);
   harmless.
4. Proposition F, Step 3: the estimate needs Hecke's prime ideal theorem for Groessencharacters of K with
   nontrivial infinity type and conductor dividing M, in the non-primitive form. This is what (H) states.
5. Nothing in the paper tests Proposition F or Lemma T numerically for g >= 2; my tests are at the level of the
   theorem only.

## 8. The statement I sign

Theorem 1.1 exactly as stated (every CM field K of degree 2g, every fractional ideal a, delta > 0, tau_0 in (0,1),
all R in R^g_{>0}, n_1 = n_1(K,[a],delta,tau_0) ineffective), conditional on: Hecke's theorem for
Groessencharacters of F and K (non-vanishing on Re s = 1), Delange's Tauberian theorem, Hasse's norm theorem,
which give Input A ([QR] Theorem 7.1) and Input EQ ([QR] Theorem 9.11(a), proof in E-phase6 Section 2.3).
And Corollary 1.2 as stated (with [QR] Theorem 7.3 for the uniform value 0.9730).

## 9. Probabilities

- Theorem 1.1 is true: 0.95.
- Input A correct: 0.96. Input EQ correct as stated: 0.95.
- The written proof is complete and correct given Inputs A, EQ and the classical theorems: 0.85.
- Some repairable slip remains that I missed (constants, an index): 0.25. A slip that changes the statement: 0.04.
- Corollary 1.2 matches [QR] Definition 10.1 exactly: 0.98.
