# R phase 2: audit of Investigator C's rigidity claims

Reviewer R, 2026-12-18. Verdicts: CORRECT / CORRECT-AFTER-FIX / WRONG / NOT-CHECKED.

## Part 1. Independent attempts (written BEFORE opening C-phase1-rigidity.md)

Notation: w_z = (z-a)/(b-a); "ratio" = ratio of two squared distances of P.

**S1. CORRECT (own proof).**
(a,b)-independence: (z-a')/(b'-a') = (w_z - w_a')/(w_b' - w_a') lies in K_(a,b), and symmetrically.
Direct similarities fix every w_z; a reflection replaces w_z by its conjugate; K is unchanged.
K is closed under complex conjugation c, c is nontrivial on K iff K is not real iff P is noncollinear, and
F = K^c, so [K:F] = 2 (Artin; no finiteness of K/Q needed).
Generation: let F0 = Q(ratios) <= F. From |w_z|^2 and |w_z - 1|^2 we get x_z = Re w_z in F0; from
|w_z - w_z'|^2 we get Re(w_z conj w_z') in F0, hence y_z y_z' in F0. Fix z0 with y0 != 0: y0^2 in F0 and
y_z in F0*y0, so K <= F0(i y0), a quadratic extension of F0. Then 2 = [K:F] <= [K:F0] <= 2 forces F0 = F.

**S2. CORRECT (own proof).** F = Q <=> ratios rational is S1. F = Q <=> [K:Q] = 2 because [K:F] = 2.
If F = Q then K = Q(i y0) with y0^2 a positive rational, i.e. K = Q(sqrt(-m)), m squarefree positive; the
finitely many w_z have a common denominator N, and N*w_z lie in Z[sqrt(-m)]. Converse: a noncollinear subset
of Z[sqrt(-m)] has K inside Q(sqrt(-m)) and not real. Triangular lattice: Z[sqrt(-3)] is inside Z[omega], and
Z[omega] is inside Q(sqrt(-3)). (m need not be squarefree in the statement; nothing is lost.)

**S3. CORRECT, including C's refined bound (own proof).**
Collinear S: then K(S) is real, so K(S) != K(P) always; but a collinear S has |S| <= D(S)+1 <= D(P)+1 <= 2D(P),
so the hypothesis |S| > 2D(P) excludes it, and the refined bound |S| <= 2D(P)-D(S)+1 holds for it trivially.
Noncollinear S, normalised with a,b in S. If K(S) != K(P) there is z in P with w_z not in K(S) (K(S) is closed
under conjugation, so w_z in K(S) for all z would give K(P) = K(S)).
 (i) If three noncollinear points s,s',s'' of S have |z-s|^2/|b-a|^2 all in F(S), or all equal, then subtracting
 the equations gives two linear equations u_j*conj(w) + conj(u_j)*w = c_j with u_j, c_j in K(S) and nonzero
 determinant, so w_z in K(S): contradiction.
 (ii) So each circle about z holds at most 2 points of S, and the points of S whose squared distance to z has
 F(S)-rational ratio lie on one line; call their number m. Then D(S) >= m-1.
 (iii) The other |S|-m points give at least (|S|-m)/2 distances whose ratio is not in F(S), hence different from
 all D(S) distances inside S. So D(P) >= D(S) + (|S|-m)/2, i.e. |S| <= 2D(P) - 2D(S) + m <= 2D(P) - D(S) + 1.
(The same works for collinear P with real fields; there one even gets |S| <= D(P).)

**S4. CORRECT (own proof), with the usual semialgebraic input.** Normalising two labelled points to 0,1 the
labelled n-point configurations with <= k distances form a semialgebraic set defined over Q (finite union over
patterns of closed equalities, intersected with the open condition "points distinct"), finite-to-one over
X(n,k). Finite => every point is isolated in a Q-semialgebraic set => algebraic coordinates (Tarski-Seidenberg
transfer to the real algebraic numbers). Infinite => positive dimension => uncountably many points => some
non-algebraic one; and "algebraic after some similarity" is equivalent to "normalised coordinates algebraic".

**S5. CORRECT for LABELLED configurations (own proof).** Embeddings sigma of K come in pairs {sigma, sigma c}
over each embedding tau of F; the two give configurations in C^2 that differ by the swap (u,v)->(v,u), which is a
similarity of the form uv. So at most [F:Q] classes. Ratios of squared intervals are similarity invariants, take
the values tau(r), and the r generate F (S1): so the [F:Q] labelled classes are pairwise distinct. Type: tau
real and tau(q) > 0 gives sigma c = conj sigma, points (u, conj u): Euclidean; tau real, tau(q) < 0 gives a real
sigma, points in R^2 with form uv: Lorentzian; tau complex gives non-real ratios, so neither. sigma is injective,
so points stay distinct, no interval becomes 0 (even in the Lorentzian case), and equalities AND inequalities of
squared distances are preserved: same labelled pattern. CM: K CM forces F = K ∩ R to be the totally real subfield
(the CM involution is complex conjugation in every embedding), q totally positive, all conjugates Euclidean.
Caveat: as UNLABELLED sets the number of classes can be smaller than [F:Q].

**S6. CORRECT (own proof), with the right reading of (E).** For an embedding tau of F, P^tau is a Euclidean
g(k)-point set with the same labelled pattern, so a k-extremizer; by (U) there is a similarity phi: P^tau -> P
(of unlabelled sets). psi = phi o sigma is a bijection of P preserving the equivalence relation "equal distance"
on pairs; by (E) psi = g|P for an isometry g. So sigma = phi^-1 g on P is a similarity of labelled
configurations, ratios are fixed by tau, tau = id on F (S1). All tau: F = Q.
Points to check in C's text: (1) psi may PERMUTE the distance classes (tau does not respect the order of the
distances), so (E) must be stated for bijections preserving the equivalence relation on pairs, not for those
fixing each distance class; (2) "isometry" in (E) is the same as "similarity" for a self-map of a finite set.
Second statement: any pattern automorphism pi turns a realisation into another realisation of the same labelled
pattern, so "unique labelled complex realisation up to similarity" already gives (E) and then tau(r) = r for every
embedding; (E) is needed only if uniqueness is meant for unlabelled realisations. Number field is automatic
(isolated point of a Q-variety).

**S7. CORRECT (own computation).** Disc of radius R in the triangular lattice: n ~ (2 pi/sqrt 3) R^2 points,
squared distances are Loeschian numbers <= 4R^2, so k ~ 4 b R^2 / sqrt(log 4R^2) with b = 0.63891 the
Landau-Bernays constant of x^2+xy+y^2. n/k ~ (pi/(2 sqrt 3 b)) sqrt(log k) = 1.4194 sqrt(log k).
Consequence: with only the trivial n = O(k^2), log 2n <= (2+o(1)) log k and 1.4194 > sqrt 2 = 1.41421, so it
already (barely) follows; with n <= k^(3/2+o(1)) or Guth-Katz it follows with room. See Part 3 for b.

---

## Part 2. Line-by-line audit of C-phase1-rigidity.md

Summary: **no statement of C is wrong in substance.** Three small corrections (F1-F3), four clarifications
(N1-N4). All computed claims reproduce.

### Verdicts

| Statement | C's place | Verdict |
|---|---|---|
| S1 | Lemma 1.1, Prop. 1.2 | CORRECT |
| S2 | Prop. 1.4 | CORRECT |
| S3 | Prop. 1.7, Cor. (3) | CORRECT-AFTER-FIX (F1: one false side sentence; theorem and refined bound are right) |
| S4 | Prop. 1.8(b) | CORRECT |
| S5 | Thm 2.1, Cor. 1.3 | CORRECT (labelled; the unlabelled count is Thm 2.4(b), also correct) |
| S6 | Thm R, Thm 2.4, Cor. 2.2 | CORRECT; item 4 of Thm R CORRECT-AFTER-FIX (F2: "exactly" -> "the [F:Q] conjugates are") |
| S7 | Prop. 1.5 | CORRECT (constant and both references verified, Part 3) |
| Lemma 2.3, Lemma 2.5 | | CORRECT |
| Table 2.4, "[F:Q] = [Aut:Sym] for 13 extremizers", H = Gal(F/Q) | | CORRECT, recomputed independently |
| Cor. 1.6, Prop. 1.8(c) | | NOT-CHECKED beyond "follows from Assertion A as quoted" (A itself is not C's) |
| §3 model-set table | | numbers REPRODUCED; the heuristics around them NOT-CHECKED |
| §4 summaries of Bao-Yu, Wu-Peng, Davis | | NOT-CHECKED |

### Corrections

**F1 (Prop. 1.7, sentence "More precisely each x in P is the circumcentre of three points of S").** False for
x in S when |S| = 2D+1. Counterexample: P = S = regular pentagon, D = 2, |S| = 5 > 4; a vertex has only two
other vertices at each distance. The proof only treats x in P \ S (which is all that is needed, since S is
inside K(S) by normalisation). Fix: "each x in P \ S".

**F2 (Thm R, item 4, "under (A)+(CM)+(E), P has exactly [F:Q] pairwise non-similar twin extremizers with the
same labelled pattern").** What is proved (Thm 2.4(d) with H = 1) is: the [F:Q] Galois conjugates of P, P
included, are pairwise non-similar extremizers with that pattern. Nothing bounds the number of extremizers with
that pattern from above. Fix: replace "has exactly [F:Q]" by "has at least [F:Q] (its conjugates, itself
included)", as in Cor. 2.2.

**F3 (Cor. 1.3, wording).** "K ... is non-real at the identity place of F only" reads as a claim that K is real
at every other place, which the next clause contradicts. Intended: "the definition of K only says that K is
non-real over the identity place". Wording only.

### Clarifications (no error)

**N1. (E) is the right hypothesis, in its strong form.** In the proof of Thm R.1 the bijection of P produced
from a conjugation permutes the distance classes (a field automorphism is not monotone), so (E) must quantify
over bijections preserving the equivalence relation on pairs, with classes allowed to move. C's wording ("maps
equal distances to equal distances and unequal to unequal") and Aut(~) in §2.3 are exactly that, and
pattern_aut.py implements exactly that (colour bijection `cmap`, not colour identity). What the proof really
uses is weaker: H = 1, i.e. no pattern automorphism whose class permutation f satisfies
(r_f(c)/r_f(c0))_c = tau((r_c/r_c0)_c) for a nontrivial field automorphism tau. Worth stating as (E'), since
it gives extra algebraic constraints on a hypothetical exotic automorphism (C's "what remains (i)").

**N2. Thm R.2 / Cor. 2.2: labelled vs unlabelled.** With LABELLED uniqueness (Cor. 2.2), (E) is automatic: for
pi in Aut(~), pi.x_P is again a strict realisation of the same labelled pattern, so pi.x_P is G-equivalent to
x_P and pi is in Sym(P) by Lemma 2.3. (U_C) is unlabelled uniqueness, and there (E) is genuinely needed
(pentagon). Both of C's statements are right; the coordinator's JOURNAL §0 sentence is right only labelled, as
C says in §6.

**N3. Reflections, zero distances, coincident points, Lorentzian signs.** Checked: G contains the swap, which on
the Euclidean real form is a reflection, so "similarity" consistently includes reflections; Sym(P) includes
reflections and Lemma 2.3 is correct with that. A conjugate cannot have coincident points or zero intervals,
because sigma is an injective ring map and delta_pq is a nonzero element of F; this also covers the
Lorentzian case (no two points on a null line). "Same pattern" needs injectivity on the squared distances
only, and that is automatic for a field embedding (strictness in C's terms). In the Lorentzian case intervals
are signed; C counts signed values, matching Roche-Newton-Rudnev's Delta_{1,1}.

**N4. X(n,d): "exactly d" (C) vs "at most k" (task).** Prop. 1.8(b) holds verbatim for either definition (both
sets are Q-semialgebraic). For n = g(k) they coincide if g(k-1) < g(k), which C uses silently (also for "an
extremizer is maximal" in §3(c)); it is true but deserves one line or a citation.

### Proof checks done (all steps re-derived)

- Lemma 1.1, Remark (k = Q(2^(1/3) w) is not c-stable: the cubic field contains one root of x^3 - 2). OK.
- Prop. 1.2 (a)-(d): identities for Re z, (Im z)(Im w); K = E(i y0); 16 Area^2 = 4 b^2 q; Heron in squared
  sides. OK. Prop. 1.4: all implications. OK ("equilateral triangle => h = 3a^2" OK).
- Prop. 1.5: R = sqrt(x_k)/2, N(R) = (pi/(2 sqrt 3)) x_k, k < B(x_k + 1); c_0 = 0.704504, 1/c_0 = 1.41944. (b):
  needs log n ~ log k; C uses Guth-Katz, but the trivial n = O(k^2) would not suffice for theta close to c_0
  (it suffices for theta = 1 only because 1.4194 > sqrt 2), so the citation is appropriate. OK.
- Prop. 1.7: collinear case (both subcases), linear system and determinant. OK apart from F1.
  Cor. (3): lambda_x collinear, new distances not in F(S), at most two per value, lambda_x <= D(S)+1. OK; it
  also holds for collinear S, and matches my Part 1 proof.
- Prop. 1.8 (a), (b). OK.
- Thm 2.1 (a)-(d). OK. Cor. 2.2. OK.
- Lemma 2.3. OK. Thm 2.4: (a) tau(F) in F, closure via Aut(C) and Q-rationality of G and of the Aut(~)-action,
  injectivity (directly: equal cosets give equal G-classes, then Thm 2.1(b)); note tau -> pi is an
  anti-homomorphism and Sym(P) need not be normal, so "injective map to the coset space" is the right claim,
  as C states. (b) classes = cosets tau.H. (c), (d). OK.
- Lemma 2.5: z + w = 1, zw = 1; the renormalising element of G for an edge of a realised Euclidean triangle
  is a Euclidean rotation (|eps| = 1), so the propagation stays in the Euclidean real form. Only
  nondegeneracy and distinctness are used, not strictness. OK.
- Thm R proof 1-3. OK.

### Computations

- `code/C/model_sets.py`, `pattern_aut.py`: rerun, output identical to the logs.
- `code/R/audit_C_table.py` (log next to it): independent recomputation for all 13 catalog items of the cells
  (5,2), (7,3), (9,4), (12,5), (13,6), (16,7): own backtracking for Aut(~) (cross-checked against brute force
  over all n! permutations for n <= 9), coordinates parsed from the catalog's exact expressions at 260 digits,
  [F:Q] as the degree (PSLQ) of a generic integer combination of the squared-distance ratios, and |H| by the
  criterion of Thm 2.4(a) (the class permutation of an automorphism sends the ratio vector to a Galois
  conjugate). Result: in all 13 cases index [Aut:Sym] = [F:Q] = |H| (2,3,1,3,1,1,2,1,6,2,1,1,1), and
  triangle-connectivity as in C's table. So C's observation 1, including H = Gal(F/Q), is confirmed.
- Completeness assumptions behind "all 13 catalogued extremizers": (i) the lists are complete: k <= 4
  Erdős-Fishburn 1996, k = 5 Shinohara 2008 (both refereed); k = 6: Wei 2012 proves only g(6) = 13, the
  completeness of the three-set list rests on the applet's own Oct 2026 classification (and
  Szöllősi-Östergård 2020 for the candidates), not refereed; k = 7: the seven-distances paper of this
  repository (Hexagon, not refereed). (ii) The statement itself, for each listed set, uses no completeness.
  (iii) "(U) holds for k <= 7" uses completeness and that listed sets are pairwise non-similar. (iv) Floating
  point: C's script rounds squared distances at 1e-7 from 10-digit catalog coordinates; my recomputation at
  260 digits gives the same classes.

## Part 3. Bibliographic check of the "from memory" items

- **Moree-Osburn**, Two-dimensional lattices with few distances, L'Enseignement Math. (2) 52 (2006), no. 2,
  361-380; arXiv math/0604163 (v2, 20 Oct 2006). CONFIRMED (UCD repository record; arXiv text read via
  alphaXiv). Theorem 1 and E_Sigma = 0.553311775832479... as C quotes; (2.4) E_L = sqrt|D| C(f)/2; Theorem 4
  is "Bernays' Theorem" (the constant), the asymptotic itself is their (2.3). Proposition 1 (finite Erdős
  number iff arithmetic) as C says.
- **Bernays' constant.** Moree-Osburn's table gives b_3 = C(X^2 + 3Y^2) = 0.6389094054453438822549...; the
  forms X^2 + 3Y^2 and X^2 + XY + Y^2 represent the same integers, and sqrt(3) b_3/2 = 0.5533117758 = E_Sigma,
  consistent. So C_3 = 0.638909405, c_0 = 0.70450, 1/c_0 = 1.41944. CONFIRMED.
- **Roche-Newton-Rudnev**, On the Minkowski distances and products of sum sets, Israel J. Math. 209 (2015),
  no. 2, 507-526, doi 10.1007/s11856-015-1227-z; arXiv 1203.6237v2. CONFIRMED (OpenAlex; arXiv text read).
  Theorem 1: Delta_{1,1}(P) != {0} implies |Delta_{1,1}(P)| >= c |P|/log |P|; Delta is the set of SIGNED
  squared Minkowski distances. As C states.
- **Erdős-Fishburn**, Maximum planar sets that determine k distances, Discrete Math. 160 (1996) 115-125, doi
  10.1016/0012-365X(95)00153-N. Bibliographic data CONFIRMED (OpenAlex). The wording of the conjecture
  ("k >= 3 some maximum set in the triangular lattice, k >= 7 every one") was not re-read in the original:
  NOT-CHECKED.
- Also confirmed in passing: Shinohara, Discrete Math. 308 (2008) 3048-3055; Wei, Electron. J. Combin. 19(4)
  (2012) P38; Guth-Katz, Ann. of Math. 181 (2015) 155-190.
