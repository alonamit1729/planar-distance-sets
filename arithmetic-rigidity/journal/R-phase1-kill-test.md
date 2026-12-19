# R (skeptical reviewer), phase 1: kill test of Price's Assertion A and Lemma 2.1

Manuscript: Liam Price / GPT-6.3 Astra, Hexagon 2612.03581v1 (18 Dec 2026), TeX at `/tmp/price/src/89-proof.tex`.
Notation: n = |P|, D = D(P), L = log(2n), W = log L.

Status tags: [PROVED] [PROOF-DRAFT] [COMPUTED] [HEURISTIC] [GAP] [ERROR] [NOT-CHECKED].

## Part 1 (written BEFORE reading the manuscript's proofs)

### 1a. Attempts to break Assertion A

Assertion A: n large, D <= n/sqrt(L)  =>  after a direct similarity P lies in a conjugation-stable number field
of degree <= 100 W^2.

What would kill it: a family with D <= n/sqrt(L) that is (i) transcendental/flexible, or (ii) algebraic of degree
growing faster than (log log n)^2. Degree 4, 6, ... examples do NOT threaten A (100 W^2 is huge); they only bear on
sharpness.

**Lattice discs (degree 2).** [HEURISTIC, standard] Disc of n points of Z[omega]: D ~ 0.7045 n/sqrt(log n);
Z[i]: ~0.973 n/sqrt(log n). Both under the threshold 1 asymptotically, so the hypothesis is not vacuous. But the
second-order Landau term is positive, so at computable n the ratio D sqrt(L)/n is larger (see computation below);
the hypothesis is really about astronomically large n for Z[i].

**Lattice disc plus one point outside the field.** [PROVED] Let Lambda = Z[omega] (or any lattice O in an imaginary
quadratic field K), P0 = Lambda in a disc, p not in K. If |p-a| = |p-b| with a != b in Lambda then p lies on the
perpendicular bisector of a,b, a line defined over K (it contains two points of K: midpoint and midpoint + i-rotated
difference... for Z[i]; in general the bisector is {z : conj(d) z + d conj(z) = |a|^2-|b|^2... } which is a
"K-rational" real line). Two distinct such lines meet in a point of K. So p lies on at most one such line l, and
all coincidences |p-a|=|p-b| come from the reflection in l: p sees >= n/2 distinct distances. So adding even ONE
point outside K to a lattice disc pushes D above n/2 >> n/sqrt(L). No counterexample of the form "lattice set +
few generic points". (Points of K with large denominator q behave the same way up to constants: their distances to
Lambda are norms in one residue class mod q, almost all distinct.)

**Transcendental rank-4 modules** P = {a + t b : a,b in Z[omega], |a|<=r1, |b|<=r2}, t transcendental.
[HEURISTIC] Difference set has ~16 n elements, the only coincidences of length come from the 6 units, so
D ~ 16n/6 > n. No log saving at all. Fails. In general a rank-r module gives ~2^r n differences and only a rank-2
(CM-type) structure gives the 1/sqrt(log) saving.

**Regular polygons / polygon hybrids.** Regular n-gon: D = floor(n/2) > n/sqrt(L) as soon as L > 4. Concentric
polygons, polygons + centre: D >= c n with no log saving. Z[zeta_m]-type hybrids are the cut-and-project sets below.

**Cut-and-project (model) sets from CM fields K of degree 2g, K+ totally real.** [HEURISTIC, own derivation]
P = {z in O_K : |sigma_i(z)| <= R_i, i=1..g}. n ~ prod(pi R_i^2) 2^g / sqrt|d_K|. Squared distances are totally
positive elements of O_{K+} in the box prod [0,4R_i^2]: about 4^g prod R_i^2 / sqrt(d_+) elements, so
(#candidate distances)/n ~ (2/pi)^g sqrt(d_+ N(d_{K/K+})) =: A_K. (g=1: 4/pi for Z[i], 2 sqrt3/pi = 1.1027 for
Z[omega], correct.) Among them the relative norms have density C_K/sqrt(log n) with
C_K = h^+ sqrt(rho_K prod_{ram}(1-Np^{-1})^{-1} prod_{inert}(1-Np^{-2})^{-1}) / (sqrt(pi) rho_+)   (class number
caveats ignored; checked: gives 0.7642 for Q(i), 0.6389 for Q(omega)).
 - K = Q(zeta_12) over Q(sqrt3) (unramified at finite primes, the best degree-4 case): A_K = (2/pi)^2 sqrt(12) =
   1.404, C_K ~ 1.105, so D ~ 1.55 n/sqrt(log n). Above threshold 1 by a constant factor.
 - K = Q(zeta_5): A_K = 2.03; Q(zeta_8): 2.29. Worse.
 - Large g: A_K >= ((2/pi) sqrt(rd_+))^g with root discriminants of totally real fields >= 3.66 (g=3), 5.19 (g=4),
   ... -> at least ~60 asymptotically (Odlyzko). So A_K grows exponentially in g; isodiametric inequality says
   disc windows are the best windows. To keep D <= n/sqrt(L) one would need e^{c g} <= O(1): no family with
   degree -> infinity, let alone faster than (log log n)^2.
 Conclusion: the model-set family supports the statement and suggests the truth is "degree 2 only" for threshold 1
 (and bounded degree for any threshold C n/sqrt(L)); 100 W^2 would then be far from sharp but not false.
 The shape 100 W^2 is what one expects from a proof giving D >= n exp(c sqrt(deg)) / L^{O(1)}.

**Small n.** A is asymptotic ("for large n"); for n < e^{36} or so many sets have D < n/sqrt(L) for trivial reasons
(e.g. D ~ n/6 families), so nothing can be tested numerically at accessible n. Not a defect of the statement but it
means no computer experiment can corroborate or refute A directly.

**Verdict of 1a:** no counterexample or near-counterexample found. [HEURISTIC]

### 1b. Own attempt at Lemma 2.1 (15 minutes)

Setting: E := Q(all ratios (x'-y')/(x-y) over comparisons) is a subfield of F = Q(P). Suppose E != F.

1. [PROVED] "E-line bound". Call a + E b (b != 0) an E-line. If z in P is not on the E-line l then the distances
   from z to the points of P on l are pairwise distinct: |z-y| = |z-y'| gives y-z = u(y'-z) with u in E, u != 1,
   so z = (y - u y')/(1-u) which lies on l (if y = a + s b, y' = a + s' b then z = a + ((s-us')/(1-u)) b).
   Since 0,1 in P and Q(P) = F != E, P is not inside the E-line E, and likewise not inside any single E-line
   (translate/scale). Hence every E-line has at most D points of P. (So I get D, not 2D.)
2. [PROVED modulo Guth-Katz] Elekes-Sharir: #{(x,y,x',y') : |x-y| = |x'-y'| != 0} = sum over direct motions g of
   m(g)(m(g)-1), m(g) = |gP cap P|, and it is >= (n^2-n)^2/D >= (1-o(1)) n^3 sqrt(L). Guth-Katz:
   #{g : m(g) >= k} << n^3/k^2, so motions with m(g) < K contribute O(n^3 log K). With K = exp(L^{0.2}) that is
   O(n^3 L^{0.2}) = o(n^3 sqrt L). So almost all the energy sits on motions with >= exp(L^{0.2}) matches.
   Translations contribute <= n^3 in total.
3. [PROVED] If g(z) = uz + c is a rotation (u != 1) with u in E and f = c/(1-u) its centre, then x, gx, f lie on
   one E-line (gx - f = u(x-f)). So each rich rotation maps every E-line through its centre to itself.
4. [GAP in my attempt] I did not find in 15 minutes how to turn 1-3 into an upper bound o(n^3 sqrt L) for the
   energy. Expected tool: project F -> E^2 subset C^2 E-linearly (injective on P, E-lines -> complex lines) and
   use point-line incidences in C^2 (Toth/Zahl) to say that few pairs lie on rich E-lines:
   pairs on E-lines with >= K points << n^2/K + n D. I do not see without reading how poor lines are handled.
   Also unclear to me a priori: if E is defined only from RICH motions, step 1 is not available as stated
   (the comparison |z-y|=|z-y'| may come from a poor motion).

Tools needed: Elekes-Sharir, Guth-Katz rich-motion bound, complex Szemeredi-Trotter.


### 1c. Small computation [COMPUTED] (`code/R/lattice_disc_ratio.py`)

D sqrt(L)/n for lattice discs (X = 4R^2):

| X | Z[i]: n, ratio | Z[omega]: n, ratio |
|---|---|---|
| 1e5 | 78549, 1.058 | 90715, 0.771 |
| 1e6 | 785349, 1.040 | 906901, 0.757 |
| 1e7 | 7854029, 1.029 | 9069115, 0.748 |

So the square-lattice disc does NOT satisfy D <= n/sqrt(L) at any computable n (limit 0.973 is approached from above,
slowly); the triangular one does. The manuscript's threshold constant 1 is arbitrary; nothing hinges on it.

## Part 2 (after reading the manuscript: intro 85-480, sec 2 480-796, Prop thm:graphs 1470-1537, sec 8 2523-2972,
statement of Prop thm:simultaneous 2182-2217)

### 2a. Lemma 2.1 (`thm:incidences`, lines 686-725), line by line

Proof structure: E any conjugation-stable proper subfield of F.

1. E-line bound, lines 698-705: an affine E-line has <= 2D points. **OK** [PROVED, rechecked].
   If > 2D points on a + bE (a in P, b a difference of points of P, so the similarity z -> (z-a)/b keeps
   everything in F), an outside point z has 3 points p1,p2,p3 of the line at one distance (pigeonhole), they are
   non-collinear (3 points of a circle), and z (conj(p2)-conj(p1)) + conj(z)(p2-p1) = |p2|^2-|p1|^2 and the same with
   p3 is a 2x2 system over E (HERE conjugation-stability of E is used) with determinant 2i Im(...) != 0. So z in E,
   all of P on the line, which then contains 0,1 so is E, so F = Q(P) inside E. Contradiction. Fine.
   (My own 1b argument gives <= D for E = field of all ratios, without conjugation-stability; theirs is the right
   one for the rich-multiplier field, which answers my worry in 1b step 4.)
2. j-rich E-lines, lines 707-715: #lines with >= j points = O(n^2/j^3 + n/j). **OK**. E-collinear <=> C-collinear
   in E^r (a + bC meets E^r in a + bE), generic projection C^r -> C^2 preserves distinctness and non-collinearity,
   complex Szemeredi-Trotter. (r >= 2 because P is not in one E-line.) Fraction of segments on lines with > J
   points: sum over dyadic j in [J, 2D] of (n^2/j^3 + n/j) j^2 = O(n^2/J + nD). OK.
3. Count, lines 717-723: for a first segment (x,y) and x', a second segment with multiplier in E has
   y' on the E-line x' + E(x-y); if that line is poor, <= J choices. So <= n^3 J comparisons with multiplier in E
   among poor-line segments. OK. With E = Q(multipliers of motions with k_g >= exp(L^0.2)): conjugation-stable
   since conj(u) = 1/u. OK. Comparisons with multiplier outside E come from motions with 2 <= k_g < exp(L^0.2),
   at most O(n^3 L^0.2) by (2.1). Lower bound: poor-line segments are (1 - O(L^-0.1)) n^2, D lengths,
   Cauchy-Schwarz gives >= (1-o(1)) n^3 sqrt(L). n^3 L^0.1 + O(n^3 L^0.2) = o(n^3 sqrt L). **OK**.
4. Conjugation nontrivial, line 724: F generated by unit-modulus elements so conj-stable; F real => P collinear
   => D >= n-1. **OK**.
5. Remark lines 727-731 (two embeddings agreeing on few comparisons): follows from 1-3 with
   E = Q(unit u : sigma_i u = sigma_j u), proper and conj-stable. **OK**.

**Lemma 2.1: OK.** Inputs: Guth-Katz Prop 2.5 and complex Szemeredi-Trotter only. I found no gap.

Two by-products worth keeping [PROOF-DRAFT, mine, not in the manuscript]:
 - The "all ratios" half of the lemma needs neither Guth-Katz nor sqrt(L): if E = Q(all comparison ratios) != F then
   ALL comparisons have multiplier in E, so n^3 J >= (n^2 - C n^2/J - C n D)^2 / D, false as soon as D <= c0 n
   with c0 ~ 1/(20 C), C the complex Szemeredi-Trotter constant. So: **D(P) <= c0 n, 0,1 in P  =>
   Q(P) = Q(ratios of equal-length segments)**, for an absolute (tiny, C is not explicit in the literature) c0.
   Not applicable to Erdos-Fishburn extremal sets (D ~ n/2), but it is the right "rigidity starts here" statement.
 - The rich version holds under D <= eps n with richness threshold exp(c/eps).

### 2b. Section 8 (`thm:degree`, lines 2529-2972): logical chain

Chain: suppose > 100 W^2 embeddings F -> C (infinite allowed). Orbits of {precompose tau} x {postcompose conj}
have size 2 or 4 (three types, list complete: checked, stabilizer argument). Four groups (real; compact+nearly
compact; nearly real; separated). > 25 W^2 orbits so one group has >= m = ceil(W^2). List <= 4m embeddings,
<= W^10 as Prop 7.1 (`thm:simultaneous`) requires. Prop 7.1 gives simultaneous coordinates with a non-concentration
("slab") estimate; 8.2-8.3 make motions nearly block diagonal; 8.4-8.6 show the occupied e^-T-grid X in R^d has
log|X| >= dT - T W^-1200; 8.7 turns this into hypothesis (4.2) of Prop 4.1 (`thm:graphs`) at some scale, and
Prop 4.1 says such data cannot exist. Then <= 100 W^2 embeddings => algebraic (a transcendence basis would give
infinitely many embeddings; F finitely generated) of degree = #embeddings.

Step verdicts:
 - 2595-2613 selection of orbits, count 100 = 4 groups x 4 per orbit x W^2 with slack: **OK**. The 100 is not
   "derived" from anything sharp: Prop 4.1 only needs A + log V = o(r) with A = 2W, log V = 0.08 W, and r <= 10 Q^2,
   so any r >> W would do as far as 8.7 is concerned; W^2 is a convenience (other parameter towers W^100, W^400,...
   are tuned to it). So "100 W^2" is a safe-side constant, and the method's natural limit is degree ~ W * omega(1).
   This matches the model-set heuristic of 1a (constant c_g = e^{Theta(g)} vs loss L^{O(1)} allowed), a
   consistency check in the manuscript's favour.
 - 2967-2971 transcendental / infinite degree case: **OK**.
 - 8.7 verification of hypotheses of Prop 4.1 (lines 2920-2965): law Pi = Pi_0 conditioned on retained
   comparisons satisfies (2.4) with A = 2W (sum Pi_0^2 = D/m^2 <= 1/(n^3 sqrt L), conditioning on prob >= 1/2
   costs factor 4; middle range: comparisons with k_g < K0 or > n/K0 number O(n^3 L^0.15), Pi_0-probability
   O(L^-0.175)): **OK**. r <= 10 Q^2, Q^30 <= V, norms <= e^{2T} <= e^V, determinants >= e^{-W^4}, projector
   closeness e^{-A/2} << e^{-3J}, error e^{-8T}, boundary probability by shift averaging, deficit sum divided by
   T/(2J) -> o(1), TV/entropy transfer (L^-0.0025 x L^0.0015 -> 0), mutual information O(W) by (2.5): all
   arithmetic **OK** as bookkeeping.
 - 8.6 Fourier/volume argument (lines 2877-2916): rechecked in detail (seminorm m, Cayley-Hamilton step, geometric
   sum < 1/2, density bound, covering count): **OK** given (8.5), (8.6), (8.7).
 - 8.5 covering (2826-2854), 8.4 (2766-2803), 8.2-8.3 condition numbers (2633-2764): read, plausible,
   **NOT CHECKED** in detail (depend on sec 5 `addition` and sec 7).
 - Line 2626-2631 (a retained motion with |lambda^2-1| >= e^{-W^500}) relies on (6.2) `eq:affine-2`: **NOT CHECKED**.
 - Prop 7.1 `thm:simultaneous` (sec 7, lines 2182-2522), sec 5, sec 6: **NOT CHECKED**. This is where the
   hypothesis D <= n/sqrt(L) must enter in an essential way (the slab estimate is false for, e.g., rank-4
   transcendental GAPs, which have D ~ 2.7 n).
 - Prop 4.1 `thm:graphs` and sec 3 `thm:planes` (lines 796-1770): the entropy obstruction, the genuinely new and
   deepest ingredient ("near-equality forces density det(1+ZZ*)^{-2 beta}, which lacks independent
   complementary projections"): **NOT CHECKED**. Assertion A stands or falls with it.

Effectivity: every "n large" needs L^0.00005 >> W^6400 or so, i.e. log log n > ~10^9. Assertion A says nothing
about any n one can write down.

### 2c. External theorems quoted (checked against the arXiv texts via alphaXiv)

 - Guth-Katz, arXiv:1011.4105v3, Proposition 2.5: "for any 2 <= k <= N, |G_k(P)| << N^3 k^-2", G_k = orientation-
   preserving rigid motions g with |P cap gP| >= k. Exactly as quoted (line 496). **OK**.
 - Zahl, arXiv:1203.4600v3, Corollary 1.3 (complex lines): m points, n complex lines in C^2 have
   O(m^{2/3} n^{2/3} + m + n) incidences, no restriction on m,n. Exactly as quoted (line 712). **OK**.
   (Originally Toth.) Constant not explicit.
 - Sharir-Solomon, arXiv:1501.02544 (SoCG 2015), Theorem 1 (Guth-Katz): m points, n lines in R^3, <= s lines per
   plane: O(m^{1/2} n^{3/4} + m^{2/3} n^{1/3} s^{1/3} + m + n). As quoted (lines 527-528). **OK**.
 - [higher] = an OpenAI GitHub preprint (23 Sep 2026) claiming the higher-dimensional distinct distances conjecture;
   cited only in the introduction for the n/log n planar bound (which is Guth-Katz anyway). Not load-bearing for
   Assertion A. **NOT CHECKED**.

## Part 3. Verdict

| Item | Lines | Verdict |
|---|---|---|
| Statement of Assertion A vs examples (lattices, lattice+point, transcendental GAPs, polygons, CM model sets) | 167-170 | no counterexample; heuristics consistent [HEURISTIC] |
| Lemma 2.1, E-line bound <= 2D | 698-705 | OK [PROVED] |
| Lemma 2.1, complex S-T step | 707-715 | OK |
| Lemma 2.1, count n^3 J + O(n^3 L^0.2) vs n^3 sqrt L | 717-723 | OK |
| Lemma 2.1, conjugation stability / non-real | 720, 724 | OK |
| Remark on two embeddings | 727-731 | OK |
| (2.1) from Guth-Katz | 496-503 | OK |
| (2.2)-(2.9), sec 2.6 incidence bound with plane cap | 505-682, 733-794 | NOT CHECKED (2.5 is used in 8.7) |
| Sec 8: orbit classification, pigeonhole to m orbits, constant 100 | 2570-2613 | OK (100 is slack, not sharp) |
| Sec 8: transcendental case | 2967-2971 | OK |
| Sec 8.6 Fourier / volume | 2877-2916 | OK given earlier displays |
| Sec 8.7 verification of hypotheses of Prop 4.1 | 2920-2965 | OK as parameter bookkeeping; each hypothesis of 4.1 is addressed |
| Sec 8.1 witness |lambda^2-1| >= e^{-W^500} | 2626-2631 | NOT CHECKED (needs (6.2)) |
| Sec 8.2-8.5 | 2633-2873 | read; NOT CHECKED in detail |
| Prop 7.1 (simultaneous coordinates), secs 5-7 | 1771-2522 | NOT CHECKED |
| Prop 3.1 / Prop 4.1 (entropy obstruction) | 796-1770 | NOT CHECKED: the crux |

Bottom line: no reason found to distrust Lemma 2.1 (confidence it is correct: ~97%). No reason found to distrust
Assertion A, but I verified only its outer shell (roughly 10-15% of the ~2500 lines it depends on); the
load-bearing novel parts are Props 3.1/4.1 and 7.1. Prior for an unrefereed 8900-line same-day AI manuscript being
fully correct is low; what I read is careful and internally consistent, with no sloppy step. My confidence that
Assertion A as stated is TRUE: ~80% (heuristics say much more is true); that the manuscript's proof of it is
complete and correct: ~40-50%, undetermined by this audit.

Advice for the campaign: Lemma 2.1 (and my elementary variant: D <= c0 n => Q(P) = Q(ratios), using only complex
S-T) can be built on now. Anything that uses "degree <= 100 W^2" should be labelled conditional on Price secs 3-8.
Assertion A is asymptotic with thresholds like log log n > 10^9; it gives nothing for concrete n or for
Erdos-Fishburn-size sets (D ~ n/2).
