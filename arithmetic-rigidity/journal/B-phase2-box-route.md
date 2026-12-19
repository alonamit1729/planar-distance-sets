# Investigator B, phase 2: the box route to bounded degree, and the "degree <= C W" form of Assertion A

Source: Price / GPT-6.3 Astra, Hexagon 2612.03581v1, `/tmp/price/src/89-proof.tex` (line numbers = that file).
Written 19 Dec 2026, one sitting (about 2.5 h). Tags: **[VERIFIED]** = I re-derived the step from the text;
**[PLAUSIBLE]** = structure read, not every line re-derived; **[GAP]**; **[ERROR]**; **[CONDITIONAL]** = follows
rigorously from named statements of the manuscript which I did **not** verify; **[READING]** = a claim about what
the manuscript's *proof* gives beyond its *statement* (needs a referee-level re-read before use).
"The manuscript states" and "I checked" are kept apart throughout. Nothing here certifies Parts II-IV of the
manuscript (lines 2977-8787, about 5800 lines): I read the statements and the places where the hypothesis on
D(P) enters, not the proofs.

Notation: n = |P|, L = log 2n, W = log L, D = D(P), eps = D sqrt(L)/n. A **box** of parameter T and degree d
(Def. `def:box`, l. 151-165): after a direct similarity, a conjugation-stable field K in C of degree d, a
fractional ideal a, radii R_sigma (equal at conjugate embeddings) with log|disc K| <= T and
prod_sigma R_sigma <= n e^T N(a); every point z is in K, |sigma z| <= R_sigma for all sigma, and m_z z in a for
some integer 1 <= m_z <= e^T.

---

## 0. Headline

1. **Assertion B does not use D = o(n/sqrt L) in any essential way** [READING, fairly confident]. Every
   inequality in §§21-22, 26 (heights, rotation model, first box) that uses D uses only D(P') <= n'/sqrt(L') for
   the current relabelled set P'. The "o" serves only to keep that hypothesis true after passing to subsets of
   size (1-o(1))n, which a fixed eps < 1 does equally well. Moreover the proof gives a first box on
   **(0.9 - o(1)) n** points (indeed (1 - 1/K - o(1)) n for any fixed K, with delta small in terms of K), not just
   ">>_delta n" as stated.
2. **The constant 1/2 in Assertion C is a deletion margin only** [VERIFIED at the level of the hypothesis chain]:
   its single use is l. 8425-8433, to have D <= n/sqrt L after deleting O(n/(log T)^12) points. Any theta < 1
   works with a threshold T_theta.
3. With eps fixed the iteration B -> C -> C -> ... cannot produce a contradiction but **stops at an absolute
   parameter T\*** and yields the conditional theorem of §3: a subset S of size >= c'n in a box of parameter
   <= T\*, degree <= (log T\*)^3; by field robustness K(P) = K(S), so **[K(P):Q] <= d_0 and K(P) is one of
   finitely many fields** (Hermite), for every large P with D(P) <= c n/sqrt L.
4. **What blocks eps = 0.7045 with the manuscript's assertions as literally stated:** the product
   (constant in C) x (proportion c_0 in B) = (1/2) c_0(delta), and the "o" in B. As stated, the theorem holds
   only for c <= c_\* with an unspecified, non-effective c_\* > 0, and is then **probably vacuous** (the
   manuscript's own main theorem says D >= c n/sqrt L; if c_\* is below the true constant, no P qualifies).
   With the two [READING] upgrades (item 1 and item 2) every c < 0.9, in particular 0.7045 + o(1), is covered,
   and with K large every c < 1.
5. **degree <= C W**: goes through; §2 of Task 2 below lists every use of m and of "o(r)". One real point:
   strictness of Prop. `thm:planes` must be used in epsilon-delta form (equivalent to the sequence form), and C
   is non-effective. Sharper: [K:Q] <= C_1 log(e D L/n) + C_2 W_tech where the second term is the bookkeeping
   term log V; as the text stands log V = 0.08 W, so the honest form is "<= C W" for D <= n/sqrt L, and
   "<= C(theta) W" for D <= n/L^theta with theta > 0.15 (as tuned).

---

## 1. Task 1(a): where is eps -> 0 used in Assertion B?

Assertion B (l. 171-176): "Along a sequence with D(P) = o(n/sqrt L) and the field conclusion of Assertion A, for
each sufficiently small fixed delta > 0 a subset of size >>_delta n admits a box of parameter L^delta and degree
at most 100 W^2." Proof = §§9-26 (Parts II, III), assembled in §26 `sec:first-box` (l. 7108-7469).

### 1.1 Every occurrence of the hypothesis on D in Parts II-III  (grep + reading of each place)

| line | where | what is used | needs eps -> 0? |
|---|---|---|---|
| 3235 | §10 `thm:spread` | D(P) <= n/sqrt L (statement) | no |
| 3800 | §11.1 rectangle bound, first use | Cauchy-Schwarz: area S^-0.02 gives n^3 sqrt L S^-0.04 > n^3 L S^-0.60 at S = L | no (constant 1; any constant C works, the margin is L^0.06) |
| 4252, 4781 | §13, §15 unrestricted range | D(P) <= n/sqrt L | no |
| 5474 | §18 `thm:first-doubling` | "Let D(P) <= n/sqrt L, P in K of degree <= 100 W^2"; output V, \|V\| = (1-o(1))n, \|V-V\| <= n exp(L^theta) | no |
| 6001 | §21 `thm:heights`, statement | "Start with a sequence D(P) = o(n/sqrt L)" | **only for persistence**, see below |
| 6089 | §21.2 | "Suppose P in K, D(P) <= n/sqrt L, d <= 200 W^2" | no |
| 6202 | §21.3 | B_0^2 << D n^3 (1 + L^{3 tau}) = o(n^4) | no: with D <= n/sqrt L this is n^4 L^{3tau - 1/2}, tau small |
| 6222 | §21.4 | "After passing to its subset the distance assumption still holds" | **persistence**: D(P) <= eps n/sqrt L and n' = (1-o(1))n give D(P') <= n'/sqrt L' iff eps < 1 fixed (or eps -> 0). With eps = 1 exactly it can fail by a factor 1+o(1). |
| 6278 | §22.1 `thm:rotation-model` hypotheses | P in K, D(P) <= n/sqrt L; omega sqrt L >= R^0.4; at most D(P) R^0.04 colours | no |
| 6658-6662 | §22.6 | M^2 << D R^0.04 omega n^3 R^0.21, so M/(omega n^2) << R^-0.075 by omega sqrt L >= R^0.4 | no (a constant factor in D is absorbed by R^-0.075) |
| 7111 | §26 proof of B | "Assume D(P) = o(n/sqrt L) along a sequence" | persistence only ("The distance hypothesis persists", l. 7119) |
| 7366 | §26.5 marked segments | O(sqrt(D n^3 R^0.09)) = O(n^2 L^-0.249) | no (D <= n/sqrt L, R^0.09 = L^{0.09 a}) |
| 7451 | §26.6 colours | at most D 2^{10 eta W} <= D R^0.04 colours | no |

[VERIFIED] for the lines listed (I read each in context). [GAP in my reading] §§9-20 (l. 2977-5998) were read
only at the level of statements; a use of D hidden inside those proofs that is not through the displayed
hypotheses "D(P) <= n/sqrt L" would not have been caught by this table. The statements themselves all carry the
constant-1 hypothesis, not an "o".

**Conclusion (a) [READING].** The proof of Assertion B is a proof of:

> **B' (first box, fixed constant).** For each fixed c_1 < 1 and each sufficiently small fixed delta > 0 there
> are c_0 > 0 and n_1 such that every P with n >= n_1, D(P) <= c_1 n/sqrt L, lying (after a similarity) in a
> conjugation-stable number field of degree <= 100 W^2, has a subset of size >= c_0 n admitting a box of
> parameter L^delta and degree <= 100 W^2.

Why the author wrote "o": sequence language is used for all o(1) terms, and with D = o(n/sqrt L) no constant
has to be tracked when passing to subsets (and the main theorem needs nothing more).

Also true formally, without reading any proof: **the literal Assertion B implies B' for some c_1 = c_1(delta) > 0**
(if not, sets P_k with n_k -> infinity, D(P_k) <= n_k/(k sqrt L_k) and no such subset form a sequence
contradicting B; this uses that the constant in ">>_delta" depends on delta only). That c_1 is not effective.

### 1.2 The proportion c_0: the proof gives 0.9 - o(1)  [READING]

Prop. `thm:rotation-model` (l. 6309-6321) has two conclusions: ">> n points" under the basic hypotheses, and
"all but O(n R^-0.03) points" if in addition (i) passing density >= c_0' a b omega on products of sets of masses
a, b >= exp(-R^0.32), and (ii) at most O(omega n^2 R^-0.04) passing pairs are outside the retained collection.
In §26 (ii) fails: the retained collection keeps passing segments with at most 10 eta W hits in (26.6)
(`eq:first-box-6`), and by Markov a proportion up to 1/10 + o(1) of the passing pairs is dropped (l. 7441-7444).
That is why B only claims ">>".

But the argument of §22.6 (l. 6652-6689) is quantitative. Let x omega n^2 be the number of passing pairs outside
the retained collection (x = 1/10 + o(1) in §26.4-26.6, small-discriminant case; x = o(1) in the
large-discriminant case §26.3 where omega = 1, all pairs pass, and only o(n^2) segments are omitted). Then:

- retained passing segments outside the set E of (22.12) number M << R^-0.075 omega n^2 (l. 6658-6662);
  so at most (x + o(1)) omega n^2 passing pairs lie outside E;
- E and its complement are unions of products of the parts of P by the label (s_p, psi[x_p]);
- passing pairs inside E on products with a side of mass < exp(-R^0.32) are o(omega n^2 / R) (l. 6672-6678);
- by the lower passing bound (i) (true in §26.4 with c_0' = 1 - o(1): "the passing proportion is
  omega + O_C(L^-C)" on products of masses >= exp(-R^0.32), l. 7313-7315; trivially true when omega = 1),
  applied to P_s x P, P x P_s (P_s = union of small parts) and to each product of large parts outside E:
  (1 - o(1)) omega area(E^c) n^2 <= (x + o(1)) omega n^2.

Hence |E| >= (1 - x - o(1)) n^2, and the point q of l. 6727 with at least the average number of partners in E
gives a box containing **>= (1 - x - o(1)) n = (0.9 - o(1)) n** points. Replacing "10 eta W" by "K eta W" gives
x = 1/K; the colour count D 2^{K eta W} <= D R^0.04 needs K eta log 2 <= 0.04 a, i.e. K <= 5770 with the
manuscript's eta = a/10^5, and any fixed K after taking eta smaller (eta enters elsewhere only as "small").
The earlier losses (§10 spread: O(n W^-4); §18: o(n); §21: o(n)) are o(n).

So [READING]: **B' holds with c_0 = 0.9 - o(1), and with c_0 = 1 - 1/K - o(1) for delta <= delta(K).**
I am fairly confident of the arithmetic above but it is a modification of a 70-line argument in an unverified
manuscript; treat as [PLAUSIBLE] until re-read by the reviewer.

---

## 2. Task 1(b): the iteration with eps fixed

### 2.1 The constant 1/2 in Assertion C  [VERIFIED as a statement about the hypothesis chain]

`grep` for "2\sqrt L": the hypothesis D(P) <= n/(2 sqrt L) appears only in the statement (l. 179) and in the
proof of the main theorem (l. 211). The proof of C (§§27-33) proceeds: `thm:terminal`, `thm:rectangles`,
`thm:box-degree`, `thm:box-differences` are applied to P under "D(P) <= n/sqrt L" (l. 7767, 7893, 8212, 8279);
then (l. 8425-8433) "Replace P by the subset given by (30.1) and relabel n, L ... D(P) <= n/sqrt L", where the
subset has lost O_xi(n/(log T)^12) points. That is the only place where the factor 2 is consumed. Therefore:

> **C_theta.** For each theta < 1 there is T_theta such that Assertion C holds with "D(P) <= theta n/sqrt L" in
> place of "D(P) <= n/(2 sqrt L)" and "T >= T_theta". (T_theta: C_xi/(log T)^12 <= 1 - theta, plus the
> manuscript's own threshold.)

[PLAUSIBLE, not needed below] Part IV is in fact insensitive to a constant factor in D: l. 8199-8205
(rho^2 << D sqrt L/n * ..., prefactor T^650 against S^0.001 = T^{10^5}), l. 8390-8395 (|D| <= D exp(T^{xi/10})),
l. 7884 ("with room to spare"), l. 6658-6662. So "C_Lambda: D(P) <= Lambda n/sqrt L, T >= T_Lambda" should hold
for every fixed Lambda, even Lambda = T^c. I did not check every use.

### 2.2 Running the iteration

Inputs: A; B' with (c_1, c_0, delta), delta < delta_0/3; C_theta with (C_0, T_theta, delta_0); and eps <= c_1.

- P_0 = first box, n_0 >= c_0 n, parameter L^delta <= T_0 := (log 2n_0)^{delta_0/2} for large n; degree
  <= 100 W^2 <= (log T_0)^3 for large n.
- Fix an absolute T\* >= T_theta (to be chosen). Apply C_theta with T_i = T_0^{2^-i} while T_i > T\*; let j be
  the first index with T_j <= T\*; so sqrt(T\*) < T_j <= T\*. Losses: the inputs T_{j-1}, T_{j-2}, ... have
  log T_{j-1-k} >= 2^k log T\*, so
  n_j >= n_0 (1 - s), s := sum_{i<j} C_0/(log T_i)^4 <= (16/15) C_0/(log T\*)^4.
- Legitimacy of step i: T_i <= T_0 <= (log 2n_i)^{delta_0} (as n_i >= n_0/2), degree <= (log T_i)^3 by the
  previous step, and D(P_i) <= D(P) <= eps n/sqrt L <= eps n/sqrt(L_i) <= [eps/(c_0(1-s))] n_i/sqrt(L_i).
  **Needed: eps/(c_0 (1-s)) <= theta.**
- Choose T\* = T\*(eps/c_0, theta) := max(T_theta, exp((2 C_0/(1 - eps/(theta c_0)))^{1/4})) (any T\* with
  (16/15)C_0/(log T\*)^4 <= 1 - eps/(theta c_0)). This requires **eps < theta c_0**.

Output: S := P_j, |S| >= c_0(1-s) n >= (eps/theta) n, in a box of parameter T_j in (sqrt T\*, T\*] and degree
<= (log T_j)^3 <= (log T\*)^3. By `thm:box-degree` applied to the last box (if T_j is above its threshold)
degree <= C_1 log T\*; for a fixed absolute T\* this is just another absolute constant.
Assertion D then says eps >= c T_j^-66 (`thm:terminal`): no contradiction, only a consistency condition.

So the **smallest reachable box parameter is an absolute constant T\*** depending on (eps/c_0, theta) and on
the (non-effective: `thm:box-degree` is proved by contradiction along a sequence, and C uses it at l. 8433)
thresholds of Assertion C. T\* -> infinity as eps/(theta c_0) -> 1.

### 2.3 What blocks eps = 0.7045

| version of the inputs | condition | admissible eps |
|---|---|---|
| literal A-D (B with "o", C with 1/2) | eps <= c_1(delta) (non-effective) and eps < c_0(delta)/2 | some absolute c_\* > 0, unknown; probably below the true Erdős constant, i.e. **vacuous** |
| B' with c_1 < 1 arbitrary but c_0 unknown, C with 1/2 | eps < c_0/2 | unknown |
| B' with c_0 = 0.9 - o(1) [READING §1.2], C with 1/2 | eps < 0.45 | **not 0.7045**: blocked by the "1/2" |
| B' with c_0 = 0.9 - o(1), C_theta [§2.1], theta < 1 | eps < 0.9 theta | **0.7045 OK** (take theta in (0.783, 1)) |
| B' with c_0 = 1 - 1/K, C_theta | eps < theta (1 - 1/K) | every fixed eps < 1 |
| eps >= 1 (e.g. square grid 1.53, Z[sqrt-2]) | needs A, Parts II-III and C at "D <= Lambda n/sqrt L" | [PLAUSIBLE] by the room in every estimate (A = log(Lambda sqrt L) in §8; L^0.06, R^0.075, T^O(1) elsewhere), not examined |

So for the extremizer constant 0.7045 exactly two upgrades of *statements* (not of mathematics, on my reading)
are needed: (U1) B' with c_1 > 0.7045 and c_0 > 0.7045/theta, (U2) C_theta with theta > 0.7045/c_0.
(U2) is a one-line change. (U1) is §1.1 (no new idea, re-tracking of constants) plus §1.2 (re-reading §22.6).

---

## 3. Task 1(c): the conditional theorem

### 3.1 Named hypotheses

- **(A)** Assertion A (l. 167-170): there is n_A such that n >= n_A and D(P) <= n/sqrt L imply that, after a
  direct similarity, P lies in a conjugation-stable number field of degree <= 100 W^2.
- **(B'[c_1, c_0, delta])** as in §1.1: n >= n_1, D(P) <= c_1 n/sqrt L, P in a conjugation-stable number field of
  degree <= 100 W^2 imply: a subset of size >= c_0 n admits a box of parameter L^delta and degree <= 100 W^2
  (L, W of the original size).
- **(C[theta, delta_0, C_0, T_theta])**: if D(P) <= theta n/sqrt L, and P admits a box of parameter T and degree
  d <= (log T)^3 with T_theta <= T <= L^{delta_0}, then a subset of size >= n(1 - C_0/(log T)^4) admits a box of
  parameter sqrt T and degree <= (log sqrt T)^3.
- **(R)** field robustness (C-phase1 Prop. 1.7, proved there, 6 lines): S in P, |S| > 2 D(P) imply K(S) = K(P),
  and every x in P is the circumcentre of three points of S.

The manuscript states (A), and (C[1/2, 10^-13, C_0, T_{1/2}]); it states B only along sequences with D = o.

### 3.2 Theorem  [CONDITIONAL; the implication is proved below]

> **Theorem B2.** Assume (A), (B'[c_1, c_0, delta]) and (C[theta, delta_0, C_0, T_theta]) with
> delta < delta_0/3, and let 0 < c <= min(c_1, 1) with c < theta c_0. Then there are constants n_0, T_\*, d_0,
> depending only on c/(theta c_0) and on the constants in the hypotheses, such that every planar set P with
> n >= n_0 points and D(P) <= c n/sqrt(log 2n) satisfies:
>
> 1. (large part in a bounded box) there is S in P with |S| >= (c/theta) n which admits a box of parameter
>    <= T_\* and degree <= d_0 = (log T_\*)^3: after a direct similarity phi there are a conjugation-stable
>    number field K_0 in C with [K_0:Q] <= d_0 and log|disc K_0| <= T_\*, a fractional ideal a of K_0 and radii
>    R_sigma with prod R_sigma <= |S| e^{T_\*} N(a), such that every z in phi(S) has |sigma z| <= R_sigma for all
>    sigma and m_z z in a with 1 <= m_z <= e^{T_\*};
> 2. (the field of all of P) K(P) = K(S) is a subfield of K_0; hence [K(P):Q] <= d_0, |disc K(P)| <= e^{T_\*},
>    and K(P) belongs to a finite set of number fields that depends only on T_\* (Hermite); moreover
>    phi(P) lies in K_0;
> 3. (all of P has polynomially bounded denominators and conjugates) for every x in P there is s in S with,
>    writing z = phi(x) - phi(s): m z in a for an integer 1 <= m <= 8^d e^{(6d+5) T_\*} n^2, and
>    |sigma z| <= 2 * 8^d e^{(6d+2) T_\*} n^2 R_sigma for every embedding sigma (d = [K_0:Q]).

Proof.
*Step 0.* Let eps = D sqrt L/n <= c. By (A) (c <= 1) P lies in a field of degree <= 100 W^2; by (B') (c <= c_1)
there is P_0, n_0' := |P_0| >= c_0 n, in a box of parameter L^delta.
*Step 1 (iteration).* Exactly §2.2 with T_\* := any number >= T_theta with (16/15) C_0/(log T_\*)^4 <= 1 - c/(theta c_0),
valid once n is so large that L^delta <= T_0 = (log 2n_0')^{delta_0/2}, 100 W^2 <= (log T_0)^3,
T_0 > T_\* and T_0 <= (log(n_0'))^{delta_0} (all hold for n >= n_0 since delta < delta_0/3 and c_0 is fixed).
Induction hypothesis at stage i < j: P_i has a box of parameter T_i and degree <= (log T_i)^3,
n_i >= n_0'(1 - sum_{l<i} C_0/(log T_l)^4) >= n_0'(1-s) with s <= 1 - c/(theta c_0). Then
D(P_i) <= D(P) <= c n/sqrt L <= c n_i/(c_0 (1-s) sqrt(L_i)) <= theta n_i/sqrt(L_i) (L_i <= L), and
T_theta <= T_\* < T_i <= T_0 <= (log 2n_i)^{delta_0} (n_i >= n_0'/2 ... if s > 1/2 use instead n_i >= (c/theta) n
and delta < delta_0/3; either way for n large). So (C) applies and gives P_{i+1} with parameter
sqrt(T_i) = T_{i+1} and degree <= (log T_{i+1})^3. At the first j with T_j <= T_\* put S = P_j:
|S| >= c_0 (1-s) n >= (c/theta) n, parameter T_j <= T_\*, and "enlarging T preserves all the conditions"
(l. 163) so the parameter may be taken to be T_\*; degree <= (log T_j)^3 <= (log T_\*)^3. (If j = 0, i.e.
T_0 <= T_\*, n is not large.) This is 1.
*Step 2.* |S| >= (c/theta) n > 2 c n/sqrt L >= 2 D(P) as soon as sqrt L > 2 theta. By (R), K(P) = K(S).
K(S) is generated by ratios of differences of points of S and their conjugates (C-phase1 Lemma 1.1); in box
coordinates these lie in K_0, which is conjugation-stable; so K(P) = K(S) is a subfield of K_0. For x in P and
a != b in S, (phi(x) - phi(a))/(phi(b) - phi(a)) = (x-a)/(b-a) lies in k(P), a subfield of K(P), hence in K_0,
and phi(a), phi(b) are in K_0; so phi(x) is in K_0. The discriminant of a subfield divides that of the field.
Number fields of bounded discriminant are finitely many. This is 2.
*Step 3.* Let x in P. By (R) x is the circumcentre of three points s_1, s_2, s_3 of S. Work in box coordinates,
tau = complex conjugation on K_0, a' = s_2 - s_1, b' = s_3 - s_1, z = x - s_1. From |z|^2 = |z-a'|^2 = |z-b'|^2:
  z = a' b' tau(a' - b') / Delta,  Delta = tau(a') b' - a' tau(b') != 0.
Let M = m_{s_1} m_{s_2} m_{s_3} <= e^{3T}, so M a', M b' are in a; put b = a tau(a) (a tau-stable fractional
ideal, N b = (N a)^2). Then M^3 a' b' tau(a'-b') is in a b and M^2 Delta is in b, so (M^2 Delta) = b d with d
an integral ideal, and z is in M^-1 a d^-1, whence (M N d) z is in a. Now
N d = M^{2d} prod_sigma |sigma Delta| / (N a)^2, and |sigma Delta| <= 8 R_sigma R_{sigma tau}, so
N d <= e^{6dT} 8^d (prod R_sigma)^2/(N a)^2 <= 8^d e^{(6d+2)T} n^2. This gives m <= e^{3T} * 8^d e^{(6d+2)T} n^2.
For the sizes: |sigma Delta| = |N Delta| / prod_{sigma' != sigma} |sigma' Delta|
>= M^{-2d} (N a)^2 * 8 R_sigma R_{sigma tau} / (8^d (prod R)^2) >= 8 R_sigma R_{sigma tau} 8^-d e^{-(6d+2)T} n^-2,
and |sigma(a' b' tau(a'-b'))| <= 16 R_sigma^2 R_{sigma tau}. Divide. This is 3. ∎

Remarks.
- Statement 3 is weak (a "box of parameter O(d log n)" for the whole of P), but it is a genuine global
  consequence: **P is contained in a set of n^{O(d_0)} lattice-type points determined by S.** I do not see how to
  get parameter O(1) for *every* point by a pure equidistance argument: the circumcentre formula divides by
  Delta, whose conjugates are not controlled from below for the particular triples a given x happens to see.
  [GAP/open] Whether an extremizer can contain a positive proportion of points with denominators growing with n
  is a real question; statement 1' below says "no" conditionally.
- **1' (near-full density) [CONDITIONAL on the stronger reading of §1.2].** If (B') holds with c_0 = 1 - 1/K for
  every K (delta <= delta(K)), then for every kappa > 0 and c < 1 there is T_\*(kappa, c) such that all but
  kappa n points of P lie in **one** box of parameter T_\*(kappa, c): choose K and T_\* with
  (1 - 1/K)(1 - s) >= 1 - kappa and c < theta (1 - kappa).
- With the manuscript's literal statements: (B') for some non-effective c_1(delta) > 0 and unspecified c_0(delta)
  (the formal argument in §1.1), theta = 1/2. Theorem B2 then holds for c < min(c_1, c_0/2): a correct
  implication from Assertions A, B, C exactly as stated, **but possibly about the empty class of sets**.
- With the [READING] upgrades: c_1 any number < 1, c_0 = 0.9 - o(1), theta any number < 1; so the theorem covers
  **every c < 0.9, in particular all sufficiently large Erdős-Fishburn extremizers (c = 0.7045 + o(1))** and all
  subsets of at least 79% of a triangular-lattice disc.
- All constants are astronomically large and non-effective: T_\* >= the threshold of Assertion C, which uses
  `thm:box-degree` (proof by contradiction along a sequence via Prop. `thm:graphs`); n_0 >= exp(T_\*^{2*10^13})
  (from T_0 = L^{delta_0/2}, delta_0 = 10^-13, l. 8770) and n_0 >= exp exp(10^42) (from 100 W^2 <= (delta_0 W/2)^3).

### 3.3 What "a box of bounded parameter" means concretely

Let K_0 have r_1 real embeddings and r_2 conjugate pairs; conjugation-stable and non-real, so the identity and
tau form one pair. Minkowski map j: K_0 -> R^{r_1} x C^{r_2}. For m >= 1, Lambda_m = j(m^-1 a) is a lattice of
covolume m^-d 2^-r_2 sqrt|disc| N(a). The box says

  phi(S) is contained in the union over m <= e^{T_\*} of { z in m^-1 a : |sigma z| <= R_sigma for all sigma },

i.e. in the union of at most e^{T_\*} **cut-and-project (model) sets**: physical space C (the identity pair),
internal space R^{r_1} x C^{r_2 - 1}, lattice Lambda_m, window = product of intervals/discs of radii R_sigma,
truncated to the physical disc of radius R_id. All of them sit in the single lattice Lambda_{M}, M = lcm(1..e^{T_\*}).
The volume condition says each layer m has at most O_d(m^d e^{T_\*}/sqrt|disc|) * |S| + (boundary) points, so
**S has density >= exp(-O(d_0 T_\*)) in a model set of a number field of degree <= d_0 and discriminant
<= e^{T_\*}** — a positive absolute density. Free parameters that remain: the field (finitely many), the ideal
class of a (finitely many), the shape (R_sigma) of the window (units of K_0 rescale it, so only the shape modulo
the unit lattice matters, a compact family for totally complex K_0 of CM type, but in general an honest
continuous parameter), and which subset of the model set S is.
For d = 2 (the conjectured truth for extremizers): S is, up to similarity, a subset of density >= c of a disc
in m^-1 a, a an ideal of an imaginary quadratic field with |disc| <= e^{T_\*}: **a positive-density subset of a
lattice disc in one of finitely many CM lattices.**

### 3.4 Consequences for the campaign's targets  [CONDITIONAL on A, B', C_theta]

- Target 2: [K(P):Q] <= d_0 for every large extremizer. Stronger: K(P) ranges over a **finite list of fields**
  for all n >= n_0 (and by (R), F(P), the field of squared-distance ratios, over a finite list of real fields).
- With C-phase1 §2 (Galois orbit of the configuration has [F:Q] members): the number of Galois-conjugate
  realizations of a large extremizer is bounded by d_0/2.
- It does not give degree 2, and it cannot: the argument is insensitive to constants below 1.

---

## 4. Task 1(d): sanity against CM model sets

- Heuristic (B-phase1 §4, coordinator §0): a model set in a CM field of degree 2g has D ~ C_K n/sqrt L, with
  C_K >= 1.4 for the quartic fields tested and C_K growing (log C_K of order g or g log g). Theorem B2 has the
  hypothesis c < 1, so for these sets it says nothing: no contradiction.
- Consistency of the mechanism with such sets, if one believes the Lambda-version (D <= Lambda n/sqrt L):
  a model set of degree 2g is itself a box with T about log|disc K| + O(1) >~ g (Minkowski), and
  `thm:terminal` (l. 7748-7755) says D >= c n/(T^66 sqrt L): compatible with D ~ C_K n/sqrt L, C_K >= 1.
  `thm:box-degree` says d << log T **under D <= n/sqrt L**: a model set of degree d and T ~ d (bounded root
  discriminant towers) with D <= n/sqrt L would contradict it for large d. So the manuscript implies
  [SOURCE-CLAIM]: *model sets of large degree and small root discriminant have C_K > 1*, in agreement with the
  heuristic that C_K grows with g. In the Lambda-version the same statement reads d << log T + log Lambda,
  i.e. C_K >= exp(c d) when T ~ d: exponential growth of C_K in the degree, the same shape as the heuristic
  log C_K ~ g (towers) and weaker than g log g (cyclotomic). Consistent.
- Consistency at the bottom: triangular-lattice disc (0.7045) and Gaussian disc (0.9730) are boxes with
  d = 2, T = O(1); a (1-kappa)-subset of the triangular disc has eps = 0.7045/(1-kappa). Nothing in B2 is
  contradicted by them; they show that the finite list of fields contains Q(sqrt-3) and (for c > 0.973) Q(i).
- A check on statement 1 with the polygon: regular n-gon has D = n/2, outside the hypothesis. A lattice disc
  plus t "junk" points: each junk point adds about n new distances unless special, so t = O(1/sqrt L)... i.e.
  no junk at all asymptotically at fixed c; consistent with 1' (all but kappa n points in one box), and suggests
  that 1' is far from sharp (the truth may be "all but o(n)" or even "all").

---

## 5. Task 2: the sharpened Assertion A, "degree <= C W"

### 5.1 Statement

> **Proposition B2.2 [CONDITIONAL on §§2-8 of the manuscript being correct as written; the change from
> ceil(W^2) to ceil(C W) is VERIFIED line by line below].** There are an absolute constant C_\* and n_\* (both
> non-effective) such that for every planar P with n >= n_\* points, 0, 1 in P and D(P) <= n/sqrt L, the field
> F = Q(P) is a conjugation-stable number field with
>   [F:Q] <= 16 ceil(C_\* W),  W = log log 2n.
> More precisely, with A_P := log(4 e D(P) L/n) (= W/2 + O(1) at D = n/sqrt L) and V the norm parameter of
> Prop. `thm:graphs` (log V = 0.08 W as the text is tuned), the number m of orbits of embeddings in any one of the
> four groups of §8.1 satisfies m <= C_\*\*(A_P + log V).

Range of validity. (i) D <= n/sqrt L: this is the hypothesis under which §§5-8 are written; nothing else is
claimed as checked. (ii) [PLAUSIBLE, not checked line by line] D <= n/L^theta for theta < 1/2 close to 1/2: the
proof of §§5-8 uses D only through "eps n^2 segments carry >= eps^2 n^4/D comparisons" against budgets
n^3 L^{0.15}, n^3 L^{0.1} r, n^3 L^{0.38} etc. (B-phase1 5.e, 6.b, 6.e, 7.d), which have room; Lemma 2.1 needs
D <= n/L^{0.21} (A-phase1). Then A_P = (1 - theta) W + O(1) and the conclusion is again <= C W. Because
log V = Theta(W) in the text, the form "C log(e D L/n)" is not better than "C W" unless (iii) below.
(iii) [PLAUSIBLE, B-phase1 §3.2] if all scales of §8 (Q_0 = L^{0.0001}, T = L^{0.001} or L^{0.00005},
A_scale = L^{0.0003}) are retuned to powers of W, then log V = O(log W) and the bound reads
[F:Q] <= C(log(e D L/n) + log W). Under D <= n/sqrt L this changes nothing (A_P ~ W/2 dominates).
The barrier A_P >= W/2 - O(1) (Guth-Katz gap, B-phase1 §3.3) is untouched: **C W is the end of this road.**

### 5.2 Proof: what has to be re-read with m = ceil(C W)

The proof is the manuscript's with two changes: (a) in §8.1 select m = ceil(C_\* W) orbits (l. 2605);
(b) use Prop. `thm:graphs` in the quantitative form G' below. Counting (l. 2601-2605 and 2967): more than 16 m
embeddings give more than 4m orbits (each orbit has <= 4 embeddings), hence a group with more than m orbits.

**G' (quantitative `thm:graphs`).** There are absolute C_g, c_g > 0 such that data as in §4.1 cannot exist for
large n if "A + log V = o(r)" is replaced by "r >= C_g (A + log V)" and "(4.2): deficit o(r)" by
"deficit <= c_g r" (all other hypotheses unchanged: Q^30 <= V <= L^0.08, r <= 10 Q^2, etc.).

Audit of every error term of §4 (l. 1470-1768):

| line | term as written | actual size | with r = C W |
|---|---|---|---|
| 1474-1478 | r <= 10 Q^2 | upper bound only; used for product bounds O(r(D+Q+log 2r)) (l. 1575-1586) | OK (C W <= 10 W^2) |
| 1548 (4.3) | h(Y) <= h_0 + o(1) | O(p d (J + log 1/p)), p << d e^{-3J/4}; absolute o(1) | OK |
| 1570 (4.5) | log c = sum + o(1) | e^{O(Q^10)} e^{-3J}; absolute o(1) | OK |
| 1592 (4.6) | h(Z',Y) >= h_0 + h(phi) - o(r) | exactly [deficit of (4.2)] + o(1) | = c_g r + o(1) |
| 1650 (4.8) | <= V^{O(1)} | (1+H)^2, H = V^{1.5}: log <= 3 log V + O(1) | O(log V) |
| 1667 | E_g KL(p_g, p~_g) = O(A) | <= A + O(1) by (2.5) | O(A) |
| 1685 | relative entropy >= -O(log V) "= -o(r)" | -O(log V) | >= -(C'/C_g) r |
| 1694 | E log(Pi(g)/r_g) <= A; "Since A = o(r)" | A | <= r/C_g |
| 1700 (4.9) | -o(r) | -(3A + O(log V) + O(1)) | linear in A + log V |
| 1711 | E log b_0 <= -h_0 + o(r) | deficit + o(1) | c_g r + o(1) |
| 1724 (4.10) | -o(r) | -(O(A + log V) + deficit/2 + o(1)) | OK |
| 1734 (4.11) | + o(1) | O(d^2 e^{-2J}); absolute o(1) | OK |
| 1746 | sum I_i <= I(x;x') = O(A) | C_3 A, (2.5) third line | <= (C_3/C_g) r |
| 1756 | choices within o(1) per block of the max A_{j,D} | r * o(1), genuinely per block (nets) | OK |
| 1759 | "-o(r)" | 2 x loss above | OK |
| 1763-1767 | (3.1) per block, error o(1) per block; strictness | r * o(1); needs the eps-delta form | see below |

Result of the bookkeeping [VERIFIED by re-deriving the chain (4.6)-(4.11)]: writing slack_i >= -o(1) for the
difference of the two sides of (3.1) in block i (averaged over the past Y_{<i}),
  sum_i slack_i <= C_4 (A + log V) + [deficit in (4.2)] + r o(1),   sum_i I_i <= C_3 A,
with absolute C_3, C_4. No term is "o(r)" in a sense that needs r/W -> infinity: every "o(r)" of §4 is either
O(A + log V), or the (4.2) deficit (which §8.7 delivers as o(1), l. 2944-2949), or r times an absolute o(1).

*Strictness in eps-delta form.* Prop. `thm:planes` (l. 847-857) says: uniformly in the stated laws, as
j, D -> infinity, M = o(D), (3.1) holds, and "no sequence with I -> 0 can satisfy the reverse inequality up to
o(1)". This is logically equivalent to: **there is k (depending on beta in {1,2} only) such that for
j, D >= k and M/D <= 1/k, every admissible law with I <= 1/k has slack >= 1/k.** (If not, for each k pick a
violating law: a sequence with I -> 0 and limsup slack <= 0.) Put eps_0 = delta_0 = 1/k. Each conditional
block law has I >= 0 and slack >= -o(1); by Markov the proportion (over blocks and pasts) with I > eps_0 is at
most (avg I)/eps_0, so
  avg slack >= delta_0 (1 - (avg I)/eps_0) - o(1) >= delta_0 (1 - C_3 A/(eps_0 r)) - o(1).
Against avg slack <= C_4 (A + log V)/r + deficit/r + o(1) this is a contradiction as soon as
  r >= C_g (A + log V), C_g := max(2 C_3/eps_0, 8 C_4/delta_0), and deficit <= (delta_0/8) r =: c_g r.
So G' holds with these constants. [VERIFIED given `thm:planes` as stated.]

*Is the non-effective slack uniform?* Yes in the sense needed: eps_0, delta_0 depend only on beta, by the
word "Uniformly" in the statement of `thm:planes` and the equivalence above. **The C W version needs exactly the
same uniformity over the class of laws (finite direction support, Gaussian mixtures, endpoint projections
varying along the sequence, M = o(D), arbitrary auxiliary conditioning) as the 100 W^2 version**; it needs no
rate. Whether the compactness argument of §3.4-3.5 really delivers that uniformity is the reviewer's audit
(A-phase1 GAP-minor 1-3), not affected by the choice of m. In the manuscript's version avg I = O(1/W) -> 0;
in the C W version avg I <= C_3/C_g is a small constant: this is the only substantive difference.

Uses of m (or r = m, 2m; d <= 4m) in §§7-8, each checked to be an **upper**-bound use, so that a smaller m is
harmless:

| line | use | requirement |
|---|---|---|
| 2185 (`thm:simultaneous`) | "any 1 <= r <= W^10 distinct embeddings" | 4m <= W^10 |
| 2221-2514 (§7.1-7.4) | m is the induction index (number of coordinates so far); costs O(m^2 eps n) points, exp(O(m H_1)) diameters, b <= exp(O(r(W^3 + log r))) | polynomial in W; smaller is better |
| 2605 | m = ceil(W^2) | **the choice**; replace by ceil(C_\* W) |
| 2617 | cost O(m eta), eta = L^-0.006 | smaller is better |
| 2722 | r = m or 2m blocks | - |
| 2736, 2748 | \|\|z_0\|\| <= e^{10 r A_scale}; r A_scale + 10T = o(Q_0) | smaller is better |
| 2769 | log(number of labels) = O(r(T + r A_scale)) <= L^0.0015 | smaller is better |
| 2795-2798 | words of length <= d <= 4m; row norm exp(W^5000 + O(m W^3)); §7.2 with H_1 = W^4020 >= 100 d (...) | smaller is better |
| 2811-2814 | bins e^{30 m H_0}; forbidden disks O(m n^3 e^{-100 m H_0}) | any m >= 1 |
| 2867, 2887 | m(xi) <= e^{20 r A_scale}; r A_scale = o(T) | smaller is better |
| 2877 | p = ceil(100 d T) | - |
| 2912 (8.8) | log\|X\| >= dT - T W^-1200 | independent of m |
| 2942-2946 | deficits sum O(T W^-1200 + dJ + d r A_scale + d log 2d + rJ + W), divided by T/2J: o(1) | smaller is better; gives deficit o(1) <= c_g r |
| 2957-2958 | "The entropy parameter is 2W, so its sum with log V is o(r)" | **the only lower bound on r**: now r >= m >= C_\* W >= C_g (2W + 0.08W) if C_\* >= 2.08 C_g |
| 2967 | "at most 100 W^2 embeddings" | now 16 ceil(C_\* W) |

(Here A_scale is the block-scaling parameter of §8.3, unrelated to the entropy cost A.) I found **no step that
fails with m = ceil(C W)**, and none that needs an intermediate exponent (W^{1+eps}, W log W). The exponent 1
is forced from below only by A_P + log V, as said.

Honest caveats for 5.2. [GAP] I did not re-audit §8.2-8.3 (normal forms; B-phase1 G2) or §7.3-7.4 bookkeeping
(G3); they are independent of the size of m. C_\* = 2.08 C_g with C_g = max(2 C_3 k, 8 C_4 k) where k is the
non-effective constant from compactness: **C_\* is not computable from the manuscript.**

### 5.3 Corollary used in Task 1

Hypothesis (A) of Theorem B2 can be weakened to "degree <= C_\* W" with no change (B' only needs
d = R^{o(1)}, R = L^{delta/100}). Conversely B2 shows that for D <= c n/sqrt L, c < theta c_0, the truth is
"degree <= d_0", so Assertion A (W^2 or W) is only the entry ticket to Parts II-IV.

---

## 6. What should go to memory / the coordinator

1. Target 2 has a clean conditional form (Theorem B2). Its inputs are Assertion A, a constant-tracked
   Assertion B (B'), and Assertion C with 1/2 replaced by theta (C_theta). Literal A-D give it only for an
   unknown small c (probably vacuous).
2. Two concrete referee tasks decide whether extremizers (c = 0.7045) are covered: (U1) re-read §22.6
   (l. 6652-6689) and §26.4-26.6 (l. 7300-7469) to confirm the first box holds on >= (0.9 - o(1)) n points
   under D <= c_1 n/sqrt L, c_1 < 1 fixed; (U2) confirm l. 8425-8433 is the only use of the factor 2 in C.
3. New unconditional-given-a-box lemma (statement 3 of B2, proof in §3.2 Step 3): if S in P, |S| > 2 D(P), and S
   lies in a box of parameter T and degree d, then every point of P has, relative to that box, denominator
   <= 8^d e^{(6d+5)T} n^2 and conjugates <= 2 * 8^d e^{(6d+2)T} n^2 R_sigma. [PROOF-DRAFT, elementary.]
4. Consequence worth stating in Document 1: conditional on (A), (B'), (C_theta), **the field K(P) of a large
   extremizer lies in an absolute finite list of number fields** (bounded degree and discriminant).
5. "degree <= C W" holds by the manuscript's own proof with m = ceil(C W), given `thm:planes` in its stated
   uniform form; C is non-effective; W is the floor of the method.
6. Not done: Parts II-IV proofs unread (5800 lines); the Lambda-versions (D <= Lambda n/sqrt L, Lambda > 1)
   are only argued by "room in the exponents".
