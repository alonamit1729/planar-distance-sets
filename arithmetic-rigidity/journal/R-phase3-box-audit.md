# R phase 3: audit of Theorem B2 (box route), skeptical reviewer

Source audited: `B-phase2-box-route.md`; manuscript `/tmp/price/src/89-proof.tex` (Hexagon 2612.03581v1, untrusted).
Status of this file: written progressively; verdict table at the end.

## 1. My own derivation (done before reading B's proof)

Setting: D(P) <= c n/sqrt(L), c fixed. Follow lines 194-218 with epsilon = c constant.

1. First box (needs a constant-epsilon version of Assertion B, i.e. B'): S_0, n_0 >= c0 n, parameter L^delta,
   degree <= 100 W^2. Enlarge to T_0 = (log 2n_0)^{delta_0/2}; for large n, L^delta <= T_0 (delta < delta_0/3,
   n_0 >= c0 n) and 100 W^2 <= (log T_0)^3 ~ (delta_0/2)^3 W^3. Fine, but only "for n large".
2. D(P_0) <= D(P) <= c n/sqrt L <= (c/c0) n_0/sqrt(log 2n_0). Assertion C needs this ratio <= 1/2. With epsilon
   constant this is a real restriction: c <= c0/2 (or c < theta c0 with C_theta). This is the first place where
   "epsilon -> 0" was used and cannot be dropped.
3. Iterate C with T_i = T_0^{2^-i} while T_i > B. Loss sum <= (16/15) C_0/(log B)^4 =: eta(B). In the manuscript
   B -> infinity so eta = o(1). With B a constant, eta is a positive constant, small when B is large. The hypothesis
   of C at step i reads D(P_i) sqrt(L_i)/n_i <= (c/c0)/(1-eta) <= theta, satisfiable iff c < theta c0, by choosing
   B = B(c, c0, theta, C_0, threshold of C). T_i <= (log 2n_i)^{delta_0} holds since n_i >= (1-eta) n_0.
4. The descent stops at T_j in (sqrt B, B]: the "T sufficiently large" in C is an absolute threshold, so B is
   independent of n. So T* = B is bounded independently of n, degree <= (log T_j)^3 <= (log B)^3.
   Size of the final subset: >= (1-eta) c0 n, and (1-eta) c0 >= c/theta by the choice of B.
5. Assertion D then gives only D >= n/sqrt L * exp(-B^110): consistent, no contradiction; D is not needed.

So the shape "(A) + (B') + (C_theta), c < theta c0 ==> a (c/theta) n-subset in a box of bounded parameter" is
what I get too. T* depends on (c, c0, theta) and on the constants of C_theta, and blows up as c -> theta c0.
Circumcentre extension, my sketch: if |S| > 2 D(P), each p in P has three points a,b,c of S at one distance, so
p = [a abar (b-c) + ...]/[abar (b-c) + bbar (c-a) + cbar (a-b)] in K. Denominator delta lies in
(m_a m_b m_c)^{-1} a.tau(a), |sigma delta| <= 6 R_sigma R_{sigma tau}; so the rational integer N(delta) scaled
clears denominators and |N delta| <= 6^d (n e^T Na)^2: denominator n^2 exp(O(dT)), conjugates R_sigma n^2 exp(O(dT)).
Caution: sigma(zbar) is bounded by R_{sigma tau}, not R_sigma (they differ unless K is CM/real); harmless here.

## 2. Audit of B's §3.2 (the implication), line by line

Verdict: **CORRECT-AFTER-FIX** (two cosmetic fixes, no change to the conclusions).

- Step 0. OK. (A) is applied to P itself (c <= 1), (B') to P (c <= c_1).
- Step 1. OK; identical to my §1. Checked: L^delta <= T_0, 100 W^2 <= (log T_0)^3, T_i <= (log 2n_i)^{delta_0},
  degree induction, and D(P_i) sqrt(L_i)/n_i <= c/(c_0(1-s)) <= theta iff s <= 1 - c/(theta c_0). The loss sum
  (16/15) C_0/(log T*)^4 is right because every *input* parameter exceeds T*. T* depends only on c/(theta c_0)
  and on (C_0, T_theta); it tends to infinity as c -> theta c_0. All "n large" conditions are of the form
  n >= n_0(T*, c_0, delta, delta_0).
  Remark: the size bound "(c/theta) n" undersells the result. What is proved is |S| >= (1-s) c_0 n for any
  s in (0, 1 - c/(theta c_0)], with T* = T*(s). State it that way.
- Step 2. OK. |S| > 2D(P) for large n; K(S) inside K_0 because box coordinates of S are in the
  conjugation-stable K_0; K(P) = K(S) by robustness; disc of a subfield: disc(K_0) = disc(F)^{[K_0:F]} N(rel.
  disc), so |disc F| <= |disc K_0| <= e^{T*}. Hermite-Minkowski: finitely many subfields of C with
  |disc| <= e^{T*} (bounded discriminant bounds the degree, so no separate degree bound is needed). `def:box`
  does say log|disc K| <= T (l. 157). phi(P) in K_0: also directly from the circumcentre formula.
- Step 3 (new circumcentre lemma). **Correct.** Re-derived: from z abar' + zbar a' = |a'|^2 and the same for b',
  z = a' b' tau(a'-b') / (tau(a') b' - a' tau(b')). Ideal bookkeeping: M^3 num in a.a.tau(a), M^2 Delta in
  b = a.tau(a), (M^2 Delta) = b d, z in M^-1 a d^-1, (M Nd) z in a; Nd = M^{2d} prod|sigma Delta| / (Na)^2
  (N tau(a) = N a); |sigma Delta| <= 8 R_sigma R_{sigma tau}; prod over sigma of R_sigma R_{sigma tau} =
  (prod R)^2 because sigma -> sigma tau permutes the embeddings. Lower bound for |sigma Delta| from the norm,
  then |sigma z| <= 16 R_sigma^2 R_{sigma tau} / |sigma Delta|. Constants 8^d e^{(6d+5)T} n^2 and
  2*8^d e^{(6d+2)T} n^2 R_sigma check. B correctly uses R_{sigma tau} (not R_sigma) for sigma(tau a): in a
  non-CM field sigma tau is not the complex conjugate of sigma.
  Numerical test (my script, /tmp/rscratch/circ2.py, not kept): K = Q(2^{1/3}, omega) (Galois, non-CM, d = 6;
  sigma tau differs from conj(sigma) at 4 of 6 embeddings), a = Z[theta, omega], 300 random triples with
  coefficients up to 50: equidistance holds, N(Delta) z is integral in all cases (exact arithmetic),
  |N Delta| <= 8^d (prod R)^2 and |sigma z| <= 2*8^d (prod R)^2 R_sigma in all cases, with large room.
  Fix F-a: (R) in B's §3.1 and Step 3 say "every x in P is the circumcentre of three points of S". That is
  false for x in S when |S| = 2D+1 (phase-2 audit, F1). Use it for x in P \ S only; for x in S take s = x, z = 0.
  Fix F-b: Step 1, "T_0 <= (log(n_0'))^{delta_0}" should read (log 2n_i)^{delta_0}; harmless.
- §3.3 ("S has density >= exp(-O(d_0 T*)) in a model set"): not checked line by line. NOT-CHECKED.

## 3. Claims (a), (b), (c) about the manuscript's proofs (my own reading)

All three are statements about an unrefereed text; "CONFIRMED" below means "the hypothesis chain of the
manuscript is as B says", not that the manuscript's proofs are right.

**(c) CONFIRMED.** grep over l. 7474-8787: the hypothesis with the factor 2 occurs only in the statement
(l. 179) and in the proof of the main theorem (l. 211). Inside the proof of C the distance hypothesis is always
"D(P) <= n/sqrt L": l. 7767 (terminal: "we can assume"), 7884, 7893 (rectangles), 8199, 8212 (box-degree),
8279 (box-differences), 8395. The only passage to a subset before the final one is l. 8428: "Replace P by the
subset given by (30.1) and relabel n, L", loss O_xi(n/(log T)^12), followed by the claim D(P) <= n/sqrt L at
l. 8433. I searched l. 7474-8787 for replace/relabel/delete/omit: the other omissions (l. 8302, 8336, 8373)
are of pairs or of an auxiliary set U inside one proof, with no relabelling. After l. 8433 the rotation model
(hypothesis D <= n/sqrt L, l. 6278) is applied to the relabelled set and the final loss O(n R^-0.03) needs no
distance hypothesis. So theta < 1 with threshold T_theta (C_xi/(log T)^12 <= 1 - theta, roughly) is right.
Two notes. (i) l. 8779 uses "L/L_old -> 1"; at bounded T this holds as n -> infinity. (ii) l. 8781 says
explicitly "There are no bounds of the form log L <= T^C required here", which is what allows the descent to a
bounded T; the thresholds are non-effective (`thm:box-degree` is proved along a sequence, l. 8219).

**(a) CONFIRMED** (at the level of §21, §22, §26, which I read; §§9-20 enter only through propositions whose
*statements* carry "D(P) <= n/sqrt L" with constant 1, so they are black boxes for this question and B's
self-declared gap about their proofs does not matter here). Places: l. 6001 (statement of heights, "o"),
l. 6089 and 6202 (need only D <= n/sqrt L: B_0^2 << n^4 L^{3 tau - 1/2}), l. 6224 ("After passing to its
subset the distance assumption still holds": the only place where a margin is needed, subset of size
(1-o(1))n), l. 7111 and 7120 ("The distance hypothesis persists"), l. 6278, 6665, 7364, 7451 (constant-1
hypothesis, with polynomial room). With D <= c_1 n/sqrt L, c_1 < 1 fixed, every relabelled set of size
(1-o(1))n keeps D <= n'/sqrt(L'). The uniform form B' ("for n >= n_1") follows from the sequence form by
contradiction. Caveat: c_1 = 1 itself is not covered.

**(b) CONFIRMED as arithmetic on top of the manuscript's stated estimates; overall PLAUSIBLE** (it extends a
proposition of the manuscript beyond its statement, inside the part of the paper, §22, whose proof nobody here
has verified). My re-derivation:
- §26.4 (l. 7318-7319): on products of sets of mass >= e^{-R^0.32} the passing proportion is
  omega + O_C(L^-C), i.e. two-sided with constants 1 +- o(1), since omega >= R^{1/2}/sqrt L.
- Not retained among passing pairs (l. 7441-7444): marked ones, o(omega n^2) (l. 7377); pairs failing
  §26.1-26.2, o(n^2 L^-100); pairs with more than 10 eta W hits, at most (1/10 + o(1)) omega n^2 by Markov
  from (26.6) (l. 7385-7386). So x = 1/10 + o(1).
- §22.6: retained passing segments outside E number M << R^-0.075 omega n^2 (l. 6662-6667). Hence passing
  pairs outside E <= (1/10 + o(1)) omega n^2.
- E and its complement are unions of products of the parts by (s_p, psi[x_p]) (l. 6672-6674). With
  mu_s = mass of the union P_s of parts below the threshold: passing pairs outside E are at least
  (1-o(1)) omega n^2 [area(E^c on large x large) + mu_s + (1 - mu_s) mu_s] - o(omega n^2), using the lower
  bound on each large product, on P_s x P and on (P \ P_s) x P_s, and the negligible passing count of E on
  products with a small side (l. 6675-6681). The bracket is >= area(E^c) - (negligible). So
  area(E^c) <= 1/10 + o(1), and the point q of l. 6727 has >= (0.9 - o(1)) n partners. B's sentence
  "applied to P_s x P, P x P_s" is slightly loose (the two rectangles overlap) but the count above closes it.
- Large-discriminant case (§26.3): omega = 1, o(n^2) segments omitted, so area(E^c) = o(1).
- K eta W in place of 10 eta W: colours D 2^{K eta W} <= D R^0.04 iff K eta log 2 <= 0.04 a; with
  eta = a/10^5, K <= 5770. So c_0 = 1 - 1/5770 - o(1) with no retuning. Checked.
So "0.9 n" is not in conflict with ">>_delta n" of Assertion B: the manuscript states the weak form because
its Proposition `thm:rotation-model` has only the two extreme conclusions.

## 4. Consistency with the model-set constants

No contradiction found. But the check has almost no power, and that should be said:
- With c < 0.9 only Q(sqrt -3) (0.7045) has a model set inside the hypothesis; with c < 1 also Q(i) (0.9730).
  All other computed constants are >= 1.026, i.e. outside "D <= n/sqrt L" altogether. The theorem's finite
  list is unspecified, so it cannot be contradicted by these numbers; it is merely compatible.
- Perturbation tests: (i) a (1-kappa)-proportion subset of a triangular disc has c = 0.7045/(1-kappa) and
  lies in the same bounded box. (ii) Adding eps n points of a coset of Lambda in (1/2)Lambda: the new
  distances are N(mu)/4 with mu not in 2 Lambda; since 2 is inert, these are the Loeschian numbers <= 4R^2 not
  divisible by 4, three times as many as the original distances. So one coset point already multiplies D by
  about 4: compatible with "all but kappa n points in one box of bounded parameter", and with item (3) not
  giving bounded denominators for every point.
- Things to keep in mind when quoting the result. (1) The manuscript's own theorem is only D >= c n/sqrt L for
  an unspecified tiny c; B2 at c = 0.7045 is a structure statement in a range where the manuscript's final
  count says nothing. That is not suspicious in itself (structure is obtained before the count), but every
  constant in it (T*, d_0, n_0) is non-effective and astronomically large. (2) If the Erdős-Fishburn constant
  0.7045 is the true minimum, the literal Assertion C (D <= n/(2 sqrt L)) has an empty set of instances for
  large n. So the manuscript never exercises C on a set that exists; C_theta with theta > 0.7045 is the first
  version with real instances. The extension is formally trivial ((c) above) but this is where an error in
  Part IV would first become visible. (3) The whole chain is conditional on Parts II-IV (about 5800 lines,
  proofs unread by anyone in this campaign).

## 5. Prop. B2.2 (degree <= C W)

Verdict: **CORRECT as a modification of the manuscript's argument, conditional on §§2-8 and on
`thm:planes` being uniform as stated.** Spot-checks (chosen as the most likely to hide a lower bound on r):
1. l. 1474-1481: constraints on r in §4 are "r <= 10 Q^2" and "A + log V = o(r)". "r >= Q^2" at l. 1479 is a
   description of the first application, not a hypothesis used in the proof. OK.
2. l. 1686 "relative entropy >= -O(log V) = -o(r)" and l. 1694-1697 "first term at most A ... since A = o(r)":
   these are the places where o(r) genuinely means O(A + log V); linear in A + log V, so r >= C_g(A + log V)
   suffices. OK. (4.6)/(4.9)/(4.10) re-traced: errors are deficit of (4.2) + O(A + log V) + o(1). OK.
3. l. 1756-1767: test functions within o(1) *per block*, and (3.1) with uniform o(1) per block: r o(1). The
   contradiction: manuscript needs avg I -> 0 and avg slack -> 0; with r = C W one has avg I <= C_3 A/r and
   avg slack <= C_4(A + log V)/r + o(1), small constants. B's epsilon-delta reformulation of the strictness
   clause (l. 853-857) is a correct contrapositive (laws with j, D >= k, M/D <= 1/k, I <= 1/k and
   slack < 1/k for every k would form a forbidden sequence), and his Markov step is right because the slack
   is >= -o(1) for every conditional law. OK, given "Uniformly in the stated laws" (l. 849).
4. l. 2604-2605: "> 100 W^2 embeddings ... at most four groups ... select m orbits from a single group".
   More than 16 m embeddings give more than 4m orbits, hence a group with more than m. OK.
5. l. 2748 "rA + 10T = o(Q_0)" (needed only in the nearly real/compact groups, A = W^3000), l. 2867-2887
   "rA = o(T)", l. 2942-2946 deficit sum O(T W^-1200 + dJ + drA + d log 2d + rJ + W) over T/(2J) steps:
   all improve when r decreases. OK.
6. l. 2957-2958 "The entropy parameter is 2W, so its sum with log V is o(r)": the only lower bound on r
   that I found in §8; with r >= C* W, C* >= 2.08 C_g. OK.
Not checked: §7 (simultaneous coordinates) beyond the statement "1 <= r <= W^10"; §8.2-8.6 internals.
C* is non-effective (compactness constant of `thm:planes`).

## 6. Verdicts and the form I sign

| item | verdict |
|---|---|
| Iteration with fixed epsilon stops at an n-independent T* (task 1) | CORRECT |
| Theorem B2, implication (§3.2 Steps 0-2) | CORRECT |
| Theorem B2 item (3), circumcentre lemma | CORRECT-AFTER-FIX (x in P \ S; trivial) |
| Hermite step | CORRECT |
| (a) B' with any fixed c_1 < 1 | CONFIRMED (reading) |
| (b) c_0 = 0.9 - o(1), and 1 - 1/K for K <= 5770 | PLAUSIBLE (arithmetic re-derived; rests on §22, §26 as written) |
| (c) theta < 1 in Assertion C | CONFIRMED (reading) |
| Consistency with model-set constants | no contradiction; test has little power |
| Prop. B2.2 | CORRECT as a modification, conditional; spot-checked, §7 NOT-CHECKED |
| B §3.3 density-in-a-model-set remark | NOT-CHECKED |

**Signed form (a correct implication from the named hypotheses).**
Let (A) be Assertion A. Let (B'[c_1, c_0, delta]) and (C[theta, delta_0, C_0, T_theta]) be as in B's §3.1, with
delta < delta_0/3. Let 0 < c <= min(c_1, 1), c < theta c_0, and 0 < s <= 1 - c/(theta c_0). Then there are T*
(depending only on s, C_0, T_theta) and n_0 such that every planar P with n >= n_0 and
D(P) <= c n/sqrt(log 2n) satisfies:
1. some S in P with |S| >= (1-s) c_0 n admits a box of parameter T* and degree <= (log T*)^3, with field K_0;
2. K(P) = K(S) is a subfield of K_0, so [K(P):Q] <= (log T*)^3, |disc K(P)| <= e^{T*}, K(P) is in a finite
   set of subfields of C depending only on T*, and phi(P) lies in K_0;
3. for every x in P \ S there is s_1 in S with z = phi(x) - phi(s_1) satisfying m z in a for some integer
   1 <= m <= 8^d e^{(6d+5)T*} n^2 and |sigma z| <= 2 * 8^d e^{(6d+2)T*} n^2 R_sigma for all sigma, d = [K_0:Q].
I do **not** sign "the theorem covers c = 0.7045" as a theorem; I sign: "if the manuscript's §§9-33 are correct
as written, then (B') holds for every c_1 < 1 with c_0 = 0.9 - o(1) and (C) holds for every theta < 1, so the
conclusion holds for every c < 0.9" as a correct reading of the manuscript (items (a), (c) confirmed, (b)
re-derived), to be labelled CONDITIONAL on an unrefereed text.
