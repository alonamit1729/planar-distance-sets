# Referee audit P2: second independent reading of Sections 18-22 (lines 5471-6730)

Object: Price / GPT-6.3 Astra, Hexagon 2612.03581v1, `/tmp/price/src/89-proof.tex` (line numbers = that file).
Written 19 Dec 2026 by a second referee sub-session. I read §§18-22 line by line and formed all verdicts below
**before** opening `P-audit-sec18-22.md`; the comparison with that journal is §4.
Upstream statements that the segment cites (§2 incidences (2.1), (2.6), Lemma `thm:incidences`; §5 (5.1)-(5.3);
§9.1; Props. `thm:normalization`, `thm:large-classes`, `thm:large-orders`, `thm:small-classes` + (17.6)) were read
as statements and checked only for "used inside their hypotheses"; their proofs are other segments.

Status: COMPLETE.

## 0. Headline

- **No error and no gap found in §§18-22.** Every inequality, exponent comparison and quantifier order I
  recomputed holds. All five results deliver exactly what later sections use.
- Three wording points need a one-line repair or a fixed reading (§2 below); none changes any estimate.
- The first reader's journal contains **no specific doubt that is an actual gap**: it marks every step VERIFIED and
  lists three "riskiest steps" plus six minor remarks. I checked all of these independently and confirm them
  (§4). Its low figure 0.65 is a prior about length and terseness, not a located problem.
- Probabilities (conditional on the cited Part II and §2/§5 statements): **segment correct as written 0.80;
  correct or repairable without a new idea 0.95.**

## 1. Table of verdicts

| # | Statement | TeX lines | Verdict |
|---|---|---|---|
| 18.1 | Lists of levels: L^{O_A(1)} orders per place over p <= L^A and L^{O_A(1)} unit intervals per embedding, valid for all but O_A(n^2 L^{-1/4} sqrt W) segments | 5486-5547 | correct |
| 18.2 | Prop. `thm:first-doubling`: V, \|V\| = (1-o(1))n, \|V-V\| <= n exp(L^theta) | 5473-5482, 5549-5588 | correct given §16.1 and §17 (statements); wording repair R1 |
| 18.2u | Unit count: units with all conjugates in [1/e, e] number exp(O(d^2)) | 5576-5580 | correct |
| 19.0 | Log-size calculus (products, determinants, inverses) | 5593-5603 | correct with reading R2 |
| 19.1a | (19.1) elimination with one parameter (perturbed Macaulay determinant) | 5607-5652 | correct (also checked numerically, §3) |
| 19.1b | (19.2) a point of bounded degree and size on any nonempty solution set | 5654-5678 | correct |
| 19.2 | Coefficient field k, (19.3), integral basis | 5682-5710 | correct |
| 19.3 | Spaces E, F, scale h, (19.5), bilinear map M | 5714-5748 | correct |
| 19.L | Lemma `thm:products` (no zero divisors over C) | 5750-5769 | correct |
| 19.4 | Finite fibres, size e^{O(m^2)}, stable under embeddings of k | 5771-5784 | correct |
| 20.L | Lemma `thm:factorizations` | 5786-5926 | correct |
| 20.3 | Integral-root bound O(B^{1/2}(1+D_1+log(2BH_1))^24) | 5928-5996 | correct |
| 21.1 | Content of an affine form: <= exp(L^{2 tau}) values off a fraction exp(-L^{omega_0}/2); scalars lambda | 6020-6084 | correct |
| 21.2-3 | Height assertion under the covering (21.3) | 6086-6217 | correct |
| 21.P | Prop. `thm:heights`, (21.1) | 6000-6018, 6219-6243 | correct |
| 21.5 | Wide ratios beta_i/beta_1 generate K | 6245-6258 | correct (remark R3 on rho) |
| 22.2 | (22.4) overlap bound; counts of rotations; omissions | 6352-6398 | correct |
| 22.3 | Module W_*, (22.5), consequences 1-2 of the short cutoff | 6400-6479 | correct |
| 22.4 | Lifting, (22.7) | 6481-6511 | correct |
| 22.5 | Two exceptional counts, <= n exp(-R^{0.18}) pairs (u, v) | 6513-6621 | correct |
| 22.6 | Passing pairs; set E; dim_E W_0 = 1; \|E\| >> n^2 resp. (1-O(R^{-0.04}))n^2 | 6623-6689 | correct |
| 22.7 | Fractional ideal, radii, box of parameter R^20 | 6691-6728 | correct |
| 22.P | Prop. `thm:rotation-model` (both conclusions) | 6316-6329 | correct |

## 2. What I checked, statement by statement (only the non-obvious points)

### §18
- 18.1. Retained nodes (population > nL^{-T}): pairs with unretained last common node cost n^2 L^{A+1-T} = n^2 L^{-19}.
  At most L^T retained leaves, fewer branching nodes, <= 2L^T+1 chains; recorded levels per coordinate
  <= 2L^T + (2L^T+1)L^{T'} = L^{O_A(1)}. A violating pair has its last common node on a chain with light combined
  shell and one endpoint in that shell. Marks: case 1 (target node a leaf or branching node) O(L^{T+1}) source
  levels per motion; case 2 O(L) level differences; both depend on the motion only (exact shift ord(u) at a
  finite place; within 2L+2 of log|sigma u| at an embedding because d_* <= |sigma(x-y)| <= n d_*). Parts have area
  <= L^{-T'} (fix the target point: its shell level and the difference fix the light source level). Swapped
  target order has multiplier -u, same marks. J = L^{A+2T+10}; J^{3/2} L^{1-T'/4} -> 0; so rho^2 sqrt L <<_A W.
- 18.2. Hypotheses of `thm:large-orders` (d <= L^{gamma/10}) and of §17 (f log p <= d A W < sqrt H) hold. The
  manuscript itself says the number of places in the unrestricted range is arbitrary (l. 4265, 4768), so listing
  every place where some difference has nonzero order is allowed. Exceptional positions
  O(d L^{gamma/3}) (L^{3 eta} < L^{gamma/3} since eta < gamma/40; primes below L^{gamma/10} add d L^{gamma/10});
  log-count O_{A,gamma}(d L^{gamma/3} W) <= L^gamma. Ideal x unit intervals x units:
  <= exp(2L^gamma + O_A(dW) + O(d^2)) displacements per length; \|M\| <= n exp(3L^gamma);
  \|V-V\| <= 2\|M\|^2/\|U\| <= n exp(L^theta) because 6 gamma < theta.
- **R1 (wording).** l. 5564 "all orders in the first coordinate are fixed": (17.6) gives both coordinates; "first
  coordinate" is enough only because the d applications run over all places (the second coordinate at nu is the
  first at conj(nu)). No change needed in the mathematics.

### §19
- **R2 (reading).** "log size <= h" (l. 5595-5597) must be read as: one integer q <= e^h clears the list and the
  *cleared* entries have all conjugates <= e^h. With this reading "by clearing" at l. 5729-5730 is exact (a
  relation of log size <= Gh clears to an integral one of log size <= Gh). Under the other reading one would need
  stability up to G^2 h; that costs nothing (take one more factor of G in the pigeonhole (19.4)), so either way
  fine.
- (19.1). Row count binom(4m+1, m). A monomial of degree 3m+1 not divisible by any z_i^4 (i>0) is divisible by
  z_0. s and Y occur only on the diagonal, so the coefficient of s^{r1} Y^{r2} is exactly 1. Lowest power of s is
  taken before specializing T, so F_j(t, .) may vanish identically exactly at roots of a T-only factor (these t
  are discarded in §20.1, l. 5853). Density of good a: induction on rows, valid.
- (19.2). Degree sum <= 4^{#equations} (successive Bézout), integer cuts of log size O((m+1)^4), locus at
  infinity has smaller dimension and is empty after the last cut, so the finite set is affine and nonempty.
  Degree of the point <= (e^{O(m)})^m; sizes by the norm of the leading coefficient.
- §19.2. 2+ceil(log_2 d) fields, a strict step doubles the degree, so two consecutive agree at some
  j <= ceil(log_2 d): log H <= 2d L^delta <= 4d L^delta and {log size <= H^2} in k.
- (19.5). h <= 100(H+2L+2) exp(C m'^10 (m+m^2)); m'^12 <= (600 W^2 L^eps)^12 = o(L^delta) since
  12 eps = 0.0012 xi < delta = xi/160; H >= exp(L^delta); H^2 <= exp(8d L^delta) < exp(L^gamma), gamma = 4 delta.
- Lemma `thm:products`. Trace from Kk' to K of the cleared zero-evaluating vector: nonzero at the normalized
  entry (q[Kk':K]); coefficients in K of log size e^{O(m'^2)}h < H^2, hence in k by (19.3); below Gh, hence the
  relation is already in the span defining E; contradiction with the basis. All three inequalities hold.
- §19.4. Fibre = Segre cap P(Z + C t) minus P(Z); P(Z) is a hyperplane there and misses the Segre variety, so no
  positive-dimensional fibre. Size bound 2^{2m} m^2, inside e^{O(m^2)}.

### §20
- 20.1. Restriction of scalars to Q: O(m') unknowns, O(m'^4) equations of degree 2; complexified fibre is a
  product over embeddings of k of finite systems (Q^sigma(t) != 0 for all complex t). Factors over Q; monic form
  A_0^{l-1} F_0(T, Y/A_0); linear factors give rational functions; e^{O(m'^2)} candidate tuples; a tuple not
  solving (20.4) over k(T) costs e^{O(m')} values of t. Count inside (20.2) because log 2B <= log 2N <= h.
- 20.2. f, g primitive, M(f, g) primitive of degree deg f + deg g (no zero divisors at every complex t and at
  the leading terms), Q primitive of degree 2; so M(f, g) = Q after a scalar from k. Specialization at an
  allowed t: f_j(t) != 0 because otherwise primitivity fails. Finiteness of the linear solutions via T = 0, 1, 2.
  Unique factorization in K[T]; second identity of (20.3) because the product relation has log size
  e^{O(m'^4)} h < Gh.
- 20.3. |y| <= exp(R^3); |F_Y| <= exp(R^5) < 2^{R^6}; enough primes in (2 sqrt B, R^10 sqrt B]; Hensel lift
  mod p^{M^2}; determinant divisible by p^{M(M-1)/2}; (k-1)/(kl-1) < 1/2 for l >= 2 and (l-1)R^3/(kl-1) <= R^{-2};
  total <= 2D_1^2 + R^6 * lR^10 sqrt B * (lk + D_1 l) << R^24 sqrt B.

### §21
- 21.1. Case "variable coefficients of rank one": hits divide the fixed minor of (A_0, A_i); case "A_i, A_j
  independent": minor of (F_1(x), A_i) is free of x_i, zero on a fraction <= e^{-L^tau}; both cases cost
  d^2 (exp(L^gamma)+L)(1/Z + e^{-L^tau}) = o(e^{-L^{omega_0}}), Z = exp(L^{tau/2}), gamma = tau/10,
  omega_0 = tau/8; zero vectors included. Small primes: log q <= L^{5 tau/8} = o(L^tau); (O(dW))^l / l! with
  l = L^{tau/8}. Log-count L^{5 tau/8} + O(d L^{tau/8 + gamma}) < L^{2 tau}.
- 21.2. log M_1 >= L^{0.9}; m = 2r+4 <= 3L^eps+10; rank one in the model (s, t) implies all long beta_j and s_x
  have log size (m')^{O(1)}(h+L) < exp(L^gamma), also through the conjugate form: so bad => rank >= 2 for both
  forms in every model.
- 21.3. Entries of all integer vectors are <= 2M_j <= N. Exceptional fraction of Lemma `thm:factorizations`:
  exp(o(L^delta) + O(L^gamma) - L^{0.9}/2). The exceptional set of t depends on the source only. Number of
  (s, t, conjugation, C) is exp(O(L^{2 eps})) = exp(o(L^{omega_0})). Transfer from parameter boxes to segments:
  box total <= n exp(O(L^eps)), each tuple on <= n segments (fixed representation per point). List of
  multipliers exp(O(L^{tau+eps} + L^{2 tau})). Motions below n exp(-L^{3 tau}) give o(n^3); the rest
  O(n^3 L^{3 tau}) in both orientations (§9.1 for reversing isometries). B_0^2 << D n^3 L^{3 tau} = o(n^4).
- 21.4. theta < eps/100, kappa <= L^{eps/50}, Sanders rank O(kappa^6) <= L^eps, volume <= n e^{L^eps} after
  doubling widths. Normalization by |N(alpha)|/alpha. The "o" in D(P) = o(n/sqrt L) is used only to keep
  D <= n/sqrt L on subsets of size (1-o(1))n; D <= c_1 n/sqrt L with fixed c_1 < 1 serves equally.
- 21.5. exp(O(L^{rho + 0.4a})) cosets, far below exp(L^{0.2}); two matches of a rich motion in the same pair of
  cosets give u in K_1; Lemma `thm:incidences`.
- **R3.** l. 6247 "rho < a/100" suffices for 21.5; (22.1) needs L^rho <= R^{0.005}, i.e. rho <= a/200; the only
  caller takes rho < a/10^9 (l. 7117). Harmless.

### §22
- (22.4). |V-uV| <= m e^{2b}/eta via the overlap; cover of 2A'+uA' by Q = (e^b/eta)^{O(1)} translates of A';
  induction gives Q^j translates for sum_{i<j} u^i (2A'); T^j distinct sums with T = min(N, |a_0|) (Gauss; the
  minimal polynomial is self-reciprocal up to sign because u^{-1} = conj(u) is a conjugate) or
  T = min(N, floor|sigma u|) (dominant term); T <= Q.
- Omissions. h <= R^2, k_g < n e^{-R^4}: third line of (22.2) on domain x domain, total
  omega n^3 exp(-0.9R^4 + O(d^2 R^2)). h <= R^{0.2}: first line and (2.1) give O(omega n^3 R^{0.21}).
- 22.3. log index and (1/2)log|disc E| = O(d^3 R^2); rounding error <= d e^{2d^2 R^2} <= e^{R^3};
  |sum_j v_j B| <= n e^{O(d^3 R^4)}; evaluations of the e^{R^6}-inflated O_E-box <= n e^{R^7}; H found in
  r+1 trials inside [e^{R^5}, e^{2R^5}]; evaluation injective on Lambda cap K because two bounded integral lifts
  differ by a relation with bounds 2(1 + rHe^{R^3})M_i <= He^{2R^3}M_i. Short cutoff: denominators and D_0
  <= exp(d r (R^8 + 2R^5 + log r)) <= e^{R^10}.
- 22.4. alpha c = s and alpha c' = t by substitution; the relation c'+y-u(c+x) cleared by m_0 N den(u) has
  entries <= e^{O(R^3)} M_i <= HM_i.
- 22.5, z != 0. Disjointness of the T translates of Z-Z uses a relation with entries <= 34M_i. den_E(u) divides a
  nonzero integral coordinate of norm <= e^{dR^11}: <= R^12 primes. (22.10): R^12 * d * exp(-c_1 (d+2)^9
  (log R)^2/8) -> 0. Total n exp(O(R^{0.01}) + R^{0.1} + O(d^2 + d log R) - c_1 R^{0.2}/(2d)) <= n e^{-R^{0.18}}.
- 22.5, dim W_0 >= 2, z = 0. p^{j_p} <= N(p)^{v} so prod p^{j_p} <= N b <= e^{R^2}; two generators form part of a
  local basis; each selected integer fixed mod p^{j_p} because an integer of p-order >= v has p-adic order
  >= v/e; condition depends on residues mod p^{j_p}; CRT with modulus <= e^{R^2} <= M_i. Interpolation
  (22.11)^{3/4}(22.4)^{1/4}; (1+dj)^d <= p^{j/8} for p > R^J.
- 22.6. The exceptional condition is a property of a product of parts of the domain, so the second and third
  lines of (22.2) can be applied to whole products; (ab)^{0.95} <= e^{-0.4R^30}(k_g/n)^{1.5} when one part is
  below e^{-R^30}. Case analysis for a same-colour comparison whose source is outside E: exception to (22.3); or
  k_g < n e^{-R^4}; or h(u) <= R^{0.2}; or middle with one-rotation offsets / z != 0 / dim W_0 >= 2; otherwise the
  source is in E. M/(omega n^2) << (R^{0.25}/(omega sqrt L))^{1/2} <= R^{-0.075}. Then passing pairs in E
  <= o(omega n^2) + C_0 omega |E|.
- 22.7. C contains the product of discs of radii T_sigma/(r_1+r_2); lattice points of a in R at least
  vol(R/2)/covol; prod T_sigma <= n exp(R^7 + O(d log 2d)) sqrt|disc E| N a; m_0 depends on the offset pair, which
  the box definition allows (one integer m_z per point). Parameters <= R^20.

### Interfaces (grep for \ref to the labels of the segment)
- `sec:first-doubling` is used only in 21.4 (l. 6223); the unit count is reused at l. 6082, 6382, 6880, 7212.
- (21.1) is used at l. 6926 (§24) and l. 7119 (proof of Assertion B) with rho < eta/10^4 = a/10^9: then
  L^rho <= R^{10^{-9}}, so (22.1) holds with room; `sub:heights-5` at l. 7131, 7197 with the same R.
- `thm:rotation-model` is used at l. 7298, 7462 (Assertion B; in the large-discriminant case omega = 1 and all
  three lines of (22.2) hold trivially) and l. 8422, 8588, 8760 (Assertion C, "O(D(P)) colours", inside the
  allowed D(P)R^{0.04}). (22.4) at l. 7256 and 8614 is applied to U with a progression of log length >= R^2:
  inside its hypotheses. The volume bound "using n" is repaired by the callers (l. 7464-7466).
- Section 22 output for Assertion C: O(nR^{-0.03}) lost points with R = (2T)^{1/10000} is below C_0 n/(log T)^4
  for large T, and R^20 is far below sqrt T.

## 3. Attempts at counterexamples and numerical checks (code in `code/R/phase11/`)

- `p2_macaulay_check.py`: (19.1) on f = x(y-2)(x-1), x(y-2)(y-3), x(y-2)(x+y-4), whose zero set is two lines
  plus the isolated point (1, 3). 36 x 36 perturbed Macaulay matrix (20 rows of the first kind, 16 of the
  second), random integer combinations. Result: lowest power of s is 15; its coefficient is
  40 Y^5 (Y-1)(5Y^5-5Y^4+192Y-160) for the x-coordinate and 243 Y^4 (Y-3)(Y-2)^5 (9Y-35) for the y-coordinate:
  both vanish at the isolated point, as claimed; the coefficient of s^20 Y^16 is 1, as claimed.
- `p2_overlap_check.py` (a): (22.4) for N x N grids (N = 8, 14) in Z[i], Z[omega], Z[sqrt(-2)] and rotations
  u = w/conj(w) with seven choices of w: log(m/overlap)/min(log N, h(u)) was between 1.00 and 2.00 in all 36
  cases with h(u) > 0, so the saving exp(-c min(log N, h)/d) holds there with c/d <= 1 (overlap is about
  m/N(den), as the lattice index predicts). (c): number of |t| <= B with an integral root for Y^2-T, Y^3-T,
  Y^2-T^3-1, Y^2-2T^2-1: at most 1.1 sqrt B; Y^2-T shows the exponent 1/2 of §20.3 is sharp.
  Part (b) of that script (a rank-2 progression in Q(i)) is not a meaningful test and is to be ignored.
- By hand: geometric-sided progressions {sum a_i u^i, a_i < Q^i} have overlap m/Q^{j-1} with uV, consistent with
  (22.4) (b ~ j log 2, N = Q^{j-1}, d >= j). Z[i] and Z[omega] discs in `thm:rotation-model`: E = Q(i) resp.
  Q(omega), W_0 a line, a box of bounded parameter. Sets on two lines or two circles and regular polygons have
  D >> n/sqrt L or kappa ~ log n, so no hypothesis of §18, §21, §22 is met; they give no test.
- I could not build any configuration contradicting an intermediate claim.

## 4. Comparison with the first reader (`P-audit-sec18-22.md`)

The first journal reports "No ERROR, no GAP", every item VERIFIED (one PLAUSIBLE), probability 0.65/0.9, three
"riskiest steps" and six minor remarks. Item by item:

| First reader's point | My finding |
|---|---|
| Risk 1: hand-over from Part II at l. 5551-5570 (every finite place must be covered: ineligible places, large residue degree, set-aside primes, outliers, d applications of §17) | **Confirmed as the only external dependency, resolved at the level of statements.** Places over p > L^A: `thm:large-orders` speaks of all listed places, and the number of places is explicitly arbitrary (l. 4265, 4768). L^eps <= p <= L^A: d applications, one place per prime, both coordinates each, set-aside primes (L^{3 eta}) and outliers (2b_0) counted as exceptional positions. p < L^eps: all places exceptional. Not a gap of this segment; an error inside §§13-17 would land here. |
| Risk 2: elimination with a parameter, constants e^{O(m'^4)}, Lemma `thm:products` | **Resolved (correct).** Re-derived; the determinant construction also passes a numerical test with positive-dimensional components (§3). Constants: every bound used is <= e^{O(m'^4)} h and (19.5) has room m'^12 = o(L^delta). |
| Risk 3: second count of §22.5 and case analysis of §22.6 | **Resolved (correct).** See §2: local freeness, p^{j_p} from the ramification index, the 3/4-1/4 interpolation, and the four-way case analysis are all complete. |
| PLAUSIBLE: heights of Q-factors via Kronecker substitution (l. 5844-5851) | **Resolved.** A divisor g of f in Z[X] has |coefficients| <= |lc(g)| prod(1+|rho|) <= |lc(f)| (2 + H_f)^{deg f}; after T = X, Y = X^{1+D} the degree is <= D(D+2), so the log size grows by a factor polynomial in D. That is all that is used. |
| Minor 1 (crude Bézout bound) | Confirmed, harmless. |
| Minor 3 (rho < a/100 vs a/200) | Confirmed (my R3), harmless. |
| Minor 4 (explicit proportion c_ret/C_0 - o(1)) | **Confirmed**: retained >= c_ret omega n^2, at most O(R^{-0.075}) omega n^2 of them outside E, passing pairs in E <= o(omega n^2) + C_0 omega |E|, then a point q with at least the average number of partners. |
| Minor 6 (100W^2 vs 200W^2) | Confirmed. |
| Table of the 12 places where D(P) enters; "never eps -> 0" | Confirmed line by line (l. 5541, 5583, 6200, 6224, 6237, 6257, 6305, 6662). `thm:heights` holds for D <= c_1 n/sqrt L, c_1 < 1 fixed. |
| Sanders Theorem 1.1, statement from memory | Same statement from my memory (dimension O(log^6 K), size exp(-O(log^6 K log log K))|A+S|, proper, inside (A-A)+(S-S)); **neither of us re-fetched it.** |

What I found that the first journal does not mention (all minor):
1. R2: the definition of "log size" has two readings; l. 5729-5730 needs the "cleared entries <= e^h" one (or one
   more factor G).
2. R1: "first coordinate" at l. 5564.
3. §22.7: m_0 varies with the offset pair; fine because the box allows an integer per point. The base point q
   itself is the point z = 0 of the box.
4. §18-§21 thresholds are astronomically large (e.g. 100 A W^3 < L^{0.0025} at l. 5561,
   10^33 W^24 < L^{0.00005} in (19.5)); the statements are asymptotic, so this is not an objection.
5. Numerical confirmation of the lowest-power-of-s device in (19.1).

Disagreements with the first reader: none on any verdict. I put the probability higher because two independent
complete readings found nothing and the three "riskiest steps" each check out in full.

## 5. Probabilities and consequences

- P(segment correct as written, given the cited upstream statements) = **0.80**.
- P(segment correct or repairable without a new idea) = **0.95**.
- Not confirmed by me: exact text of Sanders' Theorem 1.1 and of Guth-Katz Prop. 2.5 (both from memory; the
  two-set form is asserted in §9.1, outside the segment); the proofs of §§13-17 behind the hand-over.

If the worst case were real:
- **Assertion A** (degree <= 100(log L)^2): **unaffected.** It is proved in §8 and uses nothing from §§18-22.
- **Assertion B / B'** (first box): needs all of §18 (through 21.4), §§19-21 ((21.1), 21.5) and §22. A failure in
  §18.2 (hand-over), in Lemma `thm:products`/`thm:factorizations`, or in §22 breaks the proof of B as written.
  For B' with constants: nothing in the segment uses D sqrt L/n -> 0; `thm:heights` works for D <= c_1 n/sqrt L,
  c_1 < 1, and `thm:rotation-model` yields (c_ret/C_0 - o(1))n points.
- **Assertion C** (improvement of a box): uses from this segment only `thm:rotation-model`, (22.4) and the unit
  count of 18.2. A failure in §§18-21 other than the unit count leaves C intact; a failure in §22.5-22.6 (the
  step forcing dim_E W_0 = 1) would break both B and C, hence the conditional theorem. That step is the one I
  would re-read a third time; I found it complete.
