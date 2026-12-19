# Referee audit P: Part III first half (§§18-22), lines 5471-6731

Source: Price / GPT-6.3 Astra, Hexagon 2612.03581v1, `/tmp/price/src/89-proof.tex` (line numbers = that file).
Written 19 Dec 2026 by a referee sub-session. Verdict tags: **VERIFIED** (I re-derived the step from the text),
**PLAUSIBLE** (believable, not fully checked), **GAP**, **ERROR**. Results of Part II (§§9-17) and the
incidence/additive tools of §2, §5.1 are taken as given; I read the statements that are cited and checked that
they are used inside their hypotheses.

Status: COMPLETE (all five sections read line by line).

## 0. Headline

- **No ERROR found. No GAP found that I could not close myself** in §§18-22. Every displayed inequality I
  recomputed holds, usually with large room. A few passages are terse sketches of standard facts (listed in §7,
  "minor"), none of them load-bearing in a doubtful way.
- The segment is conditional on Part II at exactly one place: §18.2 (l. 5551-5570) uses Prop. `thm:large-orders`
  (§16.1) and Prop. `thm:small-classes` + (17.6) (§17). Everything else in §§19-22 is self-contained modulo
  Guth-Katz (2.1), (2.6), Lemma `thm:incidences` (2.10), Sanders' theorem and Plünnecke-Ruzsa.
- **The hypothesis on D(P) enters at 7 places, always in the form "D <= n/sqrt L", never as eps -> 0**, and each
  time with a margin of a power of L or R (table in §6). The "o" in Prop. `thm:heights` is used only so that the
  hypothesis survives passing to (1-o(1))n points (l. 6224). This confirms B-phase2 §1.1 for my segment.
- **Quantitative form of Prop. `thm:rotation-model` (first conclusion), VERIFIED from the proof:** if the
  retained collection has >= c_ret * omega n^2 segments and the first line of (22.2) holds with constant C_0, the
  box contains >= (c_ret/C_0 - o(1)) n points. So c_ret = 0.9 - o(1) and C_0 = 1 + o(1) give (0.9 - o(1)) n
  points **without using the lower passing bound** (simpler than B-phase2 §1.2, same conclusion).
  Whether §26 delivers C_0 = 1 + o(1) and c_ret = 0.9 - o(1) is outside my segment.
- Probabilities (given Part II statements): segment correct as written 0.65; correct up to repairable gaps 0.9.

---

## 1. §18 `sec:first-doubling` (l. 5471-5589)

### Statement (self-contained)
**Prop. `thm:first-doubling`.** n = |P|, L = log 2n, W = log L. If D(P) <= n/sqrt L and P lies in a
conjugation-stable number field K of degree d <= 100 W^2, then for each fixed 0 < theta < 1/4 there is
V in P, |V| = (1-o(1)) n, with |V - V| <= n exp(L^theta). No hypothesis on disc K or on heights.

Used by: §21.4 (l. 6223) only. Its unit-count (l. 5576-5580) is reused at l. 6082, 6382, 6880, 7212.
(Part IV has its own analogue, §30 `sec:box-differences`.)

### §18.1 Lists of levels (l. 5486-5547). **VERIFIED.**
Claim: for fixed A, at each of <= L^{A+1} coordinates (all places above p <= L^A; all embeddings) there is a list
of L^{O_A(1)} values (orders; unit intervals for log|sigma(z-z')|) such that all but O_A(n^2 L^{-1/4} sqrt W)
segments satisfy all lists at once.
- Tree of balls, retained nodes (population > n L^{-T}), <= L^T leaves, <= L^T branching nodes, <= 2L^T+1 chains;
  recorded levels: leaves, branchings, chain levels whose combined shell has >= n L^{-T'} points. Checked.
- A violating pair has last common node on a chain at a level with light shell, and one endpoint in that shell
  (orientation). Naively such pairs can be ~n^2 (example: points p^{a_i} at a p-adic place), so the comparison
  argument is really needed: this step is not true without few distances.
- Use of (2.6) `eq:incidences-6`: partitions = (coordinate, source chain[, target chain]); parts are sets of
  matches (x, x'), of area <= L^{-T'} (fix the target point; then the source level, hence the light shell, is
  determined); marks per motion O(L^{T+1}) resp. O(L) because target level - source level is determined by the
  multiplier up to O(L) integers (exactly at finite places; within 2L+2 at embeddings since
  d_* <= |sigma(x-y)| <= n d_*). The case "the target shell point is the second target endpoint" is handled by
  the swapped-target comparison (multiplier -u): an injective map of comparisons, so a factor 2. Checked.
- J = L^{A+2T+10}, lambda = L^{-T'}, T' = 100(A+2T+20): J^{3/2} lambda^{1/4} L = L^{-(23.5)(A+2T) - ...} is
  negligible; log 2J = O_A(W).
- **D enters (l. 5541-5544):** rho n^2 oriented witnesses give >= rho^2 n^4 / D >= rho^2 n^3 sqrt L comparisons,
  so rho^2 sqrt L <<_A W. A constant factor in D changes nothing.

### §18.2 Counting displacements (l. 5549-5588). **VERIFIED given §16.1 and §17.**
- p > L^A: `thm:large-orders` with theta -> gamma (needs d <= L^{gamma/10}: true). §15 allows "any finite
  collection of places over p > S^A" (l. 4767), and the proposition controls both orders at **all listed** places
  (eligible or not), so listing all places where some difference has nonzero order is inside the hypotheses.
  <= exp(L^gamma) patterns per squared length, o(n^2) exceptions.
- L^eps <= p <= L^A (eps = gamma/10): §17 with S = L, H = L^{0.005}, one place per prime, <= d applications
  (each handles both coordinates z, tau z at its place, i.e. the places nu and tau nu). f log p <= d A W < sqrt H:
  true. Exceptional positions per application <= L^{gamma/3} + 2 b_0 + L^{3 eta} (eta < eps/4), loss
  d * O(n^2 (L^{-beta} + L^{-3})) = o(n^2).
- p < L^eps: all <= d L^{eps} places are treated as exceptional positions, with the lists of §18.1.
- log(number of patterns over p <= L^A) = O(d L^{gamma/3} * (A+1) W) <= L^gamma. Checked (d <= 100 W^2).
- Archimedean: exp(O_A(d W)) choices of unit intervals.
- **Unit count (l. 5576-5580): VERIFIED.** Same ideal and same unit intervals => v'/v is a unit with all
  conjugates in [1/e, e]; its monic minimal polynomial has degree <= d and coefficients <= (1+e)^d, so there are
  <= d (2(1+e)^d + 1)^d = exp(O(d^2)) such units. Uniform in the field: no regulator or discriminant enters.
  exp(O(d^2)) = exp(O(W^4)) is negligible against exp(L^gamma).
- **D enters (l. 5583):** |M| <= D * exp(2L^gamma + O(dW) + O(d^2)) <= n exp(3 L^gamma) ("summing over lengths").
  Only D <= n exp(L^gamma) would be needed here.
- Common-neighbour step: for x, y in V at least |U|/2 points z give x - z, y - z in M, so
  |V - V| <= 2|M|^2/|U| <= n exp(L^theta) since gamma < theta/4. Checked.

Sanity. Z[i] or Z[omega] disc: |V-V| <= 4n, fine. A disc with a positive proportion moved to an incommensurable
lattice has |P-P| ~ n^2; no contradiction because its cross distances make D >> n/sqrt L. The p-adic example
above shows the role of D in §18.1.

---

## 2. §19 `sec:products` (l. 5591-5784)

### Statements
- "log size <= h" of a list: one positive integer q <= e^h clears all entries to algebraic integers whose
  conjugates are all <= e^h in modulus.
- **(19.1) `eq:products-1` (elimination).** <= m affine unknowns, O((m+1)^4) equations of degree <= 4 with
  coefficients in O_k of log size <= h, polynomial of degree <= 4 in one parameter T. For each unknown y_j there
  is a nonzero F_j(T, Y) over O_k of degree e^{O(m)} and coefficient log size e^{O(m)}(1+h) vanishing at
  (T, y_j) for every isolated complex solution in the fibre over T (F_j(t, .) may vanish identically).
- **(19.2) `eq:products-2`.** Without parameter: a nonempty complex solution set has a point over an extension
  of k of degree <= e^{O(m^2)} with log size d^{O(1)} e^{O(m^2)}(1+h).
- **§19.2 coefficient field (19.3).** K conjugation-stable, d <= 200 W^2; xi < 0.01, eps = xi/10^4, tau = xi/4,
  gamma = tau/10, delta = gamma/4. There is H with L^delta <= log H <= 4 d L^delta and a conjugation-stable
  subfield k of K containing every element of K of log size <= H^2 and generated by elements of log size <= H;
  k has an integral Q-basis of log size O(d^2 (H+1)).
- **§19.3 model.** For a list alpha_1..alpha_m in K (containing 1), 2 <= m <= 3L^eps + 10: k-vector spaces
  E = k^m / (span of relations of log size <= h), F = k^{m^2} / (same for products), at a scale
  h = h_0 G^j where the spans do not change up to G h (h_0 = 100(H + log 2N), N = ceil(e^{2L}),
  G = exp(C m'^10), m' = (d+2)(m+1)); evaluations ev: E -> K, F -> K; symmetric bilinear M: E x E -> F lifting
  multiplication; (19.5): e^{O(m'^4)} h < H^2 < exp(L^gamma).
- **Lemma `thm:products`.** M has no zero divisors over C.
- **§19.4.** P(E) x P(E) -> P(F) has finite fibres of size <= e^{O(m^2)}, also after any embedding of k.

Used by: §20 and §21.2-21.3 only (the basis construction of §19.2 is quoted again at l. 7137).

### Verdicts
- Preamble (l. 5593-5603), inverse bound O(d(1+h)): **VERIFIED.**
- (19.1), l. 5607-5652: **VERIFIED.** This is Macaulay's matrix in degree 3m+1 for m forms of degree 4 and one
  linear form, with Canny's perturbation s z_i^4. Row count binom(4m+1, m): correct. "Otherwise z_0 divides the
  label": correct (degree 3m+1, each z_i-exponent <= 3). Nonvanishing of the determinant: s and Y occur only on
  the diagonal, so the top bidegree has coefficient 1. Generic combinations keep an isolated point isolated;
  curve through (y, s=0) not inside s = 0; divide by the lowest power of s (uniform in T) and let s -> 0. Sizes:
  N = e^{O(m)} rows, each entry a sum of O(m^4) terms of bounded degree. Checked.
- (19.2), l. 5654-5678: **VERIFIED** (the crude Bézout bound exp(O(m^4)) for the degree sum is harmless: it only
  sets the size O((m+1)^4) of the integer hyperplanes, absorbed in the final bound). Root clearing by the norm
  of the leading coefficient, lower bound for |sigma c| by the norm: checked.
- §19.2, l. 5682-5710: **VERIFIED.** Chain of 2 + ceil(log_2 d) fields, a strict inclusion doubles the degree,
  so two consecutive ones agree. Basis: spans of monomials of length <= l stabilise by l <= d-1; index
  <= |det| because disc(basis) = index^2 disc(k) and |disc k| >= 1; Cramer with |det| >= 1.
- §19.3, l. 5714-5748: **VERIFIED.** Pigeonhole on dim (m + m^2 + 1 scales). (19.5): h <= H e^{O(m'^12)} and
  m'^12 << W^24 L^{12 eps} = o(L^delta) since 12 eps = xi/833 < delta = xi/160. H^2 <= exp(8 d L^delta)
  < exp(L^gamma). Well-definedness of M (short relation tensor coordinate vector is a short relation) and
  symmetry (e_j x e_l - e_l x e_j is a relation with coefficients +-1): checked.
- Lemma `thm:products`, l. 5750-5769: **VERIFIED.** The key trick: a complex zero-divisor pair gives one over a
  field k' of degree e^{O(m^2)} with entries of log size e^{O(m'^2)} h; one factor evaluates to 0 in the
  compositum K k'; the trace to K gives a nonzero relation with coefficients in K of log size
  e^{O(m'^2)} h < H^2, hence in k by (19.3), and below G h, hence already zero in E: contradiction with the
  basis. All three inequalities (trace nonzero because the normalised entry gives q [Kk':K]; size < H^2; size
  < G h) hold.
- §19.4, l. 5771-5784: **VERIFIED** (projection of the Segre variety from a centre disjoint from it; a
  positive-dimensional fibre would meet the centre).

---

## 3. §20 `sec:factorizations` (l. 5786-5996)

### Statements
- a, b in E projections of integer vectors with entries <= N; (e, a), (e, b) independent;
  Q(T) = M(Te + a, Te + b). C = set of normalised projective factors over k of [M(e, e)], |C| <= e^{O(m^2)},
  each of log size e^{O(m'^2)} h and ev(C) != 0.
- **Lemma `thm:factorizations`.** For 2 <= B <= N, outside <= e^{O(m'^4)} (1+h)^{O(1)} B^{1/2} integers
  |t| <= B, every factorization M(w, w') = Q(t) with w, w' projections of integer vectors of entries <= N has
  either w or w' projectively in C, or ev(w) = lambda ev(C) ev(v) and M(e, w) = lambda M(C, v) for some C in the
  set, lambda in k^x and v = te + a or te + b.
- **§20.3.** F in Z[T, Y] irreducible over Q, monic of degree l >= 2 in Y, total degree D_1, height H_1: the
  number of integers |t| <= B for which F(t, .) has an integer root is O(B^{1/2} (1 + D_1 + log(2 B H_1))^24).

Used by: §21.3 (l. 6151) only.

### Verdicts
- §20.1, l. 5826-5880: **VERIFIED.** Restriction of scalars to Q: O(m') variables, O(m'^4) equations of degree
  <= 4 (bilinear in unknowns, quadratic in T); all fibre solutions isolated because the complexified system is
  a product over embeddings of k of systems with finite fibres (needs Q^sigma(t) != 0 for every complex t:
  independence is preserved by embeddings). t with F(t, .) identically 0 are zeros of a factor in T alone and
  are discarded. Factors of Y-degree >= 2 are made monic (A_0^{l-1} F_0(T, Y/A_0)) and handled by §20.3; factors
  linear in Y give rational functions; <= e^{O(m'^2)} candidate tuples; tuples failing the system identically
  cost e^{O(m')} values of t each. The count fits (20.2).
  Factor heights via Kronecker substitution (l. 5844-5851): **PLAUSIBLE** (standard Gelfond/Mignotte; I
  checked that the loss is polynomial in the degree in log size, which is all that is used).
- §20.2, l. 5884-5925: **VERIFIED.** Primitive representatives f, g; M(f, g) primitive of degree
  deg f + deg g (no zero divisors, at the leading term and at every complex t); proportional primitive tuples
  differ by k^x. Constant factor => first alternative. Both linear: finiteness of the coefficient system via
  T = 0, 1, 2 and the degree-two wedge; sizes by (19.1); ev(f) ev(g) = (T + ev a)(T + ev b) in K[T] and unique
  factorization; lambda bounded by comparing a coordinate; the product relation has log size
  e^{O(m'^4)} h < G h, hence holds in F. Each inequality checked.
- §20.3, l. 5928-5996: **VERIFIED** line by line (p-adic determinant method). |y| <= exp(R^3);
  0 < |F_Y| <= exp(R^5); R^6 primes in (2 sqrt B, R^10 sqrt B] exist and their product exceeds exp(R^5);
  <= l p residue classes per prime; Hensel parametrisation y = f(t - a) mod p^{M^2}; the M x M determinant is
  divisible by p^{M(M-1)/2}; size bound gives (1/2) log B + O(R^{-2}) < log p per unit of exponent, using
  (k-1)/(kl-1) <= 1/2 for l >= 2; auxiliary curve G of Y-degree < l; resultant with F; total
  2 D_1^2 + R^6 * l R^10 sqrt B * l (k + D_1) <= 2 R^23 sqrt B. Correct.

---

## 4. §21 `sec:heights` (l. 5998-6258)

### Statements
- **Prop. `thm:heights`.** Along a sequence with D(P) = o(n/sqrt L) and P in a conjugation-stable field of
  degree <= 100 W^2: for fixed small rho > 0, after passing to (1-o(1)) n points and a similarity (relabel
  n, L, P), P lies in O_K, K = field generated by all differences divided by one difference (conjugation
  stable, degree not larger), and (21.1):
  kappa = max(1, log(|P-P|/n)) <= L^rho; max over z in P and embeddings of log^+|sigma z| <= exp(L^rho);
  a proper progression B = {sum x_i beta_i : |x_i| <= M_i} in 2(P-P), P in A + 2B, A in P,
  r + |log(|B|/n)| + log(2|A|) <= L^rho.
- **§21.1 (content).** Affine form F_1(x) = A_0 + sum_{j<=r} x_j A_j over O_k, r <= L^eps, coefficient vectors
  (with A_0) of rank >= 2, all conjugates of all coefficients <= exp(exp(L^gamma)); on the box |x_j| <= M_j,
  e^{L^tau} <= M_j <= e^{2L}, outside a fraction exp(-L^{omega_0}/2) (omega_0 = tau/8) the vector is nonzero and
  its content takes <= exp(L^{2 tau}) values; hence lambda in F_1(x) = lambda F_2(y) takes
  <= exp(O(L^{2 tau})) values.
- **§21.2-21.3 (height assertion).** If P in K, D(P) <= n/sqrt L, d <= 200 W^2 and P is covered as in (21.3)
  (rank and log|A| <= L^eps, volume <= n e^{L^eps}), then a similarity over K puts (1-o(1)) n points in O_K with
  all conjugates <= exp(exp(L^xi)).
- **§21.5.** With R = L^a, rho < a/100: the ratios beta_i/beta_1 over indices with M_i >= e^{R^0.4} generate K.

Used by: (21.1) in §23 (l. 6926) and §26 (l. 7119); §21.5 at l. 7131, 7197; the method of §21.1 again at
l. 7169-7174.

### Verdicts
- §21.1, l. 6020-6084: **VERIFIED.** Rank-one case: hits divide a fixed nonzero minor of (A_0, A_i)
  (O(d exp(L^gamma)) rational primes, <= d ideals each, each costing 1/Z + e^{-L^tau}, Z = exp(L^{tau/2})).
  Rank-two case: the minor of (F_1(x), A_i) does not depend on x_i and vanishes on a fraction <= e^{-L^tau};
  A_i is nonzero mod p off the first list. Small primes: l = L^{tau/8} primes <= Z have log-product
  L^{5 tau/8} = o(L^tau), so residues mod q are within a factor 2 of uniform, and >= l hit primes cost
  2 (O(d log L))^l / l!. Recording supports and orders costs L^{5 tau/8}(1 + o(1)) + d L^{tau/8 + gamma}
  < L^{2 tau} in log. Scalars: ideal from the two contents, unit intervals, exp(O(d^2)) units.
- §21.2, l. 6086-6130: **VERIFIED.** log M_1 >= L^{0.9}; m = 2r + 4 <= 3 L^eps + 10; "rank one => all long
  beta_j and the residual offset have log size (m')^{O(1)}(h + L) < exp(L^gamma)" by evaluation, also via the
  conjugate form. So on a bad segment both forms have rank >= 2.
- §21.3, l. 6132-6217: **VERIFIED.** Line exclusions (fraction e^{-L^tau} per line, 1 + e^{O(m^2)} lines);
  the product relation has integer coefficients <= N^2 (m+1)^2 < e^{h_0}, so holds in F;
  Lemma `thm:factorizations` with B = 2 M_1: exceptional fraction e^{O(m'^4)} (1+h)^{O(1)} B^{-1/2}
  <= exp(-L^{0.9}/2 + O(d L^delta)); for surviving bad pairs (21.5) w = lambda ev(C) v_0; contents by §21.1 on
  the forms M(e, w-hat) and M(C, v_0-hat) (injectivity of M(e, .), M(C, .) keeps rank >= 2; sizes
  e^{O(m'^4)} h < exp(L^gamma)); number of (s, t, conjugation, C) is exp(O(L^eps + m^2)) = exp(o(L^{omega_0}));
  list of multipliers of size exp(O(L^{2 tau})) (r L^tau <= L^{tau + eps}).
  Comparison count: motions with multiplier in the list and k_g < n exp(-L^{3 tau}) give o(n^3); all richer
  motions, both orientations, give O(n^3 L^{3 tau}) by (2.1).
  **D enters (l. 6200-6202):** B_0^2 << D n^3 (1 + L^{3 tau}) <= n^4 L^{3 tau - 1/2}; 3 tau < 0.0075.
  Final clearing: log of the product of clearing integers <= (r + exp(O(L^{tau+eps}))) exp(L^gamma)
  <= exp(L^xi). Checked.
- §21.4, l. 6219-6243: **VERIFIED.** theta < eps/100 gives kappa <= L^{eps/50}; (5.3) `eq:addition-3` gives rank
  and log sizes O(kappa^6 log(2 + kappa)) <= L^eps; doubling the widths costs r log 2. Normalisation by
  |N(alpha)|/alpha keeps integrality; field from (2.10) (needs D <= n/sqrt L for the current set).
  **D enters (l. 6224):** persistence of the distance hypothesis on the subset: this is the only use of "o";
  D <= c_1 n/sqrt L with c_1 < 1 fixed serves equally (and since every other use has a power of L to spare, even
  c_1 = 1 would do after restating the intermediate results with a constant 2).
- §21.5, l. 6245-6258: **VERIFIED.** <= exp(O(L^{rho + 0.4 a})) cosets of beta_1 K_1, far fewer than
  exp(L^{0.2}/2); pigeonhole on a rich motion gives a multiplier in K_1; (2.10) with rich motions. (§26 takes
  rho < a/10^9, more than enough.)

Sanity. For a model set of Q(zeta_12) or a lattice disc all generators have bounded height: no bad segments.
A translate of half the set by an offset s of huge height is the typical "bad residual offset"; the argument
says the cross segments then carry few repeated lengths, in agreement with a direct count.

---

## 5. §22 `sec:rotation-model` (l. 6260-6729)

### Statement (self-contained)
K in C conjugation-stable (tau), degree d = R^{o(1)}, R -> infinity, R <= L^{0.01}. Rotation: u in K, u tau(u) = 1;
h(u) = log N den(u) + sum_sigma log^+|sigma u|. P in K, |P| = n, **D(P) <= n/sqrt L**, U = P - P,
kappa = max(1, log(|U|/n)).
(22.1) B = {sum beta_i x_i : |x_i| <= M_i} proper, in 2U; P in A + 2B; kappa <= R^{0.005};
r + |log(|B|/n)| + log(2|A|) <= R^{0.01}.
(22.2) passing pairs, parameter omega, omega sqrt L >= R^{0.4}: for X, Y of masses a, b the number of passing
pairs in X x Y is <= omega n^2 times C_0 ab (min >= e^{-R^0.32}); R^{C_0} ab (min >= e^{-R^30});
R^{C_0} (ab)^{0.95} (always).
A retained collection of >> omega n^2 nonzero passing segments with **<= D(P) R^{0.04} colours** refining length;
outside O(omega n^3 R^{0.21}) comparisons, same-colour comparisons have ratio u with h(u) <= R^2 and orders at
all primes above p <= R^J, J = (d+2)^10 ceil(log R), in one joint list of size e^{R^0.1} (22.3).
**Conclusion.** A similarity puts >> n points in a box of parameter R^20 in a conjugation-stable subfield E of K
(n in the volume bound). If moreover passing pairs are >= c_0 ab omega n^2 on the first range and at most
O(omega n^2 R^{-0.04}) passing pairs are not retained, all but O(n R^{-0.03}) points.

Used by: §26 (l. 7298, 7462), proof of Assertion B, R = L^{delta/100}; §33 (l. 8422, 8588, 8760), proof of
Assertion C, R = (2T)^{1/10000}. (22.4) is reused at l. 7256, 8614; the covolume formula at l. 6818, 7507, 8480.

### Verdicts
- (22.4), l. 6354-6378: **VERIFIED.** |V cap (uV + t)| <= m exp(Cb - c min(log N, h(u))/d).
  Triangle through the overlap: |V - uV| <= m e^{2b}/eta; V cup uV has difference-doubling <= 4 e^{2b}/eta;
  2A' + uA' in X_0 + A' with |X_0| <= Q = (e^b/eta)^{O(1)} (seven summands); induction
  S_{j+1} = 2A' + u S_j in u Y_j + X_0 + A'. Lower bound T^j: either the leading coefficient of the primitive
  minimal polynomial is >= e^{h/(2d)} (it clears u, so N den(u) <= a_0^d) and equals the constant coefficient up
  to sign (u^{-1} = tau u is a conjugate), then Gauss; or some |sigma u| >= e^{h/(2d)} and the top term
  dominates since T - 1 <= |sigma u| - 1. Hence T <= Q.
- Counts of rotations (l. 6380-6384): **VERIFIED** (exp(O(d^2 (q+1))) of height <= q; exp(O(d^2 + d log(2+q)))
  per ideal, using |sigma u|^{-1} = |sigma tau u|).
- Omissions (l. 6386-6393): **VERIFIED.** h(u) <= R^2, k_g < n e^{-R^4}: third line of (22.2) with X = Y = domain
  gives R^{C_0} omega n^2 (k_g/n)^{1.9}; total omega n^3 exp(-0.9 R^4 + O(d^2 R^2)). h(u) <= R^{0.2}: omit
  k_g < n e^{-R^0.21} (needs d^2 R^{0.2} = o(R^{0.21}), i.e. d = R^{o(1)}), then first line and (2.1):
  O(omega n^3 R^{0.21}).
- §22.3 (l. 6400-6479): **VERIFIED.** Basis of E from <= d significant rotations, log index and
  (1/2) log|disc E| = O((d+2)^5 (R^2+1)); rounding error e^{R^3}; Ruzsa distance O(d^2 R^4) along monomials;
  |sum_j v_j B| <= n e^{O((d+2)^4 R^4)}; <= n e^{R^7} evaluations of O_E-points of the box inflated by e^{R^6};
  choice of H (<= r+1 trials, (r+1) 2R^3 <= R^5); (22.5) |Lambda cap K| <= n e^{R^7}: integral lift with bounds
  (1 + r H e^{R^3}) M_i, two such lifts with equal evaluation differ by an element of N_{H e^{2R^3}} = N_H.
  Consequences 1 and 2 of the short cutoff (denominator <= e^{R^10}; D_0 (Lambda cap W_0) in Lambda_0, using
  full relations so that long coordinates stay integral): checked.
- §22.4 (l. 6481-6511): **VERIFIED.** alpha c = s, alpha c' = t by direct substitution (uses u_1, u_2 in E, true
  for middle rotations, and E-linearity of alpha); m_0 <= e^{R^3}; the relation c' + y - u(c + x), cleared by
  m_0 N den(u), has entries <= e^{3R^3} M_i <= H M_i, so (22.7) holds in W_*.
- §22.5, nonzero projection (l. 6524-6571): **VERIFIED.** m_1 <= |Z| <= |Z - Z| <= O(1)^r m_1 (disjointness of
  the T translates uses the short relations: entries <= 34 M_i <= H M_i); for fixed z != 0, u the differences
  lie in Z cap u^{-1} Z; den_E(u) divides a nonzero integral coordinate of the cleared z, of conjugates
  <= e^{R^11}, so it is supported on <= R^12 rational primes; small primes from the joint list; (22.10):
  product over <= R^12 primes p > R^J of (1 - p^{-c_1/(8d)})^{-d} = 1 + o(1) because
  p^{-c_1/(8d)} < exp(-c_1 (d+2)^9 (log R)^2 / 8); (u) = tau(b)/b; total
  |B| exp(O(R^{0.01}) + R^{0.1} + O(d^2 + d log R) - c_1 R^{0.2}/(2d)).
- §22.5, two long directions (l. 6573-6621): **VERIFIED.** Lambda_0 localised at p is free of rank
  dim_E W_0 >= 2 with a basis among the long generators (Nakayama); in that basis the first two coordinates of
  m_0 D_0 [c + x] each involve exactly one of the two selected integer variables with unit coefficient
  (p not dividing m_0 D_0), so each is fixed mod p^v cap Z = p^{j_p} Z for the maximising prime ideal; the
  condition depends only on residues mod p^{j_p}, density <= p^{-2 j_p}; CRT with q <= e^{R^2} << M_i;
  interpolation (22.11)^{3/4} (22.4)^{1/4}; primes dividing m_0 D_0 (<= R^11 of them) by (22.10); other primes:
  prod_p (1 + sum_j (1 + dj)^d p^{-3j/2}) = O(1) since (1+d)^d <= p^{1/8} for p > R^J.
  So "the span of the long generators has dimension one" is forced exactly as the introduction says.
- §22.6 (l. 6623-6689): **VERIFIED.**
  - Passing comparisons in exceptional products: parts < n e^{-R^30} by the third line
    ((ab)^{0.95} <= e^{-0.4 R^30} (k_g/n)^{1.5}); larger parts by the second line and
    (number of (g, p, q)) <= n^2 * #(u, v) <= n^3 e^{-R^0.18}.
  - Case analysis behind "all same-colour comparisons outside E were counted" (l. 6659-6662): a same-colour
    comparison with source (p, q) not in E is (a) an exception to (22.3); or (b) has k_g < n e^{-R^4}; or (c)
    h(u) <= R^{0.2}; or (d) u is middle and satisfies (22.3), and then its product is one-rotation, or z != 0, or
    dim W_0 >= 2 (otherwise (p, q) in E by (22.12)). All four are counted; total O(omega n^3 R^{0.21}).
  - **D enters (l. 6662-6668):** M^2 << D R^{0.04} * omega n^3 R^{0.21}, so (M/(omega n^2))^2
    << R^{0.25}/(omega sqrt L) <= R^{-0.15}. A constant factor in D, or even R^{0.1}, is absorbed.
  - |E| >> n^2 (l. 6672-6682): E is a union of products of parts; products with a small side carry
    o(omega n^2) passing pairs; on the rest the first line gives passing <= C_0 omega |X||Y|. Hence
    **|E| >= (c_ret - o(1)) n^2 / C_0**, where c_ret omega n^2 is the size of the retained collection.
  - Stronger conclusion (l. 6684-6689): mass(P_s) = O(R^{-0.04}) from the lower bound on P_s x P; large products
    outside E have area O(R^{-0.04}). Checked. With "x omega n^2 passing pairs not retained" in place of
    O(omega n^2 R^{-0.04}) the same lines give area(E^c) <= (x + o(1))/c_0 (B-phase2 §1.2 is right).
- §22.7 (l. 6691-6728): **VERIFIED.** Lambda cap W_0 = a w_*, a a fractional ideal containing 1; C contains the
  product of intervals/discs of radii T_sigma/d (convexity, <= d factors); pigeonhole on translates of R/2 gives
  |a cap R| >= vol(R/2)/covol, covol = 2^{-r_2} sqrt|disc E| N a; with (22.5):
  prod T_sigma <= n exp(R^7 + O(d log 2d)) sqrt|disc E| N a. For (p, q) in E: z = (p - q)/gamma in E,
  m_0 z in a with m_0 <= e^{R^3}, |sigma z| <= e^{2R^3} T_sigma. Box parameter: log|disc E| = O((d+2)^5 R^2),
  prod R_sigma <= n exp(2dR^3 + R^7 + ...) N a, all <= R^20. A point q with at least the average number of
  partners gives |E|/n points.

Sanity against examples.
- Z[i] disc (D ~ 0.973 n/sqrt L): with omega = 1 hypothesis (22.3) **fails** (comparisons with rotation of
  denominator norm m number ~ n^3 r_2(m)/m; those with log m > R^2 are ~ n^3 (L - R^2) >> n^3 R^{0.21}).
  This is as intended: the callers sieve so that omega ~ R^{0.4+}/sqrt L, and omega sqrt L >= R^{0.4} is exactly
  what makes omega^2 n^3 sqrt L >> omega n^3 R^{0.21}. With E = Q(i): relation i beta_1 - beta_2 = 0 is short,
  dim_E W_* = 1, a = an ideal of Z[i], one radius ~ sqrt n: a box of bounded parameter. Consistent.
- Z[omega] disc: same with E = Q(omega).
- Model set of Q(zeta_12) (rank 4, all generators long): significant rotations a/a-bar generate
  E = Q(zeta_12); the four generators are O_E-dependent by short relations, dim_E W_0 = 1; radii at the physical
  and the internal place with product ~ n sqrt|disc| N a. Consistent (whether its D is below n/sqrt L is
  another matter; the proposition is not contradicted).
- Lattice disc with a positive proportion moved to an incommensurable lattice: kappa ~ log n violates (22.1),
  and D >> n/sqrt L; the proposition does not apply. If the second lattice is (1/m) Z[i]: it is a box with
  m_z <= m, as the definition allows.
- Uniformity in d: §18 needs d <= L^{gamma/10} and exp(O(d^2)) << exp(L^gamma); §19 needs m'^12 = o(L^delta);
  §22 needs d^2 = o(R^{0.01}), (d+2)^5 R^2 << R^20, c_1 R^{0.2}/(8d) >> R^{0.1}. All hold for d <= 200 W^2,
  R = L^a, and for d <= (log T)^3, R = (2T)^{1/10000} once T is (astronomically) large.

---

## 6. Every place where the hypothesis on D(P) enters (lines 5471-6731)

| line | where | what is used | needs eps -> 0? |
|---|---|---|---|
| 5474 | `thm:first-doubling`, statement | D <= n/sqrt L | no |
| 5541-5544 | §18.1 | Cauchy-Schwarz on lengths: rho^2 n^4/D >= rho^2 n^3 sqrt L | no; constant irrelevant (rho << L^{-1/4} sqrt W) |
| 5551-5563 | §18.2 | hypotheses of §16.1 and §17 (S = L, H = L^{0.005}; rectangle count of §11.1 by Cauchy-Schwarz) | no (inside Part II; margin L^{0.06}) |
| 5583 | §18.2 | number of lengths <= D <= n in \|M\| <= D exp(...) | no; D <= n exp(L^gamma) would do |
| 6001 | `thm:heights`, statement | "D = o(n/sqrt L)" | only for persistence |
| 6089 | §21.2 | D <= n/sqrt L | no |
| 6200-6202 | §21.3 | B_0^2 << D n^3 (1 + L^{3 tau}) = o(n^4) | no; margin L^{1/2 - 3 tau} |
| 6224 | §21.4 | "After passing to its subset the distance assumption still holds" | persistence: fixed c_1 < 1 suffices |
| 6237, 6257 | §21.4, §21.5 | Lemma `thm:incidences` (2.10) (its hypothesis D <= n/sqrt L) | no |
| 6278 | §22.1 | D <= n/sqrt L | no |
| 6305 | §22.1 | number of colours <= D(P) R^{0.04} | no |
| 6662-6668 | §22.6 | M^2 << D R^{0.04} omega n^3 R^{0.21}, with omega sqrt L >= R^{0.4} | no; margin R^{0.15} |

Nothing in the segment uses eps = D sqrt L / n being small. Guth-Katz (2.1) is used at l. 5540 (via (2.6)),
6199, 6392 with no reference to D.

Consequence for the campaign: within §§18-22, **B'[c_1, c_0] needs no new mathematics**: `thm:heights` holds
verbatim for D <= c_1 n/sqrt L, c_1 < 1 fixed, and `thm:rotation-model` is already stated for D <= n/sqrt L
with fixed constants. The proportion c_0 is c_ret/C_0 - o(1) by §22.6 (see above); c_ret and C_0 come from §26.

---

## 7. Minor remarks (none affects correctness)

1. l. 5659-5661: the Bézout bound exp(O((m+1)^4)) is far from sharp (4^m is true) but only feeds the size of the
   cutting hyperplanes.
2. l. 5844-5851: bound for the heights of the Q-factors of F(T, Y) is a two-line sketch of a standard estimate.
3. l. 6247: "rho < a/100" suffices for §21.5 but not for (22.1) (kappa <= L^rho <= R^{0.005} needs rho <= a/200);
   harmless because §26 takes rho < a/10^9 (l. 7117).
4. l. 6317-6319: "the constants in the proportion depend only on those in the counting hypotheses": the proof
   gives the explicit value c_ret/C_0 - o(1).
5. `thm:rotation-model` and §19 are asymptotic statements ("R -> infinity", "L -> infinity"); thresholds are
   effective in principle but astronomically large (e.g. d^2 = o(R^{0.01}) with R = (2T)^{10^-4}).
6. The statement of `thm:heights` says "fields as in Assertion A" (degree <= 100 W^2) while §19 allows
   200 W^2: this is the slack for the relabelling of n. Fine.

## 8. External citations in the segment

- Sanders, "On the Bogolyubov-Ruzsa lemma", Anal. PDE 5 (2012) 627-655 (cited at l. 1823 for (5.3), used at
  l. 6227, 6242): exists (OpenAlex W2044472296, doi 10.2140/apde.2012.5.627). Theorem 1.1 there: if
  |A + S| <= K min(|A|, |S|) then (A - A) + (S - S) contains a proper symmetric coset progression of dimension
  O(log^6 K) and size >= exp(-O(log^6 K log log K)) |A + S|. With A = U, S = -U this is exactly (5.3):
  rank << kappa^6, log-size loss << kappa^6 log(2 + kappa), properness included. (Statement quoted from
  memory of the paper, not re-fetched; the manuscript's exponents match it.)
- Dèbes and Walkowiak, "Bounds for Hilbert's irreducibility theorem", Pure Appl. Math. Q. 4 (2008) 1059-1083
  (l. 5931): exists (doi 10.4310/pamq.2008.v4.n4.a4). I fetched the PDF: inequality (4) on p. 1063 is
  Walkowiak's bound N_T(F, B) <= C_1 B^{1/2} log^5 B with C_1 polynomial in deg F and log H_F
  (exponents 45 and 19). The manuscript cites it only as "a related bound" and proves its own version in
  §20.3, which I verified. Citation accurate.
- Guth-Katz Prop. 2.5 and Elekes-Sharir are cited in §2 (not my segment), used here through (2.1), (2.6).

## 9. Overall

- P(segment correct as written, given the Part II statements it cites) ~ 0.65.
- P(correct up to repairable gaps) ~ 0.9.
- Three riskiest steps (where an error would most plausibly hide, although I found none):
  1. l. 5551-5570 (§18.2): the hand-over from Part II. The lists of §16.1 and §17 must really control the
     orders of a displacement at **every** finite place (ineligible places, places of large residue degree,
     set-aside primes, outliers, the d-fold application of §17 with different normalisations). I checked this
     against the statements only; an error in Part II lands here.
  2. l. 5607-5678 with l. 5826-5925 (elimination with a parameter, then "all actual factorizations specialise
     rational-function solutions"): long chain in which every constant must stay e^{O(m'^4)} so that (19.5)
     applies; and Lemma `thm:products` (l. 5750-5769), on which all of §§20-21 rests.
  3. l. 6573-6621 and l. 6659-6668 (§22.5 second count and §22.6): the congruence count that forces
     dim_E W_0 = 1, and the case analysis that converts it, through the colours and D(P), into
     |E| >> n^2.
