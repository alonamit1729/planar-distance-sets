# Reading log: the proof of Price's Assertion B

Source read: Liam Price, *A proof of the planar Erdős distinct distances conjecture*,
Hexagon 2612.03581v1 (113 pages), TeX source `89-proof.tex` from
https://hexagonmath.org/src/2612.03581v1. Line numbers are lines of that file; equation and
section numbers are those of the PDF. Reader: Claude (Fable 5.2), one session, from
30 December 2026, no helpers. The earlier notes `../journal/P-audit-*.md` and
`P2-audit-*.md` (two readings of each section, made on 19 December in four segments by
separate sessions) were opened only after the whole reading and its first write-up were
complete. The comparison with them is the last section of this log.

Verdict words, per step:

- **re-derived**: every inequality recomputed here, with the constants;
- **followed**: read and understood, the computation not redone in full;
- **gap**: a step whose proof is not on the page and that I could not complete;
- **error**: a statement that is false as written (with the repair, if I have one).

"D enters" marks every use of the hypothesis on the number of distances, with the form in
which it is used. `C*` is the constant in `D(P) <= C* n / sqrt(L)`.

## Section 2 (Part I, used by B): counts of comparisons

Used by B: (2.1), (2.2) through its proof, (2.6) to (2.9), Lemma 2.1, (2.11).

- (2.1), lines 496 to 503. Quoted: Guth and Katz, Proposition 2.5 (number of direct motions
  with `k_g >= k` is `O(n^3/k^2)`, `2 <= k <= n`). The two sums follow by dyadic summation:
  re-derived. `Q(P) = sum_g k_g (k_g - 1) << n^3 L`.
- (2.2), lines 505 to 533: re-derived. Translations cost `n^3/K_0`; lines of the
  Elekes–Sharir parametrisation with a fixed source are pairwise skew, so a plane holds at
  most `n`; weighted dyadic sum of (2.11) gives `L alpha^{3/2} + K_0^{-1/4} + 1/K_0`; counts
  below `C K_0^{1/4}` cost `n^3 K_0^{-3/4}`.
- (2.3), lines 535 to 546: re-derived (`1 + H` dyadic levels, triangle inequality in
  `l^2(g)`).
- Section 2.2, lines 550 to 561: re-derived. `sum Pi_0^2 = D/m^2`; a set of `N` comparisons
  has probability at most `2 sqrt(C* N / (n^3 sqrt L))`. **D enters** (Cauchy–Schwarz).
  (2.4) and (2.5) are not used by B.
- (2.6), (2.7), lines 605 to 628: re-derived, all four terms of (2.7) and the three ranges
  of the sum.
- (2.8), lines 630 to 641: re-derived.
- (2.9), lines 645 to 682: re-derived. Points checked: `sum over related pairs of
  sqrt(alpha_i beta_j) <= b`; plane bound `n min(alpha_i, beta_j)`;
  `h <= n sqrt(beta_j / K_0)`; the middle term is at most `sqrt(alpha_i) beta_j`; the sum
  over cells costs `sqrt R <= K_0^{0.05}`.
- Lemma 2.1, lines 686 to 731: re-derived. An affine `E`-line holds at most `2 D(P)` points
  (three equidistant points give a nonsingular 2 by 2 system over `E`); `O(n^2/j^3 + n/j)`
  lines with `j` points (complex Szemerédi–Trotter after a generic projection); with
  `J = L^{0.1}` the comparisons with multiplier in a proper field cost
  `n^3 L^{0.1} + O(n^3 L^{0.2})` against `n^4 / (4 D)`. **D enters** twice: the cap `2D` on
  a line and Cauchy–Schwarz. Both survive any fixed `C*` (indeed `D <= n L^{-0.21}` is
  enough).
- (2.11), lines 735 to 794: re-derived, including the choice of one direction `v` for all
  points, the Hessian argument for three coplanar lines, and the count of lost incidences.
  Quoted: Szemerédi–Trotter in the plane, Guth's partitioning theorem for varieties.

## Section 5 (Part I, used by B): additive tools and grid labels

- (5.1), (5.2), lines 1775 to 1804: standard (Ruzsa triangle and covering, Petridis's proof
  of Plünnecke–Ruzsa); re-derived.
- (5.3), lines 1806 to 1823: followed. Quoted: Sanders, Theorem 1.1 (Bogolyubov–Ruzsa),
  with dimension `O(log^6 K)` and size loss `exp(-O(log^6 K log log K))`; compared with
  the source, see "Quoted outside theorems" below. The cover `U ⊆ A + 2B` and the
  bounds on `|B|`, `|A|` then follow from (5.1), (5.2): re-derived.
- (5.4), (5.5) and the singleton bounds, lines 1827 to 1858: re-derived.
- (5.6), lines 1862 to 1912: re-derived. The count of possible sums `b T^{3/2} / m`, the
  mass `O(b L T^{-13/2})` of the bad label pairs, and the final sum
  `B n^3 L b^{3/2} L^{1/2} T^{-11/4} <= n^3` all check.
- (5.7), lines 1914 to 1932: re-derived (`|X - X| <= 16 T^{26} |X|`).
- Lines 1934 to 1944, the premise of the extraction: re-derived. **D enters**:
  `V^2 / D <= N + O(n^3)`, so `epsilon << a_0 + sqrt(C* (1 + N/n^3) / sqrt L)`.
- Section 5.4, lines 1948 to 1974: re-derived.

## Section 6 (Part I, used by B in Section 10.2): one affine coordinate

Lemma 6.1 (lines 1990 to 2001) with its proof, lines 2003 to 2180: re-derived step by step.

- 6.1: the ultrametric tree, `O(L^{10})` leaves and branching nodes, light shell levels;
  (2.6) with `J = L^{25}`, `lambda = L^{-10000}` gives `O(n^3 W)`. **D enters**: the
  oriented segments number `sqrt(D n^3 W) = O(n^2 L^{-1/4} sqrt W)`.
- 6.2: mass comparison at one level; the level `J`; (6.3); (6.4) by separated
  representatives; (6.5) from the long progression in `2X - 2X`; children hold `e^{-cm}` of
  a parent. **D enters** through the extraction of (5.7) with `N = O(n^3 L^{0.15})`.
- 6.3: (2.9) with `lambda = O(e^{-cm})`, `m = C_1 H`.
- 6.4: the claim on `w`, the annulus claim (**D enters**: `epsilon^4 n^3 sqrt L = n^3
  L^{0.22}` against `O(n^3 L^{0.15})`), the disk bound (**D enters**: `n^4/D` against
  `e^{5H} n^3 e^{-100H} + O(n^3 L^{0.15})`).

All uses of D in Section 6 compare `n^4 / D` with a loss `n^3 L^{0.15 + o(1)}`, or
`sqrt(D n^3 L^{0.15})` with `n^2 L^{-0.15}`. They hold for every fixed `C*`.

## Section 9: two motions of opposite orientations

No hypothesis on D anywhere in the section.

- 9.1, lines 2986 to 3018: re-derived (the agreement equation, the bilinear duality
  `Re(ad - bc)`, dual match lines, the common sources lie on the line of `xy`). The
  rich-motion bound for reversing motions comes from `P` and its mirror image, a set of
  `2n` points.
- Lemma 9.1, lines 3022 to 3065: re-derived. Removal steps cost `(M / (bR)) * O(bM) <= R^3`;
  pairs removed together in a regulus are charged to `sum k_pi`; for large `b`, (2.11) with
  plane bound `bR` gives `O(R^3 / b^2)` points; for bounded `b`, Guth–Katz Theorem 2.10
  after padding (a padded line is the last line of any regulus that holds it, so no regulus
  gains more than 6 lines). Quoted: Guth–Katz Theorem 2.10.
- (9.2), lines 3069 to 3134: re-derived. `O(Q^3)` bounded cells by the perturbed critical
  point count; boundary incidences with `m_g > m_l` cost `O(n^3)`; coplanar boundary lines
  have their sources on the line of `xy`, cost `O(B n^3)`; in a cell the dual lines through
  `h` come from points within `C_0/(2Q)` of that line, so Lemma 9.1 applies with
  `R = C_1 n / Q` over the dyadic ranges up to `V`.
- (9.3) to (9.5), lines 3138 to 3179: re-derived (kernel `1/(pi d) + O(b^2/d^3)`).
- Proposition 9.2, lines 3183 to 3231: re-derived. Parameter checks: `1/S <= r <= a`,
  `V/(2mr) >= 1/a`, `C_0/Q <= epsilon`, `2 <= Q <= n/2`, `V <= n/Q`; the exceptional pairs
  cost `n^3 L F^{-200} + n^3 L F^{-19} <= n^3`.

## Sections 8.5 and 8.6, as used by Section 10.1 (lines 2805 to 2917)

Only the two-dimensional case with the parameter `w` of Section 10.1 is needed for
Assertion B. Verdict: re-derived.

- (8.6), the covering `sum_{j <= q} D^j (2C) subset F_q + C`, `|F_q| <= exp(O((q+1)h))`:
  induction `S_{q+1} = 2C + D S_q subset D F_q + (2C + DC)` and one cover of `2C + DC` by
  `e^{O(h)}` translates of `C`.
- (8.7): the upper bound is `8 |xi|` because `N_i beta_i` lies in `2(X - X)`, a subset of
  the disk of radius 8. The lower bound by freezing the offset and the short indices:
  `exp(O(w^{700} (1 + w^{2200})))` intervals of length `O(k e^{-w^{5100}})`, against the
  projection hypothesis. This also shows that long indices exist.
- 8.6, the Fourier step: properness of the progression makes the characteristic function a
  product of normalized Dirichlet kernels. With `m_j = m(xi D^j)`: `m_0 >= 10`,
  `m_j < 10` for `j >= q`; at the last `j` with `m_j >= 10`, Cayley–Hamilton for `D^{-1}`
  gives `m_j <= 10 d 2^d e^{d w^{2010}} <= e^{w^{2100}}`; a long index then has
  `|xi D^j beta_i| < 1/4` and `N_i |xi D^j beta_i| >= 10`, so the kernel is at most
  `1/40`. Density bound `exp(O(d w^{5200}))` in three frequency ranges; support bound
  `delta^d |X| exp(O((q+1)(h + k log 2p)))` with `(2p+1)^k` translates per level.
- Arithmetic of (8.8) in Section 10.1: `k log(2p) = O(w^{701})` because
  `log T <= W <= w`; error `O(w^{5200} + (1 + T/w^{2000}) w^{710}) = o(T w^{-700})` from
  `T >= w^{6000}`.

## Section 10: spatial spread to the scale n^{-1/2} (lines 3233 to 3778)

Verdict: re-derived, every step. One cosmetic constant (below). No error, no gap.

- 10.1, (10.2): the reduction to 8.5 and 8.6 when `Y` differs from `X`. Checked: the
  intersections have area `>= delta^2 |X| e^{-O(h)}` (disjoint disks of radius `delta/4`
  at the matched images), so `|Y| >= |X| e^{-O(h)}` and Plünnecke applies to `Y`; the
  covers of `U_i C_X` by `C_Y` and back (middle set the intersection); `D_0 C_X` is inside
  `U_1 C_X - U_2 C_X`, hence covered by `e^{O(h)}` translates of `U_1 C_X`. `D_0` is a
  similarity for two isometries of the same orientation (direct or reversing), so both
  norm bounds pass to `D = U_1^{-1} D_0`.
- 10.2, initial scales: Lemma 6.1 with `Z(x) = x` (**D enters** through Lemma 6.1). The
  multiplier is unchanged by the similarity. Grid at `delta = e^{-T}`,
  `W^{6000} <= T <= L^{0.08}`: hypotheses of 5.3 and 5.4 hold (`b = O(1)`, `log R = O(T)`,
  `T_grid = L^{1000}`). Extraction (5.7): `epsilon << sqrt(L^{0.15} / sqrt L) = L^{-0.175}`
  (**D enters**), better than the stated loss `O(n L^{-0.15})`. `>> n^3 sqrt L`
  comparisons remain (**D enters**). The rotation with `|sin theta| >= e^{-2CW^3}`: from
  `|u - 1|, |u + 1| > e^{-CW^3}` one gets `|sin theta| > e^{-2CW^3} / 2`; the factor 2 is
  harmless (cosmetic). Strips: parallelograms of diameter
  `<= 6 e^{-W^{5000} + 2CW^3}`, inside disks of radius `e^{-2CW^{4500}}`; population
  `>= n e^{-6h}` against `n e^{2W^{4000} - W^{4500}}`. Two motions in one arc with gap in
  `[e^{-CH_0}, e^{-H_0}]`. (10.2) with `w = W`, `Y = X` gives cells of mass
  `<= L^{O(1)} e^{-2T + T W^{-700}}`, so disks of radius `e^{-T}` hold `<= n e^{-1.95 T}`.
  (10.3) for `e^{-L^{0.08}} <= r <= 1`. Loss `O(n L^{-0.06})` in all.
- 10.3, (10.5) `sum M_xi^2 <~ n^4 / R`: `I_s(nu) <~ 1` for `s = 1.34` (ball bound
  `u^{1.35}` at all scales for the smoothed measure, with the factor `W^5` from
  `|P| >= n/W^5`); Wolff's circular means with exponent `s/2 - 0.001`; Riesz energy;
  `sup_v A(v) v^{2-s} < infinity` needs `3s/2 > 2`, that is `s > 4/3`; Plancherel in the
  translation. The bump gives the inner integral `>> M_xi R^2 / n^2`.
  Quoted: Wolff 1999 in the form of Yu, Theorem 3.1 (`beta(alpha) = alpha/2` for
  `1 <= alpha <= 2` in the plane, with an epsilon loss); compared with the source, see
  "Quoted outside theorems" below.
- 10.4, intermediate multiplicities `R <= k_g <= n / R^{0.48}` cost `O(n^3)`: the lower
  bound `M_xi >> n^2 L^{-20} min(k_g / N^2, 1/N)` in both cases; the five terms come from
  the point-line bound with plane cap `n`; they are `R^{-0.04}`, `R^{-0.053}`, `1/R`,
  `R^{-0.06}`, `R^{-0.48}` up to `F^{O(1)}`.
- 10.5: rich lines lose `O(n^2 L^{-0.10})` segments (**D enters**: no line has more than
  `n / sqrt L + 1` points). Eligible motions in both target orders at cost
  `O(n^3 L^{0.10})`, by 10.4 and (9.7) with `S = K = R`. A family with every match
  excluded has `O(n^2 L^{-0.20})` segments (**D enters**). Common range of cell masses:
  mismatch costs `O(n^3 L^{-24})` for repeated cell pairs and `n^3 N R^{0.48} / n` for
  singletons; the point-weighted median; (10.8) with `L^{O(1)}` factors.
- 10.6: `g^{-1} f` exchanges `x` and `y`, so it is the half-turn or the reflection in the
  bisector (a reversing isometry that exchanges two points is an involution). At most
  `<~ m` sums, or `<~ m` bisector bins, per motion `g`; bad pairs cost
  `<~ k_g^2 F^{-D_1/2}`; the bad family has `O(n^2 L^{-0.10})` segments (**D enters**).
- 10.7: heavy strips by (9.3) to (9.5) with `a_0 = F^{-D_3/2}`; `d_theta(x) <~ m/R`;
  (10.10); close pairs `|y - y'| < F^{-D_5}` and the diagonal are negligible; `>~ m`
  differences with `>~ m` representations each; (10.11).
- 10.8: the Balog–Szemerédi–Gowers argument as recalled (constants checked: success
  probability `alpha/2` against failure `alpha/10`; `|U' - U'| <= 64 K^4 M / (alpha
  gamma^2)`). `<~ 1` pieces. `>> n^3 sqrt L / W^{20}` comparisons (**D enters**). More than
  `e^{10 H_0}` fine arcs, by (2.6) with `J = e^{10 H_0}`, `lambda <~ e^{-1.35 H_2}`. Then
  (10.2) with `w = W^{100}`, `T = log R` contradicts `|X| <~ R^{1.42}`.
- 10.9: `R_j^{1.35} <= R_{j-1}^{1.40}`; a removal of `n / W^5` points would contradict
  Lemma 10.2 (**D enters** as `|Delta| <= n / sqrt L` for the removed set); `O(W)` steps.
  The reference argument at the end: `sum sqrt(N_l) <= sqrt(D N)` (**D enters**).

Every use of D in Section 10 survives a fixed constant `C*`: the tightest are
`D n^3 L^{0.10} << n^4 L^{-0.2}` and `n^4 / (D W^{20}) >> n^3 L^{0.10}`.

## Section 11: local coordinates and addition (lines 3779 to 4079)

Verdict: re-derived, every step. No error, no gap. In this section the letter `D` is
the constant `1000(C + 10)`; the number of distances enters only through the rectangle
bound.

- 11.1, the rectangle bound for `S = L`, `H = L^{0.005}` (**D enters**): a set of segments
  of area `S^{-0.02}` has at least `S^{-0.04} n^4 / D(P) >= n^3 L^{0.46}` comparisons,
  against `n^3 L S^{-0.60} = n^3 L^{0.40}`. True for every fixed `C*`. Ends of the range
  cost `O(n^3 L^{0.15}) <= O(n^3 L S^{-0.85})` because `S <= L`. Motions act on the local
  coordinates by diagonal units (`u` on `Z`, `u^{-1}` on `Y`, since `|u| = 1` and `K` is
  stable under conjugation); the swapped order has linear part `-G_g` and translation
  `tau_g + G_g (zeta(x) + zeta(y))`.
- 11.2, (11.2): bad segments are at most `2 S^{C + 3D} e^{H^2}` label rectangles; in a
  comparison of bad segments one of the two matches to the same first target point has
  mass ratio outside `[S^{-D}, S^D]` with larger mass `>= v S^{-4D}`; costs
  `O(n^3 L S^{-D/4})` and `O(n^3 e^{H^2} S^{4D} / K_0)` by (5.4), (5.5) with degree 1.
  The two-step comparison of halves gives masses within `S^{4D}` of the median for all
  but `O(S^{-0.005})` of each side (the text allows `S^{6D}`).
- 11.3, (11.3) from (2.9): one part per parent pair, part fraction `<= lambda` by fixing
  the target point; `R <= K_0^{0.1}` and `L <= K_0^{0.01}` hold. Choice of depths: a
  positive last depth exists in both settings; (11.4) in setting 1 by the alphabet bound,
  in setting 2 by (11.3) with `lambda = e^{-2H}` and `S^{O_C(1)}` first-residue
  multipliers, against the rectangle bound. Joint median `>= e^{-10bH}`; projections of
  log size `>= 3H`.
- 11.4, popular sums: (11.5) `sum v_i^2 <= S^{7.5D} / r`; at least `r S^{-10D}` label
  pairs; at most `r S^{23D}` candidate sums per in-order motion; unpopular candidates cost
  `k_g^2 S^{-30.5 D}`; the unpopular segments have area `< S^{-0.02}` by the rectangle
  bound; at most `r S^{112D}` popular sums; `|X - X|, |Y - Y|, |X + Y|, |X - Y|
  <= S^{O_C(1)} r`.
- 11.5: fibre bound (11.6) and comparability of projections; (11.7) by the expected
  intersection `>= r S^{-27D}` of two target label sets and the triangle inequality
  through the intersection.

## Section 12: tests at the first residues (lines 4081 to 4242)

Verdict: re-derived, every step. No error, no gap. No use of D beyond the rectangle bound
of Section 11.

- 12.1: rank and cover of the progression `<<_C (1 + w)^7`; in each coordinate a long
  generator or a subgroup element is nonzero (else the projection has log size `o(H)`).
  (12.2) `|pi_+ X| / |pi_- X| >= N S^{-O_C(1)}` by adding the `N` children to one
  representative per parent. Child fractions `<= S^{O_C(1)} / N` after omitting light
  parents. (12.3) from (11.3) on both sides. First test: `min(M, p)` children by varying
  one long coefficient; at most `S^{O_C(1)}` first-residue multipliers per rectangle pair;
  the rectangle bound forces `min(M, p) <= S^{O_C(1)}`, and `M = exp(sqrt H)` is larger
  than any fixed power of `S`.
- 12.2: the product of the spans `V_i` is attained at zero parents (Chinese remainder
  theorem on the long coefficients, `M_j >= M = prod p_i`). The relative unit
  `s = G_{g_0}^{-1} G_g` has first residues `(v_i, v_i^{-1})` because both coordinates use
  the same place. A one-dimensional `V_i` is preserved only if `v_i = ±1`; atoms
  `<= S^{O_C(1)} q_I^{-1/2}`; so some `s` preserves one-dimensional spaces of total prime
  product `<= S^{O_C(1)}`; with `B + sB`, `N >= S^{-O_C(1)} q_I^2` and (12.4).
- 12.3: support of `s_I` at most `S^{O_C(1)} r_I^2`, hence (12.5). Collision count: lower
  bound `S^{-O_C(1)} / r_{J_0}` from the support of `a - s z`; upper bound by the exact
  zero set of `z - z'`. Maximality of `q_{J_0} / r_{J_0}` gives `r_I <= S^{O_C(1)}`, then
  `q_{J_0} / r_{J_0} <= S^{O_C(1)}` and `r_J >= q_J S^{-O_C(1)}`; (11.6) gives (12.1).
- To check where the joint test is used: setting 1 needs `f log p <= sqrt H` in every
  coordinate.

## Section 13: common integral coordinates with small first classes (lines 4244 to 4426)

Verdict: re-derived, every step. No error, no gap. **D enters** once: the first of the two
alternative conditions ("the rectangle bound holds with no restriction on the set of
segments") is the Cauchy–Schwarz bound for `S = L`, true for every fixed `C*`.

- (13.1) from (2.8) and Cauchy–Schwarz against `k_g`.
- 13.1: light shells: the difference of shell orders of the first match is the order of
  the multiplier, parts of area `<= S^{-100}`. Heavy exterior or heavy children would give
  at most `S^{100}` (or `S^{D_*}`) rectangles with a constant first residue on one side,
  unit cross-differences and area `>= S^{-0.002}`, against the first test of Section 12
  (`p > S^A`). The rest of the ball has mass `>= 0.8` because the exterior is already
  small.
- 13.2: the product of the two normalized differences is `a_1 a_2 |x - y|^2`; negative
  order for the group removed at place `i`, nonnegative for later groups, so the groups
  have disjoint lengths (the order of removal matters). Three cases inside a group:
  multiplier of negative order (one source residue forced), unit multipliers with a light
  coset (the coset of `x` is prescribed by the swapped motion), heavy cosets (at most
  `S^{2000}` pairs, each fixes the multiplier residue). Total `O(n^3 L S^{-2})` in the
  middle range.
- 13.3: a removed class has mass `> S^{-B} >= S^{-D_*}`, so it is a heavy child and lies
  outside `V_i`; this is why no removal exceeds `4 n S^{-0.001}`. Target differences are
  units at the source place because the product of the two differences is the same unit.
  Costs `S^{-D'/4}` and `S^{-(D_* - D')/4}` per group, both below `S^{-B-10}`.

## Section 14: affine correlations on products of finite fields (lines 4428 to 4763)

A self-contained lemma (Lemma 14.1), no distances. Verdict: re-derived, every step, with
one quoted theorem (Tao's noncommutative Balog–Szemerédi–Gowers theorem). No error, no
gap. Two remarks on wording, neither affects the proof.

- 14.1: the selected directions number at most `2 P^{epsilon + o(epsilon)}` (diagonal
  `r P^{-1+o(1)}`, off-diagonal sum over all directions `<= p_i^{-1} |a_{[m]\i}|_2^2`).
  (14.3): on a character the operator `1 - sum E_V` is `1 - N`, with `N` the number of
  selected directions on which the character is trivial; it has modulus at most 1 for
  `N <= 2`. The text excludes `N >= 2`, which is more than needed and is what the bound
  `|E_V E_W a|_2^2 <= p_i^{-2} |a_{[m]\i}|_2^2` controls. Unselected directions:
  `sqrt r (P^{-epsilon/2} + P^{-1/2+o(1)}) <= sqrt r P^{-epsilon/3}`.
  (14.4): the expansion over `I` and the inequality set `D` gives exactly the displayed
  bound; summed over the `2^m - 1` sets `I` it is `(2^m 10^{-2m} + o(1)) M(g) < M(g)/2`.
- 14.2: proportions `P^{-o(epsilon)}`, sizes `<= r^2 P^{o(1)}` (two matches that differ in
  every coordinate determine the map), diagonal choice of the number of steps, a step with
  ratio `P^{o(1)}`, then Tao's theorem with `A = S_j^{-1} = S_j`. The energy hypothesis
  follows from the selected pairs by Cauchy–Schwarz.
  Quoted: Tao, Theorem 5.4 (compared with the source, see below).
- 14.3: commutator translation `(u-1)d - (v-1)c`; (14.6); the growth step
  `(|A|^{-2} + |E_i|^{-1})^{-1}`; no ring homomorphism between fields of different
  characteristics, so an expression vanishes at `j` and not at `i`; `|D_i| <= p_i P^{o(1)}`
  from the fibre bound, hence `E_i = F_{p_i}`.
- 14.4: `f - f_*` costs `m sqrt r P^{-epsilon/3}` in norm by telescoping; (14.8) by
  Parseval on each coset (checked with normalized coefficients; the factor `v` is as
  stated); `R <= a_X b_Y`, `R <= b_X a_Y`, `R <= b_X b_Y`; free action on frequencies of
  full support; triple count `D (r/v) P^{-o(1)} <= (r/v)^2 P^{o(1)}`, valid as
  inequalities between real numbers even when `r/v < 1`.

## Section 15: bounds for classes in large characteristics (lines 4765 to 5095)

Verdict: re-derived, every step, with two quoted incidence theorems over finite fields
and Lemma 14.1. No error, no gap. Constants here: `C = 10^7`, `B = 10^8`.

- Setup: reciprocal multipliers for direct and reversing motions (product `u ubar = 1`);
  a nonunit motion forces one input residue and one output residue on its matches.
- 15.1: `sum k_g^2 A_g << n^3 L`; `J_* / K_*` is below every power of `S` in both ranges;
  (15.4) from Cauchy–Schwarz (`m_rho >= S^{-3008} sqrt(r_1 r_2) / 2`); `M_rho <= 4 n^2 / r`;
  (15.5) from the point-line bound with plane cap `n`.
- 15.2, test 1: at most `2 r S^{40000}` reduced maps. The two side conditions of the
  quoted theorem hold (`r N <= p^2`, `r^3 <= N^3`) because `r <= 2 p S^{1000 - C}`.
  Quoted: Stevens and de Zeeuw, Theorem 4 (compared with the source, see below).
- Test 3: the reduced maps preserve the form `XY` on differences; two distinct endpoints
  at the same nonzero distance from an apex have nonisotropic difference;
  `O(r^{10/3})` comparisons of equal nonzero distance; each map uses
  `>= r^2 S^{-16000} / 2` ordered pairs. Quoted: Murphy, Petridis, Pham, Rudnev and
  Stevens, Theorem 4, last assertion (compared with the source, see below), for sets of size
  `< p^{4/3}`.
- Test 2: the argument along sequences `A -> infinity`, `S -> infinity` is a correct use
  of Lemma 14.1 (the negation of the claim yields such a sequence). Checked the
  hypotheses (14.1) for `a = 1_D`, `a' = 1_E` when `I = [m]`, and for
  `a_I / q_{I^c}`, `a'_I / q_{I^c}` with `r' = r / q_{I^c}` when `I` is proper
  (`q R^{-o(1)} <= r <= q R^{o(1)}`); minimality of `I` gives the second line of (14.2)
  with the constant `10^{-2m} <= 10^{-2|I|}`.
- End of 15.2: (15.5) is `O(S^{-510})` in all three tests once `A` is large.
- 15.3: at most `S^{100}` first-rule groups and at most `J_*` second-rule groups;
  `(sum_j e_j)^2 <= 2 sum_j e_j f_j`; first-rule groups cost
  `O_b(n^3 L S^{-200})` each; second-rule groups `O_b(n^3 L S^{-50} alpha)` each, with
  `sum beta^{3/2} <= 2 sqrt(alpha) S^{-100}`; test 3 on nonunits uses
  `(M^3 / alpha)^{1/4} <= S^{-50}`. This gives (15.7).
- 15.4: box range, the rectangle bound on `U_0 x U_0`. Unrestricted range (**D enters**):
  `>> n^2 L^{-0.04}` segments give `>> n^3 L^{0.42}` comparisons, against
  `n^3 L^{-29} + O(n^3 W) + O(n^3 L^{0.1})`. True for every fixed `C*`.
- Note for later sections: in the unrestricted range the groups `U_j` are not claimed to
  be small; only (15.1a) is known for them, and property 2 holds on the suffix
  `U_{>= j}` for the intervals before `j`.

## Section 16: orders in large characteristics (lines 5097 to 5199)

Verdict: re-derived, every step. No error, no gap.

- Reciprocal prime sum: `sum_{p <= x} 1/p <= e log(1 + log x)` from the Euler product at
  `1 + 1/log x`.
- (16.1): fix `s` primes, one place and one agreeing coordinate each, and use property 2
  of Proposition 15.1 with one endpoint fixed; the bound even holds with an extra `1/s!`.
  Box range: products of `b` primes are at most `exp(b H^{10}) <= sqrt n`.
- Proposition 16.1 (unrestricted range, `S = L`, `F = exp(W^{6100})`):
  - double agreements cost `O(n^2 L^{-98})`; more than `L^{C+10}` hits cost
    `O(n^2 L^{-9})` (Markov);
  - intervals with `R <= n^{1/(2b)}`: products of `b/2` primes are at most `n^{0.275}`;
    `J > L^{2 zeta}` costs `n^2 L^{C - zeta b/2} W^{O_b(1)}` per interval;
  - comparisons at `g` number at most `k_g l_g`; the cases `l_g <= k_g / F^5`,
    `K_* <= k_g <= n / R^{0.5}` (by (15.1a) and Cauchy–Schwarz) and
    `l_g <= k_g / R^{0.1}` cost `O(n^3 L^{0.1})` in total;
  - a selected motion is a unit at every inactive place: property 1 would give
    `l_g <= sqrt n F^{20} L^C` or `l_g <= n L^C / R`, against `l_g > sqrt n F^{45}` and
    `l_g > n / R^{0.6}` (needs `F^{25} > L^C` and `R^{0.4} >= L^C`, both true);
  - in an interval starting above `n^{1/(2b)}`, fewer than `b` primes carry a nonunit
    place (property 2 on `U_{>= j}` would give `l_g <= sqrt n L^C`);
  - **D enters**: the reference segment per squared length loses
    `sum sqrt(N_l) <= sqrt(D(P) N) = O(n^2 L^{-0.2})` segments, and the omission of rich
    lines of Section 10.9 loses `O(n^2 L^{-0.1})`. Both hold for every fixed `C*`. So
    `c_theta` is a little below `0.1`.
  - count of order vectors per squared length and group: global order (2), positions
    (`O_b(W L^{3 zeta})` among at most `L^{C+10}` hit places), two allocations each; log
    of the number is `O_b(W^2 L^{3 zeta})`, and there are `O(W)` groups.
- A reversing motion interchanges the two coordinates at the same place, so one global
  interchange is right.

## Section 17: small characteristics and exceptional coordinates (lines 5201 to 5466)

Verdict: re-derived, every step. No error, no gap. No direct use of `D(P)`: the section
uses only the rectangle bound of Section 11.1 for lower bounds, as it says.

- 17.1, impossible rectangle: vectors of outside orders; first matches have a prescribed
  vector difference; parts of area `<= S^{-20}`; (13.1) and the rectangle bound give
  area `< S^{-0.02}` for the light part on each side; at most `S^{40}` refined rectangles
  of total area `>= S^{-0.002}`; common ball by the ultrametric inequality; the first
  side has one first residue in the designated coordinate at each of the `b_2` primes;
  joint test (12.1) with `C = 40` gives `S^{-43}/2 <= S^{C_0(40) - eps b_2}`.
- Quarter argument for the second coordinate: three cases, each keeps a quarter of both
  sides; in all three the first side stays inside the ball of the designated coordinate.
- At most `S^{3 eta}` primes with a ball of mass in `[alpha, 1 - alpha]`: mean number of
  rectangles per pair `>= S^{eta}/16`, Jensen for the binomial coefficient, common area
  `>>_{b_2} alpha^{2 b_2} > S^{-1/2000}`.
- Heavy joint classes on `P_J`: two-colouring of residues, survival probability
  `2^{-4|J|}`; one rectangle of area `>= S^{-1/1000}`; (12.1) with `C = 1` gives a
  contradiction for `C_* = C_0(1) + 10`. (17.2) follows; `V_{J'} ⊆ V_J` for `J ⊆ J'`
  because classes are measured on `P_I`.
- 17.2: nonunit case (forced source residue of `y`, class of mass
  `<= S^{C_* - eps a/2}`); unit case (cosets of `x` and `x'` modulo the valuation rings
  are fixed by the swapped motion; at most `S^{2000}` heavy coset pairs; the residue of
  the multiplier is fixed by the leading residues; translation residues partition the
  matches `y -> y'`).
- 17.3: Chebyshev (`0.08 / a`); at most `S^{50}` records; rectangles
  `S^{O_a(A+1)} exp(O_a(sqrt H))`; area `>= S^{-4 beta}/2`; (17.4) from the negative
  order of the normalized product; both cases contradict the rectangle bound.
- 17.4: removed lists have more than `3 b_0` primes; (17.5) by the maximization;
  `q / q_J <= S^{3 A b_0} <= S^{C_1}`; case of a light label of `x'`
  (needs `alpha_i >= S^{F_1 + 100} / q_J`, true since `D = F_1 + C_1 + 100`); case of a
  heavy label (exponent `C_1/4 + (C_* - F_1)/4 = -3 C_1/4 - 25`); singletons
  `O(n^3 S^{Ab} / K_0)` per pair `(i, J)` by `sum_{k_g >= K_0} k_g << n^3 / K_0`.
- 17.5: (17.6) and the consequence `N <= S^{gamma/3}` outside `O(n^2 S^{-3})` pairs.

## Section 18: from orders to additive growth (lines 5471 to 5589)

Verdict: re-derived, every step. No error, no gap. The retained set has size
`(1 - o(1)) n`, as printed.

- 18.1: the path ultrametric `d_*` at an embedding (`d_* <= |sigma(x - y)| <= n d_*`);
  levels are well defined; target level minus source level is fixed by the multiplier up
  to `O(L)` integers; unretained nodes lose `O(n^2 L^{A+1-T})` pairs; at most
  `2 L^T + 1` chains; light shells; the two kinds of partition; parts of area
  `<= L^{-T'}`; (2.6) with `J = L^{A+2T+10}`.
  **D enters**: Cauchy–Schwarz on lengths, `rho^2 sqrt L / C* << log(2J) + 1`, so the
  exceptional area is `O_A(L^{-1/4} sqrt W)` for every fixed `C*`.
- 18.2: Proposition 16.1 with `theta = gamma`; Section 17 applied at most `d` times
  (`f log p <= 100 A W^3 < sqrt H`; its rectangle bound is where **D enters**);
  `3 eta < gamma/3`; at most `O(d L^{gamma/3})` exceptional positions; ideals
  `<= exp(2 L^gamma)` per squared length; units with all conjugates `<= e` number
  `exp(O(d^2))`; `|M| <= D(P) exp(3 L^gamma)` (**D enters**, only as `D(P) <= n`);
  `|V - V| <= 2 |M|^2 / |U|`.

## Section 19: algebraic models for short relations (lines 5591 to 5785)

Verdict: re-derived, every step. No error, no gap. Pure algebra: no use of `D(P)`.

- Log size calculus (sums, products, determinants, inverse through the norm).
- 19.1, (19.1): Macaulay-type matrix in degree `3m + 1`, `binom(4m+1, m)` rows; the
  coefficient of `s^{r_1} Y^{r_2}` is 1; generic combinations keep an isolated point
  isolated; approach along `s != 0`; lowest coefficient in `s`.
- (19.2): degree sum `<= 4^N`; integer hyperplanes avoiding at most `2 Delta` proper
  subspaces on a grid of side `2 Delta + 1`; the part at infinity is empty after the
  last cut; leading coefficient bounded below through its norm; Cauchy root bound.
- 19.2: two successive fields agree (`2^J > d`); (19.3); basis of monomials of length
  `<= d`; coordinates by Cramer and the index bound.
- 19.3: (19.4) by counting dimensions; (19.5) from `(m')^{12} = o(L^delta)`
  (`12 eps = 12 xi/10^4 < delta = 62.5 xi/10^4`); the bilinear map `M` is well defined
  and symmetric; Lemma 19.1 (no zero divisors) by the trace from `K k'` to `K`.
- 19.4: finite fibres of the projected Segre map, at most `e^{O(m^2)}` points.

## Section 20: factorizations of a moving product (lines 5786 to 5996)

Verdict: re-derived, every step. No error, no gap. Pure algebra: no use of `D(P)`.

- `Q(T) = M(Te + a, Te + b)` never vanishes; the set `C` of projective factors of
  `[M(e, e)]` has at most `e^{O(m^2)}` elements, each with `ev(C) != 0`.
- 20.1: rational coordinates (`O(m')` variables, `O((m')^3)` equations of degree 2);
  the embedding matrix splits each complex fibre into the product of the embedded
  systems, all finite, so every solution is isolated; (19.1) over `Q`; Kronecker
  substitution `Y = X^{1+D}` for the factors; the monic form
  `A_0^{l-1} F_0(T, Y/A_0)`; rational root gives integral root; candidate tuples
  `e^{O((m')^2)}`; residual equations.
- 20.2: primitive representatives; `M(f, g)` primitive of degree `deg f + deg g`;
  (20.5); a constant factor gives the first alternative; finiteness of the normalized
  linear solutions through the values at `T = 0, 1, 2`; unique factorization of
  `(T + ev a)(T + ev b)` in `K[T]`; the relation has log size below `Gh`, so it holds in
  `F`.
- 20.3 (integral roots, a determinant argument in the style of Bombieri–Pila and
  Heath-Brown): root bound `U = exp(R^3)`; `R^6` primes in `[2 sqrt B, R^{10} sqrt B]`
  with product `> exp(R^5)`; power-series lift modulo `p^{M^2}`; Vandermonde divisibility
  `p^{M(M-1)/2}`; size bound `< p^{M(M-1)/2}` because `(k-1)/(M-1) <= 1/2`; the resultant
  with `F` bounds each class by `lk + D_1 l`; total `<< R^{24} sqrt B`. Self-contained:
  the reference to Dèbes and Walkowiak is only for comparison.

## Section 21: compressing the heights (lines 5998 to 6258)

Verdict: re-derived, every step. No error, no gap. Retention is `(1 - o(1)) n`.

- 21.1 (content of affine forms): hits above `Z = exp(L^{tau/2})` through a two-row
  minor, in the two cases (variable coefficients of rank one, or two independent ones),
  fraction `o(exp(-L^{tau/8}))`; at least `l = ceil(L^{tau/8})` hit primes below `Z`:
  `2 (d sum 1/p)^l / l!`; log count of contents
  `O(l L^{tau/2} + d l (L^gamma + log 2d)) <= L^{2 tau}`; scalars `lambda` with
  `F_1(x) = lambda F_2(y)`: ideal from the two contents, then unit intervals and units.
- 21.2: `log M_1 >= L^{0.9}`; boxes of total size `n exp(O(L^eps))`; a bad segment has
  rank at least two for its form and for the conjugate form (rank one would give log
  size `(m')^{O(1)}(h + L) < exp(L^gamma)` by (19.5)).
- 21.3: lines `ke`, `kC`; the product relation has coefficients below `e^{h_0}`;
  Lemma 20.1 with `B = 2 M_1`, exceptional fraction
  `exp(O(L^gamma) - L^{0.9}/2)`; (21.5); injectivity of `M(e, .)` and `M(C, .)`;
  exclusions cost `n exp(O(L^eps + m^2) - L^{tau/8}/2) n = o(n^2)` segments;
  list of multipliers of size `exp(O(L^{2 tau}))`.
  **D enters**: `B_0^2 << D(P) n^3 (1 + L^{3 tau})`. This is `o(n^4)` for every fixed
  `C*` (it only needs `D(P) <= n L^{-3 tau - c}`).
- Clearing: `log Pi <= exp(O(L^{tau + eps}) + L^gamma) <= exp(L^xi)`.
- 21.4: Section 18 with `theta < eps/100`, then (5.3) gives (21.3); the field of the
  normalized configuration is conjugation stable by Lemma 2.1 (**D enters**); (21.1).
- 21.5: `log M_1 >= L^{1 - 2 rho}`; at most `exp(O(L^{rho + 0.4 a}))` cosets of
  `beta_1 K_1`; a motion with `exp(L^{0.2})` matches has its multiplier in `K_1`;
  Lemma 2.1 (**D enters**).
- Remark for the strong form: the proposition is printed for sequences with
  `D(P) = o(n / sqrt L)`. The proof uses only `D(P) <= C* n / sqrt L` on the current set;
  the "o" serves only to keep the hypothesis `D(P) <= n / sqrt L` after passing to
  `(1 - o(1)) n` points, where a fixed constant changes by a factor `1 + o(1)`.

## Section 22: from rotations to a box (lines 6260 to 6729)

Verdict: re-derived, every step. No error, no gap. This section carries the count of
retained points, so it matters most for the strong forms.

- 22.1: `h(u^{-1}) = h(u)` on rotations; the box of Definition 1.2.
- 22.2, (22.4): triangle inequality through the overlap, `|V - uV| <= m e^{2b} / eta`;
  `Q <= (e^b / eta)^{O(1)}` translates; `T^j <= Q^j |A'|`; the two cases (denominator
  norm, by Gauss's lemma and the self-reciprocal minimal polynomial; a large conjugate).
  Count of rotations of height `<= q`: `exp(O(d^2 (q + 1)))`; at a fixed ideal
  `exp(O(d^2 + d log(2 + q)))`. Omitted ranges cost `o(omega n^3 R^{-100})` and
  `O(omega n^3 R^{0.21})`.
- 22.3: basis of monomials (degree `<= d` is enough); index and discriminant
  `exp(O((d+2)^4 R^2))`; rounding error `e^{R^3}`; `|sum v_j B| <= n e^{O((d+2)^4 R^4)}`;
  at most `n e^{R^7}` evaluations; choice of `H`; (22.5) with injectivity of evaluation
  on `Lambda ∩ K`; the two consequences for short indices (`D_0 <= e^{R^{10}}`).
- 22.4: `s = alpha c`, `t = alpha c'`; `m_0 <= e^{R^3}`; (22.7) because the cleared
  relation has entries `<= e^{R^5} M_i <= H M_i`.
- 22.5, nonzero projection: `m_1 <= |Z| <= |Z - Z| <= 17^r m_1`; (22.9); the
  denominator of `u` divides a nonzero integral coordinate with conjugates
  `<= e^{R^{11}}`, so at most `R^{12}` primes; (22.10) is `1 + o(1)` by the choice of
  `J`; total `n exp(O(R^{0.01}) + R^{0.1} - c_1 R^{0.2} / (2d))`.
- 22.5, two long directions: local freeness of `Lambda_0`; two integers prescribed
  modulo `p^{j_p}`; density `p^{-2 j_p}`; (22.11); the product of the bounds to the
  powers `3/4` and `1/4`; `(1 + dj)^d <= p^{j/8}`.
- 22.6: `(ab)^{0.95} <= eps_0^{0.4} (k_g / n)^{1.5}` (checked: `a^{0.95} = a^{0.4} a^{0.55}`);
  `n^2` choices per pair `(u, v)`; the set `E` of pairs.
  **D enters**: `M^2 << D(P) R^{0.04} omega n^3 R^{0.21}`, hence
  `M / (omega n^2) << sqrt(C*) R^{-0.075}` for every fixed `C*`.
  Under the two additional hypotheses, `|P^2 \ E| = O(n^2 R^{-0.04})`.
- 22.7: `C` contains a product of intervals and discs of radii `T_sigma / d`; the
  averaging argument; `prod T_sigma <= n exp(R^7 + O(d log 2d)) sqrt|disc E| N a`;
  `z = (p - q) / gamma`, `m_0 z in a`, `|sigma z| <= e^{2 R^3} T_sigma`. All box
  parameters are far below `R^{20}`.
- The hypothesis `D(P) <= n / sqrt L` of 22.1 is used only in the Cauchy–Schwarz step
  above (and through the number of colors `D(P) R^{0.04}`).

## Section 23: two number field estimates (lines 6731 to 6920)

Verdict: re-derived, every step, with three classical facts quoted (the explicit formula
for the Dedekind zeta function, the tower formula for discriminants, the convex body
theorem). No error, no gap. No use of `D(P)`.

- Lemma 23.1: `-zeta_K'/zeta_K(s) <= 1/(s-1) + (1/2) log D_K + O(d)` for `1 < s <= 2`
  (zero terms have positive real part; the gamma terms are in fact negative there);
  `sum_{log Np <= V} log Np / Np <<_c V`; integration from `1 + 1/B` to `1 + 1/A`; the
  two error sums are `O_c(1)`.
- Lemma 23.2: `u = z / tau z` (Hilbert 90 by `z = 1 + u`); `(z) = b (a O_K) c` with
  `N c = Q(u)`; Minkowski on `a^{-1}`; `prod B_rho = N a (N b Q)^{1/2}`; at most
  `exp((1/2) log D_F + O(d log(2 + H + d)))` ideals `a` by Rankin's trick; unit bins
  (each `q_rho <= U_0`, sum `>= 0`); lattice points of the scaled lattice in the box:
  packing in lower dimension (uses `x >= 10 d (H + d^2 + 1)`), Voronoi cells in full
  dimension. (23.2) follows.
- 23.3: `l = o(H)`; saving `H/5`. Lemma 23.3: reciprocal sum over denominators involving
  `p` is `<= p^{-1} exp(R^{0.01})`; products of `k` rotations with distinct large primes;
  at least `exp(kx - k R^{0.68})` distinct products; `log Q` of a product in
  `[kx - k R^{0.67}, kx + k]`; `d k R^{0.68} = o(H)`; contradiction with (23.2).

## Section 24: congruence sums up to nearly the size of the set (lines 6922 to 7106)

Verdict: re-derived, every step. No error, no gap. No use of `D(P)`.

- 24.1: `|B_j| >= |B| (3 M^j)^{-r}`; `M_1 >= M^3`; `beta_1` generates each quotient;
  class size `<= n e^kappa / r_b`; `|2U mod b| <= e^{5 kappa} r_b`; good moduli:
  `q_b <= e^{5 kappa} r_b`, `|U ∩ b| <= n e^{8 kappa} / q_b`; bad moduli: shortest path
  argument (24.3); divisor bound `(1 + O(d(H_* + 1)))^{b+1} = e^{o(lambda)}`.
- 24.2: (24.4) by disjoint translates in `C + B_2`; closeness forces
  `|chi(v) - psi(v)| <= e^{-3 lambda/2 + o(lambda)}` on `B_1`; at most one close
  character per modulus; (24.5).
- 24.3: Gram matrix `|F_B(chi psi-bar)|^4 / sqrt(q_a q_b)`; Schur test; Parseval with
  `q_b c_b(B) <= 1 + O(r/M)`; `sum 1/q_b <= (1 + d)^b (1 + log Y)`; translation
  argument with `|P - 8U| / |V| <= e^{17 kappa + s}`; duality; expansion of
  `c_b(V, W) - 1/q_b` by exact support.

## Section 25: the first box, the proof of Assertion B (lines 7108 to 7469)

Verdict: re-derived, every step. No error, no gap. The printed conclusion (a subset of
size `>>_delta n`) follows; read with its constants the proof gives `(0.9 - o(1)) n`
points (see "The strong forms" below).

Parameters: `a = delta/100`, `R = L^a`, `eta = a/10^5`, `X = L^{1-eta}`,
`rho < eta/10^4`, `H_* = exp(2 L^rho)`, so `L^rho <= R^{10^{-9}}`.

- Opening: (21.1) gives (22.1); `d <= 200 W^2`; `log M_1 >= L^{1-2 rho}`. `K` is nonreal
  because a collinear set has at least `n - 1` distances (**D enters**:
  `n - 1 > C* n / sqrt L`, true for every fixed `C*` and large `n`).
- 25.1: `log D_K <= H_*^2` (monomial basis of degree `< d`, Hadamard); `|S_0| <= H_*^3`;
  outside `S_0` the `d` reduced embeddings are distinct, exhaust the homomorphisms to
  the algebraic closure of `F_p`, and are separated by the wide ratios. Displacement
  boxes of total size `n exp(O(L^rho))`; transfer to segments with that factor.
  Item 1 (orders over `S_0`: cutoff `e^{R^{0.025}}`, at most `R^{0.015}` extra primes,
  list of log size `O(R^{0.06})`); item 2 (fewer than `R^{0.01}` hit primes below `e^R`;
  list sizes `R^{1.03}`, `R^{0.13}`, `o(R^{0.09})`); item 3 (no hit of degree `>= 2`, no
  two hit ideals over one prime, above `e^{R^{0.1}}`; cost `d^2 e^{-R^{0.4}}` plus
  `2 d H_*^3 e^{-R^{0.1}}`). Each exclusion costs at most `exp(-R^{0.01}/2) n^2`.
- 25.2: Lemma 24.1 with `b_* = ceil(d W^5)`, `lambda = R^{0.07}`:
  `n e^{-R^{0.09}} < Y < n`; (25.2); bad products, bad squares, good squares discarded
  at cost `n^2 e^{-lambda/3}` and `n^2 d e^{8 kappa - R^{0.1}}`. (25.3): a denominator
  product of norm above `Y` forces `k_g <= e^{2 R^{0.09}}`; such comparisons number
  `O(n^3 R^{0.09})` by (2.1). Final step: a list of `exp(R^{1.1})` rotations, those of
  height above `R^2` cost `n^3 exp(R^{1.1} + O(kappa) - c R^2/d)` by (22.4).
- 25.3 (`log D_K >= R^{0.8}`, `omega = 1`): mean number of eligible hits `O(dW)`, Markov
  at `b_*` loses `O(n^2 W^{-4})`; denominators off the small primes are good products of
  at most `b_*` eligible ideals to exponent one with norm at most `Y`; for
  `log Q(u) >= R` Lemma 23.3 and (25.2) give `n^3 exp(8 kappa + O(R^{0.13}) - R^{0.5})`;
  the rest number at most `exp(R^{1.1})`. All hypotheses of Lemma 23.3 checked.
- 25.4 (`log D_K < R^{0.8}`): (25.4) from Lemma 23.1 (`A = R >= d + log D_K`);
  `omega sqrt L >> sqrt(R L^eta)`; Bonferroni to degree about `W^3`, truncation error
  `L^{-W^2}`; Lemma 24.1 again with `lambda' = R^{0.5}`, `s = R^{0.32}`,
  `b = ceil(W^3) + 3`, `Y' > e^{bX}`; repeated primes: model `O(d^2 e^{-R} e^{O(W)})`,
  actual set `e^{2R^{0.32} - R^{0.4}/2}(1 + O(d H_*))^{b+1}`, diagonal
  `n^{-1} e^{2R^{0.32}} (1 + d e^X)^{b+1}`. So the passing proportion on products of sets
  of mass at least `e^{-R^{0.32}}` is `omega (1 + o(1))`: the first line of (22.2) holds
  with constant `1 + o(1)`, and with a lower bound of the same form.
- 25.5: incompatible comparisons `O(n^3 R^{0.09})`; **D enters**: marked segments
  `<= sqrt(D(P) n^3 R^{0.09}) << sqrt(C*) n^2 L^{-1/4 + 0.045 a}`, fine for every fixed
  `C*` (the Hoelder step needs only an exponent above `(1 - log 2)/2 = 0.1534`).
  Passing probability `<= 2^{-J_0}`; Hoelder and (25.5); the function
  `(1+t)/2 - 1 + 2^{-1-t}` has derivative `(1 - log 2)/2` at 0. (25.6): range
  `t_p < L^{0.1}` costs `O(d L^{-0.9})`; `U_p` and its negative part (zero when more
  than `3b` primes are hit; else at most `(1+d)^{3b}`, and
  `(1+d)^{3b}(d H_* e^{-R^{0.4}/2} + dY/n) = o(omega)` because
  `Y/n <= e^{-19 R^{0.07}}`); every monomial is a product over distinct primes of norm
  at most `Y`, each occurring once; model value `p^{-1}(Omega(V_p) + O(L^{-10}))`;
  `V_p = X` gives `omega (eta W + O(1))` by Lemma 23.1; the rest
  `O(d omega X W^5 / L)`.
- 25.6: kept segments: at least `(0.9 - o(1)) omega n^2` (Markov at `10 eta W`);
  at most one hit ideal over each prime in `(e^X, Y]`; a prime of degree one over an
  unramified `p` is never fixed by `tau`, so the squared length fixes the pair and the
  order; `2^{10 eta W} = L^{6.93 eta} <= R^{0.04}`; within a color all ratios have zero
  order off `S_0` above `e^R`; `exp(R^{1.1})` ratios; (22.3) holds.
- End: parameter `R^{20} + O(1) = L^{delta/5} + O(1)`; the degree never increases.

## The strong forms

**What the proof gives.** Fix `C* > 0` and `0 < delta < 0.01`. For `n` large, every
`n`-point set `P` with `D(P) <= C* n / sqrt L` that lies, after a similarity, in a
conjugation-stable number field of degree at most `100 W^2` has a subset of at least
`(0.9 - o(1)) n` points admitting a box of parameter `L^delta` and degree at most
`100 W^2`. Where the `0.9` comes from:

1. Sections 18 and 21 lose `o(n)` points.
2. Large discriminant: `omega = 1` and the retained segments are `(1 - o(1)) n^2`.
   Small discriminant: the retained passing segments are `(0.9 - o(1)) omega n^2`.
3. Section 22.6: at most `O(sqrt(C*) R^{-0.075}) omega n^2` retained segments lie
   outside the set `E` of (22.12). `E` is a disjoint union of products of parts; the
   products with a small side carry `o(omega n^2)` passing pairs; on the others the
   first line of (22.2) holds with constant `1 + o(1)`. Hence
   `|E| >= (0.9 - o(1)) n^2`.
4. Section 22.7: some `q` has at least `|E|/n` first partners, and they all lie in the
   box.

Every "o(1)" is uniform: the hypotheses are closed conditions on single sets, so a
failure of uniformity would give a sequence contradicting the statement along sequences.

**Our Hypothesis (P2)** (`PriceP2` in `lean/ArithmeticRigidity/Price.lean`: `c_1 < 1`,
retention `c_0 < 0.9`, some `delta < delta_0/3`): confirmed, with readings (a), (b), (c)
as in the paper. For `c_1 < 1` the literal hypothesis `D <= n / sqrt L` of Lemma 2.1 and
of Section 22.1 survives the loss of `o(n)` points.

**Goel's Proposition 3.9** (`Prop39 C delta`, every `C >= 1`, `0 < delta < 0.01`, subset
of at least `n/5` points, no field hypothesis): the part that is Assertion B is confirmed
for every `C`, with `0.9 - o(1)` in place of `1/5`. Proposition 3.9 also contains the
field statement at constant `C` (Goel's Proposition 3.4). For `C = 1` that is Price's
Assertion A as printed. For `C > 1` it is not part of Assertion B and was not read here.
Theorems D and E of our paper use Goel's Theorem 6.1 at `C = 1` only
(`theoremD_of_inputs` calls it with `max 1 c`, `c < c_sq < 1`).

**The 0.9 is not forced.** In 25.6 the cut at `10 eta W` hits can be replaced by
`A eta W` for any fixed `A` with `2^{A eta W} <= R^{0.04}`. Since `W = log L`,
`2^{A eta W} = L^{A eta log 2}` and `R^{0.04} = L^{0.04 a}`, so with `eta = a / 10^5` the
condition is `A <= 0.04 * 10^5 / log 2 = 5770.7`. The number 10 occurs in the proof in
two places only (lines 7442 and 7451): the cut, and the count of colors
`D(P) 2^{10 eta W} <= D(P) R^{0.04}`. By (25.6) and Markov's inequality the passing
segments with more than `A eta W` hits number at most `(1/A + o(1)) omega n^2`, so the
retention becomes `1 - 1/A - o(1)`: at least `0.9998` with the parameters of the
manuscript and `A = 5770`.

For retention `1 - epsilon` with arbitrary `epsilon > 0`, take `A = 2/epsilon` and a
smaller `eta`, namely `eta = min(a / 10^5, 0.04 a / (A log 2))`. I went through every use
of `eta` in Section 25 (lines 7114 to 7117, 7386, 7429, 7442, 7451, and the uses through
`X = L^{1 - eta}` and `rho < eta / 10^4`): each needs only that `eta` is a fixed positive
number at most `a / 10^5`. In detail: `L^rho <= R^{10^{-9}}` holds for every
`rho < eta / 10^4`; `omega sqrt L >> sqrt(R L / X) = sqrt(R) L^{eta/2} >= R^{1/2}`;
`b X = o(L)` and `X W^5 = o(L)` for `b` near `W^3`; `log((log Y) / X) = eta W + o(1)`.

This changes one constant of the manuscript (and, for `epsilon < 1/5770`, one
parameter). It is not a statement of the manuscript. Second look on 30 December 2026:
confirmed. Our paper (`v3/paper/s3-boxes.tex`, Remark "Retention closer to one") says that
the constant 10 cannot simply be enlarged; on this reading it can. Both observations had
been made on 19 December, as I found when I opened the earlier notes (last section of
this log): I reached them here without those notes.

## Quoted outside theorems, compared with their sources

Sections 2, 5, 6, 8.5 to 8.6 and 9 to 25 quote 14 statements from outside. Each was
compared with the text of its source (arXiv TeX sources unless stated). "Match" means that
the statement in the source gives what the manuscript takes from it, with the same
hypotheses. None of these theorems was re-proved here.

| Line | Quoted as | Source read | Statement in the source | Result |
|---|---|---|---|---|
| 496 | Guth and Katz, Proposition 2.5 | arXiv 1011.4105v3 | `\|G_k(P)\| <~ N^3 k^{-2}` for `2 <= k <= N`, `G_k` the orientation-preserving rigid motions `g` with `\|P ∩ gP\| >= k` | match |
| 512 | Elekes and Sharir, in the form of Guth and Katz, Section 2 | arXiv 1011.4105v3, Proposition 2.7 and its parametrization | the motions taking `p` to `q` form the line through `((p+q)/2, 0)` with direction `((q_y - p_y)/2, (p_x - q_x)/2, 1)`, coordinates (fixed point, `cot(theta/2)`) | match up to the sign of the last coordinate (the orientation of the angle); the manuscript's formula was also checked directly |
| 528 | Sharir and Solomon, Theorem 1 | arXiv 1501.02544 | `m` points, `n` lines in `R^3`, at most `s` lines in a plane: `I = O(m^{1/2} n^{3/4} + m^{2/3} n^{1/3} s^{1/3} + m + n)` (there attributed to Guth and Katz) | match; the manuscript also derives the form it uses, in its Section 2.6 |
| 712 | Zahl, Corollary 1.3 | arXiv 1203.4600v3 | `m` points and `n` complex lines in `C^2`: `O(m^{2/3} n^{2/3} + m + n)` incidences | match |
| 742 | Szemerédi and Trotter | as stated by Guth and Katz, Theorem 1.4 | `L` lines in the plane: at most `C (L^2 k^{-3} + L k^{-1})` points on at least `k` lines | match (the 1983 paper itself was not consulted) |
| 751, 3089 | Guth, Theorem 0.3 | arXiv 1410.8871v2 | `k`-dimensional varieties in `R^n` of bounded complexity: for `D >= 1` a nonzero polynomial of degree at most `D` with every component of the complement meeting at most `C D^{k-n} \|Gamma\|` of them | match (lines in space: `O(M / D^2)`) |
| 1819 | Sanders, Theorem 1.1 | arXiv 1011.0107v2 | `\|A + S\| <= K min(\|A\|, \|S\|)`: `(A - A) + (S - S)` contains a proper symmetric coset progression of dimension `O(log^6 2K)` and size `exp(-O(log^6 2K log 2 log 2K)) \|A + S\|` | match; in a torsion-free group a coset progression is a progression |
| 3053 | Guth and Katz, Theorem 2.10 | arXiv 1011.4105v3 | `N^2` lines in `R^3`, at most `N` in a plane and `O(N)` in a regulus: `O(N^3)` points of intersection | match (the manuscript pads to `N^2` lines) |
| 3393 | Wolff, in the form of Yu, Theorem 3.1 | arXiv 1810.00987 | circular means `S(mu, R) <= C R^{eps - gamma_s} I_s(mu)`, `gamma_s = (n + 2s - 2)/4` on `[n/2, (n+2)/2]`; in the plane `gamma_s = s/2` on `[1, 2]` | match with `s = 1.34`. Yu's statement leaves the normalisation of the support implicit; the manuscript scales the support into the unit disk first. Wolff's paper itself was not consulted |
| 4576 | Tao, Theorem 5.4 | arXiv math/0601431v3 | equivalence, with polynomial losses, of large multiplicative energy and large intersections with translates of a `K^{O(1)}`-approximate group | match, applied to `A = S_j^{-1}`, `B = S_j` with `S_j` symmetric |
| 4928 | Stevens and de Zeeuw, Theorem 4 | arXiv 1609.06284v4 | `A x B` in `F^2`, `\|A\| = a <= \|B\| = b`, `n` lines, `a b^2 <= n^3`, `a n << p^2`: `I << a^{3/4} b^{1/2} n^{3/4} + n` | match; both side conditions hold in test 1 |
| 4942 | Murphy, Petridis, Pham, Rudnev and Stevens, Theorem 4, last assertion | arXiv 2003.00510v2 | `A` in `F^2`, `\|A\| < p^{4/3}`: `O(\|A\|^{7/3})` nondegenerate isosceles triangles | match; the manuscript checks nonisotropy and adds the diagonal |
| 6749 | Kadiri, Section 2.1.2 | arXiv 1106.1868 | `-Re zeta_K'/zeta_K(s) = -sum_rho Re 1/(s - rho) + (1/2) log d_K + Re 1/s + Re 1/(s-1) + Re gamma_K'/gamma_K(s)`, `gamma_K(s) = 2^{r_2} (pi^{n_K} 2^{2 r_2})^{-s/2} Gamma(s/2)^{r_1} Gamma(s)^{r_2}` | match (this is formula (8.3) of Lagarias and Odlyzko) |
| 6774 | Sutherland, Theorem 12.19 and Proposition 12.27 | not reachable from this network | tower formula `D_K = D_F^2 N_F(d_{K/F})` for `[K : F] = 2`; a prime of `F` ramifies in `K` exactly when it divides `d_{K/F}` | both facts checked against Lang, *Algebraic Number Theory*, 2nd ed., Chapter III: Proposition 5 with the rule after it (differents multiply in towers), Proposition 8 (a prime divides the different exactly when it is ramified) and Proposition 14 (the discriminant is the norm of the different) |

Line 5931 cites Dèbes and Walkowiak for comparison only; nothing is taken from it, and
it was not read (the host is not reachable from this network). The first reader of
19 December read it (`../journal/P-audit-sec18-22.md`, section 8) and found the citation
accurate.

Used without a citation, and proved or standard: the Ruzsa triangle and covering
inequalities and Plünnecke's inequality (Section 5), the Balog–Szemerédi–Gowers argument
(Section 10.8, carried out in the text), Minkowski's convex body theorem (Section 23),
Hadamard's inequality, the Bonferroni inequalities, Gauss's lemma, the Chinese remainder
theorem, and `pi(u) << u / log u`.

## The uses of D compared with Goel's list

Goel's paper (Hexagon 2612.04101v2) has an appendix "Uses of the distance hypothesis in
Price's proof" with a table for Sections 1 to 25. I compared it with the "D enters"
entries of this log after the log was complete. For the sections that Assertion B uses,
the two lists name the same places and the same estimates: Section 2.2 and Lemma 2.1,
(5.6) to (5.7), Sections 6.1 to 6.2 and 6.4, Section 10 (line cap, initial scales,
exclusions, reference choice), the rectangle bound of Section 11.1 and the stopping test
(`n^3 L^{0.46}` against `n^3 L^{0.40}`, `n^3 L^{0.42}` against `n^3 L^{0.10}`),
Proposition 18.1 (`rho^2 sqrt L << C W`), Proposition 21.1
(`(B_0/n^2)^2 << C (1 + L^{3 tau}) L^{-1/2}`), Section 22.6
(`M / (omega n^2) << sqrt C R^{-0.075}`), and Section 25 (noncollinearity, marked
segments, colors). Every row of Goel's table for these sections is in this log, and
every "D enters" of this log falls under a row of his table (this log is finer inside
Section 10). Goel's rows for Sections 7 and 8, and for (2.4) and (2.5), concern
Assertion A.

## Comparison with the readings of 19 December

Opened on 30 December, after everything above was written and the report was drafted.

**What they are.** During the campaign of 18 to 20 December, Sections 9 to 25 were cut
into four segments (9 to 11, 12 to 17, 18 to 22, 23 to 25). Each segment was read line by
line by one session (`../journal/P-audit-sec*.md`), and then again by a second session
that wrote its verdicts before opening the first reader's notes
(`../journal/P2-audit-sec*.md`). Each reader marks the steps of the segment as verified,
meaning re-derived from the text, with one exception: the first reader of Sections 18 to
22 marked the heights of the factors after the Kronecker substitution (lines 5844 to 5851,
Section 20.1) as plausible; the second reader derived the bound, and it is re-derived
above.
Each reader took the other segments and Part I as given. They also tried to build
counterexamples to intermediate statements and ran small numerical tests
(`../code/R/phase11`, `phase20a`, `phase20b`, `phase20c`), which I did not.

**Verdicts.** All eight notes: no error, no gap. Their own estimates that a segment is
correct as written: 0.75 and 0.85 (Sections 9 to 11), 0.80 and 0.83 (12 to 17), 0.65 and
0.80 (18 to 22), 0.85 and 0.85 (23 to 25). My verdict above is the same for every section.

**Constants.** The same on every point:

- The distance hypothesis is used only for the current set, with a power of `L` or `R` to
  spare, never as `D sqrt(L) / n -> 0`. Their lists of places (by line number: 3235, 3309,
  3320 to 3324, 3367, 3474, 3490 to 3491, 3503, 3591, 3715, 3776, 3800; 4251, 5087, 5186 to
  5189; 5541 to 5544, 5551 to 5563, 5583, 6001, 6089, 6200 to 6202, 6224, 6237, 6257, 6278,
  6305, 6662 to 6668; 7111, 7120, 7121, 7364, 7451) are the "D enters" entries of this log
  for Sections 9 to 25. The entries of this log for Sections 2, 5 and 6 are outside their
  segments.
- Proposition 22.1 with its constants: retained `c_ret omega n^2` and first line of (22.2)
  with constant `C_0` give `(c_ret / C_0 - o(1)) n` points (`P-audit-sec18-22.md`,
  headline and section 5; confirmed in `P2-audit-sec18-22.md`, section 4). This is the
  lemma of the report.
- The proportion `0.9 - o(1)` in the small-discriminant case, `1 - o(1)` in the other.
- "10 may be replaced by any K <= 5770 with the same eta" (`P-audit-sec23-25.md`, 3.6 and
  claim (b)), and "eta itself is a free small parameter of Section 25 ... c_0 can be any
  constant below 1" (`P2-audit-part4.md`, 3.3). The referee report of ChatGPT
  (`../sources/chatgpt-referee-report-2026-12-19.txt`, "A proposed refinement of the Price
  input") proposes `eta = a / (10^5 A)` with the cut at `A eta W` and lists the conditions
  to check; they are the ones checked in "The strong forms" above.

**Small points recorded there and not above.** I looked at each place afterwards; they
are as recorded, and none affects a proof.

- Section 9.5: the ball condition is assumed for `u <= 1` and used for squares of side
  `O(u)` with `u <= 2` (lines 3187, 3202). The quantifier on the centre `x` is not stated.
- Lemma 9.1: the large range uses (2.11), valid for `j >= 12`, so `b >= 24`; the bounded
  range covers `2 <= b < 24`.
- Section 14.2, line 4577: the approximate group of Tao's theorem is said to contain the
  identity; Tao's definition does not say so; `H` can be replaced by `H` with the identity
  added.
- Lemma 14.1: the hypothesis `r >= P^{0.8}` (line 4444) is not used.
- Section 15.2, line 4953: "for sufficiently large A and then sufficiently large S" is
  used through a sequence with `A -> infinity`, so `A(b)` is not effective.
- Section 18.2, line 5564: "all orders in the first coordinate"; both coordinates are
  covered because the applications run over all places.
- Section 21.5, line 6247: `rho < a/100` suffices there, while (22.1) needs
  `rho <= a/200`; Section 25 takes `rho < a / 10^9`.
- Lemma 23.3 holds in the regime stated in the paragraph before it (line 6860), which the
  statement does not repeat.
- Section 25.6, lines 7446 to 7456: off `S_0`, a prime ideal of degree one is not fixed by
  `tau` (a fixed unramified prime lies over an inert prime of the fixed field, so its
  degree is even); this is used silently.

**Small points above and not there.** The factor `1/2` in Section 10.2; the reference
"Yu, §4.3" for Yu's Section 3.3; `S^{4D}` against `S^{6D}` in Section 11.2; the sign of
the gamma terms in Lemma 23.1; `O(1)` against `o(W)` in (25.6). The remark on the norm in
(14.3) is in both. The diagonal term at line 7411 (it needs `Y/n <= e^{-19 R^{0.07}}`, not
only `Y < n`) is in the second reader's notes and above.

**Sources.** The earlier readers read at the source: Guth and Katz (Proposition 2.5,
Theorems 2.10 and 4.5), Guth (Theorem 0.3), Yu (Theorem 3.1), Sanders (Theorem 1.1),
Stevens and de Zeeuw (Theorem 4), Murphy et al. (Theorem 4), Tao (Theorem 5.4), Kadiri
(Section 2.1.2), Sutherland (Theorem 12.19, Proposition 12.27) and Dèbes and Walkowiak.
The last two are the ones that could not be reached this time. Not read by them and read
here: Zahl, Sharir and Solomon, Elekes and Sharir, and the form of Szemerédi and Trotter's
theorem in Guth and Katz.

**What this reading adds to those two.** One reader for the whole chain, with the
constants carried across the segments; the tools from Part I (Sections 2, 5, 6, 8.5 and
8.6) re-derived by the same reader; all 14 quoted statements compared; a uniform statement
with its quantifiers, and the Lean statement for it
(`../lean/ArithmeticRigidity/PriceB.lean`: the definition `PriceB` and two deductions from
it, compiled; the statement itself is not proved in Lean). It adds no new kind of evidence:
all three readings are by sessions of Claude.
