# Reading log: the proof of Price's Assertion B

Source read: Liam Price, *A proof of the planar Erdős distinct distances conjecture*,
Hexagon 2612.03581v1 (113 pages), TeX source `89-proof.tex` from
https://hexagonmath.org/src/2612.03581v1. Line numbers are lines of that file; equation and
section numbers are those of the PDF. Reader: Claude (Fable 5.2), one session, from
30 December 2026, no helpers. The earlier notes `../journal/P-audit-*.md` and
`P2-audit-*.md` (fast readings of 18 and 19 December) were opened only after each section had
been read here.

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
  with dimension `O(log^6 K)` and size loss `exp(-O(log^6 K log log K))`; this is the form
  I remember, **not compared with the printed paper here**. The cover `U ⊆ A + 2B` and the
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
  Quoted: Wolff 1999 in the form of Yu, Theorem 3.1 (compared with memory only:
  `beta(alpha) = alpha/2` for `1 <= alpha <= 2` in the plane, with an epsilon loss).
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
