# P-audit: Price/Astra manuscript, Part II first half (§9 two-motions, §10 spread, §11 local)

Referee notes, written progressively. Source: /tmp/price/src/89-proof.tex (line numbers refer to it).
Verdict key: VERIFIED (re-derived), PLAUSIBLE, GAP, ERROR.

## §9 Two motions of opposite orientations (lines 2977-3231)

### What it proves
Setting: P has <= n points (n is only a reference upper bound). A comparison (x,y,x',y') has a direct motion g
and a unique reversing isometry h with x->x', y->y'. k_g, k_h = number of matches.

- Lemma thm:two-motions (3022): M <= R^2 lines in RP^3, family G of planes each with <= R of the lines.
  At points on [b,2b) lines (2<=b<=R), #ordered pairs of lines spanning a plane of G is O(R^3 + sum_{pi in G} k_pi).
- (two-motions-2) (3069-3134): P in unit disk; comparisons with k_g <= n/Q, <= B points of P on line(x,y), and
  <= V sources of h within C0/Q of line(x,y): at most O(n^3 (B + log 2V)).
- (two-motions-3..5) (3136-3179): L^2 estimate for strip densities f_r (Radon-type), giving a bound for the number
  of pairs of E whose strip of width eps has >= V points.
- Prop thm:two-motions-2 (3183): if |P cap B(x,u)| <= n F u^{1.35} for 1/S <= u <= 1 (S <= sqrt n, F >= L^100,
  F^3000 <= K <= S F^50) then #{comparisons: k_h <= K, k_g <= n F^200/K, line(x,y) has <= B points}
  << n^3 (B + log F). Orientations interchangeable; valid on subsets with same reference parameters.

Used later: §10.5 (3487), §10.9 (3772), §14 (4837), 6199, 7910, 8143, 8186-8187 (with F=e^{T^2}+L^100,
K=n^{1/10}).

### Line-by-line
- 2986-3018 (projective parametrisation, duality): VERIFIED. g(z)=(conj(a) z+b)/a, h(z)=(conj(c) conj(z)+d)/c;
  agreement equation 2i Im(conj(a) c z) = ad-bc re-derived; Re(ad-bc) is a nondegenerate real bilinear form on
  R^4 x R^4; the match lines b=ax'-conj(a)x and d=cx'-conj(c)conj(x) are 2-dim real subspaces, mutually dual by
  dimension. Rich-motion bound for reversing motions via P u reflect(P) (size 2n): fine.
- Lemma thm:two-motions (3022-3065): VERIFIED. Removal of planes/reguli with > bR current lines: at most M/(bR)
  steps, each costs O(bM) cross pairs -> O(M^2/R)=O(R^3). Pairs removed together in a plane: that plane has
  > R lines so is not in G. In a regulus: a plane section is a conic so <= 2 lines of a plane, charge to
  sum k_pi. Remaining lines: plane/regulus occupancy <= bR; k-rich bound (GK Thm 4.5 form, no regulus
  hypothesis needed for k>=3) gives O(R^3/b^2) points, times O(b^2) pairs. Small b: GK Thm 2.10 after padding to
  N^2 lines: fine.
- (two-motions-2), 3069-3134: VERIFIED modulo Guth's partitioning theorem for varieties (lines in R^3, degree D:
  each cell meets O(n^2/D^2) lines). Cell count O(Q^3) by the perturbation/critical-point argument: correct
  (quotient ring by gradient ideal has dimension <= D^3). Boundary treatment by order of vanishing: correct;
  uses k_g <= n/Q (cost n^2 * O(Q) * n/Q) and the bound B on collinear points (tangent-plane lines all have
  sources on line(x,y)). Cell argument in the dual space: planes dual to assigned g contain exactly k_g <= R
  selected dual lines; restricted multiplicity at h is <= V because g^{-1}h is the reflection in line(x,y);
  sum over O(Q^3) cells of (n/Q)^3 is n^3 per dyadic range. OK.
- (two-motions-3), 3146-3160: VERIFIED (kernel 1/(pi d)+O(b^2/d^3) for d>4b; cancellation for d>4a).
- (two-motions-4), (two-motions-5): VERIFIED.
- Prop thm:two-motions-2 proof 3198-3231: VERIFIED. Checked: close-pair bound n^3 L F u^{1.35} (sum over pairs
  of squares of L (bc)^{3/2}, sum b^{3/2} <= n (nFu^{1.35})^{1/2}); parameter checks 1/S <= r <= a,
  V/(2mr) >= 1/a, C0/Q <= eps, Q>=2, V <= n/Q; final sum n^3 L F^{-200} + n^3 L F^{-19} <= n^3 by F >= L^100.
- Sanity (square lattice): typical comparison at norm N has k_g ~ n/den(u), k_h ~ n/den(w) with
  den(u) den(w) ~ rad_split(N) <~ n, so k_g k_h >~ n; the proposition's exceptional set
  {k_h<=K, k_g<=nF^200/K} is then a window of log-width O(log F) in k_h, containing O(n^3 log F) comparisons:
  the stated bound is sharp there. Good sign.
- D(P) does NOT enter §9 at all (pure incidence geometry + the spread hypothesis (two-motions-6)).

## §10 Spatial spread to scale n^{-1/2} (lines 3233-3777)

### What it proves
Prop thm:spread (3242): if D(P) <= n/sqrt(L) (n large), F = exp(W^6100): after a direct similarity a subset
P_sub of size n(1-O(W^-4)) lies in the unit disk and |P_sub cap B(x,r)| <= n F r^{1.35} for n^{-1/2} <= r <= 1.
Hence Prop thm:two-motions-2 applies on every subset with S = sqrt n, K = sqrt n F^50: all but
O(n^3 (B+log F)) comparisons (off lines with > B points) have max(k_g,k_h) > sqrt(n) F^50.
Used: §14 (4782-4793, 5085, 5164, 5187), 7362, 7958.

Structure: (10.1) restatement of the contraction/Fourier argument of §7.5-7.6 in the plane; (10.2) initial
scales r >= exp(-L^0.08) with exponent 1.8, from Lemma thm:affine (Part I); (10.3-10.8) Lemma thm:spread-2:
impossible to have n/W^5 <= |P| <= n, |Delta(P)| <= n/sqrt L, ball bound exponent 1.35 down to 1/R and
<= R^{1.41} occupied cells at scale 1/R (exp(L^0.04) <= R <= sqrt n); (10.9) induction over O(L) dyadic scales
removing overpopulated cells.

### Line-by-line
- 10.1 (3266-3305), eq (spread-2): VERIFIED as a reduction to §7.5-7.6 (I re-derived the 2-dim case: for two
  isometries of the same orientation D = U_1^{-1}(U_1-U_2) is multiplication by a complex scalar of modulus in
  [e^{-w^2010}, e^{-H_0}]; covering of D C_X by e^{O(h)} translates of C_X through the common set Y; Sanders'
  Bogolyubov-Ruzsa with kappa = h/100 gives rank and cover count <= w^700; long generators; Dirichlet-kernel
  decay 2^{-p}; density vs volume). Error terms w^5200 + (1+T/w^2000) w^710 = o(T w^-700) for T >= w^6000: ok.
- 10.2 (3307-3353): VERIFIED given Lemma thm:affine and §5.3-5.4 of Part I. Checks: label count e^{O(T)} with
  T <= L^0.08 fits bR <= K_0 = exp(L^0.15); T_grid = L^1000 >= (10LBb)^100; exceptional fraction
  eps << sqrt(L^0.15/sqrt L); strips argument (two strips at angle >= e^{-2CW^3} of width e^{-W^5000} meet in
  a disk of radius e^{-2CW^4500}; e^{2W^4000} such disks hold < n e^{-6h} points); two retained motions in an
  arc of length e^{-H_0} with gap >= e^{-CH_0}; conclusion cell mass <= n L^{O(1)} e^{-2T+T W^-700}
  <= n e^{-1.95T}; O(W) scales with ratio 1.01 give exponent 1.95/1.01 > 1.8.
  D(P) enters: (i) through Lemma thm:affine (hypothesis D <= n/sqrt L); (ii) "there remain >> n^3 sqrt L
  comparisons by Cauchy-Schwarz in length" (3323); (iii) the extraction (addition-7), whose exceptional
  fraction is eps << sqrt((1+N/n^3)/sqrt L). All three are of the form n^4/D >= n^3 sqrt L versus losses
  n^3 L^{0.15}. They hold for D <= C n/sqrt L with ANY constant C (indeed for D <= n L^{-0.2});
  no smallness of epsilon = D sqrt L/n is used.
  Remark: "n large" here means W^4500 <= L^0.01 etc., i.e. n >= exp(exp(10^7))-type thresholds.
- 10.3 (3355-3408), eq (spread-5) sum M_xi^2 <~ n^4/R: VERIFIED given Wolff's circular-mean decay
  (exponent s/2 - eps for 1 <= s <= 2). Checked: I_{1.34}(nu) <~ 1 from the ball bound (uses |P| >= n/W^5 so
  nu(B(x,u)) <= W^5 F u^{1.35}) and density <~ R^{0.65} below 1/R; int A^2 v dv <= I_s int A v^{0.331} dv
  <= I_s int A v^{s-1} dv << I_s^2 since 0.331 < 0.34; Plancherel identity; M_xi R^2/n^2 lower bound.
- 10.4 (3410-3467), motions with R <= k_g <= n/R^{0.48} cost O(n^3): VERIFIED. Recomputed all five terms:
  R^{-0.04}, R^{-0.053}, 1/R, R^{-0.06} (using N^2/(nR) <= R^{-0.16} and kN/(nR) <= R^{-0.06}), R^{-0.48},
  times F^{O(1)} = R^{o(1)} (R >= exp(L^0.04)), times O(L) ranges. M_xi lower bound
  n^2 L^-20 min(k/N^2, 1/N): ok.
- 10.5 (3469-3528): VERIFIED. Rich lines: uses "no line has more than n/sqrt L + 1 points" (D enters) and
  Szemeredi-Trotter. Eligibility requirement costs O(n^3 L^0.10): case split (some motion in the excluded
  middle range / A_g > L^10 / both multiplicities < R, the last by (two-motions-7) with S=K=R) is complete.
  "family with all matches excluded has size O(n^2 L^-0.20)": |F|^2/D <= n^3 L^0.10 (D enters, form
  D <= n/sqrt L; any constant works). Common mass range, median, (spread-8): re-derived.
- 10.6 (3530-3600), popular sums or popular bisectors: VERIFIED. g^{-1}f swaps x,y so is the half-turn about
  the midpoint or the reflection in the perpendicular bisector; at fixed g the number of possible
  representative sums / bisector bins is <~ m by double counting pairs of E x g^{-1}E (each possible value
  uses >~ m pairs, each pair allows O(1), resp. F^{O(1)}, values; exponents independent of D_1); bad pairs
  <~ m^2 F^{-D_1}; cost k_g^2 F^{-D_1/2} by Cauchy-Schwarz with sum v_i^2 <~ 1/m. D enters only through
  §10.5 (family with all comparisons excluded is small).
- 10.7 (3602-3685), bisectors -> additive energy: VERIFIED. Heavy-strip removal via (two-motions-3..5) with
  r = C_3/R, a = F^{-D_3/2}: diagonal R/|E| <~ R^{-0.35}, off-diagonal F^{-D_3/10}. (spread-10) by
  Cauchy-Schwarz over <~ Rm pairs (theta,x). Close pairs |y-y'| < F^{-D_5} and the diagonal are negligible
  because m >~ R^{1.35} >> R. Popular differences: >~ m^2/R bin triples, each exact difference arises from
  <~ m/R triples, so >~ m differences with >~ m representations: E(E) >~ m^3.
- 10.8 (3687-3746): VERIFIED. BSG sketch is the standard one (checked the probabilities alpha/2 vs alpha/10
  and the walk count). Pieces: <~ 1 pieces of size ~ m and difference set <~ m. Angular spread: if <= e^{10H_0}
  arcs of mesh e^{-H_2} were occupied, (incidences-6) with J_1 <= e^{10H_0}, J_2 = O(1),
  lambda <~ e^{-1.35H_2} gives O(n^3 H_0) comparisons, against >> n^3 sqrt(L)/W^20 (D enters: Cauchy-Schwarz
  on P' with |P'| >= n/(4W^5)). Two motions with gap in [e^{-H_2}, e^{-H_0}] in one piece pair; hypotheses of
  10.1 with w = W^100, T = log R (needs log R >= w^6000 = W^600000: true for R >= exp(L^0.04), n huge);
  conclusion |X| >= R^{2-o(1)} contradicts |X| <~ R^{1.42}.
- 10.9 (3748-3777): VERIFIED. 1.01 * 1.35 = 1.3635 <= 1.40; removed set at step j meets <= R_j^{1.40} cells so
  has < n/W^5 points by the Lemma; O(W) steps -> loss O(n/W^4). Final paragraph (reference segments):
  min <= N/m <= sqrt N, sum_l sqrt(N_l) <= sqrt(D * n^3 L^0.1) = n^2 L^-0.2 (D enters).
- Sanity checks. (a) Lattice discs (Z[i], Z[omega]) and cut-and-project sets are uniformly 2-dimensional at
  all scales >= n^{-1/2}: conclusion (spread-1) holds with exponent 2. (b) Candidate counterexample to Lemma
  thm:spread-2: P = Lambda cap (A + [0,1/R]^2), A a coarse lattice of spacing R^{-0.705} (R^{1.41} cells,
  ball exponent ok). Then P-P is a union of squares of side 2/R around the coarse lattice, and since
  consecutive lengths |a| of coarse-lattice vectors are R^{-1.41} << 1/R apart, the annuli cover all radii:
  D(P) ~ n R^{0.59}/sqrt L >> n/sqrt L. So the Lemma is consistent with this example. (c) Regular n-gon:
  D = n/2 > n/sqrt L, hypothesis fails. Union of two lattices in general position: D too large; commensurable
  ones are again uniformly spread.
- Where D(P) enters §10 (complete list): 3235 hypothesis D <= n/sqrt L; 3309 (Lemma thm:affine, Part I);
  3320-3324 (extraction and ">> n^3 sqrt L comparisons"); 3367 (|Delta(P)| <= n/sqrt L for the subset, with
  |P| >= n/W^5, so the relative constant is up to W^5 * and this is tolerated); 3474 (line bound);
  3490-3491, 3503, 3591 (Cauchy-Schwarz: family with all comparisons excluded is O(n^2 L^-0.2));
  3715 (>> n^3 sqrt L / W^20 comparisons); 3776 (reference segments). In every instance the form is
  "n^4/D >= n^3 sqrt L beats a loss n^3 L^{0.10..0.15} or n^3 W^{O(1)}": NO use of epsilon -> 0, and any
  D <= C n/sqrt L (indeed D <= n L^{-0.3}) suffices. Not dependent on field degree d at all (no field in §10).

## §11 Local coordinates and addition (lines 3779-4079)

### What it proves
Setting (11.1): P in a conjugation-stable number field K; S -> infinity, S <= L, w = log S, H <= L^0.005 with
w^C = o(H); K_0 = exp(L^0.15). Hypothesis ("rectangle bound"): any union of <= exp(H^20) disjoint rectangles
A x B in P^2 whose nonzero segments have area >= S^-0.02 contains > n^3 L S^-0.60 comparisons.
Local data: b >= 1 scalar coordinates z or conj(z) at finite places; <= S^C disjoint rectangles of total area
>= S^-0.002, each with its own affine normalisation making both sides integral and all cross-differences
units. Then the direct motion between equal-length segments of two rectangles acts on the coordinates by an
affine map with diagonal unit linear part G_g (and -G_g for the swapped target), hence bijectively on labels
mod pi^h. Setting 1: residue fields of size <= e^{sqrt H}. Setting 2: one coordinate, arbitrary residue
field, first sides have constant first residue.
- Prop thm:local (3842): on rectangles of (1-o(1)) of the area there are positive depths and (1-o(1))-subsets of
  the sides whose label sets X, Y satisfy log|X| <= O_b(H), |X-X|, |X-Y|, |Y-Y| <= S^{O_C(1)}|X|, label masses
  within S^{O_C(1)} of 1/|X|, and every one-coordinate projection of X has log-size >= 3H.
- (local-3): child-fraction incidence bound sum l_g^2 << n^3 (L sqrt(lambda) + K_0^{-1/4}).
- (local-6): fibres of any additive projection have mass <= S^{O_C(1)}/|pi X|; projected sumsets small.
- (local-7): a rectangle pair, a family M of >= n^3 L S^{-O_C(1)} comparisons and a reference motion g_0 with
  |X - G_{g_0}^{-1} G_g X| <= S^{O_C(1)} |X| for all in-order motions g of M; first-residue projections of X_rho
  and X_rho' comparable.
Used by: §12 (4083-4240), §13 (4246), §14 (4767), §15 (5203), 7902, 8292.

### Line-by-line
- 3800: rectangle bound for S = L from Cauchy-Schwarz: (S^-0.02 n^2)^2/D >= n^3 L^0.46 > n^3 L^0.40. VERIFIED.
  THIS IS THE ONLY PLACE D(P) ENTERS §11. It needs only D < n L^{-0.44}; any D <= C n/sqrt L works.
  In the second use (S = T^G) the rectangle bound comes from Prop thm:rectangles (outside this segment).
- 3803-3806 (middle range costs n^3 L^0.15 <= n^3 L S^-0.85; (incidences-6) with J <= exp(H^19)): VERIFIED.
- 3818-3828 (affine unit action, swapped order -G_g, integrality of constants): VERIFIED (a' u / a is a unit
  because both cross-differences are units; conj coordinate uses conj(u) = 1/u).
- 11.2 (3863-3897), (local-2): VERIFIED. Bad segments form <= 2 S^{C+3D} e^{H^2} label rectangles; in a
  comparison of bad segments the common first target point has mass off by > S^D from one source endpoint,
  with larger mass >= v S^-4D; costs n^3 L S^{-D/4} and n^3 e^{H^2} S^{4D}/K_0 per (rectangle pair, side
  pair); the median comparison gives 4 S^-0.005 and 2 S^-0.005. The reuse of (addition-4,5) for arbitrary
  sides needs only total mass <= 1 and the partial bijection: checked against the proofs at 1839-1858.
- 11.3 (3899-3959): (local-3) VERIFIED against (incidences-9) (parts = level sets of target digit minus
  prescribed residue of G times source digit; each part <= lambda * |parent_i| * |target parent_j|).
  Existence of the last depth, monotonicity of the median in the depth: fine. (local-4) in setting 1:
  VERIFIED (children of comparable parents with mass < e^-8H have total mass <= e^{4H} S^{6D} e^{sqrt H - 8H}).
  Setting 2: VERIFIED (at most S^{2(6D+C+3)} first-residue multipliers since first sides are constant and
  second sides sit in <= S^{6D+C+3} first labels; child fraction <= e^{-3H} S^{6D}; cost n^3 L e^{-H/2}
  S^{O_C(1)} contradicts the rectangle bound applied to >= S^-0.01/3 area). Joint depth median >= e^{-10bH}.
- 11.4 (3961-4021), popular sums: VERIFIED. (local-5) sum v_i^2 <= S^{8D}/r; >= r S^-10D label pairs; swapped
  translation t' = t + G_g s determines s; <= r S^{23D} candidate sums; unpopular candidates use
  <= r^2 S^-77D pairs, cost k_g^2 S^{-30.5D}; unpopular area < S^-0.02; <= r S^{112D} popular sums; X-X, Y-Y,
  X+Y bounds via common partners (three sums popular with probability >= 0.79); X-Y via covering+Plunnecke.
- 11.5 (4024-4079): VERIFIED. Fibre bound |Phi| |pi X| <= |X-X|; projections of sumsets by adding a largest
  fibre; occupied first-residue projections of source and target correspond bijectively under the affine unit
  map; (local-7) by Cauchy-Schwarz on E|U_g cap U_g'| and the Ruzsa triangle inequality through the
  intersection.
- Uniformity in the field degree d: nothing in §11 depends on d or on the discriminant; constants depend on C
  and (through absorbed factors) on b, which is FIXED. If a later section lets b grow with d (b up to 100 W^2)
  the O_b(H) and "absorbed by one power of S" claims must be rechecked there (in §14, line 4767, b is fixed).
- Sanity: for P a disc of Z[i] or Z[omega] and a split prime p, coordinates (z, conj z) at a prime above p give
  labels in the full group O/p^h; X is (a coset of) a subgroup-like set with doubling O(1): consistent with
  (local-1). For p > n no rectangle with constant first residue has area >= S^{-C-3} (a residue class mod a
  degree-one prime of norm p is a sublattice with minimum >= sqrt p), so setting 2 is vacuous there, as the
  proof of (local-4) predicts.

## External citations checked (all exist and say what is claimed)
- Guth-Katz, arXiv:1011.4105v3: Prop 2.5 (|G_k(P)| << N^3 k^-2), Thm 2.10 (N^2 lines, <= N per plane, O(N) per
  regulus => O(N^3) intersection points), Thm 4.5 (k-rich points with plane cap B). Confirmed from the PDF.
- Guth, "Polynomial partitioning for a set of varieties", arXiv:1410.8871v2, Thm 0.3: confirmed
  (each component meets <= C D^{k-n} |Gamma| varieties; lines in R^3: D^-2).
- Wolff (IMRN 1999) as stated in Yu, Glasg. Math. J. 63 (2021) = arXiv:1810.00987, Thm 3.1: confirmed,
  gamma_s = (n+2s-2)/4 = s/2 for n = 2, 1 <= s <= 2, bound C(n,s,eps) R^{eps-gamma_s} I_s(mu); Riesz energy
  formula in §3.3 there.
- Sanders, arXiv:1011.0107v2, Thm 1.1: confirmed (d(K) = O(log^6 2K), h(K) = O(log^6 2K log 2 log 2K)).
- Sharir-Solomon SoCG 2015 Thm 1, Elekes-Sharir, Szemeredi-Trotter: used only in Part I sections; standard.

## Numerical sanity check (script /tmp/audit_scripts/kgkh.py, 60 x 60 grid, 400 sampled comparisons)
k_g k_h / n quantiles (1%, 5%, 25%, 50%, 75%, 95%) = 0.53, 0.82, 1.59, 2.57, 11.3, 636;
max(k_g,k_h)/sqrt n quantiles = 0.93, 3.2, 28.9, 44, 51, 58. So on the lattice k_g k_h >~ n/2 essentially
always, matching Prop thm:two-motions-2 (exceptional set = window of bounded log-width in k_h).

## Overall assessment of the segment
- ERRORS: none found.
- GAPS: none that I could not close. Presentation-level imprecisions only:
  (a) 3187 vs 3202: hypothesis (two-motions-6) is stated for u <= 1 and used for squares of side O(u), u <= 2
      (trivial for u > 1, constant loss otherwise);
  (b) 3414-3428, 3482: A_g and k_g are computed on the current P', which is said only in passing;
  (c) 3491 / 3503 / 3591: exponents L^-0.20 and L^-0.10 are both used for "small family" (the latter includes
      rich lines); harmless;
  (d) 4028-4030: "as a mass" is in units of n (not of the side);
  (e) "n sufficiently large" hides thresholds such as W^4500 <= L^0.01, W^600000 <= L^0.04, i.e.
      log log n >~ 10^7-10^8. Fine for an asymptotic theorem, but the Proposition says nothing for any
      n of practical size.
- Dependence on Part I (taken as audited): Lemma thm:affine and (affine-2); §5.1-5.4 ((addition-1..7), motion
  tests); §7.5-7.6 (contraction + Fourier argument, re-derived here in dimension 2); (incidences-1,2,6,9,11).
- Where the distance hypothesis enters the segment: §9 nowhere; §10 at 3235, 3309, 3320-3324, 3367, 3474,
  3490-3491, 3503, 3591, 3715, 3776; §11 at 3800 only. Always in the form "Cauchy-Schwarz gives
  >= (area)^2 n^4/D >= n^3 sqrt(L) x (small power loss), which exceeds an incidence bound of size
  n^3 L^{0.1..0.15} or n^3 L S^-0.6", or "a line has <= D+1 points". Never as epsilon -> 0. Everything in
  §§9-11 goes through verbatim for D(P) <= C n/sqrt(L) with any fixed C (tightest: D < n L^{-0.44} at 3800).
  Consequence for the campaign: the §§9-11 inputs to B'[c1,c0] and C_theta hold with any c1, theta <= 1;
  the spread proposition costs only a fraction O(W^-4) of the points.
- Probabilities (my segment only, conditional on Part I): correct as written (up to the imprecisions above)
  0.75; correct up to repairable gaps 0.92.
- Three riskiest steps:
  1. §10.1 + §10.8 (3284-3305, 3721-3745): transplant of the §7.5-7.6 contraction/Fourier argument to a new
     parameter regime (w = W^100, T = log R up to (1/2) log n, common target set Y different from X), with
     many implicit e^{O(h)} constants and thresholds.
  2. (two-motions-2), 3069-3134: polynomial partitioning of the motion space, treatment of motions on the
     zero set by order of vanishing, and the application of Lemma thm:two-motions in the dual space with
     "restricted multiplicity" <= V.
  3. §11.2-11.3 (3863-3959): simultaneous choice of depths, reuse of (addition-4,5) with labels read at
     source depths on arbitrary sides, and setting 2 with arbitrary residue fields ((local-4)).
