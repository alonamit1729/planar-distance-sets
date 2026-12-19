# P2-audit: Price/Astra manuscript, Sections 9 to 11 (second, independent reading)

Object: /tmp/price/src/89-proof.tex (Hexagon 2612.03581v1), TeX Sections 9 `sec:two-motions` (2977-3231),
10 `sec:spread` (3233-3777), 11 `sec:local` (3779-4079). Line numbers refer to that file.
Method: complete line-by-line reading with every inequality re-derived, before opening the first audit
(`P-audit-sec09-11.md`); then comparison. Inputs from Sections 2, 5, 6, 8 (`incidences-1,6,9,11`,
`addition-1..7`, Lemma `thm:affine`, the contraction/Fourier step `degree-5..8`) were read and their
statements checked against the way Sections 9 to 11 use them; their own proofs are outside this segment
(I did re-derive `incidences-11` and the d=2 case of `degree-6..8`, since Section 9/10 lean on them).
External theorems: checked against the statements as I know them; I had no network copy, so theorem
*numbers* (Guth-Katz Prop 2.5 / Thm 2.10, Guth Thm 0.3, Yu Thm 3.1, Sanders Thm 1.1) are confirmed only
through the first audit, which says it checked the PDFs.

## Verdict table

| # | Statement | Lines | Verdict |
|---|---|---|---|
| 9.1 | Projective parameters; duality Re(ad-bc)=0; match lines `b=ax'-conj(a)x`, `d=cx'-conj(c)conj(x)` dual; a line of (z,z') lies in the plane dual to h iff hz=z' (so the plane holds exactly k_h lines); common sources of g,h lie on line(x,y) | 2984-3018 | correct (re-derived; numeric identity check, 0 failures in 2000 random cases) |
| 9.2 | Lemma `thm:two-motions`: M<=R^2 lines, planes of G with <=R lines; pairs at points of multiplicity [b,2b) spanning planes of G number O(R^3+sum k_pi) | 3022-3065 | correct. Steps <= M/(bR), cross pairs O(bM) per step, total O(M^2/R); same-plane pairs ineligible (plane has >bR>R lines); regulus pairs <= one partner per (line, plane of G) so <= sum k_pi; remaining multiplicity <b/2 dominated by cross pairs; >=b/2 by `incidences-11` with cap bR (needs b>=24) giving O(R^3/b^2) points times O(b^2) pairs; bounded b by Guth-Katz 2-rich theorem after padding (padding argument checked: a new line skew to all earlier ones cannot lie in a regulus holding lines of both rulings, and avoids reguli of earlier skew triples) |
| 9.3 | Cut `two-motions-2`: comparisons with k_g<=n/Q, <=B points on line(x,y), <=V points of P_h within C_0/Q of the line: O(n^3(B+log 2V)) | 3069-3134 | correct. Charts bounded (|a| in [1,sqrt2], |b|<=2sqrt2); O(Q^3) cells by the critical-point count (quotient ring dimension <= D^3); zero set: strict-order incidences cost n^2 * O(Q) * n/Q, equal-order lines lie in one tangent plane = plane dual to h, hence <=B lines, cost B*sum k_g; open cells: Lemma 9.2 in the dual space with R=C_1 n/Q, restricted multiplicity of h <= V since |hz-gz|<=C_0/Q and g^{-1}h is the reflection in line(x,y); R^3 * Q^3 = n^3 per dyadic range, plane terms sum k_g = O(n^3) |
| 9.4 | `two-motions-3,4,5` (L^2 bound for strip densities; crowded strips) | 3136-3179 | correct. Kernel O(1/(d+b)), =1/(pi d)+O(b^2/d^3) for d>4b; diagonal 1/(2r)-1/(2a); for d<=4a use (d+r)^delta <= (5a)^delta; region of measure >> r^2 where both x,y and the V strip points lie in the r-strip (needs points in the unit disk, used) |
| 9.5 | Prop `thm:two-motions-2` (`two-motions-7`): under the ball bound exponent 1.35 down to 1/S, comparisons with k_h<=K, k_g<=nF^200/K, <=B collinear: << n^3(B+log F) | 3183-3231 | correct. All parameter checks hold: 1/S<=r<=a, V/(2mr)=F^800/(20C_0)>=F^100, C_0/Q<=eps, 2<=Q<=sqrt n, V<=SF^150<=n/Q (uses S>=F^2950 from F^3000<=K<=SF^50); sums n^3L/F^200 + F^-19 n^3 L = O(n^3). Minor: (two-motions-6) does not say whether x ranges over the plane or over P, and is used for squares of side O(u), u<=2 (constant loss) |
| 10.1 | `spread-2`: log|X| >= 2T - T w^-700 from two same-orientation isometries with contracting difference and a common target Y | 3266-3305 | correct as a reduction to `degree-5,6` in d=2 (I re-derived: area of the intersection, covers of U_iC_X by C_Y and back, D=U_1^{-1}D_0, freezing count exp(O(w^2900)) < e^{w^4000}, Dirichlet kernel < 1/2 at the last j with m_j>=10, density vs volume; errors w^5200+(1+T/w^2000)w^710 = o(T w^-700)) |
| 10.2 | Initial scales, `spread-3` (exponent 1.8 down to exp(-L^0.08)) | 3307-3353 | correct given Lemma `thm:affine`. Checked bR<=K_0, eps << L^-0.175, strip intersections of diameter <= e^{-2CW^4500}, two motions with gap in [e^{-CH_0},e^{-H_0}], cell mass <= n e^{-1.95T}, exponent 1.95/1.01>1.8, F>=e^{1.8W^6000}. Cosmetic: "at most exp(3H_0) arcs" is generous |
| 10.3 | `spread-5`: sum M_xi^2 <~ n^4/R | 3355-3408 | correct given Wolff's circular-mean decay with exponent s/2-eps (s=1.34): I_s <~ W^5 F; A(v)^2 v <= A(v) v^{s-1} v^{-0.009}; Plancherel; bump lower bound; box measure R^-3. This is where 1.35>4/3 is needed |
| 10.4 | Motions with R<=k_g<=n/R^0.48 cost O(n^3) (on P and on whole-cell subsets) | 3410-3467 | correct. M_xi >> n^2 L^-20 min(k/N^2,1/N) in both cases; five terms R^-0.04, R^-0.053, 1/R, R^-0.06, R^-0.48, times F^{O(1)} L |
| 10.5 | Eligible motions for both target orders; common cell-mass range; `spread-8` | 3469-3528 | correct. Case split complete (A_g>L^10 / one multiplicity in [R,n/R^0.48] / both <R via `two-motions-7` with S=K=R); mismatched segments O(n^2 L^-0.2); median deletion O(nW^5 L^-0.1); sum v_i^2 <= O(L^210/m)+O(1/k_g), k_g>=mR^0.10 |
| 10.6 | Popular sums or popular bisector bins for >> |P'|^2 segments | 3530-3600 | correct. The set of admissible sums / bins at g depends only on g (each needs >~m pairs of E x g^{-1}E), not on the swapped motion f, so the double count is legitimate; reversing isometry swapping x,y is a reflection (a glide would have h^2 a nontrivial translation) |
| 10.7 | Bisectors to additive energy, `spread-10`, `spread-11` | 3602-3685 | correct. Heavy strips via 9.4 with r=C_3/R, a=F^{-D_3/2}; d_theta(x) <~ m/R; Cauchy-Schwarz over O(Rm) pairs (theta,x); close pairs and diagonal negligible because m >~ R^1.35; >~m differences with >~m representations |
| 10.8 | BSG piece; many angular arcs; contradiction (Lemma `thm:spread-2`) | 3687-3746 | correct. BSG probabilities (alpha/2 vs alpha/10) and walk count fine; `incidences-6` with J=e^{10H_0}, lambda <~ e^{-1.35H_2} gives O(n^3 H_0) < n^3 sqrt L/W^20; D_0 a similarity of ratio in [~e^{-H_2}, e^{-H_0}], H_2=w^2009<w^2010; hypotheses of 10.1 with w=W^100, T=log R |
| 10.9 | Completion of Prop `thm:spread`; reference-segment remark | 3748-3777 | correct. 1.01*1.35<1.40; removed set meets <=R_j^1.40 cells so Lemma applies; O(W) steps; last factor <=2; min<=N/m<=sqrt N |
| 11.1 | Hypotheses; rectangle bound for S=L from Cauchy-Schwarz; affine action with diagonal unit part, -G_g for swapped target | 3786-3840 | correct (L^0.46>L^0.40; a'u/a is a ratio of unit cross-differences; conj coordinate uses u*conj(u)=1 in K) |
| 11.2 | `local-2` (masses comparable to the median, simultaneously in the depths) | 3863-3897 | correct. <=2S^{C+3D}e^{H^2} label rectangles; the same-first-target-point argument; costs S^{2C}(n^3 L S^{-D/4}+n^3 e^{H^2}S^{4D}/K_0); 4S^-0.005 and 2S^-0.005 |
| 11.3 | `local-3`, choice of depths, `local-4`, joint depth | 3899-3959 | correct given `incidences-9`. Parts = target digit minus prescribed residue times source digit (constant on a motion within a parent pair); setting 1 by the alphabet bound; setting 2 with <=S^{2(6D+C+3)} residue multipliers and child fraction <=e^-2H; joint median >=e^{-10bH} |
| 11.4 | Popular sums; Prop `thm:local` (`local-1`) | 3961-4021 | correct. `local-5`; tau'=tau+G_g s; <=rS^{23D} candidates; unpopular cost k_g^2 S^{-30.5D}; <=rS^{112D} popular sums; X-X, Y-Y, X+Y, X-Y |
| 11.5 | `local-6`, projected sums, `local-7`, first-residue comparability | 4024-4079 | correct (fibre injection into X-X or Y-X; second-moment choice of g_0; Ruzsa triangle through U_g cap U_{g_0}) |

No statement in the segment received "gap" or "wrong". What each section delivers matches its later uses
(checked at 3250, 3487, 3772, 4107-4146, 4767-4793, 4837, 5085, 5164, 5187, 6199, 7362, 7902, 7910,
7958, 8143, 8186-8187, 8292): e.g. 5085 and 5164 need `two-motions-7` with S=sqrt n, K=sqrt n F^50, exactly
what Prop `thm:spread` licenses; 8186 uses K=n^{1/10}, F=e^{T^2}+L^100, inside the stated ranges;
4118 uses the 3H projection bound of Prop `thm:local`; 7902 supplies the rectangle bound with exp(T^200)
= exp(H^20) rectangles.

## Counterexample attempts

- `code/R/phase20a/kg_kh_test.py` (python3, about 3 minutes): uniformly sampled comparisons on patches of
  Z[i], Z[omega], Z[sqrt(-2)], a non-principal ideal lattice of Q(sqrt(-23)) (no reflection symmetry, class of
  order 3), a regular n-gon and two parallel lines. In all cases max(k_g,k_h) <= sqrt(n)/2 with <=10 collinear
  points occurs for 0 of 400 samples; median k_g k_h/n is between 1.5 and 4.2, minimum 0.14. This matches the
  arithmetic: for (w)=a b, (w')=a b' of equal norm, den(u) and den(u') split the primes of N(w) between them,
  so k_g k_h ~ n^2/N(w) >~ n. Prop 9.5 is not violated and is sharp up to the log F window.
- Lemma 9.2: tried lines in one plane (ineligible, > R lines), lines in a regulus (at most two per plane),
  pencils through a point (multiplicity outside [b,2b) unless counted): no violation.
- 10.4 without the distance hypothesis: P = fine lattice restricted to R^1.41 coarse cells; heuristic count of
  motions with k_g ~ n R^-0.59/q gives sum k_g^2 ~ n^3 R^-0.59 per range: consistent.
- Section 11: fibre and sumset claims are elementary identities; setting 2 forces B_rho off the residue of
  A_rho, consistent with the unit cross-difference requirement.

## Comparison with the first reader (`P-audit-sec09-11.md`)

The first audit found no errors and no open gaps; it listed five presentational imprecisions and three
"riskiest steps". My independent verdicts agree statement by statement.

- (a) u<=1 versus squares of side O(u): confirmed, harmless (cover by O(1) balls; trivial for u>1).
- (b) A_g, k_g computed on the current P': confirmed; the text says so at 3414-3415 and 3514-3515.
- (c) L^-0.20 versus L^-0.10: confirmed, harmless (the weaker one includes rich lines).
- (d) "mass" in units of n: confirmed.
- (e) thresholds: confirmed and sharpened. R>=exp(L^0.04) must exceed F^3000 = exp(3000 W^6100), which needs
  log log n >~ 2*10^6; log R >= w^6000 = W^600000 in 10.8 needs log log n >~ 3*10^8. The proposition is
  empty for any n one can write down. No effect on correctness.
- Risk 1 (10.1 + 10.8 transplant of the contraction argument): resolved. Common Y: D_0 C_X lies in
  U_1C_X - U_2C_X, covered by e^{O(h)} translates of 2C_Y, hence of C_Y, hence of U_1C_X. Parameter regime:
  only kappa=h/100, T>=w^6000, T<=L, delta<=e^{-w^6000} and the three bullets are used, all met with
  w=W^100, T=log R.
- Risk 2 (cut): resolved, see row 9.3. The point the first audit states briefly and I checked in full: the
  bound "restricted multiplicity <= V" needs every selected dual line through h to come from a motion of the
  same cell as g, which holds because the selected lines are exactly those meeting that cell.
- Risk 3 (11.2-11.3): resolved, see rows 11.2, 11.3. `addition-4` needs only total mass <=1 per side and
  bounded cell degree, both present; simultaneity follows from choosing a failing depth system per rectangle.

Missed by the first reader (all minor, none changes a verdict):
1. Lemma 9.2 as written uses the manuscript's own `incidences-11` (valid for j>=12, so b>=24), not
   Guth-Katz Thm 4.5; the bounded-b branch therefore covers 2<=b<24.
2. In 10.6 the legitimacy of the double count rests on the candidate set depending on g alone; the text does
   not say this, but it is true.
3. "Angular separation at least e^{-H_2}" in 10.8 holds only up to a constant (non-adjacent arcs of
   comparable length); absorbed by H_2=w^2009 < w^2010.
4. The quantifier on x in (two-motions-6) and (spread-1) is unstated (plane or P); either reading works.
5. The first audit's script path is in /tmp; a reproducible version is now in `code/R/phase20a/`.

## Probabilities (this segment, conditional on Sections 2, 5, 6, 8 and the cited theorems)

- Correct as written, up to the imprecisions above: 0.85 (two independent complete readings, no doubt left
  open; residual risk is the density of implicit constants in 10.1/10.8 and 11.2-11.4).
- Correct up to locally repairable gaps: 0.95.

## Consequences if the worst gap were real

Candidates for "worst": the cut 9.3 (hence Prop 9.5), or the transplant 10.1/10.8 (hence Prop `thm:spread`).
- Assertion A (degree, Prop `thm:degree`, Section 8): unaffected. It is proved before this segment and uses
  nothing from Sections 9 to 11.
- Assertion B / B' (first box): would be lost as proved. It uses Prop `thm:spread` and `two-motions-7` in the
  unrestricted range of Section 14 (5085, 5164: "some motion has k_g > sqrt n F^50"), the reference-segment
  remark at 7362, and Section 11 with S=L throughout Sections 12 to 17. A failure of Section 11 alone
  (Prop `thm:local`) would also remove the residue tests of Section 12 and everything built on them.
  The distance hypothesis enters the segment only as "n^4/D beats n^3 L^{0.1..0.15}" or "a line has <= D+1
  points", so the segment serves B'[c_1,c_0] with any constant: nothing here needs D sqrt L/n -> 0.
- Assertion C (improvement of a box): depends on Prop 9.5 through the rectangle bound (8186-8187, with the
  ball bound supplied by the box sieve, not by Section 10) and on Section 11 with S=T^G (8292). It does not
  depend on Prop `thm:spread`. So a gap in Section 10 alone leaves C intact; a gap in 9.3/9.5 or in
  Section 11 breaks C as well as B.
