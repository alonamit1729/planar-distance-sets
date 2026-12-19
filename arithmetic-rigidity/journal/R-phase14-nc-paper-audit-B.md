# R, phase 14: audit B of `paper/dense-subsets-nc.tex`, Sections 6 to 12

Referee B, 19 December 2026. Object: `paper/dense-subsets-nc.tex` (2937 lines). My half: Sections 6 to 12
(lines 1607 to 2797), taking Sections 3 to 5 (Theorem 3.2 / Lemma 3.10 norms by type, Lemmas 4.1, 4.2, Lemma R,
counting lemma, Lemma X) as given, and the lemmas of the CM paper that are cited by number as given (they were
audited in `R-phase12-ms-cm-audit.md`). The paper was not edited. Code and logs: `code/R/phase14b/`.

## 1. Verdict

No error and no gap found in Sections 6 to 12. Every step where the CM proof used a finite fibre or a bounded
`r(nu)` is replaced by an argument that I re-derived and that holds. The attempt to break the theorem (a dense
subset with fewer than `m_K |S|/sqrt(log|S|)` distances) failed, in theory and numerically: nothing is below the
diamond, and the diamond's limit is `2 m_K`.

Probabilities: MS_nc true as stated: **0.93**. Proof of Sections 6 to 12 complete, given Sections 3 to 5 and the
cited lemmas of the CM paper: **0.88**. (The residual risk is mostly in what I was told to take as given: Lemma R
by transfer, Theorem 3.2, and the transfers of [DSCM] Lemma 7.2, Proposition 6.7 Steps 2, 3, 5, 7, Theorem 6.3.)

## 2. Statement by statement

| Statement (lines) | Verdict | What I checked |
|---|---|---|
| Lemma 6.1 identity (1622 to 1642) | correct | `T_nu = sum_{d in Phi_nu} (1_S*1_{-S})(d)`, support in `B(2R)`, so truncation of the infinite fibre at `3R` is exact; (b) is the orbit count with `c=3`; (c) |
| Lemma 6.2 reduction (1654 to 1686) | correct | support of `F_mu * F_mu~` in `B(3R)` needs `supp mu` in `B(R/2)`; major arcs: `eps * L_3 r_* * |S|`; minor arcs: `e_nu`, summed with weights `1/r_*` by (ii) and Parseval. The bound `|S_nu| <= L_3(eta_0) r_*(nu)` is used only for types in `T_9^{eta_0}`: this is where the unbounded factor `prod(1+log(9/|t_rho|))` is cut, and it is cut correctly |
| Theorem E (1690 to 1884) | correct | Step 1: `S_nu = 2^{|T|} sum_y G_m`, non-zero terms have `y in P_m`; orbit bound (7.1) with `|N(y/Y^m)_rho| >= eta_0/c_1`, so `L'` is independent of the window. Step 2: pairs `(m, nu_2)` inject into norms of type in `T_{c_1}`, counted by (5.5). Step 3: majorant `W <= 2^{|G|^2} E rho_Q`; the inequality `(1+1/p)(1-1/p)^2 <= 1-1/p+1/(2p^2)`; box intersection: both cut-offs are centred boxes, `Y^{x,x'} <= Y^m` by (4.2), bounds (7.5) (re-derived, `prod 3^{n_sigma} = 9^g`); `z = x^{gamma_1} <= x(Y^{x,x'})^{2 gamma_1}` under the stated lower bound for `x`; `f_a(t)(b)` contained in `f_a(t/b)` so `N f_a(t/b) <= Q_1 N_+`; `|eta_sigma / sigma b| <= K/R_sigma`. Step 5: `eps_1` is chosen from window-independent constants, then the window, then `Q, K, x_0`: not circular |
| Lemma 8.1 two sets (1902 to 1947) | correct | (b): re-derived. With `|A| >= |B|` (projections), a section `W'_{x*}` of length `>= (1-eps)|W'|/|B|` and a point of `A` at distance `>= (1-eps)|A|/2` give an image of measure `>= (1-eps)^2 |W'|/2`. (c): same with a disc of area `(1-eps)|A|`, giving `|z_1-z*|^2 b(z*) >= (1-eps)^2 |W'|/pi`. Valid inequalities, not sharp. Upper bounds: diamond area 2, image `[-1,1]`; `vol{|z_1|+|z_2|<=1} = 4 pi^2 B(2,3)/2 = pi^2/6`, image the unit disc. (a) `4/pi` is the sharp Euclidean constant (disc: area `pi r^2`, squared distances `[0,4r^2]`), quoted |
| Theorem 8.2 norm Kneser (1974 to 2018) | correct | induction over places with the two-set lemma in its `min` form; `A_tau` stays of level `M` with compact windows (upper semicontinuity of section measure); `h` measurable since the sets `N_1(A_tau - A_tau)` are compact and decreasing; layer cake |
| Fibre measure, (8.2), Lemma 8.4 (2020 to 2132) | correct | `Haar^1` has mass 1 on a fundamental domain of `U^1`: push-forward of `prod h_rho` under `pos` is `2^l (2 pi)^s` Lebesgue, kernel of `pos` on `U^1` is `mu_K`; `sigma_{infty,t}(B_c) = (w/covol Lambda) prod log^+(c^2/|t_rho|)`; (b), (c) (continuity at Euclidean `t_rho = 0` included), (d). The infinite measure is only ever integrated against functions that vanish outside a box, at `t` with all non-Euclidean `t_rho != 0`: rigorous |
| Proposition N (2142 to 2169) | correct | `N(Z_j - Z_j)` decreases to `N(Z - Z)` by compactness; the excluded points are null |
| Proposition F (2173 to 2435) | correct | Step 1: density of `kappa` by weak approximation and the open subgroup `T_0`; unfolding (9.1). Step 4: the periodised function has at most `w C' prod(1+log^+(9/|t_rho|))` terms; `Z_0` is compact (closed, bounded by (2.6); Euclidean `t_rho = 0` allowed); `x -> h_x` is continuous into `C(Gamma_nc)` because on `K D x a/Ma` it is a finite sum of uniformly continuous functions, so the family is compact and a finite net of trigonometric polynomials exists; `Xi_0`, `C_H` depend on `(M, H, eps, eta_0)` only, not on `R` or `nu`. Nontriviality of every `chi xi~`. Step 6: `d_pi/R` reduced puts `x_pi` in `Z_0` for every `R` (uniformity in `R` is real); orbit sum equals `h_{x_pi}(kappa(s'))`; `I_pi` is the integral against `sigma_{infty,t}` times the orbit measures at `v | M`; average over patterns is `Psi_H`; error `eps/2 + 2 eta |Xi_0| C_H + 4 eta Lambda_3 ||H||`. Step 3 needs only the prime ideal theorem for a Groessencharacter with arbitrary unitary infinity type ((H) as stated) |
| Proposition 10.1 limit theorem (2474 to 2632) | correct | order: `F`; `c_0, eta_0` from `F` and `c''`; `eps`; `(Q, K, x_0)`; `k` (conditions (i) to (iii)); Proposition F for `H_k`; `i -> infty`. Arithmetic of Step 3: `2 - 1/4 - 1/2 - 1 = 1/4`. The transfer error is multiplied by `#(Phi_nu cap B(3R)) <= L_3 r_*`, legitimate on `T_9^{eta_0}`. `V_k^o` is open and bounded in `F_R^o x n_M^`, lies in `T_9^{eta_0}`, and has measure `>= (Leb x n)(V)`. Normalisations: `|B_{i,k}| ~ m(B_k) W`, `covol(a)` and `covol(n_0)` with Lebesgue measure on `C = R^2` |
| Proof of Theorem 1.1 (2634 to 2669) | correct | `beta_K c_infty covol(a)/covol(n_0) = m_K (2 kappa_L)^l (pi kappa_C)^s`; re-derived from (1.1), (2.1) |
| Proposition 1.2 diamond (2682 to 2744) | correct | volumes: diamond body `pi^e 2^l (pi^2/6)^s = 2^{-l} 6^{-s} vol B_1`; type region `4^e 2^l pi^s`; ratio times `2^{-e-s} sqrt(d_F N d)` gives `2^l 6^s m_K`. Full box: `4^g 2^l pi^s / (pi^{e+2s} 4^l)` gives `4^l 16^s m_K`. Lower bound for the full box by Proposition 10.1 with `F = 1_{B_1 x a^}` |
| Corollary 1.3 (2766 to 2783) | correct | `delta = delta' sqrt|d_K| (2 pi)^{-e-2s} 4^{-l}`; the signatures in (c) are those of [QR] Theorem 12.4 as compiled today; (d), (e) are disclaimers |

Comparison with the CM proof ([DSCM] Section 7, [DS] Section 7): the four uses of finiteness there are
(1) `|S_nu| <= r(nu)`; (2) a norm counted as `sum_{y in Phi_nu} 1/r(nu)`; (3) the transfer error times the fibre
size; (4) Fejer means on a torus of angles. Their replacements are (1) Lemma 6.1(b) on `T_9^{eta_0}`;
(2) the counting lemma (an inequality through reduced representatives); (3) the same bound `L_3 r_*`;
(4) compactness of the periodised family. Types with some `|t_rho| < eta_0` are dropped from the count of
distances, which costs measure `O(eta_0)` in a lower bound and nothing else. All four are valid.

## 3. Fixes (all minor; none affects a statement)

1. Line 2552: `eps` is not capped at 1, while Step 5 of Theorem E (line 1862) takes `eps in (0,1)`. Write
   `eps = min(1/2, ...)`.
2. Lines 1926 to 1932: the proof gives `>= |W'|/2` for the set whose projection is smaller; add the words
   "which is at least `min(|W|,|W'|)/2`".
3. Lines 2557, 2615: Lemma 8.4(b) is applied at `|t_rho| >= 2 eta_0` with the constant `Lambda_3(eta_0)`;
   say "(`Lambda_3` is decreasing in `eta_0`)".
4. Lines 2569 to 2570: at a complex place `|u_sigma| <= eta_k R_sigma / sqrt 2`; the stated bound holds, a
   word would help.
5. Lines 2752 to 2753 (Remark 11.1(1)): the claim from the notes has a three-line proof, which could be
   included. For `W = W'` convex and centrally symmetric, `W - W = 2W` and the image is `[-4M_-, 4M_+]` with
   `M_± = max_W(±xy)`. In each quadrant `W` is separated from the convex region beyond the hyperbola by a line
   with intercepts `a, b`, `ab <= 4M_±`, so the part of `W` in that quadrant has area at most `2M_±`. Hence
   `|W| <= 4(M_+ + M_-)` = the measure of the image: ratio at least 1, with equality for the diamond.
6. Lines 2904 to 2911 (numerics): the table of Section 4 below can replace the paragraph; in particular the
   reason why the full box is far from its limit and the diamond is not (Section 4, last paragraph).

## 4. Attempt to break the lower bound

**Theory.** The lower bound is a chain: (measure of types hit by `S - S`) times (density of norms, uniform in
type). The archimedean part is Lemma 8.1 and its induction, which I re-derived; the Lorentzian constant `1/2`
cannot be beaten by any measurable set. Structured candidates:

- Hyperbola-adapted windows `{|xy| <= c}`: the difference set fills the whole box (a point near one axis minus a
  point near the other), so the image is as large as for the box, with less area.
- Unions of `U^1`-orbit segments (unions of eccentric diamonds): differences between two pieces have
  `|xy|` up to the product of the long axes.
- Eccentric boxes and diamonds are images of balanced ones under units (or have the same continuous ratio).
- Convex symmetric windows: ratio at least 1 (fix 5). Windows with sections `[-a(x)/2, a(x)/2]`: the best
  ratio is the value of a linear programme, `maximise int a` subject to `|x-x'|(a(x)+a(x')) <= 1`; solved on
  grids of 60, 120, 240 cells it gives ratio 1.033, 1.017, 1.008, tending to 1, with the diamond as optimiser
  (`lp_lorentz.py`). Simulated annealing over unions of grid cells found nothing below the diamond
  (`anneal_lorentz.py`; a weak search).
- Coupling the Euclidean and Lorentzian coordinates (`|z|^2 + (|x|+|y|)^2 <= 1` and the like) gives exactly
  the product ratio `4/pi`.
- Congruence classes: an ideal is a model set with the same constant; a sublattice that is not an ideal has
  more distances (finite norm Kneser).

So I believe `kappa_L = 1` and that the truth is `2^l m_K` for `s = 0`; the theorem's `m_K` is safe by a
factor 2 in the quartic case.

**Numerics** (`nc_subsets.py`, quartic field of discriminant `-507`, exact `D(S)`; the norm form was checked
against brute-force distances). `kappa = D sqrt(log|S|)/|S|`. Each set is compared with the balanced diamond and
the balanced full box of the same cardinality (within 0.4%). `R = 15`, balanced box `n = 56481`. A violation
of the theorem would need the ratio to the diamond to tend to less than 0.5.

| Set | `|S|` | `D` | `kappa` | `kappa/kappa_diamond(n)` | `kappa/kappa_box(n)` |
|---|---|---|---|---|---|
| full balanced box | 56481 | 72665 | 4.256 | 1.601 | 1.001 |
| full box `|x|<=4R, |y|<=R` | 225997 | 305766 | 4.751 | 1.781 | 1.106 |
| diamond | 28209 | 23406 | 2.656 | 1.001 | 0.630 |
| eccentric diamond `|x|/4+|y|<=R` | 112975 | 90092 | 2.720 | 1.020 | 0.635 |
| eccentric diamond `|x|/4+4|y|<=R` | 28239 | 23695 | 2.686 | 1.012 | 0.637 |
| thin box `|y|<=R/8` | 7045 | 10302 | 4.353 | 1.670 | 1.073 |
| `L^1.5` ball / `L^0.8` ball | 38673 / 21779 | 35982 / 21026 | 3.024 / 3.051 | 1.141 / 1.158 | 0.715 / 0.730 |
| coupled `|z|^2+(|x|+|y|)^2<=R^2` | 14109 | 12069 | 2.644 | 1.005 | 0.636 |
| coupled cone `|z|+|x|+|y|<=R` | 4715 | 4326 | 2.668 | 1.028 | 0.663 |
| hyperbola window `|xy|<=R^2/4`, balanced box | 33707 | 31907 | 3.056 | 1.149 | 0.726 |
| hyperbola window `|xy|<=R^2/16`, balanced box | 13293 | 21796 | 5.052 | 1.917 | 1.218 |
| hyperbola window `|xy|<=R^2/16`, eccentric box | 18169 | 79523 | 13.707 | 5.174 | 3.284 |
| one-sign hyperbola `0<=xy<=R^2/4` | 16921 | 25452 | 4.694 | 1.782 | 1.122 |
| union of diamonds `c = 1, 2, 1/2` (orbit-like) | 32961 | 31536 | 3.086 | 1.168 | 0.733 |
| union of diamonds `c = 1, 4` | 45203 | 81187 | 5.880 | 2.209 | 1.386 |
| diamond cut by `|xy|<=R^2/8` | 20677 | 22567 | 3.440 | 1.302 | 0.826 |
| rotated rectangle | 14029 | 14727 | 3.244 | 1.233 | 0.782 |
| diamond, disc `|z|<=R/2` | 7033 | 6151 | 2.603 | 0.998 | 0.642 |
| quarter / half diamond | 7062 / 14105 | 12178 / 22706 | 5.134 / 4.976 | 1.970 / 1.892 | 1.267 / 1.197 |
| diamond, Euclidean half disc / annulus | 14105 / 21176 | 20419 / 23406 | 4.475 / 3.488 | 1.701 / 1.324 | 1.076 / 0.834 |
| diamond in `2 O_K` (ideal) | 1727 | 1604 | 2.536 | 1.000 | 0.653 |
| diamond, `a` even (index 2, not an ideal) | 14115 | 21973 | 4.812 | 1.830 | 1.157 |
| diamond, `a = 0 mod 3` | 9385 | 19704 | 6.350 | 2.426 | 1.545 |
| diamond, two cosets of `2 O_K` | 3449 | 6466 | 5.351 | 2.067 | 1.347 |
| diamond, norm in a class mod 2 | 10519 | 22651 | 6.553 | 2.490 | 1.594 |
| diamond, both coordinates of the norm divisible by 3 | 1081 | 1036 | 2.533 | 1.022 | 0.692 |
| diamond, random half | 14185 | 23363 | 5.093 | 1.936 | 1.225 |

The smallest ratio to the diamond of the same size over all sets tried and `R = 7, 11, 15` is 0.953 (327 points,
`R = 7`), 0.975 (311 points, `R = 11`), 0.998 (`R = 15`): only sets that are model sets or bodies with the same
continuous ratio as the diamond come within 3% of it, and the gap closes as `R` grows. Logs: `run_R7.log`,
`run_R11.log`, `run_R15.log`.

**Coverage** (`norm_cover.py`). `U` is the number of norms whose type lies in the admissible region (the upper
bound used in Proposition 1.2); "asympt" is `4 m_K n/sqrt(log n)`, respectively `2 m_K n/sqrt(log n)`.

| `R` | `n` box | `D(box)` | `D/U_box` | `U_box`/asympt | `n` diamond | `D(dia)` | `D/U_dia` | `U_dia`/asympt |
|---|---|---|---|---|---|---|---|---|
| 7 | 2679 | 3762 | 0.749 | 0.956 | 1353 | 1277 | 0.926 | 0.993 |
| 11 | 16319 | 21912 | 0.788 | 0.963 | 8197 | 7134 | 0.954 | 0.994 |
| 13 | 31877 | 41712 | 0.794 | 0.963 | 15925 | 13458 | 0.957 | 0.997 |
| 15 | 56481 | 72665 | 0.800 | 0.965 | 28205 | 23406 | 0.967 | 0.997 |

The norm counts agree with Theorem 3.2 and the constants `4 m_K`, `2 m_K` to within 4% and 0.5%. The full
box realises only 80% of its admissible norms at this size, the diamond 97%. Reason: a fibre with one orbit
meets `B(2R)` for certain only if the arc of the hyperbola inside the window is longer than one period
`log 1.7221` of `U^1`; for the box this holds for `|t| <= 2.32` out of 4, for the doubled diamond for
`|t| <= 0.93` out of 1. Norms with few orbits thin out only like a power of `1/log x`. So the ratio
diamond/box, 0.63 here, tends to 0.5 very slowly; this is consistent with Proposition 1.2 and is not evidence
against the constant `4 m_K` of the full box.

## 5. Items for the caller

- New and possibly worth adding to the paper: the proof in fix 5, and the linear-programme evidence that the
  diamond is optimal among windows with symmetric interval sections (supports `kappa_L = 1`).
- I did not re-audit Lemma R, Lemma X, Theorem 3.2, or the cited steps of [DSCM] (outside my half), apart
  from checking that Step 3 of [DSCM] Proposition 6.7 uses only the prime ideal theorem for the character
  `psi'`, so it carries over to infinity types that are not of finite order.
