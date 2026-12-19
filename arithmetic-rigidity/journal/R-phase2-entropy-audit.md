# R, phase 2: skeptical audit of the entropy obstruction (Price/Astra, Hexagon 2612.03581v1, sections 3, 4, 8.7)

Reviewer R, second pass. Line numbers refer to `/tmp/price/src/89-proof.tex`.

## Part 1. Independent reconstruction (done before reading the proof or A's notes)

Read only lines 796-858 (set-up and statement of Prop. `thm:planes`).

Notation: b = n_U^* Y (transverse label), G = (U, b), s = h(U^*Y | G), so h(Y|U) = s + h(b|U) and

    2s - h(Y) = h(Y) - 2 I(Y;U) - 2 h(b|U).

**R1 (exact identity; mine).** Let (U_1,U_2) be ANY coupling given Y with (Y,U_i) ~ (Y,U), G_i = (U_i, n_{U_i}^*Y).
The map y -> (n_u^*y, n_v^*y) has Jacobian k(u,v), so h(b_1,b_2|U_1,U_2) = h(Y|U_1,U_2) + E log k. Expanding
both sides by the chain rule gives

    2s - h(Y) = E[-log k(U_1,U_2)] + I(U_1;U_2 | Y) - I(G_1;G_2).            (R1)

Hence 2s - h(Y) <= E_y OT(pi_y), where OT(pi) = inf over self-couplings gamma of pi of
{ int -log k dgamma + KL(gamma | pi x pi) } is an entropic optimal transport (Schroedinger) problem with cost
-log k at temperature 1; equality iff the two graph labels G_1, G_2 are independent under the optimal coupling.
Dual: OT(pi) = sup_mu { 2 int log(dmu/dpi) dpi - log iint k dmu dmu }.
Every law built as "G_1, G_2 iid graphs, Y = their intersection point" is an equality case of this first step
(its coupling is automatically of Schroedinger form k a_y(u) a_y(v) / f(y)).

**R2 (second step).** The proposition then needs OT(pi) <= 2 A(pi) + o(1) (after truncations), A(pi) = sup_w int log c_u(w) dpi,
||w||_{4/3} = 1. Facts found:
- c_u(w) = int_{L_u} (w * w~): it is translation and dilation invariant; under left SL_2 it is a cocycle of the same
  type as int int log k dpi dpi. So "2A - OT" is SL_2(K)-invariant.
- For pi with FINITE support A(pi) = +infinity (test: sum of indicators of R x 1 tubes around the L_{u_i}, ratio ~ R).
  For 2 points, even product functions give infinity. So for the laws of the proposition (U finitely supported)
  A_{j,D}(pi_y) -> infinity for a fixed law; the statement has content only through uniformity in the law as j,D -> infinity.
- pi = Haar on P^1(K), w = const * det(1+YY^*)^{-3 beta/2} (so w^{4/3} = Grassmannian density det(1+YY^*)^{-2 beta}):
  exact computation gives c_u(w) = sqrt 2 (beta=1), sqrt 3 (beta=2), while OT(Haar) = -log E k = log 2, log 3.
  So 2 log c_u(w) = OT(Haar) EXACTLY: with this w the second step is an equality at Haar. (Gaussian w gives only
  c = 32/27, log = 0.170 < 0.347.) Script: `code/R/check_grassmann.py`.
- Conjectured sharp truth: sup_w int log c_u(w) dHaar = (1/2) log(1+beta), attained exactly on the
  (affine x SL_2 x SL_2)-orbit of det(1+YY^*)^{-3beta/2} (a Christ-type extremiser statement for a restricted
  2-plane transform in geometric-mean form). I did not prove the upper bound.

**R3 (the I term is not decoration).** U = (1,1)/sqrt2 deterministic, Y Gaussian with variance lambda^2 along L_U and 1 across:
2s - h(Y) = 2 beta log lambda, unbounded, while A_{j,D}(delta_u) <= O(beta D) + C_j. The inequality survives only because
I(X;C) = 2 beta log lambda - O(1) for the same law. So (3.1) genuinely needs I and the e^{-M} endpoint condition,
and OT(delta) = +infinity shows the first step needs the "unpaired mass" relaxation.

**Where I stopped.** I could not prove OT <= 2A in general nor the strictness clause. Belief before reading: (3.1) plausible;
equality structure = "iid graphs + Haar-like direction law + Grassmannian density"; strictness then reduces to: the
Grassmannian density has dependent endpoints (obviously true for the fixed chart) PLUS a compactness argument over a
non-compact symmetry group (affine x SL_2 left x whatever acts on the right) -- that is where I expect trouble.

Numerical confirmation of R2 (scipy quadrature): c_u = 1.4149 vs sqrt 2 = 1.4142 (beta = 1); closed forms give exactly sqrt(beta+1).
After Part 1 I read A's notes: A's "one sentence" (A 2.3 Step 4) is my (R1); A's constants agree with mine. Independent agreement.

## Part 2. Audit of section 3 (lines 876-1468)

Everything below was re-derived by me with pencil-level computations (not copied from A).

### 3.1-3.3 (lines 876-1127): inequality (3.1). Verdict: OK

- First variation (l. 942-949), (3.3), moment/Cramer-Wold uniqueness: OK. Important structural point: the proof never
  uses a sharp upper bound sup_w <= sqrt(beta+1). It only uses (i) the single test w_0 (gives R_j >= -o(1)) and
  (ii) STATIONARITY of w_0 against a limit measure nu (gives nu = omega). So no unproved Christ-type inequality is hidden here.
- Duality (3.4) with cap: re-derived both directions, including the cap bookkeeping
  E(gamma) = m - 1 - 2 int log a dpi (the 2D*delta terms cancel exactly). OK.
- Isotropic position, int k dnu dnu >= 1/(beta+1), cross term O(e^{-2D}), (3.5), (3.6): OK.
  E + 2A >= 2J + (t-1-log t) + 2R_j(B_* pi) - O(e^{-2D}).
- (3.8): OK (paired part by symmetry; int log(k pi pi/gamma) dgamma = E_y + (2D+1) delta_y).
- (3.9), all four pieces re-derived (chain rule with l <= q; 2 s_l <= h_l(X)+h_l(C)+2M; Gibbs; mixture bound I + H_2(delta)): OK.
- Hence (3.1) holds with error sup_delta{-2(D-M)delta + 2 delta log(1/delta) + H_2(delta)} + o_j(1) + O(e^{-2D}), uniform in the law. OK.

### 3.4 compactness (lines 1129-1272). Verdict: OK (prose-dense, but each step can be made a lemma; no semicontinuity is used in a wrong direction)

What is passed to the limit is only (3.10) and I -> 0, each a TOTAL VARIATION statement (Pinsker), so the limit has EXACT
independence; no lower semicontinuity of an entropy functional is needed except to say "limit of products is a product".
Checked:
- largest atom o(1): Q lives off the diagonal, P x P(diagonal) = sum of squared atoms. OK.
- left normalisation by min int log||Au|| (exists when max atom < 1/2), exact mean projector Id/2. OK.
- "recorded conditional measure" device (l. 1177-1190): the functional Phi(B~, nu) = int phi(B~, B~^{-1}u') dnu(u') is continuous
  at every point (B~_0, omega), including rank-one B~_0, because the only discontinuity is at the kernel, an omega-null set, and
  nu(neighbourhood of kernel) is small for nu near omega. With nu_y -> omega in probability this is the continuous mapping theorem.
  Rigorous. GAP-minor (presentation only).
- tightness of B_y: lambda({u0})^2 = lambda({u0}), then (lambda x lambda)(diagonal) = 0 excludes boundary mass. OK.
- right normalisation by concentration radii: r(Rv) >= max|v_i| >= 1/sqrt2. OK.
- no escape of Z: a^2 = a, a >= 1/2. OK (uses absolute continuity of the direction given (Z~, B), which the recording device supplies).
- limit object: (3.11) Jacobian check: density (beta+1) k (u^*Hu)^{-2beta}(v^*Hv)^{-2beta}; its u-marginal is (u^*Hu)^{-beta} = B^{-1}_* omega. Consistent.
- endpoints: the limiting row spaces E_X, E_C may in principle collapse; the manuscript handles this (l. 1269-1271): a common row
  is independent of itself, hence constant, impossible once Z is absolutely continuous. OK.
- epsilon-delta form: the argument is a proof by contradiction along an arbitrary sequence of (law, j, D, M) with j, D -> infinity,
  M/D -> 0. This is logically equivalent to: there are c_beta > 0, j_0, D_0, eta > 0 such that for all admissible laws with
  j >= j_0, D >= D_0, M <= eta D:  slack + err(j,D,M) >= c_beta * 1[I < c_beta]. Averaging: avg slack >= c(1 - avg I / c) - err. OK.
  Non-effective, as A says.

### 3.5 Lemma 3.2 (lines 1279-1463). Verdict: OK, with one GAP-repairable (trivial)

- Absolute continuity (quasi-invariance under a group of translations containing K d for a.e. difference d; full difference span): OK.
- H deterministic (rank-one second moment): OK.   (3.13): OK.   (3.14)-(3.15) incl. the remainder b == 0: OK.
- C_0 > 0, A_1 > 0 (non-integrability |x|^{-4 beta} in real dimension 2 beta): OK.
- **GAP-repairable (l. 1441-1452):** the normalising affine change contains a translation, so independence of two linear images
  gives f(c + x + y) f(c) = f(c + x) f(c + y) for some centre c, not P(x+y) = P(x)P(y) with P(0) = 1 as written.
  Repair: P(c+tx) has t-degree 4 if det x != 0 and exactly 2 otherwise (coefficient ||x||^2 + |tr(adj(c) x)|^2 > 0). If E_1 or E_2 contains
  an invertible matrix the right side has degree >= 6 > 4. Otherwise both are real 2beta-dimensional spaces of rank <= 1 matrices, hence
  both of the form u K^{1x2} (or both K^2 v^*; mixed types intersect). Then the t^4 coefficients give
  P(c)|det[u_1,u_2]|^2 |det[xi; eta]|^2 = (positive)(positive), false at eta = xi. Same conclusion for every c.

## Part 2 (c),(d). Audit of section 4 (lines 1470-1769) and of its call in section 8.7 (lines 2918-2965)

### Section 4. Verdict: OK (I re-derived (4.3), (4.6)-(4.11) and the final summation)

- (4.8): (2.3) at each (y,z') with w(a) = w_y(z'-Z_a); b^{3/2}/sqrt(b_0) <= b; floor mass e^{-V^{1.3}+4dV} negligible (d <= 40Q^2 << V^{0.3}). OK.
- factorisation of p~_g: uses that ALL matches of g in S^2 have the same normal coordinate (exact affine graph). OK.
- (4.9): expansion of the relative entropy; signs/constants: E[log p_g - 2 log p~_g] = h(Z',Y|g) + 2 KL. OK.
- density of s given (Y,g) is rho^2/c exactly; tangent part <= h_N; Gibbs for b_0; => (4.10) with coefficient 1/2 on h(Y). OK.
- (4.6): the role of V_0 is exactly to make the tangent constant (to e^{-J}) inside the reference experiment so that the uniform
  mixture of q_{T_0,y}(z'-z) over z integrates to e^{-2dJ}. Lipschitz error e^{Q^11 + O(dQ^8) - J} = o(1). Data processing gives
  KL <= 4dJ - H(C_-|c_+,v_0). OK.
- (4.11) and sum_i I_i <= I(X;C) <= I(x;x') = O(A): OK (I checked the chain rule both ways).
- **(d) Do the two main terms coincide? YES, literally.** Lower bound: 2 sum s_i >= h(Y) + 2 sum_i E A_{j,D}(pi_{Y<=i}) - o(r), where
  pi_{y<=i} = law of u_i(g) given Y_{<=i} = y_{<=i}, obtained by choosing (w_i, B_i) as a function of y_{<=i} and the tower property.
  Upper bound: Prop 3.1 for the conditional law of block i given Y_{<i} = y_{<i}: its "pi_y" is the law of u_i(g) given
  (Y_{<i}, Y_i) -- the same object; its s is h(u^*Y_i | u_i, n^*Y_i, Y_{<i}) -- the same s_i; sum of h(Y_i|Y_{<i}) = h(Y).
  h_N cancels. No constant needs to be "sharp" beyond this identity of expressions: the sharp sqrt(beta+1) lives entirely inside Prop 3.1.
- Stability of Prop 3.1's hypotheses under conditioning on the past: U finite support (g finite), Y_i given (direction, past) a
  nondegenerate finite Gaussian mixture, endpoint determinants >= e^{-Q^4} with M = Q^4 = o(D = Q^6), uniform error o(1) per block
  => o(r) in total. Prop 3.1 does not require any geometric relation between Y and the planes, nor any independence between
  blocks; blocks with identical directions (the two halves of a "nearly real" orbit) are harmless. OK.

### Section 8.7 delivers the hypotheses of Prop 4.1. Verdict: OK (modulo sections 5-8.6, not re-audited here)

Warning for readers: in sections 8.3-8.7 the letter A is the block SCALING exponent (L^{0.0003} or W^{3000}, l. 2726-2730), not the
entropy parameter A (= W/2 + O(1), the paper says 2W). "e^{-A/2} <= e^{-2J}" at l. 2963 refers to the scaling A.
- H1 exact affine graphs on all of S_g^*: coordinates are fixed linear images of the embedding vector, so z' = M_g z + b_g exactly. OK.
- H2: block planes: reciprocal pair matrix ((a,d'),(c,b)) = (1,lambda_0)^T (a, b/lambda_0), endpoints = model example, determinants
  (|lambda_0|/(1+|lambda_0|^2))^beta >= e^{-W^4}. Compact block: rows ((a+c)/sqrt2, -i(c-a)/sqrt2) = sqrt2 (cos t/2, sin t/2)^T (a e^{it/2}),
  endpoint maps are partial isometries with determinant 1/2. I re-derived both. Projector distance <= ||N_g + E_g|| <= e^{-3J}. OK.
  (4.1): lower-triangular part acts on earlier source blocks with norm e^{-A/2}; E_g z <= e^{-10T} e^{2T}. OK.
- H3: SAME law Pi and SAME label V_0 at every step (accuracy e^{-2J} is scale-free), so the chain rule telescopes:
  sum_k [4dJ - H(C_{k+1}|C_k,V_0)] = 4dJK - H(C_K|C_0,V_0) <= 2dT - H(C_K) + H(C_0) + H(V_0)
  <= O(T W^{-1200} + dJ) + O(W) + O(drA + d log 2d) + O(rJ). Divided by K = T/2J: o(1) for both (A,T). So (4.2) holds with deficit o(1).
  A's concern (V_0 costs O(rJ) >> o(r)) is resolved: it is paid once and amortised over T/2J >> J steps. Boundary condition by
  shift averaging + Markov. OK.
- parameters: 2T <= V = L^{0.08}; r <= 2m <= 10W^2; A_entropy + log V = O(W) = o(r). OK.

### B's items G2-G4 (only partly audited; time budget)

- G2 (section 8.2 normal forms, l. 2665-2717): I re-derived the two block models (above) and the nearly-real reordering:
  on each invariant plane the motion is Re(lambda) Id + Im(lambda) J_0 with J_0 = ((0,-1/a),(a,0)); upper entries <= e^{-Q_0}, lower
  entries possibly large (<= e^{W^520}) but they land strictly below the diagonal after the reordering (a_1,b_1 | a_2,b_2) and are
  killed by the block scaling e^{(r+1-i)A}; upper entries amplified by e^{rA} stay <= e^{-10T} because rA + 10T = o(Q_0).
  Consistent. Bezout projection bounds not re-derived. Verdict: OK at the level checked / PLAUSIBLE for the rest.
- G3 (sections 7.3-7.4): NOT audited by me. No verdict.
- G4 (l. 2033, "only O(L) parts per partition"): not verified, but the margin is enormous: in (2.6) with lambda = L^{-10000} the
  bound n^3(log 2J + J^{3/2} lambda^{1/4} L) stays O(n^3 W) for any J up to about L^{1600}. So the claim only needs
  "L^{O(1)} parts per motion", not O(L). Verdict: GAP-repairable (most likely), not independently confirmed.

### Numerical / symbolic checks (`code/R/check_grassmann.py`, `code/R/check_constants.py`)

- c_u(w_0/||w_0||) = 1.4149 (quadrature) vs sqrt2; A_{3b/2}/A_{2b} = 2, 3; E k = 0.501, 0.3337 (Monte Carlo) vs 1/2, 1/3.
- Example R3 (deterministic direction, anisotropic Gaussian): 2s - h(Y) - I(X;C) -> 2 log 2 as lambda -> infinity, so (3.1) holds
  there only thanks to the I term (and 2A_{j,D}(delta_u) >> 2 log 2).
- Isotropic Gaussian Y (X, C independent), U independent uniform on many directions: 2s - h(Y) = 0 while 2A >= log(beta+1) - o(1):
  slack >= log 2 (beta = 1). Consistent with strictness.
- Lemma 3.2 repair: P(c + t x) has t-degree exactly 2 for rank-one x, t^2-coefficient ||x||^2 + tr(adj(c) x)^2 (sympy).
- NOT done: a numerical evaluation of both sides of (3.1) for a non-trivial product law (needs sup over w in R^4; out of budget).

## Verdicts

| Item | Lines | Verdict |
|---|---|---|
| (3.1) inequality, sections 3.1-3.3 | 876-1127 | OK (fully re-derived) |
| (a) section 3.4 compactness; epsilon-delta slack c_beta; uniformity in r and under conditioning | 1129-1272, 853-857, 1764-1768 | OK; presentation GAP-minor (the "recorded conditional measure" continuity should be a lemma) |
| (b) Lemma 3.2: absolute continuity, H deterministic, polynomial form, det(1+ZZ*)^{-2beta} | 1279-1444 | OK (local boundedness of S_Z, l. 1382-1393, read but not re-derived in full) |
| (b) no independent complementary projections | 1445-1462 | GAP-repairable: translation of the affine change ignored; repair given above, conclusion unchanged |
| (c) smoothing (4.5)-(4.7) | 1554-1631 | OK (exponent bookkeeping checked; Lipschitz bounds as sketched) |
| (c) hypothesis (4.2) with V_0, supplied by section 8.7 | 1513-1522, 2918-2965 | OK: same Pi and V_0 at all steps, telescoping, deficit o(1) |
| (c) other hypotheses of Prop 4.1 from sections 8.2-8.3 | 2633-2764, 2955-2965 | OK at the level checked (block models re-derived) |
| (d) identity of main terms between (4.10) and (3.1) | 1724-1768 | OK, literally the same expression |
| G3, sections 5-8.6 | | not audited here |

No ERROR found. The entropy obstruction (sections 3-4) is, to my reading, a correct proof.

## Probabilities (subjective)

- Sections 3-4 (Prop. thm:planes and thm:graphs) correct up to trivially repairable slips: about 0.9. Three readers (A, the first-pass
  reviewer, me) with independent derivations; my Part 1 reconstruction reproduced the mechanism and both sharp constants before
  reading the proof.
- Manuscript's proof of Assertion A correct as written (allowing slips of the size of the Lemma 3.2 translation): about 0.6.
  The residual risk is no longer in the entropy obstruction but in sections 5-8.6 (B's PLAUSIBLE items, G3 in particular), the
  external additive-combinatorics inputs, and things nobody has read line by line.
- Assertion A provable along these lines: about 0.8.

## Things worth remembering for later phases

- Exact identity (R1): 2s - h(Y) = E[-log k(U_1,U_2)] + I(U_1;U_2|Y) - I(G_1;G_2) for any coupling. It makes the single-block
  inequality an entropic optimal-transport statement (cost -log k, temperature 1) and is the cleanest way to present section 3.
- The proof never needs a sharp Christ-type inequality sup_w int log c_u(w) d omega <= (1/2) log(beta+1); only stationarity of w_0.
  In fact (4.10) + (3.1) show that the paper does not care whether w_0 is a global maximiser.
- A(pi) = +infinity for finitely supported pi (untruncated); the truncation D and lists W_j are essential, not cosmetic.
- Letter clash: A (entropy parameter, about W/2) vs A (block scaling exponent in 8.3-8.7).
