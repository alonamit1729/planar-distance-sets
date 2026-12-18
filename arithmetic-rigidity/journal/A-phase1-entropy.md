# Investigator A, phase 1: the entropy obstruction (Price / GPT-6.3 Astra, Hexagon 2612.03581v1, §§1–4)

Source read: `/tmp/price/src/89-proof.tex`, lines 85–1771 in full, 2523–2640 and 2900–2972 skimmed.
Line numbers below refer to that file. Equation numbers `(2.k)`, `(3.k)`, `(4.k)` are the TeX labels
`eq:incidences-k`, `eq:planes-k`, `eq:graphs-k`.

Tags: **[VERIFIED]** I re-derived it. **[PLAUSIBLE]** outline checked, not every detail.
**[GAP]** not justified as written. **[ERROR]** wrong. **[EXT]** rests on a cited result.

**Bottom line.** I found no [ERROR] and no fatal [GAP] in §§2–4. Every computation that carries a constant
checks out (list in §2.6 below). The parts I could only mark [PLAUSIBLE] are the measure-theoretic
compactness step of §3.4 and the smoothing bookkeeping of §4.2. The whole of Proposition 4.1 is
conditional on its hypotheses (§4.1), which §§5–8 (Investigator B) must supply; the delicate one is the
near-full grid entropy (4.2).

---

## 1. Statements

Notation: $P\subset\mathbb C$, $|P|=n$, $L=\log 2n$, $W=\log L$, $D(P)$ = number of distinct distances.
A *segment* is an ordered pair of distinct points; a *comparison* $(x,y,x',y')$ is an ordered pair of
segments of equal length; its *direct motion* is the unique $g(z)=uz+t$, $|u|=1$, with $gx=x'$, $gy=y'$.
$S_g=\{(x,gx): x,gx\in P\}\subset P^2$ (the *matches* of $g$), $k_g=|S_g|=|P\cap gP|$.
A comparison = a motion plus an ordered pair of distinct matches $a=(x,x')$, $b=(y,y')$.

### 1.1 Incidence inputs (§2.1, §2.3, §2.4; lines 494–682)

- **(2.1)** [EXT, verified against the source] Guth–Katz, Prop. 2.5 of arXiv:1011.4105v3:
  $\#\{g: k_g\ge k\}\ll n^3/k^2$ for $2\le k\le n$. Hence
  $\sum_{k_g\ge k}k_g\ll n^3/k$ and $\sum_{l\le k_g\le h}k_g^2\ll n^3\log(2h/l)$; in particular the number
  of comparisons is $\ll n^3L$.
- **(2.2)** *Density form.* "Middle range" means $K_0\le k_g\le n/K_0$. For $E\subseteq P^2$ with
  $|E|=\alpha n^2$:
  $$\sum_{g\ \text{middle}}|E\cap S_g|^2\ \ll\ n^3\,(L\,\alpha^{3/2}+K_0^{-1/4}).$$
  So a subset of the pairs of density $\alpha$ carries at most an $\alpha^{3/2}$ share of the
  Guth–Katz budget (a random subset would carry $\alpha^2$).
- **(2.3)** *Weighted form, the one the entropy argument uses.* For $0\le w\le B$ on $P^2$ and $H\ge1$:
  $$\frac1{n^3L}\sum_{g\ \text{middle}}\Big(\sum_{a\in S_g}w(a)\Big)^2\ \ll\ (1+H)^2\Big[\Big(n^{-2}\sum_a w(a)^{4/3}\Big)^{3/2}+B^2\big(K_0^{-1/4}+e^{-2H}\big)\Big].$$
  This is an $\ell^{4/3}(P^2)\to\ell^2(\text{motions})$ bound for the "sum over the match set" operator,
  with a harmless $(1+H)^2$ loss from dyadic pigeonholing.
- **(2.6)/(2.7)** *Marked parts* and **(2.8)**, **(2.9)** *partitions inside parent cells*: bounds on
  comparisons whose first match lies in a part "marked" by its motion, e.g. (2.6): with $J_1$ partitions
  into parts of size $\le\lambda n^2$ and $\le J_2$ marked parts per motion and partition, the count is
  $\ll n^3(\log 2J+J^{3/2}\lambda^{1/4}L)$, $J=\max(1,J_1,J_2)$.
  Used for Assertion A only inside §6 "A single affine coordinate" (cited at lines 2034, 2132, 2151;
  Investigator B's part), not in §§3–4.
- **(2.11)** (§2.6) $M$ lines in $\mathbb R^3$, at most $s$ in a plane: the number of points on $\ge j$
  lines is $O(M^{3/2}/j^2+Ms/j^3+M/j)$. The paper re-derives this for $j\ge12$; it **is** Guth–Katz
  Theorem 4.5 (stated there for $k\ge3$: $|S|\le C[L^{3/2}k^{-2}+LBk^{-3}+Lk^{-1}]$), so §2.6 is not
  needed as an independent proof.

Which are used for Assertion A: (2.1), (2.2), (2.3), (2.4), (2.5) in §4 and §8.7; Lemma 2.1 in §8.1 and
§§5–7; (2.6), (2.9) in §6. (2.8) is first used at line 4273 (after Assertion A).

### 1.2 Laws and entropy estimates (§2.2, lines 548–601)

- $\Pi_0$: uniform segment, then an independent uniform segment of the same length. With $m=n(n-1)$:
  $\sum\Pi_0(c)^2=D(P)/m^2$. Each segment is uniform; $\Pi_0(\text{both segments in a set of fraction }\rho)\ge\rho^2$;
  if $D(P)\le n/\sqrt L$ then $\Pi_0(\mathcal N)\ll(|\mathcal N|/(n^3\sqrt L))^{1/2}$ for a set
  $\mathcal N$ of comparisons.
- **(2.4)** The standing hypothesis on a law $\Pi$ on comparisons, supported on middle-range motions with
  $K_0=\exp(L^{0.15})$:
  $$\sum_c\Pi(c)^2\le e^{A}/(n^3L),\qquad 1\le A=o(L^{0.15}).$$
  Meaning: $\Pi$ is spread over at least $e^{-A}n^3L$ comparisons, i.e. within a factor $e^{A}$ of the
  Guth–Katz maximum. $\Pi_0$ conditioned on an event of probability $\ge\frac12$ inside the middle range has
  $e^{A}\le 4\sqrt L(1+o(1))$, so $A=\tfrac12W+O(1)$. **This is the only place "few distances" enters
  the entropy argument**: $A\approx\log\big(D(P)\,L/n\big)$.
- **(2.5)** Let $G$ be the random motion, $a=(x,x')$, $b=(y,y')$ its two matches, $S\subseteq P$ a set
  containing all endpoints used, $S^*_g=S_g\cap S^2$, $k^*_g=|S^*_g|$, $m_g$ uniform on $S^*_g$. Then
  $$\mathbb E\log\frac{\Pi(G)}{(k^*_G)^2/(n^3L)}\le A,\qquad
  \mathbb E_G\,D_{\rm KL}\big(\Pi(a,b\mid G)\,\|\,m_G\times m_G\big)\le A+O(1),$$
  $$I(x;x')\le D_{\rm KL}\big(\Pi(a)\,\|\,{\rm Unif}(P^2)\big)=O(A).$$
  In words: the motion is chosen almost proportionally to $k_g^2$; given the motion, the two matches are
  almost independent uniform; and **the two endpoints $x,x'$ of a match are almost independent**
  (mutual information $O(A)$, although each has entropy about $\log n$).

### 1.3 Lemma 2.1 (lines 686–731)

If $D(P)\le n/\sqrt L$, $n$ large, $0,1\in P$, $F=\mathbb Q(P)$, then $F$ is generated over $\mathbb Q$
by the multipliers $u$ of motions with $k_g\ge\exp(L^{0.2})$. Hence $F$ is stable under complex
conjugation ($\bar u=1/u$) and is generated by elements of modulus 1. Corollary (lines 727–731): for
two distinct embeddings $\sigma_i\ne\sigma_j$ of $F$, after discarding $O(n^2L^{-0.1})$ segments at most
$n^3L^{0.1}$ comparisons have $\sigma_i(u)=\sigma_j(u)$.

### 1.4 The single-block proposition (§3, Prop. `thm:planes`, lines 802–858)

Setting. $\mathbb K=\mathbb R$ ($\beta=1$) or $\mathbb C$ ($\beta=2$); $V=\mathbb K^{2\times2}$, real
dimension $4\beta$. For $u\in\mathbb P^1(\mathbb K)$ (unit representative, $n_u\perp u$):
$L_u=\{u\,x: x\in\mathbb K^{1\times2}\}$ (matrices with column space $u$; real dimension $2\beta$);
$k(u,v)=|\det[u,v]|^{2\beta}$. The affine planes parallel to $L_u$ are $\{Y: n_u^*Y=b\}$,
$b\in\mathbb K^{1\times2}$. Two *endpoint projections* $X,C$: complementary orthogonal projections of
$V$ onto subspaces of real dimension $2\beta$ (model: $X=(Y_{11},Y_{22})$, $C=(Y_{21},Y_{12})$).

Why this is the right model: on $L_u$ with $u=(u_1,u_2)$ one has $C={\rm diag}(u_2/u_1,\ u_1/u_2)\,X$.
So $L_u$ is the graph of $x\mapsto(\lambda x_1,\lambda^{-1}x_2)$, $\lambda=u_2/u_1$: exactly what a
motion $x'=ux+t$ looks like in the pair of embeddings $(\sigma,\sigma\tau)$, where $\tau$ is
conjugation on $F$ and $\sigma\tau(u)=1/\sigma(u)$. The offset $n_u^*Y$ encodes the translation part.

Data: a random direction $U$ (finite support) and a random $Y\in V$ which, given each direction, is a
nondegenerate finite Gaussian mixture; density $f$ of $Y$; $\pi_y$ = law of $U$ given $Y=y$;
*graph label* $G=(U,n_U^*Y)$ (which affine plane); $s=h(U^*Y\mid G)$ (entropy along the plane);
$I=I(X;C)$. Assumption: on $L_U$ both endpoint projections have $|\det|\ge e^{-M}$.

Test functions: $w\ge0$ compactly supported Lipschitz on $V$, $\int w^{4/3}=1$;
$$\rho_u(b)=\int w(ux+n_ub)\,dx,\qquad c_u(w)=\int\rho_u(b)^2\,db
\quad(=\|X_uw\|_2^2/\|w\|_{4/3}^2,\ X_u=\text{X-ray transform along }L_u).$$
$\mathcal W_j$: increasing finite lists of such $w$ (truncations of $w_0=\det(1+Y^*Y)^{-3\beta/2}$ and
small perturbations of them), and
$$A_{j,D}(\pi)=\max_{B\in{\rm SL}_2(\mathbb K),\ \|B\|\le e^{10D},\ w\in\mathcal W_j}\int\log c_u\big(w(B\,\cdot)\big)\,d\pi(u).$$

**Proposition 3.1.** Uniformly in such laws, as $j,D\to\infty$, $M=o(D)$:
$$2s-h(Y)\ \le\ 2\int A_{j,D}(\pi_y)f(y)\,dy+I+o(1).\tag{3.1}$$
*Moreover no sequence of laws with $I\to0$ satisfies the reverse inequality up to $o(1)$.* Consequently,
for any average of such laws (over blocks, over conditioning), if the average of $I$ is $o(1)$ then the
average slack in (3.1) is bounded below by a positive constant $c_\beta$ (not explicit: it comes from a
compactness argument).

**Lemma 3.2 (rigidity).** Let $Z\in V$ be random with $Zv$ nonconstant for every column $v\ne0$, and
$H$ a random positive definite Hermitian matrix of determinant 1. Given $(Z,H)$ draw $(u,v)$ with
density $(\beta+1)\,k(u,v)\,(u^*Hu)^{-2\beta}(v^*Hv)^{-2\beta}$ against uniform$\times$uniform. If the two
graph labels $(u,n_u^*Z)$, $(v,n_v^*Z)$ are independent, then up to an invertible affine change the law
of $Z$ has density $\propto\det(1+ZZ^*)^{-2\beta}$, and then no two real-linear images of $Z$ of rank
$2\beta$ are independent.

### 1.5 Proposition 4.1 (`thm:graphs`, lines 1470–1527)

Parameters: $\Pi$ as in (2.4) with $K_0=\exp(L^{0.15})$; $Q,V\to\infty$, integer $r$ (number of blocks):
$$Q^{30}\le V\le L^{0.08},\qquad r\le10Q^2,\qquad A+\log V=o(r).$$
Auxiliary coordinates: blocks $i=1..r$, $\beta_i\in\{1,2\}$, $d=\sum2\beta_i$; a map
$z:P\to\mathbb R^d$; pair coordinates $Z=(z(x),z(x'))\in\mathbb R^{2d}$; the $i$-th paired block
$Z_i\in\mathbb R^{4\beta_i}$ is identified isometrically, once and for all, with $\mathbb K_i^{2\times2}$
so that the endpoint projections read off $z_i(x)$ and $z_i(x')$. Hypotheses:

1. **(Exact affine graphs.)** $S\subseteq P$ contains all endpoints used by $\Pi$; $|z|\le e^V$ on $S$;
   for each occurring $g$, the pair coordinates of *all* of $S^*_g$ lie in one affine $d$-plane, with
   tangent $T_g$.
2. **(Almost block-diagonal, non-degenerate.)** For each $g$ there are directions
   $u_i(g)\in\mathbb P^1(\mathbb K_i)$ such that both endpoint projections on $L_{u_i}$ have
   $|\det|\ge e^{-Q^4}$; the orthogonal projectors of $T_g$ and of $\bigoplus_iL_{u_i}$ differ by
   $\le e^{-3J}$, where $Q^{12}\le J\le2Q^{12}$; and on occurring $Z$
   $$n_{u_i}^*Z_i=b_{g,i}+A_{g,i}Z_{<i}+O(e^{-2J}),\qquad\|A_{g,i}\|\le e^{-2J}.\tag{4.1}$$
3. **(Full entropy between two scales.)** Nested grids of sides $e^{J}$ and $e^{-J}$ on $\mathbb R^{2d}$
   with labels $C_+,C_-$ of $Z$; $\Pr(Z\text{ within }e^{J/2}\text{ of a coarse boundary})\le e^{-J/4}$;
   and for a finite label $V_0$ specifying $T_g$ to projector accuracy $O(e^{-J})$:
   $$H(C_-\mid C_+,V_0)\ \ge\ 4dJ-o(r).\tag{4.2}$$
   ($e^{4dJ}$ is the number of fine cells in a coarse cell, so this says: between the two scales the
   pairs $(z(x),z(x'))$ fill $\mathbb R^{2d}$ like Lebesgue measure, even after the direction of the
   plane is revealed.)

**Conclusion.** No such data exist along a sequence $n\to\infty$.

How the parameters enter. $A$: cost of non-saturation of Guth–Katz, enters through (2.5) three times
($\Pi(g)$ versus $k_g^2$; $\Pi(a\mid g)$ versus uniform; $I(x;x')=O(A)$). $\log V$: the loss
$(1+H)^2=V^{O(1)}$ in (2.3) with $H=V^{1.5}$; $V$ is also the bound on $\log|z|$ and gives the floor
$e^{-V^{1.3}}$. $Q$: sets all inner scales ($M=Q^4$, $D=Q^6$, test supports $e^{Q^8}$, bounds
$e^{Q^{11}}$, grid exponent $J\approx Q^{12}$, noise $\sigma=e^{J/8}$). $r$: the number of blocks.

The contradiction: incidence geometry gives a *lower* bound (4.10) on the entropy along the graphs with
total loss $O(A+\log V)+o(r)$; Proposition 3.1, block by block, gives an *upper* bound with the same
main terms minus a slack $\ge c\,r$, up to $\sum_iI_i\le I(x;x')=O(A)$. So
$c\,r\le O(A+\log V)+o(r)$, impossible when $A+\log V=o(r)$.

How §8 calls it (lines 2595–2631, 2918–2971): suppose more than $100W^2$ embeddings; pick
$m=\lceil W^2\rceil$ orbits of embeddings (under $\sigma\mapsto\sigma\tau$, $\sigma\mapsto\bar\sigma$) of
one type; these are the blocks, $r\ge W^2$. $\Pi=\Pi_0$ conditioned on retained comparisons, $A\le2W$;
$Q=W$, $V=L^{0.08}$, $J\in[W^{12},2W^{12}]$. So $A+\log V=O(W)=o(W^2)$. The grid scale is found by
averaging entropy deficits over about $T/2J$ successive scales (this amortises the $O(rJ)$ cost of the
label $V_0$). After the contradiction, $F$ has $\le100W^2$ embeddings, so it is algebraic of that degree.

The three orbit types (line 2576) and their blocks: (1) two real embeddings exchanged by $\tau$:
$\mathbb K=\mathbb R$, multipliers $\lambda,1/\lambda$ real; (2) a complex-conjugate pair exchanged by
$\tau$: multipliers on the unit circle, real form of the same $\mathbb K=\mathbb R$ block (rotation graphs
are one ruling of the quadric $|x|^2=|x'|^2$ in $\mathbb R^4$); (3) four complex embeddings
$\lambda,\bar\lambda,1/\lambda,1/\bar\lambda$: $\mathbb K=\mathbb C$, $\beta=2$.

---

## 2. Reconstruction of the proofs

### 2.1 §2.1–2.2: incidence inputs and (2.5)

1. **[EXT]** (2.1) from Guth–Katz Prop. 2.5 (checked: "$|G_k(P)|\lesssim N^3k^{-2}$ for $2\le k\le N$").
2. **[VERIFIED]** (2.2), lines 511–533. Elekes–Sharir lines $\ell_a$, $a\in P^2$, in $\mathbb R^3$; a
   rotation $g$ is the point lying on $\{\ell_a:a\in S_g\}$; at most $n$ lines in a plane (GK Prop. 2.8).
   For the $M=\alpha n^2$ lines of $E$, the number of points on $\ge j$ of them is
   $\ll M^{3/2}/j^2+nM/j^3+M/j$ (GK Thm 4.5 / Sharir–Solomon Thm 1). Sum $j^2\times$ this over dyadic
   $j\in[K_0^{1/4},n/K_0]$: $M^{3/2}L+nMK_0^{-1/4}+Mn/K_0\le n^3(L\alpha^{3/2}+2K_0^{-1/4})$. Motions
   with $|S_g\cap E|\le CK_0^{1/4}$: $\sum\le CK_0^{1/4}\sum_{k_g\ge K_0}k_g\ll n^3K_0^{-3/4}$.
   Translations: $\sum_tk_t^2\le(n/K_0)\,n^2$.
3. **[VERIFIED]** (2.3), lines 542–546. Dyadic levels of $w$ from $B$ down to $Be^{-H}$; on the level
   $(b/2,b]$ of density $\alpha$: $b^2\alpha^{3/2}\le4(n^{-2}\sum w^{4/3})^{3/2}$; apply (2.2) per level
   and the triangle inequality in $\ell^2(g)$ over $O(H)$ levels; the rest is $\le Be^{-H}$ and costs
   $B^2e^{-2H}n^3L$ by (2.1).
4. **[VERIFIED]** $\Pi_0$ facts, lines 550–561 ($\sum\Pi_0^2=\sum_\ell m_\ell^2/(mm_\ell)^2=D/m^2$; Jensen;
   Cauchy–Schwarz). Middle range has $\Pi_0$-probability $1-O(L^{-0.17})$.
5. **[VERIFIED]** (2.5), lines 589–601. $\Pi(c)=\Pi(g)\Pi(a,b\mid g)$ and $m_g\times m_g\equiv(k_g^*)^{-2}$
   give (first)+(second) $=\mathbb E\log(n^3L\,\Pi(c))\le\log(n^3L\sum\Pi^2)\le A$; the first is
   $\ge-\log\sum_g(k_g^*)^2/(n^3L)\ge-O(1)$. Third: $I(x;x')\le D(\Pi(a)\|U\times U)$ always. With
   $E_s=\{a:\log(n^2\Pi(a))\ge s\}$, $|E_s|\le e^{-s}n^2$, and
   $\Pi(a\in E)\le\big(\#\{c:a\in E\}\,e^A/(n^3L)\big)^{1/2}\ll e^{A/2}(\alpha^{3/8}+K_0^{-1/16})$;
   integrate the tail over $s\in[0,2L]$: $O(A)+2Le^{A/2}K_0^{-1/16}=O(A)$ because $A=o(L^{0.15})$.
   *Remark.* The same bound follows in one line from the entropy form of (2.3) given in §3 of this
   note (take $w=(n^2\Pi(a))^{3/4}$).
6. **[VERIFIED]** (2.6), (2.7), lines 603–628 (Hölder computation redone). **[PLAUSIBLE]** (2.8), (2.9).

### 2.2 Lemma 2.1 (lines 697–725)

1. **[VERIFIED]** For a conjugation-stable proper subfield $E\subsetneq F$, an affine $E$-line $a+bE$
   contains $\le2D(P)$ points. Otherwise move it to $E$ by a similarity; any other point $q$ is
   equidistant from three points $e_1,e_2,e_3\in E$ of it (pigeonhole: $2D+1$ points, $D$ distances),
   noncollinear in $\mathbb R^2$ since they lie on a circle; subtracting $|q-e_i|^2=|q-e_j|^2$ gives two
   independent linear equations for $(q,\bar q)$ over $E$, so $q\in E$. Then $P\subset a+bE\ni0,1$ forces
   $a,b\in E$, $P\subset E$, $F\subseteq E$.
2. **[EXT, checked]** Number of affine $E$-lines with $\ge j$ points is $O(n^2/j^3+n/j)$: pass to
   $\mathbb C^m$ ($E$-ranks = $\mathbb C$-ranks), project generically to $\mathbb C^2$, apply the complex
   Szemerédi–Trotter theorem (Tóth; Zahl, Cor. 1.3 of arXiv:1203.4600v3, no $\varepsilon$-loss, no
   restriction on $m,n$). Hence segments on $E$-lines with $>J$ points are a fraction $O(1/J+D/n)$.
3. **[VERIFIED]** Let $E$ be generated by the multipliers of motions with $k_g\ge\exp(L^{0.2})$
   (conjugation-stable). If $E\ne F$: among segments off the rich $E$-lines, comparisons with multiplier
   in $E$ number $\le n^2\cdot nJ$ and the others $\ll n^3L^{0.2}$ by (2.1); with $J=L^{0.1}$ the total is
   $\ll n^3L^{0.2}$, against $\gg n^4/D\ge n^3\sqrt L$ from Cauchy–Schwarz. Uses $D\le n/\sqrt L$ with
   room: $D\le n/L^{0.21}$ would do.

### 2.3 §3: the single-block inequality (3.1)

**Step 0, constants of the test function [VERIFIED; numerics in python/mpmath].** (lines 878–898)
- $A_t=\int_{\mathbb K^2}(1+|x|^2)^{-t}dx=\pi^\beta\Gamma(t-\beta)/\Gamma(t)$.
- $\det(1+Y^*Y)=(1+|r_1|^2)\,(1+r_2M^{-1}r_2^*)$ with rows $r_1,r_2$, $M=1+r_1^*r_1$; integrating a row at
  exponent $t$ gives $A_t\,(1+|r_1|^2)^{-t+\beta/2}$. Hence $\int w_0^{4/3}=A_{2\beta}A_{3\beta/2}$,
  $\rho_{0,u}(b)=A_{3\beta/2}(1+|b|^2)^{-\beta}$, $c_u(w_0)=A_{3\beta/2}^2A_{2\beta}$, and after
  normalisation $c_u=\sqrt{A_{3\beta/2}/A_{2\beta}}=\sqrt{\beta+1}$, because
  $A_{3\beta/2}/A_{2\beta}=\Gamma(\beta/2)\Gamma(2\beta)/(\Gamma(3\beta/2)\Gamma(\beta))=2,\ 3$ for
  $\beta=1,2$.
- (3.2): $c_u(w(B\cdot))=\|Bu\|^{-2\beta}c_{Bu}(w)$ for $\det B=1$ (the tangent variable scales by
  $\|Bu\|$, the normal one by $1/\|Bu\|$: $\|Bu\|^{-4\beta}\cdot\|Bu\|^{2\beta}$).
- $k(u,v)$ is the real Jacobian of $Y\mapsto(n_u^*Y,n_v^*Y)$; $k(Bu,Bv)=k(u,v)\|Bu\|^{-2\beta}\|Bv\|^{-2\beta}$.

**Step 1, $R_j$ and the uniform measure [VERIFIED].** (lines 913–957)
$R_j(\nu)=\max_{w\in\mathcal W_j}\int\log c_u(w)\,d\nu-\frac12\log(\beta+1)\ge-o_j(1)$ (truncated $w_0$).
If $R_j(\nu_j)\to0$ then $\nu_j\to\omega$ (uniform): for a weak limit $\nu$, $w_0$ maximises
$w\mapsto\int\log c_u(w/\|w\|_{4/3})d\nu$ over the family, so the first variation vanishes:
$$\int(1+|n_u^*Y|^2)^{-\beta}d\nu(u)=\det(1+Y^*Y)^{-\beta/2}\quad\forall Y.\tag{3.3}$$
(Derivative formula and cancellation of constants re-derived.) Rank-one $Y$ gives all moments of
$|n_u^*v|^2$ for every unit $v$; these are all one-dimensional marginals of the point
$uu^*-\frac12$ on a sphere in $\mathbb R^{\beta+1}$, so $\nu=\omega$ (Cramér–Wold). Check that $\omega$
does satisfy (3.3): $\frac1{2\pi}\int d\theta/(1+t\cos^2\theta)=(1+t)^{-1/2}$;
$\int_0^1(1+ts)^{-2}ds=(1+t)^{-1}$.

**Step 2, pairing two directions; duality (3.4) [VERIFIED].** (lines 961–985)
For a finite $\pi$ on $\mathbb P^1$ consider symmetric sub-probabilities $\gamma$ on pairs with marginals
$r\le\pi$, mass $m=1-\delta$, and
$\mathcal E(\gamma)=\int\log\frac{k\,d\pi\,d\pi}{d\gamma}d\gamma+m-1-2D\delta$. Then
$$\max_\gamma\mathcal E=\min_{0<a\le e^D}\Big\{\iint a(u)a(v)k\,d\pi\,d\pi-1-2\int\log a\,d\pi\Big\}.$$
"$\le$": $x\log(y/x)+x\le y$ with $y=a(u)a(v)k\pi\pi$, and $-2\int\log a\,dr\le-2\int\log a\,d\pi+2D\delta$.
"$=$": at the minimiser, $\gamma=a(u)a(v)k\,\pi\pi$ has marginal $=\pi$ where $a<e^D$ and $\le\pi$ where
$a=e^D$. (Sinkhorn-type scaling with a cap; the cap is what $D$ is for.)

**Step 3, isotropic position; (3.5), (3.6) [VERIFIED].** (lines 987–1042)
Choose $B\in{\rm SL}_2$ minimising $b=\int\|Bu\|^{2\beta}d\xi$, $\xi=a\pi+e^{-3D}\omega$. First variation:
the image $\nu$ of $\|Bu\|^{2\beta}\xi/b$ has mean projector $\frac12{\rm Id}$. For such $\nu$:
$\iint k\,d\nu\,d\nu\ge1/(\beta+1)$. Proof: in sphere coordinates $k=((1-p\cdot q)/2)^\beta$;
$\beta=1$: $=\frac12(1-|\mathbb Ep|^2)=\frac12$; $\beta=2$: $\frac14(1+{\rm tr}(\mathbb E pp^T)^2)\ge\frac13$.
Consequently, with $b_0=\int a\|Bu\|^{2\beta}d\pi$, $t=b_0^2/(\beta+1)$,
$\mathcal J=\log b_0-\int\log(a\|Bu\|^{2\beta})d\pi\ge0$:
$$\mathcal E\ge-\log(\beta+1)+4\beta\!\int\!\log\|Bu\|d\pi+2\mathcal J+(t-1-\log t)-O(e^{-2D}),$$
$$2A_{j,D}(\pi)\ge\log(\beta+1)-4\beta\!\int\!\log\|Bu\|d\pi+2R_j(B_*\pi).$$
So $\mathcal E+2A_{j,D}\ge2\mathcal J+(t-1-\log t)+2R_j(B_*\pi)-O(e^{-2D})\ge-o(1)$, and if it tends to $0$
then $B_*\pi\to\omega$ and $(B\times B)_*\gamma\to(\beta+1)k\,d\omega\,d\omega$ (3.7).
**This is where the two sharp constants meet**: $\sqrt{\beta+1}$ from the test function and
$1/(\beta+1)$ from the pairing.

**Step 4, from the coupling to entropy; (3.8), (3.9) [VERIFIED].** (lines 1046–1127)
Let $q(y,u)=f(y)\pi_y(u)$, $p(u,b)$ the density of the label $G$, $p_u=p(u,n_u^*y)$. Then
$2s-h(Y)=\int q\log\frac{p_u^2}{f\pi_y(u)^2}$. Two labels with directions $u\ne v$ determine $y$, with
Jacobian $k(u,v)$; so the law $Q$ of the pair of labels drawn through $\gamma_y$ has density
$f\gamma_y/k$, and on the paired part
$$\int\!f\sum\gamma_y\log\frac{p_up_v}{f\pi_y(u)\pi_y(v)}=-D_{\rm KL}(Q\|P\times P)-\int\!\mathcal E_yf-(2D+1)\delta.$$
The unpaired part ($\le$ mass $\delta$) is $\le2M\delta+2\delta\log(1/\delta)+I+H_2(\delta)$: I re-derived
each of the four pieces (chain rule on the normalised part; $2s_l\le h_l(X)+h_l(C)+2M$ from the endpoint
determinants; Gibbs; mixture bound for KL). Total:
$$2s-h(Y)-2\!\int\!A_{j,D}f-I\ \le\ -\!\int\!(\mathcal E_y+2A_{j,D}(\pi_y))f-m\,D_{\rm KL}(Q/m\|P\times P)-2(D-M)\delta+2\delta\log\tfrac1\delta+H_2(\delta),$$
and the right side is $\le o(1)$. This proves (3.1). Near-equality forces (3.10): $\delta\to0$,
$\|Q-P\times P\|_{TV}\to0$, $\int(\mathcal E_y+2A)f\to0$.

*In one sentence:* $h(Y)+H(U,V\mid Y)+\mathbb E\log k=h(G_1,G_2)\le2h(G)=2(h(Y)+H(U\mid Y)-s)$; optimise the
coupling of $(U,V)$ given $Y$; equality iff the two labels are independent.
Note $I$ and $M$ enter (3.1) only through the unpaired mass; with full pairing the inequality is
$2s-h(Y)\le2\int A(\pi_y)f$ with no $I$ at all. $I$ matters for the *strictness*.

**Step 5, compactness under near-equality and $I\to0$ (§3.4, lines 1131–1272) [PLAUSIBLE].**
Renormalise $Z=AYR+T_0$ (left factor acts on directions, right factor and translation do not touch
labels' independence). (a) Left normalisation to mean projector $\frac12$Id: fine. (b) Tightness of the
positive matrices $B_y$: if $B_y$ degenerates, both directions collapse to one point; independence of the
two directions in the limit gives $\lambda(\{u_0\})^2=\lambda(\{u_0\})$ and no mass on the diagonal, so no
degeneration. I checked this logic. (c) Right normalisation by concentration radii
(columns $v_1,v_2$ with $r(v_i)\le1$ maximising $|\det|$; then every unit $v$ has $r(Rv)\ge1/\sqrt2$:
checked). (d) No escape of mass: an escaping $Z$ makes both offsets escape, independence gives
$a^2=a$, $a\ge\frac12$: checked. (e) The limit has exact properties: labels independent with the direction
density (3.11) (Jacobian $\|Bu\|^{-2\beta}$ of $u\mapsto Bu$ on $\mathbb P^1$ times the $k$-factor:
checked), and two rank-$2\beta$ linear images independent (by lower semicontinuity of mutual
information). What I did not check line by line: the joint weak-limit arguments with conditional
measures as recorded variables (lines 1169–1190), and measurability of the selections. I see no
obstruction; this is routine but long.

**Step 6, Lemma 3.2 (lines 1279–1463).**
- Absolute continuity of the law of $Z$ (lines 1289–1335) **[PLAUSIBLE]**: independence makes the law of
  $(n_u^*Z,n_v^*Z)$ equivalent to $\lambda_u\times\lambda_v$; a third direction gives quasi-invariance of
  $\lambda_v$ under a group of translations that is everything; outline checked.
- $H$ is a function of $Z$ (lines 1337–1363) **[PLAUSIBLE]**: (3.12) is a rank-one identity for the
  second moments of $u\mapsto(u^*Hu)^{-2\beta}$.
- (3.13) **[VERIFIED]**: $u^*R_Zu=p(u,n_u^*Z)^{-1/(2\beta)}$ with $R_Z=((\beta+1)F)^{-1/(4\beta)}H$,
  $F=(\det R_Z)^{-2\beta}/(\beta+1)$; $S_Z=({\rm tr}R_Z)-R_Z$ has $n^*S_Zn=u^*R_Zu$ and $\det S_Z=\det R_Z$,
  so $n^*S_Zn$ depends only on $n^*Z$.
- (3.14), (3.15) **[VERIFIED at the level of smooth $S_Z$]**: the functional equation forces
  $S_Z=A_0+B_0Z^*+ZB_0^*+ZC_0Z^*$ (second-order comparison in $t$ re-derived). The mollification and
  local boundedness (lines 1382–1397) **[PLAUSIBLE]**.
- $C_0>0$, $A_1>0$ **[PLAUSIBLE]**, so $F\propto\det(1+ZZ^*)^{-2\beta}$ after an affine change.
- No independent complementary projections **[VERIFIED]** (lines 1445–1462):
  $P(Z)=\det(1+ZZ^*)=1+\|Z\|_F^2+|\det Z|^2$; independence on complementary $E_1\oplus E_2$ gives
  $P(x+y)=P(x)P(y)$; degree in a common dilation is 4 on the left, $\ge6$ on the right if either space
  has an invertible matrix; otherwise all are rank one and $|\det(x+y)|=\|x\|\|y\|$ forces, for
  $x=ab^*$, $y=cd^*$, $c\perp a$ and $d\perp b$, so $E_2$ has real dimension $\le\beta<2\beta$.
- **Consistency check I added [VERIFIED]:** the model $F=c_0\det(1+ZZ^*)^{-2\beta}$,
  $H={\rm adj}(1+ZZ^*)/\sqrt{\det}$, $p(u,b)=(1+|b|^2)^{-2\beta}/A_{2\beta}$ satisfies (3.12) exactly; the
  normalisations match iff $A_{3\beta/2}=(\beta+1)A_{2\beta}$, the same identity as in Step 0. So the
  extremal object really exists and (3.1) is sharp. It is the invariant measure of the Grassmannian
  ${\rm Gr}_2(\mathbb K^4)$ in the affine chart $Z\mapsto{\rm rowspace}[1\ Z]$ (invariant density
  $\det(1+ZZ^*)^{-n\beta/2}$ on ${\rm Gr}_k(\mathbb K^n)$; here $n=4$, exponent $2\beta$), and the plane
  $\{n^*Z=b\}$ is the Schubert variety of 2-planes containing the vector $(n^*,b)$.

### 2.4 §4: proof of Proposition 4.1

**Step 1, smoothing (lines 1541–1631).** $Y=Z+N$, $N\sim\mathcal N(0,\sigma^2{\rm Id}_{2d})$,
$\sigma=e^{J/8}$; $h_0=H(C_+)+2dJ$.
- (4.3) $h(Y)\le h_0+o(1)$ **[VERIFIED]** (max entropy in an enlarged coarse cell).
- Tests $w_y(v)=\prod_iw_i(B_iv_i)$, $w_i\in\mathcal W_j$, $\|B_i\|\le e^{10D}$, $D=Q^6$, depending
  measurably on $y$; $\int w_y^{4/3}=1$. For a tangent $T$: $\rho_{T,y}(s)=\int_Tw_y(v+s)dv$,
  $c_{T,y}=\int_{T^\perp}\rho_{T,y}^2$, and the probability density
  $q_{T,y}(v)=w_y(v)\rho_{T,y}({\rm proj}_{T^\perp}v)/c_{T,y}$.
- (4.5) $\log c_{T_g,y}=\sum_i\log c_{u_i(g)}(w_i(B_i\cdot))+o(1)$ **[PLAUSIBLE]** (product structure at
  $\bigoplus L_{u_i}$, perturbation $e^{-3J}$ against bounds $e^{O(Q^{11})}$).
- $Z'=Z+\eta$, $\eta\sim q_{T_g,Y}$. (4.6) $h(Z',Y)\ge h_0+h(\phi)-o(r)$ **[PLAUSIBLE, main points
  checked]**: this is where (4.2) is used. Condition on $(C_+,V_0)$; compare with the experiment where
  the fine cell is uniform (same kernel afterwards); data processing gives a KL cost
  $4dJ-H(C_-\mid C_+,V_0)=o(r)$; the reference output density is $\le e^{-2dJ}(1+o(1))\phi(y-z')\cdot$(tiny
  factor). The label $V_0$ is needed precisely here: the kernel $q_{T_g,y}$ depends on $g$, and one
  needs it to be nearly constant across the mixture to bound the reference density.

**Step 2, the integrated incidence estimate (lines 1635–1728) [VERIFIED].** With
$b_y(z')=n^{-2}\sum_{a\in S^2}w_y(z'-Z_a)^{4/3}$, $\mathcal F_{g,y}(z')=\mathbb E_{a\sim m_g}w_y(z'-Z_a)$,
$r_g=(k_g^*)^2/(n^3L)$, apply (2.3) at each $(y,z')$ with weights $w(a)=w_y(z'-Z_a)$,
$B=e^{Q^{11}}$, $H=V^{1.5}$:
$$\sum_gr_g\iint\frac{\mathcal F_{g,y}(z')^2}{\sqrt{b_{0,y}(z')}}\phi(y-z')\,dz'dy\le V^{O(1)}.\tag{4.8}$$
(Error terms: $e^{2Q^{11}}e^{V^{1.3}/2}(e^{-L^{0.15}/4}+e^{-2V^{1.5}})$, negligible since $V\le L^{0.08}$.)
Take the relative entropy of the actual law of $(g,Z',Y)$ against this measure; it is
$\ge-\log V^{O(1)}$. Expand, using: $\tilde p_g$ (output density from $m_g$) factorises as
$\phi(y-z')\,\mathcal F_{g,y}(z')\,\rho_{T_g,y}(s)/c_{T_g,y}$ up to $e^{o(1)}$ because all matches of $g$
have the *same* normal coordinate (exact affine graph); $\mathbb E_gD(p_g\|\tilde p_g)=O(A)$;
$\mathbb E\log(\Pi(g)/r_g)\le A$; the density of the normal coordinate $s$ given $(Y,g)$ is exactly
$\rho^2/c$; the tangent part of $Z'$ given $(Y,g,s)$ has entropy $\le h_N+o(1)$,
$h_N=\frac d2\log(2\pi e\sigma^2)$; Gibbs gives $\mathbb E\log b_{0,Y}(Z')\le-h(Z',Y)+h(\phi)+o(1)$. Result:
$$h(Y\mid g)-h_N\ \ge\ \tfrac12h(Y)+\mathbb E\sum_i\log c_{u_i(g)}\big(w_i(B_i\cdot)\big)-o(r).\tag{4.10}$$
I re-derived the whole chain (4.8)→(4.9)→(4.10); signs and constants are right. The $o(r)$ is
$O(A+\log V)$ plus the deficit in (4.2).

**Step 3, upper bound and summation (lines 1732–1768) [VERIFIED].**
(4.11) $h(Y\mid g)\le h_N+\sum_is_i+o(1)$, where $s_i$ = entropy of the tangent coordinate of block $i$
given $u_i(g)$, its normal coordinate, and $Y_{<i}$: chain rule; the normal coordinate of block $i$ is
predicted from $(g,Y_{<i})$ by (4.1) up to Gaussian noise of variance $\sigma^2(1+o(1))$ per real
dimension; the normal parts sum to $h_N$. $\sum_iI_i\le I(X;C)\le I(x;x')=O(A)$ where
$I_i=I(X_i;C_i\mid Y_{<i})$: chain rule, drop the other endpoint's history, data processing.
Choose $(w_i,B_i)$ as functions of $y_{\le i}$ only, near-maximising against $\pi_{y_{\le i}}$ (law of
$u_i(g)$ given $Y_{\le i}$); then by the tower property the test term in (4.10) is
$\sum_i\mathbb EA_{j,D}(\pi_{Y_{\le i}})-o(r)$. Combining:
$$2\sum_is_i\ \ge\ h(Y)+2\sum_i\mathbb EA_{j,D}(\pi_{Y_{\le i}})-o(r),$$
whereas Proposition 3.1 applied to block $i$ conditionally on each past (the conditional laws are finite
Gaussian mixtures; $M=Q^4=o(D)$) and summed gives the same with "$\le$", $+\sum I_i$, and minus the
slack. Hence average slack and average $I_i$ both $\to0$: contradiction with the strictness clause.

### 2.5 List of [GAP]/[ERROR]

- **No [ERROR] found.**
- **[GAP-minor 1]** §3.4, lines 1169–1190 and 1225–1243: joint weak limits of
  (point, matrix $B$, conditional direction measure) and the continuity claims at the boundary of the
  compactification are asserted in prose. I believe them; a referee would want them written as lemmas.
  Repairable (standard Young-measure argument).
- **[GAP-minor 2]** Lemma 3.2, absolute continuity and "$H$ is deterministic" (lines 1289–1363): dense
  measure-theoretic prose; outline is sound. Repairable.
- **[GAP-minor 3]** (4.5)–(4.7): Lipschitz/support bookkeeping "$e^{Q^{11}}$" is asserted with a sketch.
  Exponent arithmetic I checked ($dQ^8\le40Q^{10}\ll J$; $V^{1.5}\le L^{0.12}<L^{0.15}$) is consistent.
- **[Dependency, not a gap in §§2–4]** Hypothesis (4.2) with the label $V_0$ (entropy $O(rJ)$, far more
  than the allowed $o(r)$) can only come from amortising over many scales (§8.7, lines 2942–2953).
  Investigator B should check that the *same* $V_0$ and the *same* law serve at every scale, and that
  the deficit per step is $o(r)$ after dividing by $T/2J$.
- **[Non-effective]** The per-block slack $c_\beta$ is obtained by compactness; no numerical value.
- (2.8), (2.9) not checked in detail (not used in §§3–4).

### 2.6 Constant-carrying computations checked

$A_t$ formula (numerically, both $\beta$); $A_{3\beta/2}/A_{2\beta}=\beta+1$; row-integration identity;
$c_u(w_0/\|w_0\|_{4/3})=\sqrt{\beta+1}$; (3.2); Jacobian $k$; $\iint k\,d\omega\,d\omega=1/(\beta+1)$ and the
isotropic lower bound; duality (3.4) both directions; (3.5), (3.6); first-variation identity (3.3) and that
$\omega$ satisfies it (numerically); (3.8), (3.9); (3.11) Jacobians; (3.13); the model density satisfies
(3.12); $P(Z)=1+\|Z\|^2+|\det Z|^2$ and the non-factorisation; (4.8)–(4.10) sign and constant chain;
$h(\phi)=2h_N$.

---

## 3. The mechanism, for an algebraist

**Set-up as incidence geometry.** Points: the $n^2$ pairs $a=(x,x')\in P^2$. Lines: the motions $g$,
each carrying its match set $S_g$. Two distinct motions share at most one match; two matches lie on at
most one motion. A comparison is a pair of points on a common line. Guth–Katz: there are at most
$\asymp n^3L$ comparisons, and, in the refined form (2.2)/(2.3), a sub-family of points of density
$\alpha$ carries at most $\alpha^{3/2}n^3L$ of them. Few distances ($D\le n/\sqrt L$) means the
configuration is within $e^A=\sqrt L$ of saturating this, and stays so on every large subset.

**What the embeddings do.** If $P\subset F$, every embedding $\sigma$ gives a coordinate $\sigma(x)$, and
the motion $x'=ux+t$ becomes $\sigma x'=\sigma(u)\sigma x+\sigma(t)$. So in $\mathbb R^{2d}$ the points
$(z(x),z(x'))$ on one "line" $S_g$ lie on an affine $d$-plane which is a *product* over blocks of
embeddings, each factor being a plane $\{n_u^*Z_i=b\}$ in $\mathbb K^{2\times2}$ with $u=u_i(g)$
determined by $\sigma_i(u_g)$. This is all the arithmetic that §§2–4 use. (The work of §§5–8 is to show
the images $z(P)$ genuinely fill $d$ real dimensions at some scale, for a suitable choice of
$\asymp W^2$ blocks.)

**Two inequalities with the same main term.** Let $s$ = entropy of a match along its plane, $h$ =
entropy of a match in $\mathbb R^{2d}$.

- *Lower bound from Guth–Katz saturation* (4.10): the dual (entropy) form of the
  $\ell^{4/3}\to\ell^2$ inequality (2.3). In the discrete setting it reads, for any law on
  (motion, match):
  $$2\,\mathbb E\log w(a)\ \le\ \mathbb E\log\frac{\Pi(g)}{k_g^2/n^3L}+2\,\mathbb E_g\,D(\Pi(a|g)\|m_g)+O(1)\qquad\text{for every }w\ge0\text{ with }n^{-2}\textstyle\sum_a w(a)^{4/3}=1$$
  (my derivation, ignoring the $(1+H)^2$ loss and the error terms of (2.3): the relative entropy of the
  law of $g$ against the finite measure $r_g(\mathbb E_{m_g}w)^2$, $r_g=k_g^2/n^3L$, is $\ge-\log$ of its
  mass, and $\mathbb E_{\Pi(a|g)}\log w\le\log\mathbb E_{m_g}w+D(\Pi(a|g)\|m_g)$). The right side is
  $\le3A+O(1)$ under (2.4). Taking $w=(n^2\Pi(a))^{3/4}$ gives
  $\frac32D(\Pi(a)\|{\rm Unif}(P^2))\le3A+O(1)$, the third line of (2.5). Localised by bump functions $w$ in $\mathbb R^{2d}$ it says: *planes must be
  sparsely populated*: $s\ge\frac12h+\sum_i\mathbb E\log c_{u_i}(w_i)-O(A+\log V)$. The term
  $\log c_u(w)$ rewards a test shape $w$ that the planes of direction $u$ cross efficiently, and the
  shape may be chosen separately in every block and at every location. **The loss $O(A+\log V)$ is paid
  once, not once per block**, because it is one inequality about the one planar set $P$.
- *Upper bound from "two lines meet in one point"* (3.1): two planes with directions $u\ne v$ through
  the same point determine it, with Jacobian $k(u,v)$. Hence
  $h+H(\text{two directions}\mid\text{point})+\mathbb E\log k\le2\,h(\text{label})$, i.e.
  $s\le\frac12h+(\text{directional term})$, block by block. After optimising the coupling of the two
  directions, the directional term is *the same functional* $\sup_w\mathbb E\log c_u(w)$ (this is the
  duality of Steps 2–3; the constants $\sqrt{\beta+1}$ and $1/(\beta+1)$ meet).

So the main terms cancel exactly and what remains is the *equality case*. Equality in the upper bound
needs the two plane-labels through a random point to be independent, and that forces, in each block,
the Grassmannian law $\det(1+ZZ^*)^{-2\beta}$ on $\mathbb K^{2\times2}\subset{\rm Gr}_2(\mathbb K^4)$,
the unique "maximally symmetric" configuration of points and planes. But our point is $Z=(z(x),z(x'))$
and Guth–Katz itself says $x$ and $x'$ are nearly independent ($I(x;x')=O(A)$): a product law in the two
endpoint coordinates. **The Grassmannian law is not a product law in any pair of complementary
$2\beta$-dimensional coordinates.** Hence each block is at a definite distance from equality:

> **"Each block of embeddings costs a fixed amount of entropy" means:** in each block the upper bound
> holds with a slack $c_\beta>0$, unless that block carries mutual information between the two
> endpoints. The total slack $c\,r$ must be paid for by $O(A+\log V)$ (non-saturation of Guth–Katz)
> plus $\sum_iI_i\le I(x;x')=O(A)$. With $r\gg A+\log V\asymp W$ blocks this is impossible.

Equivalently (my reading, not stated in the paper): under the spreading hypotheses, the number of
equal-length comparisons is at most $n^3L\cdot\exp(-c\,r+O(\log V))$, i.e. each block of embeddings
divides the Guth–Katz budget by a constant, so $D(P)\gtrsim(n/L)\,e^{cr}L^{-O(1)}$. For comparison, a
generalised arithmetic progression of rank $d$ in a field of degree $d$ has $D\le2^dn$: exponential
growth in the degree is the truth for such examples, so the shape of the statement is right, and the
method cannot give a bounded degree (only $r=O(A+\log V)\cdot\omega(1)$).

**Why one block gives nothing** (sanity check): for the square grid, $r=1$ and $A\approx\frac12W\to\infty$;
the inequality $c\cdot1\le O(A)$ is true. A pure continuum model (uniform measure on a disc, all rigid
motions) has $x,x'$ exactly independent and is consistent too: there $k_g\asymp n$ for all motions, the
comparison count is $n^3$ not $n^3L$, so $A\approx W$. The $\log$ in Guth–Katz comes from motions at all
richness scales $K_0\le k_g\le n/K_0$, which is arithmetic.

**Simplest toy version.** One block, exact structure:

> Let $f$ be a probability density on $\mathbb K^{2\times2}$ and, for each $Z$, $\pi_Z$ a probability on
> $\mathbb P^1(\mathbb K)$ (which planes $\{n_u^*\cdot=n_u^*Z\}$ pass through $Z$, with what weight). Let
> $s$ be the conditional entropy of $Z$ within its plane. Then
> $2s-h(Z)\le2\,\mathbb E_Z\sup_w\int\log c_u(w)\,d\pi_Z(u)$, with equality iff $(f,\pi)$ is an affine
> image of the Grassmannian model. If moreover $Z=(X,C)$ with $X,C$ independent, the inequality is
> strict by a universal amount.

Proof skeleton in the fully paired, uncapped case, five lines: (i) $2s-h(Z)=\mathbb E\log\frac{p_U^2}{f\pi_Z(U)^2}$;
(ii) for any coupling $\gamma_Z$ of two copies of $\pi_Z$,
$2s-h(Z)=-D(Q\|P\times P)-\mathbb E\int\log\frac{k\,\pi\pi}{\gamma}d\gamma\le-\mathbb E\,\mathcal E(\gamma_Z)$;
(iii) $\max_\gamma\mathcal E=\min_a\{\iint aak\,\pi\pi-1-2\int\log a\,d\pi\}$, attained at
$\gamma=aak\pi\pi$; (iv) put $a\pi$ in isotropic position by $B\in{\rm SL}_2$, use
$\iint k\,d\nu d\nu\ge\frac1{\beta+1}$ and $c_u(w_0)=\sqrt{\beta+1}$; (v) equality forces
$p(u,n_u^*Z)p(v,n_v^*Z)=(\beta+1)f(Z)h_u(Z)h_v(Z)$, whose only solutions are
$f\propto\det(S_Z)^{-2\beta}$ with $S_Z$ a Hermitian-quadratic matrix polynomial in $Z$.

An even smaller toy that shows the *type* of argument: for a random point of a finite plane set and two
random lines through it, $H(\text{point})+H(\ell_1,\ell_2\mid\text{point})\le2H(\ell)$ (two lines
determine the point), while a Szemerédi–Trotter-saturated configuration forces a matching lower bound
on $H(\text{point}\mid\ell)$; equality cases are rigid (grids), and a product structure in the wrong
coordinates is not among them.

---

## 4. Essential versus artefact; simplification

**Essential.**
1. The $\ell^{4/3}\to\ell^2$ weighted incidence bound (2.3), valid for arbitrary weights on $P^2$, and
   the saturation hypothesis (2.4). Together they give all three lines of (2.5).
2. Exactness of the affine graphs (all matches of $g$ on one $d$-plane) and product structure over
   blocks, up to exponentially small off-diagonal terms.
3. Full-dimensional entropy of $(z(x),z(x'))$ between two scales (4.2). Without it the local density
   $b_y(z')$ is not controlled by $h(Y)$ and (4.10) fails.
4. The sharp single-block inequality with identification of the equality case, and
   $I(x;x')=O(A)\ll r$.
5. The additivity over blocks: one global incidence inequality with an $r$-independent loss against $r$
   block inequalities each with constant slack.

**Artefacts (technique, could be organised differently).**
Gaussian smoothing $Y$ and the two-noise construction $Z'$; the floor $b_0$; the finite lists
$\mathcal W_j$ and the cap $D$ with "unpaired mass" (only there to make the duality attain its minimum
and to keep tests bounded); the hypothesis on endpoint determinants $e^{-Q^4}$ (used only for unpaired
mass); the tower of exponents $Q^4,Q^6,Q^8,Q^{11},Q^{12}$; the re-derivation §2.6 of the Guth–Katz
point-line bound; "$100W^2$" (see below).

**Can a cruder entropy inequality do, if one only wants some bound on the degree?** *Not in the
obvious sense.* The two bounds are
$s\ge\frac12h+\Sigma-O(A+\log V)$ and $s\le\frac12h+\Sigma+\frac12\sum I_i-c\,r$ with the same
$\Sigma=\sum_i\mathbb EA(\pi)$. If the upper bound is replaced by a non-sharp one with error
$\varepsilon$ per block, the conclusion is $(c-\varepsilon)r\le O(A+\log V)$: useless unless
$\varepsilon<c$, and $c$ is unknown. Weakening the target degree bound ($W^C$, $(\log n)^{o(1)}$) does
not relax this: the per-block constants must still match. What weakening the target *does* buy is on
Investigator B's side (larger $r$ makes every "$o(r)$" budget, including $\log V$ and the entropy
deficit in (4.2), easier), and on the parameter side: from §§3–4 alone, any $r$ with
$r/(A+\log V)\to\infty$ suffices, so the entropy obstruction by itself supports a bound
$W\cdot\omega(1)$ rather than $100W^2$; the square comes from the choice $r\ge Q^2$, $Q=W$, i.e. from
convenience in §§5–8.

**Where simplification seems possible.**
- *Replace compactness by a quantitative stability statement.* The limiting argument (Steps 5–6) could
  be replaced by: "if the two labels are $\epsilon$-independent in KL then $f$ is $\delta(\epsilon)$-close
  to a Grassmannian law", or more directly by exhibiting, for a product law $f=f_X\otimes f_C$, an
  explicit competitor in the duality. This would make $c_\beta$ explicit and the proof much shorter. I
  do not yet see how to do it for arbitrary $f_X,f_C$ and arbitrary $\pi_y$; the gain is global (it
  comes from the consistency between $f$ and the foliations), not local: at the scale of the test
  function the density is flat and "product" is invisible.
- *State the sharp inequality once, cleanly.* The paper never states an underlying sharp analytic
  inequality. My guess (not proved here, not needed by the paper) is that it is
  $\int c_u(w)\,d\omega(u)\le\sqrt{\beta+1}$ for $\|w\|_{4/3}=1$ (an $L^{4/3}\to L^2$ bound for
  the X-ray transform over products of parallel $\mathbb K$-lines in $\mathbb K^2\times\mathbb K^2$,
  extremiser $\det(1+Y^*Y)^{-3\beta/2}$, symmetry group ${\rm GL}_4(\mathbb K)$ acting on the
  Grassmannian). This looks like a member of the Christ / Drouot / Flock family of sharp $k$-plane
  transform inequalities and may be known or provable by their methods; if so, the equality case and
  possibly a stability version could be quoted. **To check in the literature (phase 2).**
- *Decouple the two halves.* Proposition 4.1 could be restated as a clean theorem: "if $(P,\Pi)$ admits
  $r$ block coordinates with properties 1–3 then $\sum\Pi^2\ge e^{c r-O(\log V)}/(n^3L)$", i.e. a
  lower bound on $A$. That statement is useful beyond Assertion A (the proposition is used again in the
  section "Degree inside a box", line 8272, with $A=O(\log T)$) and makes the dependence on $D(P)$
  transparent.
- *Robustness in $D$.* §§3–4 use $D(P)$ only through $A\approx\log(D\,L/n)$. Lemma 2.1 needs
  $D\le n/L^{0.21}$. So if §§5–8 are equally robust (to be asked of Investigator B), the degree
  conclusion should hold under a much weaker hypothesis such as $D(P)\le n/L^{0.3}$, and in general the
  natural statement is: number of usable blocks $\lesssim\omega(1)\cdot\log(D\,L/n)+O(W)$.

**What this half does not give for small $n$.** Everything is asymptotic with $n\to\infty$, $A=o(r)$,
and an ineffective constant. For Erdős–Fishburn-size configurations the transferable content is the
*shape* of the rigidity statement (degree of $\mathbb Q(P)$ is controlled by the defect from Guth–Katz
saturation, exponentially) and Lemma 2.1 (the field is generated by multipliers of rich motions), whose
proof is short, elementary given Szemerédi–Trotter, and has a finite, checkable analogue.

## 5. External dependencies (for §§1–4)

| Used for | Result | Status |
|---|---|---|
| (2.1) | Guth–Katz, Ann. Math. 181 (2015), Prop. 2.5 (arXiv:1011.4105v3): $|G_k(P)|\lesssim N^3k^{-2}$ | statement confirmed from the arXiv text |
| (2.2), (2.7)–(2.9), (2.11) | Guth–Katz Thm 4.5: $L$ lines, $\le B$ per plane, $k\ge3$: $\le C[L^{3/2}k^{-2}+LBk^{-3}+Lk^{-1}]$ $k$-rich points; incidence form Sharir–Solomon, SoCG 2015, Thm 1 (arXiv:1501.02544) | GK Thm 4.5 confirmed; Sharir–Solomon located, statement as I remember it, not re-read |
| plane cap $n$ | Guth–Katz Prop. 2.8 (lines $L_{pq}$, fixed $p$, pairwise skew) | confirmed |
| §2.6 only | Guth, polynomial partitioning for varieties (arXiv:1410.8871), Thm 0.3; Szemerédi–Trotter | not needed if GK Thm 4.5 is quoted |
| Lemma 2.1 | Complex Szemerédi–Trotter: Tóth; Zahl, DCG 54 (2015), Cor. 1.3 (arXiv:1203.4600v3) | confirmed: $O(m^{2/3}n^{2/3}+m+n)$, no restrictions |
| §3, §4 | Only textbook information theory: chain rules, data processing, Gibbs, Pinsker, maximum entropy of Gaussians, lower semicontinuity of KL. **No Brascamp–Lieb, Shearer or other named entropy inequality is quoted**; the sharp inequality is proved from scratch | n/a |

## 6. Next steps I would take

1. Numerical experiment on (3.1): for simple product laws (Gaussian $X\perp C$, a few direction laws)
   compute both sides and see the slack; gives a feeling for $c_\beta$ and tests the inequality
   independently of the paper's proof.
2. Literature check of the sharp X-ray inequality on $\mathbb K^{2\times2}$ (Christ, Drouot, Flock;
   Radon transforms on Grassmannians / matrix spaces) and of stability versions.
3. Write Proposition 4.1 as "lower bound on $A$ in terms of $r$" and try to remove the label $V_0$ and
   the two-noise construction (work directly with a mollified measure).
4. With Investigator B: confirm that the hypotheses of §4.1 are exactly what §8.7 delivers, in particular
   (4.2) with $V_0$, the identification of each orbit type with a $\mathbb K^{2\times2}$ block and its
   endpoint projections, and (4.1).
5. Falsifiable prediction to test on examples: for lattice boxes in fields of growing degree, the
   normalised comparison count $\mathcal Q(P)/(n^3\log n)$ should decay exponentially in the number of
   blocks.
