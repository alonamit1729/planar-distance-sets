# Reviewer, phase 8: audit of D-phase7 (MS$_{\rm CM}$ for every CM field; Lemma 8.1; the conditional main theorem)

Written 19 Dec 2026. Audited: `D-phase7-general-fields.md` ("D7"). Scripts and logs: `../code/R/p8/` (§4).
"D6" = `D-phase6-dense-subsets.md`, "E6" = `E-phase6-cm-periodic.md`, "C4" = `C-phase4-cK-theorem.md`, "R3" = `R-phase3-box-audit.md`.
§1 was worked out before I read D7's proofs (only its §0 and the statements). Verdicts: §0 (filled in last).

## 0. Verdicts

**Bottom line.** I found no error that changes a statement. Two small fixes (F1, F2 below) and a list of places
where D7 says "as in D6" without rewriting the argument for $g\ge2$. The algebra (§2), Theorem E$_{\rm CM}$ (§§3–4),
Lemma 8.1 and the implication of §9 were checked line by line and are correct. Theorem MS$_{\rm CM}$ itself stays a
proof draft: its last three steps (Proposition N$_{\rm CM}$, (7.1), Step 3) are transfers of D6 §§6–7 that are stated,
not written.

| statement (D7) | verdict |
|---|---|
| Lemma 2.1 (finite fibres, $K^1$) | CORRECT |
| Lemma 2.2 (fibre = ideals of one class in a box) | CORRECT |
| Lemma G ($r_{\mathfrak a}(\nu)\ge w\,2^{\omega_{\rm split}-\lvert\mathcal G\rvert^2}$, every norm) | CORRECT. Rederived; 0 violations for all classes of $d=-20,-23,-39,-47,-71$ up to $10^6$–$2\cdot10^6$ (§4.2). The proof gives the better exponent $\sum_h(m_h-1)\le\lvert\mathcal G\rvert(\lvert\mathcal G\rvert-1)$ |
| Lemma 2.4 (window factorisation, exactly $w$-to-one) | CORRECT. Principal window primes are necessary: with non-principal ones the count identity fails for most $\nu_2$ (§4.2) |
| density of $\mathcal P_{\rm pr}$ is $1/(2h_K)$, $\sum 1/N\mathfrak p\to\infty$ | CORRECT (prime ideal theorem in the principal class of $K$; primes of $K$ of relative degree 1 come in pairs over $F$) |
| (1.1) unit equivariance; reduction to balanced boxes | CORRECT |
| §3.1 (3.1), §3.2 (3.2), (3.3) | CORRECT (checked $(1+\frac1p)(1-\frac1p)^2\le1-\frac1p+\frac1{2p^2}$; Mertens for split primes is classical) |
| Lemma X$_{\rm CM}$ (i)–(iii) | CORRECT given Lemma R$_{\rm CM}$ (first claim) and C4 Theorem A; exponents $0.327$ and $1.77$ rechecked |
| §3.5 assembly, incl. $\theta\bar b\in\mathfrak M\Rightarrow\theta\in\mathfrak M$ and the order of constants | CORRECT |
| Lemma 4.0 | CORRECT |
| §4.1 sieve weights, (4.1), (4.2) | **CORRECT-AFTER-FIX (F1)**; the fundamental lemma for prime ideals is a citation I could not open (see §3.4) |
| Lemma 4.2 (one lattice) | CORRECT |
| Lemma 4.3 (dichotomy) | CORRECT; exponents checked ($\min\ge c\,\mathsf y^{-1/(5g)}$, $2H/\varrho\asymp\mathsf y^{-1/(2g)}\log^4$) |
| §4.3 (residue classes, $J$ as a product of $g$ Bessel factors, Ramanujan-type sum) | CORRECT; (4.3)–(4.4) reproduced numerically in $\mathbb Q(\zeta_{12})$ for a balanced and a $4{:}1$ box (§4.4) |
| **Lemma R$_{\rm CM}$** | CORRECT-AFTER-FIX (F1), given the fundamental lemma |
| **Theorem E$_{\rm CM}$** | CORRECT given Lemma R$_{\rm CM}$, C4 Theorem A, Mertens. "Far in one coordinate is minor" **is proved** (it is the product form of $J$ in (4.3) plus the dichotomy), not only computed |
| Proposition F$_{\rm CM}$ (i)–(v), incl. "all patterns at $M$ are equally frequent" | CORRECT given Hecke's theorem for Grössencharacters of $K$ mod $M$. The flagged claim is right and is visible numerically ($\mathbb Q(\sqrt{-23})$, $M=2$: deviation halves with each non-principal split prime, §4.3) |
| Lemma T$_{\rm CM}$ | CORRECT given E6 LG$_{\rm CM}$(c) (audited) and C4 Theorem A |
| Proposition N$_{\rm CM}$ | NOT-CHECKED line by line: one paragraph, "D6 §6 word for word". Inputs (E6 NK$_\infty^{\rm gen}$, Cor. 2.4 inequality) are audited and correct; equality check $F=1_{P(1)\times\hat{\mathfrak a}}$ gives $4^g=(4/\pi)^g\pi^g$ |
| **Theorem MS$_{\rm CM}$** (§6) | **PROOF-DRAFT, no error found.** Constant, order of limits, uniformity in the shape and in the class of $\mathfrak a$: correct. Steps 0, 1, 3 are substitution lists into D6 §7; I checked that each substitution is consistent, not that the rewritten proof closes |
| §7.1 ($\mathbb Z[\omega]$, $0.7045$) | table spot-checked (dual lattice, covolume, $w=6$, $P_1\ge7$, constant $2\sqrt3\,b/\pi$): CORRECT rows; status = that of MS$_{\rm CM}$ with $g=1$, $h=1$ |
| §7.2 (nine fields; split prime of norm 2 for $d=-7$) | CORRECT remarks; $c_{\mathbb Q(\sqrt{-7})}=1.2207$ recomputed by hand from the Euler product ($1.2208$) |
| §7.3 (class number $>1$) | CORRECT description ($\mathcal G\cong\mathrm{Cl}^2$ for $g=1$: confirmed, e.g. $\lvert\mathcal G\rvert=1$ for $d=-20$, $2$ for $-39$) |
| §8.1 items 1, 2, 4 | CORRECT observations |
| **Lemma 8.1** (the field of a bounded box is $K(S)$) | **CORRECT** (rederived in §1.1 before reading; same proof) |
| §8.2 ($r_*$, Lemma G and 2.4 for $U^1$-orbits) | plausible; NOT-CHECKED |
| §8.3 Theorem E$_{\rm nc}$, §8.4 $m_K$, §8.5 | NOT-CHECKED; D7's own tags (sketch / heuristic / open) are right. Nothing here may be quoted as a result |
| **Conditional Main Theorem** (§9), items 1–3 | **CORRECT as an implication** from Theorem B2 in the form signed in R3 and MS$^*(\kappa_0)$. One presentational point (F2) |
| Corollary "$K(P)=\mathbb Q(\sqrt{-3})$ or $K(P)$ is not CM", conditional on Price only | CORRECT as an implication from MS$_{\rm CM}$ + C4 Theorem C + Lemma 8.1; so its status is that of MS$_{\rm CM}$ (proof draft). State it with $c<c_0\min(\theta,0.9730)$; the number $0.8757$ rests on the campaign's reading of Price's constants, which is not audited here |

**Fixes.**

- **F1 (§4.1, §4.2 case (I); needed for $g\ge2$).** D7 writes "$V_{\mathcal Q}\ge c(\log z)^{-2g}$" and "$\kappa_0=2g$". With that
  bound the step "$C\mathsf y(\log\mathsf y)^{-3}\le Ce^{-s}V_{\mathcal Q}\mathsf y$" (after Lemma 4.3, $H=(\log\mathsf y)^4$) is false for $g\ge2$.
  The true bound is $V_{\mathcal Q}\ge\prod_{N\mathfrak p\le z}(1-1/N\mathfrak p)^2\ge c_F(\log z)^{-2}$ (Mertens in $F$; in fact $(\log z)^{-1}$,
  split primes only), and the sieve dimension is $2$, not $2g$. With it the step holds. Also read every "$e^{-s}$" as
  $e^{-s_0}$, $s_0=1/(20\gamma)$: for small $z$ the true $s$ is huge and "$(\log\mathsf y)^{-3}\le e^{-s}V$" would fail; nothing
  downstream uses more than $e^{-1/(20\gamma)}$.
- **F2 (§9.2 item 1).** "$K(P)=\mathbb Q(\sqrt{-3})$; equivalently $P$ is similar to a subset of the triangular lattice" is
  true but the second half has no content by itself for a finite set (clear denominators). The content is items 2
  and 3. In the paper, state item 1 as $K(P)=\mathbb Q(\sqrt{-3})$ and items 2–3 as the lattice statement.
- Cosmetic: Lemma 8.1 needs only $M^{-1}$ (not $M^{-2}$); $n_2$ depends on $T$, $K_0$ and its finitely many subfields.
  Lemma 4.3, last line: if $N\mathfrak f>2A$ no ideal of $\mathcal C_A$ is divisible by $\bar{\mathfrak f}$, so $\mathcal B_A=\emptyset$; say so.

---

## 1. Before reading the proofs

### 1.1 Section 9 from the box theorem and MS$^*$ (my derivation)

Input (R3 §2, signed form): for $s\in(0,1-c/(\theta c_0)]$ there are $T^*(s)$, $n_0'$ with: $n\ge n_0'$,
$D(P)\le cn/\sqrt{\log2n}$ $\Rightarrow$ some $S\subset P$, $|S|\ge(1-s)c_0n$, has a box of parameter $\le T^*$ in a
conjugation-stable $K_0$, $\log|d_{K_0}|\le T^*$; $K(P)=K(S)\subset K_0$.

1. *One ideal.* $m_zz\in\mathfrak a$, $m_z\le e^{T}$ $\Rightarrow$ $z\in\mathfrak a_1:=L^{-1}\mathfrak a$, $L=\mathrm{lcm}(1..e^T)\le e^{1.04e^T}$. $L$ is
   doubly exponential in $T$ but depends on $T$ only. $N\mathfrak a_1=L^{-d}N\mathfrak a$ and $\prod R_\sigma\le|S|e^TN\mathfrak a$ give
   $|S|\ge\delta'\prod R_\sigma/N\mathfrak a_1$, $\delta'=e^{-T}L^{-d}$. So $S$ is a subset of density bounded below (in terms of
   $T^*$) of the model set of one ideal. MS$^*$ must hold for every fixed $\delta'$: it is stated that way.
2. *Uniform threshold.* The threshold of MS$^*$ may depend on $(K_0,\mathfrak a_1,\delta')$ and must not depend on the
   radii. Fields: finitely many (Hermite, $|d|\le e^{T^*}$; this bounds the degree). $\delta'$: one value. Ideals:
   $\mathfrak a\mapsto\alpha\mathfrak a$ is a similarity that changes the radii and keeps $\prod R_\sigma/N\mathfrak a$, so *if the threshold
   is uniform in the radii* it depends on the class only: finitely many. So the whole argument needs MS$^*$ with a
   threshold uniform in the shape of the box. D7's MS$^*$ has the quantifiers in this order ($n_1$ before "for all
   radii"), and for CM fields §6 proves it in this form (units of $F$ rebalance; the compactness argument is run for
   balanced radii only). Correct.
3. *Constants.* $x/\sqrt{\log x}$ is increasing and $(1-s)c_0n\le|S|\le n$, so
   $D(P)\ge D(S)\ge\kappa_0(1-s)c_0\,n/\sqrt{\log n}$; contradiction with $D(P)\le cn/\sqrt{\log 2n}$ as soon as
   $c<\kappa_0(1-s)c_0$. $s$ is free in $(0,1-c/(\theta c_0)]$, so the conditions are $c<\theta c_0$ and $c<\kappa_0c_0$. Matches D7.
4. *Field.* The contradiction shows $K_0=\mathbb Q(\sqrt{-3})$; then $K(P)\subset\mathbb Q(\sqrt{-3})$ and $K(P)\not\subset\mathbb R$ ($P$ is
   not collinear), so $K(P)=\mathbb Q(\sqrt{-3})$. **No statement "$K(S)=K_0$" is needed for this.** It is needed for the
   variant "MS$^*$ known only for CM fields": there one gets "$K_0=\mathbb Q(\sqrt{-3})$ or $K_0$ is not CM", and to turn it
   into a statement about $K(P)$ one must exclude a CM field $K(P)$ sitting inside a non-CM $K_0$.
5. *The worry "S lies in a subfield of $K_0$".* If $S'=(S-a)/(b-a)\subset K'\subsetneq K_0$, $k=[K_0:K']\ge2$: $S'$ lies in
   the fractional ideal $\mathfrak a'=\mathfrak a''\cap K'$ of $K'$ ($\mathfrak a''=L^{-1}(b-a)^{-1}\mathfrak a$) and in the box with radii
   $\rho_{\sigma'}=\min_{\sigma|\sigma'}R''_\sigma$. $\prod_{\sigma'}\rho_{\sigma'}^k\le\prod_\sigma R''_\sigma$ and
   $N_{K'}(\mathfrak a')^k=N_{K_0}(\mathfrak a'O_{K_0})\ge N_{K_0}(\mathfrak a'')$, so $\prod\rho_{\sigma'}/N\mathfrak a'\le(C_T|S|)^{1/k}$, and an ideal lattice has
   $\le C_{K'}(1+\mathrm{vol}/N)$ points in a box (rebalance by units of $K'$; nonzero elements have $|N|\ge N\mathfrak a'$).
   So $|S|\le C(1+(C_T|S|)^{1/2})$: impossible for large $|S|$. This is Lemma 8.1, and it is also the reason why MS$^*$
   is not contradicted by triangular-lattice discs inside ideals of $\mathbb Q(\zeta_{12})$ (they are not dense there).

Belief before reading: the implication is correct provided MS$^*$ is uniform in the shape.

### 1.2 What could go wrong in MS$_{\rm CM}$ beyond the quadratic case (my list, with what I found)

| risk | outcome |
|---|---|
| unbalanced boxes; $O_F^\times$ | (1.1) is right: $z\mapsto\varepsilon z$ is a similarity, preserves $\mathfrak a$, $\mathfrak a^*$, $\mathfrak f_{\mathfrak a}(t)$, maps $P(X)\to P(\varepsilon X)$ and major arcs to major arcs *because* the width is $\mathsf K/\sqrt{X_j}$ per coordinate. A bounded imbalance $c_F$ remains and is harmless (Lemma 4.0, lattice point counts) |
| $\theta$ rational in one coordinate only / close in one coordinate only | by definition minor. Proof: Lemma 4.3 produces at most one $t\in K$ (diagonal), and then $\eta=\phi-t$ has some $|\eta_j|\sqrt{Y_j}>\mathsf K_1$, which kills the product $J=\prod_jJ^{(j)}$. So the definition is exactly what the proof needs; verified numerically for the *sifted* sum (§4.4), which D7 had only done for fibre sums |
| fibres with a class group: not every pattern is an element | Lemma 2.2 + Lemma G (lower bound for every norm) + characters of $\mathcal G^{(M)}$ in Prop. F. Correct |
| window primes | principal prime factors, density $1/(2h_K)$: enough mass. Necessary (§4.2) |
| sieve over $F$: dimension, fundamental lemma | dimension 2 (D7 says $2g$: F1). Fundamental lemma: citation, see §3.4 |
| type I sums for $\mathfrak c\mathfrak a$ not of the form $\alpha\mathfrak a$ | Lemma 4.2 works with lattices; Lemma 4.3 replaces Dirichlet. Correct, and simpler than D6 |
| count of norms and local types for non-principal $\mathfrak a$ | C4 Theorem A and E6 LG$_{\rm CM}$(c), both audited. Note (R7 audit of E6): for non-principal $\mathfrak a$ the convergence is slow ($0.83$ of the limit at $10^7$); the theorem is asymptotic |

---

## 2. Section 9 and Lemma 8.1, line by line

- §9.1 definition of a box: agrees with B2 l. 13–16 and R3. MS$^*(K_0,\kappa)$: quantifier order is right (§1.1.2).
  "MS$^*$ for CM $K_0$ is MS$_{\rm CM}$": yes; $|S|\ge n_1$ forces $|M_R|$ large, and then (balanced after a unit)
  $|M_R|\asymp\prod R_j^2/N\mathfrak a$, so density relative to $\prod R_\sigma/N\mathfrak a$ and relative to $|M_R|$ are equivalent.
  $\kappa_0<c_{K_0}$ for every CM $K_0\ne\mathbb Q(\sqrt{-3})$ needs C4 Theorem C ($c_K\ge0.9730$, audited in R5).
- §9.2 proof. Choice of $s$: fine. The final box has parameter in $(\sqrt{T^*},T^*]$, hence is a box of parameter $T^*$
  (all conditions are monotone in $T$; the degree bound too). $\delta'=e^{-T^*}M^{-d}$: right. Finite data: right.
  Chain of inequalities: right ($(1-s)c_0\le1$). Item 2: $\mathfrak a_1$ principal; number of lattice points in the disc
  $\le C(1+R^2/N\mathfrak a_1)\le C|S|/\delta'$: right. Item 3 = R3 item 3 (not rechecked). Extremizer paragraph: right.
- Corollary with Lemma 8.1: right; take $n\ge n_2(T^*,K_0)/((1-s)c_0)$ over the finite list as well (D7's $n_3$).
- Lemma 8.1: every step checked (see §1.1.5). $S'\subset K(S)$ is C1 Lemma 1.1; $\mathfrak a'\ne0$ because $1\in S'$.
- The hypothesis MS$^*(\kappa_0)$ quantifies over all conjugation-stable non-real fields; the proof uses it only for
  $K_0\in\mathcal L(T^*)$, and by Lemma 8.1 only for $K_0=K(P)$.

**Verdict: CORRECT** (F2 is presentational). What it rests on outside this file: Theorem B2 in R3's form; nothing else.

## 3. MS$_{\rm CM}$, line by line (only the points where I had to work)

### 3.1 §2 (algebra)

Lemma G: for $a_{\mathfrak p}\ge1$ the exponent $k_{\mathfrak p}=+1$ is in the box $[-b,a]$, for $a_{\mathfrak p}=0$ the exponent $-1$ is; subsets
$T$ give distinct ideals; the product is in $\mathcal P^1$ iff $\prod_Tg_{\mathfrak p}=1$. Subsets of an $n$-set of size $\equiv0$ mod
$m$: $\ge2^{n-m+1}$ (complete any subset of the last $n-m+1$ by a subset of the first $m-1$ of the right size). At
most $|\mathcal G|$ values $h$, $m_h\le|\mathcal G|$. Correct. $\mathcal G$ is a quotient of $\mathrm{Cl}(K)$ via $\mathfrak c\mapsto\bar{\mathfrak c}/\mathfrak c$ (onto
$\mathcal J$; principal $\mapsto\mathcal P^1$). Lemma 2.4(b): $(x)$ is supported above $\mathcal W$ because $(x)(\bar x)=\nu_1O_K$; $(y)\mathfrak a^{-1}$ is
prime to $\mathcal W$ because its relative norm is; so $(x)=\mathfrak B_1$ and $x$ is determined up to $\mu_K$. Correct.

### 3.2 §3

(3.1): the first factor is the number of $\nu$ with $\nu_1\in\mathcal G_{\mathcal W}$, $\le A_{\mathfrak a}(X)$. (3.2): Lemma G with
$\omega_{\rm split}\ge$ the truncated count. Lemma X(i): $\mathbb EV_{\boldsymbol{\mathcal Q}'}$ has the factor
$1-\frac3{2p}+\frac3{4p^2}$ on $\mathcal W$, which is $\le(1-\frac1p+\frac1{2p^2})(1-\frac1{2p}+\frac1{p^2})$. Right. §3.5: the off-diagonal
frequency is $\theta\bar b$ ($\langle\theta\bar y,b\rangle=\langle\theta\bar b,y\rangle$); $\mathfrak f_{\mathfrak a}(t/\bar b)\mid\mathfrak f_{\mathfrak a}(t)(\bar b)$; $Y=X/m$ is not
balanced with absolute constants but Lemma R is uniform in the shape. $x_0$ covers $\mathsf y\ge Y_0$, $z\le\mathsf y^{2\gamma}$,
$z\ge P_2$, $N\mathfrak e\le\log x$. Right.

### 3.3 §4

Lemma 4.2: number of lines $\le C\varrho^{2g-1}\ell/\mathrm{covol}$, each $\le\min(C\varrho/\ell,1/(2\|\cdot\|))$, product
$=C(\mathsf y/N\mathfrak c)\min(1,\ell/(\varrho\|\cdot\|))$ and $\max_k\|\langle\phi,b_k\rangle\|\ge c\,\ell\,\mathrm{dist}(\phi,\Lambda^*)$. Right.
Lemma 4.3: $t_{\mathfrak c}-t_{\mathfrak c'}\in(\bar{\mathfrak c}\bar{\mathfrak c}')^{-1}\mathfrak a^*$, minimum $\ge c(4A^2)^{-1/2g}\ge cD^{-2/g}$. Right.
§4.3: $M=N\mathfrak f\in\mathfrak f$, so $\psi$ is a character of $\mathfrak a/M\mathfrak a$; $|\mathcal R|/M^{2g}=\prod_{\mathcal Q\setminus\mathcal Q'}(1-1/N\mathfrak p)^2$; cell
comparison; $J$: for one disc $\int_{|u|\le\rho}e(2\mathrm{Re}(\eta\bar u))du=\rho J_1(4\pi|\eta|\rho)/(2|\eta|)$, bounded by
$\pi\rho^2\min(1,(|\eta|\rho)^{-3/2})$. The Ramanujan-type sum: $\psi$ trivial on $\mathfrak d\mathfrak a$ iff $\bar{\mathfrak f}\mid\mathfrak d$; value
$\prod_{\mathfrak P\mid\mathfrak f}(N\mathfrak P-1)^{-1}$ if $\bar{\mathfrak f}\mid\mathfrak Q$ squarefree, else 0. Right. Conclusion: for $\phi\notin\mathfrak M$ the single
$t$ of case (II) has $N\mathfrak f>Q_1$ or some coordinate far. Right.

### 3.4 The fundamental lemma for prime ideals (citation)

Iwaniec–Kowalski Lemma 6.3 is the fundamental lemma in the form D7 quotes (weights $\lambda^\pm_d$, $|\lambda|\le1$,
support $d<y$, main term $(1+O(e^{-s}))\prod(1-g(p))$ under the dimension condition), for rational integers; I
write this from memory, not from the book. The beta-sieve weights are defined through the ordered prime factors
of $d$ and sizes of partial products, and the proof estimates sums of $g$ over ranges of sizes; with primes of $F$
ordered by norm (ties in any order) nothing changes. I regard the transfer as standard and true. For the paper:
either one sentence ("the construction uses only a totally ordered set of primes with a size function") with a
reference where the sieve is run over ideals, or a reference to a fundamental lemma stated for ideals. **This
citation is the one external item of §§2–4 that nobody in the campaign has checked against a source.**

### 3.5 §5

Prop. F$_{\rm CM}$. (i) Hilbert 90 for $K$ and for each $K_v$, weak approximation for $K^\times$, and "the intersection
of a dense subgroup with an open subgroup is dense in it": right, also at ramified $v$. (ii) $\mathcal G^{(M)}\cong\mathcal G$:
right. The elements of $\Phi_\nu$ with pattern $\pi$ are $d_\pi s'$, $s'\in K^{1,(M)}$, and $d\bmod M\mathfrak a=(d_\pi\bmod M\mathfrak a)\cdot(s'\bmod M)$,
so $H(d/R,d\bmod M)$ is a continuous function of $\kappa(s')\in\Gamma$. (iii) $\psi'(\mathfrak c)=\psi(\bar{\mathfrak c}/\mathfrak c)$ is a Hecke
character mod $M$: on $(\alpha)$, $\alpha\equiv1$, it is $\xi_\infty(\bar\alpha/\alpha)$. Nontrivial iff $\psi\ne1$. It is $1$ at inert primes of
$K/F$, but those have density 0 among the primes of $K$, so Hecke gives mean 0 over split $\mathfrak p$; lower density
$\ge\frac13$ of $\{\mathrm{Re}\le\frac12\}$: right. (iv) Denominator of (5.1) $=1+O(|\mathcal G|(\sqrt3/2)^{k_1})$: the classes of
$\mathfrak J'(j')$ are equidistributed in $\mathcal G$ over the box, for each pattern separately; so all patterns have the same
number of elements up to $1+o(1)$. This is the flagged claim; it is right. Non-typical $\nu$ by the sieve: right.
(v) Limit measure: one $O^1_{K,v}$-orbit per pattern at split $v$, one orbit at inert and ramified $v$: right.
Lemma T$_{\rm CM}$: inclusion–exclusion over $2^g$ boxes of proportional volume; right given LG$_{\rm CM}$(c).

### 3.6 §6

Constant: $D\ge(\delta_\infty-2c')A_{\mathfrak a}(4R^2)$ and $|S|\sim\pi^g\delta_\infty\prod R_j^2/\mathrm{covol}$ give
$\beta_K4^g\sqrt{|d_K|}/((2\pi)^g\sqrt{d_F})=(2/\pi)^g\sqrt{d_FN\mathfrak d}\,\beta_K=c_K$. Right; for $\mathbb Q(i)$: $0.9730$, for $\mathbb Q(\sqrt{-3})$:
$0.7045$. Step 2: $N\mathfrak f\le Q\le k$ divides $k!$ and lies in $\mathfrak f$, so $\langle t,M_ky\rangle\in\mathbb Z$; $|\xi_j|\le\mathsf K/(2R_j)$. Right.
Not rewritten (and so not verifiable line by line): (7.1) for $K_{\mathbb R}\times\hat{\mathfrak a}$, Step 3's bookkeeping with
$\mathrm{covol}(\mathfrak a)$, Proposition N$_{\rm CM}$. I see no reason for any of them to fail (they do not use $g=1$ or
principal ideals), but they are the difference between "proof draft" and "proved".

## 4. Numerics (`../code/R/p8/`)

### 4.1 D7's scripts rerun

`cm_fibres.py -3|-23|-20 1000000` and `cm_quartic_fibres.py 12 12`, `24 6`: output identical to D7's five logs
(`rerun_*.log`; the discriminant argument is negative). Every number quoted in D7 §§2, 3, 7 is in those logs.

### 4.2 Lemma G and the window identity, all ideal classes (`t1_forms.py`, `t1_forms_{20,23,39,47,71}.log`)

Independent code (reduced forms; $r_f(n)$ for every class, $n\le10^6$, $2\cdot10^6$ for $-23$).

| $d$ | $h$ | $\lvert\mathcal G\rvert$ | $\min r/(w2^{\omega_{\rm split}})$ over all classes | Lemma G bound | identity, principal window primes | identity, non-principal primes |
|---|---|---|---|---|---|---|
| $-20$ | 2 | 1 | $1$ | $2^{-1}$ | 0 failures of 457 | holds as a count (genus theory), but there is no element of norm 7 to factor out |
| $-23$ | 3 | 3 | $2^{-2}$ ($n=78$; $n=6$) | $2^{-9}$ | 0 of 394 | fails for 3474 of 3620 ($m=13\cdot29$) |
| $-39$ | 4 | 2 | $2^{-1}$ | $2^{-4}$ | 0 of 244 | fails for 7144 of 8171 ($m=5\cdot11$) |
| $-47$ | 5 | 5 | $2^{-4}$ | $2^{-25}$ | 0 of 136 | fails for 7161 of 7285 ($m=7\cdot17$) |
| $-71$ | 7 | 7 | $2^{-5}$ | $2^{-49}$ | 0 of 78 | fails for 9738 of 10504 ($m=5\cdot19$) |

So Lemma G holds with much room, and "principal factors" in the window is not a convenience.

### 4.3 Patterns at $M$ (Prop. F$_{\rm CM}$ (iv)) (`t1_forms_23.log`, part (P))

$\mathbb Q(\sqrt{-23})$, the split non-principal prime 2, $\nu=4m$, $m$ odd: the pattern $(1,1)$ is $\{d=2d'\}$, a fraction
$r(m)/r(4m)$ of the fibre; Prop. F predicts $\frac13$ for typical $\nu$. By the number $k$ of non-principal split
primes dividing $m$: mean $|f-\frac13|=0.51,\ 0.25,\ 0.13,\ 0.071,\ 0.042$ for $k=0,1,2,3,4$ (59347 values). Halving per
prime, as the character sum in (5.1) says; for $k=0$ the patterns are as unequal as possible ($f\in\{0,1\}$), which is
why "typical" is needed.

### 4.4 Sifted exponential sums in $\mathbb Q(\zeta_{12})$ (`t3_sifted.py`, `t3_sifted_16_16.log`, `t3_sifted_32_8.log`)

$\mathcal Q$ = the four primes of $\mathbb Q(\sqrt3)$ above 13 and 37; 215857 (resp. 215605) lattice points in the polydisc of
radii $(16,16)$ (resp. $(32,8)$); sifted proportion $0.6516$, $0.6508$ against $V_{\mathcal Q}=0.6507$. Ratio of the sifted sum to
$V_{\mathcal Q}\mathrm{vol}/\mathrm{covol}$ against the product of Bessel factors of (4.3): $(0.05,0.05)$: $0.9075$ / $0.9053$;
$(1.5,0)$: $-0.0142$ / $-0.0135$; $(0,1.5)$: $-0.0125$ / $-0.0135$; $(1.5,0.05)$: $-0.0136$ / $-0.0129$; $(1.5,1.5)$:
$0.0003$ / $0.0002$; same for the $4{:}1$ box. So (4.4) holds with $q=1$, and one far coordinate is enough.

### 4.5 Exact $D(S)$ in $\mathbb Q(\zeta_{12})$ (`t2_zeta12.py`, `t2_zeta12_R6.log`)

$M(6,6)$: 4403 points, $D=2294$, $D\sqrt{\log n}/n=1.51$. For each subset, the ratio of $D(S)/|S|$ to $D/n$ of the full
balanced model set of the same cardinality (the theorem says $\liminf\ge1$):

| $S\subset M(6,6)$ | $\lvert S\rvert$ | $D(S)$ | ratio |
|---|---|---|---|
| random half | 2216 | 2294 | 1.94 |
| $a_0$ even (index-2 subgroup, not an ideal) | 2215 | 2291 | 1.94 |
| half of the physical disc; half of the internal window | 2223 | 2235 | 1.88 |
| classes $\{a_2,a_3$ even$\}$ mod 2 (index 4, not an ideal) | 1107 | 1775 | 3.00 |
| the prime ideal $(1+\zeta^3)$ above 2 (index 4) | 1103 | 603 | 1.002 |
| smaller disc, or smaller window, radius $6/\sqrt2$ (model sets of ratio $2{:}1$) | 2133 | 1132 | 0.979 |

The only near-extremal subsets are model sets themselves (of an ideal, or of another shape), as the norm Kneser
picture says. The value $0.979<1$ is a model set of a different shape at $n\approx2000$: finite-size shape dependence,
consistent with an asymptotic statement only. Shapes: full model sets of equal volume with $R_1/R_2=1,2,4$ have
$D\sqrt{\log n}/n=1.483,\ 1.461,\ 1.471$, and $R_1/R_2=2+\sqrt3$ (a unit) reproduces the balanced one exactly
($n=1513$, $D=829$). As D7 says, such tables cannot test the constant.

## 5. Final assessment

**May be stated as "Theorem (proved, audited once)":**
- Lemmas 2.1, 2.2, G, 2.4 (fibres of the relative norm in a CM field; window factorisation).
- Lemma 8.1 (a set with a bounded box in $K_0$ generates $K_0$).
- The Conditional Main Theorem of §9 **as an implication** from (A), (B$'$), (C) and MS$^*(\kappa_0)$, with F2.
- Theorem E$_{\rm CM}$ and Lemma R$_{\rm CM}$, with F1, *given* the fundamental lemma for prime ideals (say so in the
  statement until the citation is checked), C4 Theorem A and Mertens for split primes.
- Proposition F$_{\rm CM}$ and Lemma T$_{\rm CM}$, given Hecke's theorem for Grössencharacters and E6 LG$_{\rm CM}$(c).

**"Theorem (proof draft)":**
- Theorem MS$_{\rm CM}$ (all CM fields, all ideals, any shape), hence MS$(\mathbb Q(\sqrt{-3}),1)$ with $0.7045$ and the nine
  fields of §7.2. Missing for "proved": Proposition N$_{\rm CM}$ and Steps 0, 1, 3 of §6 written out for
  $K_{\mathbb R}\times\hat{\mathfrak a}$; the fundamental-lemma citation; and it inherits whatever is still open in the D6 audits.
- The corollary "large $P$ with $D\le cn/\sqrt{\log2n}$, $c<c_0\min(\theta,0.9730)$: $K(P)=\mathbb Q(\sqrt{-3})$ or $K(P)$ is not a CM
  field", conditional on Price's (A), (B$'$), (C): the implication is audited, the input MS$_{\rm CM}$ is a draft.

**Only "Claim / Conjecture" (or "programme"):** Theorem E$_{\rm nc}$, the constant $m_K$, (NC-A), (NC-F), (NC-C), and
MS$^*$ for non-CM fields. The numbers $m_K\approx2.5,3.4,5.1$ are heuristic.

**Probabilities (mine).** MS$_{\rm CM}$ true as stated: 90%. The written proof complete and correct after F1, with the
citations true: 60% (the 40% is almost all "a transfer from D6 that was not written hides a real step", not a
suspected false statement). §9 correct as an implication: 95%. Lemma 8.1: 97%.

**Not done.** I did not reread C4 Theorem A/C, E6, D6 §§5–7 or R3 item 3; I did not open any book; I did not check
§8.2–8.5 or the campaign's reading of Price's constants ($c_0=0.9$, any $\theta<1$) on which "$0.8757$" rests.
