# N, phase 11: MS$_{\rm nc}$, what can be proved now (NC-A, realisation of norms, full box sets)

Investigator N, 19 Dec 2026, one pass of about 90 minutes. Nothing here was read by a second person.
Scripts and logs: `../code/N/phase11/`. Tags: **[PROVED]** (complete proof here), **[PROVED-GIVEN: X]** (complete proof
here from the cited theorems X), **[PROOF SKETCH]**, **[HEURISTIC]**, **[COMPUTED]**, **[OPEN]**.
Notation as in `N-phase8-non-cm.md`, `N-phase9-non-cm.md`: $K=F(\sqrt{-q})$ conjugation-stable, non-real, $F=K\cap\mathbb R$,
$\tau$ complex conjugation, $N=N_{K/F}$; $F$ has $e\ge1$ Euclidean real places, $l$ Lorentzian real places, $s$ complex
places, $g=[F:\mathbb Q]=e+l+2s$, $k:=l+s$ (so non-CM means $k\ge1$; everything below also holds for $k=0$).
$U=O_F^\times$, $U^1=\{u\in O_K^\times:u\tau u=1\}$ (rank $k$), $\mathrm{Ram}$ = finite primes of $F$ ramified in $K$, $r=|\mathrm{Ram}|$,
$\chi$ the character of $K/F$, $E=\prod_{\rm ram}(1-N\mathfrak p^{-1})^{-1}\prod_{\rm inert}(1-N\mathfrak p^{-2})^{-1}$,
$\beta=\beta^{\rm nc}_K=2^{1-r}\sqrt{L(1,\chi)E/(\pi\rho_F)}$, $m_K=\beta(\frac2\pi)^e(\frac12)^l(\frac1{2\pi})^s\sqrt{|d_F|N\mathfrak d}$ (phase 8 (1.1)).
For a non-Euclidean place $\rho$ of $F$, $\sigma_\rho$ and $\sigma_\rho\tau$ are the two places of $K$ above it; $n_\rho=1,2$ for real, complex $\rho$.

## 0. Summary and decision

**Decision (after reading the files, about 20 minutes).** Route (a) cannot give MS$_{\rm nc}$ for arbitrary dense sets
(§5: the loss must be independent of the density, which no elementary argument on record achieves, and the unit
group $U^1$ gives nothing: only boundedly many of its elements move a positive proportion of the box into the box).
Route (c) is 20 to 30 pages. Route (b) can be completed, and more than asked: with one new idea (moving a
representative along the fibre by *two split primes*, §3) the realised fraction of norms is proved to tend to 1, so
the asymptotic for full box sets is proved, not only the lower bound.

| item | statement | status |
|---|---|---|
| Theorem NC-A (§2) | For every sign pattern $\varsigma$ (positive at Euclidean places) the number of $\nu\in N(\mathfrak a)$ in the signed box $\mathsf E(X,\varsigma)\subset F\otimes\mathbb R$ is $(\beta+o(1))\,\#(\mathfrak n_0\cap\mathsf E(X,\varsigma))/\sqrt{\log x}$, uniformly in the shape; the same for $N(K^\times)\cap\mathfrak n_0$; the difference is $O(x(\log x)^{-1/2-\kappa})$. | [PROVED-GIVEN: (H), (D), (N)] |
| Lemma $\Theta$ (§3.1) | Positions $\Theta(\mathfrak P)\in\mathbb R^{k}/\Lambda$ of prime ideals with $\mathfrak P/\tau\mathfrak P$ principal of norm 1 are equidistributed. | [PROVED-GIVEN: (H), (HP)] |
| Proposition R (§3.3) | For $\varepsilon>0$: every $\nu\in N(\mathfrak a)$ outside a set $\mathcal X_\varepsilon$ with $O(x(\log x)^{-1/2-\kappa_\varepsilon})$ elements in every box has a representative $d\in\mathfrak a$, $N(d)=\nu$, whose position is within $\varepsilon$ of any prescribed point of $\mathbb R^k/\Lambda$. | [PROVED-GIVEN: (H), (HP), (HT)] |
| **Theorem NC-B** (§4) | Full box sets $M=\mathfrak a\cap\mathsf B$ of any conjugation-stable non-real $K$: $D(M)=(4^l16^s\,m_K+o(1))\,n/\sqrt{\log n}$ as $\prod R_\sigma\to\infty$. In particular $D(M)\ge(m_K-o(1))n/\sqrt{\log n}$, the statement phases 8 and 9 assumed. | [PROVED-GIVEN: (H), (HP), (D), (N), (HT)] |
| NK for non-CM $K/F$ (§5.1) | $\mu_{\mathfrak m}(A-A)\ge|A|/|\mathfrak a/\mathfrak m\mathfrak a|$ holds verbatim (D5 Theorem NK is local at finite places). | [PROVED in D5, by inspection of its hypotheses] |
| Statement P$_{\rm nc}$ (§5.2) | Periodic subsets of non-CM box sets: $D(S)\ge(4^l16^s-o(1))\,m_K|S|/\sqrt{\log|S|}$. | [PROOF SKETCH: needs NC-A and Prop. R with congruence conditions, both by the proofs here, not written] |
| MS$_{\rm nc}$ for arbitrary dense subsets | E$_{\rm nc}$, NC-F with test functions, assembly | [OPEN], unchanged; §6 says what this note removes from the list |
| numerics (§7) | both signs of $\rho_2\nu$ carry the same number of norms to $10^{-4}$; realised fraction by position | [COMPUTED] |

This corrects two entries of `JOURNAL.md`: "the limit constant for a full box is $4^l16^sm_K$ (sketch)" is now a theorem
given the cited results, and "tends to 1 too slowly to see" is proved (with no rate).

## 1. Cited theorems

**(H)** Hecke: for a Grössencharacter $\omega$ of a number field (finite part a character of $(O/\mathfrak m)^\times$, infinite part a
continuous character of $(F\otimes\mathbb R)^\times$) not of the form $N^{it}$, $L(s,\omega)$ is entire and $L(1+it,\omega)\ne0$; $\zeta_F$ has only
a simple pole at 1. References as in C4 §2 (Hecke 1920; Neukirch VII §6, §8; Lang XV).
**(HP)** Prime ideal theorem with Grössencharacters: $\pi_K(x)\sim x/\log x$ and, for $\omega$ not of the form $N^{it}$,
$\sum_{N\mathfrak P\le x}\omega(\mathfrak P)=o(x/\log x)$. (Hecke 1920; it follows from (H) by Wiener–Ikehara applied to
$-L'/L$.) [Citation from memory, as in C4.]
**(D)** Delange's theorem and **(N)** Hasse's norm theorem with the local symbols $\eta_v$, as stated in C4 §2. For our $K/F$:
$\eta_\rho=\mathrm{sgn}$ at Euclidean places, $\eta_\rho=1$ at Lorentzian and complex places ($K\otimes_FF_\rho$ is split there).
**(HT)** Hall–Tenenbaum, *Divisors*, Theorem 01 (Halberstam–Richert): for multiplicative $f\ge0$ on $\mathbb N$ with
$f(p^j)\le\lambda_1\lambda_2^j$, $0<\lambda_2<2$: $\sum_{n\le y}f(n)\ll_{\lambda_1,\lambda_2}y\prod_{p\le y}(1-\frac1p)\sum_{j\ge0}f(p^j)p^{-j}$.
[Unverified citation: the form is the one already used in D6 and audited in R-phase7 from memory, not from the book.]
Also used: a character of a closed subgroup of a locally compact abelian group extends to the group (Pontryagin);
$F^\times$ is dense in $(F\otimes\mathbb R)^\times$, also with a congruence condition $\equiv1$ modulo an ideal (weak approximation).

## 2. Theorem NC-A: norms in signed boxes

### 2.1 Statement

$F_{\mathbb R}=F\otimes\mathbb R=\mathbb R^{e+l}\times\mathbb C^s$, $|N v|=\prod_\rho|v_\rho|^{n_\rho}$. A *sign pattern* is $\varsigma\in\{\pm1\}^{e+l}$ with $\varsigma_\rho=+1$ at the
Euclidean places. For $X=(X_\rho)_\rho\in\mathbb R_{>0}^{e+l+s}$:
$$\mathsf E(X,\varsigma)=\{v\in F_{\mathbb R}:\ 0<\varsigma_\rho v_\rho\le X_\rho\ (\rho\text{ real}),\ 0<|v_\rho|\le X_\rho\ (\rho\text{ complex})\},\qquad x=\prod_\rho X_\rho^{n_\rho},\quad\mathrm{vol}\,\mathsf E=\pi^sx .$$
For a fractional ideal $\mathfrak a$ of $K$, $\mathfrak n_0=N_{K/F}\mathfrak a$; its covolume in $F_{\mathbb R}$ is $2^{-s}\sqrt{|d_F|}N\mathfrak a$.

> **Theorem NC-A [PROVED-GIVEN: (H), (D), (N)].** Let $K$ be conjugation-stable and non-real, $\mathfrak a$ a fractional ideal,
> $\varsigma$ a sign pattern. Put $A_{\mathfrak a}(X,\varsigma)=\#\{\nu\in\mathsf E(X,\varsigma):\nu=N(z),\ z\in\mathfrak a\}$ and
> $A'_{\mathfrak a}(X,\varsigma)=\#\{\nu\in\mathfrak n_0\cap\mathsf E(X,\varsigma):\nu\in N(K^\times)\}$. As $x\to\infty$, uniformly in $X$:
> $$A_{\mathfrak a}(X,\varsigma)=(\beta+o(1))\frac{(2\pi)^s\,x}{\sqrt{|d_F|}\,N\mathfrak a\,\sqrt{\log x}},\qquad0\le A'_{\mathfrak a}-A_{\mathfrak a}\ll x(\log x)^{-1/2-\kappa},\quad\kappa=\kappa(K)>0 .$$
> The count is the same for all $2^l$ sign patterns at the Lorentzian places, and $(2\pi)^sx/(\sqrt{|d_F|}N\mathfrak a)\sim\#(\mathfrak n_0\cap\mathsf E(X,\varsigma))$.

For CM fields this is C4 Theorem A. The proof below is C4 §3 with the cone of totally positive elements replaced by
$F_{\mathbb R}^\times$; I write every step that changes and say which steps are verbatim.

### 2.2 Coordinates (replaces C4 §3.1)

$F^1_{\mathbb R}=\{v\in F_{\mathbb R}^\times:|Nv|=1\}$; $F_{\mathbb R}^\times=F^1_{\mathbb R}\times\mathbb R_{>0}$ by $v=|Nv|^{1/g}v^1$. By Dirichlet's unit theorem $U$ is discrete and
cocompact in $F^1_{\mathbb R}$, so $\mathbb T:=F^1_{\mathbb R}/U$ is a compact abelian Lie group (in general not connected: it remembers signs
and arguments). For $\nu\in F^\times$ let $\theta(\nu)=\nu^1U\in\mathbb T$. Let $\mathcal C$ be the (ordinary) ideal class of $\mathfrak n_0^{-1}$. For an integral
ideal $\mathfrak m\in\mathcal C$, $\mathfrak m\mathfrak n_0=(\nu)$ with $\nu$ unique up to $U$, and $\theta(\mathfrak m):=\theta(\nu)$ is well defined; the nonzero
elements of $\mathfrak n_0$ are exactly these generators. With $X=x^{1/g}X^1$ ($\prod(X^1_\rho)^{n_\rho}=1$), $y=x/N\mathfrak n_0$ and $w=N\mathfrak m/y$:
$$\nu\in\mathsf E(X,\varsigma)\iff\nu^1\in\mathcal K(w):=\{v\in F^1_{\mathbb R}:\ \varsigma_\rho v_\rho>0\ (\rho\text{ real}),\ |v_\rho|\le w^{-1/g}X^1_\rho\ \forall\rho\}\quad(\text{and }w\le1). \tag{2.1}$$
$\mathcal K(w)$ is relatively compact with null boundary, and $\#(\vartheta\cap\mathcal K(w))\le C_F(1+\log\frac1w)^{e+l+s-1}$ for every coset
$\vartheta\in\mathbb T$ (lattice points of $\log|U|$ in a translate of a simplex of diameter $O(1+\log\frac1w)$, times $|\mu_F|$) $(2.2)$.

*Characters.* Let $\omega$ be a character of $\mathbb T$, i.e. a continuous character of $F_{\mathbb R}^\times$ trivial on $U$ and on the scalars
$\mathbb R_{>0}$. Then $(\nu)\mapsto\omega(\nu)$ is a well-defined character of the group $P_F$ of principal ideals; fix an extension
$\lambda_\omega$ to $I_F$, $\lambda_1=1$. For a class group character $\psi$, $\psi\lambda_\omega$ is a Grössencharacter modulo $(1)$ with infinite part
$\omega$. It is of the form $N^{it}$ only if $\omega=1$, $\psi=1$: on principal ideals $\omega(\nu)=|N\nu|^{it}$ for all $\nu\in F^\times$, hence on $F_{\mathbb R}^\times$
by density; $\omega$ is trivial on scalars, so $t=0$, $\omega=1$, and then $\psi=\psi\lambda_1=1$.
*The character $\mathrm{sgn}_E$.* $\mathrm{sgn}_E(v)=\prod_{\rho\ \rm Eucl}\mathrm{sgn}\,v_\rho$. If $r=0$ then $\chi$ is a character of $I_F$ and, by the product
formula and (N), $\chi((\nu))=\prod_{v\ \rm finite}\eta_v(\nu)=\mathrm{sgn}_E(\nu)$ for all $\nu\in F^\times$; so $\mathrm{sgn}_E$ is trivial on $U$, a
character of $\mathbb T$, and $\chi=\psi_0\lambda_{\mathrm{sgn}_E}$ for one class character $\psi_0$.

$S$ := the set of integral ideals of $F$ with even valuation at every inert prime.

### 2.3 Local description (C4 Lemmas 3.1, 3.2 with signs)

**Lemma 2.1 [PROVED-GIVEN: (N)].** Let $\nu\in\mathfrak n_0\setminus0$ be positive at the Euclidean places, $\mathfrak m=\nu\mathfrak n_0^{-1}$. Then
$\nu\in N(K^\times)$ iff $\mathfrak m\in S$ and $\eta_{\mathfrak p}(\nu)=1$ for all $\mathfrak p\in\mathrm{Ram}$; and if $\mathfrak m\in S$ then $\eta_{\mathrm{Ram}}(\nu):=\prod_{\mathfrak p\in\mathrm{Ram}}\eta_{\mathfrak p}(\nu)=1$. So
$\mathbf 1[\nu\in N(K^\times)]=\mathbf 1_S(\mathfrak m)2^{-r}\sum_{T\subset\mathrm{Ram}}\eta_T(\nu)$.
*Proof.* As C4 Lemma 3.1: $v_{\mathfrak p}(\mathfrak n_0)$ is even at inert primes; $\eta_v(\nu)=1$ at split primes, at the Euclidean places
(positivity), at the Lorentzian and complex places (always), and at inert primes iff the valuation is even; then
the product formula and Hasse. The signs at the Lorentzian places play no role. $\square$

**Lemma 2.2 [PROVED].** For $\emptyset\ne T\subset\mathrm{Ram}$ there are a continuous character $\mu_T$ of $F_{\mathbb R}^\times$, trivial on the scalars
$\mathbb R_{>0}$, and a character $\xi_T$ of $I_F$ with $\eta_T(\nu)=\mu_T(\nu)\,\xi_T((\nu))$ for all $\nu\in F^\times$. For all $\psi,\omega$: the restriction of $\xi_T\psi\lambda_\omega$ to ideals prime to $T$ is a Grössencharacter modulo
$\mathfrak m_T=\prod_{\mathfrak p\in T}\mathfrak p^{f_{\mathfrak p}}$ with finite part $\eta_T$, not of the form $N^{it}$; and if $T\ne\mathrm{Ram}$ the restriction of
$\xi_T\psi\lambda_\omega\chi$ to ideals prime to $\mathfrak d$ is a Grössencharacter with finite part $\eta_{\mathrm{Ram}\setminus T}$, not of the form $N^{it}$.
For $T=\emptyset$, $r\ge1$: $\psi\lambda_\omega\chi$ has finite part $\eta_{\mathrm{Ram}}$ and is not of the form $N^{it}$.
*Proof.* $U$ is a closed subgroup of $F^1_{\mathbb R}$; extend the character $\eta_T|_U$ (values $\pm1$) to a continuous character of
$F^1_{\mathbb R}$ and then trivially on $\mathbb R_{>0}$: this is $\mu_T$. Then $(\nu)\mapsto\eta_T(\nu)\mu_T(\nu)^{-1}$ is well defined on $P_F$; extend it to
$I_F$: this is $\xi_T$. For $a\in O_F$ prime to $T$: $(\xi_T\psi\lambda_\omega)((a))=\eta_T(a)\cdot(\omega\mu_T^{-1})(a)$, and $\eta_T(a)$ depends only on
$a\bmod\mathfrak m_T$, nontrivially at each $\mathfrak p\in T$ by (N). If this were $N^{it}$, then on the $a\equiv1\ (\mathfrak m_T)$, whose quotients are
dense in $F_{\mathbb R}^\times$, the infinite part would equal $|N|^{it}$, hence everywhere, hence $\eta_T(a)=1$ for all $a$ prime to $T$:
contradiction. For $a$ prime to $\mathfrak d$: $\chi((a))=\prod_{\mathfrak q\nmid\mathfrak d}\eta_{\mathfrak q}(a)=\eta_{\mathrm{Ram}}(a)\,\mathrm{sgn}_E(a)$ (product formula), so multiplying by
$\chi$ changes the finite part to $\eta_{\mathrm{Ram}\setminus T}$ (resp. $\eta_{\mathrm{Ram}}$ if $T=\emptyset$) and the infinite part by $\mathrm{sgn}_E$; same argument. $\square$

### 2.4 Dirichlet series (C4 Lemma 3.3: verbatim)

Let $b=\sqrt{\rho_FL(1,\chi)E/\pi}$, $h=h_F$. C4 Lemma 3.3 and its proof use only: $\upsilon=\xi_T\psi\lambda_\omega$ is a unimodular completely
multiplicative function on $I_F$; the factorisation $\mathcal D_\upsilon^2=L(s,\upsilon|_{I^T})L(s,\upsilon\chi|_{I^{\mathfrak d}})\mathcal H_\upsilon$; (H); (D). None of it uses that $F$
is totally real. With Lemma 2.2 in place of C4 Lemma 3.2 it gives:
(a) $\#\{\mathfrak m\in S:N\mathfrak m\le y\}=(b+o(1))y/\sqrt{\log y}$.
(b) $\sum_{\mathfrak m\in S,N\mathfrak m\le y}\upsilon(\mathfrak m)=o(y/\sqrt{\log y})$ for $\upsilon=\xi_T\psi\lambda_\omega$, $T\ne\mathrm{Ram}$, except when $T=\emptyset$ and
[$(\psi,\omega)=(1,1)$, or $r=0$ and $(\psi,\omega)=(\psi_0,\mathrm{sgn}_E)$], in which cases $\upsilon=1$ on $S$. (For $T=\emptyset$, $r=0$:
$\psi\lambda_\omega\chi=N^{it}$ forces $\psi\lambda_\omega=\chi^{-1}=\chi$ by §2.2.)
(c) Hence for every character $\omega$ of $\mathbb T$, using $\omega(\theta(\mathfrak m))=\lambda_\omega(\mathfrak m\mathfrak n_0)$ and $\mathbf 1_{\mathcal C}=\frac1h\sum_\psi\bar\psi(\mathcal C)\psi$:
$$\sum_{\mathfrak m\in S\cap\mathcal C,\ N\mathfrak m\le y}\omega(\theta(\mathfrak m))=\Big(\frac bh\big(\mathbf 1[\omega=1]+\mathbf 1[r=0,\ \omega=\mathrm{sgn}_E]\big)+o(1)\Big)\frac y{\sqrt{\log y}},$$
(for $\omega=\mathrm{sgn}_E$, $r=0$ the coefficient is $\bar\psi_0(\mathcal C)\lambda_{\mathrm{sgn}_E}(\mathfrak n_0)=\chi(\mathfrak n_0)=1$, $\mathfrak n_0$ being a norm), and with a
factor $\xi_T(\mathfrak m)$, $\emptyset\ne T\ne\mathrm{Ram}$, the sum is $o(y/\sqrt{\log y})$.
(d) $\sum_{\mathfrak m\in\mathcal C,N\mathfrak m\le y}\omega(\theta(\mathfrak m))=(\frac{\rho_F}h\mathbf 1[\omega=1]+o(1))y$ (Wiener–Ikehara for $L(s,\psi\lambda_\omega)$).

### 2.5 From ideals to boxes (C4 Lemmas 3.4, 3.5, Prop. 3.6 on $\mathbb T$)

**Weak convergence.** By (c), (d) and the argument of C4 Lemma 3.4 (the characters of the compact group $\mathbb T$ span a
dense subspace of $C(\mathbb T)$): for bounded $f$ on $\mathbb T\times[0,1]$ with null discontinuity set,
$$\frac{\sqrt{\log y}}y\sum_{\mathfrak m\in S\cap\mathcal C,\ N\mathfrak m\le y}f\big(\theta(\mathfrak m),\tfrac{N\mathfrak m}y\big)\to\frac bh\int_0^1\!\!\int_{\mathbb T}f\cdot\big(1+\mathbf 1[r=0]\,\mathrm{sgn}_E\big)\,d\vartheta\,dw,$$
the same sums with a factor $\xi_T(\mathfrak m)$ ($\emptyset\ne T\ne\mathrm{Ram}$) tend to 0, and $\frac1y\sum_{\mathfrak m\in\mathcal C,N\mathfrak m\le y}f\to\frac{\rho_F}h\int\!\!\int f$.
**Tails (C4 Lemma 3.5).** If a set $\mathcal A$ of integral ideals of $\mathcal C$ has $\#\{\mathfrak m\in\mathcal A:N\mathfrak m\le y\}\le C_0y(\log(2+y))^{-\beta}$ for all
$y\ge1$, then for all $X$, $\varsigma$, $0<w_0\le1$:
$$\#\{\nu\in\mathfrak n_0\cap\mathsf E(X,\varsigma):\nu\mathfrak n_0^{-1}\in\mathcal A,\ N(\nu\mathfrak n_0^{-1})\le w_0y\}\le C_1\frac x{(\log x)^\beta}w_0\big(1+\log\tfrac1{w_0}\big)^{g}+C_1\sqrt x(\log x)^{g}. \tag{2.3}$$
Proof verbatim, with (2.2) for the number of generators of $\mathfrak m\mathfrak n_0$ in the box.
**Fixed direction.** Fix $X^1$. Grouping the $\nu$ by $\mathfrak m$ (if $\nu_0$ generates $\mathfrak m\mathfrak n_0$ the others are $\nu_0\varepsilon$, $\varepsilon\in U$, and
$\eta_T(\nu_0\varepsilon)=\xi_T(\mathfrak m\mathfrak n_0)\mu_T(\nu_0^1\varepsilon)$), Lemma 2.1 and (2.1) give
$$A'_{\mathfrak a}(X,\varsigma)=2^{-r}\sum_{T\subset\mathrm{Ram}}\Sigma_T,\quad\Sigma_T=\xi_T(\mathfrak n_0)\!\!\sum_{\mathfrak m\in S\cap\mathcal C,N\mathfrak m\le y}\!\!\xi_T(\mathfrak m)\,G_T\big(\theta(\mathfrak m),\tfrac{N\mathfrak m}y\big),\quad G_T(\vartheta,w)=\sum_{v\in\vartheta}\mu_T(v)\mathbf 1[v\in\mathcal K(w)]$$
($\mu_\emptyset=1$). $|G_T|\le G_\emptyset\le C_F(1+\log\frac1w)^{g}$; on $\mathbb T\times[w_0,1]$ the $G_T$ are bounded with null discontinuity
sets. $\Sigma_{\mathrm{Ram}}=\Sigma_\emptyset$ if $r\ge1$ (Lemma 2.1). $G_\emptyset$ is supported where $\mathrm{sgn}_E=+1$, because $\varsigma$ is positive at the
Euclidean places. So, letting $w_0\to0$ after $y\to\infty$ (tails by (2.3), $\beta=\frac12$): $\Sigma_\emptyset=(\frac bh(1+\mathbf 1[r=0])I+o(1))\,y/\sqrt{\log y}$,
$I=\int_0^1\!\int_{\mathbb T}G_\emptyset$, and $\Sigma_T=o(y/\sqrt{\log y})$ for $\emptyset\ne T\ne\mathrm{Ram}$. The same computation with all ideals of $\mathcal C$
counts $\mathfrak n_0\cap\mathsf E(X,\varsigma)$: $(\frac{\rho_F}hI+o(1))y=(1+o(1))\pi^sx/(2^{-s}\sqrt{|d_F|}N\mathfrak n_0)$, so $I=(2\pi)^sh/(\rho_F\sqrt{|d_F|})$,
independent of $\varsigma$ and of $X^1$. In both cases $r\ge1$, $r=0$:
$$A'_{\mathfrak a}(X,\varsigma)=\Big(2^{1-r}\frac b{\rho_F}+o(1)\Big)\frac{(2\pi)^sy}{\sqrt{|d_F|}\sqrt{\log y}},\qquad2^{1-r}\frac b{\rho_F}=\beta,\quad y=\frac x{N\mathfrak a}.$$
**Integrality (C4 Lemmas 3.7, 3.8: verbatim with $c$ replaced by $\tau$).** $\mathcal J=\{\mathfrak J:N_{K/F}\mathfrak J=(1)\}$, $\mathcal P_1=\{(s):s\in K^\times,N(s)=1\}$,
$G=\mathcal J/\mathcal P_1$ finite, $\phi:\mathrm{Cl}_K\to G$, $[\mathfrak B]\mapsto[\mathfrak B/\tau\mathfrak B]$ onto. The two proofs use only the splitting of primes in $K/F$,
(H) for class characters of $K$, and (D). So $\nu\in N(K^\times)\cap\mathfrak n_0$ is in $N(\mathfrak a)$ unless $\mathfrak m$ lies in a set with
$O(y(\log y)^{-1/2-\kappa})$ elements of norm $\le y$; by (2.3) this gives $A'-A\ll x(\log x)^{-1/2-\kappa}$, uniformly in $X$.
**Uniformity in the shape.** $A$ and $A'$ are nondecreasing in each $X_\rho$ and invariant under $X\mapsto(|\rho\varepsilon|^2X_\rho)_\rho$,
$\varepsilon\in U$: multiplication by $\varepsilon^2=N(\varepsilon)$ preserves $N(\mathfrak a)$, $N(K^\times)\cap\mathfrak n_0$ and all signs, and maps discs to discs at the
complex places. The vectors $(\log|\rho\varepsilon|^2)$ form a lattice of full rank in the trace-zero hyperplane, so C4's
sandwich argument (proof of Theorem A, (ii)) applies. $\blacksquare$

*Remark (local conditions).* Twisting by characters of $(O_F/\mathfrak M)^\times$ and prescribing valuations at the primes
dividing $\mathfrak M$, as E6 did for CM fields in LG$_{\rm CM}$(c), (d), gives the equidistribution of the local type of $\nu$
with respect to $\nu_{\mathfrak M}$, i.e. the NC-A of D7 §8.5 with $\Omega$. The only change to E6 §2.3 is again the replacement
of the totally positive cone by $\mathbb T$. [PROOF SKETCH; not written.]

## 3. Orbit positions and the realisation of norms

### 3.1 Positions

For $s\in K^\times$ with $N(s)=1$ put $\mathrm{pos}(s)=(\log|\sigma_\rho s|)_{\rho\ \rm non\text{-}Eucl}\in\mathbb R^k$ (then $\log|\sigma_\rho\tau s|=-\log|\sigma_\rho s|$). $\Lambda=\mathrm{pos}(U^1)$ is a
lattice of full rank in $\mathbb R^k$ (phase 8); $\mathsf T=\mathbb R^k/\Lambda$, with Haar probability measure. For $d\in K^\times$, $\nu=N(d)$:
$$p(d)=\big(\log|\sigma_\rho d|-\tfrac12\log|\rho\nu|\big)_\rho\in\mathbb R^k,\qquad p(ds)=p(d)+\mathrm{pos}(s)\quad(N(s)=1).$$
Let $\mathcal H=\{\mathfrak A\in I_K:\ \mathfrak A/\tau\mathfrak A=(s),\ N(s)=1\}=\{\mathfrak A:\phi([\mathfrak A])=1\}$, a subgroup containing the principal ideals, with
$I_K/\mathcal H\cong G$. The generator $s$ is unique up to $U^1$, so $\Theta(\mathfrak A):=\mathrm{pos}(s)\bmod\Lambda$ defines a homomorphism $\Theta:\mathcal H\to\mathsf T$;
$\Theta(\tau\mathfrak A)=-\Theta(\mathfrak A)$.

**Lemma $\Theta$ [PROVED-GIVEN: (H), (HP)].** For every Jordan measurable $W\subset\mathsf T$:
$\#\{\mathfrak P\text{ prime of }K:\ N\mathfrak P\le x,\ \mathfrak P\in\mathcal H,\ \Theta(\mathfrak P)\in W\}=(\mathrm{vol}(W)/|G|+o(1))\,x/\log x$.
*Proof.* Let $\xi$ be a character of $\mathsf T$. On a principal ideal, $\xi(\Theta((\alpha)))=\xi(\mathrm{pos}(\alpha/\tau\alpha))=:\omega_\xi(\alpha)$, where $\omega_\xi$ is a
continuous character of $(K\otimes\mathbb R)^\times$, trivial on $O_K^\times$ (for a unit $\epsilon$, $\epsilon/\tau\epsilon\in U^1$). Extend the character $\xi\circ\Theta$ of
$\mathcal H$ to a character $\tilde\omega_\xi$ of $I_K$: a Grössencharacter modulo $(1)$. Then
$\mathbf 1_{\mathcal H}(\mathfrak P)\xi(\Theta(\mathfrak P))=|G|^{-1}\sum_{\psi\in\widehat{I_K/\mathcal H}}\psi\tilde\omega_\xi(\mathfrak P)$. If $\psi\tilde\omega_\xi=N^{it}$ then $\omega_\xi=|N|^{it}$ on $K^\times$, hence on
$(K\otimes\mathbb R)^\times$; evaluating at the elements with coordinates $e^{a_\rho}$ at $\sigma_\rho$, $e^{-a_\rho}$ at $\sigma_\rho\tau$ and 1 at the Euclidean places
(norm 1) gives $\xi(2a)=1$ for all $a\in\mathbb R^k$, so $\xi=1$. So for $\xi\ne1$ the sum over $N\mathfrak P\le x$ is $o(x/\log x)$ by (HP), and
for $\xi=1$ it is $(|G|^{-1}+o(1))x/\log x$. Weyl's criterion. $\square$

For Jordan measurable $W$ with $W\cap-W=\emptyset$ let $\mathcal P_W$ be the set of primes $\mathfrak p=\mathfrak P\tau\mathfrak P$ of $F$, split in $K$, with $\mathfrak P\in\mathcal H$ and
$\Theta(\mathfrak P)\in W\cup-W$. Each such $\mathfrak p$ has exactly one prime above it with $\Theta\in W$, and the primes of $K$ not above split
primes number $O(\sqrt x)$, so $\#\{\mathfrak p\in\mathcal P_W:N\mathfrak p\le x\}\sim(\mathrm{vol}(W)/|G|)\,x/\log x$ and, by partial summation,
$$\sum_{\mathfrak p\in\mathcal P_W,\ N\mathfrak p\le x}\frac1{N\mathfrak p}=\Big(\frac{\mathrm{vol}\,W}{|G|}+o(1)\Big)\log\log x;\qquad\sum_{\mathfrak p\text{ split},\ N\mathfrak p\le x}\frac1{N\mathfrak p}=\big(\tfrac12+o(1)\big)\log\log x. \tag{3.1}$$

**Lemma 3.1 (ideals with no prime from $\mathcal P_W$) [PROVED-GIVEN: (HP), (HT)].**
$\#\{\mathfrak m\in S:\ N\mathfrak m\le y,\ \text{no }\mathfrak p\in\mathcal P_W\text{ divides }\mathfrak m\}\ll_{K,W}y\,(\log(2+y))^{-1/2-\kappa_W}$, $\kappa_W=\mathrm{vol}(W)/(2|G|)$.
*Proof.* The indicator $f$ of this set of ideals is multiplicative on $I_F$. Put $f_{\mathbb Q}(n)=\sum_{N\mathfrak m=n}f(\mathfrak m)$: multiplicative
on $\mathbb N$ (an ideal of norm $n_1n_2$, $(n_1,n_2)=1$, factors uniquely), $f_{\mathbb Q}(p^j)\le\binom{j+g-1}{g-1}\le\lambda_1(3/2)^j$. By (HT) the count is
$\ll y\prod_{p\le y}(1-\frac1p)(1+\frac{f_{\mathbb Q}(p)}p+O_g(p^{-2}))\ll y\exp(\sum_{p\le y}(f_{\mathbb Q}(p)-1)/p)$, and
$\sum_{p\le y}f_{\mathbb Q}(p)/p\le\sum_{N\mathfrak p\le y,\ \mathfrak p\text{ split or ramified},\ \mathfrak p\notin\mathcal P_W}1/N\mathfrak p=(\frac12-\mathrm{vol}(W)/|G|+o(1))\log\log y$ by (3.1), while
$\sum_{p\le y}1/p=\log\log y+O(1)$. $\square$

### 3.2 Two primes reach every position

Identify $\mathsf T$ with $(\mathbb R/\mathbb Z)^k$ by a basis of $\Lambda$; let $C_\Lambda=\max_\rho\sum_i|(b_i)_\rho|$ for the basis $b_1,\dots,b_k$, so a
point $\sum_it_ib_i$ with all $|t_i|\le c$ has sup-norm $\le C_\Lambda c$ in $\mathbb R^k$. For $N\ge1$ let $G_N=(\frac1N\mathbb Z/\mathbb Z)^k$, $\eta=\frac1{4N}$, and for
$a\in G_N$:
$$W^1_a=a+(-\eta,-\tfrac\eta2)\times(-\eta,\eta)^{k-1},\qquad W^2_a=a+(-\tfrac\eta2,0)\times(-\eta,\eta)^{k-1}.$$
The $4|G_N|$ sets $W^\alpha_a$, $-W^\alpha_a$ are pairwise disjoint (distinct grid points: $\eta<\frac1{2N}$; the same grid point: the first
coordinate lies in four disjoint intervals, since $-W^\alpha_{-a}\subset a+(0,\eta)\times\cdots$). Hence the prime sets $\mathcal P^\alpha_a:=\mathcal P_{W^\alpha_a}$ are
pairwise disjoint, and each has $\mathrm{vol}(W^\alpha_a)=\frac\eta2(2\eta)^{k-1}$, so $\kappa_{W^\alpha_a}=\frac\eta2(2\eta)^{k-1}/(2|G|)=:\kappa_N>0$.
$$\mathrm{Good}_N=\{\mathfrak m\in S:\ \text{for every }a\in G_N,\ \alpha\in\{1,2\}\text{ some }\mathfrak p\in\mathcal P^\alpha_a\text{ divides }\mathfrak m\}.$$
By Lemma 3.1, $\#\{\mathfrak m\in S\setminus\mathrm{Good}_N:N\mathfrak m\le y\}\ll_{K,N}y(\log(2+y))^{-1/2-\kappa_N}$. $(3.2)$

**Lemma 3.2 (sums of two signed grid points) [PROVED].** Let $\delta_1,\delta_2:G_N\to G_N$ be maps with $\delta_\alpha(a)\in\{a,-a\}$. Then
every $x_0\in G_N$ is $\delta_1(a)+\delta_2(b)$ for some $a,b$.
*Proof.* $D_\alpha=\delta_\alpha(G_N)$ satisfies $D_\alpha\cup-D_\alpha=G_N$ and $0\in D_\alpha\cap-D_\alpha$, so $|G_N|\le2|D_\alpha|-1$. Hence $|D_1|+|x_0-D_2|>|G_N|$
and $D_1\cap(x_0-D_2)\ne\emptyset$. $\square$
(Two families are needed: with one family and two distinct primes the adversary $D=\{0,\dots,\frac{N-1}2\}\subset\mathbb Z/N$ misses $-1$.)

### 3.3 Proposition R

> **Proposition R (positions of a fibre are dense) [PROVED-GIVEN: (H), (HP), (HT)].** Let $N\ge1$, $\nu=N(d_0)$ with
> $d_0\in\mathfrak a\setminus0$, and suppose $\mathfrak m=\nu\mathfrak n_0^{-1}\in\mathrm{Good}_N$. Then for every $c\in\mathbb R^k$ there is $d\in\mathfrak a$ with $N(d)=\nu$ and
> $\|p(d)-c\|_\infty\le C_\Lambda/N$. The exceptional ideals satisfy (3.2).

*Proof.* $\mathfrak B=(d_0)\mathfrak a^{-1}$ is integral with $N_{K/F}\mathfrak B=\mathfrak m$. For each $(a,\alpha)$ choose $\mathfrak p^\alpha_a\in\mathcal P^\alpha_a$ dividing $\mathfrak m$ and a prime
$\mathfrak P^\alpha_a\mid\mathfrak B$ above it (one of the two primes above a split $\mathfrak p\mid\mathfrak m$ divides $\mathfrak B$). By definition of $\mathcal P^\alpha_a$,
$\Theta(\mathfrak P^\alpha_a)\in W^\alpha_a\cup-W^\alpha_a$: it is within $\eta$ (in each coordinate) of $\delta_\alpha(a)\in\{a,-a\}$. Let $x_0\in G_N$ be a grid point
within $\frac1{2N}$ of $p(d_0)-c$ modulo $\Lambda$, and $x_0=\delta_1(a)+\delta_2(b)$ (Lemma 3.2). The primes $\mathfrak p^1_a\ne\mathfrak p^2_b$ are distinct (disjoint
sets), so $\mathfrak B'=\mathfrak B\cdot\tau\mathfrak P^1_a\,\tau\mathfrak P^2_b/(\mathfrak P^1_a\mathfrak P^2_b)$ is integral. Both primes are in $\mathcal H$: $\mathfrak P^1_a/\tau\mathfrak P^1_a=(s_1)$,
$\mathfrak P^2_b/\tau\mathfrak P^2_b=(s_2)$, $N(s_i)=1$. Put $d_1=d_0/(s_1s_2)$: then $N(d_1)=\nu$, $(d_1)\mathfrak a^{-1}=\mathfrak B'$, so $d_1\in\mathfrak a$, and
$p(d_1)=p(d_0)-\Theta(\mathfrak P^1_a)-\Theta(\mathfrak P^2_b)$ modulo $\Lambda$, which is within $\frac1{2N}+2\eta=\frac1N$ (coordinates) of $c$ modulo $\Lambda$. Multiply
$d_1$ by the element of $U^1$ that removes the lattice vector. $\square$

So the "probability" heuristic of phase 9 §1.3 is replaced by a deterministic statement: *any* fibre whose ideal
has a few split prime factors in prescribed Chebotarev–Hecke classes contains representatives at all positions.
This is also the answer to the worry of C4 §7.1 and E6 §6(i) ("equidistribution of the orbit in the window,
open"): density of positions needs only (HP) at the split primes dividing $\nu$, not an equidistribution theorem
for orbits.

## 4. Theorem NC-B: distances of full box sets

Window $\mathsf B=\{w\in K\otimes\mathbb R:|w_\sigma|\le R_\sigma\}$, $R_\sigma=R_{\bar\sigma}$; $M=\mathfrak a\cap\mathsf B$, $n=|M|$, $D(M)$ = number of distinct nonzero distances.

> **Theorem NC-B [PROVED-GIVEN: (H), (HP), (D), (N), (HT)].** Let $K$ be conjugation-stable and non-real, of signature
> $(e,l,s)$, $\mathfrak a$ a fractional ideal. As $\prod_\sigma R_\sigma\to\infty$, uniformly in the shape of the window:
> $$n\sim\frac{\mathrm{vol}\,\mathsf B}{\mathrm{covol}\,\mathfrak a},\qquad D(M)=\big(4^l16^s\,m_K+o(1)\big)\frac n{\sqrt{\log n}} .$$
> In particular $D(M)\ge(m_K-o(1))\,n/\sqrt{\log n}$, and for $l+s\ge1$ the full box set has at least $4m_K$ times
> $n/\sqrt{\log n}$ distances.

*Proof.* A unit $\epsilon$ of $K$ acts by a similarity, maps box sets of $\mathfrak a$ to box sets, and can be chosen so that all
$|\sigma\epsilon|R_\sigma$ are within a factor $c_K$ of each other (D7 §8.1); so assume $R_\sigma\asymp\varrho\to\infty$. Then $n\sim\mathrm{vol}\,\mathsf B/\mathrm{covol}\,\mathfrak a$,
$\mathrm{vol}\,\mathsf B=\pi^e\prod_{\rm Eucl}R_\sigma^2\cdot4^l\prod_{\rm Lor}R_\sigma R_{\sigma\tau}\cdot\pi^{2s}\prod_{\rm cx}(R_\sigma R_{\sigma\tau})^2$, $\mathrm{covol}\,\mathfrak a=2^{-e-2s}\sqrt{|d_K|}N\mathfrak a$, $|d_K|=d_F^2N\mathfrak d$.
Squared distances are the numbers $\nu=N(z-z')$, and $\nu\mapsto\mathrm{id}(\nu)$ is injective, so $D(M)=\#N((M-M)\setminus0)$.
*Upper bound.* $M-M\subset\mathfrak a\cap2\mathsf B$, and $N(2\mathsf B\setminus\{N=0\})\subset\bigcup_\varsigma\mathsf E(X,\varsigma)$ with $X_\rho=4R_\sigma^2$ (Euclidean), $4R_\sigma R_{\sigma\tau}$ (otherwise),
the union over the $2^l$ sign patterns. By Theorem NC-A, with $x=4^{e+l}16^s\prod_{\rm Eucl}R_\sigma^2\prod_{\rm Lor}R_\sigma R_{\sigma\tau}\prod_{\rm cx}(R_\sigma R_{\sigma\tau})^2$:
$$D(M)\le(1+o(1))\,2^l\beta\frac{(2\pi)^sx}{\sqrt{|d_F|}N\mathfrak a\sqrt{\log x}},\qquad\frac{2^l\beta(2\pi)^sx/(\sqrt{|d_F|}N\mathfrak a)}{\mathrm{vol}\,\mathsf B/\mathrm{covol}\,\mathfrak a}=\beta\sqrt{|d_F|N\mathfrak d}\Big(\frac2\pi\Big)^e2^l\Big(\frac8\pi\Big)^s=4^l16^sm_K,$$
and $\log x\sim\log n$.
*Lower bound.* Let $C_{\mathfrak a}$ be such that every point of $K\otimes\mathbb R$ is within $C_{\mathfrak a}$, in every coordinate, of a point of $\mathfrak a$, and
$R^-_\sigma=R_\sigma-C_{\mathfrak a}$, $\mathsf B^-$ the window with these radii. (i) Every $d\in\mathfrak a\cap2\mathsf B^-$ is in $M-M$: take $z\in\mathfrak a$ within $C_{\mathfrak a}$ of
$d/2$; then $z$ and $z-d$ are within $C_{\mathfrak a}$ of $\pm d/2\in\mathsf B^-$. (ii) Fix $N$ and $\varepsilon=C_\Lambda/N$. Let $\nu\in N(\mathfrak a)$ with
$0<\rho\nu\le4(R_\sigma^-)^2$ at the Euclidean places, $0<|\rho\nu|\le e^{-2\varepsilon}4R^-_\sigma R^-_{\sigma\tau}$ at the others, and $\nu\mathfrak n_0^{-1}\in\mathrm{Good}_N$. For $d\in\mathfrak a$
with $N(d)=\nu$: $|\sigma d|=\sqrt{\rho\nu}\le2R^-_\sigma$ at the Euclidean places, and at a non-Euclidean place
$|\sigma_\rho d|\le2R^-_\sigma$, $|\sigma_\rho\tau d|\le2R^-_{\sigma\tau}$ iff $|p_\rho(d)-c_\rho|\le h_\rho$, with $c_\rho=\frac12\log(R^-_\sigma/R^-_{\sigma\tau})$ and
$h_\rho=\frac12\log(4R^-_\sigma R^-_{\sigma\tau}/|\rho\nu|)\ge\varepsilon$ (at a complex place the conjugate embeddings give the same conditions, as
$R_\sigma=R_{\bar\sigma}$). By Proposition R there is such a $d$ with $\|p(d)-c\|_\infty\le\varepsilon$. So $d\in2\mathsf B^-$ and $\nu$ is a squared distance of
$M$. (iii) Count: by Theorem NC-A for the $2^l$ boxes $\mathsf E(X^-,\varsigma)$, $X^-_\rho=4(R^-_\sigma)^2$ resp. $e^{-2\varepsilon}4R^-_\sigma R^-_{\sigma\tau}$, of volume
$(e^{-2\varepsilon(l+2s)}-o(1))$ times that of $\mathsf E(X,\varsigma)$, minus the $\nu$ with $\nu\mathfrak n_0^{-1}\in S\setminus\mathrm{Good}_N$, which by (3.2) and (2.3) ($w_0=1$,
$\beta=\frac12+\kappa_N$) number $O_N(x(\log x)^{-1/2-\kappa_N})$:
$D(M)\ge(e^{-2\varepsilon(l+2s)}-o(1))\,4^l16^sm_K\,n/\sqrt{\log n}$. Let $N\to\infty$. $\blacksquare$

*Remarks.* (1) No rate: (D) and (HP) are qualitative, and $\kappa_N\to0$. The numerics (§7, phase 9) show the realised
fraction at $0.80$ to $0.82$ for $n\le10^6$ in the quartic field of $d_K=-507$: the convergence is as slow as phase 9
guessed. (2) For windows that are not boxes at the non-Euclidean places (diamonds etc.) the same proof gives
$D(M)\sim\beta\,\mathrm{vol}_F(\mathbf N(\mathsf W-\mathsf W))/(\mathrm{covol}_F(\mathfrak n_0)\sqrt{\log n})$ for windows invariant under the Euclidean rotations whose
difference set is "hyperbolically convex" [PROOF SKETCH; not needed]. (3) The theorem does not use $l+s\ge1$; for
CM fields it is C4 Theorem B(a).

## 5. Route (a): what transfers from the periodic theory, and why there is no elementary route

### 5.1 NK  [PROVED in D5; transfer by inspection]

D5 Theorem NK is a statement about a finite product of local factors $(O_w,N,\nu_v)$, $O_w$ the integers of a quadratic
étale algebra over a nonarchimedean local field. E6 Corollary 2.4 deduces $\mu_{\mathfrak m}(A-A)\ge|A|/|\mathfrak a/\mathfrak m\mathfrak a|$ for an ideal $\mathfrak a$ and a
modulus $\mathfrak m$ from it using only the local structure of $K/F$ at the primes dividing $\mathfrak m$. No archimedean place
enters. So NK holds for every quadratic extension $K/F$ of number fields, in particular for non-CM $K/F$.
(I did not re-derive D5's proof; I checked that its hypotheses are local.)

### 5.2 Statement P$_{\rm nc}$  [PROOF SKETCH]

> For $\emptyset\ne A\subset\mathfrak a/\mathfrak m\mathfrak a$ and $S_R=\{z\in\mathfrak a\cap\mathsf B:z\bmod\mathfrak m\mathfrak a\in A\}$:
> $D(S_R)=\big(\frac{\mu_{\mathfrak m}(A-A)}{|A|/|\mathfrak a/\mathfrak m\mathfrak a|}+o(1)\big)4^l16^sm_K|S_R|/\sqrt{\log|S_R|}\ \ge(4^l16^s-o(1))\,m_K|S_R|/\sqrt{\log|S_R|}$.

Plan: (i) upper bound and counting by local type: NC-A with local conditions (Remark after §2.5) and E6 LG$_{\rm CM}$(a)
(which E6 says uses only Hilbert 90, weak approximation and the pigeonhole of C4 Lemma 3.7); (ii) lower bound: a
norm $\nu$ of the right local type has a representative $d\equiv a-a'\pmod{\mathfrak m\mathfrak a}$; move it along the fibre as in
Proposition R, but only by $s_1s_2\equiv1\pmod{\mathfrak m}$: replace $\mathcal H$ by $\mathcal H_{\mathfrak m}=\{\mathfrak A$ prime to $\mathfrak m$: $\mathfrak A/\tau\mathfrak A=(s)$, $N(s)=1$,
$s\equiv1\bmod^\times\mathfrak m\}$ (finite index in the ideals prime to $\mathfrak m$) and $\Lambda$ by $\mathrm{pos}(U^1\cap(1+\mathfrak mO_K))$; Lemma $\Theta$, Lemma 3.1,
Lemma 3.2 and Proposition R go through with Grössencharacters modulo $\mathfrak m$; (iii) NK. Not written; the $o(1)$ is
not uniform in $\mathfrak m$. **So Theorem P does transfer** (E6 §6 had "P does not extend: open"), with the full-box
constant $4^l16^sm_K$ and the same NK factor. I rate it 0.85 that the written proof would have no surprise.

### 5.3 No elementary route to MS$_{\rm nc}$  [assessment; items (1), (2) PROVED observations]

The threshold is $\kappa_0>0.783$ and $m_K\ge0.983$ where known, $1.378$ for quartics; by Theorem NC-B the *full* box
has $4^l16^sm_K\ge5.5$ (quartic). So a subset theorem could lose a factor 7. It still cannot be elementary:
(1) The loss must be independent of the density $\delta'=e^{-O(T_*)}$. Every elementary argument on record (Theorem S,
S$_{\rm CM}$, energy) loses $\sqrt{\log(1/\delta')}$ or $\sqrt{\log n}$; D7 §8.5. The reason is structural: for $S$ of density $\delta'$, $S-S$ may
contain as few as one element of a fibre $\Phi_\nu$ in $r(\nu)$, for most $\nu$; a bound independent of $\delta'$ is a statement about
which fibres are hit at all, i.e. NK in the limit object, and reaching the limit object is the major/minor arc
analysis.
(2) The unit group does not help. For $u\in U^1$: $|\mathfrak a\cap\mathsf B\cap u\mathsf B|/|\mathfrak a\cap\mathsf B|\to\prod_{\rho}e^{-n_\rho|\mathrm{pos}_\rho(u)|}$ (intersection of two
centred boxes; at a Lorentzian place $[-R,R]^2\cap(\lambda[-R,R]\times\lambda^{-1}[-R,R])$ has relative area $\lambda^{-1}$). So only
$O((\log\frac1{\delta'})^{k})$ units map a proportion $\ge\delta'$ of the box into the box, and the sets $uS$ have the same distance
set as $S$: averaging over $U^1$ produces no new distance and no density increment. What $U^1$ does give is
Proposition R: more representatives of each norm, which helps *full* and periodic sets (they contain whole
residue classes of a fibre) and says nothing about a set that avoids them.
(3) Hence MS$_{\rm nc}$ for arbitrary dense sets still needs E$_{\rm nc}$ and the assembly of D7 §6. [OPEN]

## 6. Route (c): what this note changes in the plan for MS$_{\rm nc}$

| lemma | before | after this note |
|---|---|---|
| NC-A, boxes with signs | unwritten | Theorem NC-A [PROVED-GIVEN] |
| NC-A with local conditions $\Omega$ (needed in Lemma T) | unwritten | [PROOF SKETCH] (Remark §2.5): E6 §2.3 on $\mathbb T$ |
| realisation of norms in the box | "open" (C4 §7.1, E6 §6), heuristic (phase 9) | Proposition R, Theorem NC-B [PROVED-GIVEN] |
| NC-F (fibre equidistribution with test functions) | unwritten | not written. Lemma $\Theta$ is its arithmetic input at the non-compact places: the characters of $\Gamma_{\rm nc}$ restricted to the fibre are the $\psi\tilde\omega_\xi$ of Lemma $\Theta$ times the CM-type characters of D7 §5.1, all Grössencharacters of $K$ trivial on units and not of the form $N^{it}$. I see no new difficulty; the proof is D7 §5.1 with $\Gamma_{\rm nc}$. |
| E$_{\rm nc}$ (minor arcs) | sketch D7 §8.3 | unchanged [OPEN to write]. Does $U^1$ create a new difficulty? Not one I can find: after the factorisation $\nu=m\nu_2$ the inner sum is over the *finite* set $\Phi^O_m/U^1$ of representatives $x_i$ (chosen with bounded conjugates), and the infinite group only enters through the cut-off $x_iy\in3\mathsf B$, which is a centred box in $y$. The only real work is Lemma R with interval factors. |
| NC-C (constants) | N9.2 etc. | unchanged |

Consequence for the Conditional Main Theorem: nothing new is unconditional. MS$^*(K_0,\kappa)$ for non-CM $K_0$ is now
proved for *full* box sets with $\kappa<4^l16^sm_K$ (Theorem NC-B), sketched for periodic subsets (P$_{\rm nc}$), open for dense
subsets.

## 7. Numerics  [COMPUTED, `../code/N/phase11/signs.py`, `signs.log`]

$K$ of $d_K=-507$ ($e=l=1$, $\lambda=1.7221$, $4m_K=5.512$), window disc $\times$ square, all norms of $O_K$ in the image box $\mathsf E(2\mathsf B)$:

| $n$ | norms with $\rho_2\nu>0$ ($\times\sqrt{\log n}/n$) | with $\rho_2\nu<0$ | realised, $t\in[0.58,0.7)$ | $[0.7,0.8)$ | $[0.8,0.9)$ | $[0.9,1)$ |
|---|---|---|---|---|---|---|
| 1 435 | 1407 (2.644) | 1407 (2.644) | 0.859 | 0.581 | 0.368 | 0.117 |
| 31 877 | 26 263 (2.653) | 26 276 (2.654) | 0.879 | 0.636 | 0.396 | 0.134 |
| 370 323 | 275 854 (2.667) | 275 891 (2.668) | 0.887 | 0.658 | 0.417 | 0.143 |
| 904 081 | 652 254 (2.6718) | 652 248 (2.6718) | 0.890 | 0.665 | 0.423 | 0.146 |

($t=|\rho_2\nu|/4R^2$; for $t<1/\lambda=0.58$ everything is realised.) Theorem NC-A predicts $2m_K=2.756$ for each sign: the two
signs agree to $10^{-5}$ relative, and both are 3% below the limit, the usual Delange-rate deficit. Theorem NC-B
predicts that every column tends to 1; the columns increase with $n$, very slowly (the number of split prime factors
grows like $\frac12\log\log n$). The numerics cannot confirm the limit, only its direction.

## 8. For the reviewer, in this order

1. §3.3 with §3.2: the two-prime move. Check that the prime of $K$ dividing $\mathfrak B$ is the one whose $\Theta$ is used, that the
   sign ambiguity is exactly what Lemma 3.2 handles, and that $\mathfrak B'$ is integral.
2. Lemma $\Theta$: that $\xi\circ\Theta$ extended to $I_K$ is a Grössencharacter modulo $(1)$ and is not $N^{it}$ times a class character.
3. Lemma 3.1: the reduction to $\mathbb Q$ and the exact hypotheses of (HT) (cited from memory); (3.1) uses only (HP).
4. §2.2 to §2.5: the group $\mathbb T=F^1_{\mathbb R}/U$ and the case $r=0$ (the character $\mathrm{sgn}_E$, factor 2); the normalisation
   $I=(2\pi)^sh/(\rho_F\sqrt{|d_F|})$; that C4 Lemma 3.3 is really signature-free (I reread its proof; it is).
5. The constant in Theorem NC-B: $4^l16^sm_K$ against phase 8 (1.1) (I recomputed the volume ratio once).
Unverified citations: (HP) and (H) in the generality of Grössencharacters with arbitrary infinity type (Hecke 1920,
from memory, as everywhere in this campaign); (HT). Things I did not do: P$_{\rm nc}$ in full, NC-A with local conditions,
NC-F, E$_{\rm nc}$.
