# Investigator D, phase 7: MS$(K,1)$ for every CM field, the non-CM case, and the conditional main theorem

Written 19 Dec 2026 (one sitting, after phase 6). Scripts and logs: `../code/D/p7/` (§11). "D6" = `D-phase6-dense-subsets.md`,
"D5" = `D-phase5-norm-kneser.md`, "E6" = `E-phase6-cm-periodic.md`, "C4" = `C-phase4-cK-theorem.md`, "B2" = `B-phase2-box-route.md`,
"R3" = `R-phase3-box-audit.md`. Tags: **[PROVED]** = complete proof written here from the cited statements, not yet seen by a reviewer;
**[PROOF-DRAFT]** = proof written, named routine steps compressed; **[NEEDS: …]** = an exactly stated missing lemma;
**[COMPUTED]**; **[HEURISTIC]**; **[FAILED]**; **[SOURCE-CLAIM]** = quoted from the literature from memory.
Nothing in this file has been reviewed. D6, on which it is modelled, was being audited while this was written; an error found
there in §§3–7 almost certainly propagates here, and I say in §10 where.

## 0. Summary

1. **Theorem MS$_{\rm CM}$ [PROOF-DRAFT; §§2–6].** Let $K$ be a CM field of degree $2g\ge2$ (every imaginary quadratic field
   included; any class number, any unit index), $\mathfrak a$ a fractional ideal, $\delta>0$. If
   $S\subset M_R=\{z\in\mathfrak a:|\sigma_jz|\le R_j\ (j\le g)\}$ and $|S|\ge\delta|M_R|$, then
   $$D(S)\ \ge\ (1-o(1))\,c_K\,\frac{|S|}{\sqrt{\log|S|}}\qquad(\textstyle\prod_jR_j\to\infty),$$
   uniformly in $S$ and in the shape of $R$; $o(1)$ depends on $K$, the ideal class of $\mathfrak a$, and $\delta$, and is
   ineffective (the compactness step of D6 §7). $c_K$ is C4's constant: $0.7045$ for $\mathbb Q(\sqrt{-3})$, $0.9730$ for
   $\mathbb Q(i)$, $\ge1.066$ otherwise (C4 Theorem C). So MS$(K,1)$ has, for every CM field, the status that MS$(\mathbb Q(i),1)$
   has in D6: a proof draft with every step written or cited, unreviewed.
2. **What made the general case work** (none of it is deep; each replaces a use of unique factorisation in D6):
   - *window primes with principal factors* (§2.3): the window $\mathcal W$ consists of primes $\mathfrak p$ of $F$, split in $K$,
     with $\mathfrak P=(\varpi)$ principal (density $1/(2h_K)>0$, so $\sum_{\mathcal W}1/N\mathfrak p$ is as large as we like). Then
     $\Phi_\nu=\Phi^{O}_{\nu_1}\cdot\Phi^{\mathfrak a}_{\nu_2}$ exactly $w$-to-one, with no class-group condition;
   - *Lemma G* (§2.2): $r_{\mathfrak a}(\nu)\ge2^{\omega_{\rm split}(\nu)-|\mathcal G|^2}$ for **every** norm $\nu$ of an element of
     $\mathfrak a$ (subset sums in the finite group $\mathcal G=\mathcal G_{(1)}$ of E6). So the sieve majorant of $1/r$ uses all split
     primes and has dimension $\frac12$, as it must (the count of norms is $x/\sqrt{\log x}$);
   - *units rebalance everything* (§3.1): the major arcs are defined coordinatewise,
     $|\theta_j-\sigma_j(t)|\le K/\sqrt{X_j}$ for all $j$, $t\in K$ of bounded denominator; this definition is equivariant under
     $O_F^\times$, so all statements are uniform in the shape and all proofs are done for balanced boxes. "Far in one
     coordinate" is minor: the archimedean main term is a product of $g$ Bessel factors [COMPUTED, §11];
   - *no Dirichlet approximation* (§4.2): the type I sums over the non-principal sublattices $\mathfrak c\mathfrak a$ are bounded by a
     counting dichotomy (if many $\mathfrak c$ resonate, they resonate at one point $t\in K$ whose denominator divides all of
     them), which is cleaner than D6 §4.2 also for $\mathbb Z[i]$;
   - *Lemma X by the sieve itself* (§3.4): the exceptional norms are counted through elements with the same sieve
     majorant; the Halberstam–Richert inequality of D6 §3.4 is no longer used (it has no off-the-shelf form for elements
     of $O_F$ in unbalanced boxes);
   - *Proposition F with class-group characters* (§5.1): the fibre is a random walk in the norm-one torus conditioned on
     a class in a finite group $\mathcal G^{(M)}$; the conditioning is removed by orthogonality, every term is a product
     over primes, and Hecke's theorem for Grössencharacters of $K$ applies as in D6.
3. **Task 1 [§7].** $\mathbb Z[\omega]$: the list of every change to D6 (units of order 6, $3$ ramified, $2$ inert, split
   $p\equiv1\ (3)$, dual lattice, constants) is in §7.1; no step fails and no new idea is needed. The nine class-number-one
   fields: §7.2 (only new feature: a split prime of norm 2 for $d=-7$, which is a *major* denominator and harmless).
   Class number $>1$: §7.3; it is the case $g=1$ of §§2–6.
4. **Task 3, non-CM fields [§8]: not proved; the obstruction is now two exactly stated lemmas, not an idea.**
   The box of Price's `def:box` is a bounded window in $K\otimes\mathbb R$ for any conjugation-stable field, units of $K_0$
   rebalance it, and nothing in the definition excludes non-CM fields. I show that the window factorisation, Lemma G,
   the sieve majorant and Lemma R survive (Theorem E$_{\rm nc}$, [PROOF-DRAFT, sketch]) with $r(\nu)$ replaced by the
   number $r_*(\nu)$ of orbits of the relative units $U^1$; what is missing is (NC-A) the count of admissible norms in
   signed boxes with equidistribution of types (C4 Theorem A and E6 LG(c) without the CM hypothesis), (NC-F) fibre
   equidistribution in the compact group $K^1_{\mathbb R}/U^1$, and (NC-C) a lower bound $>0.79$ for the resulting constant
   $m_K=c_K^{\rm box}\cdot4^{-l}16^{-s}$ over all non-CM fields, which needs a lower bound for relative regulators.
   For the three quartic examples of C2: $m_K\approx2.5,\,3.4,\,5.1$ [HEURISTIC]. No cheap argument exists: anything
   that loses a constant factor in the fibre structure loses the $\sqrt{\log}$.
5. **Task 4 [§9]: the conditional main theorem.** (A) + (B$'[c_1,c_0,\delta]$) + (C$[\theta,\delta_0,C_0,T_\theta]$) (Price) +
   MS$^*(\kappa_0)$ (dense subsets of boxes in every conjugation-stable field $\ne\mathbb Q(\sqrt{-3})$ have
   $D\ge\kappa_0|S|/\sqrt{\log|S|}$) $\Rightarrow$ every large planar $P$ with $D(P)\le c\,n/\sqrt{\log2n}$,
   $c<c_0\min(\theta,\kappa_0)$ and $c\le\min(c_1,1)$, satisfies $K(P)=\mathbb Q(\sqrt{-3})$, i.e. $P$ is similar to a subset of the
   triangular lattice, with at least $(1-s)c_0n$ of its points in a lattice disc containing $O(n)$ lattice points.
   **[PROVED as an implication.]** With the campaign's readings of Price ($c_1<1$ arbitrary, $c_0=0.9-o(1)$, $\theta<1$
   arbitrary) and $\kappa_0\to0.9730$: $c_{\max}=0.9\times0.9730=0.8757$, which covers every large Erdős–Fishburn extremizer
   ($c=0.7045+o(1)$). MS$^*$ is: [PROOF-DRAFT] for every CM field (item 1 + C4 Theorem C); **open for non-CM fields**.

**Status table.**

| Statement | Fields | Status |
|---|---|---|
| Lemma 2.1 (finite fibres), 2.2 (fibre = ideals in a class), Lemma G, Lemma 2.4 (window factorisation) | all CM | [PROVED] |
| Theorem E$_{\rm CM}$ modulo Lemma R$_{\rm CM}$ (§3) | all CM | [PROVED], given C4 Theorem A (lower bound for $A_{\mathfrak a}(X)$) and Mertens for split primes |
| Lemma R$_{\rm CM}$ (§4) | all CM | [PROOF-DRAFT]: fundamental lemma for prime ideals cited; lattice sums routine |
| Proposition F$_{\rm CM}$ (§5.1) | all CM | [PROOF-DRAFT]; uses Hecke (H) for $K$ |
| Lemma T$_{\rm CM}$ (§5.2) | all CM | [PROVED] from E6 LG$_{\rm CM}$(c) and C4 Theorem A |
| Proposition N$_{\rm CM}$ (§5.3) | all CM | [PROOF-DRAFT]: D6 §6 verbatim on E6's NK$_\infty^{\rm gen}$ + Cor. 2.4 |
| **Theorem MS$_{\rm CM}$ = MS$(K,1)$ for dense subsets of model sets** (§6) | all CM, incl. all imaginary quadratic | **[PROOF-DRAFT]**, ineffective |
| MS$(\mathbb Q(\sqrt{-3}),1)$ with $0.7045$ | | [PROOF-DRAFT], same status as MS$(\mathbb Q(i),1)$; change list §7.1 |
| Theorem E$_{\rm nc}$ (§8.3) | non-CM | [PROOF-DRAFT, sketch] |
| MS$(K,m_K)$, $m_K>0.79$ | non-CM | **open**: [NEEDS: (NC-A), (NC-F), (NC-C)], §8.5 |
| Lemma 8.1 (the field of a bounded box is $K(S)$) | all | [PROVED] |
| Conditional Main Theorem (§9) | | [PROVED] as an implication from (A), (B$'$), (C), MS$^*(\kappa_0)$ |
| Corollary: large $P$ with $D\le c\,n/\sqrt{\log 2n}$, $c<0.8757$: $K(P)=\mathbb Q(\sqrt{-3})$ or $K(P)$ is not CM | | [PROOF-DRAFT], conditional on (A), (B$'$), (C) only |

---

## 1. Setting and conventions

$K$ is a CM field of degree $2g$, $F=K\cap\mathbb R$ its totally real subfield, $z\mapsto\bar z$ the complex conjugation,
$N=N_{K/F}$, $N(z)=z\bar z$; $\sigma_1=\mathrm{id},\dots,\sigma_g$ representatives of the pairs of embeddings of $K$;
$K_{\mathbb R}=K\otimes\mathbb R=\mathbb C^g$ via $z\mapsto(\sigma_jz)_j$, with Lebesgue measure $\prod_jd^2w_j$. $w=|\mu_K|$,
$U=O_F^\times$, $h_K$ the class number. $\mathfrak a$ is a fractional ideal of $O_K$, $\mathfrak n_0=N\mathfrak a$ (an ideal of $F$),
$\mathrm{covol}(\mathfrak a)=2^{-g}\sqrt{|d_K|}\,N\mathfrak a$. For $\nu\in\mathfrak n_0$: $\mathfrak m_\nu=\nu\mathfrak n_0^{-1}$ (integral). A prime
$\mathfrak p$ of $F$ is *split* if $\mathfrak pO_K=\mathfrak P\bar{\mathfrak P}$, $\mathfrak P\ne\bar{\mathfrak P}$; $\omega_{\rm split}(\mathfrak m)$ is the
number of distinct split primes dividing $\mathfrak m$. All norms of ideals written $N\mathfrak c$ without subscript are absolute.

**Distances.** For $z,z'\in\mathfrak a$: $|z-z'|^2=\sigma_1(N(z-z'))$ and $\sigma_1$ is injective on $F$, so for $S\subset\mathfrak a$
$$D(S)=\#\{\nu\in F:\ \nu=N(z-z')\ \text{for some }z\ne z'\in S\}.$$
**Fibres.** $\Phi_\nu=\Phi^{\mathfrak a}_\nu=\{d\in\mathfrak a:N(d)=\nu\}$, $r(\nu)=r_{\mathfrak a}(\nu)=|\Phi_\nu|$,
$\mathcal N_{\mathfrak a}=N(\mathfrak a\setminus0)$ (totally positive elements of $\mathfrak n_0$). For $X\in\mathbb R^g_{>0}$:
$B(X)=\{\nu\in F:0<\sigma_j\nu\le X_j\}$, $x=\prod_jX_j$, $P(X)=\{y\in K_{\mathbb R}:|y_j|^2\le X_j\}$ (so $N(P(X)\cap\mathfrak a\setminus0)=\mathcal N_{\mathfrak a}\cap B(X)$),
$A_{\mathfrak a}(X)=|\mathcal N_{\mathfrak a}\cap B(X)|=(\beta_K+o(1))\,x/(\sqrt{d_F}\,N\mathfrak a\sqrt{\log x})$ uniformly in the shape
(C4 Theorem A).

**Pairing and dual lattice.** $\langle\theta,z\rangle=\mathrm{Tr}_{K/\mathbb Q}(\theta\bar z)=\sum_j2\,\mathrm{Re}(\theta_j\bar z_j)$ for
$\theta,z\in K_{\mathbb R}$; $e(t)=e^{2\pi it}$. The dual of $\mathfrak a$ is $\mathfrak a^*=(\bar{\mathfrak a}\,\mathfrak d_K)^{-1}$
($\mathfrak d_K$ the different); $O_K^*=\mathfrak d_K^{-1}$; $\mathfrak a^*\bar y\subset O_K^*$ for $y\in\mathfrak a$; $(\mathfrak c\mathfrak a)^*=\bar{\mathfrak c}^{-1}\mathfrak a^*$.
$\mathbb T_{\mathfrak a}=K_{\mathbb R}/\mathfrak a^*$. Identity used throughout: $\langle\theta,xy\rangle=\langle\theta\bar y,x\rangle=\langle\theta\bar x,y\rangle$.
(D6 uses $\mathrm{Re}(\theta\bar z)$ for $\mathbb Z[i]$: $\theta_{\rm D6}=2\theta_{\rm here}$, and the dual of $\mathbb Z[i]$ is $\mathbb Z[i]$ there, $\frac12\mathbb Z[i]$ here.)

**Denominators.** For $t\in K$ the *denominator of $t$ relative to $\mathfrak a$* is the integral ideal
$\mathfrak f_{\mathfrak a}(t)=\{x\in O_K:xt\in\mathfrak a^*\}$; $t\in\mathfrak c^{-1}\mathfrak a^*\iff\mathfrak f_{\mathfrak a}(t)\mid\mathfrak c$. The character
$y\mapsto e(\langle t,y\rangle)$ of $\mathfrak a$ is trivial on $\mathfrak c\mathfrak a$ iff $t\in(\mathfrak c\mathfrak a)^*=\bar{\mathfrak c}^{-1}\mathfrak a^*$ iff
$\mathfrak f_{\mathfrak a}(t)\mid\bar{\mathfrak c}$.

**Fibre sums and major arcs.** $S_\nu(\theta)=\sum_{d\in\Phi_\nu}e(\langle\theta,d\rangle)$ (real, even, a function on $\mathbb T_{\mathfrak a}$).
For $Q,\mathsf K\ge1$ and $X\in\mathbb R^g_{>0}$:
$$\mathfrak M_{\mathfrak a}(Q,\mathsf K;X)=\Big\{\theta\in K_{\mathbb R}:\ \exists t\in K,\ N\mathfrak f_{\mathfrak a}(t)\le Q,\ |\theta_j-\sigma_j(t)|\le\frac{\mathsf K}{\sqrt{X_j}}\ \text{for all }j\le g\Big\}.$$
**Unit equivariance.** For $\varepsilon\in U$ put $\varepsilon X=(\sigma_j(\varepsilon)^2X_j)_j$. Multiplication by $\varepsilon$ maps
$\mathfrak a\to\mathfrak a$, $\Phi_\nu\to\Phi_{\varepsilon^2\nu}$, $P(X)\to P(\varepsilon X)$, $B(X)\to B(\varepsilon X)$, and
$$S_{\varepsilon^2\nu}(\theta)=S_\nu(\theta\varepsilon),\qquad \theta\in\mathfrak M_{\mathfrak a}(Q,\mathsf K;\varepsilon X)\iff\theta\varepsilon\in\mathfrak M_{\mathfrak a}(Q,\mathsf K;X) \tag{1.1}$$
(as $\mathfrak f_{\mathfrak a}(t\varepsilon)=\mathfrak f_{\mathfrak a}(t)$ and $|\theta_j\varepsilon_j-\sigma_j(t\varepsilon)|\le\mathsf K|\varepsilon_j|/(|\varepsilon_j|\sqrt{X_j})$). By Dirichlet's unit
theorem there is $c_F\ge1$ such that every $X$ has a unit $\varepsilon$ with $\varepsilon X$ *balanced*:
$c_F^{-1}x^{1/g}\le(\varepsilon X)_j\le c_Fx^{1/g}$. Multiplication by $\varepsilon\in U$ is also a similarity of the plane
($z\mapsto\sigma_1(\varepsilon)z$), preserving $D(S)$. **Hence every statement below that is formulated with $B(X)$, $P(X)$, $\mathfrak M(\cdot;X)$
is proved for balanced $X$ only and holds uniformly in the shape.** This answers the question in the task: units
rebalance a box only up to the bounded factor $c_F$, and that is enough, *because* the major arcs have width
$\mathsf K/\sqrt{X_j}$ in the $j$-th coordinate and the classification major/minor is carried along by (1.1).

## 2. Algebra of the fibres

### 2.1 Fibres are finite  [PROVED]

**Lemma 2.1.** (a) $\{u\in O_K^\times:u\bar u=1\}=\mu_K$. (b) $\Phi_\nu$ is finite; $\mu_K$ acts freely on it.
(c) $K^1:=\{s\in K:s\bar s=1\}=\{\bar u/u:u\in K^\times\}$, and for $s\in K^1$ the ideal $(s)$ is
$\prod(\bar{\mathfrak P}/\mathfrak P)^{k_{\mathfrak p}}$ over split $\mathfrak p$; $s$ is a unit at every inert and ramified prime.

*Proof.* (a) $|\sigma u|=1$ for every embedding (complex conjugation commutes with every embedding of a CM field);
Kronecker. (b) $\Phi_\nu\subset\mathfrak a\cap\{|w_j|^2=\sigma_j\nu\}$, a lattice in a compact set. (c) Hilbert 90;
$(s)\overline{(s)}=(1)$ and $\bar{\mathfrak P}=\mathfrak P$ at non-split primes. $\square$

(For a non-CM field (a) fails: the group has rank $l+s>0$; §8.)

### 2.2 The fibre as a set of ideals; Lemma G  [PROVED]

Let $\mathcal J$ be the group of fractional ideals $\mathfrak J$ of $K$ with $N_{K/F}\mathfrak J=(1)$ (free on the
$\bar{\mathfrak P}/\mathfrak P$, $\mathfrak p$ split), $\mathcal P^1=\{(s):s\in K^1\}$, $\mathcal G=\mathcal J/\mathcal P^1$. This is E6's
$\mathcal G_{(1)}$; it is a quotient of the class group ($\mathfrak c\mapsto\bar{\mathfrak c}/\mathfrak c$), so $|\mathcal G|\le h_K$.
$\gamma_{\mathfrak p}\in\mathcal G$ is the class of $\bar{\mathfrak P}/\mathfrak P$ (for a fixed choice of $\mathfrak P\mid\mathfrak p$).

**Lemma 2.2.** Let $\nu\in\mathcal N_{\mathfrak a}$, $d_0\in\Phi_\nu$, $\mathfrak B_0=(d_0)\mathfrak a^{-1}$ (integral, $N_{K/F}\mathfrak B_0=\mathfrak m_\nu$), with
exponents $(a_{\mathfrak p},b_{\mathfrak p})$ at $(\mathfrak P,\bar{\mathfrak P})$, $a_{\mathfrak p}+b_{\mathfrak p}=v_{\mathfrak p}(\mathfrak m_\nu)$. Then
$d\mapsto(d/d_0)$ is a $w$-to-one map from $\Phi_\nu$ onto
$$\Big\{\mathfrak J=\prod_{\mathfrak p\ {\rm split}}(\bar{\mathfrak P}/\mathfrak P)^{k_{\mathfrak p}}:\ -b_{\mathfrak p}\le k_{\mathfrak p}\le a_{\mathfrak p},\ \ \mathfrak J\in\mathcal P^1\Big\}.$$
*Proof.* $d\in\Phi_\nu\iff s=d/d_0\in K^1$ and $(d)\mathfrak a^{-1}=\mathfrak B_0(s)$ integral. By Lemma 2.1(c), $(s)$ has the stated
form and integrality is the box condition. $(s)$ determines $s$ up to $O_K^\times\cap K^1=\mu_K$. $\square$

**Lemma G.** For every $\nu\in\mathcal N_{\mathfrak a}$: $\ r_{\mathfrak a}(\nu)\ \ge\ w\,2^{\,\omega_{\rm split}(\mathfrak m_\nu)-|\mathcal G|^2}$.

*Proof.* For each split $\mathfrak p\mid\mathfrak m_\nu$ one of $a_{\mathfrak p},b_{\mathfrak p}$ is $\ge1$; let $\kappa_{\mathfrak p}=1$ if
$a_{\mathfrak p}\ge1$, else $-1$, and $g_{\mathfrak p}=\gamma_{\mathfrak p}^{\kappa_{\mathfrak p}}$. For a set $T$ of split primes dividing
$\mathfrak m_\nu$ the ideal $\prod_{\mathfrak p\in T}(\bar{\mathfrak P}/\mathfrak P)^{\kappa_{\mathfrak p}}$ is in the box of Lemma 2.2; different $T$
give different ideals; it is in $\mathcal P^1$ iff $\prod_Tg_{\mathfrak p}=1$ in $\mathcal G$. Group the primes by the value $h=g_{\mathfrak p}$:
$n_h$ primes with value $h$, of order $m_h$. Choosing for each $h$ a subset of size $\equiv0\ (m_h)$ gives the product 1, and
$\sum_{k\equiv0\,(m)}\binom nk\ge2^{n-(m-1)}$ (choose the last $n-m+1$ elements freely and correct the residue with the
first $m-1$; for $n<m-1$ the left side is $\ge1$). So the number of admissible $T$ is at least
$2^{\sum_h(n_h-m_h+1)}\ge2^{\omega_{\rm split}-|\mathcal G|^2}$. $\square$

[COMPUTED, `cm_fibres_23_1e6.log`: in $\mathbb Q(\sqrt{-23})$ ($h=3$, $\mathcal G=\mathbb Z/3$) the minimum of $r(\nu)/2^{\omega_{\rm split}(\nu)}$
over the 181668 norms $\nu\le10^6$ of $O_K$ is $\frac12$, at $\nu=78$; in $\mathbb Q(\sqrt{-5})$, $\mathbb Q(\sqrt{-3})$ it is $w$.]

### 2.3 The window factorisation  [PROVED]

Let $\mathcal P_{\rm pr}$ be the set of split primes $\mathfrak p$ of $F$ with $\mathfrak P$ principal. (If $\mathfrak p$ splits completely in
the Hilbert class field of $K$, which is Galois over $F$, then $\mathfrak p\in\mathcal P_{\rm pr}$; by the prime ideal theorem in
ideal classes of $K$, $\#\{\mathfrak p\in\mathcal P_{\rm pr}:N\mathfrak p\le y\}\sim y/(2h_K\log y)$, so
$\sum_{\mathfrak p\in\mathcal P_{\rm pr},\,N\mathfrak p\le y}1/N\mathfrak p=\frac1{2h_K}\log\log y+O_K(1)$.) Fix once and for all, for each
$\mathfrak p\in\mathcal P_{\rm pr}$, a generator $\varpi_{\mathfrak p}$ of $\mathfrak P$ and put $\pi_{\mathfrak p}=N(\varpi_{\mathfrak p})=\varpi_{\mathfrak p}\bar\varpi_{\mathfrak p}\in F$
(a totally positive generator of $\mathfrak p$).

A *window* is a finite set $\mathcal W\subset\mathcal P_{\rm pr}$ of primes with $N\mathfrak p\in[P_1,P_2]$, $P_1\ge5$;
$\kappa=\sum_{\mathcal W}1/N\mathfrak p$. For $\nu\in\mathcal N_{\mathfrak a}$ put
$$\nu_1=\prod_{\mathfrak p\in\mathcal W}\pi_{\mathfrak p}^{\,v_{\mathfrak p}(\mathfrak m_\nu)},\qquad\nu_2=\nu/\nu_1 .$$
**Lemma 2.4.** (a) $\nu_1\in N(O_K)$, $\nu_2\in\mathcal N_{\mathfrak a}$, $\mathfrak m_{\nu_2}$ is prime to $\mathcal W$; and $\nu\mapsto(\nu_1,\nu_2)$ is a
bijection from $\mathcal N_{\mathfrak a}$ onto $\{\prod_{\mathcal W}\pi_{\mathfrak p}^{e_{\mathfrak p}}\}\times\{\nu_2\in\mathcal N_{\mathfrak a}:\mathfrak m_{\nu_2}\text{ prime to }\mathcal W\}$.
(b) $(x,y)\mapsto xy$ is a $w$-to-one map from $\Phi^{O_K}_{\nu_1}\times\Phi^{\mathfrak a}_{\nu_2}$ onto $\Phi^{\mathfrak a}_\nu$. Hence
$$r_{\mathfrak a}(\nu)=\frac{r_O(\nu_1)\,r_{\mathfrak a}(\nu_2)}w,\qquad S_\nu(\theta)=\frac1w\sum_{y\in\Phi_{\nu_2}}S^{O}_{\nu_1}(\theta\bar y),\qquad
\frac{|S_\nu(\theta)|}{r(\nu)}\le\frac1{r(\nu_2)}\sum_{y\in\Phi_{\nu_2}}\big|G_{\nu_1}(\theta\bar y)\big|,\quad G_m:=\frac{S^{O}_m}{r_O(m)} \tag{2.1}$$
($S^O_m$ is a function on $K_{\mathbb R}/O_K^*$, and $\theta\bar y$ is well defined there for $\theta\in\mathbb T_{\mathfrak a}$, $y\in\mathfrak a$).
(c) If $m=\prod_{\mathfrak p\in T}\pi_{\mathfrak p}$, $T\subset\mathcal W$, then $\Phi^O_m=\{u\prod_{\mathfrak p\in T}\varpi_{\mathfrak p}^{(\pm)}:u\in\mu_K\}$
($\varpi^{(+)}=\varpi$, $\varpi^{(-)}=\bar\varpi$), $r_O(m)=w2^{|T|}$.

*Proof.* Let $d\in\Phi_\nu$ and $(d)\mathfrak a^{-1}=\mathfrak B_1\mathfrak B_2$, $\mathfrak B_1$ the part at the primes above $\mathcal W$,
$\mathfrak B_1=\prod\mathfrak P^{a_{\mathfrak p}}\bar{\mathfrak P}^{b_{\mathfrak p}}$. Then $x_0=\prod\varpi_{\mathfrak p}^{a_{\mathfrak p}}\bar\varpi_{\mathfrak p}^{b_{\mathfrak p}}$ generates
$\mathfrak B_1$, $N(x_0)=\nu_1$, and $y_0=d/x_0\in\mathfrak a\mathfrak B_2\subset\mathfrak a$ has $N(y_0)=\nu_2$: this gives (a) (the inverse map is
$(m,\nu_2)\mapsto m\nu_2$, a norm of an element of $\mathfrak a$ because $m\in N(O_K)$) and the surjectivity in (b). If $d=xy$ with
$x\in\Phi^O_{\nu_1}$, $y\in\Phi^{\mathfrak a}_{\nu_2}$, then $(x)$ is supported above $\mathcal W$ and $(y)\mathfrak a^{-1}$ away from it, so
$(x)=\mathfrak B_1$ by unique factorisation of ideals, $x=ux_0$ with $u\in O_K^\times$, $N(u)=1$, i.e. $u\in\mu_K$ (Lemma 2.1(a)):
exactly $w$ pairs. The formulas follow from $\langle\theta,xy\rangle=\langle\theta\bar y,x\rangle$. (c) is (b)'s argument for $\mathfrak a=O_K$. $\square$

[COMPUTED: identity (2.1) and $r(m\nu_2)=r(m)r(\nu_2)/w$ checked to $10^{-11}$ for $\mathbb Q(\sqrt{-3})$ ($m=61\cdot67$, 74 values of
$\nu_2$), $\mathbb Q(\sqrt{-23})$ ($m=59\cdot101$, both primes principal, 51 values) and $\mathbb Q(\sqrt{-5})$ ($m=61\cdot89$, 53 values):
`cm_fibres_*.log`.]

As in D6 (3.2), $|G_m|^2$ is a trigonometric polynomial on $K_{\mathbb R}/O_K^*$ with nonnegative coefficients of sum 1:
$$|G_m(\phi)|^2=\frac1{r_O(m)^2}\sum_{x,x'\in\Phi^O_m}e(\langle\phi,x-x'\rangle),\qquad\text{constant term }\frac1{r_O(m)} . \tag{2.2}$$
Let $\mathcal G_{\mathcal W}=\{m=\prod_{\mathfrak p\in T}\pi_{\mathfrak p}:\ T\subset\mathcal W,\ \kappa/4\le|T|\le4\kappa\}$ (finite). For $m\in\mathcal G_{\mathcal W}$:
$r_O(m)\ge r_0:=w2^{\kappa/4}$. The finite set of frequencies
$$\mathcal B_{\mathcal W}=\{x-x'\ne0:\ x,x'\in\Phi^O_m,\ m\in\mathcal G_{\mathcal W}\}\subset O_K\setminus0$$
depends only on the window (and the $\varpi_{\mathfrak p}$); put
$$b_-=\min_{b\in\mathcal B_{\mathcal W},\,j}|\sigma_jb|>0,\qquad N_+=\max_{b\in\mathcal B_{\mathcal W}}N_{K/\mathbb Q}(b),\qquad m_+=\max_{m\in\mathcal G_{\mathcal W},\,j}\sigma_j(m),\qquad N_0=\max_{m\in\mathcal G_{\mathcal W}}N_{F/\mathbb Q}(m)\le P_2^{4\kappa}. \tag{2.3}$$
(For $g\ge2$ a conjugate of $b$ can be small although $b\ne0$; since the window is fixed before $X\to\infty$, only the
positivity of $b_-$ matters.)

## 3. Theorem E$_{\rm CM}$

**Theorem E$_{\rm CM}$.** Let $K$ be a CM field and $\mathfrak a$ a fractional ideal. For every $\varepsilon>0$ there are
$Q,\mathsf K,x_0$ such that for all $X\in\mathbb R^g_{>0}$ with $x=\prod X_j\ge x_0$ and all
$\theta\in K_{\mathbb R}\setminus\mathfrak M_{\mathfrak a}(Q,\mathsf K;X)$:
$$\sum_{\nu\in\mathcal N_{\mathfrak a}\cap B(X)}\frac{|S_\nu(\theta)|}{r(\nu)}\ \le\ \varepsilon\,A_{\mathfrak a}(X).$$

### 3.1 Reductions  [PROVED]

By (1.1) we may assume $X$ balanced. Summing (2.1) over the $\nu\in B(X)$ with $\nu_1\in\mathcal G_{\mathcal W}$ (Lemma 2.4(a); note
$N(y)=\nu_2=\nu/m\in B(X/m)$, $X/m:=(X_j/\sigma_jm)_j$, and $\sum_{y\in\Phi_{\nu_2}}1/r(\nu_2)=1$):
$$\sum_{\substack{\nu\in B(X)\\\nu_1\in\mathcal G_{\mathcal W}}}\frac{|S_\nu(\theta)|}{r(\nu)}\le\sum_{m\in\mathcal G_{\mathcal W}}\ \sum_{y\in\mathfrak a\cap P(X/m)}W_{\mathcal W}(y)\,|G_m(\theta\bar y)|
\le A_{\mathfrak a}(X)^{1/2}\Big(\sum_{m\in\mathcal G_{\mathcal W}}\ \sum_{y\in\mathfrak a\cap P(X/m)}W_{\mathcal W}(y)\,|G_m(\theta\bar y)|^2\Big)^{1/2}, \tag{3.1}$$
where $W_{\mathcal W}(y)=1/r_{\mathfrak a}(N(y))$ if $y\ne0$ and $\mathfrak m_{N(y)}$ is prime to $\mathcal W$, and $0$ otherwise.

### 3.2 The sieve majorant  [PROVED]

For $y\in\mathfrak a\setminus0$ and a prime $\mathfrak p$ of $F$: $\mathfrak p\mid\mathfrak m_{N(y)}$ iff $y\in\mathfrak P\mathfrak a\cup\bar{\mathfrak P}\mathfrak a$ (split
$\mathfrak p$). For a finite set $\mathcal Q$ of split primes let $\rho_{\mathcal Q}(y)=1$ if no $\mathfrak p\in\mathcal Q$ divides $\mathfrak m_{N(y)}$, else $0$,
and $V_{\mathcal Q}=\prod_{\mathfrak p\in\mathcal Q}(1-1/N\mathfrak p)^2$ (the density of $\{\rho_{\mathcal Q}=1\}$ in $\mathfrak a$). Let $z\ge P_2$ and let
$\boldsymbol{\mathcal Q}$ be the random set containing every $\mathfrak p\in\mathcal W$, and every other split prime with $N\mathfrak p\le z$
independently with probability $\frac12$. By Lemma G,
$$W_{\mathcal W}(y)\le C_{\mathcal G}\,1[\mathcal W\nmid\mathfrak m_{N(y)}]\,2^{-\#\{\mathfrak p\text{ split},\ N\mathfrak p\le z,\ \mathfrak p\notin\mathcal W,\ \mathfrak p\mid\mathfrak m_{N(y)}\}}=C_{\mathcal G}\,\mathbb E\,\rho_{\boldsymbol{\mathcal Q}}(y),\qquad C_{\mathcal G}=\frac{2^{|\mathcal G|^2}}w . \tag{3.2}$$
Mertens for the split primes of $K/F$ [SOURCE-CLAIM: $\sum_{\mathfrak p\ {\rm split},N\mathfrak p\le z}1/N\mathfrak p=\frac12\log\log z+O_K(1)$, from the
prime ideal theorems for $F$ and $K$, or from $\log\zeta_K(s)$ and $\log\zeta_F(s)$ near $s=1$ and partial summation with the
Chebyshev bound for $F$] gives, as in D6 (3.5),
$$\Big(\sum_{m\in\mathcal G_{\mathcal W}}\frac1{N(m)}\Big)\mathbb E\,V_{\boldsymbol{\mathcal Q}}\le\prod_{\substack{\mathfrak p\ {\rm split}\\N\mathfrak p\le z}}\Big(1-\frac1{N\mathfrak p}+\frac1{2N\mathfrak p^2}\Big)\le\frac{C_0}{\sqrt{\log z}},\qquad C_0=C_0(K). \tag{3.3}$$

### 3.3 Lemma R$_{\rm CM}$ (statement)

**Lemma R$_{\rm CM}$.** Let $K,\mathfrak a$ be as above. For every $\varepsilon_1>0$ there are $Q_1,\mathsf K_1\ge1$, $\gamma_1>0$, and for every
$0<\gamma\le\gamma_1$ a $Y_0$, such that for all $Y\in\mathbb R^g_{>0}$ with $\mathsf y:=\prod Y_j\ge Y_0$, all $z\le\mathsf y^{2\gamma}$, all sets
$\mathcal Q$ of split primes of norm $\le z$, all integral ideals $\mathfrak e$ of $O_K$ with $N\mathfrak e\le\log\mathsf y$ and prime to $\mathcal Q$, and all $\phi\in K_{\mathbb R}$:
$$\sum_{y\in\mathfrak e\mathfrak a\cap P(Y)}\rho_{\mathcal Q}(y)\le(1+\varepsilon_1)V_{\mathcal Q}\frac{\pi^g\mathsf y}{N\mathfrak e\ \mathrm{covol}(\mathfrak a)};\qquad
\Big|\sum_{y\in\mathfrak a\cap P(Y)}\rho_{\mathcal Q}(y)\,e(\langle\phi,y\rangle)\Big|\le\varepsilon_1V_{\mathcal Q}\frac{\pi^g\mathsf y}{\mathrm{covol}(\mathfrak a)}\quad\text{if }\phi\notin\mathfrak M_{\mathfrak a}(Q_1,\mathsf K_1;Y).$$
Proof in §4. (Both sides are equivariant under $U$, so $Y$ may be taken balanced.)

### 3.4 The exceptional norms, by the sieve  [PROVED, given Lemma R$_{\rm CM}$ (first claim) and C4 Theorem A]

**Lemma X$_{\rm CM}$.** There is $C_2=C_2(K,\mathfrak a)$ such that for every window, every $0<\gamma\le\gamma_1$ and every balanced $X$ with
$x\ge x_0(\mathcal W,\gamma)$:
$$\#\{\nu\in\mathcal N_{\mathfrak a}\cap B(X):\ \nu_1\notin\mathcal G_{\mathcal W}\}\ \le\ \frac{C_2}{\sqrt\gamma}\big(e^{-\kappa/4}+P_1^{-1}\big)A_{\mathfrak a}(X).$$
*Proof.* For any set $\mathcal E\subset\mathcal N_{\mathfrak a}$, $|\mathcal E\cap B(X)|=\sum_{y\in\mathfrak a\cap P(X)}1_{\mathcal E}(N(y))/r(N(y))\le
w^{-1}2^{|\mathcal G|^2}\sum_y1_{\mathcal E}(N(y))\,2^{-\omega_{\rm split}^{\le z}(y)}$ (Lemma G), $\omega^{\le z}_{\rm split}(y)$ counting split primes of norm
$\le z:=x^\gamma$ dividing $\mathfrak m_{N(y)}$; let $\omega_{\mathcal W}(y)$ count those in $\mathcal W$.
(i) $\omega_{\mathcal W}<\kappa/4$: $1\le2^{\kappa/4}2^{-\omega_{\mathcal W}(y)}$, and $2^{-\omega^{\le z}_{\rm split}}2^{-\omega_{\mathcal W}}=\mathbb E\rho_{\boldsymbol{\mathcal Q}'}(y)$ for the
random set $\boldsymbol{\mathcal Q}'$ with inclusion probability $\frac34$ on $\mathcal W$ and $\frac12$ on the other split primes $\le z$;
$\mathbb EV_{\boldsymbol{\mathcal Q}'}\le\prod_{\rm split\le z}(1-\frac1{N\mathfrak p}+\frac1{2N\mathfrak p^2})\prod_{\mathcal W}(1-\frac1{2N\mathfrak p}+\frac1{N\mathfrak p^2})\le C(\log z)^{-1/2}e^{-\kappa/2+1/P_1}$.
By Lemma R$_{\rm CM}$ the count is $\le C2^{\kappa/4}e^{-\kappa/2}x/\sqrt{\log z}\le Ce^{-0.32\kappa}x/\sqrt{\gamma\log x}$.
(ii) $\omega_{\mathcal W}>4\kappa$: $1\le2^{-4\kappa}2^{\omega_{\mathcal W}}$ and $2^{-\omega^{\le z}_{\rm split}}2^{\omega_{\mathcal W}}=\mathbb E\rho_{\boldsymbol{\mathcal Q}''}$ with
$\boldsymbol{\mathcal Q}''$ random in the split primes $\le z$ outside $\mathcal W$ (probability $\frac12$): $\mathbb EV\le C(\log z)^{-1/2}e^{\kappa}$,
count $\le Ce^{-(4\log2-1)\kappa}x/\sqrt{\gamma\log x}$.
(iii) $\mathfrak p^2\mid\mathfrak m_\nu$ for some $\mathfrak p\in\mathcal W$: then $y\in\mathfrak e\mathfrak a$ with $\mathfrak e\in\{\mathfrak P^2,\mathfrak P\bar{\mathfrak P},\bar{\mathfrak P}^2\}$,
$N\mathfrak e=N\mathfrak p^2\le P_2^2\le\log x$; with $\boldsymbol{\mathcal Q}'''$ random in the split primes $\le z$ other than $\mathfrak p$, Lemma R$_{\rm CM}$
for $\mathfrak e\mathfrak a$ gives $\le C\,x\,N\mathfrak p^{-2}(\log z)^{-1/2}$ for each of the three; and $\sum_{N\mathfrak p\ge P_1}3/N\mathfrak p^2\le3g/(P_1-1)$.
Finally $A_{\mathfrak a}(X)\ge c_K'x/\sqrt{\log x}$ for $x\ge x_0$ (C4 Theorem A). $\square$

*Remark.* In D6 §3.4 this step used the Halberstam–Richert inequality for integers. The present proof is
self-contained (it also works for $\mathbb Z[i]$) at the price of the factor $\gamma^{-1/2}$, which is harmless because $\gamma$ is
chosen before the window.

### 3.5 Assembly  [PROVED, given Lemma R$_{\rm CM}$]

Let $\varepsilon>0$; $c_K'$ as above; $C_3:=C_{\mathcal G}C_0\pi^g/\mathrm{covol}(\mathfrak a)$. Choose in this order:
1. $\gamma\le\gamma_1$ and $\varepsilon_1$ with $C_3\varepsilon_1/\sqrt\gamma\le c_K'\varepsilon^2/16$ (possible: §4 gives
   $\varepsilon_1=C(e^{-1/(20\gamma)}+Q_1^{-1/2}+\mathsf K_1^{-3/2})$; take $\gamma$ small, then $Q_1,\mathsf K_1$ large);
2. a window with $\frac{C_2}{\sqrt\gamma}(e^{-\kappa/4}+P_1^{-1})\le\varepsilon/4$ and $2C_3/(\sqrt\gamma\,r_0)\le c_K'\varepsilon^2/16$
   (first $P_1$, then $P_2$ so large that $\kappa$ is large: $\mathcal P_{\rm pr}$ has positive density);
3. with the constants (2.3) of this window:
   $$Q:=N_+Q_1,\qquad\mathsf K:=\mathsf K_1\sqrt{m_+}/b_-,\qquad x\ge x_0:=\max\big(N_0Y_0,\ N_0^2,\ P_2^{1/\gamma},\ \exp(P_2^2),\ x_0(\mathcal W,\gamma)\big).$$

Let $\theta\notin\mathfrak M_{\mathfrak a}(Q,\mathsf K;X)$, $m\in\mathcal G_{\mathcal W}$, $Y=X/m$, $z=x^\gamma\in[P_2,\mathsf y^{2\gamma}]$, and $b=x-x'$ a nonzero frequency
of (2.2). Then $e(\langle\theta\bar y,b\rangle)=e(\langle\theta\bar b,y\rangle)$ and **$\theta\bar b\notin\mathfrak M_{\mathfrak a}(Q_1,\mathsf K_1;Y)$**: otherwise
$\theta\bar b=t+\eta$, $N\mathfrak f_{\mathfrak a}(t)\le Q_1$, $|\eta_j|\le\mathsf K_1\sqrt{\sigma_jm}/\sqrt{X_j}$; then $\theta=t/\bar b+\eta/\bar b$,
$\mathfrak f_{\mathfrak a}(t/\bar b)\mid\mathfrak f_{\mathfrak a}(t)(\bar b)$ has norm $\le Q_1N_+$, and $|\eta_j/\bar b_j|\le\mathsf K_1\sqrt{m_+}/(b_-\sqrt{X_j})$.
By (3.2), (2.2) and Lemma R$_{\rm CM}$, for every realisation of $\boldsymbol{\mathcal Q}$:
$$\sum_{y\in\mathfrak a\cap P(Y)}\rho_{\boldsymbol{\mathcal Q}}(y)|G_m(\theta\bar y)|^2\le\Big(\frac{1+\varepsilon_1}{r_O(m)}+\varepsilon_1\Big)V_{\boldsymbol{\mathcal Q}}\frac{\pi^g\,x}{N(m)\,\mathrm{covol}(\mathfrak a)},$$
and by (3.3) the bracket of (3.1) is $\le C_3(\frac2{r_0}+\varepsilon_1)\,x/\sqrt{\gamma\log x}\le\frac{c_K'\varepsilon^2}{8}\,x/\sqrt{\log x}\le\frac{\varepsilon^2}8A_{\mathfrak a}(X)$,
so (3.1) is $\le\frac\varepsilon2A_{\mathfrak a}(X)$. The $\nu$ with $\nu_1\notin\mathcal G_{\mathcal W}$ contribute at most their number,
$\le\frac\varepsilon4A_{\mathfrak a}(X)$ (Lemma X$_{\rm CM}$). $\square$ (Theorem E$_{\rm CM}$, modulo Lemma R$_{\rm CM}$.)

[COMPUTED, minor against major, `cm_fibres_*.log` ($X=10^6$; $\mathbb Q(\sqrt{-3})$, $\mathbb Q(\sqrt{-23})$, $\mathbb Q(\sqrt{-5})$) and
`cm_quartic_*.log` ($\mathbb Q(\zeta_{12})$, difference box of radii $(24,24)$ and $(48,12)$, $1.09\cdot10^6$ lattice points,
32100 relative norms): at generic $\theta$ the mean of $|S_\nu|^2/r(\nu)$ over $\{r(\nu)=r\}$ is $1.00\pm0.07$ for every
$r$ with enough data (2 on reflection-symmetric $\theta$), as in D6 §2.2; at denominators 2, 3, 5 it grows linearly in $r$.
For $\mathbb Q(\zeta_{12})$: $\theta=(0,\text{generic})$ and $(\text{generic},0)$ are as minor as generic $\theta$
($E_1=0.145,0.148$ against $0.147$); $\theta=(0.05/X_1,5/X_2)$ and $(5/X_1,0.05/X_2)$ are minor ($E_1=0.21$; $|S|^2/r\approx2$),
$(0.05/X_1,0.05/X_2)$ is major ($E_1=0.91$): **the major arcs are the sets where *every* coordinate is close**, and the table
is the same for the balanced and the $4{:}1$ box.]

## 4. Proof of Lemma R$_{\rm CM}$  [PROOF-DRAFT: the fundamental lemma is cited; lattice sums are routine; constants not optimised]

$Y$ balanced: $c_F^{-1}\varrho^2\le Y_j\le c_F\varrho^2$, $\mathsf y=\prod Y_j\asymp\varrho^{2g}$. $D=\mathsf y^{1/10}$, $s=\log D/\log z\ge1/(20\gamma)$,
$H=(\log\mathsf y)^4$. Constants $C,c$ depend on $K,\mathfrak a$ only.

### 4.0 Ideal lattices are balanced

**Lemma 4.0.** Every lattice $\Lambda=\mathfrak c\mathfrak a\subset K_{\mathbb R}$ ($\mathfrak c$ a nonzero integral ideal) and every lattice
$m\mathfrak c\mathfrak a$ has a basis $b_1,\dots,b_{2g}$ with $c\,\ell\le|b_k|\le C\ell$, $\ell=\mathrm{covol}(\Lambda)^{1/2g}$, and a fundamental cell of
diameter $\le C\ell$; the dual basis has $|b_k^*|\le C/\ell$.
*Proof.* For $0\ne y\in\Lambda$: $\prod_j|\sigma_jy|^2=N_{K/\mathbb Q}(y)\ge N(\mathfrak c\mathfrak a)$, so the first minimum is $\ge c\ell$; by Minkowski's
second theorem the last minimum is $\le C\ell$; a basis with $|b_k|\le k\lambda_k$ exists (Mahler–Weyl); the dual lattice
$\bar{\mathfrak c}^{-1}\mathfrak a^*$ is again an ideal lattice. $\square$

### 4.1 Sieve weights

*Fundamental lemma for prime ideals* [SOURCE-CLAIM: Iwaniec–Kowalski, Lemma 6.3 / Friedlander–Iwaniec, *Opera de
Cribro*, Lemma 6.8 and Cor. 6.10. The beta-sieve weights are defined from the decreasing sequence of prime factors
of $d$ and truncation conditions on partial products; the construction and the proof use only a totally ordered set of
"primes" with sizes and a multiplicative density $g$; applied to the primes of $F$ ordered by norm (ties broken
arbitrarily), with $N\mathfrak d$ as the size of a squarefree ideal $\mathfrak d$. **To be checked against the book by a reviewer**;
sieves over number fields in this form: Rieger, Schaal, Hinz.] For $\kappa_0>0$, $D>1$ there are $\lambda^\pm_{\mathfrak d}\in[-1,1]$,
supported on squarefree ideals $\mathfrak d$ of $F$ with $N\mathfrak d<D$, $\lambda^\pm_{(1)}=1$,
$\sum_{\mathfrak d\mid\mathfrak n}\lambda^-_{\mathfrak d}\le1_{\mathfrak n=(1)}\le\sum_{\mathfrak d\mid\mathfrak n}\lambda^+_{\mathfrak d}$, such that for every multiplicative $g$ with
$0\le g(\mathfrak p)<1$ and $\prod_{w\le N\mathfrak p<z}(1-g(\mathfrak p))^{-1}\le K_0(\log z/\log w)^{\kappa_0}$:
$\sum_{\mathfrak d\mid\mathfrak P(z)}\lambda^\pm_{\mathfrak d}g(\mathfrak d)=(1+O_{\kappa_0,K_0}(e^{-s}))\prod_{N\mathfrak p<z}(1-g(\mathfrak p))$.

Use it with $\mathfrak n=\gcd(\mathfrak m_{N(y)},\prod_{\mathcal Q}\mathfrak p)$ and $g(\mathfrak p)=2/N\mathfrak p-1/N\mathfrak p^2$ on $\mathcal Q$ ($\le\frac34$; $\kappa_0=2g$, $K_0$
absolute, since at most $g$ primes of $F$ lie over a rational prime). For squarefree $\mathfrak d$ composed of primes of $\mathcal Q$ and
$y\in\mathfrak a\setminus0$:
$$1_{\mathfrak d\mid\mathfrak m_{N(y)}}=\prod_{\mathfrak p\mid\mathfrak d}\big(1_{y\in\mathfrak P\mathfrak a}+1_{y\in\bar{\mathfrak P}\mathfrak a}-1_{y\in\mathfrak p\mathfrak a}\big)=\sum_{\mathfrak c\in A(\mathfrak d)}\epsilon_{\mathfrak c}1_{y\in\mathfrak c\mathfrak a},\qquad
A(\mathfrak d)=\Big\{\prod_{\mathfrak p\mid\mathfrak d}\mathfrak c_{\mathfrak p}:\mathfrak c_{\mathfrak p}\in\{\mathfrak P,\bar{\mathfrak P},\mathfrak pO_K\}\Big\},$$
$N\mathfrak d\le N\mathfrak c\le N\mathfrak d^2$, $\sum_{A(\mathfrak d)}\epsilon_{\mathfrak c}/N\mathfrak c=g(\mathfrak d)$, $\mathfrak c$ determines $\mathfrak d$. With
$c^\pm_{\mathfrak c}=\lambda^\pm_{\mathfrak d}\epsilon_{\mathfrak c}$ ($N\mathfrak c<D^2$): $\vartheta^\pm(y)=\sum_{\mathfrak c:\,y\in\mathfrak c\mathfrak a}c^\pm_{\mathfrak c}$ satisfy
$\vartheta^-\le\rho_{\mathcal Q}\le\vartheta^+$ and $\sum_{\mathfrak c}c^\pm_{\mathfrak c}/N\mathfrak c=(1+O(e^{-s}))V_{\mathcal Q}$. Lattice points of a coset of
$\Lambda=\mathfrak e\mathfrak c\mathfrak a$ ($\mathfrak e$ prime to $\mathfrak c$) in the convex body $P(Y)$: $\pi^g\mathsf y/\mathrm{covol}(\Lambda)+O(\varrho^{2g-1}\ell/\mathrm{covol}(\Lambda))$
(Lemma 4.0, $\ell\le C(D^2\log\mathsf y)^{1/2g}\le\varrho$); the number of ideals of $O_K$ of norm $\le t$ is $\le Ct$, so
$\sum_{N\mathfrak c<D^2}N\mathfrak c^{-1+1/2g}\le CD^{1/g}$. Hence
$$\sum_{y\in\mathfrak e\mathfrak a\cap P(Y)}\vartheta^\pm(y)=\frac{\pi^g\mathsf y}{N\mathfrak e\,\mathrm{covol}(\mathfrak a)}V_{\mathcal Q}(1+O(e^{-s}))+O\big(\mathsf y^{1-\frac1{2g}+\frac1{10g}}\big), \tag{4.1}$$
and the $O$-term is $\le e^{-s}V_{\mathcal Q}\mathsf y/N\mathfrak e$ for $\mathsf y\ge Y_0(\gamma)$, because $V_{\mathcal Q}\ge c(\log z)^{-2g}$ and $N\mathfrak e\le\log\mathsf y$. This is
the first claim, and
$$\sum_{y\in\mathfrak a\cap P(Y)}\rho_{\mathcal Q}(y)e(\langle\phi,y\rangle)=\sum_{N\mathfrak c<D^2}c^+_{\mathfrak c}\,T_{\mathfrak c}(\phi)+O(e^{-s}V_{\mathcal Q}\mathsf y),\qquad
T_{\mathfrak c}(\phi)=\sum_{y\in\mathfrak c\mathfrak a\cap P(Y)}e(\langle\phi,y\rangle). \tag{4.2}$$

### 4.2 Type I sums: a dichotomy instead of Dirichlet's theorem

**Lemma 4.2 (one lattice).** For $N\mathfrak c<D^2$: $\ |T_{\mathfrak c}(\phi)|\le C\,\dfrac{\mathsf y}{N\mathfrak c}\min\Big(1,\ \dfrac1{\varrho\cdot\mathrm{dist}(\phi,\bar{\mathfrak c}^{-1}\mathfrak a^*)}\Big)$.
*Proof.* Take the basis of Lemma 4.0 for $\Lambda=\mathfrak c\mathfrak a$. For each $k$ split $\Lambda\cap P(Y)$ into lines in the direction
$b_k$; $P(Y)$ is convex, so each line meets it in a progression, whose sum is $\le\min(C\varrho/\ell,\ 1/(2\|\langle\phi,b_k\rangle\|_{\mathbb R/\mathbb Z}))$;
the number of lines is $\le C\varrho^{2g-1}\ell/\mathrm{covol}(\Lambda)$. Writing $\phi\equiv\sum_kt_kb_k^*$ modulo $\Lambda^*$ with
$|t_k|=\|\langle\phi,b_k\rangle\|$: $\mathrm{dist}(\phi,\Lambda^*)\le C\max_k\|\langle\phi,b_k\rangle\|/\ell$. Choose the best $k$. $\square$

**Lemma 4.3 (dichotomy).** Let $\mathsf y\ge Y_0$. Either
(I) $\ \sum_{N\mathfrak c<D^2}|T_{\mathfrak c}(\phi)|\le C\,\mathsf y\log\mathsf y/H$; or
(II) there is $t\in K$ with $N\mathfrak f_{\mathfrak a}(t)\le CH$ and $|\phi-t|\le CH/\varrho$.

*Proof.* For a dyadic $A<D^2$ let $\mathcal C_A$ be the ideals with $A\le N\mathfrak c<2A$ ($|\mathcal C_A|\le CA$) and
$\mathcal B_A=\{\mathfrak c\in\mathcal C_A:\mathrm{dist}(\phi,\bar{\mathfrak c}^{-1}\mathfrak a^*)\le H/\varrho\}$. By Lemma 4.2,
$\sum_{\mathcal C_A}|T_{\mathfrak c}|\le C\frac{\mathsf y}A(|\mathcal B_A|+A/H)$. If $|\mathcal B_A|\le A/H$ for all $A$, (I) holds. Otherwise fix $A$ with
$|\mathcal B_A|>A/H$, and for $\mathfrak c\in\mathcal B_A$ a point $t_{\mathfrak c}\in\bar{\mathfrak c}^{-1}\mathfrak a^*$ with $|\phi-t_{\mathfrak c}|\le H/\varrho$. For
$\mathfrak c,\mathfrak c'\in\mathcal B_A$: $t_{\mathfrak c}-t_{\mathfrak c'}\in(\bar{\mathfrak c}\bar{\mathfrak c}')^{-1}\mathfrak a^*$, an ideal lattice whose nonzero vectors have length
$\ge c(4A^2)^{-1/2g}\ge cD^{-2/g}$ (Lemma 4.0), while $|t_{\mathfrak c}-t_{\mathfrak c'}|\le2H/\varrho<cD^{-2/g}$ for $\mathsf y\ge Y_0$
($\varrho\asymp\mathsf y^{1/2g}$, $D^{2/g}=\mathsf y^{1/5g}$). So all $t_{\mathfrak c}$ are one point $t\in K$, and $t\in\bar{\mathfrak c}^{-1}\mathfrak a^*$,
i.e. $\mathfrak f_{\mathfrak a}(t)\mid\bar{\mathfrak c}$, for every $\mathfrak c\in\mathcal B_A$. The number of ideals in $\mathcal C_A$ divisible by
$\overline{\mathfrak f_{\mathfrak a}(t)}$ is $\le2CA/N\mathfrak f_{\mathfrak a}(t)$; so $A/H<2CA/N\mathfrak f_{\mathfrak a}(t)$. $\square$

In case (I), by (4.2): $|\sum\rho_{\mathcal Q}e(\langle\phi,\cdot\rangle)|\le C\mathsf y(\log\mathsf y)^{-3}+Ce^{-s}V_{\mathcal Q}\mathsf y\le2Ce^{-s}V_{\mathcal Q}\mathsf y$ for
$\mathsf y\ge Y_0(\gamma)$.

*Remark.* This replaces D6 §4.2 (Dirichlet approximation in $\mathbb Z[i]$ and the spacing argument). For $g\ge2$ a Dirichlet
approximation $a/q$ with $q$ *balanced* is not available by pigeonhole alone, and the sublattices $\mathfrak c\mathfrak a$ are not of
the form $\alpha\mathfrak a$; the dichotomy needs neither. It also gives $|\eta|\le CH/\varrho$ in case (II), better than D6's
$|\beta|\le\sqrt2/(L|q|)$.

### 4.3 Small denominators: the fundamental lemma in residue classes

Case (II): $\phi=t+\eta$, $\mathfrak f:=\mathfrak f_{\mathfrak a}(t)$, $M:=N_{K/\mathbb Q}\mathfrak f\le CH$ (a rational integer in $\mathfrak f$, so
$y\mapsto\psi(y):=e(\langle t,y\rangle)$ is a character of $\mathfrak a/M\mathfrak a$), $|\eta|\le CH/\varrho$. Let
$\mathcal Q'=\{\mathfrak p\in\mathcal Q:\mathfrak p\nmid M\}$, $\mathfrak Q=\prod\{\mathfrak P:\mathfrak P\mid\mathfrak p\in\mathcal Q\setminus\mathcal Q'\}$ (a squarefree ideal of $O_K$
dividing a power of $M$), and $\mathcal R\subset\mathfrak a/M\mathfrak a$ the classes outside every $\mathfrak P\mathfrak a$, $\mathfrak P\mid\mathfrak Q$. Then
$\rho_{\mathcal Q}(y)=1_{\mathcal R}(y\bmod M\mathfrak a)\rho_{\mathcal Q'}(y)$, $V_{\mathcal Q}=V_{\mathcal Q'}|\mathcal R|/M^{2g}$, and
$$\sum_{y\in\mathfrak a\cap P(Y)}\rho_{\mathcal Q}(y)e(\langle\phi,y\rangle)=\sum_{r\in\mathcal R}\psi(r)\sum_{\substack{y\in P(Y)\\y\equiv r\ (M\mathfrak a)}}\rho_{\mathcal Q'}(y)e(\langle\eta,y\rangle).$$
Apply §4.1 to $\mathcal Q'$: every $\mathfrak c$ is prime to $M$, so $\{y\equiv r\ (M\mathfrak a)\}\cap\mathfrak c\mathfrak a$ is a coset of $M\mathfrak c\mathfrak a$ (covolume
$M^{2g}N\mathfrak c\,\mathrm{covol}(\mathfrak a)$, cell diameter $\ell\le CMN\mathfrak c^{1/2g}$, Lemma 4.0). For a coset $\Lambda'$ of a lattice of covolume
$v$ and cell diameter $\ell\le\varrho$, comparing each cell with the integral ($|\langle\eta,u-u'\rangle|\le2|\eta||u-u'|$):
$\big|\sum_{y\in\Lambda'\cap P(Y)}e(\langle\eta,y\rangle)-v^{-1}J(\eta,Y)\big|\le Cv^{-1}\mathsf y\,\ell\,(\varrho^{-1}+|\eta|)$, with
$$J(\eta,Y)=\int_{P(Y)}e(\langle\eta,u\rangle)\,du=\prod_{j=1}^g\frac{\sqrt{Y_j}\,J_1(4\pi|\eta_j|\sqrt{Y_j})}{2|\eta_j|},\qquad
|J(\eta,Y)|\le\pi^g\mathsf y\ \min_j\min\big(1,\ (|\eta_j|\sqrt{Y_j})^{-3/2}\big). \tag{4.3}$$
(**The archimedean main term is a product over the $g$ places, so it is small as soon as one coordinate is far**; this is
why the major arcs of §1 require closeness in every coordinate.) Summing over $\mathfrak c$ and $r$ exactly as in D6 §4.3
(main term independent of $r$; the errors are $\le CM^{2g}\cdot M\,H\,D^{1/g}\mathsf y^{1-1/2g}\le\mathsf y^{1-1/(4g)}$, and the error from
$\vartheta^+-\rho$ in classes is $\le Ce^{-s}V_{\mathcal Q'}\mathsf y|\mathcal R|/M^{2g}=Ce^{-s}V_{\mathcal Q}\mathsf y$):
$$\sum_{y\in\mathfrak a\cap P(Y)}\rho_{\mathcal Q}(y)e(\langle\phi,y\rangle)=V_{\mathcal Q}\,\frac{J(\eta,Y)}{\mathrm{covol}(\mathfrak a)}\cdot\frac{c_{\mathcal R}(\psi)}{|\mathcal R|}+O(e^{-s}V_{\mathcal Q}\mathsf y),\qquad c_{\mathcal R}(\psi)=\sum_{r\in\mathcal R}\psi(r). \tag{4.4}$$
*The Ramanujan-type sum.* By inclusion–exclusion over the ideals $\mathfrak d\mid\mathfrak Q$ and §1 ($\psi$ is trivial on
$\mathfrak d\mathfrak a$ iff $\bar{\mathfrak f}\mid\mathfrak d$): $c_{\mathcal R}(\psi)=\sum_{\mathfrak d\mid\mathfrak Q,\ \bar{\mathfrak f}\mid\mathfrak d}\mu(\mathfrak d)M^{2g}/N\mathfrak d$. It vanishes unless
$\bar{\mathfrak f}\mid\mathfrak Q$, and then $|c_{\mathcal R}(\psi)|/|\mathcal R|=\prod_{\mathfrak P\mid\mathfrak f}(N\mathfrak P-1)^{-1}$. Primes of norm 2 contribute the factor
1 (see §7.2); there are at most $2g$ of them, so for squarefree $\mathfrak f$: $\prod_{\mathfrak P\mid\mathfrak f}(N\mathfrak P-1)^{-1}\le4^g\,N\mathfrak f^{-1/2}$
($N\mathfrak P-1\ge\sqrt{N\mathfrak P}$ for $N\mathfrak P\ge3$).

*Conclusion.* Let $\phi\notin\mathfrak M_{\mathfrak a}(Q_1,\mathsf K_1;Y)$. In case (I) the sum is $\le2Ce^{-s}V_{\mathcal Q}\mathsf y$. In case (II), the pair
$(t,\eta)$ has $N\mathfrak f_{\mathfrak a}(t)>Q_1$ or $|\eta_j|\sqrt{Y_j}>\mathsf K_1$ for some $j$, and by (4.3), (4.4) the sum is at most
$V_{\mathcal Q}\frac{\pi^g\mathsf y}{\mathrm{covol}(\mathfrak a)}\big(4^gQ_1^{-1/2}+\mathsf K_1^{-3/2}\big)+Ce^{-s}V_{\mathcal Q}\mathsf y$. With $s\ge1/(20\gamma)$ this is Lemma
R$_{\rm CM}$ with $\varepsilon_1=C(e^{-1/(20\gamma)}+Q_1^{-1/2}+\mathsf K_1^{-3/2})$. $\square$

## 5. Major arcs: Propositions F$_{\rm CM}$, N$_{\rm CM}$ and Lemma T$_{\rm CM}$

### 5.0 The group, the fibre measure

$\hat{\mathfrak a}=\prod_v\mathfrak a_v$ over the finite places $v$ of $F$ ($\mathfrak a_v=\mathfrak a\otimes O_{F,v}$), with Haar measure of mass 1;
$G=K_{\mathbb R}\times\hat{\mathfrak a}$, $m=\mathrm{Leb}\times\mathrm{Haar}$. Norm map $\mathbf N:G\to\mathbb R^g_{\ge0}\times\hat{\mathfrak n}_0$,
$\mathbf N(w,x)=((|w_j|^2)_j,(N(x_v))_v)$. $\nu_v$ = normalised Haar measure of $\mathfrak n_{0,v}$ on $N(\mathfrak a_v)$ (mass $1$, $q/(q+1)$,
$\frac12$ for $v$ split, inert, ramified; E6 §1), $\nu=\prod_v\nu_v$, and $\nu_{\mathfrak m}$ its projection to the places dividing a
modulus $\mathfrak m$. $O^1_{K,v}$ = units of $O_{K,v}$ of relative norm 1. For $\delta_v\in N(\mathfrak a_v)\setminus0$ the fibre
$N^{-1}(\delta_v)\cap\mathfrak a_v$ is one $O^1_{K,v}$-orbit for $v$ inert or ramified and $v(\delta_v\mathfrak n_0^{-1})+1$ orbits (the patterns
$(i,e-i)$) for $v$ split (D5 Lemma 1.1 after scaling by a generator of $\mathfrak a_v$, as in E6 §1). $\sigma_{v,\delta_v}$ := the average over
these orbits of their invariant probability measures; $\sigma_{\infty,t}$ := the uniform probability measure on the torus
$\{|w_j|^2=t_j\}$; $\sigma_{t,\delta}=\sigma_{\infty,t}\times\prod_v\sigma_{v,\delta_v}$, $\Psi_H(t,\delta)=\int H\,d\sigma_{t,\delta}$. The *type* of
$\nu\in\mathcal N_{\mathfrak a}$ at scale $R\in\mathbb R^g_{>0}$ is $((\sigma_j\nu/R_j^2)_j,\nu)\in\mathbb R^g\times\hat{\mathfrak n}_0$. For a rational integer $M$,
functions on $K_{\mathbb R}\times\mathfrak a/M\mathfrak a$ are the "$M$-periodic" functions on $G$; $d/R:=(\sigma_jd/R_j)_j$.

### 5.1 Proposition F$_{\rm CM}$  [PROOF-DRAFT; uses Hecke (H) for Grössencharacters of $K$, Lemma G, Lemma R$_{\rm CM}$ (first claim)]

**Proposition F$_{\rm CM}$.** Let $M\ge1$, $H:K_{\mathbb R}\times\mathfrak a/M\mathfrak a\to\mathbb R$ continuous with compact support, $\varepsilon>0$. As
$\prod R_j\to\infty$ ($R$ balanced), all $\nu\in\mathcal N_{\mathfrak a}\cap B(4R^2)$ outside a set of size $o_{M,H,\varepsilon}(A_{\mathfrak a}(4R^2))$ satisfy
$$\Big|\frac1{r(\nu)}\sum_{d\in\Phi_\nu}H\big(d/R,\ d\bmod M\mathfrak a\big)-\Psi_H\big((\sigma_j\nu/R_j^2)_j,\nu\big)\Big|\le\varepsilon .$$
*Proof.* Notation: $V$ = the places of $F$ dividing $M$; $K^{1,(M)}$ = the $s\in K^1$ that are units at all $v\in V$;
$\mathcal J^{(M)}\subset\mathcal J$ the ideals prime to $M$; $\mathcal P^{1,(M)}=\{(s):s\in K^{1,(M)}\}\subset\mathcal J^{(M)}$;
$\mathcal G^{(M)}=\mathcal J^{(M)}/\mathcal P^{1,(M)}$, a finite group (it lies between E6's $\mathcal G_{(M)}$, which is finite, and $\mathcal G$).
$\Gamma:=(S^1)^g\times\prod_{v\in V}O^1_{K,v}/(1+MO_{K,v})^1$, a compact abelian group, and
$\kappa:K^{1,(M)}\to\Gamma$, $\kappa(s)=((\sigma_js)_j,(s\bmod M)_v)$.

*(i) $\kappa$ has dense image.* The norm-one torus has weak approximation: $u\mapsto\bar u/u$ maps $K^\times$ onto $K^1$ and
$\prod_{v\in V\cup\infty}K_v^\times$ onto $\prod_vK^1_v$ continuously (Hilbert 90 for each étale algebra $K_v$), and $K^\times$ is
dense in the source. The preimage of the open subgroup $(S^1)^g\times\prod_{v\in V}O^1_{K,v}$ is $K^{1,(M)}$.

*(ii) The fibre as a conditioned walk.* $\mathcal P^{1,(M)}=\mathcal P^1\cap\mathcal J^{(M)}$ (if $(s')$ is prime to $M$, $s'$ is a unit at
$M$), so $\mathcal G^{(M)}\hookrightarrow\mathcal G$; it is onto (by (i)'s weak approximation there is $s\in K^1$ with prescribed valuations
at the split $v\mid M$), so $\mathcal G^{(M)}\cong\mathcal G$. Fix $\nu$, $d_0\in\Phi_\nu$, and the box of Lemma 2.2, shifted to
$0\le j_{\mathfrak p}\le e_{\mathfrak p}:=v_{\mathfrak p}(\mathfrak m_\nu)$. Write $j=(\pi,j')$, $\pi=(j_{\mathfrak p})_{\mathfrak p\mid M}$ (the *pattern* at $M$),
$j'=(j_{\mathfrak p})_{\mathfrak p\nmid M}$, $\mathfrak J'(j')=\prod_{\mathfrak p\nmid M}(\bar{\mathfrak P}/\mathfrak P)^{j_{\mathfrak p}}\in\mathcal J^{(M)}$. By Lemma 2.2 there is a class
$g_\pi\in\mathcal G^{(M)}$ such that the elements of $\Phi_\nu$ with pattern $\pi$ correspond ($w$-to-one) to the $j'$ in the box with
$[\mathfrak J'(j')]=g_\pi$; and if $d_\pi$ is one of them, with $j'_\pi$, the others are $d_\pi s'$, $s'\in K^{1,(M)}$,
$(s')=\mathfrak J'(j')\mathfrak J'(j'_\pi)^{-1}$.

*(iii) Characters.* Let $\xi$ be a character of $\Gamma$. If $\xi\circ\kappa$ is nontrivial on $\mu_K$, the fibre average of
$\xi(\kappa(\cdot))$ over each pattern vanishes ($\Phi_\nu$ is $\mu_K$-invariant). Otherwise $\xi\circ\kappa$ factors through
$\mathcal P^{1,(M)}\cong K^{1,(M)}/\mu_K$; extend it to a character $\tilde\xi$ of $\mathcal J^{(M)}$. By orthogonality in
$\mathcal G^{(M)}$, with $E_{\mathfrak p}(\psi)=\frac1{e_{\mathfrak p}+1}\sum_{j=0}^{e_{\mathfrak p}}\psi(\bar{\mathfrak P}/\mathfrak P)^j$:
$$\mathbb E_{d\text{ of pattern }\pi}\ \xi(\kappa(d/d_\pi))=\overline{\tilde\xi(\mathfrak J'(j'_\pi))}\cdot\frac{\sum_{\chi\in\widehat{\mathcal G^{(M)}}}\bar\chi(g_\pi)\prod_{\mathfrak p\nmid M}E_{\mathfrak p}(\chi\tilde\xi)}{\sum_{\chi}\bar\chi(g_\pi)\prod_{\mathfrak p\nmid M}E_{\mathfrak p}(\chi)} . \tag{5.1}$$
For a character $\psi$ of $\mathcal J^{(M)}$, $\psi'(\mathfrak c):=\psi(\bar{\mathfrak c}/\mathfrak c)$ is a Grössencharacter of $K$ modulo $M$ (on
principal $\mathfrak c=(\alpha)$, $\alpha\equiv1\bmod^\times M$, it is $\xi_\infty(\bar\alpha/\alpha)$, a continuous character of $K_{\mathbb R}^\times$),
nontrivial iff $\psi\ne1$ (as $\mathfrak c\mapsto\bar{\mathfrak c}/\mathfrak c$ is onto $\mathcal J^{(M)}$), and $\psi'(\bar{\mathfrak P})=\overline{\psi'(\mathfrak P)}$.
$\psi=\chi\tilde\xi$ is nontrivial unless $\xi=1$ and $\chi=1$ (if $\xi\ne1$, $\tilde\xi$ is nontrivial on $\mathcal P^{1,(M)}$ by (i),
where $\chi$ is trivial). Hecke (H): $\sum_{N\mathfrak P\le y}\psi'(\mathfrak P)=o(y/\log y)$ for $\psi\ne1$; the primes of $K$ of degree 1
over $F$ have density 1; so $\mathcal P_\psi=\{\mathfrak p\text{ split},\ \mathfrak p\nmid M:\mathrm{Re}\,\psi(\bar{\mathfrak P}/\mathfrak P)\le\frac12\}$ has lower
density $\ge\frac13$ among the split primes, $\sum_{\mathfrak p\in\mathcal P_\psi,N\mathfrak p\le y}1/N\mathfrak p\ge\frac17\log\log y-C_\psi$. For
$\mathfrak p\in\mathcal P_\psi$ and every $e_{\mathfrak p}\ge1$: $|E_{\mathfrak p}(\psi)|\le\frac{\sqrt3}2$ (for $e=1$ it is $|\cos(\alpha/2)|$, $|\alpha|\ge\pi/3$; for
$e\ge2$ it is $\le\frac1{(e+1)\sin(\pi/6)}\le\frac23$).

*(iv) Typical norms.* Let $\Xi$ be a finite set of characters $\xi$ of $\Gamma$, $\Psi=\{\chi\tilde\xi\ne1:\chi\in\widehat{\mathcal G^{(M)}},\xi\in\Xi\cup\{1\}\}$
(finite), and call $\nu$ *typical* if for each $\psi\in\Psi$ at least $k_1$ primes of $\mathcal P_\psi$ divide $\mathfrak m_\nu$. For typical
$\nu$: the denominator of (5.1) is $1+O(|\mathcal G^{(M)}|(\frac{\sqrt3}2)^{k_1})$ — in particular every pattern occurs and all
patterns have the same number of elements up to this factor — and for $\xi\in\Xi\setminus1$ the quotient (5.1) is
$O(|\mathcal G^{(M)}|(\frac{\sqrt3}2)^{k_1})$. The non-typical $\nu\in B(4R^2)$ are $o(A_{\mathfrak a}(4R^2))$: as in Lemma X$_{\rm CM}$(i),
their number is $\le C\sum_\psi2^{k_1}\sum_{y\in\mathfrak a\cap P(4R^2)}2^{-\omega^{\le z}_{\rm split}(y)}2^{-\omega_{\mathcal P_\psi}^{\le z}(y)}$, and the inner sum is
$\le C\,x\,(\log z)^{-1/2-1/14}$ by Lemma R$_{\rm CM}$ (inclusion probability $\frac34$ on $\mathcal P_\psi$), $z=x^{\gamma_1}$.

*(v) Conclusion.* As in D6 §5.2: approximate $H(\sqrt t\,e^{i\varphi},c)$ uniformly by trigonometric polynomials in the $g$
angles of bounded degree (Fejér), which fixes $\Xi$; then choose $k_1$. For typical $\nu$ the law of $d$ on $\Phi_\nu$ is
within $\varepsilon$ (against $H$) of: uniform pattern $\pi$, then Haar measure on the coset $d_\pi\Gamma$ of
$(S^1)^g\times\prod_{v\in V}(O^1_{K,v}\bmod M)$. A pattern at a split $v\mid M$ is one $O^1_{K,v}$-orbit of $N^{-1}(\nu)\cap\mathfrak a_v$ and all
$e_v+1$ orbits occur; at inert and ramified $v$ there is one orbit; so the limit is the image of
$\sigma_{\infty,t}\times\prod_{v\in V}\sigma_{v,\nu}$, $t=(\sigma_j\nu/R_j^2)_j$. $\square$

*Remark.* For $\mathbb Z[i]$ this is D6 Proposition F: $\mathcal G^{(M)}$ is then the cokernel of $O^\times\to$ (units mod $M$ of norm
one) restricted suitably, and D6 handled it by putting $O^\times$ into $U_M^+$. The identification
$U_M^+=\prod_p(O^1_p\bmod p^{k_p})$ that D6 flags as a point to check (§8 (2) there) is (i) above: weak approximation for the
norm-one torus, valid at ramified primes without a separate argument.

### 5.2 Lemma T$_{\rm CM}$ (types of norms)  [PROVED from E6 Theorem LG$_{\rm CM}$(c) and C4 Theorem A]

**Lemma T$_{\rm CM}$.** Let $M\ge1$ and $\mathcal V\subset\prod_j[0,4]\times\prod_{v\mid M}\mathfrak n_{0,v}$ open. Then, uniformly in the shape of $R$,
$$\liminf_{\prod R_j\to\infty}\frac{\#\{\nu\in\mathcal N_{\mathfrak a}\cap B(4R^2):\ \text{type of }\nu\in\mathcal V\}}{A_{\mathfrak a}(4R^2)}\ \ge\ 4^{-g}(\mathrm{Leb}_g\times\nu_M)(\mathcal V).$$
*Proof.* $\mathcal V$ contains finite disjoint unions of sets $\prod_j(t_j,t_j']\times\Omega$, $\Omega$ compact open, of almost full measure. The
$\nu$ with $\sigma_j\nu/R_j^2\in(t_j,t_j']$ are an inclusion–exclusion of $2^g$ boxes $B(X)$; by LG$_{\rm CM}$(c) each box has
$(\nu_M(\Omega)+o(1))A_{\mathfrak a}(X)$ norms in $\Omega$, uniformly in the shape, and $A_{\mathfrak a}(X)\sim\beta_Kx/(\sqrt{d_F}N\mathfrak a\sqrt{\log x})$ with
$\log x\sim\log\prod4R_j^2$ for boxes of proportional volume; boxes of volume $\le\tau\prod R_j^2$ contribute $O(\tau)$. $\square$

### 5.3 Proposition N$_{\rm CM}$  [PROOF-DRAFT; rests on E6 Theorem NK$_\infty^{\rm gen}$ ($l=c=0$) and E6 Corollary 2.4]

**Proposition N$_{\rm CM}$.** Let $F:G\to[0,1]$ be measurable with $m(F>0)<\infty$ and $H=F\star\tilde F$. Then
$$(\mathrm{Leb}_g\times\nu)\{(t,\delta):\Psi_H(t,\delta)>0\}\ \ge\ \Big(\frac4\pi\Big)^g\,m(F>0)\ \ge\ \Big(\frac4\pi\Big)^g\int F\,dm .$$
*Proof.* D6 §6 word for word, with $\mathbb C$ replaced by $K_{\mathbb R}=\mathbb R^{2g}$ (balls $B(w,2^{-k})$; Vitali constant $3^{2g}$),
$M_k\hat O$ by $M_k\hat{\mathfrak a}$, and Theorem NK$_\infty$ by E6's NK$_\infty^{\rm gen}$ for compact sets of finite level (for $v\nmid M_j$ the
$v$-component of $K_j-K_j$ is $\mathfrak a_v$, whose norm image is the support of $\nu_v$). The fibre measure $\sigma_{t,\delta}$ charges every
neighbourhood of every point of $\mathbf N^{-1}(t,\delta)$ (each local fibre is a finite union of orbits and $\sigma$ charges each). $\square$

## 6. Theorem MS$_{\rm CM}$  [PROOF-DRAFT, given Theorem E$_{\rm CM}$, Propositions F$_{\rm CM}$, N$_{\rm CM}$, Lemma T$_{\rm CM}$]

**Theorem MS$_{\rm CM}$.** Let $K$ be a CM field of degree $2g$, $\mathfrak a$ a fractional ideal, $\delta>0$, $\tau_0>0$. There is
$n_1=n_1(K,[\mathfrak a],\delta,\tau_0)$ such that for all $R\in\mathbb R^g_{>0}$ and all $S\subset M_R=\{z\in\mathfrak a:|\sigma_jz|\le R_j\}$ with
$|S|\ge\max(n_1,\delta|M_R|)$:
$$D(S)\ \ge\ (1-\tau_0)\,c_K\,\frac{|S|}{\sqrt{\log|S|}},\qquad c_K=\Big(\frac2\pi\Big)^g\sqrt{d_F\,N\mathfrak d_{K/F}}\ \beta_K .$$
The same holds for $S\subset x_0+\mathfrak a$ in a translated polydisc, and with the hypothesis in the form
$|S|\ge\delta\,(2\pi)^g\prod_jR_j^2/(\sqrt{|d_K|}N\mathfrak a)$.

*Proof.* The statement is invariant under $z\mapsto\alpha z$, $\alpha\in K^\times$ (a similarity; $\mathfrak a\mapsto\alpha\mathfrak a$,
$R_j\mapsto|\sigma_j\alpha|R_j$), so it depends on the class of $\mathfrak a$ only, and by §1 we may assume $R$ balanced (then
$|M_R|\sim(2\pi)^g\prod R_j^2/(\sqrt{|d_K|}N\mathfrak a)$, C4 Theorem B(a)). Translates: move the centre to a lattice point at the
cost of $R_j\mapsto R_j+C$. Suppose the theorem fails: balanced $R^{(i)}$, $\prod_jR^{(i)}_j\to\infty$, and
$S_i\subset\mathfrak a\cap P((R^{(i)})^2)$ with $|S_i|\ge\delta|M_{R^{(i)}}|$, $D(S_i)<(1-\tau_0)c_K|S_i|/\sqrt{\log|S_i|}$.

The proof is D6 §7 with the following substitutions; I list every place where something changes.

*Reduction (D6 §1).* $\hat1_S(\theta)=\sum_{z\in S}e(-\langle\theta,z\rangle)$ on $\mathbb T_{\mathfrak a}$ with the Haar probability measure:
$\int|\hat1_S|^2=|S|$; $T_\nu:=\sum_{d\in\Phi_\nu}(1_S*1_{-S})(d)=\int|\hat1_S|^2S_\nu$; $\nu$ is a (squared) distance of $S$ iff $T_\nu>0$;
(1.2) and (1.3) of D6 hold verbatim with $X=4R^2:=(4R_j^2)_j$, $\mathcal N(X)$ replaced by $A_{\mathfrak a}(X)$, Theorem E by Theorem
E$_{\rm CM}$.

*Step 0.* $\lambda_i:=\frac{\mathrm{covol}(\mathfrak a)}{\prod_j(R^{(i)}_j)^2}\sum_{z\in S_i}\delta_{(z/R^{(i)},z)}$ on the compact set
$\bar P(1)\times\hat{\mathfrak a}\subset G$; $\lambda_i(I\times(a+M\hat{\mathfrak a}))\le m(\cdot)+o(1)$ for boxes $I$ (lattice points of a coset of $M\mathfrak a$ in
$R^{(i)}I$; balanced). Weak-$*$ limit $\lambda=F\,dm$, $0\le F\le1$, $\int F=\lim|S_i|\mathrm{covol}(\mathfrak a)/\prod R_j^2=:\pi^g\delta_\infty$,
$\delta_\infty\ge\delta$. $H=F\star\tilde F$.

*Step 1.* $B_k=\prod_j[-\eta_k/2,\eta_k/2]^2\times M_k\hat{\mathfrak a}$, $M_k=k!$; $\mu_{i,k}$ = the uniform probability measure on
$\{M_kt:t\in\mathfrak a,\ t/R^{(i)}\in\prod_j[-\eta_k/(2M_k),\eta_k/(2M_k)]^2\}$. (7.1) of D6 holds with $R_j^{-2}$ replaced by
$\mathrm{covol}(\mathfrak a)/\prod_jR_j^2$.

*Step 2.* $c'=\tau_0\delta/8$; by Proposition N$_{\rm CM}$, $(\mathrm{Leb}\times\nu)\{\Psi_H>0\}\ge4^g\delta_\infty$; choose $c_0$ with
$(\mathrm{Leb}\times\nu)\{\Psi_H>3c_0\}\ge4^g(\delta_\infty-c')$. $\varepsilon=\min(c_0/8,c_0c'/(16\pi^g))$; $Q,\mathsf K$ from Theorem E$_{\rm CM}$.
$k$ with $\|H_k-H\|_\infty\le c_0$, $k\ge Q$ (so $M_k\in\mathfrak f_{\mathfrak a}(t)$ and $\langle t,M_ky\rangle\in\mathbb Z$ for $y\in\mathfrak a$ whenever
$N\mathfrak f_{\mathfrak a}(t)\le Q$), and $4\pi g\,\mathsf K\,\eta_k\le\varepsilon/2$. For $\theta=t+\xi\in\mathfrak M_{\mathfrak a}(Q,\mathsf K;4R^2)$ and
$M_kt'\in\mathrm{supp}\,\mu$: $|\langle\xi,M_kt'\rangle|\le\sum_j2\cdot\frac{\mathsf K}{2R_j}\cdot\frac{\eta_kR_j}{\sqrt2}$, so $0\le1-|\hat\mu(\theta)|^2\le\varepsilon$ on the major
arcs.

*Step 3.* Unchanged: for all but $(\frac{c'}4+o(1))A_{\mathfrak a}(X)$ norms $\nu\in B(X)$ whose type lies in
$\mathcal V_k=\{\Psi_{H_k}>2c_0\}$ (open on $\{\delta_v\ne0\ \forall v\mid M_k\}$), $T_\nu>0$; by Lemma T$_{\rm CM}$ there are at least
$(\delta_\infty-c'-\frac{c'}4-o(1))A_{\mathfrak a}(X)$ such norms.

*The constant.* $D(S_i)\ge(\delta_\infty-2c')A_{\mathfrak a}(4R^2)$ with
$A_{\mathfrak a}(4R^2)\sim\beta_K4^g\prod R_j^2/(\sqrt{d_F}N\mathfrak a\sqrt{\log x})$ and $|S_i|\sim\pi^g\delta_\infty\prod R_j^2/\mathrm{covol}(\mathfrak a)
=(2\pi)^g\delta_\infty\prod R_j^2/(\sqrt{|d_K|}N\mathfrak a)$, $\log x\sim\log|S_i|$ ($\delta$ fixed). So
$$\frac{D(S_i)\sqrt{\log|S_i|}}{|S_i|}\ \ge\ (1-o(1))\Big(1-\frac{2c'}{\delta_\infty}\Big)\beta_K\frac{4^g\sqrt{|d_K|}}{(2\pi)^g\sqrt{d_F}}=(1-o(1))\Big(1-\frac{\tau_0}4\Big)\Big(\frac2\pi\Big)^g\sqrt{d_FN\mathfrak d}\,\beta_K ,$$
using $|d_K|=d_F^2N\mathfrak d$: a contradiction. $\square$

**What is external** (all [SOURCE-CLAIM] or campaign results): the fundamental lemma for prime ideals; Hecke (H) for $K$;
Mertens for split primes; C4 Theorem A (count of norms in boxes, uniform in shape) [reviewed: CORRECT given (H), (D), (N)];
E6 Theorem LG$_{\rm CM}$(c) [PROVED-GIVEN, §2.3 there to be reviewed]; E6 Theorem NK$_\infty^{\rm gen}$ and Cor. 2.4
[PROVED there; NK for $g=1$ reviewed in R-phase6]; Vitali/Lebesgue. **No rate**, for the reason of D6 §8 (the robust norm
Kneser inequality is known only ineffectively).

---

## 7. Task 1: $\mathbb Z[\omega]$, the nine class-number-one fields, class number $>1$

### 7.1 $\mathbb Z[\omega]$: every change to D6, section by section  [PROOF-DRAFT: same status as MS$(\mathbb Q(i),1)$]

$O=\mathbb Z[\omega]$, $\omega=e^{2\pi i/3}$, $N(x+y\omega)=x^2-xy+y^2$, $O^\times=\mu_6$ ($w=6$), $d_K=-3$, $\mathrm{covol}(O)=\sqrt3/2$;
$3=-\lambda^2$, $\lambda=\sqrt{-3}=1+2\omega$ ramified; $p\equiv2\ (3)$ inert (in particular $2$, $N(2)=4$); $p\equiv1\ (3)$ split,
$p=\varpi\bar\varpi$. $\mathcal N$ = the Loeschian numbers, $\mathcal N(X)\sim bX/\sqrt{\log X}$, $b=0.63891$;
$r(n)=6\sum_{d\mid n}\chi_{-3}(d)$. Keeping D6's pairing $\langle\theta,z\rangle=\mathrm{Re}(\theta\bar z)$:

| D6 | for $\mathbb Z[i]$ | for $\mathbb Z[\omega]$ |
|---|---|---|
| Notation | torus $\mathbb C/O$, area 1 | torus $\mathbb C/O^\star$, $O^\star=\frac2{\sqrt{-3}}O$ (the dual of $O$ under $\mathrm{Re}(\theta\bar z)$; a hexagonal lattice with minimum $2/\sqrt3$, area $2/\sqrt3$); normalise Haar measure to mass 1 |
| major arcs | $a/q$, $a,q\in O$ | $a/q$ with $a\in O^\star$, $q\in O$; height $N(q)$ for $\gcd(\frac{\sqrt{-3}}2a,q)=1$ |
| (1.1)–(1.3) | | unchanged ($S_n$ is a function on $\mathbb C/O^\star$) |
| §3.1 | split $p\equiv1\ (4)$, $P_1\ge5$; $S_n=\frac14\sum_y$; $r=r_1r_2/4$; $r(m)=4\cdot2^{\omega(m)}$, $r_0=4\cdot2^{\kappa/4}$ | split $p\equiv1\ (3)$, $P_1\ge7$; $S_n=\frac16\sum_{y}S_{n_1}(\theta\bar y)$; $r=r_1r_2/6$; $r(m)=6\cdot2^{\omega(m)}$, $r_0=6\cdot2^{\kappa/4}$. $\theta\bar y$ is well defined mod $O^\star$ because $O^\star\bar y\subset O^\star$ |
| (3.4) | $r(N(y))\ge4\cdot2^{\#}$, constant $\frac14$ | $r(N(y))\ge6\cdot2^{\#}$, constant $\frac16$ |
| (3.5) | Mertens for $p\equiv1\ (4)$ | Mertens for $p\equiv1\ (3)$; same $C_0/\sqrt{\log z}$ |
| Lemma R | $(\pi+\varepsilon_1)V_{\mathcal Q}Y$ | $(\frac{2\pi}{\sqrt3}+\varepsilon_1)V_{\mathcal Q}Y$ (lattice density $2/\sqrt3$) |
| Lemma X | Euler factors: split $1$ (off $\mathcal W$), inert $(1+1/p)^{-1}$, $p=2$ | the same with inert $p\equiv2\ (3)$ and the ramified prime $3$ (factor $1$: $n$ and $3n$ are norms together); or use Lemma X$_{\rm CM}$ (§3.4), which avoids the citation |
| §3.5 | $\mathcal N(X)\ge\frac12bX/\sqrt{\log X}$, $b>\frac12$; $\pi+\varepsilon_1\le4$; $Q=4N_0Q_1$ | $b=0.6389>\frac12$ still; $\frac{2\pi}{\sqrt3}+\varepsilon_1\le4$; $|b|\ge1$ for $0\ne b\in O$, so $Q=4N_0Q_1$, $K=\sqrt{N_0}K_1$ as before |
| §4.1 | $g(p)=2/p-1/p^2$; $\pi Y/N(\alpha)+O(\sqrt Y/|\alpha|)$ | same $g$ ($p\ge7$); $\frac{2\pi}{\sqrt3}Y/N(\alpha)+O(\sqrt Y/|\alpha|)$ |
| §4.2 Dirichlet | $q=u+iv$, $0\le u,v\le L$; boxes in $\mathbb C/O$ | $q=u+v\omega$, $0\le u,v\le L$ ($|q|\le\sqrt3L$), cells of $\mathbb C/O^\star$ along the basis $\frac2{\sqrt{-3}},\frac{2\omega}{\sqrt{-3}}$, diameter $\le\frac4{\sqrt3L}$: $|\beta|\le\frac4{\sqrt3L|q|}$ |
| §4.2 rows | rows and columns of the disc | lines in the directions $1$ and $\omega$; $\|\psi\|:=\mathrm{dist}(\psi,O^\star)\le\frac2{\sqrt3}\max(\|\langle\psi,1\rangle\|,\|\langle\psi,\omega\rangle\|)$ |
| §4.2 spacing | $(\bar\alpha-\bar\alpha')a/q\in q^{-1}O\setminus O$, distance $\ge1/\lvert q\rvert$ | $\in q^{-1}O^\star\setminus O^\star$, distance $\ge\frac2{\sqrt3\lvert q\rvert}\ge1/\lvert q\rvert$; the disc $\Delta$ of diameter $\lvert q\rvert/8$ (constants change, (4.3) does not). Alternatively §4.2 above, which needs none of this |
| §4.3 | cosets of $\alpha mO$, covolume $N(\alpha)m^2$; $\psi$ trivial on $\mathfrak d$ iff $\bar q\mid\mathfrak d$; $N\pi\ge5$ | covolume $\frac{\sqrt3}2N(\alpha)m^2$; same criterion (dual of $O$ is $O^\star$, and $\frac{\sqrt{-3}}2a$ is prime to $q$); $N\pi\ge7$, $(N\pi-1)^{-1}\le N\pi^{-1/2}$. $J(\beta,Y)$ unchanged |
| §5.1 | fibres: inert or ramified one orbit, split $v+1$ | the same; ramified prime is $3$, the inert ones include $2$ |
| Prop. F | $U_M^+=U_MO^\times$; $\psi_\xi((\alpha))=(\alpha/\lvert\alpha\rvert)^{2k}\chi(\alpha/\bar\alpha)$, $\xi$ trivial on $\{\epsilon^2\}=\{\pm1\}$; at $p=2$: $-i=\bar\pi/\pi$ | $O^\times=\mu_6$, $\{\epsilon/\bar\epsilon\}=\{\epsilon^2\}=\mu_3$, so $k\in3\mathbb Z$ when $\chi$ is trivial on $\mu_3$; witness $\alpha=1+M+M\omega$; at the ramified prime: $-1=\bar\lambda/\lambda$ and $-1\in O^\times$ ($O^1_3=\{\pm1\}\cdot\{\bar w/w:w\in O_3^\times\}$). In the formulation of §5.1(i) no special argument is needed |
| Lemma T | D5 Theorem LG(c) | the same theorem (D5 proves it for all class-number-one fields; E6 for all) |
| Prop. N | NK$_\infty$, constant $4/\pi$; $\nu_p$: $1$, $p/(p+1)$, $\frac12$ at $2$ | the same; $\nu_3$ has mass $\frac12$; $m=\mathrm{Leb}\times\mathrm{Haar}$ |
| §7 Step 0 | $\lambda_j=R^{-2}\sum\delta$ | $\lambda_j=\frac{\sqrt3}2R^{-2}\sum\delta$; $\int F=\pi\delta_\infty$ with $\lvert S\rvert\sim\frac2{\sqrt3}\pi\delta_\infty R^2$ |
| constant | $D\ge(\delta_\infty-c')\mathcal N(4R^2)$, $c=4b/\pi=0.9730$ | the same inequality; $c=\frac{4b}{(2/\sqrt3)\pi}=\frac{2\sqrt3\,b}\pi=0.7045$ |

No step fails, and none needs a new idea. [COMPUTED, `cm_fibres_3_1e6.log`: for $X=10^6$, 180874 norms: at a generic
$\theta$, $|S_n|^2/r(n)$ averages $0.98,0.96$ at $r=24,48$; $1.94,1.88$ at a $\theta$ fixed by a reflection; denominators
$2$, $3$, $5$ give $8.0,13.6$; $4.0,5.8$; $4.0,7.1$: growth with $r$, i.e. major. The window identity was checked with
$m=61\cdot67$.] Result: **MS$(\mathbb Q(\sqrt{-3}),1)$: a subset $S$ of density $\ge\delta$ of a disc of the triangular lattice has
$D(S)\ge(1-o_\delta(1))\,0.7045\,|S|/\sqrt{\log|S|}$** [PROOF-DRAFT]. (This is the sharp-constant stability statement inside
the triangular lattice; it plays no role in excluding other fields.)

### 7.2 The nine fields of class number one

$d=-3,-4,-7,-8,-11,-19,-43,-67,-163$: $\mathcal G$ trivial, every ideal principal, so D6's proof applies with $\mathfrak a=O_K$ and
the table of §7.1 with: $w=2$ for $d\ne-3,-4$ (then $\{\epsilon/\bar\epsilon\}$ is trivial and every $k\in\mathbb Z$ occurs in Proposition F);
split primes $(d/p)=1$; lattice density $2/\sqrt{|d|}$; $O^\star=\frac2{\sqrt d}O$; the ramified prime(s) $p\mid d$.
The only new feature: **for $d=-7$ the prime 2 splits**, $N\mathfrak P=2$. (a) The window uses $P_1\ge5$, so it is not
affected. (b) In the sieve $g(2)=\frac34<1$: allowed. (c) In §4.3 the factor $(N\mathfrak P-1)^{-1}$ is $1$: the sifted set
$\{y:\mathfrak P\nmid y,\bar{\mathfrak P}\nmid y\}$ is one residue class mod 2, so frequencies with denominator $\mathfrak P$, $\bar{\mathfrak P}$, $2$
are genuinely major for the sifted sums; they are in $\mathfrak M(Q_1,\cdot)$ for $Q_1\ge4$, and for $N\mathfrak f>Q_1$ the bound
$\prod(N\mathfrak P-1)^{-1}\le4N\mathfrak f^{-1/2}$ of §4.3 holds. Constants $c_K$: $0.7045,\ 0.9730,\ 1.2207,\ 1.5717,\ 1.4302$ for
$d=-3,-4,-7,-8,-11$ (C2 table), larger for the rest. [PROOF-DRAFT]

### 7.3 Class number $>1$

This is §§2–6 with $g=1$; I list what replaces what, since the task asks for it explicitly.

- *Fibres of norms of elements in a fixed ideal class.* $S\subset\mathfrak a$; the squared distances are the values of the
  binary form of the class of $\mathfrak a$, times $N\mathfrak a$. $\Phi_\nu\leftrightarrow\{$integral ideals $\mathfrak B$ of norm $\nu/N\mathfrak a$ in the
  class of $\mathfrak a^{-1}\}\times\mu_K$ (Lemma 2.2; for $g=1$, $\mathcal P^1$ = the principal ideals in $\mathcal J$ and $\mathcal G\cong\mathrm{Cl}(K)^2$).
  $r_{\mathfrak a}$ is not multiplicative; what is used is only Lemma G ($r\ge w2^{\omega_{\rm split}-|\mathcal G|^2}$ on norms) and (2.1).
- *Window factorisation with ideals.* $n=n_1n_2$ is replaced by $\mathfrak B=\mathfrak B_1\mathfrak B_2$ with $\mathfrak B_1$ supported on primes
  $p=\varpi\bar\varpi$ **represented by the principal form** (density $1/(2h)$ of all primes). Then $\mathfrak B_1$ is principal,
  $x$ ranges over the $w2^{|T|}$ elements of $O_K$ of norm $n_1$, and $y=d/x$ over **all** of $\Phi^{\mathfrak a}_{n_2}$: the
  class condition stays entirely in the factor $y$, where the sieve majorant does not see it.
- *Principal versus non-principal.* Non-principal split primes are never factored out; they enter (a) the sieve
  (as divisibility of $y$ by an ideal, i.e. membership in the sublattice $\mathfrak P\mathfrak a$: Lemma 4.2 treats lattices, not
  multiples), (b) Lemma G, (c) Proposition F through the characters of $\mathcal G^{(M)}$, (d) the count of norms and their types
  through E6's LG$_{\rm CM}$ (the group $\mathcal G_{\mathfrak m}$ there) and C4 Theorem A.
- *Caveat on convergence* (from R5): when $\mathcal G\ne1$ the count $A_{\mathfrak a}(X)$ converges like $(\log x)^{-1/(2|\mathcal G|)}$-ish;
  the theorem is asymptotic and ineffective anyway.

[COMPUTED: `cm_fibres_23_1e6.log` ($h=3$), `cm_fibres_20_1e6.log` ($h=2$): window identity with principal primes; square-root
cancellation at generic $\theta$ ($|S|^2/r=0.99,1.00,0.92$ and $1.00,0.98,1.03$ at $r=8,16,32$); major behaviour at
denominators $2,3,5,7$.]

---

## 8. Task 3: non-CM fields

### 8.1 Does the box definition allow them?  Yes.  [PROVED observations]

A box (B2 §3.1) for a conjugation-stable $K_0\subset\mathbb C$: an ideal $\mathfrak a$, radii $R_\sigma=R_{\bar\sigma}$ for all $d$ embeddings,
$\prod_\sigma R_\sigma\le|S|e^{T}N\mathfrak a$, $|\sigma z|\le R_\sigma$, $m_zz\in\mathfrak a$, $m_z\le e^T$. Let $F=K_0\cap\mathbb R$, $\tau$ = complex conjugation
(an automorphism of $K_0$), $K_0=F(\sqrt{-q})$. $K_0$ is CM iff $F$ is totally real and $q$ totally positive. Otherwise
$F$ has $e\ge1$ real places with $\rho(q)>0$ ("Euclidean"; the identity is one), $l$ real places with $\rho(q)<0$
("Lorentzian": two real embeddings $\sigma,\sigma\tau$ of $K_0$ above $\rho$), $s$ complex places (two complex places of $K_0$ above
each), $l+s\ge1$, $[F:\mathbb Q]=e+l+2s$.
1. The box is a **bounded** window $\mathsf B=\{|w_\sigma|\le R_\sigma\}$ in $K_0\otimes\mathbb R=\mathbb C^e\times(\mathbb R^2)^l\times(\mathbb C^2)^s$: squares at
   Lorentzian places, bidiscs at complex ones. Nothing in the definition refers to the signature.
2. **Units of $K_0$ rebalance it**: $O_{K_0}^\times$ has rank $r_1+r_2-1$ and its logarithmic image is a full lattice in the
   trace-zero hyperplane, so some unit $\varepsilon$ makes all $|\sigma\varepsilon|R_\sigma$ equal up to a factor $c_{K_0}$; $z\mapsto\varepsilon z$ is a
   similarity of the plane ($\varepsilon$ need not be real), preserves $\mathfrak a$ and $D$. So WLOG $R_\sigma\asymp\varrho$ for all $\sigma$, and then
   $|\mathfrak a\cap\mathsf B|\sim\mathrm{vol}(\mathsf B)/\mathrm{covol}(\mathfrak a)$. A box set is a subset of density $\ge\delta(T)>0$ of a balanced
   model set of $K_0$ (§9.1), exactly as for CM fields.
3. **The box field is the field of $S$** (so "non-CM box" means: $K(P)$ itself is not CM). *Lemma 8.1.* If $S$ admits a box
   of parameter $T$ in $K_0$ and $|S|\ge n_2(T,K_0)$, then $K(S)=K_0$. *Proof.* Let $a\ne b\in S$, $M=\mathrm{lcm}(1..\lfloor e^T\rfloor)$,
   $S'=(S-a)/(b-a)\subset K':=K(S)$ (C1 Lemma 1.1), $k=[K_0:K']$. $S'\subset\mathfrak a''\cap\mathsf B''$, $\mathfrak a''=M^{-2}(b-a)^{-1}\mathfrak a$,
   $R''_\sigma=2R_\sigma/|\sigma(b-a)|$, $\prod R''_\sigma\le C_T|S|N\mathfrak a''$. For $z\in K'$, $\sigma z$ depends on $\sigma|_{K'}$ only, so
   $S'\subset\mathfrak a'\cap\{|\sigma'z|\le\rho_{\sigma'}\}$, $\mathfrak a'=\mathfrak a''\cap K'$ (a fractional ideal of $K'$), $\rho_{\sigma'}=\min_{\sigma|\sigma'}R''_\sigma$. Lattice
   points of an ideal lattice in a box (after balancing by units of $K'$): $|S'|\le C_{K'}(1+\prod_{\sigma'}\rho_{\sigma'}/N\mathfrak a')$. And
   $\prod_{\sigma'}\rho_{\sigma'}^k\le\prod_\sigma R''_\sigma$, $N_{K'}(\mathfrak a')^k=N_{K_0}(\mathfrak a'O_{K_0})\ge N_{K_0}(\mathfrak a'')$. So
   $(|S|/C_{K'}-1)^k\le C_T|S|$, which forces $k=1$ for large $|S|$. $\square$ (Example: a triangular-lattice disc of radius
   $R$ lies in ideals of $\mathbb Q(\zeta_{12})$ but needs $R_{\sigma_2}\ge R$, so $\prod R_\sigma\ge R^4\gg|S|$: not a box.)
4. Squared distances in a non-CM box set: $\nu=N_{K_0/F}(z-z')\in\mathfrak n_0$ with $|\rho\nu|\le4R_\sigma R_{\sigma\tau}$ at every place $\rho$ of
   $F$, positive at Euclidean places, **of both signs at Lorentzian places**, complex at complex places. The trivial
   bound is $D(S)\le C\prod R_\sigma\asymp|S|/\delta$; the elements of $\mathfrak n_0$ that are norms from $K_0$ have density
   $\asymp(\log x)^{-1/2}$ (half of the primes of $F$ are inert in $K_0$), so the heuristic count is again
   $\asymp n/\sqrt{\log n}$, with a larger constant (C2 (2.3): factor 2 per Lorentzian place for the sign, and no
   $1/w$). So few-distance sets *in the sense $D\le Cn/\sqrt{\log n}$* do exist in non-CM boxes (the full box set, by
   C2's numerics: $D\sqrt{\log n}/n\approx4.7$–$7.9$ at $n=10^6$ for three quartic fields), and the box theorem with
   bounded $T$ cannot exclude them by itself; only the constant can.

### 8.2 What changes: infinite fibres

$U^1=\{u\in O_{K_0}^\times:u\tau(u)=1\}$ has rank $l+s>0$ (Lemma 2.1(a) fails). It acts on the physical plane by rotations of
infinite order ($|u|=1$) and on each Lorentzian plane by boosts $(x,y)\mapsto(\sigma(u)x,\sigma(u)^{-1}y)$. $\Phi_\nu=\{d\in\mathfrak a:N(d)=\nu\}$ is
infinite: a finite union of $U^1$-orbits. Lemma 2.2 holds with "$w$-to-one" replaced by "with fibres the $U^1$-orbits"
($O^\times_{K_0}\cap K^1=U^1$). Define
$$r_*(\nu):=|\Phi_\nu/U^1|\qquad(\text{finite};\ =\#\{\text{admissible ideals in the box of Lemma 2.2}\}).$$
- Lemma G holds for $r_*$: $r_*(\nu)\ge2^{\omega_{\rm split}(\mathfrak m_\nu)-|\mathcal G|^2}$ [PROVED: same proof].
- Lemma 2.4 holds in the form: fix representatives $x_1,\dots,x_{2^{|T|}}$ of $\Phi^O_m/U^1$ (products of $\varpi_{\mathfrak p}^{(\pm)}$);
  every $d\in\Phi_{m\nu_2}$ is $x_iy$ for exactly one $i$ and one $y\in\Phi_{\nu_2}$; $r_*(m\nu_2)=2^{|T|}r_*(\nu_2)$ [PROVED].
- $T_\nu=\sum_{d\in\Phi_\nu}(1_S*1_{-S})(d)=\int|\hat1_S|^2S^{\mathsf B}_\nu$ with the **truncated** fibre sum
  $S^{\mathsf B}_\nu(\theta)=\sum_{d\in\Phi_\nu\cap2\mathsf B}e(\langle\theta,d\rangle)$ ($1_S*1_{-S}$ is supported in $2\mathsf B$). The number of points of one
  orbit in $2\mathsf B$ is $\asymp\prod_{\rho\ \rm split}\big(1+\log^+\frac{4R_\sigma R_{\sigma\tau}}{|\rho\nu|}\big)/\mathrm{Reg}(U^1)$: bounded for typical $\nu$, and possibly
  zero. So **an admissible norm need not be a distance of the full box**, and the natural normalisation is $r_*(\nu)$, not
  $|\Phi_\nu\cap2\mathsf B|$.

### 8.3 Theorem E$_{\rm nc}$  [PROOF-DRAFT, sketch: the steps that differ from §3 are written; nothing else was rechecked]

**Statement.** For balanced $\mathsf B$ (radii $\asymp\varrho$), $\varepsilon>0$: there are $Q,\mathsf K$ with
$\sum_{\nu}|S^{\mathsf B}_\nu(\theta)|/r_*(\nu)\le\varepsilon\,\varrho^{d}/\sqrt{\log\varrho}$ for all $\theta$ outside the major arcs
$\{\exists t\in K_0,\ N\mathfrak f_{\mathfrak a}(t)\le Q,\ |\theta_\sigma-\sigma t|\le\mathsf K/\varrho\ \forall\sigma\}$; the sum is over all $\nu$ with
$\Phi_\nu\cap2\mathsf B\ne\emptyset$.

*Sketch.* With the representatives $x_i$ (a finite set fixed with the window, all conjugates bounded above and below):
$$\frac{|S^{\mathsf B}_\nu(\theta)|}{r_*(\nu)}\le\frac1{r_*(\nu_2)}\sum_{y\in\Phi_{\nu_2}\cap C\mathsf B}\Big|\frac1{2^{|T|}}\sum_i1[x_iy\in2\mathsf B]\,e(\langle\theta\bar y,x_i\rangle)\Big| .$$
Sum over $\nu$, Cauchy–Schwarz with the weight $W(y)=1/r_*(N(y))$ over $y\in\mathfrak a\cap C\mathsf B$. First factor:
$\sum_{y\in\mathfrak a\cap C\mathsf B}W(y)=\sum_\nu|\Phi_\nu\cap C\mathsf B|/r_*(\nu)$, which is $\le C\sum_y2^{-\omega_{\rm split}(y)}\le C\varrho^d/\sqrt{\log\varrho}$ by Lemma G and
the sieve (first claim of Lemma R; no count of norms is needed here). Second factor: expanding the square gives
$4^{-|T|}\sum_{i,i'}\sum_{y\in\mathfrak a\cap\mathsf B_{i,i'}}W(y)e(\langle\theta(\bar x_i-\bar x_{i'}),y\rangle)$ with
$\mathsf B_{i,i'}=x_i^{-1}2\mathsf B\cap x_{i'}^{-1}2\mathsf B$, **again a centred box** (minimum of the radii). The diagonal is
$\le2^{-|T|}\sum W$; off the diagonal the sieve majorant (3.2) and Lemma R apply: Lemma R's proof (§4) uses only that
$\mathfrak a$ is an ideal lattice in $K\otimes\mathbb R$, a convex window that is a product of discs and intervals, and the splitting
of primes in $K/F$; at a real coordinate the Bessel factor of (4.3) is $\sin(2\pi\eta R)/(\pi\eta)$, with decay $|\eta R|^{-1}$.
Lemma X: by the sieve, as in §3.4. $\square$ (sketch)

*What is not checked:* the cut-offs $1[x_iy\in2\mathsf B]$ make the inner sum depend on the position of $y$, which is harmless
for the upper bound above but must be carried through Proposition F; and the normalisation by $r_*$ must match the one
in the main term (8.1).

### 8.4 The main term and the constant  [HEURISTIC until (NC-A), (NC-F) are proved]

*Fibre equidistribution.* $\Phi_\nu/U^1$ is a finite subset of a coset of the **compact** group
$\Gamma_{\rm nc}=\big(K^1_{\mathbb R}\times\prod_{v\mid M}O^1_{K,v}/(1+M)\big)/U^1$, $K^1_{\mathbb R}=(S^1)^e\times(\mathbb R^\times)^l\times(\mathbb C^\times)^s$, and the proof of
Proposition F$_{\rm CM}$ (characters of $\Gamma_{\rm nc}$ are Grössencharacters of $K_0$; conditioning on the class in $\mathcal G^{(M)}$;
Hecke) should give, for typical $\nu$ and continuous $H$ with compact support in $K_{\mathbb R}\times\mathfrak a/M\mathfrak a$:
$$\frac1{r_*(\nu)}\sum_{d\in\Phi_\nu}H(d/\varrho,d\bmod M)\ \approx\ \frac1{\mathrm{Reg}^1}\int H\,d\sigma_{t,\nu},\qquad\sigma_{t,\nu}=\text{Haar measure of the fibre }\{N=t\}\times\prod_v\sigma_{v,\nu}, \tag{8.1}$$
an **infinite** measure on the non-compact fibre (hyperbolas), finite on compact sets; $\mathrm{Reg}^1$ = covolume of $U^1$ in
$K^1_{\mathbb R}/(\text{compact part})$.
*Kneser.* E6 Theorem NK$_\infty^{\rm gen}$ [PROVED there]: $(\mathrm{Leb}\times\nu)(\mathbf N(X-X))\ge(\frac4\pi)^e(\frac12)^l(\frac1\pi)^s\,m(X)$.
*Types.* The admissible types are equidistributed (NC-A below).
*Constant.* With these, the argument of §6 gives for $S$ of density $\ge\delta$ in a box set:
$D(S)\ge(1-o(1))\,m_K\,|S|/\sqrt{\log|S|}$,
$$m_K=\beta^{\rm nc}_K\Big(\frac2\pi\Big)^e\Big(\frac12\Big)^l\Big(\frac1{2\pi}\Big)^s\sqrt{|d_F|\,N\mathfrak d_{K/F}},\qquad\text{i.e.}\qquad m_K=c^{\rm box}_K\cdot4^{-l}\,16^{-s}=c^{\lambda=1}_K\cdot2^{-l}16^{-s},$$
where $\beta^{\rm nc}_K/\sqrt{\log x}$ is the density of $N(\mathfrak a)$ among the elements of $\mathfrak n_0$ in a box with positive sign at the
Euclidean places, $c^{\rm box}_K$ is C2's (2.3) with $\lambda=2$ (the full box set: ratios $\frac4\pi$, $2$, $\frac{16}\pi$ of
$\mathrm{vol}\,\mathbf N(2\mathsf B)/\mathrm{vol}\,\mathsf B$ per place) and $c^{\lambda=1}_K$ its diamond value. (Derivation:
$\mathrm{covol}(\mathfrak a)=2^{-(e+2s)}\sqrt{|d_K|}N\mathfrak a$, $\mathrm{covol}_F(\mathfrak n_0)=2^{-s}\sqrt{|d_F|}N\mathfrak a$, $|d_K|=d_F^2N\mathfrak d$.)
For C2's three quartic examples ($e=l=1$, $s=0$; $c^{\lambda=1}=5.05,6.86,10.27$): $m_K\approx2.5,\ 3.4,\ 5.1$, far above
$0.79$. The loss $2^{-l}$ against the diamond is E6's constant $\frac12$ for arbitrary compact sets in a Lorentzian plane;
the sharp constant is probably $1$ (diamond; C2 §3), not needed.

### 8.5 The cheapest rigorous bound, and what blocks it

**There is no cheap bound.** Any lower bound of the form $c\,|S|/\sqrt{\log|S|}$ has to resolve the fibres of the norm to
within a bounded factor *on average over $\nu$ with the weight $1/r$*: counting pairs (energy) loses a power of $\log$
(D6 §2.1.3), Theorem S-type arguments lose $\sqrt{\log(1/\delta)}$ (E6 §5.4) with $\delta=e^{-O(T^*)}$ here, and
Minkowski-distance bounds via Guth–Katz give $n/\log n$. In a non-CM field the fibre structure is the CM one *plus* the
$U^1$-orbits cut by the window, so it is strictly harder. What I can say is that the route of §§2–6 goes through
formally, and the missing pieces are these exactly stated lemmas (none of which looks out of reach, but none was
attempted beyond the sketches above):

- **[NEEDS: (NC-A) norms and types in signed boxes.]** For $K_0=F(\sqrt{-q})$ conjugation-stable, $\mathfrak a$ an ideal, $M\ge1$,
  $\Omega\subset\prod_{v\mid M}\mathfrak n_{0,v}$ compact with $\nu_M(\partial\Omega)=0$, and $\mathsf E\subset F\otimes\mathbb R=\mathbb R^e\times\mathbb R^l\times\mathbb C^s$ a box
  (positive at Euclidean places): $\#\{\nu\in N_{K_0/F}(\mathfrak a)\cap\lambda\mathsf E:\nu\in\Omega\}=(\nu_M(\Omega)+o(1))\,\beta^{\rm nc}_K\,\mathrm{vol}(\lambda\mathsf E)/(\mathrm{covol}_F(\mathfrak n_0)\sqrt{\log\mathrm{vol}(\lambda\mathsf E)})$,
  uniformly in the shape. (C4 §7.1 and E6 §6 say the proofs of C4 Theorem A and E6 LG(b),(c) do not use CM except
  through signs; nobody has rewritten them. $\beta^{\rm nc}_K=2^{1-r'}\sqrt{L(1,\chi)E/(\pi\rho_F)}$ with $r'$ = the number of
  ramified finite primes, corrected when $r'=0$; to be derived.)
- **[NEEDS: (NC-F) fibre equidistribution.]** (8.1) for all $\nu$ outside a set of relative density 0, with
  $r_*(\nu)$ and the Haar measure normalised by $\mathrm{Reg}^1$. (Proof plan: §5.1 with $\Gamma_{\rm nc}$; new point: weak
  approximation gives density of $K^{1}$ in $K^1_{\mathbb R}\times\prod O^1_v$, and one needs it modulo $U^1$, which is automatic.)
- **[NEEDS: Theorem E$_{\rm nc}$ written in full]** (§8.3), including Lemma R for windows with interval factors.
- **[NEEDS: (NC-C) the constant.]** $m_K>0.7045/c_0$ ($=0.783$ for $c_0=0.9$) for every non-CM conjugation-stable field,
  or at least for those of degree $\le d_0$ and discriminant $\le e^{T^*}$. From the class number formula,
  $m_K^2\asymp_{\rm sig}4^{1-r'}\frac{h_K}{h_F}\cdot\frac{R_K}{R_F}\cdot\frac{\sqrt{|d_F|N\mathfrak d}}{\rho_F}\cdot E$: the CM proof (C4 Theorem C: Chevalley for
  $4^{1-r'}h_K/h_F$, Louboutin for $\rho_F$) carries over **except** that $R_K/R_F$, which is $2^{g-1}/Q$ for CM fields, is now
  $\asymp$ the regulator of $U^1$; one needs a lower bound for relative regulators of quadratic extensions (Friedman–Skoruppa,
  Bergé–Martinet [SOURCE-CLAIM, not read]) strong enough to beat $2^{-l}(2\pi)^{-s}$ per place, and there is no factor $1/w$ to
  lose ($w=2$ if $l\ge1$). For fixed degree, $m_K\to\infty$ with the discriminant, so (NC-C) is a finite computation per
  degree plus an asymptotic argument in the degree; not done.

*Soft partial exclusions already available* (C2 Prop. 7.1; E6 §6(ii)): if $P$ contains a triangle whose squared sides
have rational ratios, $K(P)$ has no real place, so $l=0$ and only complex places of $F$ remain. This is not implied by
the hypotheses of the box theorem.

---

## 9. Task 4: the conditional main theorem

### 9.1 Hypotheses

$n=|P|$, $L=\log2n$, $D(P)$ = number of distinct distances. (A), (B$'[c_1,c_0,\delta]$), (C$[\theta,\delta_0,C_0,T_\theta]$) are the three
statements of B2 §3.1 (Price, Hexagon 2612.03581v1: Assertion A as stated at l. 167–170; (B$'$) = Assertion B for
$D\le c_1n/\sqrt L$ with a box on $\ge c_0n$ points of parameter $L^\delta$; (C) = Assertion C with $\theta$ in place of $\frac12$),
with $\delta<\delta_0/3$. A *box of parameter $T$* in a conjugation-stable number field $K_0\subset\mathbb C$ for a finite $S\subset\mathbb C$: a direct
similarity $\phi$, a fractional ideal $\mathfrak a$ of $K_0$, radii $R_\sigma=R_{\bar\sigma}>0$ with $\prod_\sigma R_\sigma\le|S|e^TN\mathfrak a$, such that
$|\sigma z|\le R_\sigma$ and $m_zz\in\mathfrak a$, $1\le m_z\le e^T$, for all $z\in\phi(S)$; $\log|d_{K_0}|\le T$, $[K_0:\mathbb Q]\le(\log T)^3$.

> **MS$^*(K_0,\kappa)$.** For every fractional ideal $\mathfrak a$ of $K_0$ and every $\delta'>0$ there is $n_1$ such that for all radii
> $R_\sigma=R_{\bar\sigma}$ and all $S\subset\{z\in\mathfrak a:|\sigma z|\le R_\sigma\ \forall\sigma\}$ with $|S|\ge\max(n_1,\ \delta'\prod_\sigma R_\sigma/N\mathfrak a)$:
> $D(S)\ge\kappa\,|S|/\sqrt{\log|S|}$.
>
> **MS$^*(\kappa_0)$**: MS$^*(K_0,\kappa_0)$ for every conjugation-stable non-real number field $K_0\ne\mathbb Q(\sqrt{-3})$.

MS$^*(K_0,\kappa)$ is invariant under $\mathfrak a\mapsto\alpha\mathfrak a$ ($\alpha\in K_0^\times$; $z\mapsto\alpha z$ is a similarity,
$\prod|\sigma\alpha|R_\sigma/N(\alpha\mathfrak a)=\prod R_\sigma/N\mathfrak a$), so $n_1=n_1(K_0,[\mathfrak a],\delta',\kappa)$.

**Status of MS$^*$, field by field.**

| $K_0$ | best $\kappa$ | status | needed for extremizers ($\kappa>0.7045/c_0=0.783$) |
|---|---|---|---|
| $\mathbb Q(i)$ | every $\kappa<0.9730$ | [PROOF-DRAFT] D6 (under review) or §6 | $\theta_{\rm MS}>0.805$ of $c_K$ |
| $\mathbb Q(\sqrt{-7})$ | $<1.2207$ | [PROOF-DRAFT] §6, §7.2 | $>0.64$ of $c_K$ |
| other imaginary quadratic, any class number | $<c_K$, $c_K\ge1.118$ | [PROOF-DRAFT] §6, §7.3; $c_K$ bound: C4 Thm C | $\le0.70$ of $c_K$ |
| CM, degree 4 | $<c_K$, $c_K\ge1.089$ (min. computed $1.551$) | [PROOF-DRAFT] §6 | $\le0.72$ ($0.505$ with $1.551$) |
| CM, degree $\ge6$ | $<c_K$, $c_K\ge1.066$ | [PROOF-DRAFT] §6 | $\le0.735$ |
| non-CM | $m_K$ of §8.4 [HEURISTIC] | **open**: (NC-A), (NC-F), E$_{\rm nc}$, (NC-C) | $m_K>0.783$ |
| $\mathbb Q(\sqrt{-3})$ | (not needed) $<0.7045$ | [PROOF-DRAFT] §7.1 | — |

(MS$^*$ for CM $K_0$ is Theorem MS$_{\rm CM}$: a set as in MS$^*$ has $|S|\ge\delta'\prod_jR_j^2/N\mathfrak a\ge\delta''|M_R|$ once $|M_R|$ is large,
and $|M_R|\ge|S|\ge n_1$.)

### 9.2 The theorem

> **Conditional Main Theorem.** Assume (A), (B$'[c_1,c_0,\delta]$), (C$[\theta,\delta_0,C_0,T_\theta]$) with $\delta<\delta_0/3$, and
> MS$^*(\kappa_0)$. Let
> $$0<c\le\min(c_1,1),\qquad c<c_0\min(\theta,\kappa_0).$$
> Then there are $n_0$, $T^*$ and $s\in(0,1)$ such that every planar set $P$ with $n\ge n_0$ points and
> $D(P)\le c\,n/\sqrt{\log2n}$ satisfies:
> 1. $K(P)=\mathbb Q(\sqrt{-3})$; equivalently, $P$ is similar to a subset of the triangular lattice $\mathbb Z[\omega]$;
> 2. more precisely there are a similarity $\phi$ with $\phi(P)\subset\mathbb Q(\omega)$, an integer $1\le M\le\exp(e^{T^*})$ and a subset
>    $S\subset P$, $|S|\ge(1-s)c_0n$, with $\phi(S)\subset\frac1M\mathbb Z[\omega]\cap\{|z|\le R\}$ and
>    $\#(\frac1M\mathbb Z[\omega]\cap\{|z|\le R\})\le C(T^*)\,n$: a positive proportion of $P$ is a subset of bounded density of a
>    lattice disc;
> 3. every $x\in P\setminus S$ has $\phi(x)\in\frac1{m}\mathbb Z[\omega]$ with $m\le C(T^*)n^2$ (R3 item 3).
>
> In particular (taking $c$ slightly above $0.7045$): if moreover $c_0\min(\theta,\kappa_0)>\frac{2\sqrt3}\pi b_{\rm L}=0.7045$, then for
> all sufficiently large $k$ every planar set with at most $k$ distinct distances and the maximum number of points is
> similar to a subset of the triangular lattice.

**Constants.** With the campaign's readings of Price's proofs (R3 §3, Phase 4: any $c_1<1$; $c_0=0.9-o(1)$; any $\theta<1$) and
$\kappa_0<0.9730$ arbitrary: the theorem holds for every $c<c_{\max}=0.9\times0.9730=0.8757$. The binding constraints are
$c_0=0.9$ (Price's first box; $1-1/5770$ under B's stronger reading, which would give $c_{\max}=0.9728$) and
$c_{\mathbb Q(i)}=0.9730$ (sharp: a disc of $\mathbb Z[i]$ has $D\sim0.9730\,n/\sqrt{\log n}$, so no theorem of this kind can hold for
$c\ge0.9730$). If MS$^*$ is known only for a subfamily $\mathcal F$ of fields, the theorem holds with conclusion "$K(P)=\mathbb Q(\sqrt{-3})$ or
$K(P)\notin\mathcal F$": with §6 and Lemma 8.1 (which gives $K(P)=K(S)=K_0$ for large $n$, so that "$K_0$ is CM" is a property of $P$), **"$K(P)=\mathbb Q(\sqrt{-3})$ or $K(P)$ is not a CM field"** [PROOF-DRAFT], conditional on Price alone.

*Proof.* Choose $s\in(0,1)$ with $s\le1-c/(\theta c_0)$ and $c<\kappa_0(1-s)c_0$. By the signed form of Theorem B2 (R3 §6) there are
$T^*=T^*(s,C_0,T_\theta)$ and $n_0'$ such that for $n\ge n_0'$: (1) some $S\subset P$, $|S|\ge(1-s)c_0n$, admits a box of parameter $T^*$
in a field $K_0$ with $|d_{K_0}|\le e^{T^*}$; (2) $K(P)=K(S)\subset K_0$ and $\phi(P)\subset K_0$; (3) the denominators of $P\setminus S$.
$K_0$ is conjugation-stable and non-real (it contains $\phi(S)$, which is not collinear: a collinear set of $|S|$ points has
$|S|-1>D(P)$ distances). By Hermite, $K_0$ belongs to a finite set $\mathcal L(T^*)$ of fields.

*A box set is a dense subset of a model set.* Let $M=\mathrm{lcm}(1,\dots,\lfloor e^{T^*}\rfloor)\le\exp(e^{T^*}\cdot1.04)$ and $\mathfrak a_1=M^{-1}\mathfrak a$, a
fractional ideal with $N\mathfrak a_1=M^{-d}N\mathfrak a$, $d=[K_0:\mathbb Q]$. Then $\phi(S)\subset\{z\in\mathfrak a_1:|\sigma z|\le R_\sigma\}$ and
$$|S|\ \ge\ e^{-T^*}\frac{\prod_\sigma R_\sigma}{N\mathfrak a}=\delta'\,\frac{\prod_\sigma R_\sigma}{N\mathfrak a_1},\qquad\delta':=e^{-T^*}M^{-d}>0 ,$$
and $\delta'$ depends on $T^*$ only ($d\le(\log T^*)^3$). The ideal class of $\mathfrak a_1$ is one of $h_{K_0}$, $K_0\in\mathcal L(T^*)$. Let $n_1^*$
be the maximum of $n_1(K_0,[\mathfrak a_1],\delta',\kappa_0)$ over these finitely many data.

*Contradiction unless $K_0=\mathbb Q(\sqrt{-3})$.* Suppose $K_0\ne\mathbb Q(\sqrt{-3})$ and $n\ge n_0:=\max(n_0',n_1^*/((1-s)c_0),n_3)$. By
MS$^*(K_0,\kappa_0)$ and monotonicity of $t/\sqrt{\log t}$:
$$D(P)\ge D(S)\ge\kappa_0\frac{|S|}{\sqrt{\log|S|}}\ge\kappa_0(1-s)c_0\frac{n}{\sqrt{\log n}}>c\,\frac n{\sqrt{\log2n}}\ge D(P).$$
So $K_0=\mathbb Q(\sqrt{-3})$; $K(P)\subset K_0$ is not real, hence $K(P)=\mathbb Q(\sqrt{-3})$ and $\phi(P)\subset\mathbb Q(\omega)$. A finite subset of
$\mathbb Q(\omega)$ lies in $\frac1m\mathbb Z[\omega]$, which is similar to $\mathbb Z[\omega]$: item 1. (Conversely a subset of a triangular
lattice has $K(P)\subset\mathbb Q(\omega)$.) Item 2: $\mathfrak a_1$ is a fractional ideal of the principal ideal domain $\mathbb Z[\omega]$, so after a
further similarity $\mathfrak a_1=\frac1M\mathbb Z[\omega]$, the box is a disc $|z|\le R$ with $R^2\le|S|e^{T^*}N\mathfrak a$, and the number of
lattice points in it is $\le C\,R^2/N\mathfrak a_1\le C|S|/\delta'$. Item 3 is R3's item 3. Extremizers: the triangular-lattice disc gives
$g(k)$-type sets with $D\le(0.7045+o(1))n/\sqrt{\log n}$, so a set with at most $k$ distances and the maximum number
of points has $D(P)\le k\le c\,n/\sqrt{\log2n}$ for any fixed $c>0.7045$ and $k$ large. $\square$

**Remarks.** (1) All constants are ineffective twice over: $T^*$, $n_0'$ from Price's compactness arguments, and $n_1$
from §6. (2) The theorem does not need Lemma 8.1, but by it the hypothesis MS$^*(K_0,\cdot)$ is used only for $K_0=K(P)$, and
only for sets $S$ with $K(S)=K_0$. (3) What the theorem does *not* give: that all of $P$ lies in one lattice
$\frac1M\mathbb Z[\omega]$ with bounded $M$ (item 3 has $m\le Cn^2$); for that see C2's triangle-connectivity criterion.
(4) "At most $k$ distances": as in the Phase 3 note, this coincides with Erdős–Fishburn's $g(k)$ when $g(k-1)<g(k)$.

## 10. Remaining lemmas, and where to look for errors

**Remaining for the CM case** (to turn [PROOF-DRAFT] into [PROVED]): (i) review of D6 §§3–7 (in progress) — §§3, 5, 6 here
inherit its structure; (ii) the fundamental lemma for prime ideals with the stated uniformity (§4.1), against a
reference; (iii) the bookkeeping of §4.3 (errors in residue classes), the same place D6 flags; (iv) review of E6 §2.3
(LG$_{\rm CM}$(c)) and of E6's NK$_\infty^{\rm gen}$; (v) Proposition F$_{\rm CM}$(ii)–(iv): the conditioning on the class and
the claim that all patterns at $M$ are asymptotically equally frequent.
**Where I would look first.** (1) Lemma 4.3: the claim that all resonant $\mathfrak c$ share one point $t$ uses
$2H/\varrho<$ the minimum of $(\bar{\mathfrak c}\bar{\mathfrak c}')^{-1}\mathfrak a^*$; check the exponents ($D^2=\mathsf y^{1/5}$, minimum $\ge c\,\mathsf y^{-1/(5g)}$,
$\varrho\asymp\mathsf y^{1/(2g)}$). (2) §3.5: the constants $b_-,m_+,N_+$ of the window for $g\ge2$, and the passage
$\theta\bar b\in\mathfrak M\Rightarrow\theta\in\mathfrak M$. (3) Lemma X$_{\rm CM}$(iii): Lemma R for the sublattices $\mathfrak e\mathfrak a$. (4) §6 Step 0 for
unbalanced $R$: I reduce to balanced $R$ by a unit *before* taking limits; the limit object lives on the unit polydisc.
(5) Lemma G is used for every $\nu$, typical or not; its proof is short and should be re-derived.
**Remaining for the conditional main theorem:** MS$^*$ for non-CM fields: (NC-A), (NC-F), Theorem E$_{\rm nc}$ in full,
(NC-C) (§8.5). Alternatively a proof that the field of a bounded box of a set with $D\le n/\sqrt L$ is CM (E6 §6(ii)(4):
one targeted reading of Price's `thm:box-degree`; not done here either).
**A fully proved weaker statement?** Not obtained. A cruder version of the argument with an explicit absolute
$\theta_0\ge0.51$ would still need Theorem E (the minor-arc bound cannot be replaced by a constant-factor loss, because the
loss is in the count of $\nu$, not in a multiplicative constant) — the only place where a constant can be traded is
Proposition N (using a cruder Kneser inequality), which is not where the difficulty lies.

## 11. Files (`../code/D/p7/`)

- `cm_fibres.py DISC X` — imaginary quadratic maximal order of discriminant DISC, all lattice points of norm $\le X$:
  (1) $\min r(\nu)/2^{\omega_{\rm split}(\nu)}$ (Lemma G); (2) the window identity (2.1) with principal window primes;
  (3) $E_1(\theta)$ and $|S_\nu|^2/r$ by $r$ at ten frequencies. Logs `cm_fibres_3_1e6.log`, `cm_fibres_23_1e6.log`,
  `cm_fibres_20_1e6.log` ($X=10^6$; a few seconds each). Note: in the $d=-3$ log the first "generic" frequency
  $(\sqrt2,\sqrt3)/2$ is fixed by complex conjugation modulo the dual lattice (its imaginary part is $\sqrt3/2$), hence the
  value 2; the second generic row is the unbiased one.
- `cm_quartic_fibres.py R1 R2` — $\mathbb Q(\zeta_{12})$, $\mathfrak a=O_K$, all lattice points with $|\sigma_jz|\le2R_j$ grouped by the relative
  norm in $\mathbb Z[\sqrt3]$; $E_1$ and $|S_\nu|^2/r$ at twelve frequencies testing the coordinatewise definition of the major
  arcs. Logs `cm_quartic_12_12.log` (balanced), `cm_quartic_24_6.log` (ratio 4:1); under one second each.
