# Investigator E, phase 6: periodic subsets of CM model sets (Theorems LG$_{\rm CM}$, P$_{\rm CM}$), what is provable uniformly in the density, and non-CM fields

Written 19 Dec 2026 (one sitting). Scripts and logs: `../code/E/` (list in §9; every number quoted is printed by one
of them). Tags: **[PROVED]** complete proof here, not yet seen by a reviewer; **[PROVED-GIVEN: X]** complete proof here
from the named theorems X, where (H), (D), (N) are Hecke, Delange, Hasse as stated in `C-phase4-cK-theorem.md` §2;
**[PROOF-DRAFT]**; **[COMPUTED]**; **[HEURISTIC]**; **[CONJECTURE]**; **[FAILED]**.
"C4" = `C-phase4-cK-theorem.md`, "D5" = `D-phase5-norm-kneser.md`, "C3" = `C-phase3-subsets.md`.

## 0. Summary

1. **Theorem LG$_{\rm CM}$ (§2) [PROVED-GIVEN: (H), (D), (N)].** For every CM field $K/F$ (all class groups, all unit
   indices; in particular every imaginary quadratic field), every fractional ideal $\mathfrak a$ and every modulus
   $\mathfrak m$: for all relative norms $\delta=N_{K/F}(z)$, $z\in\mathfrak a$, in a box, outside a set of relative size
   $O((\log x)^{-1/(4|\mathcal G_{\mathfrak m}|)})$, the set of residue classes mod $\mathfrak m\mathfrak a$ that contain an element
   of norm $\delta$ is exactly the product of the local sets $R_v(\delta)$, $v\mid\mathfrak m$; and the norms are
   equidistributed with respect to $\nu_{\mathfrak m}=\prod_{v\mid\mathfrak m}\nu_v$, $\nu_v$ = normalised Haar measure on the
   local norms $N(\mathfrak a_v)$. So $\#\{\delta\in B(X):\ \delta=N(z),\ z\in\mathfrak a,\ z\bmod\mathfrak m\mathfrak a\in B\}\sim\mu_{\mathfrak m}(B)\,A_{\mathfrak a}(X)$,
   $\mu_{\mathfrak m}(B)=\nu_{\mathfrak m}(N(\tilde B))$: **the statement of D5's Theorem LG holds verbatim.** The class
   group does not change the measure, provided norms of *elements* are compared with *local norms of elements*:
   ideal classes, genera and the unit group enter only through one finite group $\mathcal G_{\mathfrak m}$ (the class
   group of the norm-one torus of level $\mathfrak m$), which governs the *rate*. There is no global obstruction
   because the norm-one torus has weak approximation (Hilbert 90).
2. **Theorem P$_{\rm CM}$ (§3) [PROVED-GIVEN: (H), (D), (N)]: MS$(K,1)$ for periodic subsets of CM model sets.**
   $S=\{z\in\mathfrak a:\ \sigma(z)\in tW_{z\bmod\mathfrak m\mathfrak a}\}$ with torus-invariant windows (finite unions of polyannuli or of
   convex torus-invariant bodies; or one polydisc window of arbitrary shape, which covers genuine model sets: physical radius $\to\infty$, internal
   radii fixed): $D(S)\ge(1-o(1))\,c_K|S|/\sqrt{\log|S|}$, $\mathfrak m$ fixed. For a common window,
   $D(S)\sqrt{\log|S|}/|S|\to c_K\cdot\mu_{\mathfrak m}(A-A)/(|A|/|\mathfrak a/\mathfrak m\mathfrak a|)\ \ge c_K$ by the norm Kneser
   inequality NK of D5, which is exactly the inequality needed, for every CM field. Not uniform in $\mathfrak m$.
3. **Numerics (§4) [COMPUTED].** $\mathbb Q(\sqrt{-5})$ ($h=2$) and $\mathbb Q(\sqrt{-23})$ ($h=3$), moduli $2,\dots,8$, all norms to
   $10^7$ and $10^8$: $R(n)\subset\prod_pR_p(n)$ with **0 violations**; equality for 34% to 100% of the norms depending on
   $\mathcal G_m$, rising slowly, and for 92–100% of the norms with $\ge4$ split prime factors prime to $m d_K$; finite-size ratio
   $D(S)/D(\text{disc of the same size})\ge0.999$ in all 399 instances. $\mathbb Q(\zeta_{12})$ and $\mathbb Q(\zeta_5)$ model
   sets with residue conditions mod $2,3,5,11,13$ (all splitting types, including ramified): ratio $\ge0.999$ in all
   77 instances; the proportion of norms hit agrees with $\mu$ to 1% for $p=2,3$ and is below it, as (b) predicts,
   for $p=5,11,13$.
4. **Uniform in the density (§5): no constant independent of $\delta$ is proved, and I explain exactly where each
   method stops.** Proved: (i) **Theorem S$_{\rm CM}$** [PROVED-GIVEN]: for every CM field,
   $D(S)\ge(\theta_K(\delta)-o(1))\,c_K|S|/\sqrt{\log|S|}$ with $\theta_K(\delta)=c_1V_K(C_K/\delta)/(u_F2^{g+1}16^g)\asymp_K1/\sqrt{\log(1/\delta)}$
   (C3's draft §3.3, whose missing counting step is Theorem LG$_{\rm CM}$(c)); (ii) the fibre-weight inequality and
   the one-sided transversal, exact for the full disc; (iii) **Lemma E (large primes are harmless)**: for any set $S$
   of density $\delta$ and any primes of norm $\ge y$ with product $\le R^{2-\varepsilon}$, the proportion of pairs of $S$
   whose difference avoids all of them is $V\,(1\pm(\delta^{-1}-1)/(y-1))$, whatever sides are chosen. The one-sided
   sieve then gives only $D(S)\gg\delta|S|/\sqrt{\log(1/\delta)\log|S|}$ [HEURISTIC, not completed]: *worse* than
   Theorem S, and I show why (pair counts lose $\delta$; the density of $S-S$ alone gives only $(\log)^{-\log 2}$;
   fixed sides fail). For MS4: $\theta_K(\delta)c_K<0.78$ for every $\delta\le1$ in every quartic field, so nothing
   here reaches MS4 for general sets; MS4 is proved for periodic sets only.
5. **Non-CM fields (§6).** The norm Kneser inequality extends to Lorentzian and complex places with constants $1/2$
   and $1/\pi$ per place [PROVED]; Theorem LG extends in its statement (the proof of (a) is easier, of (c) the same);
   Theorem P does not: representing a norm *inside the window* needs equidistribution of orbits of the relative
   unit group. Non-CM fields are not excluded by anything in the campaign.

---

## 1. Setting

$K$ a CM field of degree $2g$, $F=K\cap\mathbb R$, $N=N_{K/F}$, $\sigma_1,\dots,\sigma_g$, $U=O_F^\times$, $\mathrm{Ram}$, $r$, $\chi$,
$\eta_v$, $S$ (ideals of $F$ with even valuation at inert primes), $B(X)$, $H$, $\ell$, $\Lambda$, $\mathsf T$, narrow classes:
all as in C4. $\mathfrak a$ a fractional ideal of $O_K$, $\mathfrak n_0=N\mathfrak a$, and for $\delta\in\mathfrak n_0$:
$\mathfrak m_\delta=\delta\mathfrak n_0^{-1}$ (integral). $A_{\mathfrak a}(X)=\#(N(\mathfrak a)\cap B(X))\sim\beta_Kx/(\sqrt{d_F}N\mathfrak a\sqrt{\log x})$
(C4 Theorem A). $g=1$, $F=\mathbb Q$ is the imaginary quadratic case.

**Modulus.** $\mathfrak m$ a nonzero integral ideal of $O_F$, $V$ the set of primes of $F$ dividing it,
$k_v=v(\mathfrak m)$. $Q_{\mathfrak m}:=\mathfrak a/\mathfrak m\mathfrak a$, $|Q_{\mathfrak m}|=(N_{F/\mathbb Q}\mathfrak m)^2$. (A set periodic modulo an
ideal of $O_K$ or modulo a sublattice of finite index is periodic modulo some $\mathfrak m\mathfrak a$.) For $v\in V$:
$O_{K,v}=O_K\otimes O_{F,v}$ (split: $O_{F,v}^2$; or the integers of a quadratic extension of $F_v$),
$\mathfrak a_v=\mathfrak a\otimes O_{F,v}=\alpha_vO_{K,v}$, $\mathfrak n_{0,v}=N(\alpha_v)O_{F,v}$, and $Q_{\mathfrak m}=\prod_{v\in V}\mathfrak a_v/\mathfrak m\mathfrak a_v$.

**Local data.** $\nu_v$ := Haar measure of $\mathfrak n_{0,v}$ restricted to $N(\mathfrak a_v)$, normalised;
$\nu_{\mathfrak m}=\bigotimes_{v\in V}\nu_v$ on $\hat{\mathfrak n}_{\mathfrak m}:=\prod_{v\in V}\mathfrak n_{0,v}$. ($N(\mathfrak a_v)$ is: everything for $v$
split; $\{v(\delta)-v(\mathfrak n_0)\ \text{even}\}$ for $v$ inert; $\{\delta\in\mathfrak n_{0,v}:\eta_v(\delta)=1\}\cup\{0\}$ for $v$
ramified; Haar measure $1$, $q/(q+1)$, $1/2$ of $\mathfrak n_{0,v}$; D5 Lemma 1.1 after scaling by $\alpha_v$.) For
$\delta\in F_v$: $R_v(\delta)=\{a\in\mathfrak a_v/\mathfrak m\mathfrak a_v:\ \delta\in N(a+\mathfrak m\mathfrak a_v)\}$. For $B\subset Q_{\mathfrak m}$:
$$\Omega_B:=\bigcup_{b\in B}\ \prod_{v\in V}N(b_v+\mathfrak m\mathfrak a_v)\subset\hat{\mathfrak n}_{\mathfrak m},\qquad \mu_{\mathfrak m}(B):=\nu_{\mathfrak m}(\Omega_B).$$
**Global data.** For $\delta\in F$: $R(\delta):=\{z\bmod\mathfrak m\mathfrak a:\ z\in\mathfrak a,\ N(z)=\delta\}\subset Q_{\mathfrak m}$.

**The group $\mathcal G_{\mathfrak m}$.** Let $\mathcal J^{(\mathfrak m)}$ be the group of fractional ideals $\mathfrak J$ of $K$, prime to
$\mathfrak m$, with $N\mathfrak J=(1)$; it is free on the $\bar{\mathfrak P}/\mathfrak P$, one for each prime $\mathfrak p=\mathfrak P\bar{\mathfrak P}\nmid\mathfrak m$ of
$F$ split in $K$. For $u\in K^\times$ let $\mathfrak j(u)\in\mathcal J^{(\mathfrak m)}$ be the prime-to-$\mathfrak m$ part of the ideal
$(\bar u/u)$, and
$$\mathcal P_1^{(\mathfrak m)}:=\{\mathfrak j(u):\ u\in K^\times,\ \bar u/u\in1+\mathfrak mO_{K,v}\ \text{for all }v\in V\},\qquad
\mathcal G_{\mathfrak m}:=\mathcal J^{(\mathfrak m)}/\mathcal P_1^{(\mathfrak m)} .$$
The map $\mathfrak c\mapsto\bar{\mathfrak c}/\mathfrak c$ sends the ideals prime to $\mathfrak m$ onto $\mathcal J^{(\mathfrak m)}$ and the ray
$\{(u):u\equiv1\bmod^\times\mathfrak mO_K\}$ into $\mathcal P_1^{(\mathfrak m)}$, so it induces a surjection
$\phi_{\mathfrak m}:\mathrm{Cl}_{\mathfrak m}(K)\to\mathcal G_{\mathfrak m}$ from the ray class group: $\mathcal G_{\mathfrak m}$ is finite.
($\mathcal G_{(1)}$ is the group $G$ of C4 §3.5.) For a split $\mathfrak p\nmid\mathfrak m$ put
$\Gamma(\mathfrak p)=\{\gamma_{\mathfrak p},\gamma_{\mathfrak p}^{-1}\}$, $\gamma_{\mathfrak p}$ the class of $\bar{\mathfrak P}/\mathfrak P$; for
$\gamma\in\mathcal G_{\mathfrak m}$ let $\omega_\gamma(\mathfrak n)$ be the number of distinct split $\mathfrak p\nmid\mathfrak m$, $\mathfrak p\mid\mathfrak n$, with
$\gamma\in\Gamma(\mathfrak p)$. Call $\delta\in\mathfrak n_0$ **$\mathfrak m$-typical** if $\omega_\gamma(\mathfrak m_\delta)\ge2|\mathcal G_{\mathfrak m}|$
for every $\gamma\ne1$.

## 2. Theorem LG$_{\rm CM}$

**Theorem LG$_{\rm CM}$.** Let $K$, $\mathfrak a$, $\mathfrak m$ be as in §1.
(a) [PROVED] For every $\delta\in F^\times$: $R(\delta)\subset\prod_{v\in V}R_v(\delta)$. If
$\delta\in\mathfrak n_0\cap N(K^\times)$ is $\mathfrak m$-typical, then $R(\delta)=\prod_{v\in V}R_v(\delta)$ (and this set is not empty).
(b) [PROVED-GIVEN: (H) for ray class characters of $K$, (D)] The number of $\delta\in\mathfrak n_0\cap N(K^\times)\cap B(X)$ that
are not $\mathfrak m$-typical is $O_{K,\mathfrak a,\mathfrak m}\big(x(\log x)^{-1/2-\kappa/2}\big)$, $\kappa=1/(2|\mathcal G_{\mathfrak m}|)$,
uniformly in the shape of $X$ ($x=\prod X_j$).
(c) [PROVED-GIVEN: (H), (D), (N)] Let $\Omega\subset\hat{\mathfrak n}_{\mathfrak m}$ be compact with
$\nu_{\mathfrak m}(\partial\Omega)=0$. Then, uniformly in the shape of $X$, as $x\to\infty$:
$$\#\{\delta\in N(\mathfrak a)\cap B(X):\ \delta\in\Omega\}=(\nu_{\mathfrak m}(\Omega)+o(1))\,A_{\mathfrak a}(X).$$
(d) Hence for every $B\subset Q_{\mathfrak m}$, uniformly in the shape of $X$:
$$\#\{\delta\in B(X):\ R(\delta)\cap B\ne\emptyset\}=(\mu_{\mathfrak m}(B)+o(1))\,A_{\mathfrak a}(X)
=(\mu_{\mathfrak m}(B)+o(1))\,\frac{\beta_K\,x}{\sqrt{d_F}\,N\mathfrak a\,\sqrt{\log x}} .$$
The same holds with $B(X)$ replaced by $\lambda^2E$, $E\subset\mathbb R^g_{>0}$ bounded and Jordan measurable,
$\lambda\to\infty$ (main term $\mu_{\mathfrak m}(B)\beta_K\lambda^{2g}\mathrm{vol}(E)/(\sqrt{d_F}N\mathfrak a\sqrt{2g\log\lambda})$).

### 2.1 Proof of (a)

"$\subset$": if $z\in\mathfrak a$, $N(z)=\delta$, then $\delta\in N(z+\mathfrak m\mathfrak a_v)$ for each $v$.

Let $\delta=N(w)$, $w\in K^\times$, $\delta\in\mathfrak n_0$ typical, and let $(a_v)_v\in\prod_vR_v(\delta)$: there are
$x_v\in a_v+\mathfrak m\mathfrak a_v\subset\mathfrak a_v$ with $N(x_v)=\delta$. (Each $R_v(\delta)$ is nonempty: $\delta\in N(K_v^\times)$ and
$v(\delta)\ge v(\mathfrak n_0)$ give $\delta\in N(\mathfrak a_v)$.) Then $t_v:=x_v/w\in K_v^1$ (elements of relative norm $1$ of
$K_v=K\otimes F_v$). *Hilbert 90 for the étale algebra $K_v$*: $t_v=\bar u_v/u_v$ with $u_v\in K_v^\times$ (a field:
Hilbert's Theorem 90; split, $t_v=(t,t^{-1})$: $u_v=(1,t)$). The set of $u\in K_v^\times$ with
$\bar u/u\in t_v(1+\mathfrak mO_{K,v})$ is open; by weak approximation there is $u^0\in K^\times$ in all of them
($v\in V$). The other elements with this property are $u=u^0y$, $\bar y/y\in1+\mathfrak mO_{K,v}$ ($v\in V$), and
$\mathfrak j(u)$ runs through the coset $\mathfrak j(u^0)\mathcal P_1^{(\mathfrak m)}$.

Put $s=\bar u/u\in K^1$ and $z=ws$; $N(z)=\delta$. At $v\in V$: $z\in x_v(1+\mathfrak mO_{K,v})\subset x_v+\mathfrak m\mathfrak a_v$, so
$z\in\mathfrak a_v$ and $z\equiv a_v$. At primes of $K$ not above $V$: let $\mathfrak B=(w)\mathfrak a^{-1}$, so
$N\mathfrak B=\mathfrak m_\delta$ is integral; its exponents are $\ge0$ at inert and ramified primes, and
$(\alpha_{\mathfrak p},\beta_{\mathfrak p})$ with $\alpha_{\mathfrak p}+\beta_{\mathfrak p}=v_{\mathfrak p}(\mathfrak m_\delta)\ge0$ at a split
$\mathfrak p=\mathfrak P\bar{\mathfrak P}$. The ideal $(s)$ is trivial at inert and ramified primes ($\bar{\mathfrak P}=\mathfrak P$) and
equals $(\bar{\mathfrak P}/\mathfrak P)^{e_{\mathfrak p}}$ at split ones, where $\mathfrak j(u)=\prod(\bar{\mathfrak P}/\mathfrak P)^{e_{\mathfrak p}}$. So
$(z)\mathfrak a^{-1}=\mathfrak B\cdot(s)$ is integral outside $V$ iff $-\beta_{\mathfrak p}\le e_{\mathfrak p}\le\alpha_{\mathfrak p}$ for all
split $\mathfrak p\nmid\mathfrak m$. Hence: **$(a_v)_v\in R(\delta)$ as soon as the coset $\mathfrak j(u^0)\mathcal P_1^{(\mathfrak m)}$ meets
the box $\{\prod(\bar{\mathfrak P}/\mathfrak P)^{e_{\mathfrak p}}:-\beta_{\mathfrak p}\le e_{\mathfrak p}\le\alpha_{\mathfrak p}\}$.** The image of the
box in $\mathcal G_{\mathfrak m}$ is $g_1\cdot\{\prod_{\mathfrak p}\gamma_{\mathfrak p}^{\,j_{\mathfrak p}}:0\le j_{\mathfrak p}\le v_{\mathfrak p}(\mathfrak m_\delta)\}$
($g_1$ the class for $e=-\beta$). Let $h\in\mathcal G_{\mathfrak m}$, $h\ne1$. Among the $\ge2|\mathcal G_{\mathfrak m}|$ split primes
$\mathfrak p\mid\mathfrak m_\delta$ with $h\in\Gamma(\mathfrak p)$ at least $|\mathcal G_{\mathfrak m}|$ have the same
$\gamma_{\mathfrak p}=\gamma'\in\{h,h^{-1}\}$; $j_{\mathfrak p}\in\{0,1\}$ on them gives all $\gamma'^k$, $0\le k\le|\mathcal G_{\mathfrak m}|$,
among them $h$. So the image of the box is all of $\mathcal G_{\mathfrak m}$, the coset meets the box, and
$(a_v)_v\in R(\delta)$. $\square$

*Remarks.* (1) For $\mathfrak m=(1)$ this is C4 Lemma 3.7. (2) Nothing is assumed about class numbers, units, or
ramification in $\mathfrak m$: the ramified primes not dividing $\mathfrak m$ need no joint treatment (D5 §8 expected a
"measure restricted to a genus"; the genus conditions are exactly the conditions $\delta\in N(\mathfrak a_v)$,
$v\in\mathrm{Ram}$, which hold for every norm of an element, and at $v\in\mathrm{Ram}\cap V$ they are built into $\nu_v$).
(3) The answer to "does the principal-class condition interact with the residue condition?": yes, through
$\mathcal G_{\mathfrak m}$, a quotient of the ray class group $\mathrm{Cl}_{\mathfrak m}(K)$ by (at least) its
conjugation-invariant classes; it changes which $\delta$ are typical and the rate, not the limit.

### 2.2 Proof of (b)

By C4 (3.3) such $\delta$ have $\mathfrak m_\delta\in S\cap\mathcal C$ and $\omega_\gamma(\mathfrak m_\delta)<2|\mathcal G_{\mathfrak m}|$ for some
$\gamma\ne1$. C4 Lemma 3.8 holds with $G$ replaced by $\mathcal G_{\mathfrak m}$ and $\phi$ by $\phi_{\mathfrak m}$: the primes
$\mathfrak P$ of $K$ prime to $\mathfrak m$ with $\phi_{\mathfrak m}([\mathfrak P])\in\{\gamma^{\pm1}\}$ are a union of
$|\{\gamma,\gamma^{-1}\}|\cdot|\ker\phi_{\mathfrak m}|$ ray classes, so
$\sum_{\mathfrak p\in\mathcal Q_\gamma}N\mathfrak p^{-s}=\kappa_\gamma\log\frac1{s-1}+$(holomorphic near $\mathrm{Re}\,s\ge1$),
$\kappa_\gamma=|\{\gamma,\gamma^{-1}\}|/(2|\mathcal G_{\mathfrak m}|)$, by (H) for the characters of $\mathrm{Cl}_{\mathfrak m}(K)$; the rest
of the proof (the factor $P_z(s)$, Delange with $\omega=\frac12-\frac12\kappa_\gamma$) is unchanged. C4 Lemma 3.5 passes
from ideals ordered by norm to elements in a box, uniformly in the shape. $\square$

### 2.3 Proof of (c)

Fix uniformisers $\varpi_v$ ($v\in V$), integers $k'_v\ge1$ with $k'_v\ge f_v$ (the conductor exponent of
$\eta_v$) for $v\in\mathrm{Ram}\cap V$, and $G':=\prod_{v\in V}O_{F,v}^\times/(1+\mathfrak p_v^{k'_v})$. For $e=(e_v)\in\mathbb Z_{\ge0}^V$
and $c\in G'$ the **cell** is
$$C(e,c)=\{\delta\in\hat{\mathfrak n}_{\mathfrak m}:\ v(\delta)=e_v+v(\mathfrak n_0),\ \delta\varpi_v^{-v(\delta)}\in c_v(1+\mathfrak p_v^{k'_v})\ \ (v\in V)\}.$$

**Lemma 2.1 [PROVED].** $\nu_{\mathfrak m}(C(e,c))=d_e\cdot\dfrac{2^{|\mathrm{Ram}\cap V|}}{|G'|}\cdot\mathbf 1[\eta_v(\delta)=1\ \forall v\in\mathrm{Ram}\cap V]$,
where $d_e=\prod_{v\in V}d_v(e_v)$, $d_v(e)=q_v^{-e}(1-q_v^{-1})$ for $v$ split or ramified, $q_v^{-e}(1-q_v^{-2})$ for $v$ inert
and $e$ even, $0$ for $v$ inert and $e$ odd ($q_v=N\mathfrak p_v$; the condition on $\eta_v(\delta)$ depends only on the
cell).
*Proof.* One prime at a time. Haar measure of the cell in $\mathfrak n_{0,v}$: $q^{-e}(1-q^{-1})/|G'_v|$. Split:
$\nu_v$ = Haar. Inert: $N(\mathfrak a_v)$ = even $e$, Haar measure $q/(q+1)$:
$q^{-e}(1-q^{-1})(1+q^{-1})$. Ramified: the cell is inside $N(\mathfrak a_v)$ or disjoint from it according to $\eta_v$
($k'_v\ge f_v$), and $N(\mathfrak a_v)$ has Haar measure $\frac12$. $\square$

**Lemma 2.2 (local characters are Grössencharacters up to the angle; extends C4 Lemma 3.2) [PROVED].** Let $V'$ be
a finite set of primes of $F$ and $\rho=\prod_{v\in V'}\rho_v$, $\rho_v$ a character of finite order of $F_v^\times$.
There are a linear form $\mu_\rho$ on $H$ and a character $\xi_\rho$ of $I_F$ with
$\rho(\delta)=e(\mu_\rho(\ell(\delta)))\,\xi_\rho((\delta))$ for all totally positive $\delta\in F^\times$, and for all
$\psi$, $m$ as in C4 §3.1 the restriction of $\xi_\rho\psi\lambda_m$ to the ideals prime to $V'$ is a Grössencharacter
whose finite part is $\rho|_{\prod O_v^\times}$. It is of the form $N^{it}$ only if every $\rho_v$ is trivial on
$O_{F,v}^\times$.
*Proof.* As C4 Lemma 3.2: $\rho|_{U^+}$ is a unitary character of the free group $U^+\cong\Lambda$, hence
$e(\mu_\rho\circ\ell)$; $(\delta)\mapsto\rho(\delta)e(-\mu_\rho(\ell(\delta)))$ is a character of $P^+$; extend it to
$I_F$. On totally positive $a$ prime to $V'$, $\xi_\rho\psi\lambda_m((a))=\rho(a)\,e((m-\mu_\rho)(\ell(a)))$ and $\rho(a)$
depends on $a$ modulo the conductors. If it is $N^{it}$: evaluate on totally positive $a\equiv1$ modulo the
conductors (dense in the positive orthant modulo scalars): the infinite part is $N^{it}$, so $\rho(a)=1$ for all
totally positive $a$ prime to $V'$, which map onto $\prod_{v\in V'}O_v^\times/(1+\mathfrak p_v^{f(\rho_v)})$. $\square$

**Proposition 2.3 (one cell, fixed direction) [PROVED-GIVEN: (H), (D), (N)].** Fix $e$, $c$ and $a\in H$. As
$x\to\infty$ along $X=X(x,a)$:
$$\#\{\delta\in\mathfrak n_0\cap N(K^\times)\cap B(X):\ \delta\in C(e,c)\}=\big(\nu_{\mathfrak m}(C(e,c))+o(1)\big)\,A'_{\mathfrak a}(X).$$
*Proof.* Extend each character $\rho_v$ of $O_v^\times/(1+\mathfrak p_v^{k'_v})$ to $F_v^\times$ by $\rho_v(\varpi_v)=1$; then for
totally positive $\delta$ with the valuations of the cell,
$\mathbf 1[\delta\in C(e,c)]=|G'|^{-1}\sum_\rho\bar\rho(c)\rho(\delta)$. With C4 (3.3) the count is
$$\frac{2^{-r}}{|G'|}\sum_\rho\bar\rho(c)\sum_{T\subset\mathrm{Ram}}\Sigma_{\rho,T},\qquad
\Sigma_{\rho,T}=\sum_{\delta\in\mathfrak n_0\cap B(X),\ \delta\gg0,\ \mathfrak m_\delta\in S,\ v(\mathfrak m_\delta)=e_v}(\rho\eta_T)(\delta).$$
Apply Lemma 2.2 to $\rho\eta_T$ (a character of $\prod_{v\in V\cup T}F_v^\times$) and group the $\delta$ by the ideal
$\mathfrak m_\delta$ exactly as in C4 Prop. 3.6:
$\Sigma_{\rho,T}=\xi(\mathfrak n_0)\sum_{\mathfrak n\in S\cap\mathcal C,\ v(\mathfrak n)=e_v,\ N\mathfrak n\le y}\xi(\mathfrak n)\,G_\mu(\theta(\mathfrak n),N\mathfrak n/y)$
with $\xi=\xi_{\rho\eta_T}$, $\mu=\mu_{\rho\eta_T}$, $G_\mu$ the function $G_T$ of C4 with $\mu_T$ replaced by $\mu$. The
Weyl sums are governed by
$$\sum_{\mathfrak n\in S,\ v(\mathfrak n)=e_v}\upsilon(\mathfrak n)N\mathfrak n^{-s}=\prod_{v\in V}\upsilon(\mathfrak p_v)^{e_v}q_v^{-e_vs}\,\epsilon_v\cdot\mathcal D^{(V)}_\upsilon(s),
\qquad\upsilon=\xi\psi\lambda_m,$$
($\epsilon_v=0$ if $v$ is inert and $e_v$ odd, else $1$), where $\mathcal D^{(V)}_\upsilon$ is the Euler product of
$\mathcal D_\upsilon$ (C4 §3.3) without the factors at $V$, and
$(\mathcal D^{(V)}_\upsilon)^2=L(s,\upsilon|_{I^{V\cup T}})\,L(s,\upsilon\chi|_{I^{V\cup\mathrm{Ram}}})\cdot\mathcal H(s)$ with $\mathcal H$
holomorphic and zero-free on $\mathrm{Re}\,s>\frac12$ (the bookkeeping of C4 Lemma 3.3, with the primes of $V$ removed
from all three products). By Lemma 2.2 the first $L$-function has a pole on $\mathrm{Re}\,s=1$ only if $\rho\eta_T$ is
trivial on all local units, i.e. $T\subset V$ and $\rho_v|_{O_v^\times}=\eta_v|_{O_v^\times}$ for $v\in T$, $\rho_v|_{O_v^\times}=1$
for $v\in V\setminus T$ ($\eta_v$ is nontrivial on units for $v\in\mathrm{Ram}$); the second (finite part
$\rho\eta_T\eta_{\mathrm{Ram}}=\rho\eta_{\mathrm{Ram}\setminus T}$ on units) only if the same holds with $\mathrm{Ram}\setminus T$ in
place of $T$. In all other cases the argument of C4 Lemma 3.3(b), Lemma 3.4, Lemma 3.5 gives
$\Sigma_{\rho,T}=o(y/\sqrt{\log y})$.

*Main terms.* They occur only for $\rho=\rho_{T'}:=$ the extension of $\eta_{T'}|_{\rm units}$, $T'\subset\mathrm{Ram}\cap V$,
and $T\in\{T',\mathrm{Ram}\setminus T'\}$. For $T=T'$: $\rho_{T'}\eta_{T'}$ is unramified, so on the $\delta$ of the sum it is
the constant $\kappa(e,T')=\prod_{v\in T'}\eta_v(\varpi_v)^{e_v+v(\mathfrak n_0)}$, and
$\Sigma_{\rho_{T'},T'}=\kappa(e,T')\,Y_e(X)$, $Y_e(X):=\#\{\delta\in\mathfrak n_0\cap B(X),\ \delta\gg0,\ \mathfrak m_\delta\in S,\ v(\mathfrak m_\delta)=e_v\}$.
For $T=\mathrm{Ram}\setminus T'$ ($r\ge1$): $\eta_T(\delta)=\eta_{T'}(\delta)$ whenever $\mathfrak m_\delta\in S$ (C4 (3.3):
$\eta_{\mathrm{Ram}}(\delta)=1$), the same sum. By the display above with $\upsilon=\psi\lambda_m$, Delange's constant for the
ideals of $S$ with $v(\mathfrak n)=e_v$ is that of $S$ times
$\prod_vq_v^{-e_v}\epsilon_v\cdot(\text{Euler factor of }\mathcal D_1\text{ at }v,\ s=1)^{-1}=d_e$, so by C4 Lemmas 3.4, 3.5:
$Y_e(X)=(d_e+o(1))\,Y(X)$, $Y(X)$ the count without the valuation condition, and $A'_{\mathfrak a}(X)=2^{1-r}Y(X)(1+o(1))$ for
$r\ge1$, $=Y(X)$ for $r=0$ (C4 Prop. 3.6). Summing ($r\ge1$; for $r=0$ only $\rho=1$, $T=\emptyset$ occurs):
$$\frac{2^{-r}}{|G'|}\sum_{T'\subset\mathrm{Ram}\cap V}\overline{\eta_{T'}(c)}\cdot2\kappa(e,T')\,d_eY(X)
=\frac{d_e}{|G'|}\Big(\sum_{T'\subset\mathrm{Ram}\cap V}\eta_{T'}(\delta)\Big)A'_{\mathfrak a}(X)
=\frac{d_e\,2^{|\mathrm{Ram}\cap V|}}{|G'|}\mathbf 1[\eta_v(\delta)=1\ \forall v\in\mathrm{Ram}\cap V]\;A'_{\mathfrak a}(X),$$
($\eta_{T'}(c)\kappa(e,T')=\eta_{T'}(\delta)$ for $\delta$ in the cell), which is $\nu_{\mathfrak m}(C(e,c))A'_{\mathfrak a}(X)$ by
Lemma 2.1. $\square$

**Proof of (c).** *Tails.* For $v\in V$ and $L\ge1$ the ideals $\mathfrak n\in S$ with $\mathfrak p_v^L\mid\mathfrak n$ are
$\mathfrak p_v^{2\lfloor L/2\rfloor}\mathfrak n'$, $\mathfrak n'\in S$, so their number up to $y$ is
$\le C_0q_v^{-(L-1)/2}y/\sqrt{\log(2+y)}$ (use C4 Lemma 3.3(a) at $y/q_v^{L-1}$ if this is $\ge\sqrt y$, and the trivial
bound $y/q_v^{L-1}\le y^{3/4}q_v^{-(L-1)/2}$ otherwise). By C4 Lemma 3.5 the number of
$\delta\in\mathfrak n_0\cap N(K^\times)\cap B(X)$ with $v(\mathfrak m_\delta)\ge L$ for some $v\in V$ is
$\le C_1\sum_vq_v^{-(L-1)/2}\,x/\sqrt{\log x}$ for large $x$; and $\nu_{\mathfrak m}$ of that set is $\le\sum_vq_v^{-L+1}$.
*Fixed direction.* Given $\epsilon>0$ there are $L$ and finite unions of cells $\Omega^-\subset\Omega\subset\Omega^+\cup\{v(\cdot)\ge v(\mathfrak n_0)+L\text{ for some }v\}$
with $\nu_{\mathfrak m}(\Omega^+\setminus\Omega^-)<\epsilon$ (compactness and $\nu_{\mathfrak m}(\partial\Omega)=0$; cells with all
$e_v<L$ and $k'$ large form a basis of the topology off the tail). Proposition 2.3, the tail bound, and
$A_{\mathfrak a}=A'_{\mathfrak a}(1+o(1))$ (C4 Theorem A) give (c) along $X(x,a)$.
*Uniformity in the shape.* As C4, proof of Theorem A (ii), with $U$ replaced by the subgroup of finite index
$\{\varepsilon\in U:\varepsilon^2\in1+\mathfrak p_v^{k'_v}\ \forall v\}$ (multiplication by $\varepsilon^2=N(\varepsilon)$ preserves $N(\mathfrak a)$,
the cells, and maps $B(X)$ to $B(\varepsilon^2X)$) and monotonicity in $X$ for finite unions of cells. $\square$

**Proof of (d).** $\Omega_B$ is compact; off the closed null set $\{\delta:\delta_v=0\text{ for some }v\}$ it is open (the
norm $\mathfrak a_v\to\mathfrak n_{0,v}$ is a submersion at $x\ne0$), so $\nu_{\mathfrak m}(\partial\Omega_B)=0$. For typical
$\delta\in N(\mathfrak a)$: $R(\delta)\cap B\ne\emptyset\iff\delta\in\Omega_B$ by (a); the others are negligible by (b); apply (c).
For $\lambda^2E$: approximate $E$ from inside and outside by finite unions of differences of boxes $B(\cdot)$ and use
inclusion–exclusion as in C4 Theorem B(b). $\square$

### 2.4 The inequality NK for $\mathfrak a$ and $\mathfrak m$

**Corollary 2.4 [PROVED; D5 Theorem NK].** For every nonempty $A\subset Q_{\mathfrak m}$:
$\mu_{\mathfrak m}(A-A)\ge|A|/|Q_{\mathfrak m}|$. [PROOF-DRAFT, D5 Theorem NK=] Equality iff $A$ is a coset of
$\mathfrak b/\mathfrak m\mathfrak a$ for an $O_K$-submodule $\mathfrak m\mathfrak a\subset\mathfrak b\subset\mathfrak a$.
*Proof.* $x\mapsto x/\alpha_v$ maps $\mathfrak a_v$ onto $O_{K,v}$ and $N(x)=N(\alpha_v)N(x/\alpha_v)$; multiplication by $N(\alpha_v)$
maps $O_{F,v}$ onto $\mathfrak n_{0,v}$, Haar to Haar, $N(O_{K,v})$ onto $N(\mathfrak a_v)$. So
$(\prod_v\mathfrak a_v,N,\nu_{\mathfrak m})$ is isomorphic to a product of local factors in the sense of D5 §3 (which allows
arbitrary quadratic étale algebras over nonarchimedean local fields, wild ramification included: uniform fibres
need only that $N:O_w^\times\to N(O_w^\times)$ is a surjective homomorphism of compact groups and
$[O_v^\times:N(O_w^\times)]=2$). The preimage $\tilde A$ has Haar measure $|A|/|Q_{\mathfrak m}|$ and
$N(\tilde A-\tilde A)=\Omega_{A-A}$. $\square$

So **NK is exactly the inequality needed, for every CM field and every class group**. What changes for $h>1$ is
only finite-size behaviour (§4): the exceptional sets of (b) and of C4 Theorem A are biased in residue classes.

## 3. Theorem P$_{\rm CM}$: MS$(K,1)$ for periodic subsets of CM model sets

A set $W\subset\mathbb C^g$ is *torus-invariant* if it is invariant under $(w_j)\mapsto(e^{i\theta_j}w_j)$; then
$w\in W\iff\mathrm{Sq}(w):=(|w_j|^2)_j\in\mathrm{Sq}(W)$, and $\mathrm{vol}_{2g}(W)=\pi^g\mathrm{vol}_g(\mathrm{Sq}\,W)$.

**Theorem P$_{\rm CM}$ [PROVED-GIVEN: (H), (D), (N)].** Let $K$ be a CM field of degree $2g$, $\mathfrak a$ a fractional
ideal, $\mathfrak m$ a nonzero ideal of $O_F$, $Q=\mathfrak a/\mathfrak m\mathfrak a$.
(a) *(model sets, one polydisc window of any shape)* Let $\emptyset\ne A\subset Q$ and, for $R\in\mathbb R^g_{>0}$,
$S_R=\{z\in\mathfrak a:\ |\sigma_jz|\le R_j\ (1\le j\le g),\ z\bmod\mathfrak m\mathfrak a\in A\}$. Then, as $\prod_jR_j\to\infty$,
uniformly in the shape of $R$,
$$D(S_R)=\Big(\frac{\mu_{\mathfrak m}(A-A)}{|A|/|Q|}+o(1)\Big)\,c_K\,\frac{|S_R|}{\sqrt{\log|S_R|}}\ \ge\ (1-o(1))\,c_K\,\frac{|S_R|}{\sqrt{\log|S_R|}} .$$
(b) *(class-dependent windows)* For each $a\in Q$ let $W_a\subset\mathbb C^g$ be empty or a finite union of
polyannuli $\prod_j\{\varrho_j\le|w_j|\le\varrho'_j\}$ ($0\le\varrho_j<\varrho'_j$) or of compact convex torus-invariant sets with
nonempty interior (what is used: $W_a$ is bounded, torus-invariant, and
$\mathrm{Leb}\,\mathrm{Sq}(W_a^{-\epsilon}-W_{a'}^{-\epsilon})\to\mathrm{Leb}\,\mathrm{Sq}(W_a-W_{a'})$ as $\epsilon\to0$, with Jordan measurable
$\mathrm{Sq}(W_a-W_{a'})$), not all empty, and $S_t=\{z\in\mathfrak a:\ \sigma(z)\in tW_{z\bmod\mathfrak m\mathfrak a}\}$. Then, as $t\to\infty$,
$$|S_t|\sim\frac{2^gt^{2g}}{\sqrt{|d_K|}\,N\mathfrak a}\sum_{a\in Q}\frac{\mathrm{vol}(W_a)}{|Q|},\qquad
D(S_t)=(\Theta+o(1))\,\frac{\beta_K\,t^{2g}}{\sqrt{d_F}\,N\mathfrak a\,\sqrt{2g\log t}},$$
$$\Theta=(\mathrm{Leb}_g\times\nu_{\mathfrak m})\Big(\bigcup_{a,a'\in Q}\mathrm{Sq}(W_a-W_{a'})\times\Omega_{\{a-a'\}}\Big)\ \ge\ \Big(\frac4\pi\Big)^g\sum_a\frac{\mathrm{vol}(W_a)}{|Q|},$$
and therefore $D(S_t)\ge(1-o(1))\,c_K|S_t|/\sqrt{\log|S_t|}$.
(c) In (a) the limit ratio is $1$ iff $A$ is a coset of $\mathfrak b/\mathfrak m\mathfrak a$, $\mathfrak b$ an ideal [PROOF-DRAFT:
D5 NK=].
The $o(1)$ depends on $K,\mathfrak a,\mathfrak m$ (and the windows); it contains $(\log)^{-1/(4|\mathcal G_{\mathfrak m}|)}$ and the
unspecified Delange rates. **The theorem is not uniform in $\mathfrak m$.**

*Proof.* (b) Let $c_0$ be such that every ball of radius $c_0$ in $\mathbb C^g$ contains a point of every coset
$a+\mathfrak m\mathfrak a$. $W_a-W_{a'}$ is torus-invariant.
*Upper bound.* If $d=z-z'$, $z,z'\in S_t$ of classes $a,a'$, then $\mathrm{Sq}(\sigma d)\in t^2\,\mathrm{Sq}(W_a-W_{a'})$ and
$a-a'\in R(N(d))$. So $D(S_t)\le\#\{\delta:\exists a,a':\ \delta\in t^2\mathrm{Sq}(W_a-W_{a'}),\ a-a'\in R(\delta)\}$.
*Lower bound.* For $\epsilon>0$ let $W_a^{-\epsilon}=\{w:\ \text{the ball of radius }\epsilon\text{ around }w\text{ is in }W_a\}$
(torus-invariant). Let $\delta=N(d)$, $d\in\mathfrak a$, $d\equiv a-a'$, with $\mathrm{Sq}(\sigma d)\in t^2\mathrm{Sq}(W_a^{-\epsilon}-W_{a'}^{-\epsilon})$.
By torus-invariance $\sigma(d)=t(w-w')$ with $w\in W_a^{-\epsilon}$, $w'\in W_{a'}^{-\epsilon}$. Choose $z\in a+\mathfrak m\mathfrak a$
with $|\sigma(z)-tw|\le c_0$; then $z'=z-d\equiv a'$ and $|\sigma(z')-tw'|\le c_0$; for $t\epsilon>c_0$ both are in $S_t$. So
$\delta$ is a squared distance of $S_t$.
*Counting.* Cut $\mathbb R^g_{\ge0}$ into finitely many Jordan measurable pieces $E_i$ on each of which the set
$B_i=\{a-a':\ E_i\subset\mathrm{Sq}(W_a-W_{a'})\}$ (resp. with $W^{-\epsilon}$) is constant up to boundary; by Theorem
LG$_{\rm CM}$(d) on each piece the count is $(\mu_{\mathfrak m}(B_i)+o(1))\beta_Kt^{2g}\mathrm{vol}(E_i)/(\sqrt{d_F}N\mathfrak a\sqrt{2g\log t})$;
the sum over $i$ of $\mu_{\mathfrak m}(B_i)\mathrm{vol}(E_i)$ is $\Theta$, resp. $\Theta_\epsilon\to\Theta$ as $\epsilon\to0$ (Jordan
measurability). $|S_t|$: lattice points of the cosets in $tW_a$.
*The inequality* $\Theta\ge(4/\pi)^g\sum_a\mathrm{vol}(W_a)/|Q|$ is the layer-cake induction of D5 Theorem NK$_\infty$
with the two-set lemma at the archimedean factor $\mathbb C^g$: for torus-invariant $W,W'$,
$\mathrm{vol}_g\mathrm{Sq}(W-W')=\pi^{-g}\mathrm{vol}_{2g}(W+W')\ge\pi^{-g}4^g\min(\mathrm{vol}\,W,\mathrm{vol}\,W')$ (Brunn–Minkowski), and
Corollary 2.4 for the nonarchimedean part. (§6 gives it for arbitrary compact windows.)
*The constant.* $\log|S_t|\sim2g\log t$, so
$D\sqrt{\log|S|}/|S|\to\beta_K\Theta\sqrt{|d_K|}/(\sqrt{d_F}\,2^g\sum_a\mathrm{vol}(W_a)/|Q|)\ge\beta_K(4/\pi)^g\sqrt{d_FN\mathfrak d}/2^g=c_K$.
(a) $W_a$ = the unit polydisc for $a\in A$, empty otherwise, but with $R$ of arbitrary shape. Multiplication by
$\varepsilon\in U$, $\varepsilon\equiv1\bmod\mathfrak mO_K$, is a similarity of the plane that preserves $\mathfrak a$, the classes
mod $\mathfrak m\mathfrak a$, and maps $S_R$ to $S_{R'}$, $R'_j=|\sigma_j\varepsilon|R_j$; these units have finite index in $U$, so
we may assume $R$ balanced, $c_1\varrho\le R_j\le c_2\varrho$. Then $S_R-S_R\subset\{d\in\mathfrak a\cap W_{2R}:d\bmod\mathfrak m\mathfrak a\in A-A\}$,
and conversely every $d\in\mathfrak a\cap W_{2R(1-\tau)}$ with $d\bmod\mathfrak m\mathfrak a\in A-A$ is a difference
($\tau=c_0/(c_1\varrho)$). Both counts are $(\mu_{\mathfrak m}(A-A)+o(1))A_{\mathfrak a}((4R_j^2)_j)$ by
Theorem LG$_{\rm CM}$(d), uniformly in the shape, and $|S_R|\sim(|A|/|Q|)(2\pi)^g\prod R_j^2/(\sqrt{|d_K|}N\mathfrak a)$;
divide as in C4 Theorem B(a). (C4 Lemma 4.2 for a coset: for $d\in\mathfrak a\cap W_{2R(1-\tau)}$, $d\equiv a-a'$, take
$u\in(a'+\mathfrak m\mathfrak a)\cap(-\frac d2+\tau W_R)$; then $u$ and $u+d$ are in $S_R$.) The inequality is Corollary 2.4. (c): Corollary 2.4. $\square$

*Remarks.* (1) $K=\mathbb Q(\zeta_{12}),\mathbb Q(\zeta_5),\mathbb Q(\zeta_8)$: $h_K=1$, $r\le1$; then C4 Lemma 3.2 and the oscillating
terms of Prop. 2.3 with $T\ne\emptyset,\mathrm{Ram}$ are empty, but $\mathcal G_{\mathfrak m}$ is in general not trivial (it is the
group $\bar U_m$ of D5 for $\mathbb Z[i]$), so (a), (b) of Theorem LG$_{\rm CM}$ are needed as they stand. The proof is
not shorter for these fields. (2) Windows that are not torus-invariant (D5 Theorem P, general $W_a\subset\mathbb C$):
the upper bound and the inequality hold as stated (§6, Theorem NK$_\infty^{\rm gen}$); the lower bound needs, in
addition, equidistribution of the fibre $\{z:N(z)=\delta,\ z\equiv b\}$ in the torus $(S^1)^g$ of arguments, i.e.
"typical" with Hecke characters of $K$ of infinite order as well; this is D5's draft step, not done here
[PROOF-DRAFT]. (3) Translates $x+S$ and unions over finitely many cosets of $\mathfrak a$ in $\frac1m\mathfrak a$ are
covered (replace $\mathfrak a$ by $\frac1m\mathfrak a$).

**What it gives for MS4.** MS4 holds for periodic sets with the full constant: for $K$ of degree $\ge4$,
$D(S)\ge(1-o(1))c_K|S|/\sqrt{\log|S|}$, $c_K\ge1.089$ (quartic, proved) resp. $1.55$ (computed minimum), against the
threshold $0.78$. The threshold $n_0$ depends on the modulus, not only on the density.

## 4. Numerics [all COMPUTED]

### 4.1 $\mathbb Q(\sqrt{-5})$ ($h=2$, two genera) and $\mathbb Q(\sqrt{-23})$ ($h=3$, one genus): `lg_quadratic*.log`, `lg_typical*.log`

All $n\le X$ represented by $x^2+5y^2$ resp. $x^2+xy+6y^2$; $R(n)$ exact (bitmask of classes mod $m$); $R_p(n)$ by
brute-force lifting to $p^L$ ($2^{10},3^6,5^4,7^3$; norms of too high valuation, 2–15%, are set aside).
**$R(n)\subset\prod_pR_p(n)$: 0 violations in all 13 runs.** Share of norms with equality ("complete"):

| field, $m$ | $10^4$ | $10^5$ | $10^6$ | $10^7$ | $10^8$ |
|---|---|---|---|---|---|
| $-20$: $m=3$ | 1.000 | 1.000 | 1.000 | 1.000 | |
| $-20$: $m=2$; $4$; $6$ | .763; .697; .724 | .775; .712; .741 | .784; .725; .752 | .791; .735; .762 | $m=6$: .769 |
| $-20$: $m=5$; $7$ | .292; .346 | .308; .384 | .324; .414 | .338; .439 | |
| $-23$: $m=2$; $3$; $4$ | .804; .918; .768 | .824; .928; .791 | .838; .934; .808 | .848; .939; .820 | |
| $-23$: $m=6$; $8$ | .539; .277 | .588; .318 | .623; .348 | .648; .371 | $m=6$: .667 |

By number $J$ of distinct split prime factors prime to $m\cdot d_K$ ($X=10^7$): $-23$, $m=6$: .18, .48, .84, .98, 1.00
for $J=0,\dots,4$; $-23$, $m=8$: .00, .14, .37, .71, .92, 1.00 for $J=0,\dots,5$; $-20$, $m=6$: .62, .65, .87, .97, .999, 1.
This is the mechanism of (a); the slow rise of the table is the rate of (b) ($\log\log10^8=2.9$).

Counts for $B=A-A$ (act = share of norms $\le X$ with $R(n)\cap B\ne\emptyset$; pred = same with $\prod R_p$; $\mu=\mu_m(B)$;
fin = act$(X)\cdot\mathcal N(X)/\mathcal N(\kappa X)$, the finite-size ratio $D(S)/D(\text{disc of }O\text{ of the same size})$, $\kappa=|A|/m^2$):

| field, $m$, $A$ | $\kappa$ | $\mu$ | act, pred at $10^7$ (or $10^8$) | fin |
|---|---|---|---|---|
| $-20$, 3, $\{0,1\}$ | .222 | .444 | .4474, .4474 | 1.904 |
| $-20$, 2, $\{0,1\}$ | .5 | .750 | .6481, .7505 | 1.264 |
| $-20$, 5, $\{0,1\}$; $\{0,\sqrt{-5}\}$ | .08 | .441; .121 | .2170, .4393; .1289, .1289 | 2.46; 1.46 |
| $-20$, 6, $\mathfrak p_2=(2,1+\sqrt{-5})$; $\mathfrak p_3$ (non-principal ideals) | .5; .333 | .5; .333 | .5126; .3470 | 1.000; 1.000 |
| $-23$, 6, $\{0,1\}$ ($10^8$) | .0556 | .1944 | .1309, .1403 | 2.171 |
| $-23$, 6, $\mathfrak p_2=(2,\omega)$; $\mathfrak p_3=(3,\omega)$ ($10^8$) | .5; .333 | .5; .333 | .6128; .4135 | **1.203; 1.205** |

Observations. (i) **fin $\ge0.999$ in all 399 (set, $X$) instances** (minimum 0.999, an ideal at $X=10^5$). (ii) For
$h>1$ the limit $\mu$ is approached slowly even for "pred": the norms of *elements* are not yet $\nu$-equidistributed
at $10^8$ (for $-23$, $m=6$: pred $=.140$ against $\mu=.194$), because the exceptional set of C4 Theorem A (22% at
$10^8$, R's audit) is biased: an ideal norm divisible by the non-principal primes above 2 or 3 is more often the norm
of an element. (iii) For the same reason a non-principal ideal is **not** a finite-size tie when $h>1$: the disc in
$\mathfrak p_2\subset\mathbb Z[\frac{1+\sqrt{-23}}2]$ (a lattice not similar to $O$) has 20% more distances than the disc of
$O$ with the same number of points at $X=10^8$ (1.218, 1.210, 1.203 at $10^6,10^7,10^8$; limit 1 by Theorem P). For
$\mathbb Q(\sqrt{-5})$ the two genera give 1.000. No instance below 1.

### 4.2 $\mathbb Q(\zeta_{12})$ and $\mathbb Q(\zeta_5)$ model sets: `pcm_zeta12.log`, `pcm_zeta12_p2p3_rerun.log`, `pcm_zeta12_p11_rerun.log`, `pcm_zeta5.log`

$M=\{z\in\mathbb Z[\zeta]:|z|\le18,\ |\sigma z|\le12\}$, $|M|=153649$ ($\zeta_{12}$; $D_{\rm box}\sqrt{\log n}/n=1.565$) resp. $164601$
($\zeta_5$; 1.824). $S$ = classes $A$ mod $p$ ($p^4$ classes). $D_{\rm box}(S)=\#\{N(d):d\in O\cap2W,\ d\bmod p\in A-A\}$;
reference $D_{\rm ref}$ = box count of the full model set with radii scaled by $\kappa^{1/4}$ (same number of points).
$\mu$ by lifting to $p^L$ ($2^6,3^4,5^3,11^2,13^2$), $\nu$ exact (histogram of $N$ on $O/p^L$ when $p$ is non-split in
$K/F$, Haar when split). Types: $\zeta_{12}$: $p=5$ ($F$-inert, split in $K/F$), $13$ (totally split), $11$ ($F$-split,
both primes inert in $K/F$), $2,3$ ($F$-ramified, inert in $K/F$); $\zeta_5$: $p=5$ (**ramified** in $K/F$), $11$ (totally
split), $2$ (inert).

| field, $p$, $A$ | $\kappa$ | $\mu(A-A)$ | $D_{\rm box}(S)/D_{\rm box}(M)$ | limit $\mu/\kappa$ | ratio $D_{\rm box}(S)/D_{\rm ref}$ |
|---|---|---|---|---|---|
| $\zeta_{12}$, 2, $\{0,1\}$; $\{0,1,\zeta\}$; $O_F+2O$ | .125; .1875; .25 | .4375; .8125; .6250 | .4386; .8052; .6334 | 3.50; 4.33; 2.50 | 3.17; 3.97; 2.38 |
| $\zeta_{12}$, 3, $\{0,1\}$; $\{0,1,\zeta\}$; $O_F+3O$; 5 random | .0247; .037; .111; .0617 | .1605; .3086; .5062; .9012 | .1617; .3080; .5078; .8921 | 6.50; 8.33; 4.56; 14.6 | 5.37; 7.01; 4.10; 12.56 |
| $\zeta_{12}$, 5, $\{0,1\}$; $O_F+5O$; $\mathfrak P\cup\bar{\mathfrak P}$ | .0032; .04; .0784 | .0416; .4816; 1 | .0280; .3092; 1.000 | 13.0; 12.0; 12.8 | 6.16; 6.54; 11.24 |
| $\zeta_{12}$, 11, $O_F+11O$; $\mathfrak P_1\cup\mathfrak P_2$ | .0083; .0165 | .2542; 1 | .0718; 1.000 | 30.8; 60.8 | 6.60; 48.6 |
| $\zeta_{12}$, 13, $O_F+13O$; $\mathfrak P\cup\bar{\mathfrak P}$ | .0059; .148 | .2185; 1 | .0529; 1.000 | 36.9; 6.76 | 6.60; 6.17 |
| $\zeta_5$, 2, $\{0,1\}$; $\{0,1,\zeta\}$; $O_F+2O$ | .125; .1875; .25 | .3750; .6875; 1 | .3811; .6906; 1.000 | 3.00; 3.67; 4.00 | 2.76; 3.40; 3.75 |
| $\zeta_5$, 5, $\{0,1\}$; $O_F+5O$ | .0032; .04 | .0816; .8336 | .0265; .2808 | 25.5; 20.8 | 5.87; 5.96 |
| all ideals ($pO$, prime ideals of each type, $\mathfrak P_1\cap\mathfrak P_2$, $(1-\zeta_5)$): 22 instances | | $=\kappa$ | | 1 | 0.999 to 1.002 |

(i) **Ratio $\ge0.999$ in all 77 instances (and in the 27 of the reruns); $1.000\pm0.002$ for the ideal cosets** (equality case), for every
splitting type including the ramified prime of $\mathbb Q(\zeta_5)$. (ii) $D_{\rm box}(S)/D_{\rm box}(M)$ agrees with $\mu$ within
1% for $p=2,3$ (small $\mathcal G_p$) and is below $\mu$ for $p=5,11,13$ (norms of size $10^5$ have too few prime factors
to be typical for a large $\mathcal G_p$), as for $\mathbb Z[i]$ mod 65 in D5. (iii) The ratio to $D_{\rm ref}$ is below
$\mu/\kappa$ also because $D_{\rm ref}/D_{\rm box}(M)>\kappa$ at these sizes (the $\sqrt{\log}$). (iv) Exact $D(S)$ (all pairs)
for the sets with $|S|\le6000$: 85–94% of $D_{\rm box}(S)$ for $|S|$ in the thousands, e.g. $\zeta_{12}$, $p=3$, $\{0,1\}$:
$|S|=3783$, $D=10588$, $D_{\rm box}=11249$; $p=13$, $\mathfrak P_1\cap\mathfrak P_2$: $|S|=913$, $D=504$, $D_{\rm box}=558$: the boundary
deficit of C4 §4.1.

### 4.3 Direct checks of Theorem LG$_{\rm CM}$(c) and of Lemma E: `check_equidist_lemmaE.log`

(1) The 69577 (resp. 86630) relative norms of $O\cap2W$ for $\mathbb Q(\zeta_{12})$ (resp. $\mathbb Q(\zeta_5)$), distributed over the
$p^2$ classes of $O_F/p$, against $\nu$: **no norm in a class of $\nu$-measure 0**, total variation distance
$0.017,0.013,0.007,0.006,0.019$ for $\zeta_{12}$, $p=2,3,5,11,13$ and $0.016,0.009,0.020$ for $\zeta_5$, $p=5,2,11$. For the
ramified prime of $\mathbb Q(\zeta_5)$ exactly 13 of the 25 classes mod 5 have $\nu>0$ (10 of the 20 unit classes, 2 of the 4
classes of valuation 1, and 0), as Lemma 2.1 says. (2) Lemma E on six sets in $\mathbb Z[i]\cap B_{40}$ (disc, random,
one and two classes mod $2+i$, a product set mod $(3+2i)(4+i)$, $x$ even) and three sets of primes of norms
$5$ to $37$: the two bounds hold in all 18 cases; the lower bound is attained (0) for one class mod $2+i$.

## 5. Task 2: what can be proved uniformly in the density

Throughout $S\subset M$, $|S|=\delta|M|$; for concreteness first $M=O\cap\{|z|\le R\}$, $K$ imaginary quadratic,
$X=4R^2$, $r(n)=\#\{d\in O:N(d)=n\}$, $\mathcal N(X)$ the number of norms $\le X$, $\Delta=(S-S)\setminus0$,
$\rho_S=1_S*1_{-S}$. **Result of this section: I can prove no bound $D(S)\ge c_1c_K|S|/\sqrt{\log|S|}$ with $c_1$
independent of $\delta$.** What is proved, and where each route stops:

### 5.1 Fibre weights and the one-sided transversal [PROVED]

**Proposition 5.1.** (i) For every $w:O\setminus0\to[0,1]$ with $\sum_{N(d)=n}w(d)\le1$ for all $n$ (a *fibre weight*):
$D(S)\ge\sum_{d\in\Delta}w(d)\ge|S|^{-1}\sum_d\rho_S(d)w(d)$. (ii) Let $\mathcal P$ be a set of rational primes split in
$K$, and for each $p\in\mathcal P$ choose one prime $\pi_p\mid p$ ("side"). Let
$\Sigma=\{d\ne0:\ \pi_p\nmid d\ \forall p\in\mathcal P\}$. For $d\in\Sigma$ the $\mathcal P$-part of the ideal $(d)$ is
$\prod_p\bar\pi_p^{\,v_p(N(d))}$: it is determined by $N(d)$. Hence
$r_\Sigma(n):=\#\{d\in\Sigma:N(d)=n\}\le r_{\rm out}(n):=w_K\prod_{p\notin\mathcal P\ \rm split}(v_p(n)+1)$
($w_K$ = number of roots of unity),
$w=1_\Sigma/r_{\rm out}(N(\cdot))$ is a fibre weight, and $D(S)\ge\sum_{d\in\Delta\cap\Sigma}1/r_{\rm out}(N(d))$.
(iii) *Full disc.* $N(\Sigma\cap\{|d|\le\sqrt X\})$ is the set of all norms $\le X$ when $h_K=1$ (every ideal norm has
the ideal with all $\mathcal P$-primes on the side $\bar\pi_p$): the transversal reproduces the Landau–Ramanujan–Bernays
count exactly, and with $\mathcal P$ = all split primes $>y$: $|\Sigma\cap\{|d|\le\sqrt X\}|=\sum_{n\le X}r_\Sigma(n)\asymp_y X/\sqrt{\log X}$:
$\Sigma$ has as many points as there are norms, up to a factor depending on $y$ only.
*Proof.* (i) $D(S)=\sum_n\mathbf 1[N^{-1}(n)\cap\Delta\ne\emptyset]\ge\sum_n\sum_{d\in\Delta,N(d)=n}w(d)$; $\rho_S\le|S|$. (ii), (iii): unique
factorisation of ideals. $\square$

So the problem is: **how much of the sparse set $\Sigma$ (density $\asymp1/\sqrt{\log X}$ in the lattice) lies in
$S-S$?** The comparison set is the disc with $|S|$ points, whose difference set contains
$\Sigma\cap\{|d|\le2R\sqrt\delta\}$, i.e. $4\delta\,|O\cap B_R|\cdot\mathrm{dens}(\Sigma)$ points: one wants
$|\Delta\cap\Sigma|\gtrsim|S|\cdot\mathrm{dens}(\Sigma)$ with small multiplicities.

### 5.2 Four obstructions [PROVED observations, except where marked]

**(O1) The density of $\Delta$ is useless.** $\Delta_0:=\{d:|d|\le2R,\ \omega(N(d))\ge\frac34\log\log X\}$ has density
$1-o(1)$ in the disc, and $\#N(\Delta_0)=o(\mathcal N(X))$: $\omega(N(d))$ has normal order $\log\log X$ on lattice points
(each split $p$ divides $N(d)$ with probability $\sim2/p$), but $\omega(n)$ has normal order $\frac12\log\log X$ on the set
of norms (probability $\sim1/p$) (Turán–Kubilius in both cases). Quantitatively the norms carrying a fixed positive
proportion of the lattice points number $X(\log X)^{-\log2+o(1)}$, $\log 2=0.693>\frac12$. So a lower bound that
uses only $|S-S|$, or any property of $S-S$ shared by all sets of density $1-o(1)$, loses a power of $\log X$. The
bound must see the lattice points with *half* the normal number of prime factors (a set of density
$(\log X)^{-0.153+o(1)}$).

**(O2) Fixed sides fail.** If $\pi_p$ is chosen in advance, $S=\pi_pO\cap B_R$ ($\delta=1/p$) has
$(S-S)\cap\Sigma=\emptyset$. Sides must depend on $S$, or all primes of norm $\lesssim1/\delta$ must be left out of
$\mathcal P$; the latter costs the multiplicity $r_{\rm out}$ at the primes $\le1/\delta$, whose mean over lattice points is
$\asymp\log(1/\delta)$, and the mean of $1/r_{\rm out}$ over norms is $\asymp(\log(1/\delta))^{-1/4}$ [HEURISTIC orders of
magnitude: split $p$ divides $N(d)$ with probability $2/p$, a norm with probability $1/p$].

**(O3) Pair counts lose $\delta$.** Any argument that bounds $|\Delta\cap\Sigma|$ from below through
$E_\Sigma(S):=\#\{(s,s')\in S^2:s-s'\in\Sigma\}=\sum_{d\in\Sigma}\rho_S(d)$ and $\rho_S\le|S|$, and then controls multiplicities
by an average over all of $\Sigma\cap B_{2R}$ (Cauchy–Schwarz), compares $\Delta\cap\Sigma$ with a set $1/\delta$ times too
large: with $E_\Sigma(S)\ge cV|S|^2$ ($V$ the density of $\Sigma$) one gets
$D(S)\ge(cV|S|)^2/\sum_{d\in\Sigma\cap B_{2R}}r_{\rm out}(N(d))\asymp\delta\,V|S|/\log y$.

**(O4) The fibre weight must be relative to $S-S$.** $D(S)=\max_\Sigma|\Delta\cap\Sigma|$ over all sets $\Sigma$ on which $N$ is
injective, and $D(S)=\sum_{d\in\Delta}1/\#\{d'\in\Delta:N(d')=N(d)\}$ exactly; but with the *global* weight $w=1/r(N(d))$ the
ideal coset $S=\beta O\cap B_R$ already loses the factor $r(N\beta)/w_K$, unbounded as $\delta=1/N(\beta)\to0$
($r(N(\beta e))\approx r(N\beta)r(N e)/w_K$), although $D(S)$ is exactly that of a disc. So a $\delta$-uniform argument has to
find the lattice (ideal coset) in which $S$ "lives" before weighting, or use sides adapted to $S$. With sides chosen
at random with probabilities $\theta_\pi+\theta_{\bar\pi}=1$ the expected size of $\Delta\cap\Sigma$ is, on squarefree norms,
$\sum_{d\in\Delta}\prod_{\pi\mid d}(1-\theta_\pi)$, and, if divisibility by different primes were independent over pairs,
$\mathbb E_{(s,s')}\prod_{\pi\mid s-s'}(1-\theta_\pi)\approx\prod_\pi(1-\theta_\pi g_S(\pi))$, $g_S(\pi)$ = probability that two points of
$S$ are congruent mod $\pi$. This has the right order $\prod_{p\ \rm split}(1-1/p)$ iff
$\sum_p\big(\min(g_S(\pi_p),g_S(\bar\pi_p))-1/p\big)_+=O(1)$: *$S$ is not concentrated on both sides at many primes*
[HEURISTIC]. By Lemma E below this holds automatically at the primes $>C/\delta$; at the smaller ones it can fail
for sets of large doubling $|S-S|/|S|$, for which the normalisation by pairs (O3) is itself lossy (example: $2\times2$
"rectangles" of classes mod $p_1,\dots,p_J$: the pair bound loses $2^{-J}$ while the true ratio to the disc is
$(3p/4)^J$, Theorem P).

### 5.3 Lemma E: large primes are harmless (for pair counts) [PROVED]

**Lemma E.** Let $O$ be a Dedekind domain with finite residue fields, $\mathfrak P_1,\dots,\mathfrak P_J$ distinct primes,
$q_j=N\mathfrak P_j\ge y\ge2$, $\mathfrak d=\prod\mathfrak P_j$, $V=\prod_j(1-1/q_j)$. Let $S\subset O$ be finite, $S_c$ its part in
the class $c$ mod $\mathfrak d$, and $\delta_{\mathfrak d}:=|S|/(N\mathfrak d\cdot\max_c|S_c|)\in(0,1]$. Then
$$V\Big(1-\frac{\delta_{\mathfrak d}^{-1}-1}{y-1}\Big)\ \le\ \frac{\#\{(s,s')\in S^2:\ \mathfrak P_j\nmid s-s'\ \forall j\}}{|S|^2}\ \le\ V\Big(1+\frac{\delta_{\mathfrak d}^{-1}-1}{(y-1)^2}\Big).$$
For $S\subset O_K\cap B_R$ of density $\delta$ and $N\mathfrak d\le R^{2-\varepsilon}$: $\delta_{\mathfrak d}\ge(1-o(1))\delta$ (every
class has $(1+o(1))|O\cap B_R|/N\mathfrak d$ points, ideal lattices having covering radius $\ll\sqrt{N\mathfrak d}$).
*Proof.* Let $f(c)=N\mathfrak d|S_c|/|S|$ on $\prod_jO/\mathfrak P_j$ with the uniform probability; $\mathbb Ef=1$,
$\|f\|_2^2\le\|f\|_\infty=\delta_{\mathfrak d}^{-1}$. The proportion is $\langle f,\mathcal Kf\rangle$, $\mathcal K=\bigotimes_j\mathcal K_j$,
$(\mathcal K_jg)(c_j)=\mathbb E_{c'_j}[\mathbf 1[c_j\ne c'_j]g(c'_j)]=\mathbb Eg-g(c_j)/q_j$: eigenvalue $1-1/q_j$ on constants,
$-1/q_j$ on functions of mean zero in the $j$-th coordinate. With the orthogonal (Efron–Stein) decomposition
$f=\sum_{T\subset[J]}f^{=T}$, $f^{=\emptyset}=1$:
$\langle f,\mathcal Kf\rangle=V\sum_T(-1)^{|T|}\prod_{j\in T}(q_j-1)^{-1}\|f^{=T}\|^2$, and $\sum_{T\ne\emptyset}\|f^{=T}\|^2=\|f\|^2-1$. $\square$

Sharp: $S$ in one class mod $\mathfrak P_1$, $q_1=y$, gives $0$. Consequence: *for primes of norm $\ge y=C/\delta$ every
side selection is as good as a random one, for every $S$*; all the obstruction (O2) sits at primes of norm
$\lesssim1/\delta$, where $S$ can be genuinely periodic and where Theorem P$_{\rm CM}$ is the relevant statement.
Limitation: $J\le(2-\varepsilon)\log R/\log y$ primes only. For all primes in $(y,R^{\eta}]$ one needs a lower-bound sieve of
dimension $\frac12$ whose weights $\lambda_{\mathfrak d}$ satisfy $\sum_{\mathfrak e\mid\mathfrak d}\lambda_{\mathfrak d}/N\mathfrak d\ll V/\varphi(\mathfrak e)$
(Brun–Hooley weights should do), the remainder being controlled by the same identity and the large sieve
$\sum_{N\mathfrak e\le R}\sum_{\psi\ \mathrm{primitive\ mod}\ \mathfrak e}|\hat S(\psi)|^2\ll R^2|S|$ (Huxley), i.e.
$\sum_{T}\|f^{=T}\|^2\ll1/\delta$ over *all* squarefree moduli up to $R$. Expected outcome:
$E_\Sigma(S)\ge(c-C/(\delta y))V|S|^2$ for $\mathcal P$ = split primes in $(y,R^\eta]$, every side selection
[HEURISTIC: not written; by (O3) it would give only $D(S)\gg\delta|S|/\sqrt{\log(1/\delta)\log|S|}$, weaker than
Theorem S below, so I did not complete it].

### 5.4 Theorem S$_{\rm CM}$: the best proved bound for arbitrary sets [PROVED-GIVEN: (H), (D), (N)]

**Theorem S$_{\rm CM}$.** Let $K$ be a CM field of degree $2g$, $\mathfrak a$ an ideal, $M_R=\mathfrak a\cap W_R$ (polydisc),
$S\subset M_R$ with $|S|=\delta|M_R|$, $0<\delta\le1$. Let $c_1=\inf_{J\ge1}\#\{\gamma\in O_K:|\sigma_j\gamma|\le J\ \forall j\}/J^{2g}>0$,
$C_K=2\cdot16^g/c_1$, $G=C_K/\delta$, $u_F=\#\{\varepsilon\in U^+:\frac12\le\sigma_j\varepsilon\le2\ \forall j\}$, and
$V_K(G)=\prod_{N\mathfrak p\le G,\ \rm split\ or\ ramified}(1-N\mathfrak p^{-1})\prod_{N\mathfrak p\le G,\ \rm inert}(1-N\mathfrak p^{-2})\asymp_K(\log G)^{-1/2}$. Then, for fixed $\delta$, as $\prod R_j\to\infty$ (any shape):
$$D(S)\ \ge\ (1-o(1))\,\frac{c_1\,V_K(C_K/\delta)}{u_F\,2^{g+1}16^g}\cdot c_K\,\frac{|S|}{\sqrt{\log|S|}}\ \asymp_K\ \frac{|S|}{\sqrt{\log(2/\delta)\,\log|S|}} .$$
*Proof.* (C3 §3.3, with the counting step supplied.) Balance $R$ by a unit. Let $J=(2\cdot4^g/(c_1\delta))^{1/2g}$,
$\Gamma=\{\gamma\in O_K:|\sigma_j\gamma|\le J\}$, $|\Gamma|\ge c_1J^{2g}$, $\lambda=1/J$. For $z_0\in\mathfrak a$, $0<|\sigma_jz_0|\le\lambda R_j$,
the sets $S+\gamma z_0$ lie in $\mathfrak a\cap W_{2R}$, which has $(4^g+o(1))|M_R|$ points; $|\Gamma||S|\ge2\cdot4^g|M_R|$, so
two of them meet: $\beta z_0\in S-S$ with $\beta=\gamma'-\gamma\ne0$, $|\sigma_j\beta|\le2J$, $N_{K/\mathbb Q}\beta\le(2J)^{2g}=G$.
Let $\nu=N(z_0)$ with $X_j/2<\sigma_j\nu\le X_j:=\lambda^2R_j^2$ and $\mathfrak m_\nu$ prime to all primes of norm $\le G$. Then
$m=N(\beta)\nu$ is a squared distance of $S$, and $\mathfrak m_\nu$ is the part of $(m)\mathfrak n_0^{-1}$ prime to the primes of
norm $\le G$ (the ideal $(N\beta)$ of $F$ has norm $\le G$). So $m$ determines $(\nu)$, and $\nu$ up to a totally
positive unit $\varepsilon$ with $\frac12\le\sigma_j\varepsilon\le2$: at most $u_F$ values of $\nu$ give the same $m$. The number of
such $\nu$ is, by Theorem LG$_{\rm CM}$(c) for the modulus $\prod_{N\mathfrak p\le G}\mathfrak p$ and
$\Omega=\prod_v\{v(\delta)=v(\mathfrak n_0)\}$ (the cells with $e=0$; $\nu_{\mathfrak m}(\Omega)=d_0=V_K(G)$ by Lemma 2.1), applied to
the $2^g$ boxes with corners $X_j$ or $X_j/2$ (inclusion–exclusion; $\log$ of all volumes $\sim\log x$):
$(1+o(1))\beta_KV_K(G)2^{-g}x/(\sqrt{d_F}N\mathfrak a\sqrt{\log x})$, $x=\prod R_j^2/J^{2g}=c_1\delta\prod R_j^2/(2\cdot4^g)$. With
$|M_R|\sim(2\pi)^g\prod R_j^2/(\sqrt{|d_K|}N\mathfrak a)$ and $\beta_K\sqrt{d_FN\mathfrak d}/(2\pi)^g=c_K/4^g$ this is the claim.
$V_K(G)\asymp(\log G)^{-1/2}$: Mertens' theorem for $F$ and for $\chi$. $\square$

*For MS4.* $\theta_K(\delta):=c_1V_K(C_K/\delta)/(u_F2^{g+1}16^g)\le c_1/(2^{g+1}16^g)<0.002$ for $g=2$
($c_1\le(2\pi)^g/\sqrt{|d_K|}\le3.6$; for $\mathbb Z[i]$ C3's sharper bookkeeping gives $0.10/\sqrt{\log(26/\delta)}\le0.06$):
$\theta_K(\delta)c_K<0.78$ for all $\delta$ and all quartic $K$ with $c_K<400$. The constants
could be improved by a factor of perhaps 50 (smooth pigeonhole, no dyadic box); the factor $V_K(C/\delta)\to0$
cannot, by this method: C3 §3.4, and (O1)–(O4) above for the sieve.

### 5.5 Where a uniform theorem would have to come from [HEURISTIC]

- Small primes ($N\mathfrak p\lesssim1/\delta$): $S$ can be genuinely structured; the extremal problem there is solved by
  NK (Theorem P$_{\rm CM}$), sharp, but only for sets that are exactly periodic.
- Large primes: every $S$ is $L^2$-equidistributed (Lemma E and the large sieve), so pair counts in sieved sets
  are as for random sets; but pair counts are the wrong statistic (O3), and the right one,
  $\sum_d\rho_S(d)w(d)/|S|$ with the fibre weight $w=1/r(N(d))$, is a correlation of $\rho_S$ with a *multiplicative*
  weight whose mass sits on lattice points with half the normal number of prime factors (O1).
- **Conjecture U (uniform MS).** For every CM field $K$ there is $c_1>0$ such that for all $\delta>0$ and all
  $S\subset M_R$ with $|S|\ge\delta|M_R|$: $D(S)\ge c_1c_K|S|/\sqrt{\log|S|}$ once $|M_R|\ge n_0(K,\mathfrak a,\delta)$. (MS4 needs
  $c_1>0.78/c_K$, i.e. $0.51$ for $\mathbb Q(\zeta_{12})$, $0.72$ for the proved quartic bound $1.089$; D5 conjectures
  $c_1=1-\varepsilon$.) I see no route to any $c_1>0$ that avoids D5's missing lemmas ML1 (restriction estimate for
  $w$) and ML2; Lemma E is the $L^2$, pair-count shadow of ML1. A possibly easier intermediate target:
  **Theorem P$_{\rm CM}$ with the modulus allowed to grow**, $N\mathfrak m\le(\log\log|S|)^{c}$, which needs Theorem
  LG$_{\rm CM}$(b), (c) with explicit dependence on $\mathfrak m$ (Selberg–Delange with a zero-free region; the
  exceptional exponent $1/(4|\mathcal G_{\mathfrak m}|)$ is the bottleneck, so the modulus can grow at most like a power of
  $\log\log$).

## 6. Task 3: non-CM fields

**Theorem NK$_\infty^{\rm gen}$ (all signatures) [PROVED].** Let $E=\mathbb C^{e}\times(\mathbb R^2)^{l}\times(\mathbb C^2)^{c}$ with
$N(w)=\big((|w_i|^2)_{i\le e},(x_jy_j)_{j\le l},(z_kz'_k)_{k\le c}\big)\in\mathbb R^e\times\mathbb R^l\times\mathbb C^c$, and $G$ a finite
product of nonarchimedean local factors (D5 §3). For compact $X\subset E\times G$:
$$(\mathrm{Leb}\times\nu)\big(N(X-X)\big)\ \ge\ \Big(\frac4\pi\Big)^{e}\Big(\frac12\Big)^{l}\Big(\frac1\pi\Big)^{c}\,(\mathrm{Leb}\times\mathrm{Haar})(X).$$
*Proof.* D5's layer-cake induction adds one factor at a time and needs, at the new factor, only the two-set
lemma with $\min$. Euclidean factor: D5 Lemma L$_\infty$. *Lorentzian factor*: for bounded measurable
$W,W'\subset\mathbb R^2$, $\mathrm{Leb}\{(x-x')(y-y')\}\ge\frac12\min(|W|,|W'|)$. Let $a(x)=|W_x|$, $b(x)=|W'_x|$ (fibres),
$A=\{a>0\}$, $B=\{b>0\}$, and say $|A|\ge|B|$. For $\epsilon>0$ pick $x^{**}\in B$ with $b(x^{**})\ge(1-\epsilon)|W'|/|B|$. The
interval of radius $(1-\epsilon)|A|/2$ around $x^{**}$ does not contain $A$, so there are $x\in A$, $y\in W_x$ with
$|x-x^{**}|\ge(1-\epsilon)|A|/2$, and $N(W-W')\supset(x-x^{**})(y-W'_{x^{**}})$, of measure
$\ge(1-\epsilon)^2\frac{|A|}{2}\frac{|W'|}{|B|}\ge(1-\epsilon)^2|W'|/2$. (This is the proof of D5 Lemma L for a split prime, with
"largest fibre" and "a point far away" in place of "a unit difference".) *Complex factor*: the same with discs:
$\mathrm{Leb}_{\mathbb C}\{(z-z_1)(z'-z'_1)\}\ge\frac1\pi\min(|W|,|W'|)$ (a disc of area $(1-\epsilon)|A|$ around $z^{**}$ does not
contain $A$). Measurability for compact $X$: $a\mapsto|X_a|$ is upper semicontinuous, the sets $A_\tau$ are compact.
$\square$ (Rectangles give $2$ at a Lorentzian place; I did not look for the sharp constants. For $l=c=0$ this
is the inequality used in §3 for arbitrary compact windows in $\mathbb C^g$.)

**(i) What a non-CM field of the list looks like.** $K=F(\sqrt{-q})$ is conjugation-stable with $F=K\cap\mathbb R$, but
some real place $\rho$ of $F$ has $\rho(q)<0$ ("Lorentzian": $K\otimes_\rho\mathbb R=\mathbb R^2$, $\rho(N(z))=xy$ of indefinite sign)
or $F$ has a complex place ($K\otimes\mathbb C=\mathbb C^2$, norm $zz'$). The internal space is
$\mathbb C^{e-1}\times(\mathbb R^2)^l\times(\mathbb C^2)^c$ and a model set is $\{z\in\mathfrak a:$ internal coordinates in a compact window$\}$;
the Lorentzian windows live in hyperbolic planes, whose "circles" $xy=c$ are unbounded. The new feature is the
group $U^1$ of relative units of norm $1$, of rank $l+c>0$: it acts on the physical plane by rotations of infinite
order preserving $\mathfrak a$, and on the internal space by boosts, so every relative norm $\delta$ has infinitely many
representatives $z\varepsilon$, finitely many of them in a compact window, possibly none. Squared distances are relative
norms with $\rho(\delta)$ of both signs at Lorentzian places. *NK extends* (Theorem NK$_\infty^{\rm gen}$ and D5 Theorem
NK at the finite places): for any compact window and any residue set, the set of *admissible* norm values has
measure $\ge(4/\pi)^{e}2^{-l}\pi^{-c}\times$ the measure of the set, with a weaker constant because a hyperbolic window can
be long and thin along the light cone. *Theorem LG extends in its statement*: (a) uses only Hilbert 90, weak
approximation and $\mathcal G_{\mathfrak m}$, and becomes easier (more units); (b), (c) are C4 §3 with sign conditions at
the Lorentzian places (C4 §7.1: Lemmas 3.1–3.6 do not use CM) [PROOF-DRAFT: not rewritten]. *Theorem P does not
extend*: $D(S)$ is no longer a count of norms in a box. The upper bound $D(S)\le(\Theta+o(1))\cdot$(norm count) holds;
the lower bound needs: for almost every admissible $\delta$ some representative $z\varepsilon\mathfrak j$ ($\varepsilon\in U^1$, $\mathfrak j$ an
ideal move) has all internal coordinates in the difference window. Heuristically each of the $\asymp2^{\omega(\delta)}$
ideal orbits succeeds with probability (boost length of the window on the hyperbola)/(relative regulator), so almost
every admissible norm is represented and $D(M)\sim c_K(W)\,n/\sqrt{\log n}$ with a constant that now depends on the
*shape* of the window through $\mathrm{Leb}(N(W-W))/\mathrm{vol}(W)\ge(4/\pi)^{e}2^{-l}\pi^{-c}$ [HEURISTIC]. Proving it requires
equidistribution of $U^1$-orbits of norm fibres in the internal space (effective Dirichlet-unit equidistribution for
almost all $\delta$): open; it is C4 §7.1's hypothesis, unchanged.

**(ii) Status of excluding non-CM fields.** Not excluded. (1) Theorems A, B, C (C4), LG$_{\rm CM}$, P$_{\rm CM}$ say
nothing about them; even $D(M)\asymp n/\sqrt{\log n}$ with a definite constant is a hypothesis for a non-CM model set.
(2) The lower bound of Theorem C does not transfer: per Lorentzian place the geometric factor $4/\pi$ is replaced by
something in $[\frac12,2]$ and the arithmetic factor involves the relative regulator; whether
$\inf_Wc_K(W)>0.7045$ for every non-CM field of the finite list is not known (no value computed). (3) Soft routes:
if the set contains a triangle with rational ratios of squared sides, $F$ has no Lorentzian place (C2 Prop. 7.1),
leaving complex places of $F$; and by Galois conjugation (C1, Theorem R) a near-extremal Euclidean set in a field
with a Lorentzian place has a conjugate in $\mathbb R^{1,1}$ with the same number of points, no null pair, and the same
number of distinct (signed) Minkowski distances, so a lower bound $D_{\rm Mink}\ge c\,n/\sqrt{\log n}$ with
$c>0.7045$ for such sets would exclude Lorentzian places; the only bound I know of is of order $n/\log n$
(Roche-Newton–Rudnev, Minkowski distances via Guth–Katz) [SOURCE-CLAIM, from memory, not re-read], short by
$\sqrt{\log n}$ like everything else here. (4) What would settle it within the campaign's framework: Conjecture U
for non-CM model sets with $c_1\inf_Wc_K(W)>0.78$, i.e. both the orbit-equidistribution statement of (i) and a
dense-subset theorem; or a proof inside Price's box theorem that the field of the box is CM (the conjugate boxes at
Lorentzian places are unbounded in the boost direction, and the manuscript's boxes are bounded in all coordinates:
worth one targeted reading of `thm:box-degree` for whether "bounded parameter" already forces total positivity of
$q$) [not done].

## 7. Exact list of what is proved here

| Statement | Status |
|---|---|
| Theorem LG$_{\rm CM}$ (a): $R(\delta)=\prod_vR_v(\delta)$ for $\mathfrak m$-typical $\delta$; any CM field, ideal, modulus | [PROVED] |
| Theorem LG$_{\rm CM}$ (b), (c), (d): exceptional set, $\nu_{\mathfrak m}$-equidistribution, count $\mu_{\mathfrak m}(B)A_{\mathfrak a}(X)$, uniform in the shape | [PROVED-GIVEN: (H), (D), (N)]; written as modifications of C4 §3 (Lemmas 3.3–3.8, Prop. 3.6), which the reviewer has audited; the modifications are not yet reviewed |
| Corollary 2.4 (NK for $\mathfrak a$, $\mathfrak m$) | [PROVED] (D5 Theorem NK); equality case [PROOF-DRAFT] (D5) |
| Theorem P$_{\rm CM}$ (a), (b): MS$(K,1)$ for periodic subsets, polydisc of any shape or class-dependent torus-invariant windows | [PROVED-GIVEN: (H), (D), (N)] |
| Theorem P for non-torus-invariant windows | [PROOF-DRAFT] (angular equidistribution not written) |
| Proposition 5.1, obstructions (O1)–(O4), Lemma E | [PROVED] ((O1) given Turán–Kubilius; the independence heuristic in (O4) is [HEURISTIC]) |
| Theorem S$_{\rm CM}$: $\theta_K(\delta)\asymp1/\sqrt{\log(1/\delta)}$, all CM fields | [PROVED-GIVEN: (H), (D), (N)] |
| One-sided sieve bound $D(S)\gg\delta|S|/\sqrt{\log(1/\delta)\log|S|}$ | [HEURISTIC] (not completed; weaker than S$_{\rm CM}$) |
| Uniform constant (Conjecture U, hence MS4 for arbitrary dense sets) | [CONJECTURE]; **not proved** |
| Theorem NK$_\infty^{\rm gen}$ (Euclidean, Lorentzian, complex places) | [PROVED] |
| Theorems LG, P for non-CM fields | LG: [PROOF-DRAFT]; P: open |

## 8. Points for the reviewer

1. §2.1: the only inputs are Hilbert 90 for $K_v/F_v$, weak approximation for $K^\times$, and the pigeonhole of C4
   Lemma 3.7. Check the sign conventions in the box $-\beta\le e\le\alpha$ and that $1+x_v^{-1}\mathfrak m\mathfrak a_v\supset1+\mathfrak mO_{K,v}$
   is what makes $\mathcal G_{\mathfrak m}$ independent of $v(\delta)$.
2. §2.3: the list of main terms ($\rho|_{\rm units}=\eta_{T'}|_{\rm units}$, $T\in\{T',\mathrm{Ram}\setminus T'\}$) and the identity
   $\eta_{T'}(c)\kappa(e,T')=\eta_{T'}(\delta)$; the case $r=0$ (factor $2$ in $c_S$, C4 Lemma 3.3(c)); the claim that
   C4 Lemma 3.3(b) applies verbatim to $\xi_{\rho\eta_T}\psi\lambda_m$ with the Euler factors at $V$ removed.
3. §4.1(ii), (iii): for $h>1$ numerical agreement with $\mu$ is not to be expected below $10^{30}$ or so; the
   evidence for the theorem is the 0 violations, the completeness by $J$, and fin $\ge1$.
4. §6: the Lorentzian and complex two-set lemmas are three lines each; the constants are not sharp.

## 9. Files (`../code/E/`)

| file | content | run time |
|---|---|---|
| `lg_quadratic.py`; `lg_quadratic_m5.log` ($m=2,\dots,7$, $X=10^7$), `lg_quadratic_m23.log` ($m=2,3,4,6,8$), `lg_quadratic_m5_1e8.log`, `lg_quadratic_m23_1e8.log` ($m=6$, $X=10^8$) | $R(n)$, $\prod_pR_p(n)$, act / pred / $\mu$ / fin for $x^2+5y^2$, $x^2+xy+6y^2$; usage `python3 lg_quadratic.py b c m X` | 5 s ($10^7$); about 1 min and several GB of memory ($10^8$) |
| `lg_typical.py`; `lg_typical_m5.log`, `lg_typical_m23.log` | completeness by number of split prime factors | 30 s |
| `pcm_zeta.py` (imports `../R/r_enum.py`); `pcm_zeta12.log` ($p=5,2,3,11,13$; the $\mu$ columns for $p=2,3,11$ in this log used a cruder $\nu$ and are superseded by `pcm_zeta12_p2p3_rerun.log`, `pcm_zeta12_p11_rerun.log`, whose random sets differ), `pcm_zeta5.log` ($p=5,11,2$) | periodic subsets of $\mathbb Q(\zeta_{12})$, $\mathbb Q(\zeta_5)$ model sets, $R=18$, $r=12$; usage `python3 pcm_zeta.py m p R r` | 1–2 min each |
| `check_equidist_lemmaE.py`, `check_equidist_lemmaE.log` | distribution of norms over classes of $O_F/p$ against $\nu$; Lemma E on explicit sets | 2 min |
