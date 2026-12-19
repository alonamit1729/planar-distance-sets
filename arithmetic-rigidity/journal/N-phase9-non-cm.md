# N, phase 9: the non-CM hole, second pass

Investigator N, 19 Dec 2026. One pass of about 90 minutes. Nothing here was read by a second person.
Scripts and logs: `../code/N/phase9/`. Tags as in `JOURNAL.md`; every statement carries one.
Notation as in `N-phase8-non-cm.md`: $K=F(\sqrt{-q})$ conjugation-stable, non-real, $F=K\cap\mathbb R$, $\tau$ complex
conjugation, $g=[F:\mathbb Q]=e+l+2s$ with $e\ge1$ Euclidean real places of $F$ (one complex place of $K$ above), $l$
Lorentzian real places (two real places $\sigma,\sigma\tau$ of $K$ above), $s$ complex places (two complex places of $K$
above); non-CM means $l+s\ge1$. $N=N_{K/F}$, $N(z)=z\tau(z)$. $U^1=\{u\in O_K^\times:u\tau u=1\}$, of rank $l+s$.
$r$ = number of finite primes of $F$ ramified in $K$, $\mathfrak d=\mathfrak d_{K/F}$, $w_K$ = number of roots of unity.

## 0. Summary

| item | result | status |
|---|---|---|
| 1. setting, order of magnitude | A non-CM box set $M$ has $c_1n/\sqrt{\log n}\le D(M)\le c_2n/\sqrt{\log n}$. **No power of $\log$ is gained**: the image box in $F\otimes\mathbb R$ has volume $\asymp n$, exactly as for CM fields. The limit constant for a full box is $4^l16^s m_K$, but an admissible norm near the edge of the image box is realised only if one of its $U^1$-orbits hits the window; the realised fraction is $0.80$ to $0.82$ at $n\le10^6$ in the quartic field $d_K=-507$ and tends to 1 very slowly. | upper bound [PROVED given a sieve, phase 8]; lower bound [PROVED given NC-A]; realisation for $t<1/\lambda$ [PROVED]; limit constant [PROOF SKETCH]; numbers [COMPUTED] |
| 2. NC-C in all degrees | New inequality (2.3) with no Chevalley loss, a degree-free residue bound $\sqrt{\lvert d_F\rvert}/\rho_F\ge\frac12(6/\pi)^{e+l}(72/\pi^3)^s$, and an elementary lower bound for $\mathrm{Reg}^1$ from the relative discriminant. **Theorem N9.2: $m_K\ge0.983$ for every non-CM $K$, of any degree, with $l\ge1$ and $e\ge3s+3$** (in particular: $F$ totally real with at least three Euclidean places). Not covered: $l=0$; and $l\ge1$ with $e\le3s+2$ and $l$ below an explicit $l_0(e,s)$. For $s=0$ exactly 18 signatures remain (degrees 8 to 28). The obstruction is a Lehmer-type lower bound for reciprocal units at complex places of $F$. | (2.3), residue bound, $\mathrm{Reg}^1$ bound, Theorem N9.2 [PROVED given the class number formula, Chevalley's formula and the monotonicity of $\xi_F$ on $[1,\infty)$; checked numerically on 415 fields]; the rest [OPEN] |
| 3. MS$_{\rm nc}$ | Stated. No step of the CM proof was found to fail; the changes are the ones phase 8 listed. New: exact description of the multiplicity $r_{\mathsf B}(\nu)$, the $\tau$-pairing of orbits (halves the number of independent orbits for symmetric windows), the energy has the CM order. | statement [CONJECTURE with proof plan]; multiplicity facts [PROVED]; energy [HEURISTIC + COMPUTED] |
| 4. numerics | `realized.log`, `check_ineq.log`, `bound_table.log` | [COMPUTED] |

Thresholds [read from `JOURNAL.md` l. 197 to 201 and D7 §9.1]: the Conditional Main Theorem needs MS$^*(K_0,\kappa_0)$ with
$c<c_0\min(\theta,\kappa_0)$. For extremizers one needs $\kappa_0>0.7045/c_0=0.783$ (with $c_0=0.9$), i.e. $m_K>0.783$,
$m_K^2>0.6127$; to keep the corollary's constant $0.8757$ one needs $m_K\ge0.973$, $m_K^2\ge0.9467$.

## 1. The non-CM setting and the order of $D$

### 1.1 Box sets, image box  [PROVED, elementary]

$K\otimes\mathbb R=\mathbb C^e\times(\mathbb R^2)^l\times(\mathbb C^2)^s$. A window is $\mathsf B=\{|w_\sigma|\le R_\sigma\}$, $R_\sigma=R_{\bar\sigma}$ (no relation is
imposed between $R_\sigma$ and $R_{\sigma\tau}$ at a non-Euclidean place); the box set is $M=\mathfrak a\cap\mathsf B$,
$n=|M|\sim\mathrm{vol}(\mathsf B)/\mathrm{covol}(\mathfrak a)$ once the window is rebalanced by a unit (D7 §8.1).
For a place $\rho$ of $F$ and $z\in K$: $\rho(N z)=|\sigma z|^2$ at a Euclidean place; $\rho(Nz)=\sigma(z)\,\sigma\tau(z)$, a product
of two *different* real conjugates, of either sign, at a Lorentzian place; $\rho(Nz)=\sigma(z)\sigma\tau(z)\in\mathbb C$ at a complex
place. So $N(\mathsf B)$ is the box
$$\mathsf E(\mathsf B)=\prod_{\rm Eucl}[0,R_\sigma^2]\times\prod_{\rm Lor}[-R_\sigma R_{\sigma\tau},R_\sigma R_{\sigma\tau}]\times\prod_{\rm cx}\{|\nu_\rho|\le R_\sigma R_{\sigma\tau}\},\qquad
\frac{\mathrm{vol}\,\mathsf E(2\mathsf B)}{\mathrm{vol}\,\mathsf B}=\Big(\frac4\pi\Big)^e2^l\Big(\frac{16}\pi\Big)^s .$$
**The image box has volume $\asymp n$, as in the CM case.** The larger unit rank of $K$ does not enlarge it: $U^1$ acts
inside the fibres of $N$. The fibre over $\nu$ in $K\otimes\mathbb R$ is a product of circles (Euclidean), hyperbolas
$xy=\rho\nu$ (Lorentzian) and complex hyperbolas (complex), and its part in $\mathsf B$ has Haar measure
$\prod_{\rm non\text{-}Eucl}\log^+(R_\sigma R_{\sigma\tau}/|\rho\nu|)$ times a constant: finite, unbounded as $\rho\nu\to0$, integrable.

### 1.2 Two-sided bound

**Proposition 9.1.** For a non-CM field $K$ and balanced windows: $c_1(K)\,n/\sqrt{\log n}\le D(M)\le c_2(K)\,n/\sqrt{\log n}$.

*Upper bound* [PROVED given an upper-bound sieve in $O_F$; this is phase 8 Prop. 2.1]: $D(M)\le\#\{\nu\in\mathfrak n_0\cap\mathsf E(2\mathsf B)$: no inert
prime divides $\nu$ to an odd power$\}\ll\mathrm{vol}\,\mathsf E(2\mathsf B)/\sqrt{\log}$.

*Lower bound* [PROVED given NC-A, the count of norms of $\mathfrak a$ in signed boxes of $F\otimes\mathbb R$, which is not written].
Let $\Lambda=\{(\log|\sigma_\rho u|)_{\rho\ \rm non\text{-}Eucl}:u\in U^1\}$, a lattice in $\mathbb R^{l+s}$, and let $T_K$ be such that every cube of
side $T_K$ meets every translate of $\Lambda$ (e.g. $T_K=\sum_i\|b_i\|_\infty$ for a basis). Let $\nu=N(d)$, $d\in\mathfrak a$, with
$|\rho\nu|\le e^{-T_K}\,4R_\sigma R_{\sigma\tau}$ at every non-Euclidean place and $\rho\nu\le4R_\sigma^2$ at the Euclidean ones. Then $ud\in2\mathsf B$ for
some $u\in U^1$: the conditions $|\sigma(ud)|\le2R_\sigma$, $|\sigma\tau(ud)|\le2R_{\sigma\tau}$ say $\log|\sigma u|\in I_\rho$, an interval of length
$\log(4R_\sigma R_{\sigma\tau}/|\rho\nu|)\ge T_K$, and $u$ acts by a rotation at the Euclidean places. Every element of $\mathfrak a\cap2\mathsf B^\circ$ at distance
$\ge C_K$ from the boundary is a difference of two points of $M$. So $D(M)\ge\#\big(N(\mathfrak a)\cap\mathsf E_\eta\big)-o(n/\sqrt{\log n})$ with
$\mathsf E_\eta\subset\mathsf E(2\mathsf B)$ a box of volume $e^{-(l+s)T_K}\mathrm{vol}\,\mathsf E(2\mathsf B)$, and NC-A gives the count. $\square$

So the answer to the structural question is **no**: $D(M)\gg n/(\log n)^a$ with $a<\frac12$ does not hold; non-CM box sets
are few-distance sets at the scale $n/\sqrt{\log n}$ and only the constant can exclude them (phase 8, route R1, same
conclusion). The exponent bookkeeping is the CM one: $n$ points, norms in a box of $F$ of volume $\asymp n$, a
proportion $\asymp(\log n)^{-1/2}$ of the elements of that box are norms (half of the primes of $F$ are inert in $K$).

### 1.3 The limit constant and the realised fraction

**Claim 9.2** [PROOF SKETCH: needs NC-A, fibre equidistribution NC-F, and $r_*(\nu)\to\infty$ for almost all norms].
$D(M)\sim4^l16^s\,m_K\,n/\sqrt{\log n}$ for the full box set (phase 8 states this value as "limit $4m_K$", "$16m_K$").
The count of *all* norms of $\mathfrak a$ in $\mathsf E(2\mathsf B)$ is $\sim4^l16^sm_K\,n/\sqrt{\log n}$ by NC-A and the volume ratio of §1.1.
Whether such a norm is a distance of $M$ depends on $t_\rho=|\rho\nu|/(4R_\sigma R_{\sigma\tau})$:

- rank one ($l+s=1$, $U^1=\mu\langle u\rangle$, $\lambda=|\sigma u|>1$): **if $t<1/\lambda$ the norm is realised** [PROVED, the argument of
  Prop. 9.1 with $T_K=\log\lambda$]; if $t\ge1/\lambda$ one orbit is realised iff its position modulo $\log\lambda$ falls in a
  window of relative length $p(t)=\log(1/t)/\log\lambda$.
- for a symmetric window ($R_\sigma=R_{\sigma\tau}$), $\tau$ maps $\Phi_\nu\cap2\mathsf B$ to itself and exchanges the two real coordinates, so
  the orbits $U^1d$ and $U^1\tau d$ are realised together [PROVED]: the number of independent trials is $r_*(\nu)/2$.
- for almost all norms $r_*(\nu)\ge2^{\omega_{\rm split}(\nu)-C}\to\infty$ (Lemma G) and the orbit positions equidistribute (NC-F), so
  the realised fraction tends to 1; the norms with few split prime factors have relative density
  $(\log n)^{-1/2+o(1)}$, but at accessible sizes "few" is "most" [HEURISTIC for the rate].

[COMPUTED, `realized.log`: $K$ of $d_K=-507$, window disc $\times$ square, $\lambda=1.7221$, $4m_K=5.512$]

| $n$ | all norms in $\mathsf E(2\mathsf B)$, $\times\sqrt{\log n}/n$ | $D_2\sqrt{\log n}/n$ | realised | realised, $t\ge1/\lambda$ | mean $r_*$ |
|---|---|---|---|---|---|
| 1 435 | 5.287 | 4.248 | 0.8035 | 0.505 | 2.23 |
| 31 877 | 5.308 | 4.299 | 0.8100 | 0.530 | 2.64 |
| 370 323 | 5.335 | 4.345 | 0.8143 | 0.544 | 2.92 |
| 904 081 | 5.344 | 4.360 | 0.8160 | 0.549 | 3.01 |

Every one of the 772 261 norms with $t<1/\lambda$ at $n=904081$ is realised (as proved). For $t\ge1/\lambda$: norms with $r_*=1$
are realised with frequency $0.509$ (one-orbit prediction $p$: $0.476$), with $r_*=2$: $0.4586$ (prediction for one
independent orbit, by the $\tau$-pairing: $0.4585$), $r_*\in\{3,4\}$: $0.648$, $r_*\in[5,8]$: $0.795$, $r_*\in[9,16]$: $0.879$.
So: (i) the normalisation of $m_K$ at a Lorentzian place is confirmed to 3% (phase 8 had checked a complex place
only); (ii) the value $4.34$ of phase 8 is the product of $5.34$ (tending to $5.51$) and a realised fraction $0.81$
(tending to 1 too slowly to see); the one-orbit model alone would give the limit $4m_K(1-1/\lambda)/\log\lambda=4.25$, which
the data already exceed. **What phase 8 proved versus assumed:** proved: the formulas (1.1), (1.2) as identities
between the *defined* constant $m_K$ and field invariants, Theorems N1, N3 about that constant, and the upper bound
of Prop. 9.1. Assumed: that $m_K$ is a lower-bound constant for dense subsets (this is MS$_{\rm nc}$), and the
derivation of $\beta^{\rm nc}_K$ (NC-A). $m_K$ is **not** the asymptotic constant of any box set; it is the box constant
divided by $4^l16^s$ (the loss in E6's NK$_\infty^{\rm gen}$).

## 2. NC-C: lower bounds for $m_K$ in all degrees

### 2.1 Three inequalities

Put $\Psi_F=\sqrt{|d_F|}/\rho_F$, $t'(\mathfrak p)=\sqrt{N\mathfrak d_{\mathfrak p}}/(2(1-N\mathfrak p^{-1}))$ for $\mathfrak p$ ramified ($\ge1.299$, C4 Lemma 5.2),
$\iota=[O_K^\times:O_F^\times U^1]$, $\mathrm{Reg}^1=|\det(n_\rho\log|\sigma_\rho u_i|)|$ (phase 8 §1), $E_{\rm in}=\prod_{\rm inert}(1-N\mathfrak p^{-2})^{-1}\ge1$.

**Lemma 9.3 (class number form) [PROVED: algebra from phase 8 (1.2) and Lemma 1.1].**
$$m_K^2=\frac{2}{\pi w_K}\Big(\frac4\pi\Big)^e2^{-l}(2\pi)^{-s}\,A\,\Psi_F\,\frac{R_K}{R_F}
=\frac1{\pi w_K}\Big(\frac8\pi\Big)^e\pi^{-s}\,\frac A\iota\,\Psi_F\,\mathrm{Reg}^1,\qquad A=4^{1-r}E\sqrt{N\mathfrak d}\,\frac{h_K}{h_F}. \tag{2.1}$$
(From (1.2): $|d_F|/(h_FR_F)=2^{e+l-1}(2\pi)^s\Psi_F$; and $R_K/R_F=2^{e-1+l+s}\mathrm{Reg}^1/\iota$. For CM fields this is C4 Lemma 5.1.)

**Lemma 9.4 (Chevalley without loss) [PROVED given Chevalley's formula (Ch) in the form used in C4 Lemma 5.2].**
$h_K/h_F\ge\iota\,2^{r-1-l-s}$; hence $A/\iota\ge2^{1-l-s}\prod_{\rm ram}t'(\mathfrak p)\,E_{\rm in}$.
*Proof.* (Ch): $h_K\ge|\mathrm{Cl}_K^G|=h_F\,2^{r+e}/(2[O_F^\times:O_F^\times\cap NK^\times])$ ($r$ finite primes and the $e$ Euclidean real places
ramify). $O_F^\times\cap NK^\times\supset N(O_K^\times)\supset(O_F^\times)^2$, $[O_F^\times:(O_F^\times)^2]=2^{e+l+s}$, and $[N(O_K^\times):(O_F^\times)^2]=\iota$ because
$v\mapsto N(v)$ modulo squares has kernel $O_F^\times U^1$ (phase 8, proof of Lemma 1.1). So the index is $\le2^{e+l+s}/\iota$. $\square$
The index $\iota$ cancels, and with (2.1):
$$\boxed{\,m_K^2\ \ge\ \frac{2}{\pi w_K}\Big(\frac8\pi\Big)^e2^{-l}(2\pi)^{-s}\ \prod_{\rm ram}t'(\mathfrak p)\ \Psi_F\ \mathrm{Reg}^1\,} \tag{2.3}$$
(For CM fields, $l=s=0$, $\mathrm{Reg}^1=1$: C4 (5.1) with a factor 2 gained when $Q=1$.) Budget per place: $8/\pi$ Euclidean,
$\frac12$ Lorentzian, $\frac1{2\pi}$ complex, against $\Psi_F\mathrm{Reg}^1$. Small ramified primes cost nothing.

**Lemma 9.5 (residue bound without the discriminant) [PROVED given the classical monotonicity of $\xi_F$].**
For every number field $F$ with $r_1$ real and $r_2$ complex places:
$\rho_F\le2\sqrt{|d_F|}\,\pi^{-r_1}(2\pi)^{-r_2}\zeta_F(2)$, hence
$$\Psi_F\ \ge\ \frac12\Big(\frac6\pi\Big)^{r_1}\Big(\frac{72}{\pi^3}\Big)^{r_2}=\tfrac12\,(1.9099)^{r_1}(2.3221)^{r_2}.$$
*Proof.* $\xi_F(\sigma)=\sigma(\sigma-1)|d_F|^{\sigma/2}(\pi^{-\sigma/2}\Gamma(\sigma/2))^{r_1}((2\pi)^{-\sigma}\Gamma(\sigma))^{r_2}\zeta_F(\sigma)$ is entire of order 1,
real on $\mathbb R$, with all zeros in the critical strip and $\xi_F'/\xi_F(\sigma)=\sum_\varrho\mathrm{Re}\,(\sigma-\varrho)^{-1}\ge0$ for $\sigma\ge1$
(Hadamard product and the functional equation; this is the starting point of Stark's and Louboutin's residue
bounds [SOURCE-CLAIM for the reference, the fact is classical]). So $\xi_F(1)\le\xi_F(2)$:
$\sqrt{|d_F|}(2\pi)^{-r_2}\rho_F\le2|d_F|\pi^{-r_1}(2\pi)^{-2r_2}\zeta_F(2)$, and $\zeta_F(2)\le\zeta(2)^{g}$. $\square$
This replaces Louboutin's (L1) in (2.3) and is much better at small root discriminant, which is where phase 8 §3.4
was stuck (there: $1.39$ per real place at root discriminant 60; here $1.91$ for every field). At $\sigma=2$ no
discriminant bound (Odlyzko) is needed. [COMPUTED, `check_ineq.log`: $\Psi_F/$bound $\ge2.49$ on all fields tested.]

**Lemma 9.6 (relative discriminant inequality) [PROVED].** For $u\in U^1$, $u^2\ne1$, with $a_\rho=\log|\sigma_\rho u|$:
$$\prod_{\rm Lor}2\sinh|a_\rho|\ \prod_{\rm cx}(2\cosh a_\rho)^2\ \ge\ \frac{\sqrt{N\mathfrak d}}{\prod_{\rm Eucl}|2\sin\vartheta_\rho|}\ \ge\ 2^{-e}\sqrt{N\mathfrak d}\ \ge2^{-e}.$$
*Proof.* $u\notin F$ (else $u=\tau u=u^{-1}$), so $O_F[u]$ is an order of $K$ over $O_F$ with discriminant
$x=(u-\tau u)^2=(u-u^{-1})^2\in O_F$, and $\mathfrak d\mid xO_F$. Hence $|N_{F/\mathbb Q}x|\ge N\mathfrak d$. At a Euclidean place
$\sigma u=e^{i\vartheta}$, $|\rho x|=4\sin^2\vartheta$; at a Lorentzian place $\sigma u=\pm e^{a}$, $\rho x=4\sinh^2a$; at a complex place (counted
twice in the norm) $|\rho x|=|\mu-\mu^{-1}|^2\le(2\cosh a)^2$, $\mu=\sigma u$. $\square$

**Proposition 9.7 (elementary lower bound for $\mathrm{Reg}^1$, $l\ge1$) [PROVED].** With $\kappa=2^{-e}\sqrt{N\mathfrak d}$ and any $c>0$:
$$\mathrm{Reg}^1\ \ge\ \frac{(2c)^s}{l!}\Big(l\,\mathrm{arsinh}\Big(\tfrac12\big(\kappa\,(2\cosh c)^{-2s}\big)^{1/l}\Big)\Big)^{l};\qquad s=0:\quad \mathrm{Reg}^1\ge\frac{\big(l\,\mathrm{arsinh}(\kappa^{1/l}/2)\big)^l}{l!}.$$
*Proof.* $\mathrm{Reg}^1=2^s\mathrm{covol}(\Lambda)$. The body $\{\sum_{\rm Lor}|a_\rho|\le S,\ |a_\rho|\le c\ ({\rm cx})\}$ is convex, symmetric, of volume
$(2S)^l(2c)^s/l!$. On it $\prod_{\rm Lor}2\sinh|a_\rho|\le(2\sinh(S/l))^l$ ($\log\sinh$ is concave) and $2\cosh a_\rho\le2\cosh c$. If
$(2\sinh(S/l))^l(2\cosh c)^{2s}<\kappa$ the body contains no nonzero point of $\Lambda$ by Lemma 9.6 (a nonzero point of $\Lambda$
comes from a non-torsion $u$), so its volume is $\le2^{l+s}\mathrm{covol}(\Lambda)$ (Minkowski). Let $S$ increase to the limit. $\square$
[COMPUTED, `check_ineq.log`: on the 293 fields with $s=0$ tested, $\mathrm{Reg}^1/$bound $\ge1.02$; the bound is nearly attained.]
This is a Garza-type statement (height of a unit with many real conjugates); for $l=1$, $s=0$ it says that a Salem
number of degree $2g$ in $U^1$ is $\ge\exp\mathrm{arsinh}(2^{-g})$, far from Lehmer's conjecture and sufficient here.

### 2.2 Theorem N9.2

> **Theorem N9.2.** Let $K$ be conjugation-stable, non-real, not CM, with $l\ge1$ Lorentzian places. Then
> $$m_K^2\ \ge\ B(e,l,s):=\frac1{2\pi}\Big(\frac8\pi\cdot\frac6\pi\Big)^e\Big(\frac3\pi\Big)^l\Big(\frac{72}{\pi^4}\Big)^s\ \sup_{c>0}\frac{c^s}{l!}\Big(l\,\mathrm{arsinh}\Big(\tfrac12\big(2^{-e}(2\cosh c)^{-2s}\big)^{1/l}\Big)\Big)^{l}
> \ \ge\ 0.0672\cdot(2.4317)^e\,(0.0827)^s .$$
> In particular **$m_K\ge0.983$ whenever $l\ge1$ and $e\ge3s+3$**, in every degree; for $F$ totally real: whenever
> $e\ge3$, or $e=2$ and $l\ge9$, or $e=1$ and $l\ge14$.
> [PROVED given: the analytic class number formula, Chevalley's formula (Ch), monotonicity of $\xi_F$, phase 8
> Lemma 1.1. No bound for an $L$-value, no discriminant bound, no computation.]

*Proof.* $l\ge1$ gives a real embedding of $K$, so $w_K=2$. (2.3) with $\prod t'\ge1$, Lemma 9.5 ($r_1=e+l$, $r_2=s$) and
Prop. 9.7 ($\kappa\ge2^{-e}$; the bound is increasing in $\kappa$):
$m_K^2\ge\frac1\pi(\frac8\pi)^e2^{-l}(2\pi)^{-s}\cdot\frac12(\frac6\pi)^{e+l}(\frac{72}{\pi^3})^s\cdot\mathrm{Reg}^1$, which is $B$. For the closed form:
$\mathrm{arsinh}(x)\ge0.9624\,x$ for $0<x\le\frac12$, so $B\ge\frac1{2\pi}(\frac{24}{\pi^2})^e\,[0.4595^l\,l^l/l!]\,[0.7392\,c/(2\cosh c)^2]^s$; the first bracket
is $\ge0.4223$ (its minimum, at $l=2$; it is $\ge e^{l-1}0.4595^l/\sqrt l$, increasing for $l\ge3$), the second is $0.0827$ at
$c=0.77$. For $e=3s+3$: $0.0672\cdot14.379\cdot(14.379\cdot0.0827)^s\ge0.9664$. The cases $e\le2$, $s=0$: exact values of $B$
(`bound_table.log`, computed for $l\le399$; beyond that the closed form, which is increasing in $l$): $B(1,l,0)\ge0.9467$ iff $l\ge14$,
$B(2,l,0)\ge0.9467$ iff $l\ge9$. $\square$

[COMPUTED, `check_ineq.log`] On 415 non-CM fields of degree 4 to 10 (13 signatures) the identity (2.1), Lemma 9.4,
inequality (2.3) (largest ratio rhs/$m_K^2$: $0.995$), Lemma 9.5 and Prop. 9.7 all hold. Class groups by `bnfinit`
without certification; $E$ truncated at primes $\le3000$. The script reproduces $m_K=1.3780$ ($d_K=-507$) and $1.1652$.

**Corollary [PROVED given the same].** With Theorems N1, N3 of phase 8: every non-CM $K$ with $F$ totally real and
$m_K<0.973$ has signature $(e,l)$ in the finite list $\{(1,l):3\le l\le13\}\cup\{(2,l):2\le l\le8\}$ (18 signatures,
degrees 8 to 28), and for each signature there are finitely many such fields (phase 8 Prop. N2). For the weaker
threshold $0.783$: $(1,l)$, $3\le l\le11$, and $(2,l)$, $2\le l\le5$.

### 2.3 What is not covered, and why

1. **$l=0$** ($F$ not totally real, all real places Euclidean; contains both minimal sextic fields). Lemma 9.6 is empty
   ($2\cosh\ge2$): a unit of $U^1$ may have absolute value 1 at some complex places. (2.3) and Lemma 9.5 give
   $m_K^2\ge\frac1{\pi w_K}(4.863)^e(0.3696)^s\,\mathrm{Reg}^1$ [PROVED], and $\mathrm{Reg}^1\ge\delta^s/s!$ where $\delta$ is a lower bound for
   $\log M(u)$, $u\in U^1$ non-torsion (Minkowski for the $\ell^1$ ball) [PROVED]. With Dobrowolski in Voutier's form
   $\log M\ge\frac14(\log\log d/\log d)^3$, $d=2g$ [SOURCE-CLAIM, from memory, not checked], this proves NC-C for $l=0$ when
   $s\le c\,e/\log\log e$; for $s=1$ roughly $e\ge9$ (using $w_K\le8g^2$) [PROOF SKETCH, constants not verified].
   For $s$ comparable to $e$ nothing is known to me.
2. **$l\ge1$, $e\le3s+2$, $l<l_0(e,s)$** (`bound_table.log`: $l_0(1,1)=26$, $l_0(5,1)=7$, $l_0(8,2)=6$, ...).
3. The 18 signatures of the Corollary: finite computations, far out of reach of the enumeration used for sextics.

**The obstruction.** For $l=0$, $s=1$ the quantity $\mathrm{Reg}^1=\log M(u)$ is the Mahler measure of a reciprocal unit with
exactly four conjugates off the unit circle; for $l=1$, $s=0$ it is the logarithm of a Salem number. A lower bound
uniform in the degree is Lehmer's problem in its hard (reciprocal) case. NC-C does not need uniformity: it needs
$\mathrm{Reg}^1\ge C^{-e}C'^{\,l+s}$ with $C<4.86$ and $C'>1.05$ (Lorentzian), $C'>2.71$ (complex); Prop. 9.7 gives $C=2$ and, for large $l$, $C'=e\cdot0.481=1.31$ at Lorentzian places. Lemma 9.6 gives this at Lorentzian
places because real conjugates of $u-u^{-1}$ are forced away from 0 by the relative discriminant; at complex places
of $F$ there is no such forcing, and I know no substitute. A Friedman–Skoruppa bound for relative regulators is
exponentially small for relative degree 2, as far as I remember the statement [SOURCE-CLAIM, not read].
Under GRH an explicit-formula bound for $L(1,\chi)/\rho_F$ (few small inert primes are possible at small root
discriminant) looks sufficient for large degree [HEURISTIC, as in phase 8; not worked out].
**Exact reduction:** NC-C $\Leftarrow$ for every non-CM $K$ outside Theorem N9.2, N1, N3:
$\mathrm{Reg}^1\,\Psi_F\prod t'(\mathfrak p)\ \ge\ 0.9467\,\frac{\pi w_K}2\,(\pi/8)^e2^l(2\pi)^s$.

## 3. MS$_{\rm nc}$

### 3.1 Statement  [CONJECTURE with proof plan; identical to phase 8 §3.5]

> **MS$_{\rm nc}$.** $K$ conjugation-stable, non-real, not CM; $\mathfrak a$ a fractional ideal; $\delta,\tau_0>0$. There is $n_1$ such that for
> all radii $R_\sigma=R_{\bar\sigma}$ and all $S\subset\mathfrak a\cap\mathsf B$ with $|S|\ge\max(n_1,\delta\,\mathrm{vol}\,\mathsf B/\mathrm{covol}\,\mathfrak a)$:
> $D(S)\ge(1-\tau_0)\,m_K\,|S|/\sqrt{\log|S|}$.

It gives MS$^*(K,\kappa)$ for $\kappa<m_K$. The radii at $\sigma$ and $\sigma\tau$ may differ; multiplying by a unit of $U^1$ makes them
equal up to a bounded factor, and the statement is invariant.

### 3.2 The multiplicity function  [PROVED unless tagged]

$r_{\mathsf B}(\nu)=\#\{z\in\mathfrak a\cap\mathsf B:N(z)=\nu\}=\sum_{\text{orbits }U^1d\subset\Phi_\nu}|U^1d\cap\mathsf B|$, with $r_*(\nu)=|\Phi_\nu/U^1|$ orbits.
- One orbit: $|U^1d\cap\mathsf B|=|\mu_K|\cdot\#\{\Lambda$-points in a box of sides $\ell_\rho(\nu)=\log(R_\sigma R_{\sigma\tau}/|\rho\nu|)\}$; in rank one it is
  $|\mu_K|\lfloor\ell/\log\lambda\rfloor$ or $|\mu_K|\lceil\ell/\log\lambda\rceil$; in general $\prod_\rho\ell_\rho/\mathrm{covol}(\Lambda)+O(\sum$ lower-dimensional terms$)$.
  It is **bounded** on $\{|\rho\nu|\ge\eta R_\sigma R_{\sigma\tau}\}$, **zero** for some orbits when $\ell_\rho<T_K$, and $\ge1$ for every orbit when all
  $\ell_\rho\ge T_K$. So each distance is realised by infinitely many lattice vectors (infinitely many directions in the
  physical plane: $U^1$ rotates by angles of infinite order), of which $\asymp r_*(\nu)\prod_\rho(1+\ell_\rho(\nu))$ lie in the box.
- The elements of $\mathfrak a\cap\mathsf B$ with $|\rho N(z)|\le\eta R_\sigma R_{\sigma\tau}$ at a given non-Euclidean place are a proportion
  $\eta(1+\log(1/\eta))$ of $\mathfrak a\cap\mathsf B$ (area of $\{|xy|\le\eta\}$ in the unit square), and their norms are a proportion $\ll\eta$
  of all norms [the second given the sieve]. So the long truncated orbits carry $O(\eta\log(1/\eta))$ of the pairs:
  the order of constants $c'\to\eta\to\varepsilon$ of phase 8 §3.5 item 4 is right.
- Energy [HEURISTIC + COMPUTED]: $\sum_\nu r_{\mathsf B}(\nu)^2\approx\sum_\nu r_*(\nu)^2\prod_\rho(1+\ell_\rho)^2$, and $\int_0^1(1+\log(1/t))^2dt<\infty$, so the energy has
  the CM order $n\log n$ with a different constant. `realized.log`: $\sum r_{2\mathsf B}^2/(|2\mathsf B|\log|2\mathsf B|)=1.58,\,1.55,\,1.53$ at
  $|2\mathsf B|=2\cdot10^4,\,5\cdot10^5,\,1.4\cdot10^7$ (slowly decreasing; the data do not separate $N\log N$ from $N(\log N)^{0.94}$).
  **The second moment is not where non-CM fields differ.** As in the CM case it gives only $D\gg n/\log n$.
- $\tau$-pairing: for $R_\sigma=R_{\sigma\tau}$ the map $\tau$ preserves $\Phi_\nu\cap\mathsf B$ and pairs the orbits $U^1d$, $U^1\tau d$ (equal iff the ideal
  $(d)$ is $\tau$-stable up to $U^1$). Confirmed in §1.3 (norms with $r_*=2$ behave as one orbit).

### 3.3 Which steps of D7 transfer

| D7 step | non-CM | status |
|---|---|---|
| Lemma 2.1 (fibres finite) | **fails**; replaced by "finite union of $U^1$-orbits", $r_*(\nu)$ | [PROVED, D7 §8.2] |
| Lemma 2.2, Lemma G, Lemma 2.4 | verbatim with $r_*$ and representatives modulo $U^1$ | [PROVED, D7 §8.2, rechecked in phase 8] |
| $T_\nu=\int\lvert\hat1_S\rvert^2S_\nu$ | truncated fibre sum $S^{3\mathsf B}_\nu$; the smoothed main term needs no cut-off | [PROVED identity] |
| Theorem E, Lemma R (minor arcs) | weight $1/r_*(N(y))$; windows with interval factors (Fourier decay $\lvert\eta R\rvert^{-1}$); frequencies paired through $\tau$ | [NOT WRITTEN]; no obstruction seen; D7 §4 is itself a draft |
| Prop. F (fibre equidistribution) | on the compact group $\Gamma_{\rm nc}=(K^1_{\mathbb R}\times\prod_vO^1_v)/U^1$; compact because $\mathrm{rank}\,U^1=l+s=\dim$ of the non-compact part of $K^1_{\mathbb R}$ [PROVED]; characters are Grössencharacters of $K$ with factors $\mathrm{sgn}^a\lvert x\rvert^{it}$ at real places, trivial on all units, so Hecke applies | [NOT WRITTEN]; valid only for $\lvert\rho\nu\rvert\ge\eta R_\sigma R_{\sigma\tau}$, the rest handled by §3.2 |
| Lemma T (types), NC-A | count of norms in signed boxes, constant $\beta^{\rm nc}_K$; lower bound only | [NOT WRITTEN]; normalisation confirmed numerically (§1.3, and phase 8 at a complex place) |
| Prop. N (Kneser at infinity) | E6 NK$_\infty^{\rm gen}$ with $(\frac4\pi)^e(\frac12)^l(\frac1\pi)^s$ | [PROVED in E6, audited] |
| §6 assembly | unchanged; MS$_{\rm CM}$'s Steps 0, 1, 3 are not written for $g\ge2$ either | [PROOF-DRAFT inherited] |

**Where the infinite group $U^1$ could have hurt, and does not.** (a) Infinitely many units of relative norm 1 give
infinitely many "rotations" $z\mapsto uz$ of the lattice; only those with $|\log|\sigma u||\le A+T+O(1)$ map a positive
proportion of the box into itself (phase 8 §2), boundedly many. (b) Equidistribution is needed modulo $U^1$ only, on
a compact quotient. (c) An admissible norm can fail to be a distance of the *full* box (§1.3), which never happens
for CM fields; for the lower bound this is harmless because NK$_\infty^{\rm gen}$ already discards the edge of the image
box, but it means **the sharp constant for subsets of non-CM boxes is not $m_K$ and no equality case is claimed**.
I did not find a step that fails. I did not write any of the three missing lemmas.

## 4. State of the hole after this pass

> **Conditional statement (replaces phase 8 §6).** Assume Price (A), (B$'$), (C$_\theta$), MS$_{\rm CM}$ and MS$_{\rm nc}$. For $c<0.8757$,
> every large $P$ with $D(P)\le c\,n/\sqrt{\log2n}$ has $K(P)=\mathbb Q(\sqrt{-3})$, or $K(P)$ is non-CM of degree $\ge8$ with
> $m_{K(P)}<0.973$ and signature **not** in $\{l\ge1,\ e\ge3s+3\}$; if $F$ is totally real the signature is one of 18.
> No such field is known.

Open, in order: (1) the three lemmas of MS$_{\rm nc}$ (NC-A, NC-F, E$_{\rm nc}$); (2) NC-C for $l=0$ and for $e\le3s+2$: needs
a lower bound for relative regulators at complex places of $F$, or GRH; (3) the 18 totally real signatures (finite).
To check first if someone reviews this note: Lemma 9.4 (the index bookkeeping), Lemma 9.5 (normalisation of $\xi_F$
at complex places), and the Minkowski step of Prop. 9.7.

## 5. Files (`../code/N/phase9/`)

- `realized.py`, `realized.log`: quartic field $d_K=-507$; all norms in the image box, realised norms, $r_*$, energy.
  (The first run used the wrong conjugate of $t$ and was discarded; the fixed script is the one kept.)
- `check_ineq.gp`, `check_ineq.log`: (2.1), Lemma 9.4, (2.3), Lemma 9.5, Prop. 9.7 on 415 fields. Run:
  `gp -q -s 2G check_ineq.gp < /dev/null`.
- `bound_table.py`, `bound_table.log`: $B(e,l,s)$ and the signatures not covered, $s\le3$.
