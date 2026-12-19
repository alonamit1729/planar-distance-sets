# N, phase 13: NC-C, the remaining signatures

Investigator N (resumed after an interruption), 19 Dec 2026. Nothing here was read by a second person.
Scripts and logs: `../code/N/phase13b/`. Notation as in `N-phase8-non-cm.md`, `N-phase9-non-cm.md`:
$K=F(\sqrt{-q})$, $(e,l,s)$, $U^1$, $\mathrm{Reg}^1$, $\Psi_F=\sqrt{|d_F|}/\rho_F$, $t'(\mathfrak p)$, thresholds $m_K^2\ge0.9467$ ($m_K\ge0.973$)
and $m_K^2>0.6127$ ($m_K>0.783$). Tags: [PROVED], [PROVED given ...], [SKETCH], [HEURISTIC], [COMPUTED], [OPEN],
[SOURCE-CLAIM] = cited from memory, not checked.

Status: final for this pass. Section 1 reconstructs the interrupted run; sections 2 to 5 are new.

## 0. Summary

**Main result.**

> **Theorem 13.A (NC-C for totally real $F$).** Let $K$ be conjugation-stable, non-real, non-CM, with $F=K\cap\mathbb R$
> totally real ($s=0$). Then $m_K\ge0.973$ ($m_K^2\ge0.9467$). **All 18 signatures left by phase 9 are settled.**

Status: [PROVED given: phase 9 (2.3) and Lemma 9.5 (audited); Theorems N1, N3 of phase 8 for $(1,1)$, $(1,2)$;
the LP certificates of section 2 (double precision, cell-by-cell, not interval arithmetic); for $(1,3)$, $(1,4)$,
$(1,5)$ the complete lists of totally real quartic, quintic, sextic fields with $d_F\le3\cdot10^6$, $8\cdot10^6$,
$1.5\cdot10^7$ (`nflist`; Hunter's theorem, cited from memory).] Proof by signature:

| signature | bound for $m_K^2$ | ingredients |
|---|---|---|
| $e\ge3$; $(2,l)$, $l\ge9$; $(1,l)$, $l\ge14$ | $\ge0.9467$ | Theorem N9.2 |
| $(2,l)$, $1\le l\le8$ | $\ge0.9646$ (at $l=2$) | Theorem 13b.2 (sign sublattice + certified auxiliary functions); nothing else |
| $(1,l)$, $7\le l\le13$ | $\ge1.0295$ | Theorem 13b.2 |
| $(1,6)$ | $\ge1.030$ | 13b.2 + Lemma C (a finite prime ramifies when $e$ is odd) |
| $(1,5)$ | $\ge0.956$ | 13b.2 + Lemma C + Lemma D (cosets mod the ramified prime) + Lemma 13b.5 (sextic $\Psi_F$) |
| $(1,4)$ | $\ge0.9726$ | 13b.2 + Lemma C + Lemma 13b.3 (quintic $\Psi_F\ge18.97$) |
| $(1,3)$ | $\ge1.372$ | 13b.2 + Lemma C + quartic $\Psi_F\ge16.38$ |
| $(1,1)$, $(1,2)$ | $1.3780^2$, $1.1549^2$ | Theorems N1, N3 (phase 8) |

For the weak threshold $m_K>0.783$ no enumeration of quintic or sextic fields is needed: $(1,4)$: $0.6515$,
$(1,5)$: $0.805$ (Theorem 13b.2 + Lemma C only); only $(1,3)$ uses the quartic list.

**Other results.**

- **Theorem 13b.1** [PROVED]: for $l\ge1$, $m_K^2\ge0.1344\cdot2.4317^e\cdot0.15925^s$; so $m_K\ge0.973$ for
  $l\ge1$, $e\ge2.068s+2.2$ (was: $e\ge3s+3$), $m_K>0.783$ for $l\ge1$, $e\ge2.068s+1.71$.
- **Proposition 13b.4** [PROVED given Boyd's tables and Voutier's bound, both from memory]: $l=0$, $s=1$:
  $m_K\ge0.973$ for $e\ge5$; for $e=4$ unless $w_K=18$ (and $m_K>0.783$ always); for $e=3$ if $w_K=2$.
- **Question 1** (section 4): $L(1,\chi)$ enters from below, $\rho_F$ from above; a lower bound for $\mathrm{Reg}^1$
  (or for $L(1,\chi)$) cannot be avoided, but it is needed only in the exponential form $C^{-e}C_1^lC_2^s$, and the
  auxiliary-function method gives it at Lorentzian places. At complex places of $F$ no auxiliary function works
  (capacity of $[-2,2]$ is 1): that is the whole obstruction. **Question 2**: Zimmert-type absolute bounds for
  $R_K$ fail genuinely (wrong direction in $d_F$), not only by constants.

**What remains open** (NC-C):
1. $l=0$, $s\ge2$ with $e\lesssim1.78s+0.63\log s!$; $l=0$, $s=1$: $e=2$ (octic $K$, $F$ quartic of signature $(2,1)$),
   $e=3$ with $w_K\in\{4,6\}$, $e=4$ with $w_K=18$ (strong threshold only). The three small cases are finite
   computations (by (1.3) for mixed signature, $\Psi_F\to\infty$ with $d_F$); not done.
2. $l\ge1$, $s\ge1$, $e<2.068s+2.2$, $l$ small (for $s=1$: $e=1$, $l\le19$; $e=2$, $l\le14$; $e=3$, $l\le9$; $e=4$, $l\le3$).
   The method of section 2 applies after adding the complex places to the LP; not run.
3. Nothing for $s=0$.

**A reviewer should look first at:** (i) Lemma C (2.2) and Lemma D with the packing lemma (2.3): short, new, and
the $(1,4)$, $(1,5)$, $(1,6)$ rows depend on them; (ii) the admissibility rule for auxiliary polynomials (1.2) and
`certify()` in `aux_part.py` (not interval arithmetic; margins: $(2,2)$ 1.9%, $(1,5)$ 1.0%, $(1,4)$ 2.7%);
(iii) completeness of the Hunter searches (statement of Hunter's theorem from memory; counts 414/1077 quintic fields
below $10^6$/$2\cdot10^6$ and the smallest discriminants should be compared with published tables), and the
claim that 6T1 to 6T11, 6T13 are exactly the imprimitive sextic groups; (iv) Theorem N3 (sextic $K$) is still
only "claimed by enumeration" and carries $(1,2)$.

## 1. Recovered from the interrupted run (no notes were left; reconstructed from the scripts and logs)

The interrupted run left `sign_table.py/.log`, `aux_lp.py/.log`, `aux_e1_a.log`, `aux_e1_b.log`, `aux_e2.log`,
`quartic_psi.gp/.log`. I reread the code, reconstructed the statements, and checked the proofs below myself.

### 1.1 Theorem 13b.1 (sign sublattice), all signatures with $l\ge1$  [PROVED given what Theorem N9.2 is given]

Let $U^1_+=\{u\in U^1:\sigma_\rho(u)>0$ at every Lorentzian place $\rho\}$ and $\Lambda_+\subset\Lambda$ its logarithmic lattice
($\Lambda=\{(\log|\sigma_\rho u|)_{\rho\ \text{non-Eucl}}\}$).

*Lemma A.* $[\Lambda:\Lambda_+]\le2^{l-1}$. *Proof.* The sign map $U^1\to\{\pm1\}^l$ has kernel $U^1_+$, and $-1\in U^1$ has
image $(-1,\dots,-1)\ne1$ and trivial logarithm. So $\Lambda/\Lambda_+$ is a quotient of $\{\pm1\}^l/\langle(-1,\dots,-1)\rangle$. $\square$

*Lemma B.* For $u\in U^1_+$, $u\ne1$, with $a_\rho=\log|\sigma_\rho u|$:
$\prod_{\rm Lor}2\sinh\frac{|a_\rho|}2\ \prod_{\rm cx}\big(2\cosh\frac{a_\rho}2\big)^2\ \ge\ 2^{-e}$.
*Proof.* $t=u+u^{-1}\in O_F$ and $t-2=(u-1)^2/u\ne0$, so $|N_{F/\mathbb Q}(t-2)|\ge1$. At a Euclidean place
$|\rho(t-2)|=4\sin^2(\vartheta/2)\le4$; at a Lorentzian place ($\sigma u=e^{a}>0$) $\rho(t-2)=4\sinh^2(a/2)$; at a complex place,
$|\rho(t-2)|=|\mu-1|^2/|\mu|\le(|\mu|^{1/2}+|\mu|^{-1/2})^2=(2\cosh(a/2))^2$, counted twice. Take square roots. $\square$

*Theorem 13b.1.* For $l\ge1$:
$$m_K^2\ \ge\ B_2(e,l,s):=\frac1{2\pi}\Big(\frac{48}{\pi^2}\Big)^e\Big(\frac3\pi\Big)^l\Big(\frac{72}{\pi^4}\Big)^s\cdot2\,\sup_{c>0}\frac{c^s}{l!}\Big(l\,\mathrm{arsinh}\Big(\tfrac12\big(2^{-e}(2\cosh\tfrac c2)^{-2s}\big)^{1/l}\Big)\Big)^l .$$
*Proof.* As Prop. 9.7, for $\Lambda_+$ and the body $\{\sum_{\rm Lor}|a_\rho|\le S,\ |a_\rho|\le c\}$ of volume $(2S)^l(2c)^s/l!$: on it
$\prod2\sinh(|a_\rho|/2)\le(2\sinh(S/2l))^l$, so if $(2\sinh(S/2l))^l(2\cosh(c/2))^{2s}<2^{-e}$ the body has no nonzero point of
$\Lambda_+$ and $\mathrm{covol}(\Lambda_+)\ge S^lc^s/l!$. With Lemma A, $\mathrm{Reg}^1=2^s\mathrm{covol}(\Lambda)\ge2^s2^{1-l}S^lc^s/l!=2\,(2c)^s(S/2)^l/l!$,
$S/2=l\,\mathrm{arsinh}(\dots)$. Insert in (2.3) of phase 9 with Lemma 9.5, $w_K=2$. $\square$

Compared with $B$ of Theorem N9.2: a factor $2$, and the range of $c$ doubled (factor $2^s$).
Closed form (as in N9.2, $\mathrm{arsinh}\,x\ge0.9624x$ on $[0,\frac12]$, $0.4595^ll^l/l!\ge0.4223$,
$\max_c0.7392\,c/(2\cosh(c/2))^2=0.15925$ at $c=1.54$):
$$m_K^2\ \ge\ 0.1344\cdot(2.4317)^e\,(0.15925)^s\qquad(l\ge1).$$
So **$m_K\ge0.973$ whenever $l\ge1$ and $e\ge2.068\,s+2.20$, and $m_K>0.783$ whenever $l\ge1$ and $e\ge2.068\,s+1.71$**
(solve $0.1344\cdot2.4317^e0.15925^s\ge0.9467$, resp. $0.6127$). [COMPUTED, `sign_table.log`: exact $B_2$ for $s\le4$:
all $l$ covered at $0.9467$ for $e\ge3,5,7,9,11$ ($s=0,\dots,4$); at $0.6127$ for $e\ge2,4,6,8,10$.]
This replaces "$e\ge3s+3$" of N9.2.

### 1.2 Auxiliary functions for $s=0$ (the interrupted LP)

Idea (Smyth's method for the trace problem, applied to $t=u+u^{-1}$). $F$ totally real, $u\in U^1$ non-torsion,
$t=u+u^{-1}\in O_F$; $t_i\in(-2,2)$ at the $e$ Euclidean places, $|t_j|>2$ at the $l$ Lorentzian ones,
$a_j=\mathrm{arcosh}(|t_j|/2)$. For $P\in\mathbb Z[x]$ with $P(t)\ne0$: $\prod_i|P(t_i)|\prod_j|P(t_j)|\ge1$. If $c_k\ge0$,
$f=\sum_kc_k\log|P_k|$ and
$$\mathrm{arcosh}(|x|/2)-f(x)\ge m\ \ (|x|>2),\qquad f(y)\le M\ \ (y\in[-2,2]),$$
then $\sum_ja_j\ge lm-eM$ for every nonzero point of $\Lambda$; with $x>2$ only, the same for $\Lambda_+$. Then Minkowski for
the $\ell^1$ ball: $\mathrm{Reg}^1=\mathrm{covol}(\Lambda)\ge\max\big(S_{\rm all}^l,\ 2(S_+/2)^l\big)/l!$.

When may $P$ vanish at $t$? $\mathbb Q(t)\subset F$ has degree $g/k$, and a place of $\mathbb Q(t)$ where $|t|<2$ has all its $k$
extensions Euclidean (at a Lorentzian place $|t|>2$ because $u\ne\pm1$), so $k\mid e$ and $k\mid l$. So the minimal
polynomial of $t$ has degree $g/k$, $k\mid\gcd(e,l)$, exactly $e/k$ roots in $(-2,2)$ and $l/k\ge1$ roots outside $[-2,2]$.
**Any irreducible $P$ which is not of this shape is admissible**; in particular every irreducible $P$ with all roots
in $[-2,2]$, and every irreducible $P$ of degree $<g/\gcd(e,l)$. [PROVED]

The old logs (uniform bound $M$ on all of $[-2,2]$, checked on a fine grid only) gave: covered at $0.9467$:
$(1,l)$, $l\ge7$; $(2,l)$, $l\ge4$; at $0.6127$: $(1,l)$, $l\ge5$, $(2,l)$ all $l$. [COMPUTED, not certified]
They are superseded by section 2.

### 1.3 $\Psi_F$ for totally real quartic $F$  [COMPUTED, `quartic_psi.log`; completeness of `nflist` assumed]

$\xi_F(1)\le\xi_F(\sigma)$ for $\sigma\ge1$ (the monotonicity used in Lemma 9.5) gives, for $F$ totally real of degree $g$,
$$\Psi_F\ \ge\ \frac{d_F^{\,1-\sigma/2}}{\sigma(\sigma-1)\,\gamma(\sigma)^g\,\zeta_F(\sigma)},\qquad\gamma(\sigma)=\pi^{-\sigma/2}\Gamma(\sigma/2),\quad\zeta_F(\sigma)\le\zeta(\sigma)^g. \tag{1.3}$$
(Lemma 9.5 is $\sigma=2$.) For $g=4$: the right side at $d_F\ge3\cdot10^6$ is $\ge16.38$ (best of $\sigma\in\{2,1.8,1.65,1.5,1.4\}$), and for
each of the 45 007 totally real quartic fields with $d_F\le3\cdot10^6$ (`nflist`, groups $C_4,V_4,D_4,A_4,S_4$), (1.3) with
the true Euler factors at $p\le60$ gives $\ge52.78$. **So $\Psi_F\ge16.38$ for every totally real quartic field**
(Lemma 9.5 gave $6.65$).

## 2. New in the resumed run: certified auxiliary functions, forced ramification, cosets  ($s=0$)

Script `aux_part.py` (replaces `aux_lp.py`): larger pool (all irreducible monic integer polynomials of degree
$\le3$ with real roots in $[-2.5,7]$, cubics in $[-2.5,5]$, filtered by the admissibility rule of 1.2), LP on a grid,
then a **certificate**: coefficients rounded down to 5 decimals and the two inequalities re-proved cell by cell
(600 001 geometric cells on $2<x\le400$ and $2\cdot10^5$ cells per unit on $[-2,2]$, on each cell
$|P(x)|\le|P(\mathrm{mid})|+\frac h2\max|P'|$; for $x\ge400$: $\mathrm{arcosh}(x/2)\ge\log x+\log(1-2/x^2)$ and
$\log|P(x)|\le\deg P\,(\log x+\log(1+\varrho/x))$, $\varrho$ the Cauchy root bound; margin $10^{-9}$ for rounding).
The certificates (polynomials, coefficients, $m$, $M$) are in `cert_<e>_<l>_<mode>_N1_D<D><variant>.json`.
Status of each number below: [COMPUTED, certified in double precision; not interval arithmetic].

### 2.1 Theorem 13b.2 (plain bounds)

For $F$ totally real, $u\in U^1_+$ non-torsion: $\sum_ja_j\ge S_+(e,l)$, hence
$\mathrm{Reg}^1\ge2(S_+/2)^l/l!$ (Lemma A + Minkowski for the $\ell^1$ ball) and, by (2.3) of phase 9 and Lemma 9.5,
$$m_K^2\ \ge\ \Big[\frac1{2\pi}\Big(\frac{48}{\pi^2}\Big)^e\Big(\frac3\pi\Big)^l\Big]\cdot\prod_{\rm ram}t'(\mathfrak p)\cdot\frac{2(S_+/2)^l}{l!}=:\ \prod t'(\mathfrak p)\cdot B_3(e,l).$$

| $(e,l)$ | $S_+$ certified | $B_3(e,l)$ | | $(e,l)$ | $S_+$ | $B_3$ |
|---|---|---|---|---|---|---|
| (1,1) | 0.5301 | 0.3918 | | (2,1) | 0.3067 | **1.1024** |
| (1,2) |  | 0.3867 | | (2,2) | 1.0602 | **0.9646** |
| (1,3) | 2.4810 | 0.4289 | | (2,3) | 1.9977 | **1.0889** |
| (1,4) | 3.4973 | 0.5015 | | (2,4) |  | **1.2529** |
| (1,5) | 4.5435 | 0.6198 | | (2,5) |  | 1.5174 |
| (1,6) | 5.6084 | 0.7928 | | (2,6) |  | 1.8494 |
| (1,7) |  | **1.0295** | | (2,7) |  | 2.2804 |
| (1,8) ... (1,13) |  | 1.35, 1.78, 2.36, 3.14, 4.19, 5.62 | | (2,8) |  | 2.8896 |

(logs: `part_e1_D3.log` (lines "plus"), `part_e1_plain.log`, `part_e2_D1.log`, `part_e2_l4-8.log`). The runs for
$(1,3)$ to $(1,6)$ were made with the option $N\mathfrak d\ge3$ (bonus on $x^2-4$), which is legitimate for $e=1$ by Lemma C
below; in the "plus" variant the bonus is not used by the optimum ($(1,4)$: same value $3.4973$ with and without).
Sanity check [COMPUTED by hand]: for $(2,1)$ the true minimum is attained by the sextic Salem number $1.4013$
($t$ a root of $x^3-4x-1$, $t_3=2.1149$, $a=0.3372$); the certified bound is $0.3067$. So the method is within 10%
of the truth there.

**Consequence: every signature $(2,l)$, $l\ge1$, is settled at the strong threshold: $m_K\ge\sqrt{0.9646}=0.982$.**
(For $l\ge9$ this was N9.2.) No discriminant bound, no enumeration.

### 2.2 Lemma C (forced ramification when $e$ is odd)  [PROVED]

If $e$ is odd, at least one finite prime of $F$ ramifies in $K$ ($r\ge1$), so $\prod t'(\mathfrak p)\ge1.299$.
*Proof.* Let $\chi=\prod_v\chi_v$ be the idele class character of $F$ attached to $K/F$. It is trivial on the
principal idele $-1$. $\chi_v(-1)=-1$ at a real place that ramifies (the $e$ Euclidean places), $=1$ at the other
infinite places, and $=1$ at every finite place unramified in $K$ (there $\chi_v$ is trivial on local units). So
$(-1)^e\prod_{\mathfrak p\ \rm ram}\chi_{\mathfrak p}(-1)=1$; with $r=0$ this forces $e$ even. $\square$
(Check: the quartic minimum $d_K=-507=-3\cdot13^2$ has $N\mathfrak d=3$.) Values of $t'$: $N\mathfrak p=3$: $1.299$; $5$: $1.397$;
$7$: $1.543$; $9$: $1.6875$; $11$: $1.824$; $N\mathfrak p$ even: $\ge2$ (wild ramification, $\mathfrak p^2\mid\mathfrak d$, so $\sqrt{N\mathfrak d_{\mathfrak p}}\ge N\mathfrak p$); two ramified primes: $\ge1.6875$.

So for $e=1$: $m_K^2\ge1.299\,B_3(1,l)$: **$(1,6)$ is settled at $0.973$ ($1.030$); $(1,4)$ is settled at $0.783$
($m_K^2\ge0.6515>0.6127$); $(1,5)$: $0.805$.**

### 2.3 Lemma D (ramified primes and $t\mp2$; two-radius packing)  [PROVED]

Let $\mathfrak p=\mathfrak P^2$ be ramified, $u\in U^1$. $\tau$ acts trivially on $O_K/\mathfrak P$, so $u\equiv\tau u=u^{-1}$, $u^2\equiv1$,
$u\equiv\pm1\pmod{\mathfrak P}$. If $u\equiv1$: $\mathfrak P^2\mid(u-1)^2$, so $\mathfrak p\mid t-2$ and $|N(t-2)|\ge N\mathfrak p$ (for $u\ne1$); if $u\equiv-1$:
$\mathfrak p\mid t+2$. In the auxiliary inequality this adds $c_{x-2}\log N\mathfrak p$ to the bound for the points of
$\Lambda_{++}=\{u\in U^1_+:u\equiv1\ (\mathfrak P)\}$, a sublattice of index $\le2$ of $\Lambda_+$ ($N\mathfrak p$ odd, one ramified prime).
Write $S_1$ for the resulting bound on $\Lambda_{++}\setminus0$ and $S_2=S_+$ for the bound on the other coset.

*Packing lemma.* $\Lambda'\subset\Lambda_+$ of index 2 in $\mathbb R^l$, nonzero points of $\Lambda'$ of $\ell^1$ norm $\ge S_1$, points of
$\Lambda_+\setminus\Lambda'$ of norm $\ge S_2$, $S_2\le S_1\le2S_2$. Then $\mathrm{covol}(\Lambda_+)\ge\frac12\big(S_1^l+(2S_2-S_1)^l\big)/l!$.
*Proof.* Put open $\ell^1$ balls of radius $r_1=S_1/2$ at the points of $\Lambda'$ and of radius $r_2=S_2-S_1/2$ at the
points of the other coset. Two centres in the same coset differ by a nonzero point of $\Lambda'$ ($\ge S_1\ge2r_1,2r_2$),
two in different cosets by a point of the other coset ($\ge S_2=r_1+r_2$). The balls are disjoint, and a
fundamental domain of $\Lambda'$ (volume $2\,\mathrm{covol}\,\Lambda_+$) receives volume $((2r_1)^l+(2r_2)^l)/l!$. $\square$
(If the index is 1 the bound $S_1^l/l!$ holds, which is larger.)

Certified values of $S_1$ (`part_coset.log`, `part_coset_14_q7.log`):
$(1,4)$: $S_1=3.8940$ ($N\mathfrak p=3$), $4.1031$ ($5$), $4.248$ ($7$); $(1,5)$: $S_1=4.9516$ ($3$), $5.1481$ ($5$).
Gain factors over $B_3$ (packing lemma): $(1,4)$: $1.077,\ 1.181,\ 1.278$; $(1,5)$: $1.081,\ 1.178$.

**$(1,5)$ at $0.973$.** $m_K^2\ge0.6198\cdot G$, need $G\ge1.528$. $r\ge2$ or $N\mathfrak p$ even: $\prod t'\ge1.6875$, done.
$r=1$, $N\mathfrak p\ge7$: $t'\ge1.543$, done. $N\mathfrak p=5$: $1.397\cdot1.178=1.646$, done.
$N\mathfrak p=3$: $1.299\cdot1.081=1.404$: $m_K^2\ge0.870$, **not done** (9% short).
**$(1,4)$ at $0.973$.** Need $G\ge1.888$. Done: $r\ge3$ ($\ge2.19$); $N\mathfrak p$ even ($\ge2$); $r=1$, $N\mathfrak p\ge7$
($t'\cdot$gain $\ge1.543\cdot1.278=1.97$); $r=2$ with norms other than $\{3,3\}$, $\{3,5\}$ ($\ge1.95$).
**Not done:** $r=1$, $N\mathfrak p\in\{3,5\}$ ($G=1.40$, $1.65$); $r=2$, norms $\{3,3\}$, $\{3,5\}$ ($G\ge1.6875$, $1.815$).


## 3. $\Psi_F$ for totally real quintic and sextic $F$ by complete enumeration

### 3.1 Quintic  [COMPUTED; given Hunter's theorem (SOURCE-CLAIM, Cohen, Advanced Topics, ch. 9, from memory)]

`quintic_hunter.py` lists a superset of all monic integer quintics with five real roots, $-c_1=\mathrm{Tr}\in\{0,1,2\}$,
$T_2=c_1^2-2c_2\le c_1^2/5+\sqrt2\,(X/5)^{1/4}$ (Robinson's nested Rolle intervals, floating point with tolerance; the
independent generic implementation `sextic_hunter.py 5` gives the same 175 088 polynomials at $X=10^6$);
`quintic_fields.gp` tests each exactly (irreducible, `polsturm`, `nfdisc`), keeps the fields with $d_F\le X$, and
bounds $\Psi_F$ below by (1.3) with the true Euler factors at $p\le100$. Run at $X=8\cdot10^6$
(`quintic_fields.log`): 6 588 517 candidates, **7044 totally real quintic fields with $d_F\le8\cdot10^6$**
(414, 1077, 1942, 2858, 3854 fields below $1,2,3,4,5\cdot10^6$; smallest discriminants $14641, 24217, 36497, 38569,
65657,\dots$, as in the published tables as far as I remember them). Every one has $\Psi_F\ge273.07$; for
$d_F\ge8\cdot10^6$ (1.3) gives $\Psi_F\ge18.968$ ($\sigma=1.7$).

> **Lemma 13b.3.** $\Psi_F\ge18.968$ for every totally real quintic field $F$ (Lemma 9.5: $12.705$); $\Psi_F\ge16.38$ for
> every totally real quartic field. [COMPUTED: complete lists, by Hunter search resp. `nflist`.]

**Consequence: $(1,4)$ is settled at $0.973$**: $m_K^2\ge1.299\cdot0.5015\cdot18.968/12.705=0.9726\ge0.9467$ (Lemma C, Theorem
13b.2, Lemma 13b.3). The margin is 2.7%; the sub-case analysis of 2.3 is not needed. Likewise **$(1,3)$**:
$m_K^2\ge1.299\cdot0.4289\cdot16.38/6.652=1.372$.

### 3.2 Sextic  (see the end of this section for the outcome)

Needed for $(1,5)$, $r=1$, $N\mathfrak p=3$: $\Psi_F\ge24.27\cdot1.528/1.404=26.41$; for all of $(1,5)$ without the
analysis of 2.3: $\Psi_F\ge24.27\cdot1.528/1.299=28.55$. (1.3) gives $\ge28.55$ for $d_F\ge3\cdot10^7$. So one needs all
totally real sextic fields with $d_F<3\cdot10^7$. `sextic_hunter.py 6 3e7` (7 847 538 candidates) reaches every
**primitive** field (Hunter's $\alpha$ generates it) and many imprimitive ones; `nflist` gives the imprimitive
groups 6T1 to 6T11 quickly; **6T13** (cubic extensions, not Galois, of a real quadratic field, group of order 72) is
slow in `nflist` and is run separately in increasing ranges (`sextic_6T13.gp`).

## 4. Do we need a regulator bound?  (question 1 and question 2 of the brief)

**The identity.** Phase 8 (1.1), (1.2), phase 9 (2.1) [PROVED there, audited in R-phase10]:
$$m_K^2=\frac{4^{1-r}E}{\pi}\Big(\frac2\pi\Big)^{2e}4^{-l}(2\pi)^{-2s}\cdot\frac{L(1,\chi)\,|d_F|\,N\mathfrak d}{\rho_F}
=\frac{4^{1-r}E\sqrt{N\mathfrak d}}{\pi}\Big(\frac8\pi\Big)^e\frac{h_KR_K}{w_K\rho_F^2}
=\frac1{\pi w_K}\Big(\frac8\pi\Big)^e\pi^{-s}\,\frac A\iota\,\Psi_F\,\mathrm{Reg}^1 .$$
Directions: $L(1,\chi)$ **up** (a lower bound is needed), $\rho_F$ **down** (upper bound needed), $|d_F|$, $N\mathfrak d$ up,
$h_K/h_F$ up, $\mathrm{Reg}^1$ up, $w_K$ down, $r$: each ramified prime contributes $t'(\mathfrak p)\ge1.299$ after Chevalley.

**Why the CM method does not transfer verbatim.** In the CM theorem (C4) the lower bound for $L(1,\chi)=\rho_K/\rho_F$ comes from the class
number formula with $R_K/R_F=2^{e-1}/Q$ *exact*, so only $h_K/h_F\ge$ Chevalley and an upper bound for $\rho_F$
(through $\Psi_F$) are needed, and Odlyzko-type growth of $\Psi_F$ finishes. For non-CM fields the same computation
leaves $\mathrm{Reg}^1$, and a lower bound for $L(1,\chi)$ that avoids it would be an unconditional lower bound for a
quadratic Hecke $L$-value at 1 uniform in the field (a Siegel-zero problem; under GRH it is available). So:
**a lower bound for $\mathrm{Reg}^1$ (equivalently for $L(1,\chi)$) is needed; only upper bounds for $\rho_F$ are not
enough.** [PROVED as a statement about the identity; no claim that no other route exists.]

**But it need not be of Lehmer strength, and it fails only at complex places.** (2.3) needs
$\mathrm{Reg}^1\ge c\,C^{-e}C_1^{\,l}C_2^{\,s}$ with $C<4.86$, $C_1>1.05$, $C_2>2.71$. Sections 1 and 2 give this at Lorentzian
places (now with $C_1\approx e\cdot1.07/2=1.45$ for large $l$ against the needed $1.05$), by auxiliary functions,
because $|t_j|>2$ there. At a complex place $t_\rho$ may lie on $[-2,2]$ (when $|\sigma u|=1$), and **no auxiliary
function can help**: the constraint at $a_\rho=0$ forces $m_c\le-2\max_{[-2,2]}f\le0$, since $[-2,2]$ has capacity 1
[PROVED: a monic integer polynomial has sup norm $\ge1$ on a set of capacity 1]. This is the precise form of the
"Lehmer-type" obstruction: it is only present when $s\ge1$, and what is missing is a bound
$\mathrm{covol}(\Lambda)\ge(1.36)^s$-type for the complex part, exponential in $s$, not uniform positivity of heights.

**Absolute regulator bounds (question 2).** For $l=0$: $R_K/R_F=2^{e-1+s}\mathrm{Reg}^1/\iota$ with $\iota\le2^{e+s-1}$ (Lemma 1.1). Inserting
Zimmert's $R_K/w_K\ge0.02\,e^{0.46r_1+0.1r_2}$ [SOURCE-CLAIM, from memory] ($r_1=0$, $r_2=e+2s$) in the second form:
$m_K^2\ge\frac{0.08}{\pi}\,(2.814)^e(1.221)^s\prod_{\rm ram}\frac{t'(\mathfrak p)}2\cdot\rho_F^{-2}$ [PROVED given Zimmert].
This settles NC-C only for fields with $\rho_F^2\le0.027\cdot2.81^e1.22^s$; it goes the **wrong way in $d_F$** ($\rho_F$ is
unbounded in each degree, Louboutin's bound is $(e\log d_F/(2g-2))^{g-1}$ [SOURCE-CLAIM]) and loses by a wide margin even at the minimal root
discriminant (per complex place of $F$ one has $1.22$ against $(1.36\log22)^4\approx300$). So: **truly fails**, not
only by constants: an absolute lower bound for $R_K$ ignores that $R_K/R_F$ must grow with $\Psi_F^{-1}$-compensation;
the only usable form is (2.3), where $\Psi_F$ and $\mathrm{Reg}^1$ are bounded separately.

(Section 3.2 is continued after section 5: outcome for sextic $F$, and a sanity check.)

## 5. $l=0$, $s=1$ (rank one), and what Theorem 13b.1 gives for $s\ge1$

For $l=0$: $m_K^2\ge\frac1{\pi w_K}(4.863)^e(0.3696)^s\prod t'(\mathfrak p)\,\mathrm{Reg}^1$ (phase 9, 2.3 item 1). For $s=1$,
$U^1=\mu_K\times\langle u\rangle$, $\mathrm{Reg}^1=2|\log|\sigma u||=k\log M(u)$ where $M$ is the Mahler measure and $k=2g/\deg u$
(the four embeddings of $K$ off the unit circle give $e^{2a}=M(u)^k$) [PROVED]. Also $\varphi(w_K)$ is a proper
divisor of $2g$ ($K\ne\mathbb Q(\zeta_w)$, which is CM), $2g=2e+4$.

> **Proposition 13b.4 ($l=0$, $s=1$).** [PROVED given: Boyd's tables of small Mahler measures (complete for
> $M<1.3$, degree $\le20$; minimum $1.17628$, and $1.227786$ in degree 12, $1.280638$ in degree 8) and Voutier's bound
> $M(\alpha)>1+\frac14(\log\log d/\log d)^3$; both SOURCE-CLAIMS from memory.]
> (a) $e\ge5$: $m_K\ge0.973$. (b) $e=4$ (degree 12): $m_K^2\ge13.50/w_K$, so $m_K\ge0.973$ unless $w_K=18$, and
> $m_K>0.783$ always ($w_K\le18$). (c) $e=3$ (degree 10): $m_K^2\ge2.197/w_K$: $m_K\ge0.973$ if $w_K=2$; open for
> $w_K\in\{4,6\}$ ($K=F(i)$ or $F(\sqrt{-3})$). (d) $e=2$ (octic, $F$ quartic of signature $(2,1)$): only
> $m_K^2\ge0.688/w_K$; open. ($e=1$: sextic, Theorem N3.)

*Proof.* (a) $5\le e\le8$ ($2g\le20$): $\mathrm{Reg}^1\ge\log1.17628=0.1624$, $w_K\le6,30,18,22$, bound $0.01911\cdot4.863^e/w_K\ge8.4$.
$e\ge9$: a divisor $D=\deg u$ of $2g$ is $\le20$ (Boyd, $\ge0.1624$) or $\ge21$ (Voutier, decreasing in $D$ for $D\ge16$,
so $\ge\delta_V(2g)$), $w_K\le8g^2$: $0.3696\cdot4.863^e\delta_V(2g)/(8\pi g^2)\ge0.3696\cdot1.52\cdot10^6\cdot0.0109/(8\pi121)>2$ at $e=9$ and increasing. (b) $\deg u\in\{4,6,12\}$: $\mathrm{Reg}^1\ge\min(3\log1.7221,2\log1.4013,\log1.2278)=0.2052$; $\varphi(w)\in\{1,2,4,6\}$,
$w\le18$, and $w\le14$ gives $\ge0.964$. (c) $\deg u=10$, $\mathrm{Reg}^1\ge0.1624$, $w\le6$. (d) $\mathrm{Reg}^1\ge\log1.2806$. $\square$

For $l=0$, $s\ge2$: $\mathrm{Reg}^1\ge\delta^s/s!$ (phase 9) gives NC-C for $e\ge1.78\,s+0.63\log s!+O(1)$ only [PROVED given
the same sources; superlinear in $s$]. **Open: $l=0$ with $e\lesssim s\log s$**; this is the core of the obstruction.

For $l\ge1$, $s\ge1$: Theorem 13b.1 (1.1) covers $e\ge2.068s+2.2$. Exact table for $s=1$ (`sign_table.log`): not covered
at $0.973$: $e=1$, $l\le19$; $e=2$, $l\le14$; $e=3$, $l\le9$; $e=4$, $l\le3$. The auxiliary-function method of
section 2 extends to $l\ge1$, $s\ge1$ (a complex place costs like two Euclidean places, by the capacity remark of
section 4) but was not run. [OPEN, finite list for each $s$.]

### 3.2 (continued) Outcome for sextic $F$  [COMPUTED]

`sextic_fields.log`: Hunter search at $X=3\cdot10^7$ (7 847 538 candidates, 1796 fields) plus `nflist` for 6T1 to 6T11
(63 further fields): 1859 totally real sextic fields with $d_F\le3\cdot10^7$ (398 below $10^7$, 1052 below $2\cdot10^7$;
smallest $300125, 371293, 434581, 453789, 485125, 592661$), every one with $\Psi_F\ge1034.8$.
`sextic_6T13.log`: the 162 fields of group 6T13 with $d_F\le1.5\cdot10^7$ (9, 11, 52, 90 in the four ranges) have
$\Psi_F\ge1220.8$; the range $1.5\cdot10^7<d_F\le3\cdot10^7$ for 6T13 was **not** finished (stopped after 11 minutes).
Tail of (1.3): $\Psi_F\ge26.71$ for $d_F\ge1.5\cdot10^7$ ($\sigma=1.845$), $\ge28.38$ for $d_F\ge3\cdot10^7$.

> **Lemma 13b.5.** $\Psi_F\ge26.71$ for every totally real sextic field $F$ (Lemma 9.5: $24.265$).
> [COMPUTED: complete list for $d_F\le1.5\cdot10^7$: primitive fields by Hunter search, imprimitive ones by `nflist`.]

**Consequence: $(1,5)$ is settled at $0.973$.** By 2.3 only $r=1$, $N\mathfrak p=3$ was left, with
$m_K^2\ge0.6198\cdot1.2990\cdot1.0810\cdot(\Psi_F/24.265)\ge0.8703\cdot26.71/24.265=0.958\ge0.9467$. The other cases of 2.3:
$N\mathfrak p=5$: $1.020$; $N\mathfrak p\ge7$ odd: $\ge0.6198\cdot1.543=0.9564$; $N\mathfrak p$ even or $r\ge2$: $\ge1.046$.
(If 6T13 were completed to $3\cdot10^7$ one would get $\Psi_F\ge28.38$ and $m_K^2\ge0.9416$ without the case
analysis: still 0.5% short, so the case analysis of 2.3 is needed for $(1,5)$.)

### 3.3 Sanity check of the certified bounds against actual units  [COMPUTED, `sanity_units.log`]

Smallest $\sum_j\mathrm{arcosh}(t_j/2)$ over irreducible monic integer polynomials of degree $e+l$ with $e$ roots in
$(-2,2)$ and $l$ roots $>2$ (a finite box of coefficients), against the certified $S_+$:
$(2,1)$: $0.3374$ ($x^3-4x-1$) vs $0.3067$; $(1,2)$: $1.5471$ vs $1.4804$; $(2,2)$: $1.1495$ vs $1.0602$;
$(1,3)$: $2.5153$ ($x^4-7x^3+10x^2+18x-37$) vs $2.4810$. The bounds hold and are within 1.5% to 9% of the truth,
so the auxiliary functions cannot be improved much; the remaining factors had to come from Lemma C, Lemma D and $\Psi_F$.

## 6. Files (`../code/N/phase13b/`)

- `sign_table.py/.log` (interrupted run): $B_2(e,l,s)$ of Theorem 13b.1.
- `aux_lp.py`, `aux_lp.log`, `aux_e1_a.log`, `aux_e1_b.log`, `aux_e2.log` (interrupted run): superseded by `aux_part.py`.
- `aux_part.py <e> <l,l,..> <N> <modes> <D> <variant>`: LP + certificate; `N` = number of cells of a partition of
  $[-2,2]$ (the partition does not raise the minimum: the worst cell is $t_1\approx-2$, see `cert_1_4_plus_N8.json`;
  all results use `N=1`); `D` = lower bound for $N\mathfrak d$ resp. $N\mathfrak p$; variant `b`: bonus on $x^2-4$; `m`: on $x-2$; `p`: on $x+2$.
  Logs `part_e1_D3.log`, `part_e1_plain.log`, `part_e2_D1.log`, `part_e2_l4-8.log`, `part_coset.log`,
  `part_coset_14_q7.log`; certificates `cert_*.json`.
- `quartic_psi.gp/.log` (interrupted run): $\Psi_F$ for totally real quartic fields.
- `quintic_hunter.py`, `quintic_fields.gp/.log`: totally real quintic fields, $d\le8\cdot10^6$. Run:
  `python3 quintic_hunter.py 8e6 big.txt; echo 'INFILE="big.txt"; X=8000000; read("quintic_fields.gp")' | gp -q -s 6G` (4 s + 200 s).
- `sextic_hunter.py`, `sextic_fields.gp/.log`, `sextic_6T13.gp/.log`: totally real sextic fields (7 min + 6 min + 4 min).
- `sanity_units.py/.log`: 3.3.
