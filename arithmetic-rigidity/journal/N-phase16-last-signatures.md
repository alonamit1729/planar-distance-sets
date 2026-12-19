# N, phase 16: the last signatures ($l=0$, $s\ge2$, small $e$). Closed, by packing with arguments

Investigator N, 19 Dec 2026. Nothing here was read by a second person. Scripts and logs: `../code/N/phase16/`.
Tags: [PROVED] (complete proof written here, unreviewed), [PROVED given ...], [COMPUTED], [SKETCH], [HEURISTIC],
[OPEN], [SOURCE-CLAIM] (from memory). Notation: `N-phase9-non-cm.md` section 2, `N-phase13-remaining-signatures.md`,
`N-phase15-complex-places.md`: $K=F(\sqrt{-q})$ conjugation-stable and non-real, $\tau$ complex conjugation,
$F=K\cap\mathbb R$ with $e$ Euclidean, $l$ Lorentzian real places and $s$ complex places, $g=e+l+2s$,
$U^1=\{u\in O_K^\times:u\,\tau u=1\}$, $\Lambda$ its logarithmic lattice of rank $l+s$, $\mathrm{Reg}^1=2^s\mathrm{covol}(\Lambda)$,
$\kappa_K=2^l6^sm_K$ (Corollary 15.3).

## 0. Summary

**Main result.**

> **Theorem 16.1 (packing in $T^e\times(\mathbb R^\times)^l\times(\mathbb C^\times)^s$).** [PROVED] For every conjugation-stable non-real
> $K$ and all $\alpha\in(0,\frac\pi2]$, $c>0$, $r\in(0,\frac\pi2)$ with
> $(2\sin\alpha)^e\,(2\sinh\frac c2)^l\,(2\sinh r)^{2s}\le1$:
> $$\mathrm{covol}(\Lambda)\ \ge\ w_K\Big(\frac\alpha\pi\Big)^e\Big(\frac c2\Big)^l\Big(\frac{r^2}2\Big)^s .$$
>
> **Theorem 16.2 ($l=0$).** [PROVED given phase 9 (2.3) and Lemma 9.5 (both audited) and Corollary 15.3 (unreviewed)]
> For every $K$ with $l=0$, $s\ge1$ (so $e\ge1$), with $r=\mathrm{arsinh}\big(2^{-1-e/(2s)}\big)$:
> $$\kappa_K^2=36^sm_K^2\ \ge\ \frac{\prod_{\rm ram}t'(\mathfrak p)}{\pi}\Big(\frac{24}{\pi^2}\Big)^e\Big(\frac{1296\,r^2}{\pi^4}\Big)^s\ \ge\ \frac1\pi\,(1.2159)^e\,(3.0808)^s .$$
> The middle expression is $\ge1.2369$ (its value at $e=s=1$), and with Lemma C ($t'\ge1.299$ for odd $e$) it is
> $\ge1.534$ (value at $(e,s)=(2,1)$). For $s\ge2$ it is $\ge3.83$. No table of Mahler measures, no Voutier bound,
> no bound for $w_K$, no enumeration of fields is used.
>
> **Corollary 16.3.** [PROVED given Theorem 16.2 and Corollary 15.4(a)] Every conjugation-stable non-real non-CM field
> has $\kappa_K^2\ge1.307$ ($l\ge1$) or $\kappa_K^2\ge1.534$ ($l=0$); in particular $\kappa_K\ge1.14>0.973$. **No signature is
> left open**: the ranges (O1), (O2), (O3) of Theorem 11.7 of Document 2 are empty, at the strong threshold.

The last open case $(e,l,s)=(1,0,2)$: $\kappa_K^2\ge3.83\cdot1.299=4.98$ (needed $0.9467$).

**Why this was missed.** Phases 9 to 15 bounded $\mathrm{covol}(\Lambda)$ from below through the shortest vector of $\Lambda$,
that is through Mahler measures, and noted that at a complex place nothing forces $|\sigma_\rho u|\ne1$. That is true and it
is not the point: $U^1$ is a lattice in the larger group $G=T^e\times(\mathbb C^\times)^s$, of covolume
$\mathrm{covol}(\Lambda)(2\pi)^{e+s}/w_K$, and in $G$ the integrality of $N_{F/\mathbb Q}\big((u-1)(u^{-1}-1)\big)$ does keep every
$u\ne1$ away from the identity: a unit that is close to the unit circle at a complex place must have an argument far
from $0$ there. The arguments also absorb the roots of unity, which is why $w_K$ cancels.

**Secondary results.**
- Proposition 16.4 [COMPUTED]: smallest Mahler measures of reciprocal units by type $(e,0,s)$: $(1,0,1)$: $1.74679$;
  $(2,0,1)$: $1.36722$; $(1,0,2)$: $1.87572$; $(2,0,2)$: $1.56537$; $(1,0,3)$: $1.90222$; none with $M\le1.24$ of type
  $(2,0,3)$, $(2,0,4)$, none with $M\le1.25$ of type $(1,0,4)$. This closes $(1,0,2)$, $(1,0,3)$, $(1,0,4)$ and
  $(2,0,3)$, $(2,0,4)$ a second time, by the old $\ell^1$ route and independently of Theorem 16.1.
- Section 5: answers to the questions of the brief (weak threshold, why small $e$ was open, the three ideas).
- Remark 16.5 [HEURISTIC]: the Mahler measure route cannot close all signatures.

**Open after this phase:** nothing in NC-C. What Corollary 16.3 depends on is listed in section 6.

**A reviewer should check first:** (i) Lemma 16.A (the volume $\mathrm{covol}(\Lambda)(2\pi)^{e+s}2^l/w_K$ of $G/\psi(U^1)$);
(ii) Lemma 16.B and the exponents with which the three kinds of places enter $\Phi$ (Euclidean 1, Lorentzian 1,
complex 1 in $2\cosh a-2\cos\varphi$, that is 2 in $2\sinh r$); (iii) that the maximum of $2\cosh a-2\cos\varphi$ on the disc
$a^2+\varphi^2\le4r^2$ is $4\sinh^2r$; (iv) the arithmetic from (2.3) to the displayed bound of Theorem 16.2;
(v) Corollary 15.3 of phase 15 ($\kappa_K=2^l6^sm_K$), which is still unreviewed and on which the factor $36^s$ rests.

## 1. Thresholds and the state before this phase

**Thresholds.** The Conditional Main Theorem holds for $c<c_0\min(\theta,\kappa_0)$ with $c_0=0.9$ and $\kappa_0$ a lower bound
for $\kappa_{K_0}$ over all admissible $K_0\ne\mathbb Q(\sqrt{-3})$. The strong threshold $\kappa_K\ge0.973$ ($\kappa_K^2\ge0.9467$) is
the value forced by $\mathbb Q(i)$ ($c_{\mathbb Q(i)}=0.97304$): if every non-CM field meets it, the theorem holds in the full
CM range $c<0.9\cdot0.973=0.8757$. The weak threshold $\kappa_K>0.783$ ($\kappa_K^2>0.6127$) gives the theorem only for
$c<0.9\cdot0.783=0.7047$, which is just above the triangular-lattice constant $0.7045$: enough to cover near-extremal
sets, and nothing more. So a signature closed only at the weak threshold would have lowered the constant of the
main theorem from $0.8757$ to $0.7047$.

**$(1,0,2)$ before this phase.** $w_K\in\{2,4,6\}$ ($\varphi(w)\mid10$, $\varphi(w)<10$). Phase 15:
$\kappa_K^2\ge\frac{1.299}{\pi w_K}\,4.863\cdot13.305^2\,\mathrm{Reg}^1=355.96\,\mathrm{Reg}^1/w_K$, and $\mathrm{Reg}^1\ge\delta^2/2=0.01319$ with $\delta=\log1.17628$:
$\kappa_K^2\ge4.69/w_K$, that is $2.35$, $1.17$, $0.782$ for $w_K=2,4,6$. So $(1,0,2)$ was already closed at the weak threshold
for all $w_K$ (as Corollary 15.4(c) says), and at the strong threshold except for $K=F(\sqrt{-3})$, where a factor $1.21$
was missing.

**Why small $e$ was open.** For $l=0$: $\kappa_K^2\ge\frac1{\pi w_K}(4.863)^e(13.305)^s\prod t'\cdot\mathrm{Reg}^1$, and the only bound used for
$\mathrm{Reg}^1$ was $\delta^s/s!$ with $\delta\le0.1624$: per complex place a factor $13.305\cdot0.1624=2.16$ against $s!^{1/s}\approx s/e$, and a
loss $1/w_K$. Only the Euclidean factor $4.863^e$ could pay for $s!$ and $w_K$, hence "$e\gtrsim2.6\,s$". Nothing in the
identity decays with small $e$; what was missing was a bound $\mathrm{Reg}^1\ge C\,w_K\,C_0^{-e}C_2^{\,s}$ with $C_2>1/13.3$. Theorem 16.1
gives $C_0=2$, $C_2=r^2\approx0.19\cdot2^{-e/s}$ and the factor $w_K$.

## 2. Theorem 16.1

Fix for each Euclidean or Lorentzian place $\rho$ of $F$ one embedding $\sigma_\rho$ of $K$ above $\rho$, and for each complex place
one embedding $\rho:F\to\mathbb C$ of the pair and one extension $\sigma_\rho$ of it to $K$. The embeddings of $K$ above $\rho$ are
$\sigma_\rho$ and $\sigma_\rho\tau$, and for $u\in U^1$: $\sigma_\rho\tau(u)=\sigma_\rho(u)^{-1}$. At a Euclidean place $\sigma_\rho\tau=\overline{\sigma_\rho}$, so
$|\sigma_\rho u|=1$; at a Lorentzian place $\sigma_\rho$ is real. Let
$$G=T^e\times(\mathbb R^\times)^l\times(\mathbb C^\times)^s,\qquad\psi:U^1\to G,\quad u\mapsto(\sigma_\rho(u))_\rho ,$$
with coordinates $e^{i\theta_\rho}$ (Euclidean), $\pm e^{a_\rho}$ (Lorentzian), $e^{a_\rho+i\varphi_\rho}$ (complex), and Haar measure
$\prod d\theta_\rho\cdot\prod(da_\rho\times\text{counting measure on the sign})\cdot\prod da_\rho\,d\varphi_\rho$. Then $\Lambda$ is the image of $\psi(U^1)$ under
$\pi:G\to\mathbb R^{l+s}$, $(\dots)\mapsto(a_\rho)$.

**Lemma 16.A.** [PROVED] $\psi$ is injective, $\Gamma=\psi(U^1)$ is discrete, and
$\mathrm{vol}(G/\Gamma)=\mathrm{covol}(\Lambda)\,(2\pi)^{e+s}\,2^l/w_K$.

*Proof.* $\sigma_\rho$ is injective on $K$. All $2g$ conjugates of $u\in U^1$ are among $\sigma_\rho(u)^{\pm1}$ and their complex conjugates, so a
bounded subset of $G$ contains finitely many points of $\Gamma$. The kernel of $\pi$ is the compact group
$C=T^e\times\{\pm1\}^l\times T^s$ of volume $(2\pi)^{e+s}2^l$, and $\Gamma\cap C$ is the set of $u\in U^1$ all of whose conjugates have
absolute value 1, that is $\mu_K\cap U^1$ (Kronecker). Every root of unity lies in $U^1$, since $\tau$ is complex conjugation in
the given embedding and $\zeta\bar\zeta=1$. So $|\Gamma\cap C|=w_K$. If $P$ is a fundamental parallelepiped of $\Lambda$ and
$C_0\subset C$ a fundamental domain for the translation action of $\Gamma\cap C$ (volume $\mathrm{vol}(C)/w_K$), then $P\times C_0$ (in the
coordinates $G\cong\mathbb R^{l+s}\times C$) is a fundamental domain for $\Gamma$: a point $(a,k)$ is moved by a unique class of
$\Gamma/(\Gamma\cap C)\cong\Lambda$ into $P\times C$, and then by a unique element of $\Gamma\cap C$ into $P\times C_0$. $\square$

**Lemma 16.B (avoidance).** [PROVED] For $g\in G$ put
$$\Phi(g)=\prod_{\rm Eucl}2\Big|\sin\frac{\theta_\rho}2\Big|\ \prod_{\rm Lor}\frac{|\mu_\rho-1|}{|\mu_\rho|^{1/2}}\ \prod_{\rm cx}\big(2\cosh a_\rho-2\cos\varphi_\rho\big),\qquad\mu_\rho=\pm e^{a_\rho}.$$
Then $\Phi(\psi(u))\ge1$ for every $u\in U^1$, $u\ne1$.

*Proof.* $x=(u-1)(u^{-1}-1)=2-(u+\tau u)$ lies in $O_F$ and is not $0$, so $|N_{F/\mathbb Q}(x)|\ge1$. For any embedding $\sigma$ of $K$
above $\rho$, with $\mu=\sigma(u)$: $|\rho(x)|=|\mu-1|\,|\mu^{-1}-1|=|\mu-1|^2/|\mu|$. Euclidean place: $|e^{i\theta}-1|^2=4\sin^2(\theta/2)$.
Complex place: $|\mu-1|^2/|\mu|=|\mu|+|\mu|^{-1}-2\cos\varphi=2\cosh a-2\cos\varphi$, and the place counts twice in the norm. So
$|N_{F/\mathbb Q}(x)|=\Phi(\psi(u))^2$. $\square$

(At a Lorentzian place the factor is $2\sinh(|a|/2)$ on the component $\mu>0$ and $2\cosh(a/2)\ge2$ on $\mu<0$. Equality
$\Phi=1$ occurs: $u=\zeta_6$ has $|\zeta_6-1|=1$ at every place; `packing_test.log`.)

**Proof of Theorem 16.1.** Let $0<\alpha'<\alpha$, $0<c'<c$, $0<r'<r$ and
$$V=\{|\theta_\rho|\le\alpha'\}^e\times\{\mu_\rho=e^{a},\ |a|\le c'/2\}^l\times\{a_\rho^2+\varphi_\rho^2\le r'^2\}^s\subset G$$
(the disc is a subset of $\mathbb R\times(\mathbb R/2\pi\mathbb Z)$ since $r'<\pi$), of volume $(2\alpha')^e\,c'^{\,l}(\pi r'^2)^s$. An element of $VV^{-1}$ has
$|\theta_\rho|\le2\alpha'\le\pi$, so $2|\sin(\theta_\rho/2)|\le2\sin\alpha'$; at a Lorentzian place $\mu>0$, $|a|\le c'$, factor $\le2\sinh(c'/2)$; at a
complex place $(a,\varphi)$ is represented by a point with $a^2+\varphi^2\le4r'^2$, and on that disc
$2\cosh a-2\cos\varphi\le2\cosh2r'-2=4\sinh^2r'$. (On the circle $a^2+\varphi^2=R^2$ the derivative of $\cosh a-\cos\varphi$ with respect
to $\varphi^2$ is $\frac{\sin\varphi}{2\varphi}-\frac{\sinh a}{2a}\le0$, so the maximum is at $\varphi=0$, and $2\cosh R-2$ increases with $R$.) Hence
$\Phi<(2\sin\alpha)^e(2\sinh\frac c2)^l(2\sinh r)^{2s}\le1$ on $VV^{-1}$, and by Lemma 16.B $VV^{-1}\cap\Gamma=\{1\}$. So the translates
$\gamma V$, $\gamma\in\Gamma$, are pairwise disjoint, $V$ injects into $G/\Gamma$, and by Lemma 16.A
$(2\alpha')^ec'^{\,l}(\pi r'^2)^s\le\mathrm{covol}(\Lambda)(2\pi)^{e+s}2^l/w_K$. Let $\alpha'\to\alpha$, $c'\to c$, $r'\to r$. $\square$

Check with $l=s=0$ (CM fields): $\alpha=\pi/6$ gives $w_K\le6^e$, with equality for $\mathbb Q(\sqrt{-3})$.

Remarks. (1) The set $V$ is a product; a non-product set (as the $\ell^1$ ball of Prop. 9.7 at Lorentzian places) would
gain a factor of the type $e^{l}/\sqrt l$, not needed here. (2) $\alpha=\pi/2$ is optimal among the choices above for $l=0$
(`bound_table.log`, grid search). (3) For $l\ge1$ the theorem with $\alpha=\frac\pi2$, $2\sinh\frac c2=(2\sinh r)^2=2^{-e/(l+s)}$ gives
$\kappa_K^2\ge\frac1\pi(\frac{24}{\pi^2})^e(\frac{6c}\pi)^l(\frac{1296r^2}{\pi^4})^s$, which is $\ge1.09$ for all $(e,l,s)$ with $l\ge1$ except $(1,1,0)$ ($0.732$) and
$(2,1,0)$ ($0.896$) [COMPUTED, `bound_table.log`, $e<200$, $l<80$, $s<60$; not proved beyond the table]. This is not
used: $l\ge1$ is Corollary 15.4(a).

## 3. Theorem 16.2 and Corollary 16.3

**Proof of Theorem 16.2.** Let $l=0$, $s\ge1$. $e\ge1$ because the identity embedding of $F$ is a Euclidean place ($K$ is not
real). Phase 9 (2.3) with $l=0$ and Lemma 9.5 ($r_1=e$, $r_2=s$):
$$m_K^2\ \ge\ \frac2{\pi w_K}\Big(\frac8\pi\Big)^e(2\pi)^{-s}\prod t'(\mathfrak p)\cdot\frac12\Big(\frac6\pi\Big)^e\Big(\frac{72}{\pi^3}\Big)^s\cdot2^s\,\mathrm{covol}(\Lambda)
=\frac{\prod t'(\mathfrak p)}{\pi\,w_K}\Big(\frac{48}{\pi^2}\Big)^e\Big(\frac{72}{\pi^4}\Big)^s\mathrm{covol}(\Lambda).$$
Theorem 16.1 with $\alpha=\frac\pi2$ and $2\sinh r=2^{-e/(2s)}$ (so $2^e(2\sinh r)^{2s}=1$, and $r\le\mathrm{arsinh}\frac12<\frac\pi2$):
$\mathrm{covol}(\Lambda)\ge w_K2^{-e}(r^2/2)^s$. Hence $m_K^2\ge\frac{\prod t'}\pi(\frac{24}{\pi^2})^e(\frac{36r^2}{\pi^4})^s$, and $\kappa_K^2=36^sm_K^2$ (Corollary 15.3).

Closed form: $\mathrm{arsinh}\,x\ge0.9624\,x$ on $[0,\frac12]$ (concavity), so $r^2\ge0.9262\cdot2^{-2-e/s}$ and
$\kappa_K^2\ge\frac1\pi(2.4317/2)^e(13.3046\cdot0.9262/4)^s=\frac1\pi(1.2159)^e(3.0808)^s$.

Minimum: exact values $B(e,s)=\frac1\pi(\frac{24}{\pi^2})^e(\frac{1296r^2}{\pi^4})^s$: $B(1,1)=1.2369$, $B(2,1)=1.534$, $B(1,2)=3.832$, $B(2,2)=4.807$,
$B(1,3)=11.83$ (`bound_table.log`). For $e\ge3$ or $s\ge2$ the closed form gives
$\ge\frac1\pi\min(1.2159^3\cdot3.0808,\ 1.2159\cdot3.0808^2)=1.763$. (the closed form increases with $e$ and $s$, and the remaining pairs are $(1,1)$, $(2,1)$). So $B\ge1.2369$ always, and with $t'\ge1.299$ for odd $e$
(Lemma C of phase 13): $\kappa_K^2\ge\min(1.299\cdot1.2369,\ 1.534,\ 1.763)=1.534$. For $s\ge2$: $B\ge\min\big(B(1,2),\,B(2,2),\,\frac1\pi1.2159^3\cdot3.0808^2,\,\frac1\pi1.2159\cdot3.0808^3\big)=\min(3.832,4.807,5.43,11.3)=3.83$. $\square$

**Proof of Corollary 16.3.** A non-CM field has $l+s\ge1$. $l\ge1$: Corollary 15.4(a) ($\kappa_K^2\ge1.307$, from Theorem 13b.1).
$l=0$: then $s\ge1$, Theorem 16.2. $\square$

Consequence for the chain: on Price's (A), (B'), (C$_\theta$) and the campaign theorems, a large $P$ with
$D(P)\le c\,n/\sqrt{\log2n}$, $c<0.8757$, has $K(P)=\mathbb Q(\sqrt{-3})$, with no exceptional signatures. [Deduction from
Corollary 16.3 and Theorem 11.7 of Document 2 as recorded in JOURNAL.md; I did not reread Document 2.]

Also: Theorem 16.2 re-proves Corollary 15.4(b) ($l=0$, $s=1$) and (c) without Boyd's tables, Voutier's bound or
the computed sextic minimum: sextic $(1,0,1)$: $\kappa_K^2\ge1.607$ (phase 15: $1.50$); octic $(2,0,1)$: $\ge1.534$ ($1.355$).
What it does not give is a bound for $m_K$ itself: $m_K^2\ge\frac1\pi1.2159^e\,0.0856^s$ only.

## 4. Checks  [COMPUTED]

- `packing_test.gp/.log`: 211 fields $K=F(\sqrt{-q})$, $F$ of degree 3 to 7 with $l=0$: signatures $(1,1)$ 63, $(2,1)$ 36,
  $(1,2)$ 52, $(2,2)$ 35, $(1,3)$ 25; $w_K\in\{2,4,6,8\}$. For each: $U^1$ from `bnfinit` (kernel of $v\mapsto v\,\tau v$ on the
  fundamental units), $\mathrm{covol}(\Lambda)$, and $\Phi$ on all $u=\zeta^j\prod u_i^{n_i}\ne1$, $|n_i|\le3$. In all 211:
  $\mathrm{covol}(\Lambda)\ge w_K2^{-e}(r^2/2)^s$ (smallest ratio $3.74$, $F=\mathbb Q(\sqrt[3]2)$, $q=3$) and $\min\Phi\ge1$ (equal to 1 when
  $w_K=6$). Five pairs failed in PARI with a precision error and were skipped. `bnfinit` not certified.
- `end_to_end.gp/.log`: 168 fields (degree of $F$ 3 to 6): $\kappa_K^2=36^sm_K^2$ computed from the $L$-value formula of
  phase 8 (code of `phase9/check_ineq.gp`, $E_{\rm in}$ truncated, which only lowers the value) against the bound of
  Theorem 16.2 with the true $\prod t'$: holds in all, smallest ratio $17.8$; smallest $\kappa_K^2$ seen: $32.6$.
  So the bound is far from sharp (the losses are Lemma 9.5 and the product shape of $V$), as expected.

## 5. The ideas of the brief

**Idea 1** (integrality of a norm at the Euclidean places). The element to use is $(u-1)(u^{-1}-1)=2-t$, not
$(u-u^{-1})^2$, and its complex places must be kept exactly ($2\cosh a-2\cos\varphi$) instead of being bounded by
$(2\cosh\frac a2)^2$ as in Lemma B of phase 13. This is Theorem 16.1. The mechanism is strong for every $e$: the Euclidean
places cost $2^{-e}$ in the constraint and return $(48/\pi^2)^e$ in (2.3), net $1.2159^e>1$.

**Idea 2** (Minkowski with Mahler measures). Carried out as a second proof for the smallest signatures.
For $u\in U^1$ non-torsion: $u^{-1}=\tau u$ is a conjugate, so the minimal polynomial is reciprocal of even degree
$2g/k$, $k=[K:\mathbb Q(u)]$, and $\sum_\rho2|a_\rho|=k\log M(u)$. If $k=1$ the polynomial has no real root (for $l=0$, $K$ has no real
embedding), exactly $2e$ roots on the unit circle and $4s$ off it: type $(e,0,s)$. So
$\mathrm{Reg}^1\ge\delta_K^s/s!$, $\delta_K=\min\big(\log M_{\min}(e,0,s),\ 2\log1.17628\big)$, where the second term covers $k\ge2$ (degree $\le g$).

> **Proposition 16.4.** [COMPUTED: `recip_enum.c`, `classify.gp`; floating point bounds with integer power sums; roots
> by `polroots` at 50 digits, types by Sturm sequences] (a) The monic irreducible non-cyclotomic reciprocal integer
> polynomials of degree $\le10$ with $M<1.3$ are the two of degree 8 with $M=1.280638$ and those of degree 10 with
> $M=1.176281,\,1.216392,\,1.230391,\,1.261231,\,1.267234,\,1.283582,\,1.293486$ (up to $x\to-x$). This agrees with
> Boyd's table as I remember it [SOURCE-CLAIM for the comparison only].
> (b) Smallest $M$ of type $(e,0,s)$: $(1,0,1)$, degree 6: $1.746793$; $(2,0,1)$, degree 8: $1.367223$; $(1,0,2)$, degree 10:
> $1.875721$ ($x^{10}+x^9+x^7+2x^6+x^5+2x^4+x^3+x+1$); $(2,0,2)$, degree 12: $1.565366$; $(1,0,3)$, degree 14: $1.902216$.
> (c) There is no polynomial of type $(2,0,3)$ (degree 16) or $(2,0,4)$ (degree 20) with $M\le1.24$ and none of type
> $(1,0,4)$ (degree 18) with $M\le1.25$.

Method: a reciprocal polynomial without real roots and with $M\le B$ has power sums $|S_k|\le(d-4)+4\cosh(\frac k2\log B)$
(roots on the circle, and quadruples $z,\bar z,1/z,1/\bar z$; convexity puts the whole measure in one quadruple) and
$S_{2j}\ge2S_j^2/d-\big((d-4)+4\cosh(j\log B)\big)$ (Cauchy-Schwarz on $\sum\mathrm{Re}(z^j)$). The program runs through all
$(c_1,\dots,c_g)$, $c_1\ge0$, compatible with these for $k\le g$, then tests $k\le K_{\max}$ (60 to 100). For (a) the same
with the bounds for arbitrary reciprocal polynomials ($(d-2)+2\cosh(k\log B)$). Largest run: degree 20, $B=1.24$:
$3.8\cdot10^8$ leaves, 9 s.

Consequences by the old route (needed values from `needs.py/.log`, which also uses: admissible $w_K$ have
$\varphi(w)\mid2g$, $\varphi(w)<2g$, and $e\ge\varphi(w)/2$ when $2g/\varphi(w)$ is odd; $t'\ge2$ when $e$ is odd and $4\mid w_K$):
$(1,0,2)$: $\delta_K\ge0.3248$, needed $0.1786$; $\kappa_K^2\ge59.3\cdot0.3248^2/2=3.13$ at $w_K=6$. $(1,0,3)$: needed $0.1931$.
$(2,0,3)$: needed $\le0.2126$ ($w_K=30$), and $\log1.24=0.2151$. $(1,0,4)$: needed $\le0.2157$, $\log1.25=0.2231$.
$(2,0,4)$: needed $\le0.2145$ ($w_K=22$). So these five signatures are closed at the strong threshold independently of
Theorem 16.1 [COMPUTED]. For $s\ge5$ the needed measure exceeds what an enumeration can reach (degree 22: $M\ge1.2725$;
degree 38: $1.42$), and see Remark 16.5.

A structural remark found on the way [SKETCH, not needed]: if $\mathbb Q(\zeta_w)\subset K$ with $\varphi(w)=g$, then $K$ is biquadratic
over $k^+=\mathbb Q(\zeta_w)^+$, $N_{K/\mathbb Q(\zeta_w)}(u)$ is a root of unity $\zeta$ for $u\in U^1$ (it has absolute value 1 at all places of a CM
field), and $v=u^2/\zeta$ lies in the third quadratic subextension $F'$, which is real at the places where $F$ is
complex. So $U^1$ is, up to finite index, a group of units with Lorentzian places, and Prop. 9.7 applies. This
explains why large $w_K$ never was a real danger.

**Remark 16.5 (the Mahler measure route cannot work for all $s$).** [HEURISTIC] The needed inequality was
$\log M(u)\ge c\,s$ with $c\approx0.02$ for every non-torsion $u\in U^1$. For $a>0$ let $E_a$ be the ellipse with foci $\pm2$ which is
the image of $|z|=e^a$ under $z+1/z$; its capacity is $e^a>1$, and removing a thin strip around the real axis
(except a short piece of $(-2,2)$) keeps the capacity above 1. By the Fekete-Szegő theorem [SOURCE-CLAIM] there are
then infinitely many algebraic integers $t$ with all conjugates in a neighbourhood of that set; $u$ with
$u+1/u=t$ is a unit of type $(e,0,s)$ with $e$ small and $\log M(u)\le2as$, for any prescribed $a$. Not written out
(irreducibility and the exact count $e\ge1$ would need care). So the shortest vector of $\Lambda$ is too short in some
fields, and the covolume has to be bounded as in Theorem 16.1.

**Idea 3** (finite computation over quintic fields). Not needed and not done.

## 6. Dependencies and what is not proved here

Corollary 16.3 rests on: (1) phase 9 (2.3) (class number formula, Chevalley's formula; audited in R-phase10);
(2) Lemma 9.5 (audited); (3) $\mathrm{Reg}^1=2^s\mathrm{covol}(\Lambda)$ and $\mathrm{rank}\,\Lambda=l+s$ (phase 8, used in the audited Prop. 9.7);
(4) Corollary 15.3, $\kappa_K=2^l6^sm_K$ (Theorems 15.1, 15.2 and [NC]; **unreviewed**); (5) Theorem 13b.1 for $l\ge1$ (audited
in R-phase14); (6) Lemma C only for the constant $1.534$ instead of $1.2369$. Theorem 16.1 itself uses nothing but
Kronecker's theorem and $|N(x)|\ge1$.
Without (4), Theorem 16.2 gives only $m_K^2\ge\frac1\pi1.2159^e0.0856^s$, which is not enough: the factor $36^s$ is essential.

## 7. Files (`../code/N/phase16/`)

- `needs.py/.log`: for each $(e,s)$, $s\le10$, and each admissible $w_K$: the geometric mean of $k_i\log M(u_i)$ needed by
  the $\ell^1$ route (state before Theorem 16.1; assumes Lehmer's constant as minimum in the degree).
- `recip_enum.c` (compile: `gcc -O2 -o recip_enum recip_enum.c -lm`; arguments `g B mode c1lo c1hi Kmax`; keep
  $\cosh(K_{\max}\log B)$ below $10^{18}$), `classify.gp`; survivor lists `surv_*.txt` (the three largest were deleted,
  rerun to regenerate); logs `m1_g*_B1.3.log` (all reciprocal, degree $\le10$), `g3_B3.log`, `g4_B2.log`, `g5_B1.45.log`,
  `g5_B2.6.log`, `g6_B1.7.log`, `g7_B1.4.log`, `g7_B2.0.log`, `g8_B1.24.log`, `g9_B1.25.log`, `g10_B1.24.log`
  (format: $M$, type $(e,l,s)$, polynomial; the "no real roots" runs also list some polynomials with real roots,
  for which they are not complete).
- `packing_test.gp/.log`, `end_to_end.gp/.log`: section 4 (14 s and 20 s).
- `bound_table.py/.log`: the bound of Theorem 16.2, and of Remark (3) for $l\ge1$.
