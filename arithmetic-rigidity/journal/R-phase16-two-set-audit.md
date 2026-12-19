# R, phase 16: audit of N-phase15 (two-set constants at Lorentzian and complex places)

Auditor R, 19 Dec 2026. Object: `N-phase15-complex-places.md`, `../code/N/phase15/`. My scripts and logs:
`../code/R/phase16/`. I re-derived every displayed line of Sections 1 and 2 by hand, checked the integrals with
mpmath (30 digits), searched for counterexamples numerically, read Sections 8 to 11 of `paper/dense-subsets-nc.tex`
([NC]) for the constant, and recomputed Corollary 15.4 from its stated inputs.

## 0. Verdicts

| Statement | Verdict | Probability correct |
|---|---|---|
| Theorem 15.1 ($\varkappa_L=1$) | **correct**; proof complete | 98% |
| Theorem 15.2 ($\varkappa_C=6/\pi$) | **correct**; proof complete, the three flagged steps hold | 97% |
| Corollary 15.3 ($\kappa^{\rm sub}_K=2^l6^sm_K$) | **correct given [NC]**: the constant enters [NC] only through Lemma 8.1 in the form proved here | 95% (given [NC]) |
| Corollary 15.4(a) ($l\ge1$) | **correct given Theorem 13b.1** | 94% |
| Corollary 15.4(b) ($l=0$, $s=1$) | **correct**; $e=1,2$ now also confirmed by my own enumeration, $e=3,4$ need only Voutier | 92% |
| Corollary 15.4(c) ($l=0$, $s\ge2$) | **correct given the memory-quoted tables and Voutier**; the list of what stays open is stated too coarsely (fix 3) | 88% |

No counterexample to either theorem was found. Nothing is wrong; four small fixes are listed in Section 5.

## 1. Theorem 15.1, line by line

- Step 1. For $x\ne x'$ with nonempty sections the image contains $(x-x')(W_x-W'_{x'})$, and
  $|W_x-W'_{x'}|\ge a(x)+b(x')$ (Brunn-Minkowski on the line, compact sets). Correct; for $x=x'$ the bound is trivial.
- Step 2. $A_t$, $B_u$ are nonempty compact for $t\le h_a$, $u\le h_b$ (upper semicontinuity). From $|x-x'|\le D$ on
  $A_t\times B_u$: $\mathrm{diam}A_t+\mathrm{diam}B_u\le2D$. Correct, so (1.1) holds.
- Step 3. $t+u(t)=h_b-t(1-\lambda)/\lambda$; $\int_0^{h_a}\beta(u(t))\,dt=\lambda|W'|$; the integral is
  $\lambda\log(1/\lambda)/(1-\lambda)$; and $(1+\lambda)\min\le|W|+\lambda|W'|$. All checked. Result
  $\min(|W|,|W'|)\le M\,x/\sinh x\le M$.
- Equality: diamond, area 2, image $[-1,1]$. Also every image of the diamond under $(x,y)\mapsto(ax,y/a)$ and
  translations (the problem is invariant under these).
- $\min$ versus $\sqrt{|W||W'|}$: the theorem is stated with $\min$, which is what [NC] needs. The geometric-mean form
  is not proved by this argument (it does hold for the diamond against its dilates: ratio $(1+\lambda)^2/4\lambda$);
  my optimiser over pairs of convex polygons found nothing below $1.0078$ for it. Open, not needed.
- Degenerate cases: if $|W|=0$ or $|W'|=0$ the statement is empty. If both are positive, $M>0$ follows.

## 2. Theorem 15.2, line by line

- Step 1: the image contains $(z-z')(W_z-W'_{z'})$, of area $|z-z'|^2|W_z-W'_{z'}|$, and Brunn-Minkowski in
  $\mathbb R^2$ gives $(\sqrt a+\sqrt b)^2$. Correct.
- Step 2: $A_t-B_u$ lies in the disc of radius $\sqrt M/(\sqrt t+\sqrt u)$ about $0$; Brunn-Minkowski again. (2.1) correct.
- Step 3: $|W|=\int\alpha=\int_{G_a}4xy$ ($t=y^2$, $\alpha=\int_0^{\sqrt\alpha}2x\,dx$); the product bound follows from (2.1) and
  monotonicity; $G_a$ is star-shaped because $\alpha$ decreases. Correct.
- **Step 4 (flagged).** Jacobian of $(q,s)\mapsto(qe^{-s/2},qe^{s/2})$ is $q$; $4xy=4q^2$; so the weight is $4q^3$.
  $(x+x')(y+y')=q^2+q'^2+2qq'\cosh\frac{s-s'}2$. Hence $|s-s'|\le D(q,q')$ on $E_q\times E'_{q'}$, and as on the line
  $E_q\subset[\sup E'_{q'}-D,\inf E'_{q'}+D]$, so $|E_q|+|E'_{q'}|\le\mathrm{diam}+\mathrm{diam}\le2D$. **Correct.**
- Step 5: $2\,\mathrm{arcosh}(c/2q^2-1)=4\,\mathrm{arcosh}(\sqrt c/2q)$ ($\cosh2v=2\cosh^2v-1$); the substitution gives
  $c^2\int v\sinh v\cosh^{-5}v=c^2/6$ (mpmath: $0.1666\ldots$). Correct.
- **Step 6 (flagged), closed form.** By parts: with $h(w)=(1/w-1-\kappa^2)/2\kappa$,
  $h^2-1=(1-pw)(1-rw)/(4\kappa^2w^2)$, $\frac{d}{dw}\mathrm{arcosh}\,h=-1/(w\sqrt{(1-pw)(1-rw)})$, boundary terms vanish
  ($h(1/p)=1$). So $I=4\int_0^{1/p}w\,dw/\sqrt{(1-pw)(1-rw)}$. Definition, by-parts form and closed form agree to
  $2\cdot10^{-23}$ at eight values of $\kappa\in[0.001,0.999]$ (`flagged_steps.log`); $I(1)=1/3$. The algebra
  $I/(1+\kappa^{-4})=(x\cosh x-\sinh x)/(2\sinh^3x\cosh2x)$ checked by hand. **Correct.**
- **Step 6 (flagged), the inequality.** Series proof: $3(x\cosh x-\sinh x)=\sum_{n\ge1}6n\,x^{2n+1}/(2n+1)!$ and
  $\sinh^3x=\frac14(\sinh3x-3\sinh x)=\sum_{n\ge1}\frac{3^{2n+1}-3}{4}x^{2n+1}/(2n+1)!$; and $24n+3\le3^{2n+1}$ for
  $n\ge1$ (equality at $n=1$, then induction). So $3(x\cosh x-\sinh x)\le\sinh^3x\le\sinh^3x\cosh2x$ for $x\ge0$,
  with equality only at $x=0$. The author's derivative argument is also valid. **Correct.**
- Equality: $\{|z_1|+|z_2|\le1\}$, volume $\pi^2/6$, image the unit disc.

## 3. Numerics (no violation anywhere)

| Test | Smallest ratio image / $\min(\lvert W\rvert,\lvert W'\rvert)$ | Claimed bound |
|---|---|---|
| $\mathbb R^2$: diamond; squeezed diamond with itself ($a=3,30$) | $1.0000$ (exact) | $1$ |
| $\mathbb R^2$: square $2$; disc $1.273$; thin rectangles $2$; triangle $2.5$; diamond vs disc $1.13$ | $\ge1.13$ | $1$ |
| $\mathbb R^2$: optimiser, pairs of convex polygons (3 to 8 vertices, 240 starts), exact $M$ | $1.0058$ (near-diamonds) | $1$ |
| $\mathbb R^2$: same, with $\sqrt{\lvert W\rvert\lvert W'\rvert}$ | $1.0078$ | (not claimed) |
| $\mathbb R^2$: staircase diamonds $n=2..32$, exact | $2,\ 1.33,\ 1.14,\ 1.067,\ 1.032$ | $1$ |
| $\mathbb R^2$: truncated $\{\lvert xy\rvert\le1\}$ ($T=2,4,8$); crosses near the axes; two far pieces | $1.34$; $2.2$; $12$ | $1$ |
| $\mathbb R^2$: annealing over unions of grid cells, $n=4,6,8$, $W=W'$ and $W\ne W'$, exact | $1.333$ | $1$ |
| $\mathbb C^2$: diamond (inner staircase, 5000 steps) | $1.9106$ | $6/\pi=1.9099$ |
| $\mathbb C^2$: ball $2.547$ ($8/\pi$); bidisc $5.093$ ($16/\pi$); $\lvert z_1\rvert^p+\lvert z_2\rvert^p\le1$, $p=0.5,0.7,1.5,3$ | $\ge2.27$ | $1.9099$ |
| $\mathbb C^2$: truncated $\{\lvert z_1z_2\rvert\le1\}$; sets near the axes; products of annuli | $\ge3.3$ | $1.9099$ |
| $\mathbb C^2$: diamond vs dilated or squeezed diamond | $\ge3.06$ (geometric mean: $\ge1.959$) | $1.9099$ |
| $\mathbb C^2$: relaxed planar problem, star-shaped pairs, 3 to 13 knots, $c^2/(6\min V)$ | $1.0036$ ($G=G'$), $1.025$ ($G\ne G'$) | $1$ |
| $\mathbb C^2$: products of ellipses (raster); union of two bidiscs (raster) | $\ge5.1$; $\ge15$ | $1.9099$ |

Not run to completion: the thinnest ellipse case and the staircase optimiser are weak tests (the latter stalls at
$2.4$); the two flagged integrals and the relaxed problem are the tests that matter.

## 4. Corollary 15.3: how the constant enters [NC]

- Measures. $K_{\mathbb R}=\mathbb C^e\times(\mathbb R^2)^l\times(\mathbb C^2)^s$ and $F_{\mathbb R}=\mathbb R^{e+l}\times\mathbb C^s$ carry
  standard Lebesgue measure ($\mathrm{vol}\,\mathsf B(R)=\pi^{e+2s}4^lx$, $\mathrm{vol}\,\mathfrak T_c=c^g2^l\pi^s$). These are the
  measures of Theorems 15.1 and 15.2 (four-dimensional volume in $\mathbb C^2$, planar area in $\mathbb C$).
- Theorem 8.2 (induction over places) uses Lemma 8.1 exactly once per place, for two compact sections
  $X_y,X_{y'}\subset K_\rho$ with unweighted Lebesgue measure, in the form $c_\rho\min(|X_y|,|X_{y'}|)$. The $\min$ form is
  what the layer-cake step needs. No weighted measure and no further property of the lemma is used.
- The fibre measure $\sigma_{t,\delta}$ (weighted, infinite at infinity) appears only in Proposition N through
  "$\sigma_{t,\delta}$ charges every neighbourhood", that is, to pass from $\mathbf N(Z-Z)$ to $\{\Psi_H>0\}$. The constant
  there is $c_\infty$ of Theorem 8.2 and nothing else. Propositions F and 10.1 do not contain the constant.
- Last display of Section 10: $\beta_Kc_\infty\,2^{-e-s}\sqrt{|d_F|N\mathfrak d}=m_K(2\varkappa_L)^l(\pi\varkappa_C)^s$; checked against
  (1.1) of [NC] ($m_K=\beta_K(2/\pi)^e2^{-l}(2\pi)^{-s}\sqrt{\cdot}$). With $\varkappa_L=1$, $\varkappa_C=6/\pi$: $2^l6^sm_K$, which is the
  diamond's upper bound in Proposition 1.2. So $\kappa^{\rm sub}_K=2^l6^sm_K$, and $\mathrm{MS}^*(K,\kappa)$ for all $\kappa<2^l6^sm_K$
  by the argument of Corollary 1.3(a) with $\tau_0=1-\kappa/\kappa_K$. **Correct given [NC].**

## 5. Corollary 15.4 recomputed

Thresholds: $0.973^2=0.946729$ (the note writes $0.9467$; no entry lies between) and $0.783^2=0.613089$.

**(a)** $0.1344\cdot2.4317\cdot4=1.3073$, $36\cdot0.15925=5.733$. Correct; rests only on Theorem 13b.1 (audited in phase 14).

**(b)** Prefactor $\frac1{\pi w}4.863^e13.305^s\prod t'$ re-derived from (2.3) and Lemma 9.5 of phase 9.

| $(e,0,1)$ | $w\le$ | bound for $\kappa_K^2$ | needs | rests on |
|---|---|---|---|---|
| $(1,0,1)$ | 6 | $4.459\log M(u)=1.504$ | $M(u)\ge1.2365$ in degree 6 (weak: $1.147$) | my enumeration: minimum $1.4012684$ (`mahler_deg68.log`, floating point) |
| $(2,0,1)$ | 12 | $8.347\log M(u)\ge1.355$ ($2.06$ with $1.2806$) | $M(u)\ge1.120$ in degree 8 | my enumeration of 21 million polynomials: minimum $1.2806382$ |
| $(3,0,1)$ | 6 | $13.2$ (without $t'$) | $\log M(u)\ge0.0090$, $\deg u=10$ | Voutier at $d=10$ gives $0.0118$; no table needed |
| $(4,0,1)$ | 18 | $27$ | $\log M\ge0.0072$, $\deg u\in\{6,12\}$ | Voutier at $d=12$ ($0.0122$) and the degree 6 enumeration |
| $e\ge5$ | | Prop. 13b.4(a) | $\log M\le0.0005$ | Voutier at every even degree $\ge4$ gives $\ge0.0033$; no table needed |

So (b) no longer depends on Boyd's tables: only on Voutier's theorem (quoted from memory, both readings
$\log M>\frac14(\cdot)^3$ and $M>1+\frac14(\cdot)^3$ suffice) and on two floating-point enumerations.

**(c)** Reproduced `l0_table.log` exactly ($e_0=2,7,11,13,14,19,21,23,27,29,33$), under both readings of Voutier.
The exact set of signatures $(e,0,s)$ that remain open is smaller than "$e<e_0(s)$":

| $s$ | open at $0.973$ | open at $0.783$ |
|---|---|---|
| 2 | $e=1$ ($\kappa_K^2\ge0.782$) | none |
| 3 | $e=1,2,5,6$ | $e=1,2,5,6$ |
| 4 | $e=1..8,\,10$ | $e=1..8$ |
| 5 | $e=1..12$ | $e=1..11$ |
| 6 | $e=1..13$ | $e=1..13$ |
| 7 | $e=1..16,\,18$ | $e=1..16$ |
| 8 to 12 | $e\le20,22,26,28,32$ | the same |

What rests on memory-quoted tables (Lehmer's number minimal for every degree $\le20$): all closed cases with
$2e+4s\le20$, that is $(2..6,0,2)$, $(3,0,3)$, $(4,0,3)$, and $(1,0,2)$ at the weak threshold (needs $M(u)\ge1.1546$ in
degree 10). Everything closed with $2e+4s>20$ rests on Voutier. Thin margins: $(2,0,2)$: $0.9759$ against $0.9467$
($1.559$ with the degree 12 minimum $1.2278$); $(12,0,5)$ at the weak threshold: $0.623$ to $0.640$ against $0.613$.
With no tables at all (Voutier only), $s=2$ is closed for $e\ge11$, $s=3$ for $e\ge16$.

## 6. Fixes

1. Sextic case: the note excludes $\deg u=2$ only for a real quadratic subfield. Add: an imaginary quadratic unit
   is a root of unity, and $\deg u=3$ is impossible ($\tau$ acts on $\mathbb Q(u)$ with $\tau u=u^{-1}$, odd degree forces
   $\tau u=u$, $u^2=1$).
2. Write the strong threshold as $0.973^2=0.94673$.
3. Replace "open: $l=0$, $s\ge2$, $e<e_0(s)$" by the table above ($(3,0,3)$, $(4,0,3)$, $(9,0,4)$, $(17,0,7)$ are
   closed).
4. `l0_table.py` uses $\log M\ge\frac14(\cdot)^3$ while phase 13 quotes $M>1+\frac14(\cdot)^3$. The table does not
   change for $s\le12$; state one form and look the theorem up.
5. [NC]: the sentences "We do not know the values of $\varkappa_L$ and $\varkappa_C$" (after Lemma 8.1) and Remark 11.1(1)
   are superseded once Theorems 15.1 and 15.2 are accepted.

## 7. Files (`../code/R/phase16/`)

`flagged_steps.py/.log` ($I(\kappa)$ three ways, the one-set integral, the series inequality);
`lorentz_audit.py/.log` (named sets, convex optimiser, grid annealing, exact image measure);
`complex_audit.py/.log`, `complex_relaxed.py/.log`, `complex_two_bidiscs.py/.log`;
`mahler_deg68.py/.log` (degree 6 and 8); `cor154_table.py/.log`, `cor154_extra.log` (Corollary 15.4).
