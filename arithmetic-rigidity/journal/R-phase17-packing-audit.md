# R, phase 17: audit of N-phase16 (packing in $T^e\times(\mathbb R^\times)^l\times(\mathbb C^\times)^s$; the last signatures)

Auditor R, 19 Dec 2026. Object: `N-phase16-last-signatures.md`, `../code/N/phase16/`. My scripts and logs:
`../code/R/phase17/`. I re-derived every displayed line of Sections 2 and 3 by hand, re-derived Lemma 9.4, (2.3) and
Lemma 9.5 of phase 9 for $l=0$ and arbitrary $w_K$, computed everything independently in PARI on 1347 fields
($w_K$ up to 30, degree of $K$ up to 24), and re-enumerated type $(1,0,2)$ by a different method.

## 0. Verdicts

| Statement | Verdict | Probability correct |
|---|---|---|
| Lemma 16.A (volume of $G/\Gamma$) | **correct** | 99% |
| Lemma 16.B (avoidance; exponents 1, 1, 1 in $\Phi$, so $\lvert N_{F/\mathbb Q}x\rvert=\Phi^2$) | **correct** | 99% |
| Theorem 16.1 | **correct**; proof complete | 98% |
| Theorem 16.2, middle expression and its minima | **correct after fix** (two rounded constants, fixes 1 and 2; nothing else changes) | 97% given (2.3), Lemma 9.5, Cor. 15.3 |
| Corollary 16.3 | **correct after fix 1** ($1.533$ instead of $1.534$ for $l=0$); the threshold statement $\kappa_K^2\ge1.2369>0.9467$ needs no fix | 96% given its inputs (Section 5); about 90% including the inputs |
| Prop. 16.4 | (b) for $(1,0,2)$ **confirmed** by my own enumeration; the rest not re-enumerated (not used by Cor. 16.3) | 90% |
| Section 4, `end_to_end` | the test is valid, the reported numbers are not $\kappa_K^2$ (fix 3) | |

No counterexample, no near-equality. Nothing is wrong in substance.

## 1. Theorem 16.1, line by line

- **Setting.** $u\,\tau u=1$ gives, for every embedding $\sigma$ of $K$, $\sigma(u)\,\sigma\tau(u)=1$, and $\sigma,\sigma\tau$ are the two
  embeddings above $\sigma|_F$. Euclidean place: $\sigma\tau=\bar\sigma$, so $|\sigma u|=1$. Lorentzian: two real values with product 1.
  Complex place of $F$: four embeddings $\sigma,\sigma\tau,\bar\sigma,\bar\sigma\tau$, with $\sigma(u)\sigma\tau(u)=1$ exactly (not only in absolute
  value). $\Phi$ does not depend on the choice of $\sigma_\rho$ ($\mu\to\mu^{-1}$ and $\mu\to\bar\mu$ fix every factor). Correct.
- **Lemma 16.A.** $\ker\pi=C$ compact of volume $(2\pi)^{e+s}2^l$; $\Gamma\cap C=\mu_K$ (Kronecker; every root of unity is in
  $U^1$ because $\tau$ is complex conjugation), so $w_K$ is the number of roots of unity of $K$, as needed.
  $\mathrm{vol}(G/\Gamma)=\mathrm{covol}(\Lambda)\,\mathrm{vol}(C)/w_K$. The measure $da$ on the $a_\rho$ is the one in which $\mathrm{covol}(\Lambda)$ is taken,
  and $\mathrm{Reg}^1=2^s\mathrm{covol}(\Lambda)$ agrees with phase 8 ($n_\rho=2$ at complex places). Correct.
- **Lemma 16.B.** $x=2-u-u^{-1}=2-(u+\tau u)\in O_F$, $x\ne0$ for $u\ne1$. $|\rho(x)|=|\mu-1|^2/|\mu|$ at every place;
  $=4\sin^2(\theta/2)$ (Euclidean), $=2\cosh a-2\cos\varphi$ (complex). The norm takes real places once and complex places twice:
  $|N_{F/\mathbb Q}x|=\prod_{\rm Eucl}4\sin^2\frac\theta2\prod_{\rm Lor}\frac{|\mu-1|^2}{|\mu|}\prod_{\rm cx}(2\cosh a-2\cos\varphi)^2=\Phi^2$. So the exponents are:
  Euclidean $2|\sin\frac\theta2|$ to the first power, Lorentzian $|\mu-1|/|\mu|^{1/2}$ to the first power, complex
  $2\cosh a-2\cos\varphi$ to the first power (second power in $2\sinh r$). **Correct.** Numerically $\Phi^2$ is an integer to
  $10^{-36}$ on all 1347 fields (about 30 000 units, torsion included), also with $l=1$.
- **Packing.** $G$ is abelian; if $VV^{-1}\cap\Gamma=\{1\}$ the translates $\gamma V$ are disjoint and $\mathrm{vol}(V)\le\mathrm{vol}(G/\Gamma)$, for
  any measurable $V$, symmetric or not, and with torsion in $\Gamma$ (a root of unity $\ne1$ has $\Phi\ge1$ like any other
  element, so it is excluded from $VV^{-1}$ by the same inequality). No compactness of $G$ is used. Correct.
- **Volume.** $(2\alpha')^e\cdot c'^{\,l}\cdot(\pi r'^2)^s$ in the measure of Lemma 16.A (interval $|a|\le c'/2$ on the component $\mu>0$;
  disc in $(a,\varphi)$, injective in $\mathbb R\times\mathbb R/2\pi$ as $r'<\pi$). Dividing by $(2\pi)^{e+s}2^l/w_K$:
  $w_K(\alpha/\pi)^e(c/2)^l(r^2/2)^s$. Correct.
- **Maximum on $VV^{-1}$.** Euclidean: $|\theta|\le2\alpha'\le\pi$, $2|\sin\frac\theta2|\le2\sin\alpha'$. Lorentzian: quotient positive,
  $|a|\le c'$, $2\sinh\frac{|a|}2\le2\sinh\frac{c'}2$. Complex: the quotient has a representative with $a^2+\varphi^2\le4r'^2<\pi^2$;
  on $a^2+\varphi^2=R^2$, $R<\pi$: $\frac{d}{d(\varphi^2)}(\cosh a-\cos\varphi)=\frac{\sin\varphi}{2\varphi}-\frac{\sinh a}{2a}\le0$, maximum at $\varphi=0$, equal
  to $2\cosh R-2=4\sinh^2(R/2)$, increasing in $R$. So the maximum on the disc is $4\sinh^2r'$. **Correct**; the
  hypothesis $r<\pi/2$ is exactly what this step needs.
- Check $l=s=0$: $w_K\le6^e$ for CM fields, equality for $\mathbb Q(\sqrt{-3})$. Correct.

## 2. Theorem 16.2 and Corollary 16.3

- **(2.3) and Lemma 9.5 at $l=0$, any $w_K$.** I re-derived Lemma 9.4 ($h_K/h_F\ge\iota\,2^{r-1-l-s}$: Chevalley with
  $r+e$ ramified places, $[O_F^\times:N O_K^\times]=2^{e+l+s}/\iota$), $A/\iota\ge2^{1-l-s}\prod t'\,E_{\rm in}$ and (2.3) from (2.1).
  Nowhere is $w_K=2$ or $l\ge1$ used; $w_K$ enters only as $1/w_K$ from the class number formula of $K$. Lemma 1.1 of
  phase 8 needs $\mu_K\subset O_F^\times U^1$ (true) and $O_F^\times\cap U^1=\{\pm1\}$ (true). Lemma 9.5 is a statement about an arbitrary
  number field ($\xi_F(1)\le\xi_F(2)$); recomputed. **Valid for $l=0$.** Numerically (Section 3): $m_K^2/\text{rhs}(2.3)\ge1.001$ on
  all fields, with $w_K\in\{2,4,6,8,10,12,14,16,18,20,24,30\}$; the ratio would drop below 1 if a factor of $w_K$ were off.
- **Arithmetic.** $\frac2{\pi w}(\frac8\pi)^e(2\pi)^{-s}\cdot\frac12(\frac6\pi)^e(\frac{72}{\pi^3})^s\cdot2^s=\frac1{\pi w}(\frac{48}{\pi^2})^e(\frac{72}{\pi^4})^s$;
  times $w\,2^{-e}(r^2/2)^s$: $\frac1\pi(\frac{24}{\pi^2})^e(\frac{36r^2}{\pi^4})^s$; times $36^s$. With $\alpha=\frac\pi2$, $2^e(2\sinh r)^{2s}=1$,
  $r\le\mathrm{arsinh}\frac12=0.4812<\frac\pi2$. **Correct**, and $w_K$ cancels exactly.
- **Constants** (`btable.py/.log`, 30 digits): $B(1,1)=1.236967$, $B(2,1)=1.533597$, $B(3,1)=1.8835$, $B(1,2)=3.83237$,
  $B(2,2)=4.80691$, $B(1,3)=11.8319$. $B$ is increasing in $e$ and in $s$ and $\ge$ the corrected closed form on the grid
  $e<300$, $s<150$; minimum $B(1,1)$; with $t'\ge1.29904$ for odd $e$ the minimum is $B(2,1)=1.5336$; for $s\ge2$ it is
  $B(1,2)=3.832$, and $(1,0,2)$ has $\kappa_K^2\ge4.978$. The proof of the minimum through the closed form is sound
  once the closed form is corrected (fix 2).
- **Lemma C** (odd $e$ forces a ramified finite prime, so $\prod t'\ge1.29904$): re-derived (the character of $K/F$ is
  trivial on the idele $-1$ and equals $-1$ there exactly at the $e$ Euclidean places and possibly at ramified finite
  primes); every $t'\ge1.299$, smallest at $N\mathfrak p=3$. Correct. It is not needed for the threshold.

## 3. Numerics (`audit.gp`, `run1..3.gp`, `scan.gp`, logs beside them)

For $K=F(\sqrt d)$: $\tau$, $U^1$ as the kernel of $v\mapsto v\,\tau v$ on `bnf.fu`, $\Lambda$, $\mathrm{covol}(\Lambda)$, $\Phi$ on
$u=\zeta^j\prod v_i^{n_i}$, $m_K^2$ **from the definition (1.1) of phase 8** ($L(1,\chi)=\rho_K/\rho_F$, $E$ with the ramified factor and the
inert factor for $p\le150$, which only lowers it), $\prod t'$ from `rnfdisc`. Certified (`bnfcertify`, $K$ and $F$) where marked.

| family | fields | $w_K$ | $\min\frac{\mathrm{covol}}{\text{bound 16.1}}$ | $\min\Phi$ | $\min\frac{m_K^2}{\text{rhs (2.3)}}$ | $\min\frac{\Psi_F}{\text{9.5}}$ | $\min\frac{\kappa_K^2}{\text{bound 16.2}}$ |
|---|---|---|---|---|---|---|---|
| scan: complex cubic $F$, 9 values of $d$ $(1,0,1)$; quartic $F$ $(2,0,1)$ | 1269 | 2 to 12 | 3.729 ($y^3-y^2+2y+1$, $-3$) | 1 | 1.0028 | 4.74 | 29.9 |
| hand list, certified: $(1,0,1)$, $(2,0,1)$, $(1,0,2)$, $(3,0,1)$, $(1,1,1)$, $(1,1,0)$, $(2,1,0)$ | 45 | 2 to 8 | 3.739 ($\mathbb Q(\sqrt[3]2,\omega)$) | 1 | 1.008 | 2.49 | 30.4 |
| $\mathbb Q(\zeta_5)$, $\mathbb Q(\zeta_8)$, $\mathbb Q(\zeta_{12})$ times cubic: $(2,0,2)$ (12 certified) | 20 | 4 to 12 | 107 | 1 | 1.006 | 95 | $1.9\cdot10^4$ |
| $\mathbb Q(\zeta_7)$, $\mathbb Q(\zeta_9)$ times cubic: $(3,0,3)$, degree 18 | 4 | 14, 18 | 2797 | 1 | 1.004 | 2291 | $6.6\cdot10^6$ |
| $\mathbb Q(\zeta_5),\mathbb Q(\zeta_8),\mathbb Q(\zeta_{12})$ times quartic $(4,0,2)$; $\mathbb Q(\zeta_5)$ times quintic $(2,0,4)$ | 5 | 8 to 12 | 5516 | 1 | 1.004 | 900 | $1.4\cdot10^7$ |
| $\mathbb Q(\zeta_{15}),\mathbb Q(\zeta_{16}),\mathbb Q(\zeta_{20}),\mathbb Q(\zeta_{24})$ times $y^3-y-1$: $(4,0,4)$, degree 24 | 4 | 16 to 30 | $1.0\cdot10^6$ | 1 | 1.001 | $4.7\cdot10^5$ | $5\cdot10^{11}$ |

No inequality fails. $\min\Phi=1$ exactly when $3\mid w_K$ ($u=\zeta_6$) and for some non-torsion units. The smallest
$\kappa_K^2$ found is $47.99$ ($F$ of discriminant $-87$, $d=-3$; this is $36\cdot1.1549^2$, the sextic minimum of phase 8 N3).
Theorem 16.1 loses a factor $\ge3.7$, Lemma 9.5 a factor $\ge4.7$, (2.3) almost nothing. Limits: degree $\ge12$ uncertified
(GRH); for $l\ge1$ only 7 fields, with the one parameter choice of Remark (3).

Prop. 16.4, type $(1,0,2)$ (`trace_enum.py/.log`, `trace_check.log`): all quintic trace polynomials $Q(t)$, $t=z+1/z$,
with one real root in $(-2,2)$, two complex pairs and $M\le1.9$ (Newton sums, then eigenvalues; $7.2\cdot10^6$ candidates):
exactly two irreducible ones up to $t\to-t$, $M=1.875721$ (the polynomial stated in Prop. 16.4(b)) and $M=1.898983$.
Agrees with the author.

## 4. Fixes

1. $B(2,1)=1.53360$, so "$\ge1.534$" (Theorem 16.2, Corollary 16.3, Section 3) must read **$\ge1.533$**.
2. The closed form $\frac1\pi(1.2159)^e(3.0808)^s$ rounds $12/\pi^2=1.215854$ **up**. As stated it is false for large $e/s$ (for $s=1$: from $e\approx2000$)
   (at $(e,s)=(2500,1)$ it exceeds the middle expression by 1.8%). Write $\frac1\pi(1.2158)^e(3.0808)^s$
   ($1296\cdot0.926259/(4\pi^4)=3.08089$). The minima of the proof become $1.7624$ and $5.429$; conclusions unchanged.
3. `end_to_end.gp` leaves out the ramified Euler factor $\prod_{\rm ram}(1-N\mathfrak p^{-1})^{-1}$ of $E$, so its "kappa^2" is too small
   by that factor ($1.5$ for $\mathbb Q(\sqrt[3]2,\omega)$: true $\kappa_K^2=48.85$, not $32.59$). The test stays valid (it is harder to pass),
   but "smallest $\kappa_K^2$ seen: $32.6$" and "smallest ratio $17.8$" in Section 4 are not values of $\kappa_K^2$; and with that
   factor missing the logged values would violate (2.3) itself.
4. Section 0 (v) and Section 6 (4) call Corollary 15.3 unreviewed; it was audited in `R-phase16-two-set-audit.md`
   (correct given [NC]).

## 5. What Corollary 16.3 rests on

| # | Ingredient | Used for | Status |
|---|---|---|---|
| 1 | Definition (1.1) of $m_K$ and its class-number form (1.2), phase 8 | meaning of $m_K$ | algebra audited (R-phase10); recomputed numerically here. That $m_K$ is the right constant is [NC] |
| 2 | Lemma 1.1 (phase 8), Lemmas 9.3, 9.4, inequality (2.3) (analytic class number formula, Chevalley) | $l=0$ | audited R-phase10; re-derived here for $l=0$, any $w_K$; tested on 1347 fields |
| 3 | Lemma 9.5 (monotonicity of $\xi_F$ on $[1,2]$) | $l=0$ | audited R-phase10; re-derived here |
| 4 | Theorem 16.1 (Kronecker, $\lvert N x\rvert\ge1$, packing) | $l=0$ | audited here |
| 5 | Corollary 15.3, $\kappa_K=2^l6^sm_K$ | the factor $36^s$, essential | audited R-phase16: correct **given [NC]** (`paper/dense-subsets-nc.tex`, audits R-phase14 A and B) |
| 6 | Corollary 15.4(a) from Theorem 13b.1 | $l\ge1$: $\kappa_K^2\ge1.307$ | audited R-phase14 (signatures) and R-phase16 |
| 7 | Lemma C | only $1.533$ instead of $1.2369$ | audited R-phase14; re-derived here; not needed for the threshold |

## 6. The statement I sign

For every conjugation-stable non-real number field $K$, with $F=K\cap\mathbb R$ of signature $(e,l,s)$:

(i) for $\alpha\in(0,\frac\pi2]$, $c>0$, $r\in(0,\frac\pi2)$ with $(2\sin\alpha)^e(2\sinh\frac c2)^l(2\sinh r)^{2s}\le1$:
$\mathrm{covol}(\Lambda)\ge w_K(\alpha/\pi)^e(c/2)^l(r^2/2)^s$. Unconditional.

(ii) if $l=0$, $s\ge1$, with $m_K$ as in phase 8 (1.1): $36^sm_K^2\ge\frac{\prod t'}\pi(\frac{24}{\pi^2})^e(\frac{1296r^2}{\pi^4})^s$,
$r=\mathrm{arsinh}(2^{-1-e/(2s)})$; the right side is $\ge1.2369\prod t'$, hence $\ge1.533$ always and $\ge3.83$ for $s\ge2$.
Given the class number formula, Chevalley's formula and $\xi_F(1)\le\xi_F(2)$.

(iii) given in addition Corollary 15.3 and Theorem 13b.1: every non-CM $K$ has $\kappa_K^2\ge1.307$, above $0.9467$;
no signature is left.

Probabilities: (i) 98%; (ii) 97%; (iii) 96% given ingredients 5 and 6, about 90% with them.
