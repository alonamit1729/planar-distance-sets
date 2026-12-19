# N, phase 8: the non-CM hole

Investigator N, 19 Dec 2026. Task: exclude conjugation-stable, non-real, **non-CM** fields $K_0$ as fields of a
bounded box of a near-extremal set (the hole left by D7 §8–§10). Four routes R1–R4.
Scripts and logs: `../code/N/`. Tags as in `JOURNAL.md`. Nothing here was reviewed by a second reader.

Notation (D7 §8.1): $K=K_0=F(\sqrt{-q})$, $F=K\cap\mathbb R$, $\tau$ = complex conjugation, $g=[F:\mathbb Q]=e+l+2s$:
$e\ge1$ Euclidean real places of $F$ ($\rho(q)>0$; one complex place of $K$ above), $l$ Lorentzian real places ($\rho(q)<0$;
two real places of $K$ above, exchanged by $\tau$), $s$ complex places of $F$ (two complex places of $K$ above). Non-CM
means $l+s\ge1$. $r$ = number of finite primes of $F$ ramified in $K$; $\mathfrak d=\mathfrak d_{K/F}$; $\chi$ the character of
$K/F$; $\rho_F,\rho_K$ the residues of $\zeta_F,\zeta_K$; $E=\prod_{\mathfrak p\ \rm ram}(1-N\mathfrak p^{-1})^{-1}\prod_{\mathfrak p\ \rm inert}(1-N\mathfrak p^{-2})^{-1}$;
$U^1=\{u\in O_K^\times:u\tau(u)=1\}$ (rank $l+s$).

## 0. Summary

**Verdict.** The hole is not closed. It is reduced to: (i) a "routine but long" rewriting of D7 §§2–6 with truncated
fibres (the lemmas NC-A, NC-F, E$_{\rm nc}$; I checked the places where the non-CM case differs and found no obstruction,
§3.5), and (ii) one number-field inequality, NC-C: $m_K\ge0.79$ for every non-CM field. NC-C is **proved here for all
quartic and all sextic fields** (with the exact minima $1.3780$ and $1.1549$), is a finite effective computation in each
fixed degree, and is **open uniformly in the degree**, where it is a Brauer–Siegel-type statement about relative regulators that I could not find
in the literature (§3.4).

| route | result | status |
|---|---|---|
| R1 box structure forces CM? | **No.** The manuscript treats real embeddings exchanged by $\tau$ and off-circle multipliers explicitly (l. 2568–2581, 7474–7480, 7800, 7853–7857); nothing uses $\lvert\sigma u\rvert=1$. Full box sets of every non-CM field are bounded boxes with $D\le C_Kn/\sqrt{\log n}$ (Prop. 2.1). Only the constant can exclude them. | [FAILED as a route]; Prop. 2.1 [PROVED given an upper-bound sieve in $O_F$] |
| R2 constant | Exact formulas (1.2)–(1.4) for $m_K$. **Theorem N1**: every non-CM quartic field has $m_K\ge1.3780$, with equality exactly for $d_K=-507$ ($\mathbb Q(\lambda)$, $\lambda=1.7221$ the smallest quartic Salem number). **Theorem N3**: every non-CM sextic field has $m_K\ge1.1549$, with equality exactly for $K=F(\sqrt{-3})$, $d_F=-87$ (203 315 cubic fields checked, all certified). **Prop. N2**: in each degree, $m_K\ge0.79$ outside an effectively bounded finite set of fields. Scan in degree 8: min $3.77$. | Thm N1 [PROVED given Hua's bound; PARI certified]; Thm N3 [PROVED given Louboutin's bound, `nflist`; PARI certified]; Prop. N2 [PROVED given Louboutin, Dobrowolski]; scans [COMPUTED] |
| R2 machinery | MS$_{\rm nc}$ = D7 §6 with the substitutions of §3.5; three lemmas, difficulty 2, 2, 3 out of 5; NC-C in all degrees 4 out of 5 | [PROOF-DRAFT by substitution, not written line by line] |
| R3 Lorentzian geometry | The Lorentzian plane has $n$-point sets without null pairs with $(1.153+o(1))\,n/\sqrt{\log n}$ intervals (golden diamond), so a Lorentzian Erdős bound with constant $>0.7045$ is not contradicted, but it is a sharp-constant distinct-distance theorem in $\mathbb R^{1,1}$: out of reach. The split lattice $\mathbb Z^2$ has more ($n/(\log n)^{0.086}$, Ford). Reverse triangle inequality and the two-orders structure give only $D\ge$ longest chain $-1$. | [FAILED]; numbers [COMPUTED]; the structural remarks [PROVED] |
| R4 patterns | A triangle with rational ratios of squared sides exists in $P$ only if $K\supset$ an imaginary quadratic field, and then $l=0$. Quartic non-CM: $K$ has signature $(2,1)$, closure $D_4$, no such triangle at all. Sextic: three types; type $(e,l,s)=(1,0,1)$ contains $F(\sqrt{-3})$, where equilateral triangles exist, and these are exactly the fields of smallest $m_K$. Few distances cannot force a rational triangle by a soft argument: that statement is equivalent to excluding $l\ge1$. | [PROVED] classification; [FAILED] as an exclusion |

**Best overall statement** (§6). Conditionally on Price (A), (B$'$), (C$_\theta$) as in D7 §9, on MS$_{\rm CM}$ (D7 §6) and on
MS$_{\rm nc}$ (§3.5): every large $P$ with $D(P)\le c\,n/\sqrt{\log2n}$, $c<0.8757$, has $K(P)=\mathbb Q(\sqrt{-3})$ **or $K(P)$ is
a non-CM field of degree $\ge8$ with $m_{K(P)}<0.973$**; no such field is known (smallest value found in degree 8: $3.77$),
there are finitely many in each degree, and none of degree 4 or 6.

## 1. The constant $m_K$: exact formulas

D7 §8.4 [HEURISTIC there; it is the constant that MS$_{\rm nc}$ gives, §3.5]:
$$m_K=\beta^{\rm nc}_K\Big(\frac2\pi\Big)^{e}\Big(\frac12\Big)^{l}\Big(\frac1{2\pi}\Big)^{s}\sqrt{|d_F|\,N\mathfrak d},\qquad
\beta^{\rm nc}_K=2^{1-r}\sqrt{\frac{L(1,\chi)\,E}{\pi\,\rho_F}} . \tag{1.1}$$
**Derivation of $\beta^{\rm nc}_K$ [PROOF-DRAFT; this is NC-A's constant].** Let $\mathcal N$ be the set of integral ideals of $F$
with even valuation at every inert prime. $\sum_{\mathfrak n\in\mathcal N}N\mathfrak n^{-w}=(\zeta_F(w)L(w,\chi))^{1/2}\prod_{\rm ram}(1-N\mathfrak p^{-w})^{-1/2}\prod_{\rm inert}(1-N\mathfrak p^{-2w})^{-1/2}$,
so by Delange $\#\{\mathfrak n\in\mathcal N:N\mathfrak n\le x\}\sim b\,x/\sqrt{\log x}$, $b=\sqrt{\rho_K E/\pi}$ ($\rho_K=\rho_FL(1,\chi)$). Twisting by
Hecke characters $\psi$ of $F$ unramified at the finite places gives $(L(w,\psi)L(w,\psi\chi))^{1/2}\times$(holomorphic), singular
at $w=1$ only for $\psi\in\{1,\chi\}$, and $\psi=\chi$ is possible only if $r=0$. So among the elements $\nu$ of a box of $F\otimes\mathbb R$
positive at the Euclidean places the proportion with $(\nu)\in\mathcal N$ is $b/(\rho_F\sqrt{\log x})$ if $r\ge1$ and twice that if
$r=0$ (then $\chi((\nu))=\prod_{\rho\ \rm Eucl}\mathrm{sgn}\,\rho(\nu)=1$ on the box and $\chi=1$ on $\mathcal N$). By Hasse's norm theorem
$\nu\in N(K^\times)$ iff moreover the $r$ symbols at the ramified primes are $+1$; their product is $1$ on the box (product
formula; the Lorentzian and complex places impose nothing), so $2^{1-r}$ of the classes survive when $r\ge1$. Both
cases: density $2^{1-r}b/(\rho_F\sqrt{\log x})$, **the same for every sign pattern at the Lorentzian places**. Passing
from $N(K^\times)$ to $N(\mathfrak a)$ costs a set of relative density 0 (the class condition of D7 Lemma G / E6 LG(a)).
The geometric factor: $\mathrm{covol}(\mathfrak a)/\mathrm{covol}_F(\mathfrak n_0)=2^{-e-s}\sqrt{|d_F|N\mathfrak d}$ and E6's NK$_\infty^{\rm gen}$
constants $\frac4\pi,\frac12,\frac1\pi$.

**Class number formula.** With $\rho_K=2^{2l}(2\pi)^{e+2s}h_KR_K/(w_K\sqrt{|d_K|})$, $\rho_F=2^{e+l}(2\pi)^sh_FR_F/(2\sqrt{|d_F|})$,
$|d_K|=d_F^2N\mathfrak d$ [PROVED, algebra; checked numerically against (1.1) on $d_K=-507$]:
$$m_K^2=\frac{4^{2-r}E}{\pi}\Big(\frac2\pi\Big)^{e}4^{-l}(2\pi)^{-2s}\,|d_F|\sqrt{N\mathfrak d}\ \frac{h_KR_K}{w_K\,h_F^2R_F^2}
=\frac{4^{1-r}E\sqrt{N\mathfrak d}}{\pi}\Big(\frac8\pi\Big)^{e}\frac{h_KR_K}{w_K\,\rho_F^{2}} . \tag{1.2}$$
(For $F=\mathbb Q$, $e=1$: $4^{1-r}(8/\pi^2)\sqrt{|d|}hE/w$, C2 (2.2).) The second form is remarkable: all places of $F$
other than the Euclidean ones have disappeared into $R_K$ and $\rho_F$.

**Relative regulator.** Let $\mathrm{Reg}^1=|\det(n_\rho\log|\sigma_\rho u_i|)|$, $u_i$ a basis of $U^1$ modulo torsion, $\rho$ over the
$l+s$ non-Euclidean places, $\sigma_\rho$ one of the two places of $K$ above $\rho$, $n_\rho=1,2$ for real, complex $\rho$.

*Lemma 1.1 [PROVED].* $[O_K^\times:O_F^\times U^1]\le2^{e+l+s-1}$ and
$R_K/R_F=2^{e-1+l+s}\,\mathrm{Reg}^1/[O_K^\times:O_F^\times U^1]\ \ge\mathrm{Reg}^1$; if $e=1$ the index is $\le2^{l+s}$.
*Proof.* $v\mapsto v\tau(v)$ maps $O_K^\times$ to $O_F^\times/(O_F^\times)^2$ (order $2^{e+l+s}$) with kernel $O_F^\times U^1$ (if $v\tau v=\eta^2$ then
$v/\eta\in U^1$), and its image consists of classes positive at the Euclidean places, so it does not contain $-1$: order
$\le2^{e+l+s-1}$. The logarithmic lattice of $O_F^\times U^1$ in $\mathbb R^{e+2l+2s}$ (coordinates $n_w\log|\cdot|_w$ over the places $w$ of $K$) is
the orthogonal sum of a symmetric part ($O_F^\times$; entries $2\ell_\rho$ at a Euclidean place, $(\ell_\rho,\ell_\rho)$ at a Lorentzian one,
$(2\ell_\rho,2\ell_\rho)$ at a complex one, $\ell_\rho=\log|\rho\,\cdot|$), of covolume $2^{e-1}2^{(l+s)/2}\sqrt{e+2l+2s}\,R_F$, and an antisymmetric part
($U^1$; entries $0$, $(a,-a)$, $(2a,-2a)$), of covolume $2^{(l+s)/2}\mathrm{Reg}^1$; the regulator is the covolume divided by
$\sqrt{e+2l+2s}$. $\square$ (Checks [COMPUTED]: $d_K=-507$: $R_K/R_F=0.5435=\log1.7221$, index 2. Sextic $d_K=-22707$:
$R_K/R_F=1.3436=2\log1.9577$, index 2.)

With Chevalley's ambiguous class number formula, $h_K\ge h_F\,2^{r+e-1}/[O_F^\times:O_F^\times\cap NK^\times]\ge h_F2^{r-1-l-s}$
[SOURCE-CLAIM: Chevalley; $(O_F^\times)^2\subset NK^\times$], and $h_F\mid h_K$ (the norm on class groups is onto because
$K/F$ ramifies at a real place) [PROVED, class field theory].

## 2. Route R1: does the box structure force CM?  No.

**Reading [SOURCE-CLAIM, lines of `89-proof.tex`].** Definition of a box, l. 151–165: field conjugation-stable, radii
"the same at conjugate embeddings", no condition on the signature. `sub:degree-1`, l. 2568–2581: the orbits of embeddings under
$\tau$ and conjugation are of three types, "(1) two real embeddings exchanged by $\tau$; (2) a pair of conjugate complex
embeddings exchanged by $\tau$, with multipliers on the unit circle; (3) four complex embeddings, with multipliers
$\lambda,\bar\lambda,1/\lambda,1/\bar\lambda$": exactly D7's Lorentzian, Euclidean and complex places; the degree argument
(l. 2537: "includes embeddings taking multipliers of rotations off the unit circle") counts them all. `sec:rotation-model` (l. 6266–6275): a rotation is any $u\in K$ with $u\tau u=1$ and its height contains
$\sum_\sigma\log^+|\sigma u|$, i.e. off-circle conjugates are allowed and only bounded. `sec:box-sieve` (l. 7474–7487):
"any translated product of intervals and disks"; "allowing $\tau=1$". `thm:terminal` (l. 7800, 7853–7857): cells
are "the interval or disk at $\sigma$", and the multipliers within a colour are counted by "for each fixed ideal $(u)$,
all $\log|\sigma u|$ are bounded in absolute value by $T^3+\log2$ … units with all conjugates bounded by $e$ … at most
$e^{O(d^2)}$ choices": units of infinite order (elements of $U^1$) are counted, not excluded. `thm:box-degree`
(l. 8209–8216) bounds the degree by $\log T$ and says nothing about the signature. Conclusion: **the manuscript is
written for all signatures; no statement gives $|\sigma u|=1$ at all embeddings for the rotations that matter.**

**Quantitative remark [PROVED, lattice-point count; l. 7482–7490 is the manuscript's version].** If $g(z)=uz+t$ maps
$k$ points of a box set into the box, then $k\le C_d(1+\prod_\sigma\min(R_\sigma,R_\sigma/|\sigma u|)/N\mathfrak a)\le C_d\,(1+ne^T\prod_\sigma\min(1,|\sigma u|^{-1}))$.
At a Lorentzian place $(\sigma u,\sigma\tau u)=(\lambda,1/\lambda)$, so $k\le C_dne^T/|\lambda|^{\pm1}$: a motion with $k\ge ne^{-A}$
has $|\log|\sigma u||\le A+T+O_d(1)$ at every real embedding. Rich motions are boosts of bounded, not zero, rapidity.

**Proposition 2.1 (non-CM boxes with few distances exist) [PROVED given a standard upper-bound sieve in $O_F$].** Let $K$ be
conjugation-stable, non-real, not CM. The balanced box sets $M_\varrho=\{z\in O_K:|\sigma z|\le\varrho\ \forall\sigma\}$ admit boxes of
parameter $T(K)$ (D7 §8.1) and $D(M_\varrho)\le C_K|M_\varrho|/\sqrt{\log|M_\varrho|}$.
*Proof.* $D(M_\varrho)\le\#\{\nu\in O_F\cap N(2\mathsf B):\ (\nu)\in\mathcal N\}$, and $(\nu)\in\mathcal N$ implies that no inert prime divides
$\nu$ exactly once. The elements of $O_F$ in a box of volume $V\asymp\varrho^{2g}\asymp|M_\varrho|$ with no inert prime of norm
$\le V^{1/10}$ dividing them exactly once number $\le CV\prod_{\rm inert,\ N\mathfrak p\le V^{1/10}}(1-N\mathfrak p^{-1}+N\mathfrak p^{-2})\le C'V/\sqrt{\log V}$
(Selberg's sieve in $O_F$, or D7 Lemma R, first claim, for $F$; Mertens for inert primes). $\square$

So an argument that uses only "bounded box" and "$D\le Cn/\sqrt L$" cannot give CM; only the constant can.
[COMPUTED, `brute_quartic.log`] For the quartic field of smallest constant ($d_K=-507$): disc $\times$ square window,
$D_2\sqrt{\log n}/n=4.34$ at $n=3.7\cdot10^5$ (limit $4m_K=5.51$); disc $\times$ diamond: $2.69$ (limit $2m_K=2.76$), nearly four
times the extremal constant, and above Price's threshold $1$. **[R1: FAILED as a route.]**

## 3. Route R2: the constant and the machinery

### 3.1 Quartic fields: Theorem N1

A non-CM conjugation-stable quartic $K$: $F$ real quadratic, $(e,l,s)=(1,1,0)$, $w_K=2$, and by (1.2)
$$m_K^2=\frac{A\,\Lambda\,X}{\pi^2},\qquad A=4^{1-r}E\sqrt{N\mathfrak d}\,\frac{h_K}{h_F},\quad\Lambda=\frac{R_K}{R_F},\quad X=\frac{d_F}{h_FR_F}. \tag{3.1}$$

> **Theorem N1.** For every conjugation-stable, non-real, non-CM quartic field $K$: $m_K\ge1.3780$, with equality only for
> $K=\mathbb Q[x]/(x^4-x^3-x^2-x+1)$, $d_K=-507$, $F=\mathbb Q(\sqrt{13})$. In particular $m_K>0.973>0.79$.
> [PROVED, given: Hua's inequality $L(1,\chi_d)<\frac12\log d+1$; Chevalley's formula; PARI's `bnfinit` for nine quartic
> fields (certified with `bnfcertify`, `certify.log`) and `quadclassunit` for $d<140$ (GRH-conditional in principle;
> classical values).]

*Proof.* (a) $A\ge1.6875$. $E\ge\prod_{\rm ram}(1-N\mathfrak p^{-1})^{-1}$, $\sqrt{N\mathfrak d}\ge\prod_{\rm ram}\sqrt{N\mathfrak p}$, and
$f(N)=\sqrt N/(1-1/N)\ge f(3)=2.598$ for all prime powers $N$. $r=0$: $A\ge4$. $r=1$: $A\ge2.598$. $r=2$:
$A\ge\frac14f(3)^2=1.6875$. $r\ge3$: $h_K/h_F\ge2^{r-2}$ (§1 with $e=l=1$), so $A\ge4\,(f(3)/2)^r/4\ge1.299^3=2.19$.
(b) $\Lambda\ge\log\lambda_K$, where $\lambda_K>1$ is the absolute value at a Lorentzian embedding of a generator $u$ of $U^1/\{\pm1\}$
(Lemma 1.1). $t=u+\tau u=u+u^{-1}\in O_F$ has $\rho_1(t)=2\cos\vartheta\in(-2,2)$ and $|\rho_2(t)|=\lambda_K+\lambda_K^{-1}>2$; replacing $u$ by
$-u$, $\rho_2(t)>2$. ($u$ has degree 4: a quadratic $u$ would be real and non-real at once.) So $\lambda_K\ge\lambda_{\min}(F)$:= the least
$\lambda>1$ with $\lambda+1/\lambda=t$, $t\in O_F$, $t>2>|t'|$; since $t-t'\ge\sqrt{d_F}$, $t>\sqrt{d_F}-2$. (The global minimum is
$t=(1+\sqrt{13})/2$, $\lambda=1.7221$: the smallest quartic Salem number.)
(c) $X\ge4\sqrt{d_F}/(\log d_F+2)$ (Hua; $h_FR_F=\frac12\sqrt{d_F}L(1,\chi_{d_F})$).
(d) $d_F\ge137$: $X\ge6.76$, $\lambda_K>\sqrt{137}-2-0.11>9$, $m_K^2\ge1.6875\cdot2.19\cdot6.76/\pi^2>2.5$.
(e) $d_F<140$ [COMPUTED, `quad_hR.log`: exact $X(F)$ and $\lambda_{\min}(F)$ for every fundamental discriminant $5\le d<140$]:
$1.6875\log\lambda_{\min}(F)X(F)/\pi^2\ge0.982$ (minimum at $d_F=8$), and $\ge1.40^2$ unless $d_F\in\{5,8,12,13,17\}$. So $m_K\ge0.991$
always, and $m_K<1.40$ forces $d_F\in\{5,8,12,13,17\}$ and $\log\lambda_K<1.96\pi^2/(1.6875X(F))$.
(f) [COMPUTED, `quartic_min.log`] For these five $F$ all $t\in O_F$ with $2<t$, $|t'|<2$, $\lambda(t)<\exp(1.96\pi^2/(1.6875X))$ are
listed (nine fields $K=\mathbb Q(u)$, $u^2-tu+1=0$; $K$ is determined by $\lambda_K$) and $m_K$ is computed from (1.1):
$1.8249$ ($-275$), $2.5268$ ($-400$), $1.5808$ ($-448$), $2.5626$ ($-1792$), $2.0235$ ($-1728$), $2.7949$ ($-5616$),
**$1.3780$ ($-507$)**, $1.8202$ ($-1156$), $2.7315$ ($-2312$). ($E$ is truncated at primes $\le20000$, which only lowers the value,
by less than $10^{-4}$.) $\square$

Independent scan [COMPUTED, `mK_scan.log`]: the 8058 fields $x^4+ax^2-b$, $|a|\le40$, $1\le b\le120$ (every non-CM quartic
is of this form; class groups by `bnfinit` under GRH): minimum $1.3780$ at $d_K=-507$, then $1.5808$, $1.8202$, $1.8248$.
D7's three examples: $2.527$, $3.430$, $5.137$ (D7: $2.5$, $3.4$, $5.1$).

### 3.2 Degrees 6 and 8  [COMPUTED; class groups under GRH except the two certified sextics]

`mK_sextic.log`, `mK_scan2.log`, `mK_scan3.log`:

| type $(e,l,s)$ | fields scanned | min $m_K$ | where |
|---|---|---|---|
| $(1,0,1)$, $F$ complex cubic | $K=F(\sqrt{-q})$, 69 fields $F$ with $\lvert d_F\rvert\le600$, 90 values of $q$ each (2520 fields); and $K=F(\sqrt{-m})$, $m\in\{1,2,3,7,11,15\}$, 483 fields $F$ with $\lvert d_F\rvert\le4000$ | **1.1549** | $d_F=-87$, $K=F(\sqrt{-3})$, $d_K=-22707$, $w=6$; next $1.1652$: $d_F=-108$, $K=\mathbb Q(\sqrt[3]2,\omega)$ |
| $(2,1,0)$, $F$ totally real cubic | 8 fields $F$, 245 values of $q$ | 3.5255 | $d_F=229$, $x^6-x^4-x^3-x^2+1$ (the smallest sextic Salem number) |
| $(1,2,0)$ | same | 3.5620 | $d_F=321$ |
| $(2,0,1)$, $F$ quartic of signature $(2,1)$ | 10 fields $F$, 108 values of $q$ (301 fields) | 3.7748 | $d_F=-507$, $K\ni\omega$ |
| $(1,1,1)$ | same | 3.9262 | $d_F=-475$ |

By minimum of $K=F(\sqrt{-m})$ over $F$: $m=3$: $1.155$; $m=1$: $1.504$; $m=11$: $1.510$; $m=2$: $2.148$; $m=15$: $2.288$; $m=7$: $2.451$.
**All values found are $>1$, and the smallest belong to fields containing $\mathbb Q(\sqrt{-3})$** (large $w$, as for CM fields).

**Check of the formula at a complex place [COMPUTED, `brute_sextic_all.log`, `brute_sextic.log`].** $K=F(\sqrt{-3})$,
$d_F=-87$, window = three discs of radius $R$. The number of *all* relative norms of $O_K$ in $N(2\mathsf B)$ (found by
enlarging the window along the $U^1$-direction; $U^1$ is generated modulo torsion by a unit with $|\sigma_2u|=1.958$ or its
square root): $N_{\rm all}\sqrt{\log n}/n=15.05,\ 14.74,\ 16.34,\ 16.69$ at $n=111,565,1789,4969$; predicted limit
$16m_K=18.48$. Of these, the fraction realised inside the box is $0.60$ (rising slowly): $D_2\sqrt{\log n}/n=10.08$ at $n=4969$.
So (1.1) has the right normalisation at complex places, and the two-disc window is a factor $\approx9$ above $m_K$ at this size.

### 3.3 Fixed degree: finitely many exceptions

**Proposition N2 [PROVED given Louboutin's bound $\rho_F\le(e\log|d_F|/(2(g-1)))^{g-1}$ and Dobrowolski's (or any Northcott-type)
lower bound $\log M(u)\ge c(2g)>0$ for non-torsion units of degree $\le2g$; SOURCE-CLAIM for both].** For each $g$ there
is an effective $B(g)$ such that every non-CM conjugation-stable $K$ with $[F:\mathbb Q]=g$ and $m_K<0.79$ has
$|d_K|\le B(g)$.
*Proof.* From (1.2), Lemma 1.1 (index $\le2^{e+l+s-1}$), Chevalley and $|d_F|/(h_FR_F)=2^{e+l-1}(2\pi)^s\sqrt{|d_F|}/\rho_F$:
$$m_K^2\ \ge\ c(e,l,s)\ \Pi_K\ \frac{\mathrm{Reg}^1\sqrt{|d_F|}}{w_K\,\rho_F},\qquad\Pi_K=2^{-r}E\sqrt{N\mathfrak d}\ \ge\ \max\Big(1.299^{\,r},\ 2^{-r}\sqrt{N\mathfrak d}\Big), \tag{3.2}$$
with $c(e,l,s)=\frac2\pi(\frac8\pi)^e4^{-l}(4\pi)^{-s}$ when $e=1$ (and $2^{1-e}$ times that in general). $w_K\le C(g)$.
For non-torsion $u\in U^1$, $\sum_\rho n_\rho|\log|\sigma_\rho u||=\log M(u)\ge c(2g)$, so the lattice of $U^1$ has no nonzero
point in the open cube of half-side $c(2g)/(l+s)$ and $\mathrm{Reg}^1\ge(c(2g)/(l+s))^{l+s}$ (Minkowski). Hence
$m_K^2\ge c'(g)\,\Pi_K\sqrt{|d_F|}/(\log|d_F|)^{g-1}\to\infty$ as $|d_F|\to\infty$ or $N\mathfrak d\to\infty$; and there are finitely many
$K$ for given $F$ and $\mathfrak d$. $\square$

So NC-C in degree $2g$ is a finite computation. For $g=2$ it is Theorem N1; for $g=3$:

> **Theorem N3 (sextic fields).** For every conjugation-stable, non-real, non-CM sextic field $K$: $m_K\ge1.1549$, with
> equality (to four digits) only for $K=F(\sqrt{-3})$, $F$ the complex cubic field of discriminant $-87$, $d_K=-22707$.
> In particular $m_K>0.973$. If $F$ is totally real, $m_K>1.155$ (smallest value found: $3.5255$).
> [PROVED, given: Louboutin's bound for cubic fields beyond the computed range; Chevalley's formula; Hermite's
> constant in dimension 2; completeness of PARI's `nflist` for cubic fields. All class groups and units used
> (203 315 cubic fields, 189 sextic fields) are certified by `bnfcertify`.]

*Proof.* Units $u\in U^1$ of infinite order correspond to $t=u+u^{-1}\in O_F\setminus\mathbb Z$ with $|\rho t|<2$ at the Euclidean and
$|\rho t|>2$ at the Lorentzian places ($\rho t=\pm2$ would force $u=\pm1$), and $K=F(u)$ for each of them. Put
$X=|d_F|/(h_FR_F)$ and $A'=4^{2-r}E\sqrt{N\mathfrak d}\,h_K/h_F$. As in Theorem N1(a), with Chevalley ($h_K/h_F\ge2^{r-1-l-s}$):
$A'\ge6.75$ if $l+s=1$ and $A'\ge4.38$ if $l=2$. By (1.2) and Lemma 1.1 ($R_K/R_F\ge\mathrm{Reg}^1$):
- type $(1,0,1)$ ($F$ complex cubic): $\mathrm{Reg}^1=2\log|\lambda_K|$, $m_K^2\ge0.0693\,\log|\lambda_K|\,X/w_K$; $w_K\in\{2,4,6\}$ and $w_K>2$ only for
  $F(i)$, $F(\sqrt{-3})$;
- type $(2,1,0)$: $\mathrm{Reg}^1=\log\lambda_K$, $w_K=2$, $m_K^2\ge0.1088\,\log\lambda_K\,X$;
- type $(1,2,0)$: $\mathrm{Reg}^1\ge\frac{\sqrt3}2\lambda_1(K)^2$ (Hermite), $\lambda_1(K)$ the shortest vector of $\{(\log|\sigma_2u|,\log|\sigma_3u|)\}$,
  $m_K^2\ge0.02402\,\lambda_1(K)^2X$.
Here $\lambda_K$, $\lambda_1(K)$ are bounded below by the minimum over *all* admissible $t\in O_F$, which depends on $F$ only.
[COMPUTED, `sextic_proof2.gp`, logs `sp2_k1_*.log`, `sp2_k0_1_400000.log`, target $m_K^2\ge1.334$] For each of the
182 417 complex cubic fields with $|d_F|\le10^6$ and the 20 898 totally real cubic fields with $d_F\le4\cdot10^5$ the admissible
$t$ are enumerated (short vectors of the trace form) and the lower bounds evaluated with $w_K=6$. All totally real
fields and all but 85 complex ones (all with $|d_F|<20000$) pass. For those 85 the exact $m_K$ is computed for
$F(\sqrt{-3})$, $F(i)$ and for every $F(u_t)$ with $\log|\lambda(t)|<2\cdot1.334/(0.0693X)$ (189 sextic fields; any other $K$ over $F$ has
$w_K=2$ and passes by the bound): all have $m_K^2\ge1.334$ except $d_K=-22707$, $m_K=1.1549$; the next is
$\mathbb Q(\sqrt[3]2,\omega)$, $1.1652$.
Tails [COMPUTED, `sextic_tail.log`]: for $t\in O_F\setminus\mathbb Z$, $|d_F|\le|\mathrm{disc}(t)|$ gives $\max|\rho t|\ge\tau(d)$, $(2+\tau)^4(2\tau)^2=d$ (types
$(1,0,1)$, $(1,2,0)$) or $\ge(d/16)^{1/4}-2$ (type $(2,1,0)$), and $|\lambda|\ge|t|-1$; with $\rho_F\le(e\log|d_F|/4)^2$ the three bounds
are increasing in $d$ and are $1.43$ at $d=10^6$ (complex), $8.1$ and $1.81$ at $d=4\cdot10^5$ (real), all $\ge1.334$. $\square$

*Remarks.* (1) The margin in the tail of type $(1,0,1)$ is 7%: Louboutin's constant matters there, and should be
checked in the source. For the weaker target $m_K\ge0.79$ the range $|d_F|\le215000$ suffices (`sextic_proof_*.log`).
(2) Degree 8 can be treated in the same way (five types, $U^1$ of rank $\le3$), but the tails need quartic fields $F$ up
to discriminants of order $10^7$–$10^8$; not done. [NEEDS: octic NC-C; a computation, not an idea.]

### 3.4 All degrees: open, and why

For CM fields C4 Theorem C needs no regulator: $R_K/R_F=2^{g-1}/Q$. Here (3.2) needs a lower bound for
$\mathrm{Reg}^1\sqrt{|d_F|}/\rho_F$ that beats $(\frac\pi8)^e4^l(4\pi)^s$. Per place, with $D=|d_F|^{1/g}$ and Louboutin's bound, the
available factor is $\sqrt D/(1.36\log D)$ per real place and its square per complex place: at Odlyzko-size root
discriminants ($D\approx60$ totally real, $\approx22$ complex) that is $1.39$, against the required $4$ per Lorentzian place and
$4\pi$ per complex place. So one needs **$\mathrm{Reg}^1\ge C^{\,l+s}$ with $C\approx2.9$ (Lorentzian), $\approx10$ (complex) for fields of
small root discriminant**, or better bounds for $\rho_F$ there. What is available:
- Zimmert/Friedman $R_K/w_K\ge0.02\,e^{0.46r_1+0.1r_2}$ gives, with the second form of (1.2),
  $m_K^2\ge0.0127\cdot2.81^e\,1.25^l\,0.61^s\,h_F/\rho_F^2$: enough when $\rho_F$ is bounded and $s$ is small relative to $e,l$,
  useless when $\rho_F$ is large. [PROVED given Zimmert/Friedman, SOURCE-CLAIM]
- Friedman–Skoruppa (Invent. Math. 135, 1999) and Akhtari–Vaaler (J. Théor. Nombres Bordeaux 30, 2018) prove
  exponential lower bounds for relative regulators only when the relative degree is large (the latter: $[L:K]\ge1000$);
  for quadratic $K/F$ I found nothing [SOURCE-CLAIM, abstracts and introductions only; the 1999 paper not read].
- Minkowski with Dobrowolski gives $\mathrm{Reg}^1\ge(c/(g\log^3g))^{l+s}$: super-exponentially small. For rank one
  ($l+s=1$; $u$ a Salem number when $l=1$) this is enough: **NC-C holds for all large degrees in the family $l+s=1$, $e=g-1$,
  $s=0$** once $(\frac8\pi)^{e}\sqrt{|d_F|}/\rho_F$ beats a power of $\log g$, which Louboutin and Odlyzko give
  [PROOF-DRAFT, two lines, constants not worked out].
In asymptotically good towers ($D$ bounded) the statement is of generalised Brauer–Siegel type (Tsfasman–Vlăduţ), where
unconditional lower bounds for $h_KR_K$ are known only in special cases. **[OPEN; difficulty 4/5.]** Under GRH the explicit-formula
inequalities of Tsfasman–Vlăduţ type bound $\rho_F$ by a small power of $|d_F|$ and $\rho_K$ from below by $c/\log\log|d_K|$, which
looks sufficient for large degree [HEURISTIC, not worked out]; unconditionally one would want a Zimmert-type lower bound
for relative regulators of quadratic extensions. I see no way to
avoid "all degrees": the box theorem gives $d\ll\log T^*$ with $T^*$ non-effective.

### 3.5 MS$_{\rm nc}$: what has to be rewritten, and how hard

> **Theorem MS$_{\rm nc}$ (target).** $K$ conjugation-stable, non-real, not CM; $\mathfrak a$ a fractional ideal; $\delta,\tau_0>0$. There is
> $n_1$ such that for all radii $R_\sigma=R_{\bar\sigma}$ and all $S\subset\mathfrak a\cap\mathsf B$, $\mathsf B=\{|w_\sigma|\le R_\sigma\}$, with
> $|S|\ge\max(n_1,\delta\,\mathrm{vol}(\mathsf B)/\mathrm{covol}(\mathfrak a))$: $\ D(S)\ge(1-\tau_0)\,m_K\,|S|/\sqrt{\log|S|}$, $m_K$ as in (1.1).

With Theorem N1 this would give MS$^*(K,\kappa)$ for all $\kappa<0.973$ and all quartic non-CM $K$.
[PROOF-DRAFT by substitution in D7 §§2–6; I went through D7's argument and list every change; none of it is written
out in full, and D7 itself is unreviewed.]

1. *Fibres (D7 §2).* $\Phi_\nu$ is a finite union of $U^1$-orbits; $r_*(\nu)=|\Phi_\nu/U^1|$; Lemma 2.2 with fibres $U^1$-cosets;
   Lemma G for $r_*$ (same proof: it is a statement about subsets of split primes and the finite group $\mathcal G$);
   Lemma 2.4: $\Phi_{m\nu_2}=\bigsqcup_ix_i\Phi_{\nu_2}$ for representatives $x_i$ of $\Phi^O_m/U^1$, chosen with all conjugates
   $\asymp$ their balanced size (choose $m$ balanced by units of $F$, then $x_i$ by $U^1$). [PROVED, D7 §8.2; rechecked.]
   *New, elementary [PROVED]:* an orbit $U^1d$ meets a centred box in $\le C_K\prod_{\rho\ \rm non\text{-}Eucl}(1+\log^+(R_\sigma R_{\sigma\tau}/|\rho\nu|))$
   points (the conditions are $\log|\sigma u|\in$ an interval of length $\log(R_\sigma R_{\sigma\tau}/|\rho\nu|)$ at each such place, and
   $\log U^1$ is a lattice in $\mathbb R^{l+s}$).
2. *Truncation.* Use $T_\nu=\int|\hat1_S|^2S^{3\mathsf B}_\nu$ with $S^{3\mathsf B}_\nu(\theta)=\sum_{d\in\Phi_\nu\cap3\mathsf B}e(\langle\theta,d\rangle)$,
   $\langle\theta,z\rangle=\mathrm{Tr}(\theta\tau z)$. Then the smoothed main term $\int|\hat1_S|^2|\hat\mu|^2S^{3\mathsf B}_\nu=\sum_{d\in\Phi_\nu}(1_S*1_{-S}*\mu*\tilde\mu)(d)$
   has no cut-off at all (its summand is supported in $(2+\eta)\mathsf B$), which removes the worry of D7 §8.3 ("the
   cut-offs must be carried through Proposition F").
3. *Theorem E$_{\rm nc}$ (D7 §3; difficulty 3/5).* Statement: off the major arcs, $\sum_\nu|S^{3\mathsf B}_\nu(\theta)|/r_*(\nu)\le\varepsilon\varrho^{2g}/\sqrt{\log\varrho}$.
   Changes: (3.1) with the weight $W(y)=1/r_*(N(y))$ on $y\in\mathfrak a\cap C\mathsf B$; the first Cauchy–Schwarz factor is
   $\sum_yW(y)\le C\sum_y2^{-\omega_{\rm split}(y)}$ (Lemma G and the sieve; no count of norms needed); the second factor has
   frequencies $\tau(x_i-x_{i'})$ and summation range $x_i^{-1}3\mathsf B\cap x_{i'}^{-1}3\mathsf B$, a centred box. Lemma X: unchanged
   proof, because $\sum_{\nu\in\mathcal E}|\Phi_\nu\cap3\mathsf B|/r_*(\nu)=\sum_{y}1_{\mathcal E}(N(y))/r_*(N(y))$. What needs real work: D7 §4
   (Lemma R) for windows with interval factors at the $2l$ real embeddings (Fourier decay $|\eta R|^{-1}$ in place of
   $|\eta R|^{-3/2}$; "major" still means every coordinate close) and for the pairing with $\tau$; D7 §4 is itself a
   draft.
4. *Proposition F$_{\rm nc}$ = NC-F (D7 §5.1; difficulty 2/5).* For $H\ge0$ continuous with compact support and $\eta>0$:
   for all $\nu$ with $|\rho\nu|\ge\eta R_\sigma R_{\sigma\tau}$ at the non-Euclidean places, outside a set of relative density 0,
   $\frac1{r_*(\nu)}\sum_{d\in\Phi_\nu}H(d/R,d\bmod M)=\Psi^{\rm nc}_H(t,\nu)+O(\varepsilon)$, where $\Psi^{\rm nc}_H$ integrates $H$ over the fibre
   $\{N=t\}\times$(local fibres) against Haar measure normalised by $U^1$. Proof: periodise $H$ over $U^1$ (finitely many terms,
   uniformly, by item 1 and $|\rho\nu|\ge\eta\ldots$); the periodised function lives on a torsor of the **compact** group
   $\Gamma_{\rm nc}=(K^1_{\mathbb R}\times\prod_{v\mid M}O^1_{K,v}/(1+M))/U^1$, $K^1_{\mathbb R}=(S^1)^e\times(\mathbb R^\times)^l\times(\mathbb C^\times)^s$; approximate by
   finitely many characters $\xi$ of $\Gamma_{\rm nc}$; these are automatically trivial on $U^1$, so D7 (5.1) holds verbatim;
   $\psi'(\mathfrak c)=\psi(\tau\mathfrak c/\mathfrak c)$ is a Grössencharacter of $K$ mod $M$ whose infinity type
   $\xi_\infty(\tau\alpha/\alpha)$ now has factors $\mathrm{sgn}^a|x|^{it}$ at the Lorentzian places, covered by Hecke; weak approximation
   for the norm-one torus as in D7 (i). I found no new difficulty. The $\nu$ with some $|\rho\nu|<\eta R_\sigma R_{\sigma\tau}$ are
   $O(\eta\log(1/\eta))$ of all (NC-A, upper bound), and on them $|S^{3\mathsf B}_\nu|/r_*(\nu)$ is not bounded, so the order of
   constants is $c'\to\eta\to\varepsilon$.
5. *NC-A (C4 Theorem A, E6 LG(c); difficulty 2/5).* Counts of $\nu\in N(\mathfrak a)$ in signed boxes of $F\otimes\mathbb R$ with local
   conditions, with the constant of §1. Only the lower bound is used (Lemma T). The derivation in §1 is the proof
   plan; the CM proofs use total positivity only to select the box.
6. *Proposition N (D7 §5.3).* E6's NK$_\infty^{\rm gen}$ with $(\frac4\pi)^e(\frac12)^l(\frac1\pi)^s$ [PROVED in E6, reviewed in R7]; the
   fibre measure charges every neighbourhood of every point of the fibre (Haar measure on a hyperbola). No change.
7. *Assembly (D7 §6).* Limit object on $\bar{\mathsf B}_1\times\hat{\mathfrak a}$; Steps 0–3 unchanged with item 2; the constant is (1.1).

My estimate: MS$_{\rm nc}$ is true as stated with probability about $0.8$ given that MS$_{\rm CM}$ is; the work is
20–30 pages, most of it Lemma R for mixed windows. The sharp constant is probably $2^lm_K$ or more (diamonds; the
constants $\frac12$, $\frac1\pi$ of NK$_\infty^{\rm gen}$ are not sharp), which is not needed.

## 4. Route R3: geometry of the Lorentzian conjugate

Let $\rho$ be a Lorentzian place. $P^\rho=\{(x_p,y_p)\}\subset\mathbb R^2$ (null coordinates) has $n$ points, distinct $x$'s, distinct
$y$'s, and exactly $D(P)$ values $\delta_{pq}=(x_p-x_q)(y_p-y_q)$, with the equality pattern of $P$ (C1 Theorem 2.1).

**Structure [PROVED, elementary].** (a) Two linear orders: $\delta_{pq}>0$ iff the orders by $x$ and by $y$ agree on $\{p,q\}$.
So the distance classes of $P$ refine the partition of pairs into inversions and non-inversions of a permutation.
(b) Reverse triangle inequality: for $p<q<r$ in both orders, $\sqrt{\delta_{pr}}\ge\sqrt{\delta_{pq}}+\sqrt{\delta_{qr}}$ ($ac+bd\ge2\sqrt{abcd}$);
the same for a decreasing triple with $|\delta|$. Hence no equilateral triangle (C1), a monochromatic isosceles triangle
has its apex in the middle and base $\ge2\times$ leg, and a chain (or antichain) of $m$ points has $\ge m-1$ intervals:
$D(P)\ge\max(\text{chain},\text{antichain})-1\ge\sqrt n-1$. (c) Collinear triples of $P$ stay collinear, on non-null lines
(ratios in $F$); circles become hyperbolas, each Euclidean circle about $p$ splitting into two branches that are
antichains ($\rho(v)>0$) or chains ($\rho(v)<0$). None of this contradicts $D\le cn/\sqrt{\log n}$.

**Lorentzian lattices [COMPUTED, `lorentz_lattice.log`; limits from (1.1)-type formulas, HEURISTIC].** For the ring of
integers of a real quadratic field $k$ embedded by its two real embeddings (interval = norm), box $[-m,m]^2$ or diamond:

| $d_k$ | square, $n\approx10^6$ | diamond, $n\approx10^6$ | diamond limit $b_k\sqrt{d_k}$ |
|---|---|---|---|
| 5 | 1.658 | **1.138** | 1.153 |
| 8 | 2.241 | 1.739 | |
| 12 | 1.971 | 1.448 | |
| 13 | 2.165 | 1.717 | |
| 17 | 2.324 | 1.913 | |
| 21 | 2.004 | 1.509 | |

($D_2\sqrt{\log n}/n$; $b_5=\sqrt{\rho_kE/\pi}=0.5156$.) So **the Lorentzian plane has sets with no null pair and
$(1.153+o(1))n/\sqrt{\log n}$ distinct intervals**; I know nothing better. The split lattice $\mathbb Z^2$ (form $xy$) has
*more*: $D_2/n=0.52,0.48,0.47$ at $n=1.6\cdot10^5,2.6\cdot10^6,1.6\cdot10^7$, i.e. $n/(\log n)^{0.086\ldots+o(1)}$ (the multiplication table
problem; Ford [SOURCE-CLAIM]). So in $\mathbb R^{1,1}$ the order $n/\sqrt{\log n}$ is attained, by real quadratic norm forms, and
"Lorentzian places are impossible for near-extremal sets" would follow from a Lorentzian distinct-distance theorem
with constant $>0.7045$ (conjecturally $1.153$ is optimal). The known bound is $\gg n/\log n$ (Roche-Newton–Rudnev, via
Guth–Katz in the group of Lorentzian motions) [SOURCE-CLAIM, from memory]; the count of comparisons $Q(P)\ge n^4/D$ is
Galois-invariant but the upper bound $n^3\log n$ in $\mathbb R^{1,1}$ has the same shape as in $\mathbb R^2$, so nothing is gained.
**[R3: FAILED; it is the Erdős problem with a sharp constant in another geometry.]**
In the quartic model sets the Lorentzian conjugate of a box set is again a box set (conjugation permutes the windows),
so the Lorentzian picture gives no new constant either.

## 5. Route R4: pattern obstructions and the Galois types

**Triangles [PROVED; C2 §7.1 for (a)].** (a) If $P$ has a non-degenerate triangle with squared sides in rational ratios
$a:b:c$, then $(z-y)/(y-x)\in\mathbb Q(\sqrt{-h})\subset K$, $h=2ab+2bc+2ca-a^2-b^2-c^2>0$; (b) if $K$ contains an imaginary
quadratic field $k$ then $K=Fk$, $-q$ is a negative rational times a square of $F$, every real place of $F$ is Euclidean:
$l=0$, and $K$ is CM iff $F$ is totally real. (c) Conversely if $l\ge1$, $K$ has a real embedding, contains no imaginary
quadratic field, and **$P$ contains no triangle with rational ratios of squared sides: no equilateral triangle, no
isosceles right triangle, no triangle similar to a lattice triangle of any imaginary quadratic field.**
Can few distances force such a triangle? Not by a soft argument: the full box sets of Prop. 2.1 with $l\ge1$ have
$D\asymp n/\sqrt{\log n}$ and contain none, so the implication "$D\le cn/\sqrt{\log n}\Rightarrow$ rational triangle" is true only
below some constant $c$, and proving it is the same problem. **[FAILED as an exclusion.]**

**Degree 4.** $F$ real quadratic. CM: $(2,0,0)$. Non-CM: $(1,1,0)$ only; $K=\mathbb Q[x]/(x^4+ax^2-b)$, $b>0$, signature $(2,1)$,
not Galois, closure $D_4$, subfields $\mathbb Q,F,K$; $U^1=\pm\langle u\rangle$, $u$ a quartic Salem number up to sign. No rational triangle.
**Degree 6.** $F$ cubic with a real embedding. $F$ totally real: $(3,0,0)$ CM; $(2,1,0)$ ($K$ of signature $(2,2)$) and
$(1,2,0)$ (signature $(4,1)$): $l\ge1$, no rational triangle. $F$ complex cubic: $(1,0,1)$, $K$ totally complex and not CM,
$U^1$ of rank 1; $K$ may contain an imaginary quadratic field ($K=F(\sqrt{-m})$; e.g. the $S_3$ field $\mathbb Q(\sqrt[3]2,\omega)$), and then
$P$ can contain equilateral triangles or squares. These are the fields of smallest $m_K$ (§3.2).
**General.** After the triangle criterion two families remain: (I) $l\ge1$ (no rational triangle in $P$);
(II) $l=0$, $s\ge1$, i.e. $F$ not totally real (no obstruction of this kind at all). The quartic case is entirely in (I).

## 6. Best overall statement and the reduced list

> **Conditional statement.** Assume Price's (A), (B$'$), (C$_\theta$) with the campaign's readings (D7 §9), MS$_{\rm CM}$ (D7 §6) and
> MS$_{\rm nc}$ (§3.5). Let $c<0.8757$. Every sufficiently large planar $P$ with $D(P)\le c\,n/\sqrt{\log2n}$ satisfies:
> $K(P)=\mathbb Q(\sqrt{-3})$, or $K(P)$ is a non-CM field with $[K(P):\mathbb Q]\ge8$ and $m_{K(P)}<0.973$.
> Fields of the second kind: none known; none of degree 4 or 6 (Theorems N1, N3); finitely many in each degree
> (Prop. N2); in degree 8 the smallest $m_K$ found is $3.77$.
*Proof.* D7's Conditional Main Theorem with MS$^*(K_0,\kappa)$ for all $\kappa<\min(0.973,m_{K_0})$, and Lemma 8.1 there
($K_0=K(P)$). $\square$

**Missing, in order of cost.**
1. NC-A (norms of $\mathfrak a$ in signed boxes with local conditions, lower bound, constant (1.1)). Routine. 2/5.
2. NC-F = Proposition F$_{\rm nc}$ (§3.5 item 4). Routine given D7 §5.1. 2/5.
3. Theorem E$_{\rm nc}$, i.e. Lemma R for windows with interval factors and the $\tau$-pairing. 3/5; same status as D7 §4.
4. NC-C beyond degree 6. Octic: a finite computation (§3.3, Remark 2). All degrees: a
   lower bound for $\mathrm{Reg}^1\sqrt{|d_F|}/(w_K\rho_F)$, exponential in $l+s$ (§3.4). 4/5; possibly needs a new idea or a
   Friedman–Skoruppa-type theorem for quadratic relative extensions.
5. Everything inherits "D7 unreviewed" and "Price unrefereed".

**What I would do next.** (i) Check Louboutin's constant in the source (Theorem N3's tail has a 7% margin) and have
Theorems N1, N3 reviewed (the inequalities of Lemma 1.1 and Chevalley are where an error would hide). (ii) Read Friedman–Skoruppa for the case $[L:K]=2$ and Louboutin for sharper $\rho_F$ at small root
discriminant; if no all-degree bound comes out, state the main theorem with the explicit hypothesis NC-C.
(iii) Have E$_{\rm nc}$ written together with the review of D7 §4, since they are one argument.

## 7. Numerical values of $m_K$ (for the coordinator)

Quartic, all non-CM fields: $\min=1.3780$ ($d_K=-507$) [PROVED]; next $1.5808$ ($-448$), $1.8202$ ($-1156$), $1.8249$ ($-275$),
$2.0235$ ($-1728$); D7's examples $x^4+x^2-1$: $2.527$, $x^4+2x^2-1$: $3.430$, $x^4-2$: $5.137$.
Sextic, all non-CM fields: $\min=1.1549$ ($F(\sqrt{-3})$, $d_F=-87$) [PROVED]; next $1.1652$ ($\mathbb Q(\sqrt[3]2,\omega)$), $1.3653$, $1.4077$ ($w=2$,
$d_F=-31$) [COMPUTED]; totally real $F$: $3.5255$, $3.5620$ [COMPUTED; $>1.155$ PROVED]. Octic [COMPUTED]: $3.7748$, $3.9262$.
Brute force: $d_K=-507$ diamond $2.69$, square $4.34$ at $n=3.7\cdot10^5$; sextic $d_F=-87$ three discs $10.1$ at $n=5\cdot10^3$.
Needed: $m_K>0.783$ for extremizers, $m_K\ge0.973$ to keep $c_{\max}=0.8757$.

## 8. Files (`../code/N/`)

- `mK_scan.gp/.log`: quartic scan (8058 fields). Note: `gp -q file` must be run with `< /dev/null` (or end in `quit`).
- `quad_hR.gp/.log`: $X(F)$, $\lambda_{\min}(F)$ and the bound of Theorem N1(e) for $d_F<140$.
- `quartic_min.gp/.log`: the nine fields of Theorem N1(f). `certify.gp/.log`: `bnfcertify` for them and two sextics.
- `mK_sextic.gp/.log`, `mK_scan2.gp/.log`, `mK_scan3.gp/.log`: degree 6 and 8 scans.
- `sextic_proof2.gp` (run as `echo "LO=..;HI=..;TARGET=1.334;KIND=1;" | cat - sextic_proof2.gp | gp -q`; KIND=1 complex cubic,
  KIND=0 totally real), logs `sp2_k1_*.log`, `sp2_k0_1_400000.log`; `sextic_proof2_cert.gp`, `sp2cert_k1_1_20000.log` (the same
  with `bnfcertify` on the sextic fields); `cubic_certify.gp`, `cert_k*.log`; `sextic_tail.gp/.log`. `sextic_proof.gp` and
  `sextic_proof_*.log`: the first version (type $(1,0,1)$, target $0.79$, $|d_F|\le215000$).
- `brute_quartic.py/.log`: model sets of $d_K=-507$, square and diamond windows.
- `brute_sextic.gp/.log`, `brute_sextic_all.gp/.log`: $F(\sqrt{-3})$, $d_F=-87$: realised norms and all norms.
- `lorentz_lattice.py/.log`: intervals of real quadratic lattices and of $\mathbb Z^2$ in $\mathbb R^{1,1}$.
