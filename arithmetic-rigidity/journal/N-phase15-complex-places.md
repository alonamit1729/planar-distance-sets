# N, phase 15: complex places. The two-set constants are the diamond constants

Investigator N, 19 Dec 2026. Nothing here was read by a second person. Scripts and logs: `../code/N/phase15/`.
Tags: [PROVED] (complete proof written here, unreviewed), [COMPUTED], [SKETCH], [OPEN], [SOURCE-CLAIM] (from memory).
Notation: `paper/dense-subsets-nc.tex` (called [NC]) and `N-phase13-remaining-signatures.md`.

## 0. Summary

The regulator at complex places was attacked from the other side (direction 1 of the brief): the constant $m_K$
is not the right constant. [NC] proves the dense-subset theorem with
$m_K(2\varkappa_L)^l(\pi\varkappa_C)^s$ (stated after Theorem 1.1, derived at the end of Section 11 of [NC]), where
$\varkappa_L\in[\frac12,1]$, $\varkappa_C\in[\frac1\pi,\frac6\pi]$ are the best constants of the two-set Lemma 8.1.

> **Theorem 15.1** [PROVED]. $\varkappa_L=1$: for nonempty compact $W,W'\subset\mathbb R^2$,
> $\mathrm{Leb}\{(x-x')(y-y')\}\ge\min(|W|,|W'|)$.
>
> **Theorem 15.2** [PROVED]. $\varkappa_C=6/\pi$: for nonempty compact $W,W'\subset\mathbb C^2$, the planar measure of
> $\{(z_1-z_1')(z_2-z_2')\}$ is at least $\frac6\pi\min(|W|,|W'|)$.
>
> **Corollary 15.3** [PROVED given [NC]]. $\kappa_K^{\rm sub}=2^l6^s\,m_K$ exactly, for every conjugation-stable non-real $K$:
> dense subsets $S$ of box sets have $D(S)\ge(1-\tau_0)\,2^l6^sm_K|S|/\sqrt{\log|S|}$, and the diamond attains it.
> So $\mathrm{MS}^*(K,\kappa)$ holds for every $\kappa<\kappa_K:=2^l6^sm_K$, and the threshold to test is
> $\kappa_K^2=4^l36^s\,m_K^2\ge0.9467$ (or $>0.6127$), not $m_K^2$.
>
> **Corollary 15.4** (which fields are now excluded).
> (a) [PROVED given Theorem 13b.1] **Every $K$ with $l\ge1$**, any $e,s$: $\kappa_K^2\ge0.1344\cdot2.4317^e\cdot4^l\cdot5.733^s\ge1.307$.
>     No field list, no auxiliary function, no enumeration is used (this also re-proves the threshold statement of
>     Theorem 13.A for $s=0$ without the 18-signature analysis).
> (b) [PROVED given (2.3) of phase 9 and the minimal Mahler measures: $1.17628$ for degree $\le12$ (SOURCE-CLAIM, Boyd),
>     $1.4013$ in degree 6 (COMPUTED here, floating point)] **Every $K$ with $l=0$, $s=1$**: sextic $(1,0,1)$: $\kappa_K^2\ge1.50$;
>     octic $(2,0,1)$: $\ge1.35$; $e=3$: $\ge13.1$; $e=4$: $\ge27$; $e\ge5$: Prop. 13b.4.
> (c) [PROVED given Boyd's bound for degree $\le20$ and Voutier's bound, SOURCE-CLAIMS] $l=0$, $s\ge2$: closed for
>     $e\ge e_0(s)$ with $e_0=2,7,11,13,14,19,21,23,27,29,33$ for $s=2,\dots,12$ (before: $9,15,20,24,29,35,39,43,50,55,61$);
>     at the weak threshold $e_0(2)=1$, so $s=2$ is closed entirely at $0.783$.
>
> **Open after this phase:** only $l=0$, $s\ge2$, $e<e_0(s)$ (roughly $e<2.6\,s$); at the weak threshold $s\ge3$.
> Smallest open case at $0.973$: signature $(1,0,2)$, degree 10 ($\kappa_K^2\ge0.782$ proved, $0.9467$ needed).

**A reviewer should check first:** (i) the proof of Theorem 15.2: the two Brunn-Minkowski steps, the bound
$|E_q|+|E'_{q'}|\le2D(q,q')$, the closed form of $I(\kappa)$ and $3(x\cosh x-\sinh x)\le\sinh^3x\cosh2x$;
(ii) that [NC] really uses Lemma 8.1 only through Theorem 8.2 (I checked: the constant $c_\infty$ enters Prop. N and
the last display of the proof of Theorem 1.1, which reads $m_K(2\varkappa_L)^l(\pi\varkappa_C)^s$); (iii) Corollary 15.4(a):
it rests on Theorem 13b.1 (audited in R-phase14) and nothing else.

## 1. Theorem 15.1 (Lorentzian place)  [PROVED]

Let $W,W'\subset\mathbb R^2$ be compact, $|W|,|W'|>0$ (otherwise nothing to prove), $M$ the measure of the image set
$\{(x-x')(y-y')\}$. Sections $W_x=\{y:(x,y)\in W\}$, $a(x)=|W_x|$, and $b$ for $W'$. Both are upper semicontinuous
(compactness), so $A_t=\{a\ge t\}$, $B_u=\{b\ge u\}$ are compact; $h_a=\max a$, $h_b=\max b$ are positive and finite.

*Step 1.* If $W_x,W'_{x'}\ne\emptyset$, the image contains $(x-x')(W_x-W'_{x'})$ and $|W_x-W'_{x'}|\ge a(x)+b(x')$
(one-dimensional Brunn-Minkowski for compact sets). So $|x-x'|\,(a(x)+b(x'))\le M$.

*Step 2.* Let $0<t\le h_a$, $0<u\le h_b$, $\alpha(t)=|A_t|$, $\beta(u)=|B_u|$. For $x\in A_t$, $x'\in B_u$: $|x-x'|\le D:=M/(t+u)$.
Hence $A_t\subset[\max B_u-D,\min B_u+D]$, so $\mathrm{diam}A_t+\mathrm{diam}B_u\le2D$ and
$$\alpha(t)+\beta(u)\le\frac{2M}{t+u}.\tag{1.1}$$

*Step 3.* By symmetry let $\lambda=h_a/h_b\le1$. Pair $t\in(0,h_a)$ with $u(t)=h_b(1-t/h_a)\in(0,h_b)$. Then
$t+u(t)=h_b-t(1-\lambda)/\lambda$ and, integrating (1.1),
$$|W|+\lambda|W'|=\int_0^{h_a}\big(\alpha(t)+\beta(u(t))\big)dt\le2M\int_0^{h_a}\frac{dt}{h_b-t(1-\lambda)/\lambda}=2M\,\frac{\lambda\log(1/\lambda)}{1-\lambda}$$
(read as $2M$ for $\lambda=1$). So $\min(|W|,|W'|)\le M\,\frac{2\lambda\log(1/\lambda)}{1-\lambda^2}=M\,\frac{x}{\sinh x}\le M$, $x=\log(1/\lambda)$. $\square$

The diamond gives equality (Lemma 8.1 of [NC]), so $\varkappa_L=1$.
Sanity test [COMPUTED, `lorentz_test.py`]: 200 000 random pairs of unions of grid rectangles, exact image measure:
smallest ratio $1.58$ (rectangles are far from extremal; the test only shows no violation).

## 2. Theorem 15.2 (complex place)  [PROVED]

Let $W,W'\subset\mathbb C^2$ be compact with positive measure, $M$ the planar measure of the image
$\{(z_1-z_1')(z_2-z_2')\}$. Sections over the first coordinate: $W_z=\{z_2:(z,z_2)\in W\}$, $a(z)=|W_z|$ (planar measure),
$b$ for $W'$; $A_t=\{a\ge t\}$, $B_u=\{b\ge u\}$ compact, $\alpha(t)=|A_t|$, $\beta(u)=|B_u|$, $h_a=\max a$, $h_b=\max b$.

*Step 1 (Brunn-Minkowski in the fibre).* For nonempty sections the image contains $(z-z')(W_z-W'_{z'})$, of measure
$|z-z'|^2|W_z-W'_{z'}|\ge|z-z'|^2(\sqrt{a(z)}+\sqrt{b(z')})^2$. So $|z-z'|(\sqrt{a(z)}+\sqrt{b(z')})\le\sqrt M$.

*Step 2 (Brunn-Minkowski in the base).* For $0<t\le h_a$, $0<u\le h_b$: $A_t-B_u$ lies in the closed disc of radius
$\sqrt M/(\sqrt t+\sqrt u)$, and $|A_t-B_u|^{1/2}\ge\alpha(t)^{1/2}+\beta(u)^{1/2}$. With $c:=\sqrt{\pi M}$:
$$\big(\sqrt{\alpha(t)}+\sqrt{\beta(u)}\big)\big(\sqrt t+\sqrt u\big)\le c.\tag{2.1}$$

*Step 3 (a planar picture).* Let $G_a=\{(x,y):0<y\le\sqrt{h_a},\ 0\le x\le\sqrt{\alpha(y^2)}\}$ and $G_b$ likewise. Then
$$|W|=\int_0^{h_a}\alpha(t)\,dt=\int_{G_a}4xy\,dx\,dy,\qquad (x+x')(y+y')\le c\ \text{ for }(x,y)\in G_a,\ (x',y')\in G_b ,$$
and $G_a,G_b$ are star-shaped about $0$ ($\alpha$ is decreasing). (For $W$ a Reinhardt down-set this is the picture of
$(|z_1|,|z_2|)$; the diamond is the triangle $x+y\le1$ up to scaling.)

*Step 4 (hyperbolic coordinates).* Put $x=qe^{-s/2}$, $y=qe^{s/2}$ ($q>0$, $s\in\mathbb R$): $dx\,dy=q\,dq\,ds$, $xy=q^2$. Let
$E_q=\{s:(qe^{-s/2},qe^{s/2})\in G_a\}$, $E'_q$ for $G_b$, $\varepsilon(q)=|E_q|$, $\varepsilon'(q)=|E'_q|$. Then
$$|W|=\int_0^\infty4q^3\varepsilon(q)\,dq,\qquad|W'|=\int_0^\infty4q^3\varepsilon'(q)\,dq .$$
For $s\in E_q$, $s'\in E'_{q'}$: $(x+x')(y+y')=q^2+q'^2+2qq'\cosh\frac{s-s'}2\le c$. So $q+q'\le\sqrt c$, and
$|s-s'|\le D(q,q'):=2\,\mathrm{arcosh}\frac{c-q^2-q'^2}{2qq'}$; as in Step 2 of Section 1,
$$\varepsilon(q)+\varepsilon'(q')\le2D(q,q')\qquad\text{whenever }E_q,E'_{q'}\ne\emptyset.\tag{2.2}$$
Let $q_a=\sup\{q:E_q\ne\emptyset\}$, $q_b$ likewise; both are positive, $q_a+q_b\le\sqrt c$, and by star-shapedness
$E_q\ne\emptyset$ for all $q<q_a$, $E'_{q'}\ne\emptyset$ for $q'<q_b$.

*Step 5 (one set; this already shows the mechanism).* If $W=W'$: (2.2) with $q'=q$ gives
$\varepsilon(q)\le4\,\mathrm{arcosh}(\sqrt c/2q)$, hence
$$|W|\le\int_0^{\sqrt c/2}16q^3\mathrm{arcosh}\frac{\sqrt c}{2q}\,dq=c^2\int_0^\infty\frac{v\sinh v}{\cosh^5v}\,dv=c^2\int_0^\infty\frac{dv}{4\cosh^4v}=\frac{c^2}6=\frac{\pi M}6$$
($q=\sqrt c/(2\cosh v)$, then by parts; $\int_0^\infty\cosh^{-4}=2/3$).

*Step 6 (two sets).* Let $\kappa=q_b/q_a$ and pair $q\in(0,q_a)$ with $q'=\kappa q$. By (2.2), and since
$q_a\le\sqrt c/(1+\kappa)$ and the integrand is nonnegative up to $\sqrt c/(1+\kappa)$,
$$|W|+\kappa^{-4}|W'|=\int_0^{q_a}4q^3\big(\varepsilon(q)+\varepsilon'(\kappa q)\big)dq\le c^2I(\kappa),\quad
I(\kappa)=\int_0^{1/(1+\kappa)}16r^3\,\mathrm{arcosh}\frac{1-(1+\kappa^2)r^2}{2\kappa r^2}\,dr .$$
With $w=r^2$ and one integration by parts, $I(\kappa)=4\int_0^{1/p}\frac{w\,dw}{\sqrt{(1-pw)(1-rw)}}$, $p=(1+\kappa)^2$, $r=(1-\kappa)^2$,
which is elementary: for $\kappa=e^{-x}$, $x>0$ (the case $\kappa>1$ is symmetric, $\kappa=1$ is Step 5)
$$I(\kappa)=\frac{4\big[(1+\kappa^2)x-(1-\kappa^2)\big]}{(1-\kappa^2)^3},\qquad
\min(|W|,|W'|)\le\frac{c^2I(\kappa)}{1+\kappa^{-4}}=c^2\,\frac{x\cosh x-\sinh x}{2\sinh^3x\,\cosh2x}\le\frac{c^2}6 .$$
The last inequality: $3(x\cosh x-\sinh x)\le\sinh^3x$, since both sides vanish at $0$ and the derivatives are
$3x\sinh x\le3\sinh^2x\cosh x$; and $\cosh2x\ge1$. So $\min(|W|,|W'|)\le\pi M/6$. $\square$

Equality for $W=W'=\{|z_1|+|z_2|\le1\}$ (Lemma 8.1 of [NC]); so $\varkappa_C=6/\pi$.
Checks [COMPUTED]: `twoset_pairing.py` (the integral $I(\kappa)$ by quadrature in two forms against the closed form;
$6I/(1+\kappa^{-4})\le1$ with maximum $1$ at $\kappa=1$); `relax_sym.py` (the relaxed one-set problem in the form
$p(\tau)+p(\upsilon)\le1/(\tau+\upsilon)$, maximise $\int p^22\tau$, discretised, 43 starts of an iterated linear
programme: no value above the diamond's $1/6$); unit ball of $\mathbb C^2$: ratio $8/\pi$; bidisc: $16/\pi$.

Remark. The same hyperbolic coordinates give another proof of Theorem 15.1 ($|W|=\int_G dx\,dy$, weight $q$ instead of $4q^3$).
Remark. Both proofs use only pairs (section, section), so the extremal problem for general sets reduces to its
radial (Reinhardt) case; this is why the diamond is extremal although the sets need not be convex.

## 3. Corollary 15.3  [PROVED given [NC]]

Theorem 8.2 of [NC] (norm Kneser inequality) is proved there for the best constants $\varkappa_L,\varkappa_C$, and
Prop. N, Prop. 11.1 and the proof of Theorem 1.1 carry $c_\infty=(4/\pi)^e\varkappa_L^l\varkappa_C^s$ to the bound
$D(S)\ge(1-\tau_0)\,m_K(2\varkappa_L)^l(\pi\varkappa_C)^s|S|/\sqrt{\log|S|}$. With Theorems 15.1, 15.2 this is $2^l6^sm_K$, which is
the upper bound of the diamond (Prop. 1.2 of [NC]). So $\kappa_K^{\rm sub}=2^l6^sm_K$, and Corollary 1.3(a) of [NC] holds
with $\kappa<2^l6^sm_{K_0}$. In the conditional main theorem ([QR] Theorem 11.1) the quantity to bound below is
$\kappa_K=2^l6^sm_K$.

## 4. Corollary 15.4: what this closes

Thresholds: $\kappa_K^2=4^l36^sm_K^2\ge0.9467$ (strong), $>0.6127$ (weak).

**(a) $l\ge1$.** Theorem 13b.1: $m_K^2\ge0.1344\cdot2.4317^e\cdot0.15925^s$ for $l\ge1$. So
$\kappa_K^2\ge0.1344\cdot2.4317^e\cdot4^l\cdot5.733^s\ge0.1344\cdot2.4317\cdot4=1.307$. **All fields with a Lorentzian place are excluded.**
(For $s=0$ this replaces the certificates and field lists of Theorem 13.A as far as the main theorem is concerned;
13.A remains true and stronger as a statement about $m_K$.)

**(b) $l=0$, $s=1$.** Phase 9 (2.3) with Lemma 9.5: $m_K^2\ge\frac1{\pi w_K}4.863^e0.3696^s\prod t'(\mathfrak p)\,\mathrm{Reg}^1$, so
$\kappa_K^2\ge\frac1{\pi w_K}4.863^e\,13.305^s\prod t'\,\mathrm{Reg}^1$, and $\mathrm{Reg}^1=k\log M(u)$.
- $e=1$ (sextic): $w_K\le6$, $t'\ge1.299$ (Lemma C), $\deg u=6$ (degree 2 would make $u$ a root of unity: a real quadratic
  subfield lies in $F$, where $\tau$ is trivial), $M(u)\ge1.4013$ [COMPUTED `sextic_mahler.py`, floating point; agrees with
  Boyd]: $\kappa_K^2\ge4.459\cdot0.3374=1.50$. With Lehmer's constant only: $0.724$, enough for the weak threshold.
  (Independent of the unreviewed Theorem N3.)
- $e=2$ (octic): $w_K\le12$, $\mathrm{Reg}^1\ge\log1.17628$: $\kappa_K^2\ge8.346\cdot0.1624=1.355$. Needs only $M(u)\ge1.12$ in degree 8.
- $e=3$: $36\cdot2.197/6=13.2$. $e=4$: $36\cdot13.50/18=27$. $e\ge5$: Prop. 13b.4(a).

**(c) $l=0$, $s\ge2$.** $\mathrm{Reg}^1\ge\delta^s/s!$ (phase 9; $\delta=\log1.17628$ for degree $\le20$, Voutier above), $w_K\le\max\{w:\varphi(w)\mid2g,\varphi(w)<2g\}$,
$t'\ge1.299$ for odd $e$. Table `l0_table.log` ("all $e\ge e_0$", checked to $e=150$): the values in the summary.
$(1,0,2)$: $\kappa_K^2\ge0.782$.

## 5. What remains, and the exact missing inequality  [OPEN]

Only $l=0$, $s\ge2$, $e<e_0(s)$. There $\mathrm{Reg}^1=2^s\mathrm{covol}(\Lambda)$, $\Lambda=\{(\log|\sigma_\rho u|)_{\rho\ \rm complex}\}\subset\mathbb R^s$, and the field is
excluded as soon as
$$\mathrm{covol}(\Lambda)\ \ge\ \frac{0.9467\,\pi\,w_K}{26.61^{\,s}\cdot4.863^{\,e}\cdot\prod t'(\mathfrak p)}\cdot\frac{\tfrac12(6/\pi)^e(72/\pi^3)^s}{\Psi_F}.$$
(the last factor is $\le1$; it is $1$ if only Lemma 9.5 is used for $\Psi_F$). So what is needed is no longer a
Lehmer-type bound but a lower bound for the covolume of the relative unit lattice that is allowed to decay like
$26.6^{-s}$; the loss in (c) is entirely the factor $s!$ of Minkowski's theorem for the $\ell^1$ ball together with
the smallness of $\delta$. Routes, none carried out:
1. Relative regulator bounds of Friedman and Skoruppa (Invent. Math. 1999; form $\mathrm{Reg}(L/K)\ge(c_0c_1^{[L:K]})^{[K:\mathbb Q]}$,
   SOURCE-CLAIM, constants and normalisation not remembered): what is needed is $\mathrm{Reg}^1\ge C\,w_K\,4.863^{-e}13.3^{-s}$, that is
   a factor $0.206$ per Euclidean place and $0.075$ per complex place of $F$ (about $0.27$ per unit of degree of $F$
   at the worst). To be looked up; not verified that their bound is of this strength for a quadratic extension.
2. For each fixed signature a finite computation ($\Psi_F\to\infty$ with $d_F$ by (1.3) of phase 13); with the factor
   $36^s$ the discriminant ranges are much smaller than before. $(1,0,2)$ at the strong threshold needs only
   $M(u)\ge1.196$ for reciprocal units of degree 10 without real conjugates (Lehmer's number has real conjugates).
3. Direction 2 of the brief (thin boxes): not examined beyond the remark that [NC] Theorem 1.1 already holds for
   all radii and every box is similar to a balanced one, so the radii give no freedom.

## 6. Files (`../code/N/phase15/`)

`relax_sym.py` (relaxed one-set problem, numerical); `twoset_pairing.py` ($I(\kappa)$); `lorentz_test.py` (random test of
Theorem 15.1); `sextic_mahler.py/.log` (smallest reciprocal Mahler measures in degree 2, 4, 6); `l0_table.py/.log`
(Corollary 15.4(c)).
