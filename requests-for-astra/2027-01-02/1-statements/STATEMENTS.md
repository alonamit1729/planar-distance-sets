# The 30 statements, their sources, and where to press

Our Lean proof of Theorem D and Corollary E assumes these 30 classical theorems. `Statements.lean` states them
with Mathlib alone, under the same numbers. For each one this file gives the statement in words, the source
with its conditions (restated in our words), and the ends of the range that deserve a test.

If even one of them is false as stated, Theorem D and Corollary E in Lean say nothing. That is not a remote
possibility: the sieve lemma was on this list until 2 January 2027, copied correctly from a standard book, and
it was false.

Please form your own view before you open `../3-our-check/LITERATURE-CHECK.md`, which holds ours.

## Conventions

- All sums over $p$ or $q$ run over primes. $\mathcal N(X)$ counts the integers $1\le n\le X$ that are norms of
  nonzero elements of the ring, so 0 is never counted.
- $c_\square^2=\frac8{\pi^2}\prod_{p\equiv3\,(4)}(1-p^{-2})^{-1}$ and
  $c_\triangle^2=\frac{2\sqrt3}{\pi^2}\prod_{p\equiv2\,(3)}(1-p^{-2})^{-1}$. In Lean the products are `tprod`s,
  which would take the value 1 if they did not converge.
- $K\subset\mathbb C$ is a number field that is stable under complex conjugation and not contained in
  $\mathbb R$, and $F=K\cap\mathbb R$. So $K/F$ is quadratic, and $F$ has at least one real place. $F$ may have
  complex places, and $K$ may have real places. S16 and S19 are assumed for every such $K$. S21 to S26 and S30
  are assumed for every such $K$ other than $\mathbb Q(i)$ and $\mathbb Q(\omega)$.
- In the Lean file a prime $\mathfrak P$ of $K$ counts as ramified over $F$ if complex conjugation acts
  trivially on $\mathcal O_K/\mathfrak P$, and a prime of $F$ counts as split if some prime above it is not
  stable under conjugation. Please test these definitions too, in particular at the primes above 2.

---

## Statements that do not mention a ring

### S1. `HalberstamRichertInequality`

**Statement.** Let $f\ge0$ be multiplicative with $f(1)=1$. Suppose that $\sum_{p\le y}f(p)\log p\le Ay$ for all
real $y\ge0$, and that every finite partial sum of $\sum_p\sum_{\nu\ge2}f(p^\nu)\log(p^\nu)/p^\nu$ is at most $B$.
Then for every real $x>1$
$$\sum_{n\le x}f(n)\le(A+B+1)\,\frac{x}{\log x}\sum_{n\le x}\frac{f(n)}n .$$

**Source.** R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts 90 (1988), Theorem 01, p. 2. It has the same
two hypotheses, (0.5) and (0.6), and the same conclusion, (0.7), for $x>1$. The original result is due to
Halberstam and Richert (1979).

**Where to press.** Take $x$ close to 1, and $1<x<2$, where the sum has the single term $f(1)$. Take $f$ that
vanishes at all primes, or at all prime powers, so that $A$ or $B$ is 0. Take $f$ that is large at prime powers.
In Lean $f$ is a function on all natural numbers, and the multiplicativity hypothesis also covers $m=0$ and $n=0$.

### S2. `MertensProduct`

**Statement.** There is a constant $K\ge0$ such that for all real $2\le w<z$
$$\prod_{w\le p<z}\Bigl(1-\frac1p\Bigr)^{-1}\le\frac{\log z}{\log w}\Bigl(1+\frac K{\log w}\Bigr).$$

**Source.** H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Theorem 2.7(e). It says that
$\prod_{p\le x}(1-1/p)^{-1}=e^{\gamma}\log x+O(1)$ for $x\ge2$. The statement is meant to follow by division.

**Where to press.** Take $z$ just above $w$, with $w$ itself a prime, so that the left side is $w/(w-1)$ while the
right side is $1+K/\log w$. Take $w=2$. The point is that one $K$ serves all $w$ and $z$.

### S3. `BesselDecay`

**Statement.** For complex $\beta\ne0$ and real $Y>0$ let
$J(\beta,Y)=\int_{|u|^2\le Y}e(\operatorname{Re}(\beta\bar u))\,du$ with $e(t)=e^{2\pi it}$, over the disc with
Lebesgue measure. Then $|J(\beta,Y)|\le Y\,t^{-3/2}$ with $t=|\beta|\sqrt Y$.

**Source.** None is needed. $J(\beta,Y)=Y\,J_1(2\pi t)/t$, and the statement amounts to $|J_1(x)|\le\sqrt{2\pi}\,x^{-1/2}$.

**Where to press.** The constant is 1 for all $t>0$, so both small $t$ and the first few maxima of $J_1$ matter.
Please check the normalisations: $e(t)$ carries $2\pi$, and the disc has radius $\sqrt Y$.

---

## Statements about $\mathbb Z[i]$

### S4. `Gauss.LandauTheorem`

**Statement.** $\mathcal N(X)\sqrt{\log X}/X\to\frac\pi4c_\square$ as $X\to\infty$, for the sums of two squares.

**Source.** E. Landau, Arch. Math. Phys. 13 (1908), 305–312. The constant is
$b=\bigl(\tfrac12\prod_{p\equiv3\,(4)}(1-p^{-2})^{-1}\bigr)^{1/2}=0.76422\ldots$; see P. Moree and R. Osburn,
*Two-dimensional lattices with few distances*, arXiv math/0604163, Section 2.

**Where to press.** Check the constant, and the convergence of the product in Lean's sense.

### S5. `Gauss.PracharTheorem`

**Statement.** Let $M\ge1$ and let $c$ be prime to $M$. The proportion of the sums of two squares $n\le X$ with
$n\equiv c\pmod M$ tends to $\delta$ as $X\to\infty$. Here $\delta=0$ if $4\mid M$ and $c\not\equiv1\pmod4$, and
otherwise
$$\delta=\frac{(4,M)}{(2,M)\,M}\prod_{p\mid M,\ p\equiv3\,(4)}\Bigl(1+\frac1p\Bigr).$$

**Source.** K. Prachar, Math. Nachr. 10 (1953), 51–54, as quoted by H. Iwaniec, *The half dimensional sieve*,
Acta Arith. 29 (1976), 69–95, (1.1) on p. 69 and p. 70. Iwaniec gives the asymptotic formula with this constant times $b$
for $(k,l)=1$ and $l\equiv1\pmod{(4,k)}$.

**Where to press.** The densities of the classes prime to $M$ must add up to the proportion of the sums of two
squares that are prime to $M$: this is $1/2$ for $M=2,4,8$ and $8/9$ for $M=3$. Take $M$ divisible by primes
$\equiv3\pmod4$, where $c$ prime to $M$ carries more than its share.
Take $M$ divisible by 2 and not by 4. In Lean $c$ may be negative.

### S6. `Gauss.HeckeMertensRayClasses`

**Statement.** Let $m\ge1$, and let $w\in(\mathbb Z/m)^2$ with $w_1^2+w_2^2$ a unit modulo $m$. Let $\varphi$ be the
number of such $w$. There is a constant $C$ such that for all real $x\ge3$
$$\sum_{\substack{q\le x\\ q\equiv1\,(4)}}\frac{\#\{(a,b)\in\mathbb Z^2:\ a^2+b^2=q,\ (a,b)\equiv w\ (m)\}}q
\ \ge\ \frac4\varphi\log\log x-C .$$

**Source.** M. Rosen, *A generalization of Mertens' theorem*, J. Ramanujan Math. Soc. 14 (1999), 1–19, Theorem 4
with equation (29), and p. 12, which quotes Landau, Math. Z. 2 (1918), Satz LXXXIII. For a character $\chi$ of finite
order of the ray class group, $\sum_{N\mathfrak p\le x}\chi(\mathfrak p)/N\mathfrak p$ is bounded if $\chi$ is not
trivial, and it is $\log\log x+O(1)$ if $\chi$ is trivial. Orthogonality then gives one ray class.

**Where to press.** Take the moduli $m=1$ and $m=2$, for which different units of $\mathbb Z[i]$ have the same residue,
so that the number of generators in a class is not 1. Take $m$ divisible by $1+i$ or by split primes.

### S7. `Gauss.MertensOneModFour`

**Statement.** There is a constant $C$ with $\sum_{p\le x,\ p\equiv1\,(4)}1/p\le\frac12\log\log x+C$ for all real $x\ge2$.

**Source.** Rosen, as above, Lemma 2.4, for $\mathbb Q(i)$: $\sum_{N\mathfrak p\le x}1/N\mathfrak p=\log\log x+O(1)$.

**Where to press.** For $2\le x<e$ the right side contains a negative $\log\log x$.

### S8. `Gauss.HeckeEquidistribution`

**Statement.** Let $M\ge1$. Let $\chi:\mathbb Z[i]\to\mathbb C$ be completely multiplicative, periodic modulo $M$, of absolute
value 1 at the elements prime to $M$ and 0 elsewhere. Let $\ell\in\mathbb Z$ with $\chi(u)u^\ell=1$ for the four units $u$.
Put $\psi(\alpha)=\chi(\alpha)(\alpha/|\alpha|)^\ell$, and suppose that $\psi(\alpha)\ne1$ for some $\alpha$ prime to $M$. Then
$$\sum_{\pi\ \text{prime element},\ N\pi\le x}\psi(\pi)=o\Bigl(\frac x{\log x}\Bigr).$$

**Source.** S. Lang, *Algebraic Number Theory*, Chapter XV §5, Theorem 5 (p. 316): if a character of the idele class group
is not trivial on the ideles of norm 1, the sum of its values over the prime ideals of norm at most $x$ is $o(x/\log x)$.
Example 2 (p. 318) is the case of Hecke's characters of an imaginary quadratic field.

**Where to press.** Is every $\psi$ that Lean admits covered by Lang's theorem? Lang excludes the characters
$\mathfrak a\mapsto N\mathfrak a^{it}$, and Lean excludes only $\psi=1$. Take imprimitive $\chi$, and $M=1$ with
$4\mid\ell$. Lean sums over prime elements, so each prime ideal is counted four times.

### S9. `Gauss.GaussPrimeIdealTheorem`

**Statement.** The number of prime elements $\pi$ of $\mathbb Z[i]$ with $N\pi\le x$ is $\sim4x/\log x$.

**Source.** Lang, *Algebraic Number Theory*, Chapter XV §5, Theorem 4 (p. 315): the number of prime ideals of norm at most
$x$ is $\sim x/\log x$.

**Where to press.** Only the factor 4 needs a check.

---

## Statements about $\mathbb Z[\omega]$

### S10. `Eis.BernaysTheorem`

**Statement.** $\mathcal N(X)\sqrt{\log X}/X\to\frac\pi{2\sqrt3}c_\triangle$ as $X\to\infty$, for the integers of the form
$a^2+ab+b^2$. (The project assumes it twice, once as Bernays' theorem for Corollary E and once as Landau's theorem for
$\mathbb Z[\omega]$.)

**Source.** P. Bernays, Dissertation, Göttingen 1912; Moree and Osburn, as above, (2.3) and Theorem 4, with the constant
$0.63890\ldots$. V. Blomer and A. Granville, Duke Math. J. 135 (2006), 261–302, (1.5) and (1.6), give the same constant.

**Where to press.** Check the constant.

### S11. `Eis.PracharTheorem`

**Statement.** Let $M\ge1$ and let $c$ be prime to $M$. The proportion of the numbers $n\le X$ of the form $a^2-ab+b^2$ with
$n\equiv c\pmod M$ tends to $\delta$. Here $\delta=0$ if $3\mid M$ and $c\not\equiv1\pmod3$, and otherwise
$\delta=\frac{t}{M}\prod_{p\mid M,\ p\equiv2\,(3)}(1+\frac1p)$ with $t=2$ if $3\mid M$ and $t=1$ if not.

**Source.** We know no source for all moduli. J. Schlitt, arXiv 2308.13959v2, Theorem 1.1, covers the moduli prime to 6. In
our project this statement is proved in Lean from S20 with $\varpi=\frac12$
(`ArithmeticRigidity/PartIV/Asm6Prachar.lean`), so it stands or falls with S20.

**Where to press.** Take $M=1,2,3,4,6,9$. The prime 2 is $\equiv2\pmod3$, so it carries the factor $\frac32$.

### S12. `Eis.HeckeMertensRayClasses`

**Statement.** The analogue of S6: $m\ge1$, $w\in(\mathbb Z/m)^2$ with $w_1^2-w_1w_2+w_2^2$ a unit, $\varphi$ the number of
such $w$, the primes $q\equiv1\pmod3$, the representations $q=a^2-ab+b^2$ with $(a,b)\equiv w$, and the lower bound
$\frac6\varphi\log\log x-C$ for $x\ge3$.

**Source.** The same as for S6, for $\mathbb Q(\omega)$.

**Where to press.** Take $m=1$, $m=2$ and $m=3$. Modulo 2 the units $\pm1$ coincide, and modulo 3 the ramified prime divides
$m$.

### S13. `Eis.MertensOneModThree`

**Statement.** There is a constant $C$ with $\sum_{p\le x,\ p\equiv1\,(3)}1/p\le\frac12\log\log x+C$ for all real $x\ge2$.

**Source.** Rosen, Lemma 2.4, for $\mathbb Q(\omega)$.

**Where to press.** As for S7.

### S14. `Eis.HeckeEquidistribution`

**Statement.** The analogue of S8 for $\mathbb Z[\omega]$, with its six units.

**Source.** As for S8.

**Where to press.** As for S8. In Lean $\mathbb Z[\omega]$ is `QuadraticAlgebra ℤ (-1) (-1)`, and the element $x+y\omega$ has
norm $x^2-xy+y^2$.

### S15. `Eis.EisPrimeIdealTheorem`

**Statement.** The number of prime elements $\pi$ of $\mathbb Z[\omega]$ with $N\pi\le x$ is $\sim6x/\log x$.

**Source.** As for S9.

**Where to press.** Only the factor 6 needs a check.

---

## Class numbers, zeta values and discriminants

### S16. `Gap.ChevalleyAmbiguous`

**Statement.** Let $r$ be the number of prime ideals of $K$ that are ramified over $F$, and let $e$ be the number of real
places of $F$ that become complex in $K$. Then
$$h_F\,2^{r+e}\le2\,h_K\,\bigl[\mathcal O_F^\times:\mathcal O_F^\times\cap N_{K/F}(K^\times)\bigr].$$

**Source.** S. Lang, *Cyclotomic Fields I and II*, Chapter 13 §4, Lemma 4.1 (p. 307), for a cyclic extension $K/F$ with group
$G$: the number of ideal classes of $K$ that are fixed by $G$ is
$h_F\prod_ve_v\big/\bigl([K:F]\,[\mathcal O_F^\times:\mathcal O_F^\times\cap N_{K/F}(K^\times)]\bigr)$, where $e_v$ is the
ramification index at $v$, over all places $v$ of $F$, the infinite ones included.

**Where to press.** In Lean $e$ is the number of real places of $F$ minus half the number of real places of $K$, in natural
numbers. The unit index counts units that are norms of elements of $K^\times$, and not only of units. Test fields with
few ramified places (S25 for $a=-1$ gives $r+e\ge2$), fields in which no finite prime ramifies, and fields with real
places above and below.

### S17. `Gap.XiMonotone`

**Statement.** For every number field $F$ with $r_1$ real and $r_2$ complex places, discriminant $d_F$ and residue $\rho_F$ of
$\zeta_F$ at 1,
$$\frac{\sqrt{|d_F|}\,\rho_F}{(2\pi)^{r_2}}\le\frac{2\,|d_F|\,\zeta_F(2)}{\pi^{r_1}(2\pi)^{2r_2}} .$$

**Source.** Lang, *Algebraic Number Theory*, Chapter XIII §3, Theorems 2 and 3 (pp. 259–260). Theorem 3 writes
$F(s)=(2^{-r_2}\pi^{-n/2}|d_F|^{1/2})^s\,\Gamma(s/2)^{r_1}\Gamma(s)^{r_2}\zeta_F(s)$ as $\lambda/(s(s-1))$ plus a sum of integrals
that are positive for real $s$, where $\lambda=2^{r_1}h_FR_F/w_F$. At $s=2$ this gives $\lambda\le2F(2)$.

**Where to press.** The margin is small: for $F=\mathbb Q$ the inequality reads $1\le\pi/3$. Test fields of small
discriminant in each signature, where the margin should be smallest. Mathlib defines $\rho_F$ by the class number formula
$2^{r_1}(2\pi)^{r_2}h_FR_F/(w_F\sqrt{|d_F|})$.

### S18. `Gap.DedekindZetaTwoLe`

**Statement.** $\zeta_F(2)\le(\pi^2/6)^{[F:\mathbb Q]}$ for every number field $F$.

**Source.** The Euler product of $\zeta_F$ for $\operatorname{Re}s>1$; Lang, *Algebraic Number Theory*, Chapter VIII §2, p. 160.

**Where to press.** Equality holds for $F=\mathbb Q$.

### S19. `Gap.DedekindRamified`

**Statement.** The product of the norms $N\mathfrak P$ of the prime ideals $\mathfrak P$ of $K$ that are ramified over $F$ is at
most $|d_K|/d_F^2$.

**Source.** Lang, *Algebraic Number Theory*, III §1, Proposition 5 (p. 60), III §2, Proposition 8 (p. 62), and III §3,
Proposition 14 (p. 66). A prime that is ramified over $F$ divides the different of $K/F$, and the norm of the different is
$|d_K|/d_F^2$. For the definition of ramification in Lean see also I §7, Corollary 3 of Proposition 21 (p. 26).

**Where to press.** Test extensions in which no finite prime ramifies, where the empty product is 1 and equality holds, and
extensions that are wildly ramified at 2.

---

## Statements for the other fields

### S20. `Delange`

**Statement.** Let $a_n\ge0$ and $\varpi>0$. Suppose that $\sum a_nn^{-s}$ converges absolutely for $\operatorname{Re}s>1$ and equals
$(s-1)^{-\varpi}g(s)+h(s)$ there, where $g$ and $h$ are analytic at every point with $\operatorname{Re}s\ge1$, and $g(1)\ne0$. Then
$$\sum_{1\le n\le y}a_n\sim\frac{\operatorname{Re}g(1)}{\Gamma(\varpi)}\,y\,(\log y)^{\varpi-1}\qquad(y\to\infty).$$

**Source.** H. Delange, Ann. Sci. École Norm. Sup. 71 (1954), 213–242, Théorème III; G. Tenenbaum, *Introduction to Analytic
and Probabilistic Number Theory*, Chapter II.7, Theorem 7.28, part (i). Tenenbaum's theorem allows more general singularities.
The statement is the case of a single term $(s-1)^{-\varpi}$.

**Where to press.** Take $\varpi<1$, $\varpi=1$ (the theorem of Wiener and Ikehara), and integers $\varpi\ge2$. Lean says only that
$g$ and $h$ are analytic at each point of the closed half-plane, without a common neighbourhood and without a growth
condition. It uses $\operatorname{Re}g(1)$; is $g(1)$ real and positive under the hypotheses?

### S21. `HeckeL`, for $k=K$ and $k=F$

**Statement.** Let $\mathfrak m\ne0$ be an integral ideal of $k$. Let $\upsilon$ be a multiplicative function of absolute value 1 on
the nonzero integral ideals. Suppose that $\upsilon((\alpha))=\omega_f(\alpha)\,\omega_\infty(\alpha)$ for all integers $\alpha\ne0$
prime to $\mathfrak m$, with a character $\omega_f$ of $(\mathcal O/\mathfrak m)^\times$ and a continuous character $\omega_\infty$ of
$(k\otimes\mathbb R)^\times$ of absolute value 1. Suppose that there is no real $t$ with $\upsilon(\mathfrak c)=N\mathfrak c^{it}$ for all
$\mathfrak c$ prime to $\mathfrak m$. Then $\sum\upsilon(\mathfrak c)N\mathfrak c^{-s}$, over the $\mathfrak c$ prime to $\mathfrak m$,
extends from $\operatorname{Re}s>1$ to an entire function that has no zero on $\operatorname{Re}s=1$.

**Source.** J. Neukirch, *Algebraic Number Theory*, Chapter VII, (6.1) for the definition, (6.14) for the passage to characters
of the idele class group, and (8.5) for the continuation; Lang, *Algebraic Number Theory*, XIV §7, Theorem 12, and XIV §8,
Theorem 14, for the continuation, and XV §4, Theorem 3 (p. 314), for the zeros.

**Where to press.** Take $\mathfrak m=(1)$, imprimitive characters, characters of the class group, and characters with a nontrivial
infinite part. The values of $\upsilon$ at ideals that are not prime to $\mathfrak m$ are arbitrary, and the series omits them, so the
Euler factors at $\mathfrak m$ are missing.

### S22. `HeckeZeta`, for $k=K$ and $k=F$

**Statement.** $\zeta_k(s)=\rho_k/(s-1)+g(s)$ for $\operatorname{Re}s>1$, with $g$ entire, and the right side has no zero with
$\operatorname{Re}s=1$, $s\ne1$.

**Source.** Neukirch, VII (5.11); Lang, XV §4, Theorem 2 (p. 313).

**Where to press.** $F$ may be $\mathbb Q$. $\rho_k$ is the constant of the class number formula in Mathlib.

### S23. `HasseNormTheorem`

**Statement.** An element $a\in F^\times$ is a norm from $K^\times$ if and only if it is a norm at every place of $F$. At a finite
place $v$ Lean says that $a=x^2+N(\delta)y^2$ has a solution in $F_v$ for some $\delta\in K^\times$ with $\bar\delta=-\delta$. At a real
place that becomes complex in $K$ it says $a>0$. At the other infinite places it says nothing.

**Source.** Neukirch, VI (4.5), for cyclic extensions; also Lang, *Algebraic Number Theory*, IX §6.

**Where to press.** The choice of $\delta$ should not matter. At a split prime the form $x^2+N(\delta)y^2$ is isotropic.

### S24. `LocalSymbols`

**Statement.** Let $v$ be a finite place of $F$. If $v$ splits in $K$, every $a\in F_v^\times$ is a local norm in the sense of S23. If
$v$ is inert, $a\in F_v^\times$ is a local norm if and only if $v(a)$ is even. If $v$ ramifies, some unit is not a local norm; for
$a,b\in F_v^\times$ the product $ab$ is a local norm if and only if $a$ and $b$ are both local norms or are both not; and every $a$ close
enough to 1 is a local norm.

**Source.** Lang, *Algebraic Number Theory*, IX §3, Lemma 4, and VII §4 (p. 148): for a quadratic extension of local fields the norms have index 2,
and the index of the norms of units in the units is the ramification index.

**Where to press.** Take $v$ above 2, ramified and inert. Lean writes "inert" as "neither split nor ramified", in the sense of the
conventions above.

### S25. `SymbolProductFormula`

**Statement.** For $a\in F^\times$ the number of places of $F$, finite and infinite, at which $a$ is not a local norm is finite and even.

**Source.** Lang, *Algebraic Number Theory*, X §3, and XI §4, Theorem 3: the Artin map on ideles is trivial on $F^\times$, and the kernel of
its restriction to $F_v^\times$ consists of the local norms.

**Where to press.** Take $a=-1$, and $a$ of both signs at the real places.

### S26. `WeakApproximation`

**Statement.** $F$ is dense in $(F\otimes\mathbb R)\times\prod_{v\in S}F_v$ for every finite set $S$ of finite places.

**Source.** Lang, *Algebraic Number Theory*, II §1, Theorem 1 (the approximation theorem of Artin and Whaples).

**Where to press.** The product contains all infinite places.

### S27. `CharacterExtension`

**Statement.** A continuous character of a closed subgroup of a locally compact Hausdorff abelian group extends to a continuous
character of the group.

**Source.** W. Rudin, *Fourier Analysis on Groups*, Theorem 2.1.4 (p. 36).

**Where to press.** The characters take values in the unit circle.

### S28. `CharactersDense`

**Statement.** On a compact Hausdorff abelian group the finite linear combinations of continuous characters are uniformly dense in
the continuous complex functions.

**Source.** Rudin, Section 1.5.2 (p. 24).

**Where to press.** Take finite groups and the trivial group.

### S29. `CompactAbelianSeparates`

**Statement.** If $a\ne1$ is an element of a compact Hausdorff abelian group, some continuous character $\chi$ has $\chi(a)\ne1$.

**Source.** Rudin, Section 1.5.2 (p. 24).

**Where to press.** In Lean the group is a `Group`, and commutativity is a hypothesis.

### S30. `HeckeMertensWeak`, for $k=K$

**Statement.** (i) $\bigl|\sum_{N\mathfrak P\le y}1/N\mathfrak P-\log\log y\bigr|\le C$ for all real $y\ge3$. (ii) Let $\upsilon$ be as in S21,
not of the form $N\mathfrak c^{it}$ on the ideals prime to $\mathfrak m$. For every $\varepsilon>0$ there is a $C$ such that
$\bigl|\sum_{N\mathfrak P\le y,\ \mathfrak P\nmid\mathfrak m}\upsilon(\mathfrak P)/N\mathfrak P\bigr|\le\varepsilon\log\log y+C$ for all real
$y\ge3$.

**Source.** (i) is Rosen's Lemma 2.4. (ii) follows from Lang, XV §5, Theorems 4 and 5 (pp. 315–316), by partial summation.

**Where to press.** At $y=3$ the term $\log\log y$ is about 0.094, so $C$ must carry the small $y$. A prime $\mathfrak P$ is left out of
the sum in (ii) if and only if it contains $\mathfrak m$.
