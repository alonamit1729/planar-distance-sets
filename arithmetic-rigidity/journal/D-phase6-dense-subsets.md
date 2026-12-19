# Investigator D, phase 6: MS(Q(i), 1) for arbitrary dense subsets (the sharp-constant theorem)

Written 19 Dec 2026, 01:40-02:20 UTC (one sitting; far less wall-clock time than the 3.5 h budget, so read it as a
first draft that has had one self-audit and no independent review). Scripts and logs: `../code/D/p6/` (list in §9; every number quoted is
printed by one of them). Tags: [PROVED] = full proof below with exact citations, not yet seen by a reviewer;
[PROOF-DRAFT] = proof written, named routine steps compressed; [COMPUTED]; [HEURISTIC]; [CONJECTURE]; [FAILED];
[SOURCE-CLAIM] = quoted from the literature from memory, not re-read today.

Notation. $O=\mathbb Z[i]$, $N(z)=|z|^2$, $\Phi_n=\{d\in O:N(d)=n\}$, $r(n)=|\Phi_n|$, $\mathcal N$ = the set of norms,
$\mathcal N(X)=\#\{n\le X:n\in\mathcal N\}\sim bX/\sqrt{\log X}$, $b=0.7642$. $e(t)=e^{2\pi it}$. For $\theta,z\in\mathbb C$:
$\langle\theta,z\rangle=\mathrm{Re}(\theta\bar z)$ (the real scalar product), and
$$S_n(\theta)=\sum_{d\in\Phi_n}e(\langle\theta,d\rangle)\qquad(\theta\in\mathbb C/O;\ S_n\text{ is real and even}).$$
*Major arcs:* for $Q,K\ge1$ and $X\ge1$, $\mathfrak M(Q,K;X)=\{\theta\in\mathbb C:\ |\theta-a/q|\le K/\sqrt X$ for some
$a,q\in O$, $0<N(q)\le Q\}$. A split prime is a rational prime $p\equiv1\pmod 4$, $p=\varpi\bar\varpi$.

## 0. Summary

1. **Main Theorem (MS(Q(i),1)) [PROOF-DRAFT: complete proof in §§3-7, every step written or cited; unreviewed; no rate].**
   For every $\delta>0$: if $S\subset\mathbb Z[i]$ lies in a disc of radius $R$ and $|S|\ge\delta\pi R^2$ then
   $$D(S)\ \ge\ (1-o_\delta(1))\ c\,\frac{|S|}{\sqrt{\log|S|}},\qquad c=\frac{4b}{\pi}=0.9730,\qquad R\to\infty ,$$
   uniformly in $S$. The $o_\delta(1)$ is **ineffective** (a compactness argument, §7). The same proof applies to
   $\mathbb Z[\omega]$ with $0.7045$ (and to the other class-number-one rings); I did not re-check every line there (§8).
2. **Theorem E (the crux; fibres on minor arcs) [PROOF-DRAFT, effective; §§3-4].** For every $\varepsilon>0$ there are
   $Q,K,X_0$ such that for all $X\ge X_0$ and **all** $\theta\notin\mathfrak M(Q,K;X)$:
   $$\sum_{n\le X,\ n\in\mathcal N}\frac{|S_n(\theta)|}{r(n)}\ \le\ \varepsilon\,\mathcal N(X).$$
   So $Q,K$ depend on $\varepsilon$ only: **no growing modulus**, no restriction estimate, no Kloosterman sums, no
   mean-value theorem for multiplicative functions. The proof is: split $n=n_1n_2$ with $n_1$ the part of $n$ made of
   split primes in a *fixed* window; then $S_n(\theta)=\frac14\sum_{y\in\Phi_{n_2}}S_{n_1}(\theta\bar y)$; Cauchy–Schwarz
   over $y$ **inside the fibre**; majorise the weight $1/r(N(y))$ by an average of indicator functions of sifted sets;
   and estimate exponential sums over sifted Gaussian integers by the fundamental lemma of sieve theory (small
   denominators) and a type I bound (large denominators).
3. **What had to change in the coordinator's sketch.** (a) Step 2 as proposed (second moment over $n$ of $S_n$) cannot
   work with bounded $Q$: the unweighted second moment is dominated by $n$ with huge $r(n)$, and with the weight
   $r(n)^{-2}$ the inner sum carries a multiplicative weight of "dimension $1/4$", for which a Montgomery–Vaughan bound
   $x/\log x$ needs denominators $\ge(\log x)^{3/2}$. The window factorisation avoids both. (b) Step 3: a sharp
   Fourier projection is not $[0,1]$-valued; use convolution with a Bohr box (modulus $M$, side $\eta R$). (c) Step 4:
   the positivity constant $c(\tau,q,K)$ depends on $(Q,K)$, which depend on $\varepsilon$, which must be smaller than
   $c$: circular. The example $S=\mathfrak p^k\cap$ disc shows that the fibre average of the autocorrelation really does
   depend on the structure (factor $1/(k+1)$). I break the circle by passing to a limit object $F$ on
   $\mathbb C\times\hat O$ along a hypothetical sequence of counterexamples; this costs effectivity. A quantitative
   version needs a *robust* norm Kneser inequality (§8, open).
4. **Numerical evidence [COMPUTED, §2.2].** $X=10^5,10^6,10^7$, 23 frequencies. Generic $\theta$:
   mean of $|S_n|^2/r(n)$ over $\{n:r(n)=r\}$ is $1.00\pm0.03$ for $r=4,\dots,128$ (exact square-root cancellation in
   each fibre; $2.00$ for $\theta$ on a symmetry axis). Rational $\theta$ of small denominator: $|S_n|/r(n)$ does not
   decay ($0.38$ to $0.45$ for $q=3$, all $r$), and matches the local prediction $0.444$. $\sum|S_n|/r(n)/\mathcal N(X)$:
   $0.238,0.234,0.227$ (generic) — it decays only like $(\log X)^{-0.146}$ (it is $\approx0.8\,\mathbb E\,r^{-1/2}$), so
   the asymptotic regime of the Main Theorem is far beyond any computation. Sifted sums (Lemma R): the main-term
   formula of the proof is reproduced to 4 digits.

---

## 1. The reduction and the three inputs

Let $S\subset O$ be finite, $\hat 1_S(\theta)=\sum_{z\in S}e(-\langle\theta,z\rangle)$ on the torus $\mathbb T=\mathbb C/O$ (area 1). Then
$\int_{\mathbb T}|\hat 1_S|^2=|S|$ and, for $n\ge1$,
$$T_n:=\sum_{d\in\Phi_n}(1_S*1_{-S})(d)=\int_{\mathbb T}|\hat 1_S(\theta)|^2S_n(\theta)\,d\theta ,\qquad n\text{ is a squared distance of }S\iff T_n>0.\tag{1.1}$$
If $\mu$ is a probability measure on $O$ and $F=1_S*\mu$, then $0\le F\le1$, $\hat F=\hat 1_S\hat\mu$ and
$$T_n=\underbrace{\sum_{d\in\Phi_n}(F*\tilde F)(d)}_{\text{main}_n\ \ge0}\ +\ \underbrace{\int_{\mathbb T}|\hat 1_S|^2\,(1-|\hat\mu|^2)\,S_n\,d\theta}_{\text{err}_n},\qquad \tilde F(z)=F(-z).\tag{1.2}$$
With $X=4R^2$: on $\mathfrak M(Q,K;X)$ we shall have $0\le1-|\hat\mu|^2\le\varepsilon$, so that part of $\mathrm{err}_n$ is at most
$\varepsilon|S|r(n)$ for every $n$; off the major arcs $0\le1-|\hat\mu|^2\le1$ and Theorem E gives
$$\sum_{n\le X}\frac1{r(n)}\Big|\int_{\mathbb T\setminus\mathfrak M}|\hat 1_S|^2(1-|\hat\mu|^2)S_n\Big|\ \le\ \int_{\mathbb T}|\hat 1_S|^2\sup_{\theta\notin\mathfrak M}\sum_{n\le X}\frac{|S_n(\theta)|}{r(n)}\ \le\ \varepsilon|S|\,\mathcal N(X).\tag{1.3}$$
This is the $\ell^1$–$\ell^\infty$ duality the coordinator proposed (only a bound uniform in $\theta$ is needed, because
$|\hat 1_S|^2d\theta$ has bounded mass). It is also *necessary* for this route: $|\hat 1_S|^2$ can be concentrated at a single
minor frequency. The inputs:

- **Theorem E** (§§3-4): the display in §0.2.
- **Proposition F** (§5): for fixed $M$ and a fixed continuous test function $H$, for all but $o(\mathcal N(X))$ norms $n$
  the average of $H(d/R,d \bmod M)$ over $d\in\Phi_n$ is the integral of $H$ over the adelic fibre of the norm map
  (Hecke's equidistribution of primes for Grössencharacters).
- **Proposition N** (§6): the norm Kneser inequality NK$_\infty$ of phase 5 for measurable $[0,1]$-valued functions on
  $G=\mathbb C\times\hat O$, in the form "the fibre average of $F\star\tilde F$ is positive on a set of norm types of
  measure $\ge\frac4\pi m(F>0)$".

## 2. Theorem E: statement, remarks, numerical evidence

**Theorem E.** For every $\varepsilon>0$ there exist $Q,K,X_0$ such that for all $X\ge X_0$ and all
$\theta\in\mathbb C\setminus\mathfrak M(Q,K;X)$: $\sum_{n\le X,n\in\mathcal N}|S_n(\theta)|/r(n)\le\varepsilon\,\mathcal N(X)$.

### 2.1 Remarks

1. Equivalent form: for $\theta$ off the major arcs, all but $\sqrt\varepsilon\,\mathcal N(X)$ norms $n\le X$ have
   $|S_n(\theta)|\le\sqrt\varepsilon\,r(n)$: the lattice points on almost all circles are equidistributed against every
   fixed additive character that is not near a rational of small height. This is missing lemma ML2 of phase 5 (for one
   frequency, which is all the Fourier argument needs), uniformly in the frequency.
2. Both exclusions are necessary. $\theta=a/q$: $S_n(a/q)/r(n)$ tends for typical $n$ to a normalised complete sum over
   $\{d \bmod q:N(d)\equiv n\}$, of size $\asymp q^{-1/2}$, not $o(1)$. $|\theta|\le K/\sqrt X$: $S_n(\theta)/r(n)\approx
   J_0(2\pi|\theta|\sqrt n)$ by angular equidistribution. Also necessary is the exceptional set of $n$: for $\theta=a/p$ with
   $a\perp$ an isotropic line mod $p$ (e.g. $\theta=(1/5,2/5)$) and $p\mid n$, $S_n(\theta)/r(n)\approx\frac12$; such $n$ have
   density $1/p$.
3. Why the obvious second moment fails. $\sum_{n\le X}|S_n(\theta)|^2=\sum$ over pairs $z,z'$ of equal norm,
   $z=ga$, $z'=\epsilon g\bar a$ ($\gcd(a,\bar a)=1$), $z-z'=g(a-\epsilon\bar a)$; the sum over $g$ is a lattice exponential
   sum with Bessel decay. But $\sum_nr(n)^2\asymp X\log X$ while the typical $n$ contribute
   $\mathcal N(X)(\log X)^{\log2+o(1)}$: a saving $(\log X)^{-0.81}$ over trivial is needed, i.e. denominators
   $\ge(\log X)^{0.81}$. With the weight $r(n)^{-2}$ the trivial bound is exactly $\mathcal N(X)$, but the $g$-sum now
   carries the multiplicative weight $r(N(g)N(a))^{-2}$ (mean $(\log)^{-3/4}$), and the available bound for
   $\sum_gf(g)e(\langle\phi,g\rangle)$, $f$ multiplicative (Montgomery–Vaughan type, $x/\log x+x/\sqrt q$), beats
   $x(\log x)^{-3/4}$ only for $q\ge(\log x)^{3/2}$. [HEURISTIC accounting; this is the coordinator's obstruction, and it
   is real for that formulation.]
4. The way out: do not take the second moment over the whole fibre. Take out of $n$ only its prime factors in a fixed
   window $[P_1,P_2]$. The part $n_1$ is bounded, $r(n_1)$ is large for most $n$, and $S_{n_1}(\phi)/r(n_1)$ is a *fixed*
   trigonometric polynomial with $L^2(\mathbb T)$ norm $r(n_1)^{-1/2}$. It is evaluated at the points $\theta\bar y$,
   $y\in\Phi_{n_2}$, and those points are equidistributed in $\mathbb T$ when $y$ runs over *all* Gaussian integers with
   the weight $1/r(N(y))$ — for which an upper bound sieve suffices, because after Cauchy–Schwarz everything is
   nonnegative.

### 2.2 Numerical evidence  [COMPUTED: `fibre_sums.py`, `fibre_sums_1e5.log`, `_1e6.log`, `_1e7.log`]

$E_1=\mathcal N(X)^{-1}\sum_{n\le X}|S_n(\theta)|/r(n)$; "by $r$": the mean of $|S_n(\theta)|^2/r(n)$ over
$\{n\le X:r(n)=r\}$ (the value 1 means random phases; the value $r$ means no cancellation). $X=10^7$,
$\mathcal N(X)=1985459$:

| $\theta$ | $E_1$ at $10^5,10^6,10^7$ | $\lvert S_n\rvert^2/r$ at $r=8,16,32,64,128$ ($X=10^7$) |
|---|---|---|
| $0$ | 1, 1, 1 | 8, 16, 32, 64, 128 |
| $(\sqrt2,\sqrt3)$ | 0.238, 0.234, 0.227 | 1.00, 0.99, 0.98, 1.02, 1.23 |
| $(\pi,e)$ | 0.245, 0.234, 0.227 | 1.00, 1.00, 0.99, 1.01, 0.96 |
| $((\sqrt5-1)/2,0)$ | 0.342, 0.332, 0.323 | 2.00, 1.98, 1.95, 1.93, 2.00 |
| $(1/101,0)$ | 0.348, 0.330, 0.323 | 2.00, 1.99, 1.96, 1.91, 1.89 |
| $(1/1009,3/1009)$ | 0.272, 0.251, 0.239 | 1.00, 1.12, 1.28, 1.43, 1.58 |
| $(10/\sqrt X,0)$ | 0.343, 0.330, 0.323 | 2.00, 1.98, 1.95, 1.92, 1.79 |
| $(X^{1/4}/\sqrt X,0)$ | 0.342, 0.331, 0.323 | 2.00, 1.99, 1.97, 1.93, 1.75 |
| $(1/3,0)+(10/\sqrt X,0)$ | 0.342, 0.331, 0.323 | 2.00, 1.98, 1.97, 1.92, 1.95 |
| $(1/\sqrt X,0)$ (major, $K=1$) | 0.375, 0.368, 0.363 | 2.20, 2.55, 3.31, 4.80, 6.96 |
| $(1/3,0)$ (major) | 0.454, 0.452, 0.450 | 2.14, 4.06, 7.50, 13.1, 20.7 |
| $(1/5,2/5)$ (major, isotropic) | 0.289, 0.288, 0.287 | 0.50, 1.31, 3.94, 12.5, 38.8 |
| $(1/13,5/13)$ (major, isotropic) | 0.236, 0.229, 0.224 | 0.78, 0.95, 2.18, 6.84, 22.8 |
| $(1/29,0)$ | 0.345, 0.335, 0.329 | 2.01, 2.05, 2.19, 2.55, 2.98 |

Reading. (i) Off the major arcs the fibres show exact square-root cancellation, $\mathbb E|S_n|^2=r(n)$ (times 2 when
$\theta$ is fixed by a reflection of the square lattice), for every $r$ in range and for $|\theta|$ from $10/\sqrt X$ up.
(ii) On major arcs $|S_n|^2/r$ grows linearly in $r$: no decay of $|S_n|/r$; for $(1/3,0)$ the values $|S_n|/r=0.45,0.43,0.41,0.38$
($r=16,32,64,128$) lie between the local predictions $\frac{0.25+0.5}2=0.375$ for $3\nmid n$ (the four points of
$\{N\equiv1\}$, $\{N\equiv2\}$ mod 3) and $\frac89\cdot0.375+\frac19=0.444$ for all $n$ ($9\mid n$ gives 1; large $r$ with $n\le X$
favours $9\nmid n$). (iii) The transition is at bounded height: $q=29$ and $q=101$ are
already "minor" at these $X$ for most $n$. (iv) $E_1$ on minor arcs is $0.81$ (generic) or $1.15$ (axis) times
$\mathbb E_{n}r(n)^{-1/2}=0.301,0.290,0.282$, which decays like $(\log X)^{(2^{-1/2}-1)/2}=(\log X)^{-0.146}$ [HEURISTIC].
**The $\varepsilon$ of Theorem E is about $0.23$ at $X=10^7$ and falls below $0.1$ only for $\log X\gtrsim10^4$.** Nothing
asymptotic about the Main Theorem can be seen numerically; only the mechanism can be, and it is.

### 2.3 Uniformity in $\theta$: the height profile  [COMPUTED: `height_profile.py`, `height_profile_1e5.log`]

$X=10^5$; all Gaussian fractions $\theta=a/q$ with $N(q)\le400$ (144 values of $N(q)$, every reduced $a$ mod $q$ up to the
symmetries of the square). $E_1^{\flat}(\theta)$ := the mean of $|S_n(\theta)|/r(n)$ over the 1522 norms with $r(n)\ge32$
(to see past the small fibres). Generic level: $E_1=0.238$, $E_1^\flat=0.149$; axis level: $0.342$, $0.187$.

| $Q$ | 2 | 5 | 10 | 20 | 40 | 80 | 160 | 320 |
|---|---|---|---|---|---|---|---|---|
| $\sup_{N(q)>Q}E_1^\flat(a/q)$ | 0.419 | 0.419 | 0.409 | 0.301 | 0.301 | 0.301 | 0.255 | 0.217 |
| attained at $N(q)$ | 5 | 10 | 18 | 49 | 49 | 98 | 242 | 338 |
| $\sup_{N(q)>Q}E_1(a/q)$ | 0.519 | 0.454 | 0.454 | 0.418 | 0.418 | 0.376 | 0.359 | 0.353 |

The supremum over the complement of the major arcs falls to the generic level as $Q$ grows, as Theorem E says, and the
right height is the norm of the **Gaussian** denominator: $(1/5,2/5)=1/(1-2i)$ has height 5, and $(1/2,1/2)=1/(1-i)$ has
height 2 with $|S_n|=r(n)$ for every $n$ (the parity character). The worst denominators are rational primes
$q=3,5,7,11,13$ and $(1+i)q$, with $E_1^\flat\approx0.41,0.30,0.30,0.26,0.22$: decay like $N(q)^{-1/4}$, the size of a
complete sum over a circle mod $q$.

---

## 3. Proof of Theorem E, part 1: reduction to sifted exponential sums

### 3.1 The window factorisation  [PROVED]

Fix $5\le P_1<P_2$ and let $\mathcal W$ = the split primes in $[P_1,P_2]$, $\kappa=\sum_{p\in\mathcal W}1/p$. For $n\in\mathcal N$ write
$n=n_1n_2$, $n_1=\prod_{p\in\mathcal W}p^{v_p(n)}$. Both are norms and $\gcd(n_1,n_2)=1$, so by unique factorisation in $O$
every $z\in\Phi_n$ is $z=xy$ with $x\in\Phi_{n_1}$, $y\in\Phi_{n_2}$, in exactly 4 ways. Since
$\langle\theta,xy\rangle=\mathrm{Re}(\theta\bar x\bar y)=\langle\theta\bar y,x\rangle$:
$$S_n(\theta)=\frac14\sum_{y\in\Phi_{n_2}}S_{n_1}(\theta\bar y),\qquad r(n)=\frac{r(n_1)r(n_2)}4,\qquad
\frac{|S_n(\theta)|}{r(n)}\le\frac1{r(n_2)}\sum_{y\in\Phi_{n_2}}|G_{n_1}(\theta\bar y)|,\quad G_m:=\frac{S_m}{r(m)}.\tag{3.1}$$
[COMPUTED: identity checked for three $(n_1,n_2)$, `rough_sums.log`.] $|G_m|^2$ is a trigonometric polynomial on
$\mathbb T$ with nonnegative coefficients of sum 1:
$$|G_m(\phi)|^2=\frac1{r(m)^2}\sum_{x,x'\in\Phi_m}e(\langle\phi,x-x'\rangle),\qquad\text{constant term }\frac1{r(m)},\quad\text{frequencies }|x-x'|\le2\sqrt m.\tag{3.2}$$
Let $\mathcal G=\{m:\ m$ squarefree, all prime factors in $\mathcal W$, $\kappa/4\le\omega(m)\le4\kappa\}$. For $m\in\mathcal G$:
$r(m)=4\cdot2^{\omega(m)}\ge r_0:=4\cdot2^{\kappa/4}$ and $m\le N_0:=P_2^{4\kappa}$. Put
$W_{\mathcal W}(y)=1/r(N(y))$ if $N(y)$ has no prime factor in $\mathcal W$, and $0$ otherwise. Summing (3.1) over $n\le X$ with
$n_1\in\mathcal G$ (the map $n\mapsto(n_1,n_2)$ is a bijection onto pairs with $n_2\in\mathcal N$ free of $\mathcal W$, and
$\sum_{y\in\Phi_{n_2}}1/r(n_2)=1$):
$$\sum_{\substack{n\le X\\n_1(n)\in\mathcal G}}\frac{|S_n(\theta)|}{r(n)}\le\sum_{m\in\mathcal G}\ \sum_{N(y)\le X/m}W_{\mathcal W}(y)\,|G_m(\theta\bar y)|
\le\mathcal N(X)^{1/2}\Big(\sum_{m\in\mathcal G}\ \sum_{N(y)\le X/m}W_{\mathcal W}(y)\,|G_m(\theta\bar y)|^2\Big)^{1/2},\tag{3.3}$$
by Cauchy–Schwarz, since $\sum_{m}\sum_{N(y)\le X/m}W_{\mathcal W}(y)\le\mathcal N(X)$.

### 3.2 The sieve majorant  [PROVED]

Let $z\ge P_2$. For a set $\mathcal Q$ of split primes $\le z$ let $\rho_{\mathcal Q}(y)=1$ if $N(y)$ has no prime factor in $\mathcal Q$, else $0$,
and $V_{\mathcal Q}=\prod_{p\in\mathcal Q}(1-1/p)^2$ (the density of $\{y:\varpi\nmid y,\bar\varpi\nmid y\ \forall p\in\mathcal Q\}$). Let
$\boldsymbol{\mathcal Q}$ be the random set that contains every $p\in\mathcal W$ and each other split prime $p\le z$ independently
with probability $\frac12$. Since $r(N(y))\ge4\cdot2^{\#\{p\text{ split}:\,p\mid N(y)\}}$,
$$W_{\mathcal W}(y)\ \le\ \tfrac14\,1[\text{no prime of }\mathcal W\text{ divides }N(y)]\cdot2^{-\#\{p\le z\text{ split},\,p\notin\mathcal W,\,p\mid N(y)\}}=\tfrac14\,\mathbb E\,\rho_{\boldsymbol{\mathcal Q}}(y).\tag{3.4}$$
So for every nonnegative function $f$: $\sum_yW_{\mathcal W}(y)f(y)\le\frac14\mathbb E\sum_y\rho_{\boldsymbol{\mathcal Q}}(y)f(y)$. Also
$$\mathbb E\,V_{\boldsymbol{\mathcal Q}}=\prod_{p\in\mathcal W}\Big(1-\frac1p\Big)^2\prod_{\substack{p\le z\text{ split}\\p\notin\mathcal W}}\Big(1-\frac1p+\frac1{2p^2}\Big),\qquad
\Big(\sum_{m\in\mathcal G}\frac1m\Big)\mathbb E\,V_{\boldsymbol{\mathcal Q}}\le\prod_{p\le z\text{ split}}\Big(1-\frac1p+\frac1{2p^2}\Big)\le\frac{C_0}{\sqrt{\log z}}\tag{3.5}$$
(because $\sum_{m\in\mathcal G}1/m\le\prod_{\mathcal W}(1+1/p)$ and $(1-1/p)^2(1+1/p)\le1-1/p$; Mertens' theorem for the
progression $1 \bmod 4$).

### 3.3 Lemma R (exponential sums over sifted Gaussian integers)

**Lemma R.** For every $\varepsilon_1>0$ there are $Q_1,K_1\ge1$ and $\gamma_1>0$, and for every $0<\gamma\le\gamma_1$ a $Y_0$,
such that for all $Y\ge Y_0$, all $z\le Y^{2\gamma}$, all sets $\mathcal Q$ of split primes $\le z$, and all $\phi\in\mathbb C$:
$$\sum_{N(y)\le Y}\rho_{\mathcal Q}(y)\le(\pi+\varepsilon_1)V_{\mathcal Q}Y;\qquad
\Big|\sum_{N(y)\le Y}\rho_{\mathcal Q}(y)\,e(\langle\phi,y\rangle)\Big|\le\varepsilon_1V_{\mathcal Q}Y\quad\text{if }\phi\notin\mathfrak M(Q_1,K_1;Y).$$
Proof in §4. [COMPUTED, `rough_sums.log`: $Y=10^6$, $z=40$ and $Y=4\cdot10^6$, $z=100$, $\mathcal Q$ = all split primes $\le z$:
the ratio $|\sum\rho e|/\sum\rho$ is $\le5\cdot10^{-4}$ at $(1/2,0),(1/2,1/2),(1/3,0),(1/7,0),(\sqrt2,\sqrt3)$;
$0.2500$ at $(1/5,2/5)$, $0.0625$ at $(1/5,0)$, $0.0833$ at $(1/13,5/13)$, $0.0069$ at $(1/13,0)$, equal to the
main term $\prod_{\pi\mid q}(N\pi-1)^{-1}$ of §4.3; $0.181,0.0134,0.0023$ at $|\phi|\sqrt Y=\frac12,3,10$, the first
equal to $|J_1(\pi)|/(\pi/2)$.]

### 3.4 The exceptional $n$  [PROVED, given the cited bound]

**Lemma X.** There is an absolute $C_2$ such that for all windows and all $X\ge P_2^4$:
$$\#\{n\le X:n\in\mathcal N,\ n_1(n)\notin\mathcal G\}\ \le\ C_2\big(e^{-\kappa/4}+P_1^{-1}\big)\,\mathcal N(X).$$
*Proof.* Halberstam–Richert's inequality (Hall–Tenenbaum, *Divisors*, Cambridge Tracts 90, 1988, Theorems 00 and 01)
[SOURCE-CLAIM, from memory; either form suffices]: if $f\ge0$ is multiplicative and $f(p^\nu)\le\lambda_1\lambda_2^\nu$ with
$\lambda_2<2$, then $\sum_{n\le x}f(n)\ll_{\lambda_1,\lambda_2}\frac x{\log x}\sum_{n\le x}\frac{f(n)}n\le\frac{x}{\log x}\prod_{p\le x}\sum_{\nu\ge0}f(p^\nu)p^{-\nu}$
$\asymp x\prod_{p\le x}(1-1/p)\sum_{\nu\ge0}f(p^\nu)p^{-\nu}$. Apply it to
$f_y(n)=1_{\mathcal N}(n)\,y^{\omega_{\mathcal W}(n)}$, $y\in\{\frac12,2\}$ ($\lambda_1=2,\lambda_2=1$): the Euler factor at a split prime
not in $\mathcal W$ is 1, at $p\in\mathcal W$ it is $1-(1-y)/p$, at an inert prime $(1+1/p)^{-1}$; hence
$\sum_{n\le X}f_y(n)\le C\mathcal N(X)\prod_{p\in\mathcal W}(1-(1-y)/p)$ with $C$ absolute. So
$\#\{\omega_{\mathcal W}(n)\le\kappa/4\}\le2^{\kappa/4}C\mathcal N(X)e^{-\kappa/2}\le C\mathcal N(X)e^{-0.32\kappa}$ and
$\#\{\omega_{\mathcal W}(n)\ge4\kappa\}\le2^{-4\kappa}C\mathcal N(X)e^{\kappa}\le C\mathcal N(X)e^{-1.7\kappa}$. Finally $p^2\mid n$ for some
$p\in\mathcal W$: then $n/p^2\in\mathcal N$, at most $\sum_{p\ge P_1}\mathcal N(X/p^2)\le C\mathcal N(X)/P_1$ norms ($X\ge P_2^4$). ∎

### 3.5 Assembly  [PROVED, given Lemma R]

Let $\varepsilon>0$. Choose, in this order: $\gamma\le\gamma_1$ and $\varepsilon_1$ with $C_0\varepsilon_1/\sqrt\gamma\le\varepsilon^2/8$
(possible: the proof of Lemma R gives $\varepsilon_1=C(e^{-1/(20\gamma)}+Q_1^{-1/2}+K_1^{-3/2})$, so take $\gamma$ small, then
$Q_1,K_1$ large); then a window with $P_1\ge8C_2/\varepsilon$ and $\kappa$ so large that $C_2e^{-\kappa/4}\le\varepsilon/8$ and
$4C_0/(\sqrt\gamma\,r_0)\le\varepsilon^2/8$; then
$$Q:=4N_0Q_1,\qquad K:=\sqrt{N_0}K_1,\qquad X\ge X_0:=\max\big(N_0Y_0,\ N_0^2,\ P_2^{1/\gamma},\ P_2^4\big).$$
Let $\theta\notin\mathfrak M(Q,K;X)$, $m\in\mathcal G$, $Y=X/m$, $z=X^\gamma\in[P_2,Y^{2\gamma}]$. For a frequency $b=x-x'\ne0$ of (3.2),
$\langle\theta\bar y,b\rangle=\langle\theta\bar b,y\rangle$ and $\theta\bar b\notin\mathfrak M(Q_1,K_1;Y)$: otherwise
$\theta=a/(q\bar b)+\beta/\bar b$ with $N(q\bar b)\le4N_0Q_1$ and $|\beta/\bar b|\le K_1\sqrt m/\sqrt X$. By (3.4), (3.2) and
Lemma R, for every realisation of $\boldsymbol{\mathcal Q}$,
$$\sum_{N(y)\le Y}\rho_{\boldsymbol{\mathcal Q}}(y)|G_m(\theta\bar y)|^2\le\Big(\frac{\pi+\varepsilon_1}{r(m)}+\varepsilon_1\Big)V_{\boldsymbol{\mathcal Q}}\,\frac Xm ,$$
so by (3.5), with $\log z=\gamma\log X$ and $\pi+\varepsilon_1\le4$, the bracket in (3.3) is at most
$\frac14\big(\frac4{r_0}+\varepsilon_1\big)\frac{C_0X}{\sqrt{\gamma\log X}}\le\frac{\varepsilon^2}{16}\frac X{\sqrt{\log X}}\le\frac{\varepsilon^2}4\mathcal N(X)$
(as $\mathcal N(X)\ge\frac12bX/\sqrt{\log X}$, $b>\frac12$), and (3.3) is $\le\frac\varepsilon2\mathcal N(X)$. The
$n$ with $n_1(n)\notin\mathcal G$ contribute at most their number, $\le\frac\varepsilon4\mathcal N(X)$ by Lemma X. ∎ (Theorem E,
modulo Lemma R.)

### 3.6 Direct numerical check of §§3.1-3.3  [COMPUTED: `window_check.py`, `window_check.log`]

$Y=3\cdot10^5$, $m=65,\ 1105,\ 32045$ ($r(m)=16,32,64$), all $y$ with $N(y)\le Y$ prime to $m$, weight $W(y)=1/r(N(y))$:
$A(\theta):=\sum_yW(y)|G_m(\theta\bar y)|^2/\sum_yW(y)$ and $B(\theta):=$ the mean of $|S_n(\theta)|/r(n)$ over the norms $n=mn_2$.

| $\theta$ | $A\cdot r(m)$ for $r(m)=16,32,64$ | $B$ | $\sqrt A$ |
|---|---|---|---|
| $(\sqrt2,\sqrt3)$ | 1.00, 1.00, 1.00 | 0.130, 0.093, 0.067 | 0.250, 0.177, 0.125 |
| $(\pi,e)$ | 1.00, 1.00, 1.00 | 0.129, 0.093, 0.068 | 0.250, 0.177, 0.125 |
| $((\sqrt5-1)/2,0)$ | 1.01, 1.01, 1.03 | 0.185, 0.131, 0.095 | 0.251, 0.178, 0.127 |
| $(1/101,0)$ | 1.00, 1.00, 1.01 | 0.185, 0.134, 0.100 | 0.250, 0.177, 0.125 |
| $(30/\sqrt X,0)$ | 1.00, 1.01, 1.01 | 0.184, 0.132, 0.095 | 0.250, 0.178, 0.125 |
| $(1/3,0)$ (major) | 4.16, 8.31, 16.6 | 0.452, 0.452, 0.452 | 0.510, 0.510, 0.510 |
| $(1/7,2/7)$ (major) | 2.06, 4.12, 8.24 | 0.316, 0.315, 0.315 | 0.359, 0.359, 0.359 |
| $(1/\sqrt X,0)$ (major) | 1.70, 3.24, 6.34 | 0.263, 0.258, 0.255 | 0.326, 0.318, 0.315 |

Off the major arcs the weighted mean of $|G_m(\theta\bar y)|^2$ equals its $L^2(\mathbb T)$ norm $1/r(m)$ to two digits (this is
Lemma R with the true weight instead of the sieve majorant), and $B\le\sqrt A$ as in (3.3): the fibre average drops by
$\sqrt2$ for each prime added to the window. On the major arcs nothing is gained by enlarging the window.

The dependence is effective: $\gamma\asymp1/\log(1/\varepsilon)$, $\kappa\asymp\log(1/\varepsilon)$, so
$\log\log P_2\asymp\log(1/\varepsilon)$ and $Q,K\le\exp(\exp(\varepsilon^{-C}))$.

## 4. Proof of Lemma R  [PROOF-DRAFT: standard sieve and type I estimates; constants not optimised]

Throughout $D=Y^{1/10}$, $s=\log D/\log z\ge1/(20\gamma)$, $L=\lfloor Y^{1/8}\rfloor$.

### 4.1 Sieve weights

*Fundamental lemma* (Iwaniec–Kowalski, *Analytic Number Theory*, Lemma 6.3; Friedlander–Iwaniec, *Opera de Cribro*,
Lemma 6.8) [SOURCE-CLAIM]: for $\kappa_0>0$ and $D>1$ there are $\lambda^\pm_d\in[-1,1]$, supported on squarefree $d<D$,
with $\lambda^\pm_1=1$ and $\sum_{d\mid n}\lambda^-_d\le1_{n=1}\le\sum_{d\mid n}\lambda^+_d$ for all $n\ge1$, such that for every
multiplicative $g$ with $0\le g(p)<1$ and $\prod_{w\le p<z}(1-g(p))^{-1}\le K_0(\log z/\log w)^{\kappa_0}$ ($2\le w<z$):
$\sum_{d\mid P(z)}\lambda^\pm_dg(d)=\big(1+O_{\kappa_0,K_0}(e^{-s})\big)\prod_{p<z}(1-g(p))$, $s=\log D/\log z$.

Use it with $n=\gcd(N(y),P_{\mathcal Q})$, $P_{\mathcal Q}=\prod_{p\in\mathcal Q}p$, and $g(p)=2/p-1/p^2$ for $p\in\mathcal Q$, $g(p)=0$
otherwise ($\kappa_0=2$, $K_0$ absolute, for every $\mathcal Q$). For squarefree $d\mid P_{\mathcal Q}$:
$$1_{d\mid N(y)}=\prod_{p\mid d}\big(1_{\varpi_p\mid y}+1_{\bar\varpi_p\mid y}-1_{p\mid y}\big)=\sum_{\alpha\in A(d)}\epsilon_\alpha1_{\alpha\mid y},\qquad
A(d)=\Big\{\prod_{p\mid d}\alpha_p:\alpha_p\in\{\varpi_p,\bar\varpi_p,p\}\Big\},\ \ \epsilon_\alpha=\pm1,$$
$d\le N(\alpha)\le d^2$, $\sum_{\alpha\in A(d)}\epsilon_\alpha/N(\alpha)=g(d)$, and $\alpha$ determines $d$. So with $c^\pm_\alpha:=\lambda^\pm_d\epsilon_\alpha$
($|c^\pm_\alpha|\le1$, $N(\alpha)<D^2$): $\theta^\pm(y):=\sum_{\alpha\mid y}c^\pm_\alpha$ satisfy $\theta^-\le\rho_{\mathcal Q}\le\theta^+$,
and $\sum_\alpha c^\pm_\alpha/N(\alpha)=(1+O(e^{-s}))V_{\mathcal Q}$. Counting lattice points of $\alpha O$ in a disc,
$\#\{y\in\alpha O:N(y)\le Y\}=\pi Y/N(\alpha)+O(\sqrt Y/|\alpha|)$, and $\sum_{N(\alpha)<D^2}1/|\alpha|\ll D$:
$$\sum_{N(y)\le Y}\theta^\pm(y)=\pi YV_{\mathcal Q}(1+O(e^{-s}))+O(D\sqrt Y),\qquad\sum_{N(y)\le Y}(\theta^+-\theta^-)(y)\ll e^{-s}V_{\mathcal Q}Y+D\sqrt Y.\tag{4.1}$$
Since $V_{\mathcal Q}\ge\prod_{p\le z,\,p\equiv1(4)}(1-1/p)^2\gg1/\log z$, the terms $D\sqrt Y$ are $\le e^{-s}V_{\mathcal Q}Y$ for $Y\ge Y_0$.
This gives the first claim of Lemma R, and
$$\sum_{N(y)\le Y}\rho_{\mathcal Q}(y)e(\langle\phi,y\rangle)=\sum_{N(\alpha)<D^2}c^+_\alpha\,T_\alpha(\phi)+O(e^{-s}V_{\mathcal Q}Y),\qquad
T_\alpha(\phi)=\sum_{N(y')\le Y/N(\alpha)}e(\langle\bar\alpha\phi,y'\rangle).\tag{4.2}$$

### 4.2 Large denominators: type I

*Dirichlet in $O$* (pigeonhole on $(L+1)^2$ points $q\phi \bmod O$, $q=u+iv$, $0\le u,v\le L$, in $L^2$ boxes): there are
coprime $a,q\in O$, $0<|q|\le\sqrt2L$, $\phi=a/q+\beta$, $|\beta|\le\sqrt2/(L|q|)$.

*Row sums:* $|T_\alpha(\phi)|\le3\rho\min\big(3\rho,\ 1/(\sqrt2\,\|\bar\alpha\phi\|)\big)$, $\rho=\sqrt{Y/N(\alpha)}\ge1$, $\|\psi\|:=\mathrm{dist}(\psi,O)$
(sum the geometric progressions along the rows or the columns of the disc, whichever coordinate of $\bar\alpha\phi$ is
farther from $\mathbb Z$).

*Spacing:* if $0<|\alpha-\alpha'|\le|q|/4$ then $\|(\bar\alpha-\bar\alpha')\phi\|\ge1/(2|q|)$: indeed $(\bar\alpha-\bar\alpha')a/q\in q^{-1}O\setminus O$
is at distance $\ge1/|q|$ from $O$, and $|\alpha-\alpha'||\beta|\le\frac{|q|}4\cdot\frac{\sqrt2}{L|q|}\le\frac1{2|q|}$ as $|q|\le\sqrt2L$.
So for $\alpha$ in a disc $\Delta$ of diameter $|q|/4$ the points $\bar\alpha\phi \bmod O$ are $1/(2|q|)$-separated; at most one
has $\|\cdot\|<1/(4|q|)$, at most $Cj$ lie at distance in $[j,j+1)/(4|q|)$, hence
$\sum_{\alpha\in\Delta}\min(3\rho,1/(\sqrt2\|\bar\alpha\phi\|))\le3\rho+C|q|^2$ (in two dimensions $\sum_jj\cdot|q|/j$ has no logarithm).
If $\Delta\subset\{|\alpha|\le|q|/4\}$ the term $3\rho$ is absent (compare with $\alpha'=0$).

Cover $\{A<|\alpha|\le2A\}$ by $C(A/|q|+1)^2$ such discs ($\rho\le\sqrt Y/A$):
$\sum_{A<|\alpha|\le2A}|T_\alpha|\ll Y/N(q)+\sqrt YA+\sqrt YN(q)/A+[A>|q|/8]\,Y/A^2$, and summing over dyadic $A\le D$:
$$\sum_{N(\alpha)<D^2}|T_\alpha(\phi)|\ \ll\ \frac{Y\log D}{N(q)}+\sqrt Y\,D+\sqrt Y\,N(q).\tag{4.3}$$
With $N(q)\le2Y^{1/4}$ and $D=Y^{1/10}$ this is $\ll Y\log Y/N(q)+Y^{3/4}$. **If $N(q)>(\log Y)^3$**, (4.2) and (4.3) give
$|\sum\rho_{\mathcal Q}e(\langle\phi,\cdot\rangle)|\ll Y/(\log Y)^2+e^{-s}V_{\mathcal Q}Y\le2Ce^{-s}V_{\mathcal Q}Y$ for $Y\ge Y_0(\gamma)$.

### 4.3 Small denominators: the fundamental lemma in residue classes

Let $N(q)\le(\log Y)^3$, $m:=N(q)\in\mathbb Z$ (so $q\mid m$ and $y\mapsto e(\langle a/q,y\rangle)$ has period $m$), and
$\mathcal Q'=\{p\in\mathcal Q:p\nmid m\}$. Let $\mathcal R\subset O/m$ be the classes $r$ with $\varpi\nmid r$ and $\bar\varpi\nmid r$ for every
$p\in\mathcal Q$, $p\mid m$. Then $\rho_{\mathcal Q}(y)=1_{\mathcal R}(y \bmod m)\rho_{\mathcal Q'}(y)$, $V_{\mathcal Q}=V_{\mathcal Q'}|\mathcal R|/m^2$, and
$$\sum_{N(y)\le Y}\rho_{\mathcal Q}(y)e(\langle\phi,y\rangle)=\sum_{r\in\mathcal R}e(\langle a/q,r\rangle)\sum_{\substack{N(y)\le Y\\y\equiv r\,(m)}}\rho_{\mathcal Q'}(y)e(\langle\beta,y\rangle).$$
Apply §4.1 to $\mathcal Q'$: every $\alpha$ is prime to $m$, so $\{y\equiv r\ (m),\ \alpha\mid y\}$ is a coset of the lattice $\alpha mO$
(covolume $N(\alpha)m^2$, cell diameter $\sqrt2|\alpha|m\le\sqrt Y$). For a coset $\Lambda$ of a lattice of covolume $v$ and cell
diameter $\ell$, comparing each cell with the integral,
$\big|\sum_{y\in\Lambda,N(y)\le Y}e(\langle\beta,y\rangle)-v^{-1}J(\beta,Y)\big|\le v^{-1}(4\pi\sqrt Y\ell+2\pi^2Y\ell|\beta|)$, where
$J(\beta,Y)=\int_{|u|^2\le Y}e(\langle\beta,u\rangle)du=Y\,J_1(2\pi t)/t$, $t=|\beta|\sqrt Y$; $|J|\le\min(\pi Y,\ Yt^{-3/2})$. Therefore
$$\sum_{\substack{N(y)\le Y\\y\equiv r\,(m)}}\theta^+_{\mathcal Q'}(y)e(\langle\beta,y\rangle)=\frac{J(\beta,Y)}{m^2}V_{\mathcal Q'}\big(1+O(e^{-s})\big)+O\Big(\frac{D(\sqrt Y+Y|\beta|)}{m}\Big),$$
**the main term being independent of $r$**; the error from $\theta^+-\rho$ summed over $r\in\mathcal R$ is
$\ll e^{-s}V_{\mathcal Q'}Y|\mathcal R|/m^2+mD\sqrt Y=e^{-s}V_{\mathcal Q}Y+mD\sqrt Y$ (as in (4.1), in classes). With $|\beta|\le2Y^{-1/8}$,
$m\le(\log Y)^3$: all $O$-terms together are $\ll e^{-s}V_{\mathcal Q}Y+Y^{0.98}$. Hence
$$\sum_{N(y)\le Y}\rho_{\mathcal Q}(y)e(\langle\phi,y\rangle)=V_{\mathcal Q}\,J(\beta,Y)\,\frac{c_{\mathcal R}(a/q)}{|\mathcal R|}+O(e^{-s}V_{\mathcal Q}Y),\qquad c_{\mathcal R}(a/q):=\sum_{r\in\mathcal R}e(\langle a/q,r\rangle).\tag{4.4}$$
*The Ramanujan-type sum.* The character $\psi(r)=e(\langle a/q,r\rangle)$ of $O/m$ is trivial on an ideal $\mathfrak d\supset mO$ iff
$\bar q\mid\mathfrak d$ (the dual of $O$ under $\mathrm{Re}(\theta\bar z)$ is $O$, and $\gcd(a,q)=1$). By inclusion–exclusion over the
squarefree ideals $\mathfrak d\mid\mathfrak P:=\prod_{p\in\mathcal Q,p\mid m}\varpi_p\bar\varpi_p$:
$c_{\mathcal R}(a/q)=\sum_{\mathfrak d\mid\mathfrak P,\ \bar q\mid\mathfrak d}\mu(\mathfrak d)\,m^2/N\mathfrak d$, which is $0$ unless $q$ is a squarefree product
of primes above $\mathcal Q$, and then $|c_{\mathcal R}(a/q)|/|\mathcal R|=\prod_{\pi\mid q}(N\pi-1)^{-1}\le N(q)^{-1/2}$ (as $N\pi\ge5$). For $q$ a unit
the ratio is 1. [COMPUTED: this formula is what `rough_sums.log` reproduces.]

*Conclusion.* If $\phi\notin\mathfrak M(Q_1,K_1;Y)$, its Dirichlet approximation has $N(q)>Q_1$ or $|\beta|>K_1/\sqrt Y$. By §4.2 and
(4.4): $|\sum\rho_{\mathcal Q}e(\langle\phi,\cdot\rangle)|\le V_{\mathcal Q}Y\big(\pi Q_1^{-1/2}+K_1^{-3/2}+Ce^{-1/(20\gamma)}\big)$ for $Y\ge Y_0(\gamma)$. ∎

*Remarks.* (1) Nothing here is deeper than Vinogradov's type I sums and the fundamental lemma; no type II sums are
needed because the sifting level is $Y^{2\gamma}$ with $\gamma$ small, not $Y^{1/2}$. This is exactly the freedom gained by
majorising $1/r$ instead of estimating it. (2) Steps I would ask a reviewer to redo: the bookkeeping of the three
error terms in §4.3 (class sums of $\theta^+-\theta^-$), and the row-sum bound of §4.2 near the boundary of the disc.

---

## 5. Major arcs: the adelic fibre measure and Proposition F

### 5.1 Definitions

$G=\mathbb C\times\hat O$, $\hat O=\prod_pO_p$, with Haar measure $m=\mathrm{Leb}\times\mathrm{Haar}$ (Haar of mass 1). Norm map
$\mathbf N:G\to\mathbb R_{\ge0}\times\hat{\mathbb Z}$, $\mathbf N(w,x)=(|w|^2,(N(x_p))_p)$; $\nu=\prod_p\nu_p$ as in phase 5 ($\nu_p$ = normalised
Haar measure of $\mathbb Z_p$ on $N(O_p)$). $O_p^1$ = units of norm 1. For $\nu_p\in N(O_p)\setminus0$ the fibre $N^{-1}(\nu_p)\subset O_p$ is a
finite union of $O_p^1$-orbits: one orbit for $p$ inert or ramified, $v_p(\nu_p)+1$ orbits for $p$ split (the valuation
patterns $(a,e-a)$; $O_p^1=\{(t,t^{-1})\}$ acts transitively on each). **Fibre measure:** $\sigma_{p,\nu_p}$ := the average over
these orbits of the invariant probability measure of each; $\sigma_{\infty,t}$ := the uniform measure on $|w|=\sqrt t$;
$\sigma_{t,\nu}:=\sigma_{\infty,t}\times\prod_p\sigma_{p,\nu_p}$ (defined for $\nu$-almost all $\nu$: all $\nu_p\ne0$). Its support is the whole
fibre $\mathbf N^{-1}(t,\nu)$. For bounded continuous $H$ on $G$:
$$\Psi_H(t,\nu):=\int_GH\,d\sigma_{t,\nu}\qquad(\text{"fibre average"};\ |\Psi_H-\Psi_{H'}|\le\|H-H'\|_\infty).$$
If $H$ is $M$-periodic (a function on $\mathbb C\times O/M$), $\Psi_H(t,\nu)$ depends on $t$ and $(\nu_p)_{p\mid M}$ only; it is
continuous in $t$ and locally constant in $\nu$ on the open set $\{\nu_p\ne0\ \forall p\mid M\}$ (if $\nu'_p/\nu_p\in N(1+p^{k}O_p)$, an
open subgroup, then $N^{-1}(\nu'_p)=w_pN^{-1}(\nu_p)$ with $w_p\equiv1 \bmod p^k$, orbit by orbit). An integer $n\ge1$ has the *type*
$(n/R^2,n)\in\mathbb R\times\hat{\mathbb Z}$.

### 5.2 Proposition F (norm fibres at a fixed level)  [PROOF-DRAFT; uses Hecke's theorem and Halberstam–Richert]

**Proposition F.** Let $M\ge1$, $H:\mathbb C\times O/M\to\mathbb R$ continuous with compact support, $\varepsilon>0$. As
$X=4R^2\to\infty$, all norms $n\le X$ outside a set of size $o_{M,H,\varepsilon}(\mathcal N(X))$ satisfy
$$\Big|\frac1{r(n)}\sum_{d\in\Phi_n}H\big(d/R,\ d \bmod M\big)-\Psi_H\big(n/R^2,n\big)\Big|\le\varepsilon .$$
*Proof.* Write $n=n_Mn'$, $n_M=\prod_{p\mid M}p^{v_p(n)}$. Fix representatives $\zeta$ of the elements of norm $n_M$ modulo units
($\zeta=\prod_{p\mid M}\zeta_p$, one "pattern" at each split $p\mid M$). Every $z\in\Phi_n$ is $\zeta z'$ with a unique pattern
$\zeta$ and a unique $z'\in\Phi_{n'}$; so the uniform law on $\Phi_n$ is (uniform pattern) $\times$ (uniform $z'$). Let
$n'=\prod_iq_i^{e_i}\cdot$(inert and ramified part), $q_i=\varpi_i\bar\varpi_i\nmid M$. Then
$z'=\epsilon\,z'_0\prod_iu_i^{b_i}$, $u_i=\varpi_i/\bar\varpi_i$, $0\le b_i\le e_i$, $\epsilon\in O^\times$, bijectively. Let
$U_M=\{w/\bar w:w\in(O/M)^\times\}$, $U_M^+=U_MO^\times$, $\Gamma=S^1\times U_M^+$, and $\kappa(u)=(u,u \bmod M)\in\Gamma$ for
$u\in K^\times$ with $|u|=1$ prime to $M$. The law of $\kappa(z'/z'_0)$ is $\lambda=\lambda_{O^\times}*\prod_i\lambda_i$, $\lambda_i$ uniform on
$\{\kappa(u_i)^b:0\le b\le e_i\}$ (as a multiset). Characters of $\Gamma$: $\xi=(k,\chi)$, $\xi(e^{i\varphi},u)=e^{ik\varphi}\chi(u)$.
$\hat\lambda_{O^\times}(\xi)=1$ if $\xi\circ\kappa$ is trivial on $O^\times$, else $0$. For such $\xi$,
$\psi_\xi((\alpha)):=\xi(\kappa(\alpha/\bar\alpha))=(\alpha/|\alpha|)^{2k}\chi(\alpha/\bar\alpha)$ is well defined on principal ideals prime to $M$
(a unit changes $\alpha/\bar\alpha$ by $\epsilon^2$): a Grössencharacter mod $M$. It is trivial only if $\xi$ is: $\alpha=1+M+Mi$ forces
$k=0$ ($\alpha/\bar\alpha$ is not a root of unity), then $\chi$ is trivial on $U_M$ and on $O^\times$. Hecke (Math. Z. 6 (1920) 11–51;
Iwaniec–Kowalski, Thm 5.13 for Hecke $L$-functions) [SOURCE-CLAIM]: for nontrivial $\psi$,
$\sum_{N\mathfrak p\le x}\psi(\mathfrak p)=o(x/\log x)$. As $\psi_\xi(\bar{\mathfrak p})=\overline{\psi_\xi(\mathfrak p)}$, the set
$\mathcal P_\xi=\{p$ split, $p\nmid M:\ \mathrm{Re}\,\psi_\xi(\varpi_p)\le\frac12\}$ has lower relative density $\ge\frac13$ among split primes
(the mean of $\mathrm{Re}\,\psi_\xi$ is $o(1)$, and it is $>\frac12$ off $\mathcal P_\xi$, $\ge-1$ on it), so
$\sum_{p\in\mathcal P_\xi,\,p\le x}1/p\ge\frac17\log\log x-C_\xi$. For $p\in\mathcal P_\xi$ with $p\,\|\,n$: $|\hat\lambda_i(\xi)|=|1+\psi_\xi(\varpi)|/2\le\sqrt3/2$.

Let $\Xi$ = the nontrivial, unit-trivial $\xi$ with $|k|\le k_0$ (finite), and call $n$ *typical* if for each $\xi\in\Xi$ at
least $k_1$ primes of $\mathcal P_\xi$ divide $n$ exactly. Then $|\hat\lambda(\xi)|\le(\sqrt3/2)^{k_1}$ on $\Xi$. The non-typical
$n\le X$ number $o(\mathcal N(X))$: apply the inequality of Lemma X to $f(n)=1_{\mathcal N}(n)2^{-\#\{p\in\mathcal P_\xi:\,p\|n\}}$ (Euler
factor $1-\frac1{2p}+O(p^{-2})$ at $p\in\mathcal P_\xi$): $\sum_{n\le X}f(n)\ll\mathcal N(X)(\log X)^{-1/14}$, so fewer than $k_1$ such
primes occurs for $\ll2^{k_1}\mathcal N(X)(\log X)^{-1/14}$ norms.

Now let $h$ be a function on $S^1\times O/M$, a trigonometric polynomial of degree $\le k_0$ in the angle, and $n$
typical. For each pattern $\zeta$, $\gamma\mapsto h(\zeta z'_0\gamma)$ is a function on $\Gamma$ with spectrum in $\{|k|\le k_0\}$, so
$|\mathbb E_{z'}h(\zeta z')-\int_\Gamma h(\zeta z'_0\gamma)d\gamma|\le\|h\|_\infty\,|\Xi|\,(\sqrt3/2)^{k_1}$. Finally
$U_M^+=\prod_{p\mid M}(O_p^1 \bmod p^{k_p})$ (phase 5, proof of Theorem LG(a): Hilbert 90 at unramified $p$, and $-i=\bar\pi/\pi$ at
$p=2$), and the $p$-component of $\zeta z'_0$ lies in the orbit of $N^{-1}(n)\subset O_p$ with the pattern of $\zeta_p$; hence the
average over patterns of the Haar measures of the cosets $\zeta z'_0U_M^+$ is the image of $\prod_{p\mid M}\sigma_{p,n}$ in $O/M$, and
$\mathbb E_\zeta\int_\Gamma h(\zeta z'_0\gamma)d\gamma=\int h\,d(\text{uniform angle}\times\prod_{p\mid M}\sigma_{p,n})$. Apply this to
$h_t(\varphi,c)=$ the Fejér mean of degree $k_0$ of $\varphi\mapsto H(\sqrt te^{i\varphi},c)$, $t=n/R^2$: by uniform continuity of $H$,
$\|h_t-H(\sqrt te^{i\cdot},\cdot)\|_\infty\le\varepsilon/3$ for all $t$ once $k_0=k_0(H,\varepsilon)$; then choose $k_1$. ∎

**Lemma T (types of norms).** [PROVED from phase 5, Theorem LG(c)] Let $M\ge1$ and $V\subset[0,4]\times\prod_{p\mid M}\mathbb Z_p$ open.
Then $\liminf_{R\to\infty}\#\{n\le4R^2:n\in\mathcal N,\ (n/R^2,n)\in V\}/\mathcal N(4R^2)\ge\frac14(\mathrm{Leb}\times\nu_M)(V)$.
*Proof.* $V$ contains finite disjoint unions of sets $(t_1,t_2)\times(c+M'\hat{\mathbb Z}_M)$ of almost full measure; by LG(c)
$\#\{n\le x:n\in\mathcal N,n\equiv c\ (M')\}\sim\nu_M(c+M'\hat{\mathbb Z}_M)\mathcal N(x)$, and $\mathcal N(tR^2)\sim\frac t4\mathcal N(4R^2)$. ∎

## 6. Proposition N: the norm Kneser inequality for measurable functions on $G$  [PROOF-DRAFT; rests on phase 5, Theorem NK$_\infty$]

For $F\in L^2(G)$ put $(F\star\tilde F)(d)=\int_GF(u)F(u-d)\,dm(u)$; it is uniformly continuous and
$\|F\star\tilde F-F'\star\tilde F'\|_\infty\le\|F-F'\|_2(\|F\|_2+\|F'\|_2)$.

**Proposition N.** Let $F:G\to[0,1]$ be measurable with $m(F>0)<\infty$ and $H=F\star\tilde F$. Then
$$(\mathrm{Leb}\times\nu)\{(t,\nu):\Psi_H(t,\nu)>0\}\ \ge\ \frac4\pi\,m(F>0)\ \ge\ \frac4\pi\int F\,dm .$$
*Proof.* ($\Psi_H$ is measurable: a uniform limit of $\Psi_{H'}$ with $H'$ of finite level.) Let $\tau>0$, $A=\{F\ge\tau\}$,
$M_k=k!$, $U_k(x)=B(w,2^{-k})\times(a+M_k\hat O)$ for $x=(w,a)$. *Density points.* If $U_k(x)\cap U_j(y)\ne\emptyset$, $j\ge k$, then
$U_j(y)\subset B(w,3\cdot2^{-k})\times(a+M_k\hat O)$, of measure $9m(U_k)$; so Vitali's covering lemma, the weak (1,1)
maximal inequality and Lebesgue's differentiation theorem hold for this family (the standard proof; doubling between
consecutive scales is not needed). Let $A^*$ be the set of $x\in A$ with $m(A\cap U_k(x))/m(U_k)\to1$; $m(A\setminus A^*)=0$. For
$x,x'\in A^*$ and $d=x-x'$: $U_k(x')+d=U_k(x)$, hence $m(A\cap(A+d))\ge m(U_k)(1-o(1))>0$ and $H(d)\ge\tau^2m(A\cap(A+d))>0$.
*Compact exhaustion.* Take $K\subset A^*$ compact, $m(K)\ge m(A)-\tau$, and $K_j=K+(\{0\}\times M_j\hat O)$: compact, of level
$M_j$, decreasing to $K$. Then $K_j-K_j\downarrow K-K$ and, these being compact and $\mathbf N$ continuous,
$\mathbf N(K_j-K_j)\downarrow\mathbf N(K-K)$. By Theorem NK$_\infty$ (phase 5, §4; for $p\nmid M_j$ the $p$-component of $K_j-K_j$ is $O_p$,
whose image is the support of $\nu_p$): $(\mathrm{Leb}\times\nu)(\mathbf N(K_j-K_j))\ge\frac4\pi m(K_j)\ge\frac4\pi m(K)$. So
$(\mathrm{Leb}\times\nu)(\mathbf N(K-K))\ge\frac4\pi(m(A)-\tau)$. *Fibre averages.* For $(t,\nu)\in\mathbf N(K-K)$ with all $\nu_p\ne0$ there is
$d\in\mathbf N^{-1}(t,\nu)$ with $H(d)>0$; $H\ge0$ is continuous and $\sigma_{t,\nu}$ charges every neighbourhood of every point of the
fibre; so $\Psi_H(t,\nu)>0$. Let $\tau\to0$. ∎

## 7. Proof of the Main Theorem  [PROOF-DRAFT, given Theorem E, Propositions F, N, Lemma T]

Suppose the theorem fails: there are $\delta,\tau_0>0$, $R_j\to\infty$ and $S_j\subset O\cap B(0,R_j)$ (translate the centre to
a lattice point, enlarge $R_j$ by 1) with $|S_j|\ge\delta\pi R_j^2(1-o(1))$ and
$D(S_j)\le(1-\tau_0)\,c\,|S_j|/\sqrt{\log|S_j|}$.

**Step 0: a limit object.** $\lambda_j:=R_j^{-2}\sum_{z\in S_j}\delta_{(z/R_j,\,z)}$ are measures on the compact set $\bar B_1\times\hat O\subset G$
with $\lambda_j(I\times(a+M\hat O))\le m(I\times(a+M\hat O))+o(1)$ for every square $I$ and class $a$ mod $M$. Pass to a weak-$*$
convergent subsequence: $\lambda_j\to\lambda\le m$, so $\lambda=F\,dm$ with $0\le F\le1$, $F=0$ outside $\bar B_1\times\hat O$, and
$\int F\,dm=\lim|S_j|/R_j^2=:\pi\delta_\infty\ge\pi\delta$. Put $H=F\star\tilde F$.

**Step 1: Bohr-box smoothing.** $\eta_k=2^{-k}$, $M_k=k!$, $B_k=[-\eta_k/2,\eta_k/2]^2\times M_k\hat O$,
$F_k(x)=\lambda(x-B_k)/m(B_k)$ $(=F\star$ the normalised indicator of $B_k$), $H_k=F_k\star\tilde F_k$. $F_k$ is $[0,1]$-valued,
$M_k$-periodic, continuous in $w$ (as $\lambda\le m$); $F_k\to F$ in $L^2(m)$ (approximate identity), so
$\|H_k-H\|_\infty\to0$. On the integer side let $\mu_{j,k}$ be the uniform probability measure on
$\{M_kt:t\in O,\ |\mathrm{Re}\,t|,|\mathrm{Im}\,t|\le\eta_kR_j/(2M_k)\}$ and $F_{j,k}=1_{S_j}*\mu_{j,k}$. For fixed $k$, as $j\to\infty$:
$$\sup_{z\in O}\big|F_{j,k}(z)-F_k(z/R_j,z)\big|\to0,\qquad\sup_{d\in O}\big|R_j^{-2}(F_{j,k}*\tilde F_{j,k})(d)-H_k(d/R_j,d)\big|\to0.\tag{7.1}$$
(First: $F_{j,k}(z)=(1+o(1))\lambda_j(x-B_k)/m(B_k)$, $x=(z/R_j,z)$; weak convergence, $\lambda(\partial(x-B_k))=0$, finitely many
classes, and equicontinuity in $w$ from $\lambda_j(\text{box})\le m(\text{box})+o(1)$. Second: a Riemann sum over each class mod
$M_k$ of a uniformly continuous function of $u/R_j$.)

**Step 2: parameters.** Let $c'=\tau_0\delta/8$. By Proposition N, $(\mathrm{Leb}\times\nu)\{\Psi_H>0\}\ge4\delta_\infty$; choose $c_0>0$ with
$(\mathrm{Leb}\times\nu)(V)\ge4\delta_\infty-c'$, $V:=\{\Psi_H>3c_0\}$. **Here $c_0$ depends on the limit $F$, not on any finite
level: this is what breaks the circularity of §0.3(c).** Let $\varepsilon=\min(c_0/8,\ c_0c'/16)$ and let $Q,K,X_0$ be given
by Theorem E. Fix $k$ with (i) $\|H_k-H\|_\infty\le c_0$, (ii) $k\ge Q$, so that $N(q)\mid M_k$ whenever $N(q)\le Q$,
(iii) $\pi K\eta_k\le\varepsilon/2$. Write $M=M_k$, $\mu=\mu_{j,k}$, $R=R_j$, $X=4R^2$.
For $\theta=a/q+\beta\in\mathfrak M(Q,K;X)$ and $Mt\in\mathrm{supp}\,\mu$: $\langle a/q,Mt\rangle=\mathrm{Re}(a\bar t\,M/q)\in\mathbb Z$ and
$|\langle\beta,Mt\rangle|\le\frac K{2R}\cdot\frac{\eta_kR}{\sqrt2}$; so $|1-\hat\mu(\theta)|\le\pi K\eta_k\le\varepsilon/2$ and
$0\le1-|\hat\mu(\theta)|^2\le\varepsilon$ on $\mathfrak M(Q,K;X)$.

**Step 3: most norms of the right type are distances.** By (1.2), (1.3), for $j$ large: $T_n\ge\mathrm{main}_n-\varepsilon|S_j|r(n)-e_n$
with $\sum_{n\le X}e_n/r(n)\le\varepsilon|S_j|\mathcal N(X)$. So $e_n\le c_0R^2r(n)$ except for at most
$\varepsilon\pi\mathcal N(X)/c_0\le\frac{c'}4\mathcal N(X)$ norms; and $\varepsilon|S_j|r(n)\le\frac{c_0}2R^2r(n)$. By (7.1) and
Proposition F (for $H_k$, accuracy $c_0/8$), all but $o(\mathcal N(X))$ norms $n\le X$ have
$$\mathrm{main}_n=\sum_{d\in\Phi_n}(F_{j,k}*\tilde F_{j,k})(d)\ \ge\ R^2r(n)\big(\Psi_{H_k}(n/R^2,n)-c_0/4\big).$$
If the type of $n$ lies in $V_k:=\{\Psi_{H_k}>2c_0\}\supset V$ (by (i)), then for such $n$:
$T_n\ge R^2r(n)(2c_0-\frac{c_0}4-\frac{c_0}2-c_0)>0$. $V_k$ depends only on $t$ and the $M$-components, and
$V_k\cap\{\nu_p\ne0\ \forall p\mid M\}$ is open (§5.1); by Lemma T at least $(\delta_\infty-\frac{c'}4-o(1))\mathcal N(X)$ norms $n\le X$ have
type in $V_k$. Hence, for $j$ large,
$$D(S_j)\ \ge\ (\delta_\infty-c')\,\mathcal N(4R_j^2)=(1+o(1))\Big(1-\frac{c'}{\delta_\infty}\Big)\frac{4b}\pi\cdot\frac{\pi\delta_\infty R_j^2}{\sqrt{\log R_j^2}}
\ \ge\ \Big(1-\frac{\tau_0}4\Big)\,c\,\frac{|S_j|}{\sqrt{\log|S_j|}},$$
a contradiction. ∎

## 8. Status, caveats, and what is open

**What is claimed.** Main Theorem [PROOF-DRAFT]: the proof above is complete in the sense that no step is left as
"to be done"; it has not been reviewed, it was written in one sitting, and it is a strong claim (the sharp-constant
distinct-distance theorem for dense subsets of $\mathbb Z[i]$), so it should be treated as unverified until a reviewer has
redone §§3-7. External inputs, all classical [SOURCE-CLAIM, quoted from memory, to be checked against the books]:
the fundamental lemma of sieve theory (Iwaniec–Kowalski Lemma 6.3); Halberstam–Richert's bound (Hall–Tenenbaum,
Thm 01); Hecke's prime ideal theorem for Grössencharacters; Mertens in progressions; Vitali/Lebesgue for the family
$U_k$. Internal inputs [PROVED in phase 5, unreviewed]: Theorem NK$_\infty$ and Theorem LG(c).

**Where I would look for an error first.** (1) §4.3, the error terms of the fundamental lemma in residue classes.
(2) §5.2, the identification of the limiting law with $\prod\sigma_{p,n}$ at $p=2$ and for $p\mid M$, $p\mid n$ (the argument
is exact in the patterns, for every valuation, so no truncation is needed; the point to check is
$U_M^+=\prod_p(O_p^1 \bmod p^{k_p})$ at $p=2$, taken from phase 5). (3) §7 Step 0-1, the interchange of the limits $j\to\infty$ and $k\to\infty$: $k$ is fixed before
$j\to\infty$, and $c_0$ before $k$; I believe the order is right. (4) Theorem NK$_\infty$ itself is used for compact sets
of finite level with arbitrary compact fibres in $\mathbb C$ (phase 5 states it for measurable fibres).

**Self-audit (same sitting).** After writing §§3-7 I went through every displayed inequality a second time (the
constants in §3.5 and §7 Step 3, the three error terms of §4.3, the Ramanujan-type sum, the Hecke character $\psi_\xi$,
the order of the limits) and re-read the proofs of Lemma L, Theorem NK and NK$_\infty$ in phase 5; I found and fixed
only slips of constants. This is not a substitute for an independent reviewer.

**No rate, and why.** Theorem E and Proposition F are effective. The compactness step is not, and it replaces a
genuinely missing quantitative statement:

> **Robust norm Kneser inequality (RNK) [with an effective constant: CONJECTURE].** For $\tau,\delta>0$ there is $c(\tau,\delta)>0$ such that for every
> $M$ and every $F:\bar B_1\times O/M\to[0,1]$ with $\int F\ge\pi\delta$: $(\mathrm{Leb}\times\nu_M)\{\Psi_{F\star\tilde F}\ge c(\tau,\delta)\}\ge4(\delta-\tau)$.

RNK is **true with an ineffective constant** [PROOF-DRAFT, sketch]: if it failed for $(\tau,\delta)$, take $F_j$ with
$(\mathrm{Leb}\times\nu)\{\Psi_{H_j}\ge1/j\}<4(\delta-\tau)$, $H_j=F_j\star\tilde F_j$, and a weak-$*$ limit $F$; write $F_j=F+G_j$. The cross
terms $F\star\tilde G_j$ tend to 0 uniformly; $\Psi_{G_j\star\tilde G_j}=\int|\hat G_j(\chi)|^2\Psi_\chi\,d\chi$ over the characters
$\chi=(\xi,a/q)$ of $G$, and $\|\Psi_\chi\|_{L^1(\text{types})}=\lim\mathcal N(X)^{-1}\sum_n|S_n(a/q+\xi/R)|/r(n)\le\varepsilon$ for $N(q)>Q$ or
$|\xi|>K/2$ (Proposition F, Lemma T and Theorem E), while $\hat G_j\to0$ pointwise on the remaining set of finite
measure. So $\Psi_{H_j}\to\Psi_H$ in $L^1$, and Fatou with Proposition N gives $\liminf(\ldots)\ge4\delta$: contradiction. What is
open is an **effective** $c(\tau,\delta)$.

With an effective RNK, §7 becomes a direct argument (no limit object) with a rate $\varepsilon\mapsto(Q,K)\mapsto X_0$ of
double-exponential type from Theorem E. The ideal example ($\Psi=\delta/\tau(N\mathfrak a)$ on the minimal type) shows that
$c$ must depend on $\delta$. Even with RNK the convergence is at best like $(\log R)^{-0.146}$ (§2.2(iv)), so the
theorem says nothing about any computable range; phase 3's tables (random half: ratio 1.935 against the limit $2$;
Bohr set of density $\frac14$: 3.59 against $4$; ideals: 1.000) are consistent with it but do not test it.

**A by-product: weak stability** [PROOF-DRAFT for the inequality; the equality case is CONDITIONAL]. The proof gives,
for every sequence $S_j$ of density $\ge\delta$ with limit object $F$:
$\liminf D(S_j)/\mathcal N(4R_j^2)\ge\frac14(\mathrm{Leb}\times\nu)\{\Psi_{F\star\tilde F}>0\}\ge\frac1\pi m(F>0)\ge\frac1\pi\int F$. So if the $S_j$ are
asymptotically extremal ($D(S_j)\sim c|S_j|/\sqrt{\log|S_j|}$), then $F=1_A$ is an indicator and $A$ is an equality case
of the measurable NK$_\infty$. If the equality cases are (disc) $\times$ (coset of an ideal of $\hat O$), as Theorem NK= of
phase 5 [PROOF-DRAFT, finite level, without the archimedean factor] suggests, this says: **a dense subset of
$\mathbb Z[i]$ with asymptotically the fewest distances is, up to $o(|S|)$ points in the weak sense, an ideal coset
intersected with a disc.** The equality case of NK$_\infty$ for measurable sets is not proved.

**Coordinator's step 2, answered.** The second moment over $n$ is not provable with bounded $Q$ in either weighting
(§2.1.3), and it is not needed. What is true and proved: Theorem E with $Q,K$ depending on $\varepsilon$ only. The
intermediate range $Q<q\le(\log X)^{0.9}$ needs no Kloosterman or Salié sums and no equidistribution of $\Phi_n$ mod $q$
for growing $q$ (which I do not know how to prove: Theorem LG has rate $(\log X)^{-1/(2u_q)}$): the window trick
converts the question into equidistribution of $\theta\bar y$ over *all* $y$ with a sieve weight.

**Relation to phase 5.** ML1 (restriction for the fibre weight) is not needed. ML2 is Theorem E (one frequency at a
time, uniformly; the Fourier argument never needs several frequencies jointly). The arithmetic regularity lemma is
replaced by one convolution with a Bohr box and a weak-$*$ limit.

**Other rings.** $\mathbb Z[\omega]$: the same proof with split primes $p\equiv1 \bmod 3$, six units, the dual lattice
$\frac{2}{\sqrt3}iO$ in place of $O$ in §4.3, $c=0.7045$; Theorems NK$_\infty$, LG are already proved there. I expect no change
but did not redo §4 line by line. [PROOF-DRAFT, weaker] Other class-number-one fields: likewise. Class number $>1$ and
CM fields of higher degree (the campaign's Target 4 needs only $\theta>0.46$ there): Theorem E's proof uses unique
factorisation only through $\Phi_n=\Phi_{n_1}\Phi_{n_2}$ and should survive with ideals and unit groups, but §5 and Theorem LG
need the changes listed in phase 5, §8. Not attempted.

**Hypothesis $\delta$ fixed.** Essential: for $\delta\to0$ like a power of $1/|S|$ the statement is false (subfield sets,
phase 3). The proof gives no information on how fast $\delta$ may tend to 0.

**Literature** [SOURCE-CLAIM, from memory; searched briefly today (WebSearch, alphaXiv), nothing closer found].
Angular equidistribution of $\Phi_n$ for almost all $n$: I. Kátai, I. Környei, *On the distribution of lattice points on
circles*, Ann. Univ. Sci. Budapest. Eötvös Sect. Math. 19 (1976) 87–91; P. Erdős, R. R. Hall, *On the angular
distribution of Gaussian integers with fixed norm*, Discrete Math. 200 (1999) 87–94 (discrepancy
$\le(\log n)^{-\kappa}$ for almost all $n$, $\kappa=\frac12\log\frac\pi2$); L. Fainsilber, P. Kurlberg, B. Wennberg, *Lattice points on
circles and discrete velocity models for the Boltzmann equation*, SIAM J. Math. Anal. 37 (2006) (arXiv:math/0508201);
P. Kurlberg, I. Wigman, *On probability measures arising from lattice points on circles*, Math. Ann. 367 (2017).
These concern the angle only (the major arc at $q=1$). I did not find Theorem E (equidistribution of almost all
$\Phi_n$ against an arbitrary minor-arc additive character) or the Main Theorem; no novelty is claimed without a
proper search (to check: work on Fourier coefficients of arithmetic measures on circles, Bourgain–Rudnick; Daboussi–
Delange type theorems over $\mathbb Z[i]$).

## 9. Files (`../code/D/p6/`)

- `fibre_sums.py X` — $S_n(\theta)$ for all $n\le X$ at 23 frequencies; prints $E_1$, $E_2=\mathcal N^{-1}\sum|S_n|^2/r^2$, the
  unweighted ratio $\sum|S_n|^2/\sum r^2$, and the table by $r$. Logs `fibre_sums_1e5.log`, `fibre_sums_1e6.log`,
  `fibre_sums_1e7.log` (the last takes about 3 minutes). Note: in the $10^6$ log the row "K=100" is $\theta=(1/10,0)$.
- `height_profile.py X QMAX RMIN` — §2.3: $E_1$ at every Gaussian fraction of height $\le$ QMAX. Log
  `height_profile_1e5.log` ($X=10^5$, QMAX 400, RMIN 32; 35 s).
- `window_check.py Y` — §3.6: weighted equidistribution of $\theta\bar y$ and the bound (3.3) for three window parts $m$.
  Log `window_check.log` ($Y=3\cdot10^5$).
- `rough_sums.py Y z` — sums over sifted Gaussian integers (Lemma R) against the main term of §4.3, and the identity
  (3.1). Log `rough_sums.log` ($Y=10^6,z=40$; $Y=4\cdot10^6,z=100$).
