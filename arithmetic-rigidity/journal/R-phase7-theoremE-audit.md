# Reviewer R, phase 7: audit of Theorem E (analytic half of D-phase6, §§1-4)

Written 19 Dec 2026. Scripts and logs: `../code/R/p7/`. Part 1 was written after reading only §§0-2 of
`D-phase6-dense-subsets.md` (statements and numerics), before reading the proof.

## Part 1. Independent assessment (before reading §§3-4)

### 1.1 Do I believe Theorem E?  Yes (about 95%).

Notation as in D-phase6. $\omega_s(n)$ = number of split primes dividing $n$.

**Truth, heuristically.** Among norms $n\le X$, $\omega_s(n)$ is Poisson-like with mean $\lambda=\frac12\log\log X$, and
$r(n)\approx4\cdot2^{\omega_s(n)}$. For $\theta$ off the major arcs $S_n(\theta)$ is a real sum (points come in pairs
$\pm d$) of $r(n)$ phases that behave like random signs, so $|S_n|/r\approx0.80\,r^{-1/2}$ (real Gaussian, $\sqrt{2/\pi}$),
and
$$\mathbb E_n\,r(n)^{-1/2}\asymp \mathbb E\,2^{-\omega_s/2}=e^{\lambda(2^{-1/2}-1)}=(\log X)^{-0.146}.$$
So the notes' exponent $-0.146$ is the right one; the "typical $r$" exponent $-0.173$ in my brief is wrong because the
mean of $r^{-1/2}$ is carried by $n$ with fewer prime factors than typical. The notes' constant $0.81$ agrees with
$\sqrt{2/\pi}=0.798$. On a symmetry axis the points pair up again, $r\to r/2$, factor $\sqrt2$: $1.13$ vs the notes' $1.15$.
So the conjectural truth is: $\sup_{\theta\notin\mathfrak M(Q,K;X)}E_1(\theta)\asymp_{Q,K}(\log X)^{-0.146}$ plus a term
that goes to 0 with $Q,K$; Theorem E is the qualitative version.

**Adversarial checks** (`part1_numerics.py`, `part1_numerics_1e6.log`, $X=10^6$, 216341 norms):

- (iii) $|\theta|=K/\sqrt X$: $E_1$ = 0.73, 0.34, 0.31-0.37, 0.24-0.33, 0.24-0.33 for $K=\frac14,\frac12,1,2,4$, and from
  $K=16$ on it is at the generic level (0.234; axis 0.332). The mean of $|J_0(2\pi|\theta|\sqrt n)|$ over norms is
  0.255, 0.187, 0.135, 0.096, 0.068, 0.034 for $K=1,2,4,8,16,64$: decay $\asymp K^{-1/2}$, the small $n$ (where
  $|\theta|\sqrt n\le1$) being a proportion $K^{-2}$. No problem; $K\asymp\varepsilon^{-2}$ is what the $J_0$ term needs.
- $|\theta|=X^{-1/4}$, $X^{-0.1}$: generic level (0.2335, 0.2340). The angular frequencies involved go up to
  $|\theta|\sqrt n$, unbounded, so angular equidistribution of $\Phi_n$ against a bounded number of Hecke characters
  (Kátai, Erdős–Hall) does not prove this range; a genuinely new argument is needed there. This is the content of the theorem.
- (i) Gaussian fractions: $N(q)=5,9,25,49$ visibly major ($E_1^{\flat}$, the mean over $r\ge32$: 0.39, 0.42, 0.32, 0.31
  against generic 0.136); $N(q)=13,17,121,169,625,961$: 0.21, 0.19, 0.24, 0.21, 0.16, 0.17; $N(q)=61,101,4225,15625$:
  generic. Moving off by $(3,1)/\sqrt X$ returns every one of them to the generic level. Consistent with the notes' §2.3.
- (iv) $n$ with $r(n)\le 8$ are a proportion $\asymp\log\log X/\sqrt{\log X}$ of norms and have ratio $\ge0.35$: they
  are part of the $(\log X)^{-0.146}$, not an obstruction to the qualitative statement.

Nothing I tried contradicts Theorem E.

### 1.2 How I would prove it (written before seeing the notes' proof; only the outline in §0.2 was known to me)

1. *Window.* $n=n_1n_2$, $n_1$ = the part of $n$ made of split primes in $[P_1,P_2]$. Every $d\in\Phi_n$ is $yw$,
   $y\in\Phi_{n_2}$, $w\in\Phi_{n_1}$, in exactly 4 ways (unique factorisation, $\gcd(n_1,n_2)=1$), and
   $\langle\theta,yw\rangle=\mathrm{Re}(\theta\bar y\bar w)=\langle\theta\bar y,w\rangle$. So
   $S_n(\theta)=\frac14\sum_{y\in\Phi_{n_2}}S_{n_1}(\theta\bar y)$: correct, checked numerically in Part 2.
2. *Cauchy–Schwarz and sum over $n_2$.* For fixed $n_1$: $\sum_{n_2}\frac{|S_n|}{r(n)}\le\sum_{y}\frac{1}{r(N(y))}\frac{|S_{n_1}(\theta\bar y)|}{r(n_1)}$
   ($y$ over Gaussian integers with $N(y)\le X/n_1$, prime to the window), $\le M^{1/2}\big(\sum_y\frac{1}{r(N(y))}\frac{|S_{n_1}(\theta\bar y)|^2}{r(n_1)^2}\big)^{1/2}$.
3. *Majorant.* $1/r(N(y))\le\frac14 2^{-\omega_s(N(y))}=\frac14\mathbb E_A1[\,p\nmid N(y)\ \forall p\in A\,]$, $A$ a random
   subset of the split primes $\le z$ (each with probability $\frac12$). Pointwise and exact; each indicator is majorised
   by an upper-bound sieve $\sum_{d\mid y}\lambda^+_d$ of dimension $\le1$ (two classes $\pi,\bar\pi$ mod $p$), and
   $\mathbb E_A\prod_{p\in A}(1-\frac2p)=\prod(1-\frac1p)\asymp(\log z)^{-1/2}$, so the majorant has the right order
   $X/\sqrt{\log X}$, up to a constant $C(s)$, $s=\log D/\log z$.
4. *Expand* $|S_{n_1}(\theta\bar y)|^2=\sum_{w,w'}e(\langle\theta\bar y,w-w'\rangle)=\sum_{w,w'}e(\langle\theta\overline{m},y\rangle)$-type
   terms, $m=w-w'$, $N(m)\le4n_1$. Diagonal: $r(n_1)\cdot$mass, giving $\sqrt{C(s)/r(n_1)}$ in the end. Off-diagonal:
   exponential sums of the sieve majorant at the frequency $\phi=\theta m$ (or a conjugate), needed
   $\le\varepsilon' r(n_1)^{-1}\cdot YV(z)$.
5. *Sifted exponential sums.* Dirichlet in $\mathbb Z[i]$ for $\phi$ at level $Y_1=Y^{1/2}$. Large $N(q')$
   ($\ge(\log Y)^{C}$): type I. The type I bound carries a factor $\log Y$ against a target $Y/\sqrt{\log Y}$, so
   "large" must mean $N(q')\ge(\log Y)^{3+}$, **not** $N(q')\ge Q$. Small $N(q')$: residue classes mod $q'$.
   **The danger I see:** an upper-bound sieve has uncontrolled mass in the classes $b$ mod $q'$ that the sifted set
   avoids ($g_b(p)=1$), so "fundamental lemma in each class" does not give a main term that is a Ramanujan sum unless
   the sieve is arranged with respect to $q'$; and the fundamental lemma's relative error $e^{-s}$ does not go to 0 with $Q$.
   Also the trivial bound $|\sum_{q\mid d}\lambda_d/N(d)|\le N(q)^{-1}\prod(1+1/p)$ loses a full $\log z$ against $V(z)$.
   Two ways out: (a) make the main term vanish identically by not sifting by one prime of $q'$ (the majorant may depend
   on $\theta$, but not on $m$: so choose a set $T$ of prime powers of the Dirichlet denominator $q$ of $\theta$ with
   product of norms $>4\max n_1$; every $q'=q/(q,m)$ keeps one of them; cost $\prod_{p\in T}(1-2/p)^{-1}\ll(\log\log\max n_1)^2$,
   which must be beaten by $r(n_1)^{1/2}$: fine, $\max n_1\le P_2^{O(L)}$, $r(n_1)\approx2^{L/2}$ with
   $L=\log\frac{\log P_2}{\log P_1}$); or (b) a composite sieve, exact Möbius on the primes of $q'$ times a $\beta$-sieve.
6. *Exceptional $n$*: $n_1$ with few prime factors or $n_1>B$: a Poisson tail, by an upper-bound sieve for norms free of
   window primes (Halberstam–Richert or Shiu type), uniform for $n_1\le X^{1/2}$.
7. *Quantifiers*: $\varepsilon\to(P_1,P_2,B)$, then $s$, then $(Q,K)$ with $Q>4B$ and depending on $r(n_1)^2\le$ bounded,
   then $X_0$.

Predicted weak point: step 5, small denominators, exactly where the author also points (§4.3).

EOF
## Part 2. Audit of §§3-4, line by line

Reruns. `window_check.py 3e5` and `fibre_sums.py 1e5` reproduce D's logs **byte for byte** (`rerun_window_check.log`,
`rerun_fibre_sums_1e5.log`); `rough_sums.py 1e6 40` reproduces the first block of `rough_sums.log`
(`rerun_rough_1e6_40.log`). My own tests: `audit_tests.py`, `audit_tests.log` (quoted below as T1-T4).

### §3.1 Window factorisation: CORRECT

- $n_1,n_2$ are norms, $\gcd(n_1,n_2)=1$; unique factorisation gives $z=xy$ in exactly 4 ways (the unit);
  $\langle\theta,xy\rangle=\mathrm{Re}(\theta\bar y\,\bar x)=\langle\theta\bar y,x\rangle$. Identity (3.1) and $r(n)=r(n_1)r(n_2)/4$: checked.
  T1: 400 random $(n\le3\cdot10^6$, window, $\theta)$, including $n_1$ with repeated primes and rational $\theta$: 0 failures,
  max error $2\cdot10^{-11}$. Coprimality is needed ($25=5\cdot5$: $0.168$ vs $0.903$), and it holds because $n_1$ is the
  *full* $\mathcal W$-part.
- (3.2), (3.3): correct. The Cauchy–Schwarz is over the pairs $(m,y)$ with total weight
  $\sum_m\#\{n_2\le X/m\}\le\mathcal N(X)$ (bijection $n\leftrightarrow(n_1,n_2)$). Cosmetic: say $y\ne0$.

### §3.2 Sieve majorant: CORRECT

(3.4) is a **pointwise** inequality with no constants: $r(N(y))\ge4\cdot2^{\omega_s(N(y))}$ (valid as $N(y)$ is a norm),
drop the primes $>z$, and $2^{-k}=\mathbb P(\text{none of }k\text{ given primes lies in }\boldsymbol{\mathcal Q})$. It is the same
majorant I wrote down in Part 1.2(3). $V_{\mathcal Q}=\prod(1-1/p)^2$ is the density of $\{\varpi\nmid y,\bar\varpi\nmid y\}$;
$\mathbb EV=\prod_{\mathcal W}(1-\frac1p)^2\prod_{\rm other}(1-\frac1p+\frac1{2p^2})$ by independence; (3.5) checked
($(1-\frac1p)^2(1+\frac1p)\le1-\frac1p$). The averaging over $\boldsymbol{\mathcal Q}$ is harmless because Lemma R is uniform in $\mathcal Q$.

### §3.4 Lemma X: CORRECT (citation verified in substance)

- Hall–Tenenbaum, *Divisors*, **Theorem 01** is: $f\ge0$ multiplicative, $\sum_{p\le y}f(p)\log p\le Ay$,
  $\sum_p\sum_{\nu\ge2}f(p^\nu)\log p^\nu/p^\nu\le B$ $\Rightarrow$ $\sum_{n\le x}f(n)\le(A+B+1)\frac x{\log x}\sum_{n\le x}\frac{f(n)}n$
  (checked against a secondary source that quotes it, the TME-EMT page "Art10"; I could not open the book). The
  $\lambda_1\lambda_2^\nu$ Euler-product form is Theorem 00 as far as I remember (not verified); it is not needed:
  $f_y\le2$ satisfies the hypotheses of Theorem 01 with absolute $A,B$, and $\sum_{n\le x}f(n)/n\le\prod_{p\le x}\sum_\nu f(p^\nu)p^{-\nu}$.
- $1_{\mathcal N}$ is multiplicative; Euler factors checked ($1$; $1-(1-y)/p$; $(1+1/p)^{-1}$ at inert $p$);
  $X\prod_{p\le X\ \rm inert}(1+1/p)^{-1}\asymp\mathcal N(X)$ (Mertens mod 4 and Landau). Chernoff steps:
  $2^{1/4}e^{-1/2}=e^{-0.327}$, $2^{-4}e=e^{-1.77}$. Squares: needs $\mathcal N(X/p^2)\ll\mathcal N(X)/p^2$ for $p\le X^{1/4}$: fine.
- T4 ($X=10^7$): lower tail $\mathbb P(\omega_{\mathcal W}\le\kappa/4)$ = 0.56, 0.41 against $e^{-0.327\kappa}$ = 0.85, 0.76; all three
  bounds hold with $C_2=1$ in the tested windows. (Among norms the mean of $\omega_{\mathcal W}$ exceeds $\kappa$ by 10-20% at
  this height: $\mathcal N(X/p)/\mathcal N(X)>1/p$. This only helps the lower tail.)

### §4.1 Sieve weights: CORRECT

- **Iwaniec–Kowalski Lemma 6.3, verified** (quoted in full as Lemma 6.1 of E. Sofos, arXiv:1602.03140, "the version
  supplied in [IK04, Lem. 6.3]"): weights $\lambda^\pm_d$ depending only on $\kappa,y$; $\lambda_1=1$, $|\lambda_d|\le1$,
  $\lambda_d=0$ for $d\ge y$; $\sum_{d\mid n}\lambda^-_d\le0\le\sum_{d\mid n}\lambda^+_d$ for $n>1$; for multiplicative $g$,
  $0\le g(p)<1$, with $\prod_{w\le p<z}(1-g(p))^{-1}\le(\frac{\log z}{\log w})^{\kappa}(1+\frac K{\log w})$ for all $2\le w<z\le y$:
  $\sum_{d\mid P(z)}\lambda^\pm_dg(d)=(1+O(e^{-s}(1+K/\log z)^{10}))\prod_{p<z}(1-g(p))$, $s=\log y/\log z$, constant depending
  only on $\kappa$. The notes state the dimension condition in the Friedlander–Iwaniec form $K_0(\log z/\log w)^{\kappa_0}$;
  for $g(p)=2/p-1/p^2$ on a set of primes, Mertens gives the IK form with $\kappa=2$ and absolute $K$. No support on
  squarefree $d$ is asserted by IK and none is needed ($n=\gcd(N(y),P_{\mathcal Q})$ is squarefree).
- $1_{d\mid N(y)}=\prod_{p\mid d}(1_{\varpi\mid y}+1_{\bar\varpi\mid y}-1_{p\mid y})$, $\sum_\alpha\epsilon_\alpha/N(\alpha)=g(d)$, $N(\alpha)<D^2$: correct.
  (4.1), (4.2): correct. *Fix (wording):* "$D\sqrt Y\le e^{-s}V_{\mathcal Q}Y$" is true for every $z\ge5$ (worst case
  $e^{-s}=Y^{-1/(10\log5)}=Y^{-0.062}$), but see the next two items.

### §4.2 Type I: CORRECT-AFTER-FIX (wording only)

- Dirichlet in $O$, row sums (rows of a disc are intervals; T3: 3000 random $(\rho,\psi)$, worst ratio to the stated
  bound 0.61), spacing ($q^{-1}O\setminus O$ is at distance $\ge1/|q|$ from $O$; needs $\gcd(a,q)=1$, $|q|\le\sqrt2L$), the
  two-dimensional count without logarithm, the covering, (4.3): all checked. The author's worry "near the boundary of
  the disc" is unfounded.
- *Fix:* the last sentence claims $Y/(\log Y)^2+e^{-s}V_{\mathcal Q}Y\le2Ce^{-s}V_{\mathcal Q}Y$. For small $z$ this is false
  ($e^{-s}$ can be $Y^{-0.06}$). Replace by $\le(Ce^{-s}+C/\log Y)V_{\mathcal Q}Y$, using $V_{\mathcal Q}\gg1/\log z\ge1/\log Y$.
  Lemma R needs only $\le\varepsilon_1V_{\mathcal Q}Y$, so nothing changes. Same remark for "$Y^{0.98}$" in §4.3
  ($Y^{0.98}\le V_{\mathcal Q}Y/\log Y$ always, but $Y^{0.98}\le e^{-s}V_{\mathcal Q}Y$ fails when $z$ is bounded, about
  $z<e^5$, since then $e^{-s}<Y^{-0.02}$). In the application $z=X^\gamma$ and the absorptions are true as written.
- The logarithm in (4.3) is why "large" means $N(q)>(\log Y)^3$ and not $N(q)>Q_1$, as I expected in Part 1.2(5).

### §4.3 Small denominators: CORRECT. This is where I expected an error; there is none.

The danger (Part 1.2(5)) was that an upper-bound sieve has uncontrolled mass in the residue classes mod $q$ that the
sifted set avoids. The notes avoid it exactly: the primes of $\mathcal Q$ dividing $m=N(q)$ are **not sieved** but
handled by the exact factor $1_{\mathcal R}(y\bmod m)$, and the sieve (both $\theta^+$ and $\theta^-$) runs over $\mathcal Q'$ only,
all of whose $\alpha$ are prime to $m$. Then:

- $\{y\equiv r\,(m),\alpha\mid y\}$ is a coset of $\alpha mO$ (CRT), so the main term $\frac{J(\beta,Y)}{m^2}\sum_d\lambda^+_dg'(d)$ is
  *literally* the same number for every $r$; the relative $O(e^{-s})$ is therefore also the same for every $r$ and
  factors out of $\sum_{r\in\mathcal R}e(\langle a/q,r\rangle)$. Correct.
- The sandwich error is summed only over $r\in\mathcal R$, with $\beta=0$, and uses upper and lower sieve in each class:
  $\sum_{r\in\mathcal R}\sum_{y\equiv r}(\theta^+-\theta^-)\ll e^{-s}V_{\mathcal Q'}Y|\mathcal R|/m^2+|\mathcal R|D\sqrt Y/m$. Correct
  ($|\mathcal R|\le m^2$, $V_{\mathcal Q'}|\mathcal R|/m^2=V_{\mathcal Q}$).
- Lattice sum against integral, $J=YJ_1(2\pi t)/t$, $|J|\le Yt^{-3/2}/\pi$: correct. Sizes: $m\le(\log Y)^3$,
  $|\beta|\le2Y^{-1/8}$, $D=Y^{1/10}$: errors $\ll mD(\sqrt Y+Y|\beta|)\le Y^{0.98}$. The cell diameter
  $\sqrt2|\alpha|m\le\sqrt Y$: fine.
- Ramanujan-type sum: the dual of $O$ under $\mathrm{Re}(\theta\bar z)$ is $O$; $\psi$ is trivial on $(\delta)$ iff $\bar q\mid\delta$;
  $c_{\mathcal R}/|\mathcal R|=\mu(q)\prod_{\pi\mid q}(N\pi-1)^{-1}$ if $q$ is a squarefree product of primes above $\mathcal Q$, else 0;
  $\le N(q)^{-1/2}$ since $N\pi\ge5$. T2 (three random $\mathcal Q\subset\{p\le200\}$, $Y=2\cdot10^6$, eleven $q$ incl.
  $\pi_5^2$, $3\pi_5$, $(1+i)\pi_{13}$, $\pi_5\pi_{13}$, $\pi_{29}\pi_{37}$): every ratio agrees with the formula to
  $\le3\cdot10^{-4}$ (e.g. $0.25000$, $0.06259$ vs $1/16$, $0.02086$ vs $1/48$, $0$ when a prime of $q$ is not in $\mathcal Q$ or
  $q$ is not squarefree); the $q=1$ transition follows $J_1(2\pi t)/(\pi t)$ to 3 digits.
- *Coverage, no gap:* Dirichlet at level $L=Y^{1/8}$ gives one $(a,q,\beta)$ with $N(q)\le2Y^{1/4}$, $|\beta|\le\sqrt2/(L|q|)$.
  $N(q)>(\log Y)^3$: §4.2. $Q_1<N(q)\le(\log Y)^3$: (4.4) with $|J|\le\pi Y$, any $\beta$. $N(q)\le Q_1$: then
  $\phi\notin\mathfrak M(Q_1,K_1;Y)$ forces $|\beta|>K_1/\sqrt Y$, and (4.4) with $|J|\le YK_1^{-3/2}$. (4.4) is valid for
  all $|\beta|\le2Y^{-1/8}$, so there is no gap between $K_1/\sqrt Y$ and the type I range.

### §3.3 Lemma R: CORRECT (given §4)

Uniform in $\mathcal Q$, in $z\le Y^{2\gamma}$ and in $\phi$; $\varepsilon_1=C(e^{-1/(20\gamma)}+Q_1^{-1/2}+K_1^{-3/2})+o_{Y\to\infty}(1)$.

### §3.5 Assembly and quantifiers: CORRECT

- Order: $\varepsilon\to\gamma$ (so that $Ce^{-1/(20\gamma)}\le\varepsilon^2\sqrt\gamma/(16C_0)$; possible since
  $e^{-1/(20\gamma)}/\sqrt\gamma\to0$) $\to(\varepsilon_1,Q_1,K_1)\to$ window ($P_1$, then $\kappa$, hence $r_0,N_0$) $\to Q=4N_0Q_1$,
  $K=\sqrt{N_0}K_1\to X_0$. Lemma R's $Q_1,K_1$ do not depend on the window (it is uniform in $\mathcal Q\supset\mathcal W$): no
  circularity. The loss $1/\sqrt\gamma$ from $\log z=\gamma\log X$ is paid by $r_0$ and by $e^{-1/(20\gamma)}$.
- $\theta\bar b\in\mathfrak M(Q_1,K_1;Y)\Rightarrow\theta\in\mathfrak M(Q,K;X)$: $N(q\bar b)\le4mQ_1\le Q$, $|\beta/\bar b|\le K_1\sqrt{m/X}\le K/\sqrt X$. Correct
  ($\mathfrak M$ is defined without coprimality).
- Arithmetic: $\frac14(\frac4{r_0}+\varepsilon_1)\frac{C_0}{\sqrt\gamma}\le\frac{\varepsilon^2}{16}$; $X/\sqrt{\log X}\le4\mathcal N(X)$; (3.3) $\le\frac\varepsilon2\mathcal N(X)$;
  exceptional $\le\frac\varepsilon4\mathcal N(X)$. Conditions $z=X^\gamma\in[P_2,Y^{2\gamma}]$, $Y\ge Y_0$, $X\ge P_2^4$: all in $X_0$.
- Remark: the stated rate "$Q,K\le\exp\exp(\varepsilon^{-C})$" is not sharp for this proof: $\kappa\asymp\log(1/\varepsilon)$,
  $\log P_2=e^{2\kappa}\log P_1$, $N_0=P_2^{4\kappa}=\exp(\varepsilon^{-C})$: single exponential in $\varepsilon^{-C}$ (my estimate; harmless).

## Part 3. Verdict

| Statement | Verdict |
|---|---|
| (3.1) identity, (3.2), (3.3) | CORRECT |
| (3.4), (3.5) sieve majorant | CORRECT (pointwise, no constants) |
| Lemma X (§3.4) | CORRECT; cite Hall–Tenenbaum Thm 01 in its $(A+B+1)$ form |
| Fundamental lemma as cited (§4.1) | CORRECT (IK Lemma 6.3 verified; state the IK dimension condition) |
| (4.1), (4.2) | CORRECT |
| §4.2 type I, (4.3) | CORRECT-AFTER-FIX: replace "$\le2Ce^{-s}V_{\mathcal Q}Y$" by "$\le(Ce^{-s}+C/\log Y)V_{\mathcal Q}Y$" |
| §4.3, (4.4), Ramanujan sum | CORRECT (same wording fix for $Y^{0.98}$) |
| Lemma R | CORRECT |
| §3.5 assembly, order of quantifiers | CORRECT |
| **Theorem E** | **PROVED**, as stated, in my reading |

Fixes to make in the text (none affects the result): (1) the two "$\le Ce^{-s}V_{\mathcal Q}Y$" absorptions above;
(2) exclude $y=0$ in (3.3) and in §4.1; (3) quote IK Lemma 6.3 with its own dimension condition; (4) Hall–Tenenbaum
theorem number; (5) the rate remark.

**Is Theorem E proved?** Yes, as far as I can tell: I found no gap in §§3-4, the two external inputs say what the
notes need, and every formula with a numerical shadow reproduces. There is no missing statement to name. Residual
risk is my own oversight in a proof I checked once in about an hour of reading, not a located weakness; the place
that deserves a second independent pair of eyes is still §4.3 (class sums) and the row-sum/spacing step of §4.2,
because those are the only non-cited estimates.

- Probability that Theorem E is true: 97%.
- Probability that the proof as written (with the wording fixes) is complete and correct: 90%.
- Probability that this strategy can be completed if I have missed something: 97%.

**Things the coordinator should know.**

1. The numerics cannot test the theorem's conclusion: at $X=10^6$ the generic level is $0.234$ and the truth decays
   like $(\log X)^{-0.146}$ (derivation in Part 1.1; the brief's $-0.173$ is the wrong heuristic). They do test the
   mechanism ($A\cdot r(m)=1.00$ in `window_check.log`; main terms of Lemma R to 3-4 digits).
2. The proof is a Daboussi–Kátai / Bourgain–Sarnak–Ziegler type argument (pull out a small factor, Cauchy–Schwarz,
   orthogonality of the resulting bilinear phases), with the sieve majorant for $1/r$ as the new device. Before any
   novelty claim, search for "Daboussi–Delange / Kátai criterion over $\mathbb Z[i]$" and for exponential sums over
   lattice points on almost all circles; I did not search.
3. I did not read §§5-7. Theorem E enters (1.3) only through $\sup_{\theta\notin\mathfrak M}$, which is what is proved.
