# Reviewer, phase 7: audit of the structural half of D-phase6 (Main Theorem MS(Q(i),1) given Theorem E)

Written 19 Dec 2026. Scope: D-phase6 §1 and §§5-7 (Theorem E, §§2-4, is assumed; another reviewer audits it).
Scripts and logs: `../code/R/p7b/`. Verdict table in §0 (filled in last).

## 0. Verdicts

**Bottom line.** I found no error in §1 and §§5-7. Given Theorem E (not audited here), NK$_\infty$ and LG(c) (audited in
R-phase6), and two classical citations I did not re-read in the sources (Hecke's prime ideal theorem for
Grössencharacters mod $M$; Halberstam–Richert in the form of Hall–Tenenbaum Thm 01), **the Main Theorem is proved**. The
order of limits in §7, where D expected an error, is correct, for a reason worth stating in the paper (§2.4 below).
My own Part 1 derivation, written before reading §§5-7, arrived at the same architecture.

| statement (D-phase6) | verdict |
|---|---|
| §1 (1.1)-(1.3): reduction, $\ell^1$–$\ell^\infty$ duality | CORRECT |
| §5.1 fibre measure $\sigma_{t,\nu}$, $\Psi_H$, local constancy | CORRECT (checked numerically at $p=2,3,5,13$, levels up to 25, 16) |
| Proposition F (fibres at fixed level) | CORRECT, given the two citations. Every line checked; the numerology $\frac13$, $\frac17$, $\frac1{14}$, $\sqrt3/2$ is right |
| Lemma T (types of norms) | CORRECT (from LG(c)) |
| Proposition N (measurable NK$_\infty$) | CORRECT (Vitali family, density points, compact exhaustion, full support of $\sigma$ all check) |
| §7 Steps 0-3, constants, final count $0.9730$ | CORRECT; only cosmetic remarks (§2.4) |
| §8 "weak stability" inequality chain | CORRECT (it is what §7 proves); equality case conditional, as D says |
| §8 RNK with ineffective constant (sketch) | NOT-CHECKED in detail; plausible |
| Main Theorem given Theorem E | **PROVED** (ineffective $o_\delta(1)$), modulo the source check of the two citations |

Probability estimates (mine): structural half correct as written: 93%. Main Theorem true as stated: about 85%
(it is the statement one expects; all exact computations to $R=800$ are consistent, §3). The remaining risk is
Theorem E, which I did not audit.

## 1. Part 1: my own completion of the proof, written before reading §§5-7

Notation as in D-phase6. $X=4R^2$, $w_n=1_{\Phi_n}/r(n)$, target: $D(S)/\mathcal N(4R^2)\ge|S|/(\pi R^2)-o(1)$
(this is the theorem: $\frac{4b}{\pi}|S|/\sqrt{\log|S|}\sim\frac{|S|}{\pi R^2}\mathcal N(4R^2)$ because $\log|S|=2\log R+O_\delta(1)$).

**1.1 Fourier side (no discrete torus needed).** On $\mathbb T=\mathbb C/O$: $T_n=\int|\hat1_S|^2S_n$, and $\mathfrak M(Q,K;X)$ is
$O$-periodic, so Theorem E applies as stated. Take $\mu$ = uniform on $\{z\in MO:\ |z|_\infty\le\eta R\}$, $M=Q!$ (every $q$ with
$N(q)\le Q$ divides $M$), $\eta\le\varepsilon/(10K)$. Then $F=1_S*\mu\in[0,1]$, $1-|\hat\mu|^2\in[0,1]$ everywhere and $\le\varepsilon$ on
$\mathfrak M$, and with $A_n:=\mathrm{main}_n/(r(n)|S|)\in[0,1]$:
$\sum_{n\le X}|T_n-\mathrm{main}_n|/(r(n)|S|)\le2\varepsilon\mathcal N(X)$, hence
$$D(S)\ \ge\ \#\{n\le X:\ A_n>\sqrt{2\varepsilon}\}-\sqrt{2\varepsilon}\,\mathcal N(X).\tag{R1}$$
Any *finer* $(M',\eta')$ ($M\mid M'$, $\eta'\le\eta$) is also admissible for the same $\varepsilon$. This monotonicity is what
breaks the circle below.

**1.2 The circularity is real for a one-scale argument.** $F$ depends on $(M,\eta)=(M,\eta)(\varepsilon)$; a lower bound for $A_n$
from two cells of $\{F\ge\tau\}$ is $\tau^2\times$(cell measure)$^2\ll\sqrt\varepsilon$.

**1.3 Two ways to break it; both work, I believe.**
(A) *Limit object.* Along a sequence $S_j$, $R_j\to\infty$, push $R_j^{-2}\sum_{z\in S_j}\delta_{(z/R_j,z)}$ to $G=\mathbb C\times\hat O$;
a subsequence converges weak-* to $F\,dm$, $0\le F\le1$ (a cell box$\times$class mod $M$ of measure $c$ holds $\le cR^2+O(R)$ points),
$\int F=\lim|S_j|/R_j^2$. Put $F_l=F\star\mu_l$ ($\mu_l$ = box of side $\eta_l$ times Haar on $M_l\hat O$), and
$\Phi_l(t)=\int F_l\star\tilde F_l\,d\sigma_t$, $\Phi_\infty(t)=\int F\star\tilde F\,d\sigma_t$, $\sigma_t$ the fibre probability measure of
type $t\in[0,4]\times\hat{\mathbb Z}$. Since $F_l\to F$ in $L^2(G)$, $F_l\star\tilde F_l\to F\star\tilde F$ **uniformly** on $G$, so
$\Phi_l\to\Phi_\infty$ uniformly in $t$. Order of choices: $\varepsilon'$; then $c>0$ with
$(\mathrm{Leb}\times\nu)\{\Phi_\infty>2c\}\ge(\mathrm{Leb}\times\nu)\{\Phi_\infty>0\}-\varepsilon'$; then $\varepsilon$ with $\sqrt{2\varepsilon}<c\,/(2\pi)$
(normalisation $|S|\le\pi R^2+O(R)$); then $l\ge\max(L(\varepsilon),l_0(c))$ where $L(\varepsilon)$ is the level Theorem E needs and
$l_0(c)$ the level from which $\|\Phi_l-\Phi_\infty\|_\infty<c$; then $j\to\infty$ with $l$ fixed (Prop. F at the fixed level $l$,
uniform convergence $1_{S_j}*\mu_l\to F_l$). No circle, because $F$ is fixed before $\varepsilon$, and because finer
levels are admissible in (R1). What is needed: (i) fibre equidistribution at a fixed level for all but $o(\mathcal N)$ of
the $n$ (Hecke characters + Halberstam–Richert: $\sum_{n\in\mathcal N,n\le X}\prod_{p\|n}|\cos(\arg\chi(\bar\varpi/\varpi)/2)|\ll X(\log X)^{-1+\rho/2}$, $\rho<1$);
(ii) $\sigma_t$ has full support on the fibre $N^{-1}(t)$ for a.e. $t$, so $\Phi_\infty(t)>0\iff t\in N(\{F\star\tilde F>0\})$;
(iii) NK$_\infty$ for measurable sets: $\{F\star\tilde F>0\}\supset$ (shrunken dense cells) $-$ (shrunken dense cells) at
every level, Lebesgue density/martingale convergence, then NK$_\infty$ for cylinder sets;
(iv) the types of the norms $n\le X$ are equidistributed for $\frac14\mathrm{Leb}_{[0,4]}\times\nu$ (LG(c) at every level).
(B) *Direct, effective in principle (tower type).* Energy increment over a sequence of levels $l_1<l_2<\dots$ with
$l_{i+1}$ so fine that $\sqrt{\varepsilon(l_{i+1})}\ll c(\tau,l_i)$: some $i\le J$ has $\|F_{l_{i+1}}\|_2^2-\|F_{l_i}\|_2^2\le|S|/J$. Use
$F_{l_{i+1}}\ge\frac12F_{l_i}1_{E^c}$ with $E$ of small relative measure in most cells of $\{F_{l_i}\ge\tau\}$, and the fact
that for typical $n$ the fibre measure of a *translate* of a level-$l_i$ cell is at most an absolute constant times
its average (classes mod $M$ are cosets, so only the archimedean box is translated). I did not write (B) out; it
needs a "robust" NK only in the mild sense of deleting a small proportion of cells. (A) is cleaner.

**1.4 Constant.** NK$_\infty$: types of measure $\ge\frac4\pi m(F>0)\ge\frac4\pi\int F$; relative to $\mathcal N(4R^2)$ (types in
$[0,4]$, density $\frac14$): $D(S_j)/\mathcal N(4R_j^2)\ge\frac1\pi\int F-o(1)=|S_j|/(\pi R_j^2)-o(1)$. Since $|S_j|/(\pi R_j^2)\ge\delta$, the
additive $o(1)$ is a relative $o_\delta(1)$. Correct constant $0.9730$.

**My belief before reading:** the Main Theorem follows from Theorem E by route (A); the delicate points are (i)-(iii).

## 2. Part 2: line-by-line audit

### 2.1 §1

(1.1): $T_n=\int_{\mathbb T}|\hat 1_S|^2S_n$ (Parseval on $\mathbb C/O$; $S_n$ real, even): correct. (1.2): $\hat F=\hat 1_S\hat\mu$, so
$\mathrm{main}_n=\int|\hat1_S|^2|\hat\mu|^2S_n$ and $1-|\hat\mu|^2\in[0,1]$: correct. (1.3): only needs Theorem E uniformly for
$\theta\notin\mathfrak M$ and $\int|\hat 1_S|^2=|S|$. $\mathfrak M(Q,K;X)$ is $O$-periodic ($a$ ranges over $O$), so working on
$\mathbb C/O$ is legitimate; no discrete torus $O/NO$ and no count of frequencies per arc is needed, because on the major
arcs the bound is pointwise ($\varepsilon\,|\hat 1_S|^2r(n)$). All differences have norm $\le4R^2=X$. Correct.

### 2.2 §5

*Fibre measure.* Split $p$, $v_p(n)=e$: $e+1$ orbits (patterns), equal weights. This is forced by the global
structure (each pattern $\zeta_p=\pi^a\bar\pi^{e-a}$ is taken by the same number of $z\in\Phi_n$), and D's definition
agrees. Inert, ramified: one orbit (two elements of the same norm differ by a norm-one unit). Full support of
$\sigma_{t,\nu}$ on $\mathbf N^{-1}(t,\nu)$: product of supports. Correct.

*Proposition F.* Checked: (1) $z=\zeta z'$ bijection and $z'=\epsilon z_0'\prod u_i^{b_i}$ (take
$z_0'=\prod\bar\varpi_i^{e_i}\times$ inert/ramified part); (2) $\kappa$ is a homomorphism from norm-one elements of $K$ prime
to $M$ into $\Gamma=S^1\times U_M^+$, and $\kappa(u_i)\in S^1\times U_M$; (3) $\psi_\xi((\alpha))=(\alpha/|\alpha|)^{2k}\chi(\alpha/\bar\alpha)$ is well
defined on principal ideals iff $\xi\circ\kappa(\epsilon^2)=1$, guaranteed by unit-triviality; it is a Hecke character mod $M$ with
infinity type $(z/|z|)^{2k}$; (4) nontriviality: $\alpha\equiv1$ (mod $M$) with $\alpha/\bar\alpha$ of infinite order forces $k=0$, then
$\chi$ is trivial on $U_M$ and on $O^\times$: correct; (5) $\psi_\xi(\bar{\mathfrak p})=\overline{\psi_\xi(\mathfrak p)}$, so Hecke gives mean of
$\mathrm{Re}\,\psi_\xi(\varpi_p)$ over split $p$ equal to $o(1)$; if $\rho$ is the density of $\mathcal P_\xi$ then
$\frac12(1-\rho)-\rho\le o(1)$, $\rho\ge\frac13-o(1)$; split primes have density $\frac12$, so $\sum_{\mathcal P_\xi}1/p\ge(\frac16-o(1))\log\log x$;
D's $\frac17$ is safe; (6) $|1+\psi|/2=\sqrt{(1+\mathrm{Re}\,\psi)/2}\le\sqrt3/2$; (7) Halberstam–Richert for
$f=1_{\mathcal N}2^{-\#\{p\in\mathcal P_\xi,p\|n\}}$: Euler factors $(1-\frac1p)(1+\frac1{2p}+\dots)$ at $\mathcal P_\xi$, $1$ at other split
primes, $(1+\frac1p)^{-1}$ at inert primes, giving $\ll\mathcal N(X)(\log X)^{-1/14}$, and Markov with $2^{k_1}$: correct;
(8) the Fourier expansion on $\Gamma$ of $\gamma\mapsto h(\zeta z_0'\gamma)$ has only characters with $|k|\le k_0$; those not
unit-trivial are killed by $\lambda_{O^\times}$ and by Haar alike; the rest are in $\Xi$: error
$\le\|h\|_\infty|\Xi|(\sqrt3/2)^{k_1}$: correct; (9) identification of the limit:
$U_M^+=\prod_{p\mid M}(O_p^1 \bmod p^{k_p})$ (R-phase6 §2.1 checked this, including $p=2$), and the $p$-component of
$\zeta z_0'$ lies in the orbit with the pattern of $\zeta_p$ (the other factors are $p$-adic units and the norm is $n$):
correct; (10) Fejér approximation uniform in $t\in[0,4]$: correct. The exceptional set depends on $(M,k_0,k_1)$ only.

Numerical confirmation of (9) [COMPUTED, `fibre_law.py`, `fibre_law_p2.py`, logs of the same names]: law of
$d \bmod M$ on $\Phi_n$, $n=n_M\cdot$(first $J$ split primes), against $\prod_p\sigma_{p,n}$ computed $p$-adically (split
coordinates for $p=5,13$; uniform law on $\{N(x)\equiv n \bmod p^L\}$ for $p=2,3$, stable in $L$). Total variation distance
$0.0000$ for $M=5$ ($v_5=0,1,2$), $M=4,8,16$ ($v_2=0,\dots,5$), $M=3,9$ with $v_3=2,4$, $M=10$; and tending to 0 with $J$
where $\bar U_M$ is nontrivial ($M=25$: $0.0001$; $M=13$, $65$: $0.0007$; $M=9$, $v_3=0$: $0.0026$ at $J=11$-$13$). In
particular the equal weighting of the $v_p+1$ patterns and the single orbit at $p=2$ are right.
(My first version of the split-prime prediction used orbits of solutions mod $p^L$ and was wrong for $v_p\ge2$,
because truncated solutions do not all lift; the log now on disk is from the corrected script.)

*Citations.* (a) Hecke's theorem for Grössencharacters mod $M$ ($\sum_{N\mathfrak p\le x}\psi(\mathfrak p)=o(x/\log x)$, $\psi\ne1$):
classical (Hecke 1920; Mitsui's prime number theorem; Iwaniec–Kowalski §5.6 with the zero-free region for Hecke
$L$-functions). (b) Halberstam–Richert as "Theorem 01" of Hall–Tenenbaum: $\sum_{n\le x}f(n)\ll x\prod_{p\le x}(1-\frac1p)\sum_\nu f(p^\nu)p^{-\nu}$
for $f\ge0$ multiplicative, $f(p^\nu)\le\lambda_1\lambda_2^\nu$, $\lambda_2<2$. Both statements are as I remember them; a web search
today (two queries) did not surface the texts, so they remain [SOURCE-CLAIM] and should be read in the books
before the paper is posted. Only $f\le1$ is needed here, for which Shiu's theorem or Tenenbaum III.3 Thm 3.5 also
suffice.

*Lemma T.* Correct. Small completion: the open set to which it is applied is
$V_k\cap\{\nu_p\in N(O_p)\setminus0\ \forall p\mid M\}$; $N(O_p)\setminus0$ is open in $\mathbb Z_p$, and its complement in the support of
$\nu_p$ is $\{0\}$, null. Joint statement in $(t,\text{class})$: LG(c) at $x=tR^2$ for each $t$ plus regular variation.

### 2.3 §6 (Proposition N)

- $\|F\star\tilde F-F'\star\tilde F'\|_\infty\le\|F-F'\|_2(\|F\|_2+\|F'\|_2)$: correct.
- Differentiation for the family $U_k(x)$: the engulfing property (if $U_k(x)\cap U_j(y)\ne\emptyset$, $j\ge k$, then
  $U_j(y)\subset$ a set of measure $9m(U_k(x))$) holds because $M_k\mid M_j$ makes the cosets nested; greedy selection by
  increasing $k$ gives the weak (1,1) bound with constant 9; the $U_k(x)$ form a neighbourhood base at $x$
  ($M_k\hat O\downarrow\{0\}$), so averages of continuous functions converge. Correct.
- $x,x'\in A^*$, $d=x-x'$: $U_k(x')+d=U_k(x)$ exactly (balls and cosets are translation invariant), so
  $m(A\cap(A+d))>0$ and $H(d)\ge\tau^2m(A\cap(A+d))>0$. Correct. (This is where a group structure on cells matters; my
  Part 1 version with boxes needed a shrinking argument; D's with balls and exact translates does not.)
- $K_j=K+(\{0\}\times M_j\hat O)\downarrow K$, $K_j-K_j\downarrow K-K$, $\mathbf N(K_j-K_j)\downarrow\mathbf N(K-K)$: compactness, correct.
- NK$_\infty$ on $K_j$ (level $M_j$, compact fibres): this is the audited statement; for $p\nmid M_j$ the factor is all of
  $O_p$ with image of full $\nu_p$-measure. Correct. Sanity: $F=1$ on (unit disc)$\times\hat O$ gives $4=\frac4\pi\cdot\pi$, equality.
- Positivity of $\Psi_H$ from full support and continuity of $H\ge0$. Correct.

### 2.4 §7

- Negation and normalisation: centre moved to a lattice point at the cost $R\to R+1$; density $\ge\delta(1-o(1))$. Correct.
- Step 0: lattice points of a class mod $M$ in $R\cdot I$: $R^2|I|/M^2+O(R/M+1)$, uniformly in the square $I$; so the
  weak-* limit satisfies $\lambda\le m$ on (open box)$\times$coset, hence $\lambda=F\,dm$, $0\le F\le1$; total mass converges
  (compact space). Correct.
- Step 1: $B_k$ is a neighbourhood base of 0, so $F_k\to F$ in $L^2$ and $H_k\to H$ uniformly. $|\mathrm{supp}\,\mu_{j,k}|=(1+o(1))R^2m(B_k)$.
  (7.1), first part: pointwise convergence (boundary of $x-B_k$ is $\lambda$-null) plus equicontinuity in $w$, uniform in
  $j$ from the uniform box count: correct. Second part: Riemann sums of an equicontinuous family (in $d$): correct.
- Step 2: $1-|\hat\mu|^2\le\varepsilon$ on $\mathfrak M$: $N(q)\mid k!$ gives $M/q\in O$; $|\beta|\le K/(2R)$, $|Mt|\le\eta_kR/\sqrt2$;
  $|1-\hat\mu|\le2\pi\cdot K\eta_k/(2\sqrt2)\le\pi K\eta_k$. Correct.
- **Order of limits.** $F$ (limit object) $\to c_0$ (from $F$ only) $\to\varepsilon(c_0,c')\to(Q,K,X_0)$ (Theorem E) $\to k$
  $\to j$. The three conditions on $k$ are all of the form "$k$ large": (i) $\|H_k-H\|_\infty\le c_0$, (ii) $k\ge Q$,
  (iii) $\pi K\eta_k\le\varepsilon/2$. **This is the point: the smoothing level only has to be at least as fine as Theorem E
  demands, and finer is always allowed, while the positivity threshold $c_0$ is read off the limit $H$ and survives
  at every sufficiently fine level because $H_k\to H$ uniformly.** A one-scale finite argument has no such
  monotone quantity (my §1.2); the finite substitute is an energy increment (§1.3(B)). The order is correct.
- Step 3: exceptional $n$ from Markov: $\varepsilon|S_j|\mathcal N/(c_0R^2)\le\varepsilon\pi(1+o(1))\mathcal N/c_0\le\frac{\pi}{16}c'\mathcal N<\frac{c'}4\mathcal N$;
  $\varepsilon|S_j|\le\frac{\pi}{8}c_0R^2(1+o(1))\le\frac{c_0}2R^2$; margin $2c_0-\frac{c_0}4-\frac{c_0}2-c_0=\frac{c_0}4>0$; $V\subset V_k$ by (i);
  Lemma T: $\ge(\delta_\infty-\frac{c'}4-o(1))\mathcal N$ types in $V_k$; total loss $\le\frac{c'}2+o(1)$. Correct.
- Final count: $(\delta_\infty-c')\mathcal N(4R^2)$ with $\mathcal N(4R^2)\sim4bR^2/\sqrt{\log4R^2}$, $|S_j|\sim\pi\delta_\infty R^2$,
  $\log|S_j|\sim\log R^2$ (here $\delta>0$ fixed is used), $c'/\delta_\infty\le\tau_0/8$: contradiction with $1-\tau_0$. Constant
  $4b/\pi=0.97302$. Correct.
- "$S$ concentrated in a small part of the disc": no issue. The hypothesis $|S|\ge\delta\pi R^2$ ties $\log|S|$ to
  $\log R$, and the bound proved is $D(S)\ge(|S|/\pi R^2-o(1))\mathcal N(4R^2)$, which is the stated one. The loss is only
  that the additive $o(1)$ becomes a relative $o(1)/\delta$: hence $o_\delta(1)$, and nothing for $\delta\to0$.

Cosmetic remarks for the write-up: say explicitly that $\mathfrak M$ is $O$-periodic; in Lemma T name the open set
as above; in Prop. F state that the exceptional set depends only on $(M,k_0,k_1)$; replace "IK Thm 5.13" by a
precise reference for Hecke characters with nontrivial infinity type; the theorem is for $R\to\infty$ with $\delta$
fixed and the uniformity in $S$ comes only from compactness.

## 3. Part 3: sanity tests  [COMPUTED: `dense_tests.py`; logs `dense_tests_small.log` (R=100, 200), `dense_tests_400_800.log`]

Exact $D(S)$ by FFT autocorrelation; "ratio" = $D(S)/D(\text{disc with }|S|\text{ points})$ (the disc value interpolated from
17 exact discs). The theorem predicts $\liminf$ ratio $\ge1$. For reference the full disc has
$D\sqrt{\log|S|}/|S|=1.033,1.024,1.017,1.011$ at $R=100,200,400,800$ (limit $0.9730$, approached from above).

| set | density | ratio at R=100, 200, 400, 800 | predicted limit |
|---|---|---|---|
| $\mathbb Z+2i\mathbb Z$ (order of conductor 2; classes $\{0,1\}$ mod 2) | 0.50 | 1.442, 1.451, 1.457, 1.461 | $\frac32$ |
| $(1+i)\mathbb Z[i]$ | 0.50 | 0.9984, 0.9998, 1.0000, 0.9999 | 1 |
| $2\mathbb Z[i]$ | 0.25 | 1.0000 (all) | 1 |
| $(2+i)\mathbb Z[i]$ | 0.20 | 1.0001, 0.9993, 0.9997, 0.9998 | 1 |
| classes $\{0,1,i\}$ mod 2 | 0.75 | 1.311, 1.315, 1.317, 1.319 | $\frac43$ |
| classes $\{0,1\}$ mod $(2+i)$ | 0.40 | 2.370, 2.386, 2.401, 2.412 | $\frac52$ |
| $3\mathbb Z+i\mathbb Z$ | 0.33 | 1.584, 1.596, 1.604, 1.611 | $\frac53$ |
| $5\mathbb Z+i\mathbb Z$ | 0.20 | 1.995, 2.021, 2.042, 2.058 | |
| random half | 0.50 | 1.913, 1.921, 1.945, 1.945 | 2 |
| random tenth | 0.10 | 8.60, 8.86, 9.00, 9.07 | 10 |
| random half of $2\mathbb Z[i]$ | 0.125 | 1.900, 1.921, 1.928, 1.936 | 2 |
| annulus $0.9R\le|z|\le R$ | 0.19 | 4.75, 4.82, 4.88, 4.92 | $1/0.19$ |
| sub-disc of radius $R/2$ | 0.25 | 1.0000 (all) | 1 |
| half disc | 0.50 | 1.683, 1.704, 1.719, 1.731 | |
| two sub-discs of radius $R/4$ at $\pm3R/4$ | 0.125 | 3.01, 3.14, 3.25, 3.34 | |
| $\mathbb Z+2i\mathbb Z$ on $x<0$, everything on $x\ge0$ | 0.75 | 1.309, 1.314, 1.316, 1.318 | $\frac43$ |
| $2\mathbb Z[i]$ on $x<0$, $2\mathbb Z[i]+1$ on $x\ge0$ | 0.25 | 2.62, 2.67, 2.70, 2.73 | |

- $\mathbb Z+2i\mathbb Z$: its distance set is the set of values of $x^2+4y^2$, i.e. all norms except those $\equiv2$ (mod 4),
  $\nu_2$-measure $\frac34$, so the limit ratio is $\frac34/\frac12=\frac32$. **In $\mathbb Z[i]$ the order of conductor 2 is far from
  an equality case**; the phenomenon found in $\mathbb Z[\sqrt{-2}]$ (ratio $0.98$-$0.99$ tending to 1) does not occur here.
- The only ratios below 1 are ideal cosets, $0.998$ to $1.000$ (boundary effects of size $O(1/R)$ and the interpolation).
- No set tested is anywhere near violating the theorem; every non-ideal example converges to its predicted limit
  from below, slowly, as LG predicts. As D says, such tables are consistent with the theorem but cannot test its
  asymptotic content (the minor-arc error decays like a small power of $\log$).

## 4. Answers to the specific questions

1. *Which group?* The continuous torus $\mathbb C/O$; nothing else is needed.
2. *Projection with values in $[0,1]$?* Convolution with the uniform measure on a Bohr box ($MO\cap$ square of side
   $\eta R$). The multiplier mismatch needs no two-scale argument: $1-|\hat\mu|^2$ is $\le\varepsilon$ on the major arcs (pointwise
   bound) and $\le1$ elsewhere (Theorem E). The decomposition (1.2) is exact.
3. *Circularity.* Real for one scale; broken by the limit object because of the monotonicity in §2.4. A limit
   object is not logically necessary (energy increment over a tower of levels would do, giving tower-type bounds
   in principle), but some multi-scale device is.
4. *Lower semicontinuity.* Not needed in the form feared: the proof never passes from "$\Psi_H>0$" to finite $j$
   directly; it passes through $\{\Psi_{H_k}>2c_0\}\supset\{\Psi_H>3c_0\}$ at one fixed finite level $k$, where Proposition F
   and Lemma T apply to a fixed continuous function and a fixed open set.
5. *Is the Main Theorem proved given Theorem E, NK$_\infty$, LG?* Yes, with Hecke and Halberstam–Richert as cited.

## 5. Files (`../code/R/p7b/`)

- `dense_tests.py R...` — exact $D(S)$ for 18 subsets of the disc; logs `dense_tests_small.log`, `dense_tests_400_800.log`.
- `fibre_law.py`, `fibre_law_p2.py` — Proposition F's limit law at finite places; logs `fibre_law.log`, `fibre_law_p2.log`.
