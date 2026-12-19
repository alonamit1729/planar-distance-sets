# R, phase 12: audit of `N-phase11-ms-nc.md` (NC-A, Lemma $\Theta$, Proposition R, NC-B, NK for non-CM)

Auditor R, 19 Dec 2026. Object: `N-phase11-ms-nc.md` and `../code/N/phase11/`. Read for context: C4 §3 (whole proof of
Theorem A, Lemmas 3.1 to 3.8), D5 §3 (Lemma L, Theorem NK), E6 Corollary 2.4, phase 8 (1.1). All scripts and logs of this
audit: `../code/R/phase12nc/`. I re-derived each proof before comparing; nothing below was copied from N's scripts
(N enumerates elements of $O_K$; I count by the Hasse local test `nfhilbert` on elements of $O_F$).

## 0. Verdicts

| statement | verdict | P(true) | P(proof complete as written, given the cited theorems) |
|---|---|---|---|
| Theorem NC-A (norms in signed boxes, constant $\beta$, all $2^l$ sign patterns, uniform in shape) | **correct** | 0.97 | 0.90 |
| Lemma $\Theta$ (positions of split primes equidistributed; character is a Grössencharacter, not $N^{it}$) | **correct** | 0.98 | 0.93 |
| Lemma 3.1 (ideals of $S$ with no prime of $\mathcal P_W$) | **correct after a citation fix** (§3) | 0.97 | 0.90 |
| Lemma 3.2 (pigeonhole for the sign ambiguity) | **correct** (also exhaustively checked) | 0.999 | 0.99 |
| Proposition R (two-prime move) | **correct** | 0.96 | 0.92 |
| Theorem NC-B, $D(M)=(4^l16^sm_K+o(1))n/\sqrt{\log n}$ | **correct**; constant recomputed | 0.95 | 0.88 |
| NK for non-CM $K/F$ (§5.1) | **correct** as an inequality between local measures; says nothing about distances until P$_{\rm nc}$ is written | 0.95 | 0.90 |
| P$_{\rm nc}$ (§5.2), "no new difficulty" in NC-F / E$_{\rm nc}$ (§6) | not audited: sketches and assessments, and labelled as such | n/a | n/a |

No counterexample found to any statement. No sign obstruction exists at the Lorentzian places (§2.3 below); the only
sign character that survives is $\mathrm{sgn}_E$ when $r=0$, which N treats correctly.

## 1. Theorem NC-A, line by line

- §2.2. $\mathbb T=F^1_{\mathbb R}/U$ is compact (Dirichlet), its characters are the continuous characters of $F_{\mathbb R}^\times$ trivial on
  $U\cdot\mathbb R_{>0}$, and they include sign characters at real places and angular characters at complex places exactly when
  these are trivial on $U$. (2.1): with $x=yN\mathfrak n_0$, $|N\nu|=wyN\mathfrak n_0$, so $|\nu^1_\rho|\le w^{-1/g}X^1_\rho$. Right.
  "Not $N^{it}$ unless $\omega=1,\psi=1$": density of $F^\times$ in $F_{\mathbb R}^\times$ and triviality on scalars. Right.
- $r=0$ and $\mathrm{sgn}_E$. Product formula: $\chi((\nu))=\prod_{v<\infty}\eta_v(\nu)=\prod_{v\mid\infty}\eta_v(\nu)=\mathrm{sgn}_E(\nu)$ since
  $\eta_\rho=1$ at Lorentzian and complex places. Consequences I checked: (i) $\mathrm{sgn}_E(U)=1$, in particular
  $\mathrm{sgn}_E(-1)=(-1)^e=1$: **$r=0$ forces $e$ even**, so $r=0$ never occurs for non-CM quartic $K$; the first non-CM case
  is $F$ totally real cubic, $(e,l,s)=(2,1,0)$. (ii) For $\mathfrak m\in S\cap\mathcal C$ every generator of $\mathfrak m\mathfrak n_0$ has
  $\mathrm{sgn}_E=\chi(\mathfrak m)\chi(\mathfrak n_0)=+1$: the measure is $(1+\mathrm{sgn}_E)\,d\vartheta$, the box sits where $\mathrm{sgn}_E=+1$, factor 2. For
  $e\ge2$ the box needs all Euclidean signs $+$, not only an even number of $-$; the other sign characters are
  Grössencharacters different from $1$ and $\chi$, so they equidistribute. Right. Tested numerically (K4 below).
- Lemma 2.1: Hasse; local norm automatically at split primes, Lorentzian and complex places. Right.
- Lemma 2.2: $\eta_T|_U$ extends from the closed subgroup $U$ to $F^1_{\mathbb R}$ (Pontryagin). $G_T$ is a sum over a full coset,
  so it is a function on $\mathbb T$ although $\mu_T$ is not $U$-invariant. Finite part $\eta_T$ nontrivial on local units at each
  $\mathfrak p\in T$; for $a$ prime to $\mathfrak d$, $\chi((a))=\eta_{\rm Ram}(a)\mathrm{sgn}_E(a)$. Right.
- §2.4: I reread C4 Lemma 3.3: its proof uses only complete multiplicativity, the Euler factor comparison
  $\mathcal D^2=L_1L_2\mathcal H$, (H), (D). Signature-free. $\mathcal D_1^2=\zeta_FL(\cdot,\chi)E(s)$ checked factor by factor;
  $b=\sqrt{\rho_FL(1,\chi)E/\pi}$. Exceptional characters: $\upsilon=1$, and $\upsilon=\chi$ (needs $r=0$). Right.
- §2.5: $A'=2^{-r}\sum_T\Sigma_T$, $\Sigma_{\rm Ram}=\Sigma_\emptyset$. $r\ge1$: $2^{-r}\cdot2\cdot\frac bhI$; $r=0$: $\frac{2b}hI$. Both $=2^{1-r}\frac bhI$.
  $I$ by double counting: $\frac{\rho_F}hIy=\pi^sx/(2^{-s}\sqrt{|d_F|}N\mathfrak n_0)$, so $I=(2\pi)^sh/(\rho_F\sqrt{|d_F|})$ for every
  $\varsigma$ and $X^1$; $N_{F/\mathbb Q}\mathfrak n_0=N\mathfrak a$. Right. Sanity: $K=\mathbb Q(i)$ gives the Landau–Ramanujan constant.
- Integrality: C4 Lemmas 3.7, 3.8 use only splitting in $K/F$ and class characters of $K$. Right.
- Uniformity: monotone in each $X_\rho$, invariant under $\varepsilon^2$, $\varepsilon\in U$, a lattice of full rank in the
  weighted trace-zero hyperplane; C4's sandwich applies. Degenerate shapes are brought back by units. Right.
- Cosmetic: the exponent $g$ in (2.3) can be $e+l+s-1$; harmless.

**Sign obstructions (the question asked).** A deficit of one sign pattern would need a character $\omega$ of $\mathbb T$ and a
class character $\psi$ with $\psi\lambda_\omega\in\{1,\chi\}$ on ideals. $\psi\lambda_\omega=\chi$ needs $r=0$ and infinite part
$\mathrm{sgn}_E$, which involves no Lorentzian place. If $U$ has no unit of mixed sign (narrow class number larger), the Lorentzian
sign of $\nu$ is a function of the narrow class of $\mathfrak m$, the relevant narrow class character is a Hecke character
$\ne1,\chi$, and $S$ is equidistributed over it. Units of $K$: $N(O_K^\times)$ only matters through $G=\mathcal J/\mathcal P_1$ and
the thin exceptional set. Tested on K3 ($F=\mathbb Q(\sqrt3)$, $h^+_F=2$, all units of $F$ and all norms of units of $K$
totally positive or totally negative): the two signs agree to $6\cdot10^{-5}$.
Observation (not in N's note): the difference between sign patterns, and between shapes, is governed by
$\mathcal D_\upsilon$ with $\upsilon\ne1,\chi$, which is *regular* at $s=1$. So these differences are much smaller than the
$1/\log x$ corrections to the main term. The numerics show exactly this.

## 2. Lemma $\Theta$, Lemma 3.1, Lemma 3.2, Proposition R

- $\mathcal H=\ker(I_K\to G)$, contains principal ideals, is $\tau$-stable; $s$ is unique up to $U^1$; $\mathrm{rank}\,U^1=(e+2l+2s-1)-(e+l+s-1)=k$
  and $\mathrm{pos}$ is injective modulo roots of unity (at Euclidean places $|\sigma u|=1$ for $u\in U^1$). So $\Lambda$ is a full lattice.
- Lemma $\Theta$: $\xi\circ\Theta$ on principal ideals is $\alpha\mapsto\xi(\mathrm{pos}(\alpha/\tau\alpha))$, a continuous character of $(K\otimes\mathbb R)^\times$
  trivial on $O_K^\times$; any extension to $I_K$ is a Hecke Grössencharacter modulo (1) (this is Hecke's definition).
  $\psi\tilde\omega_\xi=N^{it}$ forces $\xi(2a)=1$ for all $a\in\mathbb R^k$, so $\xi=1$. Weyl. Right. Numerically (K1, 6022 primes):
  Weyl sums $h=1..6$ are $0.001$ to $0.014$, with $1/\sqrt{6022}=0.013$.
- (3.1): primes of $K$ not above split primes are $O(\sqrt x)$; each $\mathfrak p\in\mathcal P_W$ has exactly one prime with $\Theta\in W$. Right.
- Lemma 3.1: $f_{\mathbb Q}$ multiplicative, $f_{\mathbb Q}(p)\le g$, $f_{\mathbb Q}(p^j)\le\binom{j+g-1}{g-1}$; inert primes and primes of degree $\ge2$
  do not contribute to $f_{\mathbb Q}(p)$. The proof gives the exponent $\frac12+\mathrm{vol}(W)/|G|-o(1)$; the stated $\kappa_W$ is half of
  that. **Citation fix:** see §3.
- Lemma 3.2: correct; exhaustive check for $(N,k)$ up to $(9,1),(4,2),(2,3)$: 0 failures (`lemma32.log`).
- §3.2 geometry: the $4|G_N|$ sets $\pm W^\alpha_a$ are pairwise disjoint (first coordinate in four disjoint intervals at each grid
  point, also at 2-torsion points), so the $2|G_N|$ prime sets are disjoint. Right.
- Proposition R, the three points N asked about. (i) The prime of $K$ whose $\Theta$ is used is a prime dividing $\mathfrak B$: yes,
  and it lies in $\mathcal H$ because $\mathcal H$ is $\tau$-stable. (ii) Which of $\mathfrak P,\tau\mathfrak P$ divides $\mathfrak B$ is not ours to choose; this
  is exactly the map $\delta_\alpha(a)\in\{a,-a\}$. (iii) $\mathfrak B'$ is integral because $\mathfrak P^1_a\ne\mathfrak P^2_b$ lie over different primes of
  $F$ and both divide $\mathfrak B$. $d_1=d_0/(s_1s_2)\in\mathfrak a$, $N(d_1)=\nu$, $p(d_1)\equiv p(d_0)-\Theta(\mathfrak P^1_a)-\Theta(\mathfrak P^2_b)$, error
  $\le\frac1{2N}+2\eta=\frac1N$ per coordinate. Right. Random instances with adversarial signs: worst error $0.54/N$.
- Mechanism on explicit norms (K1, `theta.log`): for 25 values $\nu=N(d_0)$ I enumerated all integral ideals of norm
  $(\nu)$, a generator of each with norm exactly $\nu$, and its position. In every case: the fibre modulo $U^1$ has
  $\prod(v_{\mathfrak p}+1)$ elements over the split primes, all in $O_K$, and each position equals $p(d_0)+\sum\pm\Theta(\mathfrak P)$ to
  $10^{-20}$. Largest gap of the positions on $\mathbb R/\Lambda$: $0.33,0.24,0.12,0.071,0.043,0.023,0.016,0.0089,0.0046,0.0028,0.0014$
  for $2,3,\dots,12$ split primes.

## 3. Cited theorems: what was verified

| theorem | used in | status of the statement |
|---|---|---|
| (H) Hecke: $L(s,\omega)$ entire, $\ne0$ on $\mathrm{Re}\,s=1$ for Grössencharacters $\ne N^{it}$ | NC-A, $\Theta$ | from memory (standard; not opened) |
| (HP) prime ideal theorem with Grössencharacters | $\Theta$, (3.1) | from memory (Hecke 1920; follows from (H)) |
| (D) Delange | NC-A | as in C4, audited in R5 from memory |
| (N) Hasse norm theorem, local symbols | NC-A | from memory (standard) |
| (HT) Hall–Tenenbaum Theorem 01 | Lemma 3.1 | **N's wording is not Theorem 01.** A secondary source (arXiv:1404.6867, Lemma 2.1, quoting Hall–Tenenbaum Theorem 01) gives it as: if $\sum_{p\le z}f(p)\log p\le Bz$ and $\sum_{p,\nu\ge2}f(p^\nu)\log p^\nu/p^\nu\le A$ then $\sum_{n\le x}f(n)\le(A+B+1)\frac x{\log x}\sum_{n\le x}\frac{f(n)}n$. The $\lambda_1\lambda_2^\nu$ form is, from my memory, Theorem 00 (Halberstam–Richert). Lemma 3.1 follows from the verified form: $B\ll g$, $A<\infty$, and $\sum_{n\le y}f_{\mathbb Q}(n)/n\le\prod_{p\le y}\sum_jf_{\mathbb Q}(p^j)p^{-j}$. Book not opened. |
| Pontryagin extension, weak approximation | Lemma 2.2 | standard |

## 4. The constant of Theorem NC-B, recomputed from the definitions

$\mathrm{vol}\,\mathsf B=\pi^e\prod R^2\cdot4^l\prod RR'\cdot\pi^{2s}\prod(RR')^2$; $\mathrm{covol}\,\mathfrak a=2^{-(e+2s)}\sqrt{|d_K|}N\mathfrak a$; $|d_K|=d_F^2N\mathfrak d$.
Image of $2\mathsf B$: $X_\rho=4R^2$ (Euclidean), $4RR'$ (others); $x=4^e\prod R^2\cdot4^l\prod RR'\cdot16^s\prod(RR')^2$, so
$x/\mathrm{vol}\,\mathsf B=(4/\pi)^e(16/\pi^2)^s$. Then
$$\frac{2^l\beta(2\pi)^sx/(\sqrt{|d_F|}N\mathfrak a)}{\mathrm{vol}\,\mathsf B/\mathrm{covol}\,\mathfrak a}=2^l\beta\sqrt{|d_F|N\mathfrak d}\,\frac{(2\pi)^s(4/\pi)^e(16/\pi^2)^s}{2^{e+2s}}=\beta\sqrt{|d_F|N\mathfrak d}\Big(\frac2\pi\Big)^e2^l\Big(\frac8\pi\Big)^s,$$
and dividing by $m_K=\beta(\frac2\pi)^e2^{-l}(2\pi)^{-s}\sqrt{|d_F|N\mathfrak d}$ gives $4^l16^s$. Agrees with N. $\log x\sim\log n$.
Lower bound: (i) $\mathfrak a\cap2\mathsf B^-\subset M-M$; (ii) the window condition at a non-Euclidean place is $|p_\rho(d)-c_\rho|\le h_\rho$ with
$h_\rho\ge\varepsilon$ when $|\rho\nu|\le e^{-2\varepsilon}4R^-R'^-$; (iii) volume factor $e^{-2\varepsilon(l+2s)}$; exceptional $\nu$ by (3.2) and (2.3). All right.
Balancing the radii by a unit of $K$ (rank = number of places of $K$ minus 1) is legitimate and keeps $R_\sigma=R_{\bar\sigma}$.
Cross-check with N's data: at $R=30$, $x=16R^4$, N's 652 254 norms per sign give $1.0594$ in my normalisation; my
independent counts give $1.065$ at $x=2^{22}$ and $1.058$ at $2^{24}$. The two methods agree.

## 5. NK for non-CM $K/F$

D5 Lemma L and Theorem NK are statements about products of quadratic étale algebras over nonarchimedean local
fields; E6 Corollary 2.4 transfers them to $(\mathfrak a,\mathfrak m)$ by local scalings. I reread both proofs: no archimedean
place, no hypothesis on the signature. So the inequality $\mu_{\mathfrak m}(A-A)\ge|A|/|\mathfrak a/\mathfrak m\mathfrak a|$ holds for every
quadratic extension. What it does not give by itself: that $\mu_{\mathfrak m}$ is the limiting density of norms by local
type for non-CM fields. That is "NC-A with local conditions" plus P$_{\rm nc}$, both unwritten.

## 6. Numerics (`fields.log`, `count_K*.log`, `r0.log`, `analyse.log`)

Count of $\nu\in O_F\cap N(K^\times)$ in $\mathsf E(X,\varsigma)$, $X=(\sqrt xt,\sqrt x/t)$ (cube for K4), by `nfhilbert`. $h_K=1$ in all
four fields, so $G$ is trivial and this is exactly $N(O_K)$. Entries: count $\cdot\sqrt{\log x}\sqrt{d_F}/(\beta x)$; NC-A says $\to1$.

| field | $(e,l,s)$, $r$ | $\beta$ | $x=2^{16}$ | $2^{20}$ | $2^{24}$ | $x_{\max}$ | spread over shapes and signs at $x_{\max}$ | 3-term fit $c_\infty$ | 2-term fit |
|---|---|---|---|---|---|---|---|---|---|
| K1: $x^4-x^3-x^2-x+1$, $F=\mathbb Q(\sqrt{13})$ | (1,1,0), 1 | 0.69323 | 1.100 | 1.073 | 1.058 | 1.0554 ($2^{25}$) | $5\cdot10^{-5}$ (6 boxes) | 1.013 | 0.972 |
| K2: $x^4-2$, $F=\mathbb Q(\sqrt2)$ | (1,1,0), 1 | 1.00862 | 1.104 | 1.077 | 1.062 | 1.0587 ($2^{25}$) | $4\cdot10^{-5}$ (6 boxes) | 1.005 | 0.974 |
| K3: $x^4-3$, $F=\mathbb Q(\sqrt3)$, $h^+_F=2$, no unit of mixed sign | (1,1,0), 2 | 0.57685 | 1.133 | 1.099 | 1.078 | 1.0741 ($2^{25}$) | $6\cdot10^{-5}$ (6 boxes) | 1.002 | 0.963 |
| K4: $F$ cubic $d_F=4729$, $K=F(\sqrt{-y})$ unramified | (2,1,0), **0** | 2.27269 | 1.135 | 1.093 | 1.074 | 1.0643 ($2^{27}$) | $4\cdot10^{-5}$ (2 signs) | 1.09 (noisy) | 0.942 |

Shapes $t\in\{1,1.7,3\}$, both signs. Reading: (1) the ratio decreases to 1 like $1/\log x$; the limit is confirmed to
about 3%, not better (the two fits bracket 1). (2) The factor $2^{1-r}$ is confirmed for $r=0,1,2$: a wrong power of 2
would be a factor 2. In K4, without the factor 2 from $\mathrm{sgn}_E$ in $\beta$, the ratio would be $2.13$. (3) Equality of the two signs and
independence of the shape hold to $4$ to $6\cdot10^{-5}$ at $x_{\max}$, far below the $1/\log x$ term, in K3 too, where no unit
exchanges the signs. (4) Lattice counts agree with $x/\sqrt{d_F}$ to $10^{-5}$. `count_K3p.log` (the other real place of
$\mathbb Q(\sqrt3)$ as Euclidean) is identical to K3 by the Galois symmetry of $F$: not an independent test.

## 7. Status lines

- **NC-A**: proved given (H), (D), (N) and C4 Lemmas 3.3, 3.5, 3.7, 3.8 (reread here, signature-free). Statements of
  (H), (D), (N) from memory, not opened at source.
- **Lemma $\Theta$**: proved given (H), (HP); both from memory.
- **Lemma 3.1**: proved given (HP) and Hall–Tenenbaum Theorem 01 in the form quoted in §3 (verified in a secondary
  source only; N's wording should be replaced by it, or attributed to Theorem 00).
- **Lemma 3.2**: proved, elementary.
- **Proposition R**: proved given Lemma $\Theta$ and Lemma 3.1, hence given (H), (HP), (HT).
- **NC-B**: proved given NC-A and Proposition R, hence given (H), (HP), (D), (N), (HT). No rate.
- **NK non-CM**: proved (D5, local); its consequence for distances waits for P$_{\rm nc}$.

## 8. Fixes to make in N's note

1. §1 (HT): replace the statement by the verified form of Theorem 01 (or cite Theorem 00 for the $\lambda_1\lambda_2^\nu$ form) and
   add the one line $\sum_{n\le y}f(n)/n\le\prod_{p\le y}\sum_jf(p^j)p^{-j}$.
2. §2.2: add "$r=0$ forces $e$ even", and that for $e\ge2$ the remaining Euclidean sign characters are covered by (b).
3. §7: "3% below the limit" depends on normalising by $n$ and $\log n$; with $x$ and $\log x$ the same counts are 5 to 6%
   above. Say which. Add that sign and shape differences are not of Delange size but far smaller.
4. Optional: (2.3) exponent $e+l+s-1$; Lemma 3.1 exponent $\frac12+\mathrm{vol}(W)/|G|-o(1)$.

Not done: P$_{\rm nc}$, NC-A with local conditions, NC-F, E$_{\rm nc}$; no test with $s\ge1$ or $h_K>1$; N's "realised fraction"
table was not recomputed.
