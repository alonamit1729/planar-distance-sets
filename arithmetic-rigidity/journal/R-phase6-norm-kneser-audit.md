# Reviewer, phase 6: audit of D-phase5 (norm Kneser inequality, Theorem LG, Theorem P)

Written 19 Dec 2026. Scripts and logs: `../code/R/p6/` (list at the end; every number below is printed by one of
them). The reviewer's code is independent of `../code/D/` (not read before Part 1 was finished, and not reused).

## 0. Verdicts

| statement (D-phase5) | verdict |
|---|---|
| Lemma 1.1 ($\lambda(N(O_p))$, $\nu_p$, uniform fibres for nonsplit $p$) | CORRECT |
| Type sets $T(d)$, definition of $\mu_m$ | CORRECT (reproduced independently, incl. saturation check) |
| Theorem LG (a) local-global for $m$-typical $n$ | CORRECT (one sloppy sentence, §2.1) |
| Theorem LG (b) exceptional set | CORRECT (the stated rate is an upper bound, not the true rate) |
| Theorem LG (c), (d) equidistribution, density $=\mu_m(B)$ | CORRECT-AFTER-FIX (cosmetic: Delange for complex coefficients needs one sentence, §2.1) |
| Lemma L (two sets, one factor, min) | CORRECT |
| Theorem NK (induction, layer cake) and Cor. 3.1 | CORRECT. "$\ge\max$" is never used. |
| Two-set min on products | not proved by D (stated as conjecture); no violation in my tests either |
| **Theorem NK= (equality iff ideal coset), "any local factors"** | **WRONG as stated.** Counterexample: $\mathbb Z_2[\sqrt{-2}]$ (so $K=\mathbb Q(\sqrt{-2})$, one of the nine fields), $A=\{0,1\}$ mod 2 (the order $\mathbb Z[2\sqrt{-2}]$) and $A=\{0,1+\sqrt{-2}\}$ mod 2; double-checked by direct enumeration (§3). For $\mathbb Z[i]$, $\mathbb Z[\omega]$ and all factors whose norm-one units generate the local ring: remains PROOF-DRAFT, consistent with all exhaustive data. |
| Lemma L$_\infty$, Theorem NK$_\infty$ (constant $4/\pi$) | CORRECT |
| Theorem P, disc $\cap$ classes: $D(S_R)/\mathcal N(4R^2)\to\mu_m(A-A)\ge|A|/N(m)$, and $D(S)\ge(1-o(1))c_K|S|/\sqrt{\log|S|}$ | CORRECT (class number one) |
| Theorem P, "asymptotic equality iff $A$ is a coset of an ideal" | WRONG for $\mathbb Q(\sqrt{-2})$ (same counterexample; there the ratio is even $<1$ at every finite $R$ computed, tending to 1 from below); PROOF-DRAFT for the other eight fields |
| Theorem P, general windows: lower bound | PROOF-DRAFT, plausible; no error found |
| Theorem P, general windows: the two-sided formula $D(S_R)=(\Theta+o(1))\dots$ | CORRECT-AFTER-FIX: false for Jordan measurable windows in general (a window = disc plus a null segment); needs "closure version of $\Theta$ = interior version" as a hypothesis (§5) |
| §7 (bridge, ML1, ML2) | NOT-CHECKED (conditional/heuristic by D's own labels) |

## 1. Part 1: my own derivation and tests, before reading the proofs

### 1.1 By hand

$N(O_p)$: all of $\mathbb Z_p$ (split); $\{v_p \text{ even}\}\cup\{0\}$, Haar measure $p/(p+1)$ (inert); index-2 condition on the
unit part, measure $1/2$ (ramified; $\mathbb Z_2[i]$: unit part $\equiv1$ mod 4). That $\nu_p$ is the right measure:
the set of norms is closed under multiplication by $p$ (split, ramified) or $p^2$ (inert), so the valuation at $p$ has
weights $p^{-k}(1-1/p)$, resp. $p^{-2k}(1-p^{-2})$, and the unit part is equidistributed in the allowed classes.
For nonsplit $p$ the push-forward of Haar on $O_p$ under $N$ is exactly $\nu_p$, so $\nu_p(N(Z))\ge|Z|$ for every
$Z$ and NK (even with max, two sets) is trivial at one nonsplit prime. For split $p$ the push-forward has density
$(v+1)(1-1/p)$ against $\nu_p$, so this fails and NK has content. Equality for $A=\{0\}$ and ideals; I expected (and
found) that NK is the statement "ideal sublattices are the worst periodic sets".

LG by hand: the elements of norm $n$ are one orbit of (units) $\times$ (exchanges $\varpi\leftrightarrow\bar\varpi$ at split
primes); the exchanges at primes $q\nmid m$ multiply by $\bar\varpi/\varpi$, whose classes mod $m$ run over
$\{\bar c/c\}$; Hilbert 90 gives that locally the norm-one units are $\bar w/w$ with $w$ a unit except at the ramified
prime, where the extra element $\bar\pi/\pi$ is a global unit in each of the nine fields. So LG holds for $n$ with enough
split prime factors in the right ray classes, the exceptional set has relative density $(\log X)^{-\delta}$.
Theorem P then follows by: (i) every $d$ with $|d|\le2R-O(m)$ in a class of $A-A$ is a difference in $S$; (ii) regular
variation of $\mathcal N$.

### 1.2 Independent implementation of $\mu_m$ (`mu.py`)

Atoms of $N(O_p)$ at level $p^e$: ($v=k<2e$, unit part mod $p^{e}$, or mod $2^{e+2}$ for $p=2$) and the tail $v\ge2e$.
$T(x)=N(x+p^eO_p)$ by enumeration of all lifts mod $p^{2e+e'}$ (exact list of atoms met); that each $T(x)$ is a union of
atoms is checked with one more digit (`check_saturation`: True for $p^e=2,3,5,4$ in $\mathbb Z[i],\mathbb Z[\omega],\mathbb Z[\sqrt{-2}]$).
Weights agree with the hand values (`mu_selftest.log`).

### 1.3 Brute force for NK (`nk_test.py`; logs `nk_exh_small.log`, `nk_exh_m4.log`, `nk_exh_d2.log`, `nk_rand_*.log`)

- Exhaustive, all $A\ni0$: $m=2,3,4$ in $\mathbb Z[i]$, $\mathbb Z[\omega]$ and $\mathbb Z[\sqrt{-2}]$ ($N(m)\le16$; $m=3$ is split in
  $\mathbb Z[\sqrt{-2}]$): **no violation of NK**.
- Exhaustive two-set test, all pairs, $m=2,3$ in $\mathbb Z[i]$, $\mathbb Z[\omega]$: no violation of min (nor of max: these
  primes are nonsplit).
- Random + structured (subgroups, subgroups $\pm$ points, unions of two cosets) + hill climbing on the gap:
  $\mathbb Z[i]$, $m=5,6,10,13$ (20000 sets each), $15,25$ (4000); $\mathbb Z[\omega]$, $m=7,6,14,21,4$ (6000):
  **no violation of the one-set NK, no violation of two-set min** (also on products, where D does not prove it);
  two-set **max is violated** ($m=5$: 30 pairs, e.g. $X=\{(4,1)\}$, $Y$ = 6 points, $\mu=1/5<6/25$; also
  $\mathbb Z[\omega]$, $m=7,21$), as D says.
- Equality cases in the exhaustive runs: exactly the ideals for $\mathbb Z[i]$ ($m=2$: 3, $m=3$: 2, $m=4$: 5),
  $\mathbb Z[\omega]$ ($m=2$: 2, $m=3$: 3, $m=4$: 3) and $\mathbb Z[\sqrt{-2}]$, $m=3$ (4); but **not** for
  $\mathbb Z[\sqrt{-2}]$, $m=2$ (5 equality sets, 3 ideals) and $m=4$ (11 equality sets, 5 ideals). See §3.

### 1.4 Validation of $\mu_m$ against direct counting of norms (`direct.py`, logs `direct_*_1e7.log`)

For every $n\le10^7$ the exact set $C(n)$ of classes mod $m$ with an element of norm $n$ was enumerated and
compared with the local prediction $P(n)=\prod_pR_p(n)$, and for nine sets $A$ per modulus
"direct" $=\#\{n\le Y: C(n)\cap(A-A)\ne\emptyset\}/\mathcal N(Y)$ was compared with "local" (same with $P$) and $\mu_m(A-A)$.

- $C(n)\subset P(n)$ for every $n$ (asserted in the code), all moduli.
- Atom frequencies among norms $\le10^7$ agree with $\nu_m$ to $0.003$–$0.007$ (max over atoms).
- $\mathbb Z[i]$, $m=3,4,5$; $\mathbb Z[\omega]$, $m=7$: $C(n)=P(n)$ for **every** $n$ (the global units already give all norm-one
  classes), and direct $\to\mu$ visibly: $m=5$, $A=\{0,1\}$: $0.2576, 0.2470, 0.2442, 0.2430, 0.2423$ at
  $Y=10^3..10^7$ against $\mu=6/25$; $A=\mathbb Z\times5\mathbb Z$: $0.4393$ against $11/25$; $A=\{0\}$: $0.0453$ against $1/25$
  (this one converges like $1/\log$, it is $\mathcal N(Y/25)/\mathcal N(Y)$).
- $\mathbb Z[i]$, $m=6$: "local" agrees with $\mu$ ($0.4205$ vs $5/12$; $0.2466$ vs $1/4$) but "direct" is far away
  ($0.359$; $0.185$) and moves slowly: the exceptional set of LG is 12.3% of the norms at $10^7$ (14.2% at $10^3$).
  This is the slow $(\log X)^{-\delta}$ convergence, not an error: see 1.5.

### 1.5 LG mechanism test (`direct2.py`, `direct2.log`; $X=3\cdot10^6$)

$F(n)$: for every $g\in\{\bar c/c\}$ there is a split $q\mid n$, $q\nmid m$, with $\bar\varpi_q/\varpi_q\in g\cdot\{\bar\epsilon/\epsilon\}$ for the
prime element $\varpi_q$ dividing a fixed representative (one orientation only). Claim: $F(n)\Rightarrow C(n)=P(n)$.
Result: **0 mismatches among the norms satisfying $F$** for $\mathbb Z[i]$, $m=6,7,8,10,13,15$ and $\mathbb Z[\omega]$,
$m=4,5,6,13,14$ (186575, 398, 183693, 132678, 0, 0; 141522, 140249, 11528, 41, 0 norms satisfy $F$).
(My first version of $F$ wrongly allowed both orientations of each prime and produced 42493 "mismatches" for
$\mathbb Z[\omega]$, $m=6$: `direct2_v1_buggyF.log`. The orientation matters; D's definition of "$m$-typical" (two primes
per pair $\{g,g^{-1}\}$) handles it correctly.)
Share of norms with $C(n)\ne P(n)$ at $3\cdot10^6$: $m=6$: 0.125; $m=7$: 0.273; $m=13$: 0.662; $m=15$: 0.742
($\mathbb Z[i]$); 0.323, 0.325, 0.553 for $\mathbb Z[\omega]$, $m=6,13,14$; all decreasing, very slowly.
**The limit in LG(d) and in Theorem P is numerically out of reach for $m\ge6$.** This is what D states too.

### 1.6 Theorem P (`thmP.py`, `thmP.log`; $\mathbb Z[i]$, exact $D(S)$ by FFT, $R\le800$)

20 sets ($m=3,4,5,6$). $D(S)/U\to1$ ($U$ = norms $\le4R^2$ with a representative in $A-A$): 0.9997 at $R=800$,
confirming the boundary argument. Ratio $D(S)/D(\text{disc with }|S|\text{ points})$: exactly 1.0000 for $A=\{0\}$;
otherwise increasing in $R$ towards the predicted limit and below it, e.g. $m=5$, $A=\mathbb Z\times5\mathbb Z$:
$1.994, 2.022, 2.043, 2.059$ (limit 2.2); $m=3$, $A=\{0,1\}$: $2.308,\dots,2.376$ (limit 2.5); $m=6$, $A=\{0,1\}$:
$2.62,\dots,2.92$ (limit 4.5, slow as expected). No ratio below 1 in $\mathbb Z[i]$.

## 2. Part 2: line-by-line audit

### 2.1 Theorem LG

(a) Correct. Checked: the orbit description; the choice of $z_0'$ with one prime oriented for $g$ and one for $g^{-1}$
(so that a *single* exchange gives $g$; no "generation" is needed, since every element of $U_m$ is a single $\bar c/c$);
$O_p^1 \bmod p^k=U_{p^k}$ for unramified $p$ (Hilbert 90 with $w$ a unit); at the ramified prime the extra class
$\bar\pi/\pi$ ($-1$, or $-i$ for $1+i$) is a global unit that lies in $U_{p'^{k'}}$ at the other primes, so
$O^\times U_m=\prod_p(O_p^1 \bmod p^k)$; the independence of the choices $\zeta_p$ at different $p\mid m$.
Sloppy sentence: "$\{x\in O_p:N(x)=n\}=\zeta_p z_0'O_p^1$" should read $(\prod_{p'\mid m}\zeta_{p'})z_0'O_p^1$ (as written the
norms do not match); the parenthesis at the end of the proof says the right thing.
Needs exactly one ramified prime, or a global unit for each: true for the nine fields, as D says.

(b) Correct. Inputs: $\mathcal P_g$ is a union of Frobenius classes of $K(m)/\mathbb Q$ (Galois because $m$ is rational);
$\sum_{q\in\mathcal P_g}q^{-s}=\alpha_g\log\frac1{s-1}+$holomorphic on $\mathrm{Re}\,s\ge1$ (Hecke $L$-functions of ray class
characters, non-vanishing on the line: citable, Hecke 1917/1920, or any text on Chebotarev via $L$-functions);
Delange's Tauberian theorem (Delange 1954; Tenenbaum, *Introduction to analytic and probabilistic number theory*,
II.7). I checked the sums over $s$ (squarefull) and $q$; they need the uniform bound
$\#\{a\le Y\}\ll Y(\log 2Y)^{-1/2-\alpha}$ for all $Y\ge1$, and $\sum_{q\le Y}q^{-1}(\log(2Y/q))^{-\beta}\ll(\log Y)^{-\beta}\log\log Y$,
both fine. Densities $\alpha_g\in\{1/(2u_m),1/u_m\}$: correct.
Remark: the rate $(\log X)^{-1/(2u_m)}$ is what the *typical* set gives; the true failure set of LG is smaller (it is
governed by coverage, e.g. all $\bar\varpi/\varpi$ in a subgroup of index $\ell$: $(\log X)^{-(1-1/\ell)/2}$, with constants
depending on $m$). Irrelevant for the theorem; the text should say "at most".

(c) Correct in substance. Two small points. (i) Delange's theorem is for nonnegative coefficients; for
$\psi(n)1_{\mathcal N}(n)$ apply it to $1_{\mathcal N}(n)(1+\mathrm{Re}(\theta\psi(n)))\ge0$, $|\theta|=1$ (series of the form
$(s-1)^{-1/2}g+h$), or cite the classical results directly: Prachar, Math. Nachr. 10 (1953) for $a^2+b^2$ in
progressions; Rieger (1965); Odoni for norm forms. (ii) The Euler product displayed omits the ramified prime when it
does not divide $M$ (it belongs in $H_\psi$). The identification "reduced classes that are norms = $\chi_K=1$" is right
because each of the nine fields has one ramified prime. My numerics: atom frequencies vs $\nu_m$ within 0.007 at $10^7$.

(d) follows.

### 2.2 Lemma L and Theorem NK

Lemma L. Nonsplit: $\nu(N(Z))=|N^{-1}N(Z)|\ge|Z|$, fine. Split: checked the rescaling ($N(X-Y)=\varpi^jN(X'-Y')$,
both sides scale by $q^j$), finiteness of the set of fibres, the two cases (a unit difference $x^*-x'$ gives
$N(X-Y)\supset(x^*-x')(X_{x^*}-y')$ of measure $|X_{x^*}|\ge|X|$; symmetric), and the contradiction with $j=0$.
Correct. It proves "$\ge|X|$ or $\ge|Y|$", i.e. min.

Theorem NK. The induction hypothesis is the **one-set** statement on the old product $G_1$; the two-set min
statement is used **only for the single new factor** (Lemma L). Checked: the decomposition of $N(X-X)$; the section
bound by $m(s)$ (finitely many fibre sizes, so the sup is a max); $\{m\ge\tau\}=N_1(A_\tau-A_\tau)$ exactly; $A_\tau$ compact
open; $m$ is a simple function, all sets compact, Fubini applies; layer cake
$\int m\,d\nu_1=\int_0^1\nu_1(N_1(A_\tau-A_\tau))d\tau\ge\int_0^1|A_\tau|d\tau=|X|$. **Correct, and stable**: nothing about two sets on
products is needed, and "$\ge\max$" is not used anywhere (in the nonsplit case of Lemma L the stronger max bound is
true and only min is used afterwards). The proof works for any finite product of local factors (same prime repeated
allowed), as claimed; Lemma 1.1 over a general local field is fine (index of $N(O_w^\times)$ is the ramification index).

### 2.3 Theorem NK= (equality): WRONG as stated

The step "the norm-one units generate $\Lambda_i$ as an algebra (… in general $a+\sqrt{-d}$ with $a^2=1-d$)" fails for
$\Lambda=\mathbb Z_2[\sqrt{-2}]$: $a^2=-1$ has no solution in $\mathbb Z_2$; indeed $a^2+2b^2=1$ forces $b$ even, so
$\Lambda^1\subset R:=\mathbb Z_2+2\sqrt{-2}\,\mathbb Z_2$, and $H=R$ satisfies $N^{-1}(N(H))=H$ (elements with $b$ odd have norm
$\equiv3$ mod 8 or $\equiv2$ mod 4; elements of $R$ have norm $\equiv1$ mod 8 or $\equiv0$ mod 4). So $\nu(N(H-H))=|H|=1/2$
and $H$ is not an ideal.

**Counterexample (global form).** $K=\mathbb Q(\sqrt{-2})$ (class number one), $m=2$, $A=\{0,1\}$:
$S=\{a+b\sqrt{-2}: b \text{ even}\}=\mathbb Z[2\sqrt{-2}]$, norm form $x^2+8y^2$. Exactly: $n$ is represented iff
($n$ odd, $n\in\mathcal N$, $n\equiv1$ mod 8) or ($4\mid n$, $n/4\in\mathcal N$); density among norms $1/4+1/4=1/2=|A|/N(m)$.
Same for $A=\{0,1+\sqrt{-2}\}$ (form $3x^2+4xy+4y^2$, the other class of discriminant $-32$; one class per genus).
Checks: (1) `nk_exh_d2.log` (my $\mu_m$): equality sets mod 2 are $\{0\},\{0,\sqrt{-2}\},\{0,1\},\{0,1+\sqrt{-2}\}$, all;
mod 4: 11 equality sets, 5 ideals. (2) `sqrt2_counterexample.log`, direct enumeration to $10^7$: share of norms
represented by $x^2+8y^2$: $0.5154, 0.5106, 0.5082, 0.5067$ at $10^4..10^7$; by $3x^2+4xy+4y^2$: $0.5145,\dots,0.5066$;
by the ideal $(\sqrt{-2})$: $0.5249,\dots,0.5123$ (limit 1/2 for all three). (3) Exact $D(S)$ by FFT, $S$ = disc $\cap$ classes,
against the disc of $\mathbb Z[\sqrt{-2}]$ with the same number of points, $R=100,200,400,800$:
order: **0.9827, 0.9849, 0.9865, 0.9879**; $a\equiv b$: 0.9822, 0.9841, 0.9864, 0.9878; ideal: 1.0000.

So in $\mathbb Z[\sqrt{-2}]$ a non-ideal periodic set ties the disc asymptotically and has **fewer** distances than
the disc with the same number of points at every $R$ computed (ratio $1-c/\log R$: from the exact formula the count
is $\frac12(\mathcal N(X)-\mathcal N(X/2))+\mathcal N(X/4)$ against $\mathcal N(X/2)$, and $\mathcal N(X)/X$ is decreasing and convex in $\log X$).
This contradicts "equality iff ideal coset" in Theorem NK=, in item 2 and 4 of the summary, in Theorem P and in
"the only asymptotic ties are discs in ideal cosets" (§5, §7.4) for this field, and the remark "nothing below ratio 1".
It does not touch NK itself, nor $\mathbb Z[i]$, $\mathbb Z[\omega]$.

**Fix.** State NK= as: equality iff $X$ is a coset of an open subgroup $H$ with $\nu(N(H))=|H|$; for nonsplit factors
this means $H=N^{-1}(N(H))$, and $H$ is an ideal **provided each nonsplit $\Lambda_i$ is generated as a $\mathbb Z_p$-algebra by
its norm-one units** (true for inert factors, odd ramified factors, $\mathbb Z_2[i]$; false for $\mathbb Z_2[\sqrt{-2}]$).
For local fields $F_v\ne\mathbb Q_p$ the argument also needs $H$ to be an $\mathfrak o$-module, which "closed subgroup" does
not give; restrict the equality statement to $F_v=\mathbb Q_p$ or add an argument. In Theorem P say "for the fields other
than $\mathbb Q(\sqrt{-2})$" (and keep the tag PROOF-DRAFT), and say that the $o(1)$ can be negative.
The rest of the draft (adding a split factor) I read once: the outline is reasonable, the "a.e. $s$" step needs
"$N_1$ of a nonempty open set has positive $\nu_1$-measure" (true), and the one-factor split equality case is only
sketched. Status: PROOF-DRAFT, not verified by me; no counterexample among split/inert/$\mathbb Z_2[i]$/$\mathbb Z_3[\omega]$ factors in
my exhaustive runs or D's.

### 2.4 Archimedean version

Lemma L$_\infty$: $|\cdot|^2$ pushes area to $\pi\cdot$Lebesgue, so $\mathrm{Leb}^*(|Z|^2)\ge\mathrm{area}^*(Z)/\pi$; Brunn–Minkowski
(with outer measure, or for compact subsets); $(\sqrt a+\sqrt b)^2\ge4\min(a,b)$. Correct; $4/\pi$ is attained by discs.
Theorem NK$_\infty$: here the new factor is $\mathbb C$ (two-set Lemma L$_\infty$) and the old one is $G$ (one-set Theorem NK), which
is the order the induction needs. Layer cake over $\tau\in(0,\infty)$; $A_\tau$ is compact open because the fibres depend
on $a$ mod a level. Correct.

### 2.5 Theorem P

Disc $\cap$ classes. Upper bound: $n\le4R^2$ and $R(n)\cap(A-A)\ne\emptyset$. Lower bound: for $d\equiv a-a'$,
$|d|\le2R-O(m)$, take $z\equiv a$ within $O(m)$ of $d/2$; the norms in $(4R^2-O(mR),4R^2]$ are $O(mR)$. So
$D(S_R)=(\mu_m(A-A)+o(1))\mathcal N(4R^2)$ by LG(d) (numerically $D/U=0.9997$ at $R=800$). The disc with $|S_R|$ points has
radius$^2$ $\sim R^2|A|/N(m)$ and $\mathcal N$ is regularly varying, so the ratio tends to $\mu_m(A-A)N(m)/|A|\ge1$.
Constants: $c_K=4A_Kb_K/\pi$, $0.9730$ and $0.7045$: recomputed, correct; $\log|S_R|\sim2\log R$. Correct.
Convergence: error $\ll(\log R)^{-\delta}$ and, in the equality-type cases, a second-order term of relative size
$1/\log R$ whose sign is not controlled (negative in the $\mathbb Z[\sqrt{-2}]$ example).

General windows. (i) Lower bound: draft step (primes in the kernel class $\varpi\equiv1$ mod $m$ with
$\arg(\bar\varpi/\varpi)\in(\eta/2,\eta)$, Hecke equidistribution in ray classes and sectors, citable): plausible, the primes
used for rotation must be distinct from those used to reach the class, which the modified definition of typical
provides. Not verified in detail. (ii) **The two-sided formula is false as stated.** The upper bound uses closures
of the windows, the lower bound interiors, and for a Jordan measurable window these give different $\Theta$:
$W$ = a disc plus a segment on the real axis far from the disc is Jordan measurable, the segment carries $\asymp R$
lattice points, and their differences with the disc fill a region of area $\asymp R^2$, i.e. give
$\asymp R^2/\sqrt{\log R}$ distances not counted in $\Theta$. Fix: keep the lower bound (and hence the inequality
$D\ge(1-o(1))c_K|S|/\sqrt{\log|S|}$, unaffected since $|S_R|$ only sees area) for Jordan measurable windows, and state the
formula $D=(\Theta+o(1))\dots$ under the hypothesis that the closure version and the interior version of the set in
$\Theta$ have the same measure (e.g. finite unions of convex or piecewise smooth domains).

## 3. Part 3: literature

Searched 19 Dec 2026 (WebSearch, alphaXiv full text, OpenAlex). What exists:

- **Lattices (the case "A is a subgroup") is classical, and confirms the measure and the counterexample.**
  P. Bernays, Dissertation, Göttingen 1912: the number of $n\le x$ represented by a primitive positive definite form
  $f$ of discriminant $D$ is $\sim C(f)x/\sqrt{\log x}$, $C(f)$ depending only on $D$. Explicit constant:
  P. Moree, R. Osburn, *Two-dimensional lattices with few distances*, Enseign. Math. 52 (2006), arXiv:math/0604163,
  Theorem 4 with (2.8), (2.11) (after James 1938, Pall 1943, Kaplan–Williams 2002, Sun–Williams 2006); their
  Theorem 1: among all planar lattices of covolume 1 the hexagonal one has asymptotically the fewest distances, and
  the "Erdős number" $E(D)=\sqrt{|D|}\,C(D)/2$ depends only on $D$. Their table of $b_n=C(X^2+nY^2)$ (from Shanks–Schmid,
  Math. Comp. 20 (1966)) [SOURCE-CLAIM, read in the arXiv text] gives
  $b_8/b_2=0.4364437790654573/0.8728875581309146=1/2$ exactly: **$E(-32)=E(-8)$, the tie of §2.3, is in the
  literature** (not stated there as a tie). The same table checks my $\mu_m$ for sublattices of $\mathbb Z[i]$, $\mathbb Z[\omega]$:
  $b_4/b_1=0.7500$ ($\mu_2(\mathbb Z\times2\mathbb Z)=3/4$), $b_9/b_1=0.5556$ ($5/9$), $b_{16}/b_1=0.4375$ ($7/16$, value in `thmP.log`),
  $b_{12}/b_3=0.6250$, $b_{27}/b_3=0.7778$.
  So for a sublattice $\Lambda\subset O$ of index $k$, NK is the inequality $C(\Lambda)\ge C(O)/k$, i.e. "$E$ does not decrease
  on passing to a sublattice", which can be read off from the Bernays–Moree–Osburn formula; I did not find it
  stated. The paper should cite Bernays and Moree–Osburn for the lattice case and say that NK extends it from
  sublattices to arbitrary unions of cosets.
- **Unions of cosets / periodic sets: nothing found** on distinct distances or represented norms (searches:
  "distinct distances periodic subset lattice", "union of cosets", "image of difference set under norm",
  "Kneser/Macbeath/Kemperman quadratic form"). The Kneser-type literature is about $\mu(A+B)$ itself
  (Kneser 1956, Macbeath 1953, Kemperman 1964; inverse theorems: Griesmer, *An inverse theorem for an inequality of
  Kneser*, arXiv:1711.04337; Tao; Christ–Iliopoulou; Jing–Tran, *A Cauchy–Davenport theorem for locally compact
  groups*, arXiv:2106.02924); none treats the image of a difference set under a multiplicative/quadratic map.
- **Distance sets over finite rings** (nearest neighbours, threshold results, not sharp density inequalities):
  Covert–Iosevich–Pakianathan, *Geometric configurations in the ring of integers modulo $p^\ell$*, Indiana Univ. Math. J.
  61 (2012); Covert, J. Math. Anal. Appl. 2015 ($\mathbb Z_q^d$, odd $q$); Lichtin, *Distance and sum–product problems over
  finite p-adic rings*, Proc. LMS 2018; Pham–Xue, *On the distance problem over finite p-adic rings*, arXiv:2405.07325.
  They prove "$|E|$ large $\Rightarrow$ all (unit) distances"; the split case of Lemma L is a sharp small-set statement
  of a different kind. A 2026 preprint claims an "ideal-theoretic rigidity" inverse theorem in $\mathbb Z_n^d$
  (arXiv:2602.06891; arguments sketchy, not to be relied on).
- **Dense subsets of $\mathbb Z^d$**: Magyar, Israel J. Math. 164 (2008) ($d\ge5$, all large multiples of a fixed $q^2$ are
  distances); Lyall–Magyar 2020; Palsson–Wang, arXiv:2610.10665 (dimension-type bounds, $d=2$ only at the level of
  exponents). Nothing on the constant in $d=2$.
- **Related local-to-global use of split primes for norm forms**: Croot–Mao–Pohoata–Sheffer–Yip, *A combinatorial
  large sieve for Sidon sets, distances, and norm forms*, arXiv:2606.17487 (upper bounds for sets with bounded
  multiplicity of $N(a-b)$; different question, same mechanism: $N\equiv0$ splits into lines modulo split primes).

Conclusion: Theorem NK for general periodic sets and the layer-cake induction appear to be new; the lattice case and
all constants are classical and should be cited; the equality discussion must take the tie $E(-8)=E(-32)$ into account.

## 4. Things to carry into the paper

1. NK, LG, NK$_\infty$ and Theorem P (disc $\cap$ classes, class number one) stand.
2. Remove "equality iff ideal coset" as a general statement; exclude $\mathbb Q(\sqrt{-2})$ (2-adic factor $\mathbb Z_2[\sqrt{-2}]$);
   keep it as a draft for the other fields. Say that the ratio to the disc can be below 1 at finite $R$.
3. General windows: lower bound only, or add the closure hypothesis.
4. LG(c): one sentence on Delange with complex coefficients, or cite Prachar/Rieger/Odoni.
5. Cite Bernays and Moree–Osburn; check NK against their table in the text (a strong independent check).
6. Numerics cannot confirm the limits for $m\ge6$ (exceptional set of LG: 12% to 74% of the norms at $3\cdot10^6$).

## 5. Files (`../code/R/p6/`)

| file | content |
|---|---|
| `mu.py`, `mu_selftest*.log` | local atoms, $T(x)$ by lifting, $\nu_p$, $\mu_m$; saturation check; fields $d=1,2,3$ |
| `nk_test.py`, `nk_exh_small.log`, `nk_exh_m4.log`, `nk_exh_d2.log`, `nk_rand_d1_a.log`, `nk_rand_d1_b.log`, `nk_rand_d3.log` | exhaustive and random/adversarial tests of NK, two-set min and max, equality cases |
| `direct.py`, `direct_*_1e7.log`, `direct_d1_m3_1e6.log` | exact class sets $C(n)$ for $n\le10^7$ vs local prediction; direct density vs $\mu_m$ |
| `direct2.py`, `direct2.log`, `direct2_v1_buggyF.log` | LG mechanism (coverage condition $F$), any $m$; first log is from my own wrong version of $F$ |
| `thmP.py`, `thmP.log` | exact $D(S)$ by FFT, 20 periodic sets in $\mathbb Z[i]$, $R\le800$ |
| `sqrt2_counterexample.py`, `sqrt2_counterexample.log` | the $\mathbb Z[\sqrt{-2}]$ equality counterexample by direct enumeration |
