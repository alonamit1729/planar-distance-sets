# R, phase 10: audit of `N-phase9-non-cm.md` (Theorem N9.2)

Auditor R, 19 Dec 2026. Object: `N-phase9-non-cm.md` with `../code/N/phase9/`; context `N-phase8-non-cm.md`, `JOURNAL.md`.
My scripts and logs: `../code/R/phase10/`. Every derivation below was redone by hand from the definitions; the
numerics use my own script (`chain.gp`), not N's.

## 0. Verdict

**Theorem N9.2 is correct as stated, and its written proof is complete.** I found no error in any lemma it uses.
The three places the author flagged (Lemma 9.4, Lemma 9.5, the Minkowski step of Prop. 9.7) are all right.
The theorem is a statement about the *defined* constant $m_K$ of phase 8 (1.1); it is unconditional (the three
"given" items are theorems). It says nothing about whether $m_K$ is the true constant of dense subsets: that is
MS$_{\rm nc}$, unwritten, and outside this audit's verdict.

Fixes needed are all outside the proof of N9.2 (§5): one wrong exponent and one loose step in the lower-bound half
of Prop. 9.1, and three wording points.

| statement | verdict |
|---|---|
| (1.1) $\Rightarrow$ (1.2) (phase 8), Lemma 9.3 / (2.1) | correct (algebra redone) |
| Phase 8 Lemma 1.1 ($R_K/R_F=2^{e-1+l+s}\mathrm{Reg}^1/\iota$) | correct (covolumes redone; checked with an independently computed $\iota$) |
| Lemma 9.4 (Chevalley without loss) | correct |
| (2.3) | correct |
| Lemma 9.5 (residue bound) | correct; constants $6/\pi$, $72/\pi^3$ exact; one harmless omission in the normalisation of $\xi_F$ |
| Lemma 9.6 | correct; sharp (ratio $1.000$ attained in my sample) |
| Prop. 9.7 | correct for all $s$ (author tested $s=0$ only; I tested $s=1$ too) |
| Theorem N9.2 | correct; constants recomputed |
| Corollary (18 signatures) | follows from N9.2 **plus phase 8 Theorems N1, N3**, whose status it inherits |
| List of open cases (§2.3, §4) | follows from the theorem as stated |
| Prop. 9.1 upper bound | sound, standard; tag "proved given a sieve" is honest |
| Prop. 9.1 lower bound | correct after fix (§5, items 1, 2); conditional on unwritten NC-A, as the file says |
| Claim 9.2 (limit $4^l16^sm_K$) | consistent with the definitions; a sketch, tagged as such |

Probabilities: **N9.2 true as stated: 0.97.** **Its written proof complete and correct, given the three cited
classical theorems: 0.93.** (The remaining doubt is an error I share with the author in the statement of
Chevalley's formula with archimedean ramification; the numerics make that unlikely: equality $h_K/h_F=\iota2^{r-1-l-s}$
occurs in every signature tested, so an off-by-one in any exponent would have shown as a violation.)

## 1. Line-by-line re-derivation

**Is $m_K$ the same quantity as in phase 8?** Yes. Phase 9 uses phase 8 (1.1):
$m_K=\beta^{\rm nc}_K(2/\pi)^e2^{-l}(2\pi)^{-s}\sqrt{|d_F|N\mathfrak d}$, $\beta^{\rm nc}_K=2^{1-r}\sqrt{L(1,\chi)E/(\pi\rho_F)}$. Sanity check of the
normalisation at $F=\mathbb Q$: $\mathbb Z[i]$ gives $\beta=0.7642$ (Landau–Ramanujan), $m=0.973$; $\mathbb Z[\omega]$ gives $\beta=0.6389$,
$m=0.7045$: the two thresholds of `JOURNAL.md`.

**(1.2).** $m_K^2=4^{1-r}\frac{L(1,\chi)E}{\pi\rho_F}(2/\pi)^{2e}4^{-l}(2\pi)^{-2s}|d_F|N\mathfrak d$. With $L(1,\chi)=\rho_K/\rho_F$,
$\rho_K=2^{2l}(2\pi)^{e+2s}h_KR_K/(w_K|d_F|\sqrt{N\mathfrak d})$: the powers $4^{\pm l}$, $(2\pi)^{\pm2s}$ cancel and $(2/\pi)^{2e}(2\pi)^e=(8/\pi)^e$.
Result: $m_K^2=\frac{4^{1-r}E\sqrt{N\mathfrak d}}{\pi}(8/\pi)^e\frac{h_KR_K}{w_K\rho_F^2}$. Correct. (I checked $|d_K|=d_F^2N\mathfrak d$ and the signature
$(2l,e+2s)$ of $K$ on every field of §3; the residue of $\zeta_K$ for $d_K=-507$ agrees with $\lim(s-1)\zeta_K(s)$ to 11 digits.)

**(2.1).** From $\rho_F=2^{e+l}(2\pi)^sh_FR_F/(2\sqrt{|d_F|})$: $h_F=2^{1-e-l}(2\pi)^{-s}\rho_F\sqrt{|d_F|}/R_F$, hence
$h_FR_K/\rho_F^2=2^{1-e-l}(2\pi)^{-s}\Psi_FR_K/R_F$, so $m_K^2=\frac2{\pi w_K}(4/\pi)^e2^{-l}(2\pi)^{-s}A\Psi_FR_K/R_F$. With Lemma 1.1,
$(4/\pi)^e2^{-l}(2\pi)^{-s}2^{e-1+l+s}=\frac12(8/\pi)^e\pi^{-s}$. Both forms correct.

**Phase 8 Lemma 1.1.** Redone. Symmetric part: the map $x\mapsto(2x_{\rm E};(x,x)_{\rm L};(x,x)_{\rm C})$ from the log space of $F$
(coordinates $n_\rho\log|\rho\,\cdot|$) has Gram matrix $\mathrm{diag}(4^{(e)},2^{(l+s)})$; on the trace-zero hyperplane its volume factor is
$2^e2^{(l+s)/2}\sqrt{(e/4+(l+s)/2)/(e+l+s)}$, which gives covolume $2^{e-1}2^{(l+s)/2}\sqrt{e+2l+2s}\,R_F$. Antisymmetric part:
$2^{(l+s)/2}\mathrm{Reg}^1$. The parts are orthogonal, $\mu_K\subset U^1$ (complex conjugation inverts roots of unity), so the index of
log lattices is $\iota$. Correct.

**Lemma 9.4.** Chevalley for cyclic $K/F$, ordinary class groups, product over all places:
$|\mathrm{Cl}_K^G|=h_F\prod_ve_v/([K:F][O_F^\times:O_F^\times\cap NK^\times])$, with $\prod_ve_v=2^{r+e}$ (the $e$ Euclidean real places become
complex; Lorentzian and complex places do not ramify). $[O_F^\times:(O_F^\times)^2]=2^{{\rm rank}+1}=2^{e+l+s}$. The map
$O_K^\times\to O_F^\times/(O_F^\times)^2$, $v\mapsto N(v)$, has kernel $O_F^\times U^1$ and image $N(O_K^\times)/(O_F^\times)^2$ (squares are norms), so that
image has order exactly $\iota$ and $[O_F^\times:O_F^\times\cap NK^\times]\le2^{e+l+s}/\iota$. Hence $h_K/h_F\ge2^{r+e-1}\iota/2^{e+l+s}=\iota2^{r-1-l-s}$, and
$A/\iota\ge2^{1-r-l-s}E\sqrt{N\mathfrak d}=2^{1-l-s}\prod t'(\mathfrak p)E_{\rm in}$. Correct. The bookkeeping is right.

**(2.3).** $\frac1{\pi w}(8/\pi)^e\pi^{-s}\cdot2^{1-l-s}=\frac2{\pi w}(8/\pi)^e2^{-l}(2\pi)^{-s}$. Correct. $t'(\mathfrak p)\ge1$: odd $\mathfrak p$:
$\sqrt N/(2(1-1/N))\ge1.299$ at $N=3$, increasing; $\mathfrak p\mid2$: exponent of $\mathfrak d$ at least 2, $t'\ge N/(2(1-1/N))\ge2$. An empty
product ($r=0$) is 1.

**Lemma 9.5.** With $\Lambda_F(s)=|d_F|^{s/2}\Gamma_{\mathbb R}(s)^{r_1}\Gamma_{\mathbb C}(s)^{r_2}\zeta_F(s)$, $\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)$. The file drops the
constant $2^{r_2}$; a constant factor changes neither the functional equation nor $\xi(1)\le\xi(2)$. So the flagged
normalisation is harmless. $\xi_F'/\xi_F(\sigma)=\sum_\varrho\mathrm{Re}(\sigma-\varrho)^{-1}$, each term $(\sigma-\beta)/|\sigma-\varrho|^2>0$ for $\sigma\ge1$, $\xi_F>0$ on $[1,\infty)$:
$\xi_F$ increases there. Values: $\xi_F(1)=\rho_F\sqrt{|d_F|}(2\pi)^{-r_2}$ ($\Gamma(\frac12)=\sqrt\pi$), $\xi_F(2)=2|d_F|\pi^{-r_1}(2\pi)^{-2r_2}\zeta_F(2)$. So
$\rho_F\le2\sqrt{|d_F|}\pi^{-r_1}(2\pi)^{-r_2}\zeta_F(2)$, $\Psi_F\ge\pi^{r_1}(2\pi)^{r_2}/(2\zeta_F(2))$, and with $\zeta_F(2)\le\zeta(2)^{r_1+2r_2}$ (Euler factors),
$\zeta(2)=\pi^2/6$: per real place $\pi\cdot6/\pi^2=6/\pi$, per complex place $2\pi\cdot36/\pi^4=72/\pi^3$. Constants and direction correct.
For $F=\mathbb Q$ the first inequality reads $1\le\pi/3$: the bound is within 5% of sharp there, which is a good test of the
constants.

**Lemma 9.6.** $u\in U^1$, $u^2\ne1$ gives $u\notin F$; $O_F[u]$ is free of rank 2 with discriminant $(u-u^{-1})^2$, which
$\mathfrak d$ divides. Local values: Euclidean $4\sin^2\vartheta$ ($\sigma\tau=\bar\sigma$ there); Lorentzian $4\sinh^2a$; complex
$|\mu-\mu^{-1}|^2\le(2\cosh a)^2$, entering $N_{F/\mathbb Q}$ squared. Square root of $|N_{F/\mathbb Q}x|\ge N\mathfrak d$ is the claim. Correct.

**Prop. 9.7.** $\mathrm{Reg}^1=2^s\mathrm{covol}(\Lambda)$. Body volume $(2S)^l/l!\cdot(2c)^s$. $\log\sinh$ is concave and increasing, so
$\prod2\sinh|a_\rho|\le(2\sinh(S/l))^l$ on the body (a zero coordinate makes the product 0). A nonzero point of $\Lambda$ is a
non-torsion $u$, in particular $u^2\ne1$. Minkowski: volume $\le2^{l+s}\mathrm{covol}(\Lambda)=2^l\mathrm{Reg}^1$, so
$\mathrm{Reg}^1\ge S^l(2c)^s/l!$, and $S\uparrow l\,\mathrm{arsinh}(\frac12(\kappa(2\cosh c)^{-2s})^{1/l})$. Correct, including the Minkowski step.

**Theorem N9.2.** $l\ge1\Rightarrow w_K=2$. Product of the three bounds:
$\frac1\pi(8/\pi)^e2^{-l}(2\pi)^{-s}\cdot\frac12(6/\pi)^{e+l}(72/\pi^3)^s\cdot(2c)^s(\dots)^l/l!=\frac1{2\pi}(48/\pi^2)^e(3/\pi)^l(72/\pi^4)^sc^s(\dots)^l/l!$ $=B$. Closed form
(`btable.log`): $\mathrm{arsinh}(\frac12)/\frac12=0.96242$; $\frac3\pi\mathrm{arsinh}\frac12=0.459523$; bracket $l^l0.4595^l/l!$: $0.4595,\ 0.4223,\ 0.4367,\ 0.4756,\dots$
(minimum at $l=2$, then increasing by Stirling); $0.42232/(2\pi)=0.067215$; $24/\pi^2=2.431708$; $\max_c\frac{72}{\pi^4}c/(2\cosh c)^2=0.082737$ at
$c=0.7717$. At $e=3s+3$: $0.067215\cdot14.3792\cdot1.18970^s\ge0.96650$, $\sqrt{\cdot}=0.98311$. Each further unit of $e$ multiplies by $2.43$. So
$m_K\ge0.983$. Correct. The totally real cases: $B(1,l,0)<0.9467$ exactly for $1\le l\le13$, $B(2,l,0)<0.9467$ exactly for
$1\le l\le8$ (recomputed to $l=2000$; $B(e,l+1,0)/B(e,l,0)\ge1.09$ for $3\le l\le3000$, and the closed form grows like $1.249^l/\sqrt l$);
$B(1,14,0)=0.968$, $B(2,9,0)=1.000$, both $\ge0.9665$, so "$m_K\ge0.983$" also holds in those two families.

## 2. Final statement

No correction is needed. The statement I certify:

> **Theorem N9.2.** Let $K$ be a conjugation-stable non-real number field, $F=K\cap\mathbb R$, with $e$ Euclidean, $l\ge1$
> Lorentzian and $s$ complex places of $F$, and let $m_K$ be defined by phase 8 (1.1). Then
> $$m_K^2\ \ge\ B(e,l,s)=\frac1{2\pi}\Big(\frac{48}{\pi^2}\Big)^e\Big(\frac3\pi\Big)^l\Big(\frac{72}{\pi^4}\Big)^s\sup_{c>0}\frac{c^s}{l!}\Big(l\,\mathrm{arsinh}\Big(\tfrac12\big(2^{-e}(2\cosh c)^{-2s}\big)^{1/l}\Big)\Big)^l\ \ge\ 0.0672\,(2.4317)^e(0.0827)^s .$$
> In particular $m_K\ge0.983$ if $e\ge3s+3$; and, for $s=0$, also if $e=2,\ l\ge9$ or $e=1,\ l\ge14$.
> Unconditional (class number formula, Chevalley's ambiguous class number formula, monotonicity of $\xi_F$ on $[1,\infty)$).

Slightly stronger, from the exact $B$ (`btable.log`): on the boundary $e=3s+3$ the minimum over $l$ is at $l=2$ and equals
$1.0327,\ 1.2411,\ 1.4768,\dots$ for $s=0,1,2,\dots$ (computed for $s\le8$, $l\le600$); so for $s=0$, $e\ge3$: $m_K\ge1.016$.
Suggested edit of the tag: replace "PROVED given …" by "PROVED (uses …)": nothing in the list is a hypothesis.

## 3. Numerics (`chain.gp`, `run[A-E].gp`, `summary.log`)

4924 pairs $(F,q)$, $K=F(\sqrt{-q})$, degree of $K$ from 4 to 12, 21 signatures; base fields are those of smallest
$|d_F|$ in each signature (13 real quadratic, 8 totally real cubic, 10 complex cubic, 10 totally real quartic, 10 quartic
with one complex place, 9 quintic in three signatures, 2 totally real sextic), $q$ over all small elements (coefficients in
$[-1,1]$ to $[-3,3]$). Different pairs can give the same $K$. **Class groups: certified with `bnfcertify` for degree of
$K\le6$ (1552 pairs); for degree 8, 10, 12 they are `bnfinit` values, correct under GRH.** $E$ truncated at primes
$\le5000$ (this lowers $m_K^2$, so the test of (2.3) is slightly stricter than the truth).

Differences from N's `check_ineq.gp`: (i) $\iota$ is computed directly as $2^{\rm rank}$ of the norm map
$O_K^\times\to O_F^\times/(O_F^\times)^2$ over $\mathbb F_2$; N's script *defines* $\iota$ by Lemma 1.1 and so tests that lemma only up to integrality;
(ii) $\mathrm{Reg}^1$ from chosen places above each non-Euclidean place, not from a Gram determinant; (iii) Lemma 9.5 split into its two
steps with $\zeta_F(2)$ computed; (iv) Lemma 9.6 tested directly on all combinations of a basis of $U^1$ with exponents in
$[-2,2]$; (v) Prop. 9.7 with $s\ge1$.

Each column is the extreme value over the signature; a link fails if "min" $<1$ or "max" $>1$.

| $(e,l,s)$ | pairs | L1.1 $\lvert\text{ratio}-1\rvert$ | 9.4: min $\frac{h_K/h_F}{\iota2^{r-1-l-s}}$ | (2.3): max rhs$/m_K^2$ | 9.5a: min $\Psi_F/\frac{\pi^{r_1}(2\pi)^{r_2}}{2\zeta_F(2)}$ | 9.5b: min of $\zeta$-step | 9.7: min $\mathrm{Reg}^1/$bound | 9.6: min lhs$/\kappa$ | min $m_K^2$ | $B$ | min $m_K^2/B$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| (1,0,1) | 600 | 0 | 1.00 | 0.9963 | 1.464 | 2.417 | n/a | n/a | 1.3339 | n/a | n/a |
| (1,0,2) | 135 | 0 | 1.00 | 0.9959 | 2.557 | 11.45 | n/a | n/a | 91.9 | n/a | n/a |
| (2,0,1) | 340 | 0 | 1.00 | 0.9970 | 2.014 | 6.235 | n/a | n/a | 11.03 | n/a | n/a |
| (3,0,1) | 5 | 0 | 1.00 | 0.9932 | 3.102 | 11.63 | n/a | n/a | 36069 | n/a | n/a |
| (1,1,0) | 472 | 0 | 1.00 | 0.9949 | 1.223 | 1.316 | 1.016 | 1.019 | 1.8990 | 0.1829 | 10.4 |
| (1,2,0) | 240 | 0 | 1.00 | 0.9951 | 1.606 | 2.438 | 1.814 | 1.006 | 12.69 | 0.1696 | 74.8 |
| (2,1,0) | 240 | 0 | 1.00 | 0.9970 | 1.606 | 2.438 | 1.127 | 1.136 | 12.43 | 0.4482 | 27.7 |
| (1,3,0) | 742 | 0 | 1.00 | 0.9969 | 2.339 | 5.333 | 2.253 | 1.000 | 204.7 | 0.1759 | 1163 |
| (2,2,0) | 484 | 0 | 1.00 | 0.9972 | 2.339 | 5.333 | 1.930 | 1.009 | 109.4 | 0.4204 | 260 |
| **(3,1,0)** | 340 | 5e-8 | 1.00 | 0.9962 | 2.339 | 5.333 | 1.073 | 1.507 | 111.2 | 1.0920 | 102 |
| (1,1,1) | 1011 | 0 | 1.00 | 0.9964 | 2.014 | 6.235 | 3.009 | 1.012 | 15.42 | 0.0153 | 1009 |
| (1,2,1) | 77 | 0 | 1.00 | 0.9971 | 3.023 | 11.54 | 7.008 | 1.004 | 253.6 | 0.0145 | 17481 |
| (2,1,1) | 53 | 0 | 1.00 | 0.9954 | 3.023 | 11.54 | 5.063 | 1.172 | 1019 | 0.0372 | 27413 |
| (1,4,0) | 42 | 0 | 1.00 | 0.9960 | 3.748 | 10.51 | 7.342 | 1.001 | 30059 | 0.1920 | 1.6e5 |
| (2,3,0) | 55 | 0 | 1.00 | 0.9964 | 3.748 | 10.51 | 4.428 | 1.050 | 57538 | 0.4394 | 1.3e5 |
| **(3,2,0)** | 31 | 0 | 1.00 | 0.9966 | 3.748 | 10.51 | 2.916 | 1.367 | 92898 | 1.0328 | 89952 |
| **(4,1,0)** | 7 | 0 | 1.00 | 0.9912 | 3.748 | 11.36 | 1.603 | 3.974 | 330496 | 2.6567 | 1.2e5 |
| (1,5,0), (2,4,0), **(3,3,0)**, **(4,2,0)** (degree 12, merged) | 19, 25, 5, 1 | 0 | 1.00 | 0.9968 | 6.038 | 19.44 | 6.410 | 1.000 | 7.1e5 | 0.2157 to 2.52 | 3.3e6 |

(Bold: inside the range of the theorem. The last row merges four signatures; `summary.log` has one line for each.)

Results.
- **No counterexample to any link.** The one line marked FAIL in `runB.log` ($d_F=1125$, $N\mathfrak d=11694080$) is Lemma 1.1 holding
  to $4.7\cdot10^{-8}$ instead of my tolerance $10^{-9}$: precision loss with large units, not a violation.
- Lemma 9.4 is attained with equality in every signature; (2.3) is within 0.3% to 0.9% of $m_K^2$ (the gap is $E_{\rm in}$) in
  every signature. So Lemma 9.4 and (2.3) are sharp and their exponents are confirmed, not merely consistent.
- Lemma 9.6 is attained (ratio $1.000$) and Prop. 9.7 nearly (1.016 at $F=\mathbb Q(\sqrt5)$, $N\mathfrak d=11$).
- Lemma 9.5 alone on 1499 polynomials of degree 1 to 5, all ten signatures, class groups certified (`residue.log`): no violation;
  smallest $\Psi_F/$bound: $1.047$ ($\mathbb Q$), $1.92$ ($\mathbb Q(\sqrt{-7})$), $2.23$ (real quadratic), $4.7$ and more in degree $\ge3$.
- The final inequality $m_K^2\ge B$ is never close: smallest ratio 10.4 (the quartic field $d_K=-507$), and $\ge100$ on the
  boundary $e=3$, $s=0$. The slack is in Lemma 9.5 (a factor 3 to 100) and in $\kappa\ge2^{-e}$.
- Not tested: the boundary with $s\ge1$ ($e\ge6$, degree of $K\ge18$): out of reach of `bnfinit` in this pass. The proof
  does not treat $s\ge1$ differently from $s=0$ except through Prop. 9.7, which I tested at $s=1$ (1141 pairs, ratio $\ge3.0$).

## 4. Open cases, and item 1

**Open cases (task 3).** The theorem covers $\{l\ge1,\ e\ge3s+3\}$ and, by exact values of $B$, further signatures with large $l$.
Its complement among non-CM signatures is $\{l=0\}$ (then $s\ge1$) and $\{l\ge1,\ e\le3s+2\}$ less those with $l\ge l_0(e,s)$:
as stated in §2.3 and §4 of the file. I reproduced $l_0$: $(e,s)=(2,0)$: 9; $(5,1)$: 7; $(8,2)$: 6; $(11,3)$: 5; $(14,4)$: 4.
For $s=0$: $e=1$, $l\le13$ and $e=2$, $l\le8$ are 21 signatures; phase 8 N1 removes $(1,1)$ and N3 removes $(1,2)$, $(2,1)$;
18 remain, $\{(1,l):3\le l\le13\}\cup\{(2,l):2\le l\le8\}$, degrees $2(e+l)$ from 8 to 28. Correct. For the threshold $0.783$:
$(1,l)$, $3\le l\le11$, $(2,l)$, $2\le l\le5$. Correct. **The count 18 depends on N1 and N3**; `JOURNAL.md` records that N3 has a
7% margin resting on a residue bound not re-derived. Lemma 9.5 does not replace that step (it is weaker than Louboutin at
large discriminant). The "finitely many fields per signature" clause is phase 8 Prop. N2, not audited here.

**Item 1 (task 4).**
- *Upper bound.* Sound. $|z-z'|^2=N(z-z')\in F$, so $D(M)\le\#N(\mathfrak a\cap2\mathsf B)$, a subset of $\mathfrak n_0\cap\mathsf E(2\mathsf B)$ whose elements have even
  valuation at every inert prime. For a balanced window the image box is balanced in $F\otimes\mathbb R$, ideal lattices have all
  successive minima $\asymp N\mathfrak q^{1/g}$, so lattice-point counts modulo $\prod\mathfrak p^2$ have a power-saving error, and a
  half-dimensional upper-bound sieve with $\sum_{\rm inert}N\mathfrak p^{-1}=\frac12\log\log z+O(1)$ gives $\ll V/\sqrt{\log V}$. Standard; not
  written out anywhere in the project. "PROVED given a sieve" is the right tag. **The conclusion "no power of $\log$ is
  gained" needs only this half.**
- *Lower bound.* The argument is right in structure and is conditional on NC-A, which is unwritten; the file says so in the
  proposition and in the table. Two repairs, §5 items 1, 2. `JOURNAL.md` l. 229 writes "$D(M)\asymp n/\sqrt{\log n}$" without
  the condition: it should read "$\ll$ proved given a sieve; $\gg$ given NC-A".
- *Limit constant.* $\mathrm{vol}\,\mathsf E(2\mathsf B)/\mathrm{vol}\,\mathsf B=(4/\pi)^e2^l(16/\pi)^s$ (checked), against the constants $(4/\pi)^e(1/2)^l(1/\pi)^s$ built
  into $m_K$: ratio $4^l16^s$. Also $\mathrm{covol}(\mathfrak a)/\mathrm{covol}_F(\mathfrak n_0)=2^{-e-s}\sqrt{|d_F|N\mathfrak d}$ (checked). So "full-box limit $4^l16^sm_K$,
  $m_K$ a lower-bound constant" is consistent with phase 8. It remains a sketch (needs NC-A, NC-F), and the file's own
  data (realised fraction $0.82$ at $n\approx10^6$) do not show the limit; the file says this.

## 5. Fixes (none affects Theorem N9.2)

1. Prop. 9.1, lower bound: the box $\mathsf E_\eta$ has volume $e^{-(l+2s)T_K}\mathrm{vol}\,\mathsf E(2\mathsf B)$, not $e^{-(l+s)T_K}$: at a complex place of $F$ the
   condition $|\rho\nu|\le e^{-T_K}4R_\sigma R_{\sigma\tau}$ shrinks a disc's radius, so its area by $e^{-2T_K}$. Only $c_1(K)$ changes.
2. Same proof: "$-o(n/\sqrt{\log n})$" for the elements within $C_K$ of the boundary is not justified as written (a norm could
   be realised only by boundary elements). Repair: impose $|\rho\nu|\le e^{-T_K}4(R_\sigma-C_K)(R_{\sigma\tau}-C_K)$ and
   $\rho\nu\le4(R_\sigma-C_K)^2$; then the unit $u$ puts $ud$ in the shrunken window, and the count is over a box of volume
   $(1-o(1))\mathrm{vol}\,\mathsf E_\eta$.
3. Lemma 9.5, proof: write $\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)$, or say that the constant $2^{r_2}$ is dropped.
4. Tag of Theorem N9.2 and table row 2: unconditional, not "given".
5. Corollary: say that it uses phase 8 N1, N3 and inherits their status.
6. `check_ineq.gp` computes $\iota$ from Lemma 1.1, so its "Lemma 9.4 holds" line was partly circular. With $\iota$ computed
   independently (my `chain.gp`) the lemma holds; no change to the mathematics.
7. `JOURNAL.md` l. 229: see §4.

## 6. Files (`../code/R/phase10/`)

- `chain.gp`: the chain, link by link, for one pair $(F,q)$; `run`: enumeration. `fields.gp`: base fields from `nflist`.
- `runA.gp` to `runE.gp` and logs: degree of $K$ 4 and 6 (certified); 8, totally real quartic $F$; 8, quartic $F$ with a
  complex place; 10; 12. Run: `gp -q -s 3G runX.gp < /dev/null`. Total time about 6 minutes.
- `summarize.py`, `summary.log`: the table of §3. `residue.gp`, `residue.log`: Lemma 9.5 alone, and the residue check.
- `btable.py`, `btable.log`: constants of the closed form, exact $B$ on and next to the boundary.
