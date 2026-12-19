# Reviewer, phase 5: audit of `C-phase4-cK-theorem.md` (Theorems A, B, C for $c_K$)

Written 19 Dec 2026. Scripts and logs: `../code/R/p5/` (list in §6). Nothing was changed in C's files.

## 0. Verdict

| Item | Verdict |
|---|---|
| Theorem A (norms in boxes, $\beta_K$) | **CORRECT** given (H), (D), (N). Formula re-derived independently before reading; proof read line by line; confirmed by brute force ($g=1$: $D=-20,-23,-56$ to $10^8$; $g=2$: five quartic fields to $x=10^6$, three to $10^7$). |
| Theorem B (distances, $c_K$) | **CORRECT** given Theorem A. Factor $4^g$, covolume $2^{-g}\sqrt{|d_K|}N\mathfrak a$, "no balance condition": all right. |
| Theorem C ($c_K\ge1.066$) | **CORRECT** given (L1), (L2), (Ch) and nine computed cyclotomic values (all nine recomputed independently). No finite enumeration of fields is used, so there is no completeness question. |
| Lemmas 3.1–3.8, 4.1–4.2, 5.1–5.3 | all **CORRECT** (details §2–§4) |

No error found. What I do report (§5): one **caveat on finite-$n$ meaning** (when the group $G$ of §3.5 is
nontrivial, $D\sqrt{\log n}/n$ is 15–30% below $c_K$ at every reachable $n$: convergence like
$(\log n)^{-1/3}\log\log n$), citations that remain unverified at source, and small wording points.

## 1. Part 1: independent derivation, done before reading the proofs

**Shape of $\beta_K$.** Ideals of $F$ that are norms of integral ideals of $K$ are exactly those with even
valuation at inert primes (set $S$). $\sum_{\mathfrak m\in S}N\mathfrak m^{-s}=\prod_{\rm split,ram}(1-N^{-s})^{-1}\prod_{\rm inert}(1-N^{-2s})^{-1}$,
and $\zeta_FL(\chi)=\prod_{\rm split}(1-N^{-s})^{-2}\prod_{\rm inert}(1-N^{-2s})^{-1}\prod_{\rm ram}(1-N^{-s})^{-1}$, so the series is
$\sqrt{\zeta_F(s)L(s,\chi)}\cdot\prod_{\rm inert}(1-N^{-2s})^{-1/2}\prod_{\rm ram}(1-N^{-s})^{-1/2}$: density of $S$
among ideals $=\sqrt{L(1,\chi)E/(\pi\rho_F)}/\sqrt{\log x}$, with $E$ **inside** the square root, as C has it.
Elements: $\delta\gg0$ in $\mathfrak n_0=N_{K/F}\mathfrak a$ is a norm from $K^\times$ iff $\delta\mathfrak n_0^{-1}\in S$ and the $r$
ramified norm-residue symbols are $1$ (Hasse); the product formula makes one of the $r$ conditions automatic:
factor $2^{-(r-1)}$. For $r=0$ the factor $2$ is real: $\chi$ is then a character of the narrow class group, trivial
on $S$, so $S$ lives in half of the narrow classes and is twice as dense there (confirmed: $\mathbb Q(\zeta_{12})$,
ratio to prediction $1.06$ at $x=10^7$ with the factor 2; it would be $2.1$ without).
Lattice $\mathfrak n_0\subset\mathbb R^g$ has covolume $\sqrt{d_F}\,N_{K/\mathbb Q}\mathfrak a$: **the dependence on $\mathfrak a$ in the
statement is right** provided $N\mathfrak a$ is the absolute norm from $K$ (C says so). Checks: $\mathbb Q(i)$ gives
$\sqrt{\tfrac12\prod_{p\equiv3(4)}(1-p^{-2})^{-1}}=0.76422$ (Landau–Ramanujan); $\mathfrak a=(2,1+\sqrt{-5})$: norms are
$2\cdot$(values of $2x^2+2xy+3y^2$), count to $10^8$: $13\,054\,732$ against $13\,054\,893$ for $x^2+5y^2$.

**Norms of elements versus norms of ideals** (the place where I expected an error). Two ideals of $K$ with the
same relative norm differ by an ideal of norm 1, i.e. by $\mathfrak c/\bar{\mathfrak c}$; so $\mathfrak m\in S$ fixes
the class of $\mathfrak B$ only modulo $\mathrm{Cl}_K^{1-c}$, and once $\mathfrak m$ has enough split prime factors in the
right classes every class of the coset occurs. So the leading constant is the same for every $\mathfrak a$ (Bernays
for $g=1$), and the class group enters only (a) through the genus factor, which is the $2^{1-r}$ above, and
(b) through an exceptional set of relative size a negative power of $\log x$. C's Lemmas 3.7–3.8 are exactly
this. My expectation and C's statement agree.

**Numerics** (`g1_brute.py`, logs `g1_brute_*.log`, `beta_g1.log`, `g1_exceptions_23.log`), all integers $\le10^8$:

| $D$ | class group, genera | exact check | $\beta_K$ (formula) | data |
|---|---|---|---|---|
| $-20$ | $\mathbb Z/2$, 2 genera | union of forms $=S$ exactly | $0.53518$ | $x^2+5y^2$: $0.56031$ at $10^8$, fit in $1/\log$ (deg 2): $0.5366$; $2x^2+2xy+3y^2$: $0.5368$ |
| $-23$ | $\mathbb Z/3$, 1 genus | union $=S$ exactly | $0.84151$ | all of $S$: $0.87190$ at $10^8$, fit $0.8429$. Principal form: $0.678$ at $10^8$ (rising: $0.6753,0.6764,0.6783$ at $10^6,10^7,10^8$); $2x^2+xy+3y^2$: $0.815$ (falling) |
| $-56$ | $\mathbb Z/4$, 2 genera | union $=S$ exactly | $0.56349$ ($2\beta=1.12697$) | $S$: fit $1.135$; $x^2+14y^2$: $0.4866$, $2x^2+7y^2$: $0.4866$, $3x^2+2xy+5y^2$: $0.5916$ at $10^8$ |

For $D=-23$ the exceptional set is, **exactly** (set equality checked to $10^8$, $4\,511\,507$ integers): $m\in S$
with exactly one split prime in a nonprincipal class, to the first power. Its share of $S$ is $25.7\%,23.7\%,22.2\%$ at
$10^4,10^6,10^8$, decaying like $(\log x)^{-1/3}\log\log x$. So Theorem A is right for $x^2+xy+6y^2$, but its
constant cannot be seen numerically (see §5.1).

Quartic, nontrivial relative class group (`quartic_brute.gp`, `quartic_brute.log`): brute-force set
$A=\{N(z):z\in O_K\}$ in a box against $A'$ (Hilbert symbols) and against the $S$-count:

| $K$ | $\mathrm{Cl}_K$, $r$ | box, $x=10^6$ | $A'/\#S$ | $A\subset A'$ | $A/A'$ | $A'/\text{prediction}$ |
|---|---|---|---|---|---|---|
| $\mathbb Q(\sqrt{17})(\sqrt{-(5+2\omega)})$, non-Galois | $\mathbb Z/4$, 2 | $(1000,1000)$ | $0.5001$ | yes | $0.841$ | $1.115$ |
| same | | $(40000,25)$ | $0.5002$ | yes | $0.841$ | $1.115$ |
| $\mathbb Q(\sqrt{13},\sqrt{-2})$ | $\mathbb Z/3$, 1 | $(1000,1000)$ | $1$ | yes | $0.695$ | $1.099$ |
| $\mathbb Q(\zeta_{12})$ | 1, 0 | $(1000,1000)$ | $1$ | $A=A'$ | $1$ | $1.072$ |
| $\mathbb Q(\zeta_5)$ | 1, 1 | $(1000,1000)$ | $1$ | $A=A'$ | $1$ | $1.068$ |

The skew box $(40000,25)$ gives $44142$ against $44131$ for the square box and $37113$ against $37109$: shape
independence, including the ramified symbols on units (Lemma 3.2), is visible. $(A'/\text{pred}-1)\log x$ is
nearly constant from $x=10^4$ to $10^7$ ($1.18\to0.96$, $2.08\to1.51$, $1.61\to1.31$; `quartic_trend.log`), i.e.
$A'/\text{pred}=1+O(1/\log x)$ as for Landau–Ramanujan. $\#z$ agrees with $(2\pi)^gx/\sqrt{|d_K|}$ to $10^{-4}$.

## 2. Part 2a: Theorem A, line by line

- **§3.1** CORRECT. $\psi\lambda_m$ is a Grössencharacter mod $(1)$ in Neukirch's sense: the quotient by
  $e(m(\ell(|a|)))$ is a character of $F^\times$ trivial on $F^+$, hence of the sign group (weak approximation).
  "$=N^{it}$ only if $(\psi,m)=(1,0)$": right.
- **Lemma 3.1** CORRECT. Uses: $v_{\mathfrak p}(\mathfrak n_0)$ even at inert primes; product formula.
- **Lemma 3.2** CORRECT. $U^+$ is torsion-free, so a $\pm1$-valued character of it is $e(\mu_T\circ\ell)$ with
  $\mu_T$ a linear form on $H$ ($\mathrm{rk}\,\Lambda=\dim H$). The quotient is a character of $P^+$ and extends to
  $I_F$ (divisibility of $S^1$). For $a$ prime to $T$ of arbitrary signs the same sign-group argument applies inside
  the group of elements prime to $T$ (the sign map is still onto there). Nontriviality of the finite part at each
  $\mathfrak p\in T$, and of $\eta_{\mathrm{Ram}\setminus T}$ for the twist by $\chi$ ($\chi((a))=\eta_{\rm Ram}(a)$ for
  $a\gg0$ prime to $\mathfrak d$, by the product formula): right. (3.4) holds for **all** $\delta\gg0$, also those
  divisible by primes of $T$, which is what Prop. 3.6 needs; the arbitrary values $\xi_T(\mathfrak p)$, $\mathfrak p\in T$,
  enter only through holomorphic non-vanishing Euler factors.
- **Lemma 3.3** CORRECT. Bookkeeping rechecked prime by prime: split $-2=-1-1$; inert
  $(1-\upsilon^2N^{-2s})^{-2}$ against $(1-\upsilon N^{-s})^{-1}(1+\upsilon N^{-s})^{-1}$, one factor left in $\mathcal H$;
  $\mathrm{Ram}\setminus T$: one factor left; $T$: two left. $\mathcal H_1(1)=E$. Use of (D) for $1+\mathrm{Re}\,\upsilon$ and
  $1+\mathrm{Im}\,\upsilon$ is legitimate ($\mathcal D_{\bar\upsilon}(s)=\overline{\mathcal D_\upsilon(\bar s)}$).
  $c_S=2^{[r=0]}b/h^+$: right.
- **Lemmas 3.4, 3.5** CORRECT (portmanteau argument; dyadic tail).
- **Prop. 3.6** CORRECT. Normalisation $I_g=h^+/(\rho_F\sqrt{d_F})$ by double counting is sound: the same
  Lemma 3.4/3.5 argument for all ideals of the class gives $(\rho_F/h^+)I_g\,y$, and the direct lattice-point count
  gives $x/(\sqrt{d_F}N\mathfrak n_0)$. Sum over $T$: $2^{-r}(\Sigma_\emptyset+\Sigma_{\rm Ram})=2^{1-r}\Sigma_\emptyset$ for
  $r\ge1$, $\Sigma_\emptyset$ with doubled $c_S$ for $r=0$. Numerically: $A'/\#S=0.5001$ for $r=2$.
- **Lemma 3.7** CORRECT, including non-integral $\mathfrak B$ at split primes (exponents $(\alpha-e,\beta+e)$,
  $-\beta\le e\le\alpha$); the pigeonhole on $\gamma_{\mathfrak p}\in\{g_1^{\pm1}\}$ is right. $G\cong\mathrm{Cl}_K/\ker\phi$
  is trivial for $\mathbb Q(\sqrt{-5})$ and $\mathbb Z/3$ for $\mathbb Q(\sqrt{-23})$, as the data show.
- **Lemma 3.8** CORRECT. $|\Gamma_\gamma|/(2h_K)=\kappa_\gamma\le\frac12$ so $\omega>0$; exponent $-\frac12-\frac{\kappa_\gamma}2$.
  (Not sharp: for $D=-23$ the truth is $-\frac12-\frac13$ up to $\log\log$; irrelevant for the theorem.)
- **Uniformity in the shape** CORRECT, with no balance condition: $\Phi$ is monotone in each $X_j$ and invariant
  under $X\mapsto\varepsilon^2X$ ($\varepsilon^2=N(\varepsilon)$, $\varepsilon\mathfrak a=\mathfrak a$), and $\ell(U^2)$ is cocompact
  in $H$; a box with a bounded or tiny side is equivalent to a balanced one. The sandwich with $e^{\pm g\rho}$ is
  right. I had expected a gap here (units give shapes only up to bounded distortion); monotonicity closes it.

## 3. Part 2b: Theorem B

- **Lemma 4.1, 4.2** CORRECT. **(4.1)** CORRECT. $M_R-M_R\subset\mathfrak a\cap W_{2R}$, so the box is
  $X_j=4R_j^2$, $x=4^g\prod R_j^2$; $n\sim\pi^g\prod R_j^2\cdot2^g/(\sqrt{|d_K|}N\mathfrak a)$;
  quotient $\beta_K4^g\sqrt{|d_K|}/((2\pi)^g\sqrt{d_F})=(2/\pi)^g\sqrt{d_FN\mathfrak d}\,\beta_K$. Re-derived
  independently in Part 1 with the same result. Balancing by $\varepsilon\in U$ is a similarity of the plane: right.
- **(b) Reinhardt windows** CORRECT (completeness of $W$; $\Omega$ down-closed hence Jordan measurable;
  inclusion–exclusion on boxes anchored at 0).
- $c_{\mathbb Q(i)}=0.97304$, $c_{\mathbb Q(\sqrt{-3})}=0.70450$: reproduced.

## 4. Part 2c: Theorem C

- **Lemma 5.1** CORRECT. Re-derived: $L(1,\chi)=(2\pi)^gh^-/(Qw\sqrt{d_FN\mathfrak d})$ (checked against $g=1$:
  $h=w\sqrt{|d|}L/2\pi$), so $c_K^2=4^{1-r}(8/\pi)^gh^-E\sqrt{d_FN\mathfrak d}/(\pi Qw\rho_F)$, which is C's formula.
  $w$ = number of roots of unity in $K$; the unit index $Q\in\{1,2\}$ is handled by $Q\le2$ ($Q=1$ for $g=1$).
- **Lemma 5.2** CORRECT. Chevalley's formula in the form used (product of ramification indices over finite
  **and infinite** places, divided by $[K:F]\,[U:U\cap NK^\times]$, ordinary class groups) is the standard one
  (Lemmermeyer 2013; Gras II.6.2.3); sanity: $\mathbb Q(i)$: $2^{1+1}/(2\cdot2)=1$; $\mathbb Q(\sqrt{-5})$: $2^{2+1}/(2\cdot2)=2$.
  $[U:U\cap N]\le[U:U^2]=2^g$, so $h^-\ge2^{r-1}$. $t'(\mathfrak p)$: tame odd $N^{3/2}/(2(N-1))$ increasing for
  $N\ge3$, min $3\sqrt3/4$; above 2, $v(\mathfrak d)\ge2$ gives $\ge2$. $T'\ge2\prod t'$, $T'\ge4$ if $r=0$.
- **Lemma 5.3** CORRECT ($\min_Le^{L/2}(2(g-1)/(eL))^{g-1}=1$ at $L=2(g-1)$).
- **(5.1)** CORRECT: $\frac{3\sqrt3/2}{2w}\cdot\frac1\pi(8/\pi)^g$.
- **Cases.** $g=1$: $\frac8{\pi^2}t'(7)=1.2510$, right ($d=-8$: $t'=2.83$; two primes: $\ge1.816$). $g=2$:
  $\frac1\pi(8/\pi)^2=2.0641$, $\inf_d2\sqrt d/(\log d+0.0462)=e^{0.9769}=2.656$; $w=2,4,6$: $3.56,2.74,1.187$.
  $g=3$: $3.41,1.71,1.138$. $g=4$: $17.387/12=1.449$. $g=5,6,7$ and $g\ge8$ ($w\le2\varphi(w)^2\le8g^2$; ratio of
  consecutive bounds $\ge(8/\pi)(8/9)^2>1$): right. Lists of even $w$ with $\varphi(w)\mid2g$ rechecked by hand for
  $g\le7$; the fields that (5.1) does not settle are exactly $K=\mathbb Q(\zeta_w)$, $w=8,10,12$ ($g=2$),
  $14,18$ ($g=3$), $16,20,24,30$ ($g=4$): **nine fields, each determined by $w$, so the list is complete by
  construction**. No enumeration of quartic or sextic fields enters the proof; `p4_scan` is a sanity audit only
  (its family of fields is not complete in any sense, and need not be).
- **The nine values**: recomputed by a different route (`cK_indep.gp`: $L(1,\chi)$ as a quotient of residues from
  `lfun`, no class numbers, regulators or unit indices; splitting by the residue symbol of $-\alpha$): agreement
  to $10^{-5}$ with `p4_exceptional.log` for all nine, and for $\mathbb Q(\sqrt{-3}),\mathbb Q(i),\mathbb Q(\sqrt{-7}),\mathbb Q(\zeta_{11})$.
  (My first value for $\mathbb Q(\zeta_{16})$, $11.01$, was my own mistake: `polsubcyclo(16,4)[1]` is the imaginary
  cyclic quartic subfield; with $F=\mathbb Q(\zeta_{16})^+$ I get $18.79958$, C's value.)
- Reruns: `p4_exceptional.gp` reproduces its log byte for byte; `p4_scan.gp` reproduces its log (7444 fields, 0
  violations, 70 s).

**External theorems Theorem C rests on, and what I verified.**

| Input | Used for | Verified? |
|---|---|---|
| (L1) Louboutin, JNT 85 (2000), Thm 1: $\rho_F\le(e\log d_F/(2(m-1)))^{m-1}$, any number field of degree $m>1$ | $g\ge3$ (and $g=2$, $w\le4$) | Statement confirmed in Louboutin's own survey (RIMS Kôkyûroku 1512-16, Thm 1), not in the JNT paper itself |
| (L2) $L(1,\chi)\le\frac12(\log f+0.0462)$, even primitive | $g=2$, $w=6$ only | Safe: it is weaker than Ramaré's $\frac12\log f$ (Acta Arith. 100 (2001)) and Louboutin's $\frac12\log f+0.009$, both quoted in Saad Eddin–Platt, arXiv:1503.08365, intro. The survey copy reads $\frac12(\log f-\lambda)$ in §8.1, which would be stronger still; C's choice of sign is the conservative one. Originals not opened |
| (Ch) Chevalley | $h^-\ge2^{r-1}$ | Standard form, from memory plus two sanity cases plus C's 7444-field audit; books not opened |
| class number formulas, $R_K/R_F=2^{g-1}/Q$ | Lemma 5.1 | standard (Washington, Prop. 4.16); identity confirmed numerically by my independent $L$-value route on 25 fields |
| `bnfcertify` | nine values | independent of it: my values use `lfun` only (numerical, not certified, but an independent route) |

Theorems A, B rest on (H) Hecke $L$-functions of Grössencharacters (continuation, non-vanishing on
$\mathrm{Re}\,s=1$), (D) Delange's Tauberian theorem, (N) Hasse's norm theorem with local symbols. All three are
textbook statements used in their standard form; **theorem numbers in Lang, Narkiewicz, Neukirch, Delange
were not checked by me either**.

## 5. Remarks for the paper (no error)

1. **Finite-$n$ caveat (should be stated next to Theorem B).** When $G\ne1$ (roughly: $\mathrm{Cl}_K^{1-c}\ne1$) the
   exceptional set is $\asymp(\log x)^{-\kappa'}\log\log x$ of the main term with $\kappa'\le\frac12$, and it is large at
   every reachable size: principal form of $D=-23$: $19\%$ below the limit at $10^8$; $\mathbb Q(\sqrt{13},\sqrt{-2})$:
   $A/A'=0.695$ at $n\approx3.8\cdot10^5$; $\mathbb Q(\sqrt{17})(\ldots)$: $0.841$. Different ideal classes then differ by
   tens of percent at finite $n$ ($0.678$ against $0.815$ for $D=-23$). "$c_K$ does not depend on $\mathfrak a$" is a
   statement about the limit only. Tables comparing enumeration with $c_K$ should be restricted to fields with
   $G=1$, or compare with $A'$.
2. "Only the triangular and square lattices satisfy $D\le n/\sqrt{\log n}$ for large $n$": true, with "large"
   depending on $K$ (no uniform threshold is proved or claimed; say so).
3. Theorem A states the error $O(x(\log x)^{-1/2-\kappa})$; the proof gives $\kappa=\min_\gamma\kappa_\gamma/2\ge1/(4|G|)$.
   Fine, but the two $\kappa$'s should be told apart.
4. Theorem C for $g\ge2$ also holds in the stated closed form for $g=1$ (with $Q=1$); harmless.
5. Novelty paragraph (§6 of C) not audited here.

## 6. Files (`../code/R/p5/`)

- `g1_brute.py` → `g1_brute_20.log`, `g1_brute_23.log`, `g1_brute_56.log` (`python3 g1_brute.py -23 1e8`, 16 s each):
  integers represented by each reduced form, the set $S$, exact equality "union of forms $=S$", fits.
- `g1_exceptions_23.py` → `g1_exceptions_23.log`: exact description of the exceptional set for $D=-23$ (needs the
  arrays the previous script leaves in `/tmp`).
- `beta_g1.gp` → `beta_g1.log`: $\beta_K$, $c_K$ for ten imaginary quadratic fields.
- `quartic_brute.gp`, `qb_run1.gp` → `quartic_brute.log` (`gp -q -s 6000000000 qb_run1.gp`, 90 s): $A$, $A'$, $S$ in boxes.
- `quartic_trend.gp` → `quartic_trend.log` (3 min): $A'$/prediction for $x=10^4\ldots10^7$.
- `cK_indep.gp`, `cK_indep_funcs.gp`, `cK_zeta16.gp` → `cK_indep.log`: independent $c_K$ for 25 fields. The
  $\mathbb Q(\zeta_{16})$ line in the first block is wrong (wrong subfield, my mistake); the corrected line follows it.
- `rerun.sh` → `rerun_p4_exceptional.log`, `rerun_p4_scan.log`: C's scripts rerun unchanged.
- `find_quartic.gp`: search for small quartic CM fields with $h^-\ge3$.
