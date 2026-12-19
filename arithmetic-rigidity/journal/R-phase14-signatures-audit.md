# R, phase 14: audit of `N-phase13-remaining-signatures.md` (the 18 signatures, $s=0$)

Auditor R, 19 Dec 2026. Object: `N-phase13-remaining-signatures.md` and `code/N/phase13b/`. My scripts and logs:
`code/R/phase14c/`. I took (2.3) and Lemma 9.5 of phase 9 as audited in `R-phase10-non-cm-audit.md` and did not
re-audit them, except numerically (section 5). Nothing of N's was edited.

## 0. Verdict

| statement | verdict |
|---|---|
| Lemma A (index $\le2^{l-1}$), Lemma B, Theorem 13b.1 | **correct**. The constant $0.15925$ is not the maximum: $\max_c\frac{72}{\pi^4}\frac{c}{(2\cosh(c/2))^2}=0.16547$ at $c=1.5434$. The stated theorem is true (weaker than what the proof gives). |
| Auxiliary-function method (1.2), admissibility rule | **correct** |
| Certificates of section 2 (all 26 used) | **correct**, now proved in interval arithmetic; every certified $S$ agrees with N's to $<1.5\cdot10^{-5}$ |
| Theorem 13b.2 and the table of $B_3$ | **correct** |
| Lemma C ($e$ odd forces a ramified finite prime) | **correct** |
| Lemma D and the packing lemma | **correct** |
| Lemma 13b.3 (quartic $16.38$, quintic $18.968$), Lemma 13b.5 (sextic $26.71$) | **correct given the field lists**; lists reproduced (section 4) |
| Theorem 13.A | **correct given**: (2.3) and Lemma 9.5 of phase 9; Theorem N1 for $(1,1)$; the lists of totally real quartic, quintic, sextic fields. The dependence on Theorem N3 for $(1,2)$ can be removed (section 3). |
| Proposition 13b.4 | **correct given** the tables of small Mahler measures and Voutier's bound. One harmless slip: for $e=4$ the possible degrees of $u$ are $\{6,12\}$, not $\{4,6,12\}$. |

I found no error that changes a result.

## 1. The derivations, line by line

**Method (1.2).** $u\in U^1$ non-torsion, $t=u+u^{-1}\in O_F$. For $P\in\mathbb Z[x]$ with $P(t)\ne0$:
$\sum_v\log|P(t_v)|=\log|N_{F/\mathbb Q}P(t)|\ge0$ over the $e+l$ real places. With $c_k\ge0$, $f=\sum c_k\log|P_k|$,
$\mathrm{arcosh}(x/2)-f(x)\ge m$ for $x>2$ and $f\le M$ on $[-2,2]$:
$\sum_ja_j\ge\sum_j(m+f(t_j))\ge lm-\sum_if(t_i)\ge lm-eM$. Correct. For $u\in U^1_+$ all $t_j>2$, so only $x>2$ is needed.

**Admissibility.** If $P$ is irreducible and $P(t)=0$, $P$ is the minimal polynomial of $t$, of degree $g/k$,
$k=[F:\mathbb Q(t)]$; the $k$ places of $F$ above one real place of $\mathbb Q(t)$ carry the same value of $t$, hence are of
the same type, so $k\mid e$, $k\mid l$ and $P$ has $e/k$ roots in $(-2,2)$ and $l/k$ outside $[-2,2]$. Correct.
I rechecked every polynomial of every certificate exactly (irreducible over $\mathbb Q$, Sturm counts of roots in
$[-2,2]$): none can be a minimal polynomial of $t$. $x^2-4$, $x\mp2$ do not vanish at $t$ since $u\ne\pm1$.

**Lemma A.** $\Lambda/\Lambda_+\cong U^1/\pm U^1_+$, which embeds in $\{\pm1\}^l/\langle(-1,\dots,-1)\rangle$. Correct.
**Minkowski.** No nonzero point of $\Lambda_+$ in the open $\ell^1$ ball of radius $S$ gives $\mathrm{covol}\,\Lambda_+\ge S^l/l!$, so
$\mathrm{Reg}^1=\mathrm{covol}\,\Lambda\ge2(S/2)^l/l!$. Correct ($\mathrm{Reg}^1=\mathrm{covol}\,\Lambda$ for $s=0$, checked against `check_ineq.gp`).

**Theorem 13b.1.** Lemma B, the body, concavity of $\log\sinh$, the factor $2^s$ from $n_\rho=2$, and the insertion in
(2.3) are correct; I recomputed $0.1344297$, $24/\pi^2=2.43171$, $\min_l(0.4595\,l)^l/l!=0.42232$ ($l=2$). See the
remark on $0.15925$ above.

**Lemma C.** The idele class character $\chi$ of $K/F$ is trivial on the principal idele $-1$; $\chi_v(-1)=-1$ exactly at
the $e$ real places that become complex, and $\chi_{\mathfrak p}(-1)=1$ at unramified finite primes. So
$\prod_{\mathfrak p\ \mathrm{ram}}\chi_{\mathfrak p}(-1)=(-1)^e$. Correct. (Same statement: a quadratic extension unramified at
all finite primes has an even number of ramified real places.) Tested: all 84 fields with $e=1$ in section 5 have $r\ge1$.
Values of $t'$: $1.29904$, $1.39754$, $1.54335$, $1.6875$; increasing in $N\mathfrak p\ge3$; even norm gives $\ge2$. Correct.

**Lemma D.** $\tau$ is trivial on $O_K/\mathfrak P$, so $u\equiv u^{-1}$, $u\equiv\pm1$; $u\equiv1$ gives $\mathfrak P^2\mid(u-1)^2$ and
$t-2\in\mathfrak P^2\cap O_F=\mathfrak p$. Correct. $U^1_+$ is torsion-free, so $\Lambda_{++}$ has index $\le2$. The proof of the bound
$S_1$ uses only $|N(t-2)|\ge N\mathfrak p$. **Packing lemma:** radii $r_1=S_1/2$, $r_2=S_2-S_1/2$; same coset: distance
$\ge S_1\ge2r_1\ge2r_2$; different cosets: $\ge S_2=r_1+r_2$. Correct. Gains recomputed: $(1,4)$: $1.0774$, $1.1810$,
$1.2787$; $(1,5)$: $1.0810$, $1.1787$.

**Proposition 13b.4.** $\mathrm{Reg}^1=k\log M(u)$, the list of $w_K$ per degree, and the arithmetic ($0.01911\cdot4.863^e/w$,
$13.50/w$, $2.197/w$, $e\ge9$ with Voutier) are correct. For $e=4$: off-circle conjugates of $u$ come in pairs
$\mu,\mu^{-1}$, so $k\in\{1,2\}$ and $\deg u\in\{6,12\}$; the minimum $\log1.2278$ is unchanged.

## 2. Certificates in interval arithmetic (`recert.py`, `recert_1e-6.log`)

`mpmath.iv`, 80 bits, adaptive bisection, mean value form for each $|P_k|$ on each cell, exact start at $x=2$, tail
$x\ge400$ as in N's note but in intervals. For each certificate I prove $\mathrm{arcosh}(x/2)-f\ge m-10^{-6}$ on $x>2$ and
$f\le M+10^{-6}$ on $[-2,2]$ with N's rounded coefficients, $m$, $M$. **All 26 certificates pass.** (The "all" mode
certificates are never used in a final bound and were not rechecked.)

Certified $S_+$: $(2,l)$, $l=1..8$: $0.306657$, $1.060186$, $1.997679$, $2.960766$, $3.960636$, $4.962085$, $5.968628$,
$6.994581$; $(1,l)$, $l=1..13$: $0.530093$, $1.480383$, $2.481042$, $3.497290$, $4.543503$, $5.608406$, $6.678314$,
$7.750885$, $8.823492$, $9.892265$, $10.963988$, $12.035509$, $13.107172$. Certified $S_1$: $(1,4)$: $3.894004$
($N\mathfrak p=3$), $4.103131$ ($5$), $4.248104$ ($7$); $(1,5)$: $4.951547$ ($3$), $5.148120$ ($5$).

**Certified margins** (`margins.py`, `margins.log`; threshold $m_K^2\ge0.9467$):

| signature | $m_K^2\ge$ | margin | uses |
|---|---|---|---|
| $(2,1)$ | 1.1024 | +16.4% | 13b.2 |
| $(2,2)$ | 0.9646 | **+1.89%** | 13b.2 |
| $(2,3)$ | 1.0889 | +15.0% | 13b.2 |
| $(2,4)$ to $(2,8)$ | 1.2529, 1.5173, 1.8494, 2.2804, 2.8896 | $\ge$ +32% | 13b.2 |
| $(1,7)$ | 1.0295 | +8.7% | 13b.2 |
| $(1,8)$ to $(1,13)$ | 1.3509, 1.7835, 2.3572, 3.1379, 4.1911, 5.6152 | $\ge$ +42% | 13b.2 |
| $(1,6)$ | 1.0298 | +8.8% | 13b.2, Lemma C |
| $(1,5)$, $r=1$, $N\mathfrak p=3$ | 0.9582 | **+1.21%** | 13b.2, C, D, sextic list (without the list: 0.8704, fails) |
| $(1,5)$, $r=1$, $N\mathfrak p\ge7$ odd | 0.9566 | **+1.05%** | 13b.2, C (with the sextic list: 1.0531) |
| $(1,5)$, other cases | $\ge1.021$ | $\ge$ +7.8% | 13b.2, C, D |
| $(1,4)$ | 0.9726 | **+2.74%** | 13b.2, C, quintic list |
| $(1,3)$ | 1.3722 | +44.9% | 13b.2, C, quartic list |
| $(1,2)$ (new, section 3) | 1.089 | +15% | 13b.2, C, cubic list |

No signature loses its proof. Tails of (1.3) recomputed at 30 digits: quartic $16.3829$ ($d\ge3\cdot10^6$), quintic
$18.96827$ ($d\ge8\cdot10^6$), sextic $26.7119$ ($d\ge1.5\cdot10^7$).

## 3. $(1,2)$ without Theorem N3 (`small_deg.gp`, `small_deg.log`)

Theorem 13b.2 and Lemma C give $m_K^2\ge1.29904\cdot0.38667\cdot\Psi_F/3.48317$ for $(1,2)$, so $\Psi_F\ge6.57$ suffices.
(1.3) gives $\Psi_F\ge7.552$ for totally real cubic $F$ with $d_F\ge40000$, and the 1778 totally real cubic fields
with $d_F\le40000$ (`nflist`, C3 and S3) have $\Psi_F\ge12.61$ by (1.3) with Euler factors at $p\le100$. So
**$m_K^2\ge1.089$ for $(1,2)$**, at the threshold only (N3's sharp constant $1.1549$ is not obtained). Same check for
$(1,1)$: needs $\Psi_F\ge3.3925$; tail $4.335$ for $d\ge1000$; the 302 real quadratic fields below have true
$\Psi_F\ge4.058$ (`bnfinit`; the Euler-factor bound gives only $3.383$, which is not enough), so N1 is confirmed at the threshold.

## 4. Field lists

All reruns with my own filter `fields_common.gp` on N's candidate generators.

- **Quartic** (`small_deg.log`): `nflist` C4, V4, D4, A4, S4, $d\le3\cdot10^6$: 45 007 fields, minimum bound $56.0$. Reproduced.
- **Quintic** (`quintic_run.log`, `quintic_tight.log`): Hunter search run at $X=2\cdot10^7$ (35 198 104 candidates,
  22 735 fields). Counts below $1,2,3,4,5,8\cdot10^6$: 414, 1077, 1942, 2858, 3854, **7044**, as N; minimum bound
  $273.07$; smallest discriminants as N. The count for $d\le8\cdot10^6$ is the same from the search region of $8\cdot10^6$
  (N) and from the larger region of $2\cdot10^7$ (mine: the bound on $T_2$ is 26% larger); likewise 1077, 1942, 3854 from
  the tight regions of $2,3,5\cdot10^6$. `nflist` C5, D5, F5 (22 fields): all in the list. **Unresolved:** I remember 22 740
  totally real quintic fields with $d\le2\cdot10^7$ from the table of Schwarz, Pohst and Diaz y Diaz; the search gives
  22 735 at the tight region. I could not check the published number (LMFDB is not reachable from here). It does not
  touch $d\le8\cdot10^6$, where the count is stable under enlarging the region.
- **Sextic** (`sextic_run.log`, `sextic13_run.log`): Hunter at $X=1.5\cdot10^7$ (2 187 899 candidates, 681 fields) plus
  `nflist` 6T1 to 6T11 (22 more): 398 fields below $10^7$ (as N), 703 below $1.5\cdot10^7$, minimum bound $1213.5$;
  6T13: 162 fields below $1.5\cdot10^7$ (as N), minimum $1391$. Reproduced.
- **Not reproduced:** 6T13 above $1.5\cdot10^7$ (not needed); an enumeration independent of Hunter's theorem for
  $S_5$, $A_5$ quintic and primitive sextic fields (`nflist` in this PARI has no $S_5$).

Completeness rests on: (a) Hunter's theorem, $T_2(\alpha)\le\mathrm{Tr}(\alpha)^2/n+\gamma_{n-1}(|d|/n)^{1/(n-1)}$, $0\le\mathrm{Tr}\le n/2$,
$\gamma_4^4=4$, $\gamma_5^5=8$ (I confirm the statement from memory; Cohen, *A Course in Computational Algebraic Number
Theory*, Theorem 6.4.2); (b) N's floating-point Robinson pruning (not rigorous; supported by the stability of the
counts above); (c) `nflist` for every imprimitive sextic group (6T1 to 6T11 and 6T13 are exactly the imprimitive
ones; the primitive ones are 6T12, 6T14, 6T15, 6T16) and for quartic and cubic fields; (d) monotonicity of $\xi_F$ on
$[1,\infty)$. The listed fields have bounds 14 to 50 times the needed value, so only a *missing* field could matter.

## 5. Numerical tests

- `field_test.gp` (`ft_a.log`, `ft_b.log`): 168 fields $K=F(\sqrt{-q})$, $F$ totally real of degree 3 to 6, signatures
  $(2,1)$, $(1,2)$, $(2,2)$, $(1,3)$, $(2,3)$, $(1,4)$, $(2,4)$, $(1,5)$, smallest $N\mathfrak d$ first. Checked for each:
  $m_K^2\ge$ claimed bound; (2.3) (largest ratio $0.996$); $\mathrm{Reg}^1\ge2(S_+/2)^l/l!$; shortest vector found in $\Lambda_+$
  $\ge S_+$ (smallest ratio $1.10$); Lemma C; $\Psi_F$ bounds; $u\equiv\pm1\pmod{\mathfrak P}$. **No failure.** The true $m_K^2$
  of these fields is 12 to $7\cdot10^5$: the bounds are far from sharp on small fields, so this tests consistency only.
- `poly_search.py`: smallest $\sum_j\mathrm{arcosh}(t_j/2)$ over irreducible integer polynomials of the right shape, roots
  in $[-2,5.5]$ or $[-2,7]$: $(1,3)$: $2.5153$ vs $2.4810$; $(2,2)$: $1.1495$ vs $1.0602$; $(2,3)$: $2.0506$ vs $1.9977$;
  $(1,4)$: $3.6218$ vs $3.4973$. Lemma D for $(1,4)$, over polynomials with $|P(2)|\ge3,5,7$: $3.9361$ vs $3.8940$,
  $4.1832$ vs $4.1031$, $4.3001$ vs $4.2481$. The certified bounds hold and are within 1 to 4% of these minima.
  Not done: the same search for $(1,5)$ (degree 6, too slow in Python).

## 6. The theorem I sign

> Let $K$ be conjugation-stable, non-real, non-CM, with $F=K\cap\mathbb R$ totally real. Then $m_K^2\ge0.9467$.

Unconditionally on enumerations for $e\ge3$ (N9.2), $(2,l)$ for all $l\ge1$, and $(1,l)$ for $l\ge6$. With `nflist`
only: $(1,3)$, $(1,2)$, $(1,1)$. With the Hunter searches: $(1,4)$ (quintic, $d\le8\cdot10^6$) and $(1,5)$, $r=1$,
$N\mathfrak p=3$ (sextic, $d\le1.5\cdot10^7$). All of it given (2.3) and Lemma 9.5 of phase 9.

**From memory, not checked against a source:** Hunter's theorem; the published counts of quintic and sextic
fields; for Proposition 13b.4: the tables of Mahler measures below $1.3$ up to degree 20 (minimum $1.17628$;
$1.227786$ in degree 12; $1.280638$ in degree 8) and Voutier's bound. I remember all of them the same way as N.

**Probabilities.** Certificates valid: 99.5%. Lemmas A to D and the packing lemma: 98%. $(2,l)$ and $(1,l)$,
$l\ge6$: 95% (the remainder is (2.3) and Lemma 9.5). $(1,3)$: 94%. $(1,4)$: 92%. $(1,5)$: 90%. Theorem 13.A as a
whole: 88%. Theorem 13b.1: 96%. Proposition 13b.4: 90%.

**Suggested changes to N's note:** replace $0.15925$ by $0.16547$ or say it is a lower bound; $\deg u\in\{6,12\}$ in
13b.4(b); cite section 3 for $(1,2)$; replace "double precision" by the interval certificate; look up the published
quintic count.

## 7. Files (`code/R/phase14c/`)

`recert.py`, `recert_1e-6.log`; `margins.py`, `margins.log`; `fields_common.gp`, `quintic_chunk.gp`, `quintic_merge.gp`,
`quintic_run.gp` (first attempt, ran out of memory, superseded by the chunked run), `quintic_run.log`,
`quintic_tight.log`, `sextic_run.gp/.log`, `sextic13_run.gp/.log`, `small_deg.gp/.log`; `field_test.gp`, `ft_a.gp/.log`,
`ft_b.gp/.log`; `poly_search.py`, `poly_search_deg5.log`, `poly_search_14_coset.log`. Candidate files were in `/tmp/r14`
and are not kept.
