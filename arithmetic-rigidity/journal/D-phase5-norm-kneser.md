# Investigator D, phase 5: the norm Kneser inequality (NK), MS(K,1) for periodic sets, and the bridge to dense sets

Written 19 Dec 2026 (one sitting, about 3 h). Scripts and logs: `../code/D/` (list in §9; every number quoted
below is printed by one of them). Tags: [PROVED] = full proof below, not yet seen by a reviewer;
[PROOF-DRAFT] = proof written, one named routine step only sketched; [COMPUTED]; [HEURISTIC]; [CONJECTURE];
[FAILED]; [SOURCE-CLAIM].

Notation. $K$ imaginary quadratic, $O=O_K$, $N(z)=|z|^2$, $\mathcal N=\{N(z):z\in O\setminus 0\}$ the set of norms,
$\mathcal N(X)=\#\{n\in\mathcal N,\ n\le X\}\sim b_K X/\sqrt{\log X}$. For a prime $p$: $O_p=O\otimes\mathbb Z_p$ and
$N:O_p\to\mathbb Z_p$. For an integer $m\ge1$: $\hat O_m=\prod_{p\mid m}O_p$, $\hat{\mathbb Z}_m=\prod_{p\mid m}\mathbb Z_p$,
$N:\hat O_m\to\hat{\mathbb Z}_m$ componentwise. Haar measures are normalised to total mass 1 and written $|\cdot|$.

## 0. Summary

1. **Local-global formula (Theorem LG, §2) [PROVED for the nine class-number-one fields, integer or ideal modulus].**
   For all norms $n$ outside an explicit set of relative density $O_m((\log X)^{-1/(2u_m)}\log\log X)$, the set of
   residue classes mod $m$ that contain an element of norm $n$ is exactly $\prod_{p\mid m}R_p(n)$,
   $R_p(n)=\{d \bmod p^k: n\in N(d+p^kO_p)\}$: it depends only on $n$ as an element of $\prod_{p|m}\mathbb Z_p$. Consequently,
   for a set $B$ of classes mod $m$,
   $$\frac{\#\{n\le X:\ n=N(z),\ z \bmod m\in B\}}{\mathcal N(X)}\ \longrightarrow\ \mu_m(B):=\nu_m\big(N(\tilde B)\big),$$
   where $\tilde B\subset\hat O_m$ is the preimage of $B$ and $\nu_m=\prod_{p|m}\nu_p$, **$\nu_p$ = Haar measure of $\mathbb Z_p$
   restricted to $N(O_p)$ and normalised** ($N(O_p)=\mathbb Z_p$ for $p$ split; even valuation for $p$ inert; an index-2
   condition on the unit part for $p$ ramified). The whole "local type" bookkeeping is the single sentence
   "the norms are $\nu$-equidistributed and a typical norm is represented by every class that the local norm maps allow".
2. **The norm Kneser inequality (Theorem NK, §3) [PROVED, all moduli, all three kinds of primes, prime powers, $p=2$;
   in fact for any finite product of local factors over any local fields].** For every nonempty compact open
   $X\subset\hat O_m$ (i.e. every nonempty $A\subset O/m$):
   $$\nu_m\big(N(X-X)\big)\ \ge\ |X| ,\qquad\text{i.e.}\qquad \mu_m(A-A)\ \ge\ |A|/N(m).$$
   The proof is 15 lines: a two-set lemma at one prime, $\nu_p(N(X-Y))\ge\min(|X|,|Y|)$ (largest fibre + rescaling
   for split $p$; trivial for inert and ramified $p$ because there $N_*\mathrm{Haar}=\nu_p$), and an induction on the
   number of primes by a layer-cake argument on the fibre sizes. No Freiman/Kneser theorem is used.
   **Equality iff $X$ is a coset of an ideal** [PROOF-DRAFT, §3.4; COMPUTED exhaustively in 12 small cases].
3. **Archimedean place included (Theorem NK$_\infty$, §4) [PROVED].** For measurable $X\subset\mathbb C\times\hat O_m$:
   $(\mathrm{Leb}\times\nu_m)\big((|\cdot|^2,N)(X-X)\big)\ge\frac4\pi(\mathrm{Leb}\times\mathrm{Haar})(X)$: the same induction, with the
   Brunn–Minkowski inequality as the two-set lemma at the infinite place.
4. **MS(K,1) for periodic sets (Theorem P, §5) [PROVED for disc $\cap$ residue classes, in $\mathbb Z[i]$, $\mathbb Z[\omega]$ and
   the other seven class-number-one rings; PROOF-DRAFT for class-dependent windows (one angular equidistribution step);
   fixed modulus, $R\to\infty$].** $S=\{z\in O:\ z/R\in W_{z \bmod m}\}$ with Jordan measurable windows
   $W_a\subset\mathbb C$ (in particular $S$ = disc $\cap$ classes $A$): $D(S)\ge(1-o(1))\,c_K|S|/\sqrt{\log|S|}$.
   For disc $\cap$ classes $A$: $D(S)/D(\text{disc with }|S|\text{ points})\to\mu_m(A-A)/(|A|/N(m))\ge1$, equality iff $A$ is a
   coset of an ideal. **Not uniform in $m$**: the convergence rate is $(\log R)^{-1/(2u_m)}$ with $u_m\asymp m$ or larger,
   and at accessible $R$ the true ratio is far below its limit (but $\ge1$ in every case computed, §6).
5. **Counterexample search: none.** Exhaustive branch-and-bound (complete for violations and equality cases) over all
   subsets of 12 groups (three more, with 64 to 100 elements, only partially) with up to two split primes and/or ramified, inert factors, levels 1 and 2 (§6): no violation,
   equality only for ideal cosets. Two-set lemma: exhaustive for single primes (no violation); it also survives random
   tests on products, where it is not proved. Direct FFT enumeration of $D(S)$ for 9 periodic sets mod 65 at
   $R\le500$: ratios 1.000 (ideals) and 2.6 to 36 (others).
6. **Bridge to arbitrary dense sets (§7).** Literature: Følner's theorem ($A-A\supset$ Bohr set minus a density-zero
   set) has no bound on rank and radius in terms of the density (Hegyvári–Ruzsa), and no "$(1-\varepsilon)$ of a Bohr set of
   bounded complexity" statement helps directly, for a structural reason: **a norm is lost only if its whole fibre is
   lost, and the fibres have $(\log)^{0.35}$ points, so an $\varepsilon$-proportion of exceptional differences can kill
   every norm.** What is needed is a Følner theorem *relative to the fibre weight* $w(d)=1/r(N(d))$. I reduce
   MS(K, $1-\varepsilon$) for all dense sets to: (R1) the arithmetic regularity lemma [available], (R2) Theorem NK$_\infty$
   for the structured model [PROVED here], and two missing lemmas: **(ML1) a restriction estimate
   $\|\widehat{w}\|_{\ell^p}\le C_p\widehat w(0)$ for some $p<\infty$**, and **(ML2) equidistribution of the fibres
   $N^{-1}(n)$ in Bohr sets with irrational frequencies for almost all $n$** (this is what makes irrational directions
   harmless). Assessment in §7.4.

---

## 1. Setup and the three kinds of local factor

Let $p$ be a prime and $k\ge1$. $O_p$ is: $\mathbb Z_p\times\mathbb Z_p$ with $N(x,y)=xy$ ($p$ split); the unramified
quadratic extension ring ($p$ inert); a ramified quadratic extension ring ($p\mid d_K$). Write $\lambda$ for Haar measure
on $\mathbb Z_p$.

**Lemma 1.1 [PROVED].** $\lambda(N(O_p))=1,\ p/(p+1),\ 1/2$ for $p$ split, inert, ramified. Let
$\nu_p:=\lambda|_{N(O_p)}/\lambda(N(O_p))$. For $p$ inert or ramified, $N_*(\mathrm{Haar}_{O_p})=\nu_p$ ("uniform fibres").
For $p$ split, $N_*(\mathrm{Haar})$ has density $(v_p(n)+1)(1-1/p)$ with respect to $\nu_p=\lambda$ (not uniform).

*Proof.* Inert: $N(\varpi^jO_p^\times)=p^{2j}\mathbb Z_p^\times$ ($\varpi=p$) and $N:O_p^\times\to\mathbb Z_p^\times$ is a surjective
homomorphism of compact groups, so it maps Haar to Haar; $|p^jO_p^\times|=p^{-2j}(1-p^{-2})$ and
$\lambda(p^{2j}\mathbb Z_p^\times)/\lambda(N(O_p))=p^{-2j}(1-1/p)(p+1)/p$: equal. Ramified: $N(\pi^jO_p^\times)=N(\pi)^jN(O_p^\times)$,
$N(O_p^\times)$ of index 2 in $\mathbb Z_p^\times$ (local class field theory; for $\mathbb Z_2[i]$: $u\equiv1 \bmod 4$; for
$\mathbb Z_3[\omega]$: $u\equiv1 \bmod 3$), $|\pi^jO_p^\times|=p^{-j}(1-1/p)$, $\lambda(N(\pi)^jN(O_p^\times))=p^{-j}(1-1/p)/2$.
Split: $\{v(x)=a,v(y)=b\}$ has Haar measure $(1-1/p)^2p^{-a-b}$ and maps onto $p^{a+b}\mathbb Z_p^\times$ uniformly; there are
$e+1$ pairs with $a+b=e$. ∎ [COMPUTED: `nk_local.log`, column "N_*Haar = nu on atoms": True for inert and ramified,
False for split, at levels 1, 2, two precisions.]

**Type sets.** For $d\in O/p^k$ let $T(d):=N(d+p^kO_p)\subset\mathbb Z_p$. Explicitly: if $d\equiv0$, $T(d)=p^{2k}N(O_p)$,
$\nu_p(T(d))=p^{-2k}$ in all three cases. Inert, $d=p^jd_0$, $d_0$ a unit, $j<k$: $T(d)=p^{2j}(N(d_0)+p^{k-j}\mathbb Z_p)$.
Split, $d=(p^au,p^bw)$, $a,b<k$: $T(d)=p^{a+b}(uw+p^{k-\max(a,b)}\mathbb Z_p)$; $d=(0,p^bw)$: $T(d)=p^{k+b}\mathbb Z_p$.
(In the code all $T(d)$ are obtained by brute-force lifting to precision $p^{2k+1}$, $p^{2k+3}$ for $\mathbb Z_2[i]$, and
checked to be stable under one more digit.) $R_p(n):=\{d: n\in T(d)\}$ is the set of classes mod $p^k$ that
represent $n$ locally. Note that $R_p(n)$ is in general *smaller* than $\{d:N(d)\equiv n \bmod p^k\}$.

For a set $B\subset O/m$, $m=\prod p^{k_p}$: $N(\tilde B)=\bigcup_{d\in B}\prod_{p|m}T(d_p)$ and $\mu_m(B):=\nu_m(N(\tilde B))$.

## 2. The local-global formula

**Theorem LG.** Let $K$ be one of the nine imaginary quadratic fields of class number one, $m\ge1$ an integer,
$U_m:=\{\bar w/w: w\in(O/m)^\times\}$, $\bar U_m:=U_mO^\times/O^\times$ (image of the units factored out), $u_m:=|\bar U_m|$.
(a) [PROVED] For every $n\in\mathcal N$: $R(n):=\{z \bmod m:\ z\in O,\ N(z)=n\}\subset\prod_{p|m}R_p(n)$, with equality whenever
$n$ is *$m$-typical*: for every $g\in\bar U_m$ there are two primes $q\nmid m$, split, $q\,\|\,n$, $q=\varpi\bar\varpi$, with
$\bar\varpi/\varpi \bmod m\in\{g,g^{-1}\}$.
(b) [PROVED] The norms $n\le X$ that are not $m$-typical number $O_m\big(X(\log X)^{-1/2-1/(2u_m)}\log\log X\big)$.
(c) [PROVED] The norms are $\nu_m$-equidistributed: for every residue class $c$ mod $M$ ($M$ supported on the primes of $m$),
$\#\{n\in\mathcal N,n\le X,n\equiv c\ (M)\}/\mathcal N(X)\to\nu_m(c+M\hat{\mathbb Z}_m)$, and
$\#\{n\in\mathcal N\cap p^{2k}\mathbb Z,\ldots\}$ likewise (the sets $p^{2k}N(O_p)$).
(d) Hence for every $B\subset O/m$: $\#\{n\le X: R(n)\cap B\ne\emptyset\}=(\mu_m(B)+o_m(1))\,\mathcal N(X)$.

*Proof.* (a) "$\subset$" is trivial. Let $n=n_m n'$ with $n_m$ supported on primes of $m$, $(n',m)=1$. Unique
factorisation: the elements of norm $n$ are $z=\epsilon\cdot\prod_{p|m}\zeta_p\cdot z'$, $\epsilon\in O^\times$, $N(z')=n'$,
$\zeta_p$ one of the elements of norm $p^{v_p(n)}$ up to units: $\pi^a\bar\pi^{e-a}$ ($0\le a\le e$) for $p=\pi\bar\pi$ split,
$p^{e/2}$ for $p$ inert, $\pi^e$ for $p$ ramified. The elements $z'$ of norm $n'$ are $z'_0\prod_i(\bar\varpi_i/\varpi_i)^{b_i}$,
$0\le b_i\le e_i$, over the split primes $q_i^{e_i}\|n'$, times units. If $n$ is $m$-typical choose $z'_0$ divisible, for each
unordered pair $\{g,g^{-1}\}\subset\bar U_m$, by $\varpi_g\varpi'_g$ where $\bar\varpi_g/\varpi_g\in g$ and
$\bar\varpi'_g/\varpi'_g\in g^{-1}$ (two primes per pair, each oriented as needed); the single exchange
$\varpi_g\to\bar\varpi_g$ multiplies $z'_0$ by an element of $g$, the exchange $\varpi'_g\to\bar\varpi'_g$ by an element of
$g^{-1}$; so every class of $\bar U_m$ is reached. So
$$R(n)\supset O^\times\cdot U_m\cdot\Big\{\textstyle\prod_p\zeta_p\Big\}\cdot z'_0 .\tag{2.1}$$
Local side: $\{x\in O_p:N(x)=n\}=\zeta_p\cdot z'_0\cdot O_p^1$ over the choices of $\zeta_p$, where $O_p^1$ = units of norm 1
(for $p$ split the choices of $a$ give the valuation patterns $(a,e-a)$). Hilbert 90: every $t\in O_p^1$ is $\bar w/w$ with
$w\in K_p^\times$; for $p$ split or inert $w$ can be taken a unit ($\bar\varpi/\varpi=1$ for $\varpi=p$; for $p$ split
$O_p^1=\{(t,t^{-1})\}=\{\bar w/w\}$ directly), so $O_p^1\to U_{p^k}$ is onto: $O_p^1 \bmod p^k=U_{p^k}$. For $p$ ramified
$O_p^1/\{\bar w/w:w\in O_p^\times\}$ has order 2, generated by $\bar\pi/\pi$, which is $-1$ for $\pi=\sqrt{-d}$ (the fields
$d=2,3,7,\dots,163$) and $-i$ for $\pi=1+i$: in all nine fields it is the image of a global unit, and that unit lies in
$U_{p'^{k'}}$ for every other prime $p'\mid m$ (it has norm 1 and $p'$ is unramified). Since $(O/m)^\times=\prod_p(O/p^k)^\times$,
$U_m=\prod_pU_{p^k}$. Therefore $O^\times U_m \bmod m=\prod_{p|m}(O_p^1 \bmod p^k)$, and the right side of (2.1) is
$\prod_pR_p(n)$. (The $\zeta_{p}$ for $p\ne p'$ are units of norm $p^{e}$ at $p'$; changing $a$ multiplies by a power of
$\bar\pi/\pi\in O_{p'}^1$, absorbed.) ∎(a)

(b) For $g\in\bar U_m$ let $\mathcal P_g$ = rational primes $q\nmid m$, split, with $\{\bar\varpi/\varpi,\varpi/\bar\varpi\}\ni g$ mod
$mO^\times$. The class of $\bar\varpi/\varpi$ depends only on the class of the ideal $(\varpi)$ in the ray class group
$(O/m)^\times/O^\times$, so $\mathcal P_g$ is a union of Frobenius classes in the ray class field $K(m)$, which is Galois over
$\mathbb Q$ ($m$ is rational); prime ideals of degree one are equidistributed in the ray class group and $w\mapsto\bar w/w$
has fibres of equal size, so $\mathcal P_g$ has density $\alpha_g\in\{1/(2u_m),1/u_m\}$ among all primes, and
$\sum_{q\in\mathcal P_g}q^{-s}=\alpha_g\log\frac1{s-1}+$ (holomorphic on $\mathrm{Re}\,s\ge1$) (Artin $L$-functions, no zeros on the
line). The norms with no prime factor in $\mathcal P_g$ have Dirichlet series $\zeta(s)^{1/2-\alpha_g}\times$ (holomorphic,
nonzero on $\mathrm{Re}\,s\ge1$), so by Delange's theorem they number $\asymp X(\log X)^{-1/2-\alpha_g}$. A norm that is not
$m$-typical is, for some $g$, of the form $s\cdot a$ or $s\cdot q\cdot a$ with $s$ a product of squares $q'^2,q'\in\mathcal P_g$
(or higher powers), $q\in\mathcal P_g$, and $a$ free of $\mathcal P_g$; summing the bound $O((X/sq)(\log(2X/sq))^{-1/2-\alpha_g})$ over
$s$ (convergent) and $q$ ($\sum_q1/q\ll\log\log X$) gives (b). ∎

(c) Fix valuations $e_p<v_p(M)$ and write $n=\prod_pc_p^{e_p}\cdot n_1$ ($c_p=p$, or $N(\pi)$ for $p$ ramified),
$(n_1,M)=1$; $n\in\mathcal N$ iff $n_1\in\mathcal N$ and the $e_p$ are admissible. Count $n_1\in\mathcal N$ in a reduced class mod $M'$ by
characters $\psi$ mod $M'$: $\sum_{n\in\mathcal N,(n,M)=1}\psi(n)n^{-s}=\prod_{q\ \mathrm{split}}(1-\psi(q)q^{-s})^{-1}\prod_{q\ \mathrm{inert}}(1-\psi(q)^2q^{-2s})^{-1}
=\big(L(s,\psi)L(s,\psi\chi_K)\big)^{1/2}H_\psi(s)$, $H_\psi$ holomorphic and nonzero on $\mathrm{Re}\,s>1/2$ (class number one: norms
of elements = norms of ideals). This has a singularity at $s=1$ only for $\psi=\psi_0$ and for $\psi=\chi_K\psi_0$ (possible iff
the ramified prime divides $M$), and $\chi_K=1$ on norms prime to $d_K$: this is exactly the condition "unit part in the
index-2 subgroup $N(O_p^\times)$" at the ramified prime. For all other $\psi$ Delange gives $o(X/\sqrt{\log X})$. So $n_1$ is
equidistributed over the reduced classes that are local norms, which is $\nu_m$. The atom $p^{2k}N(O_p)$:
$n\in\mathcal N\cap p^{2k}\mathbb Z\iff n/p^{2k}\in\mathcal N$, relative density $p^{-2k}$ by regular variation. Joint statements:
same argument with all primes of $m$ at once. ∎ (d) follows from (a), (b), (c) and §1 ($N(\tilde B)$ is a finite union of
products of residue classes and atoms). ∎

*Remarks.* (1) Ideal moduli $\mathfrak m$: a set periodic mod $\mathfrak m$ is periodic mod $N\mathfrak m$; nothing changes.
(2) [COMPUTED, `nk_lg_structure.log`] $R(n)=\prod_pR_p(n)$ verified for $n=n_m\cdot q_1\cdots q_J$ ($q_j$ the first split primes
not dividing $m$), $m=4,5,8,9,10,25,65$ in $\mathbb Z[i]$ and $m=3,4,7,9,21,91$ in $\mathbb Z[\omega]$, 58 values of $n_m$
including all ramified and split valuations: equality from $J=1$ ($m=4,5,7,8,10$), $J=3$ ($m=25,21$), $J=4$ ($m=65,91$) on.
(3) [COMPUTED, `nk_formula_check.log`] counts to $X=10^7$: for $m=3,4,5,7$ the exceptional set is empty in the samples
(then $\bar U_m$ is trivial: the units already give $U_m$) and act/norms converges to $\mu_m(B)$ like $1/\log X$ (e.g. $m=5$:
$0.2423\to6/25$, $0.4393\to11/25$). For $m=10,21,25,65,91$ the exceptional proportion is large and almost stationary
(e.g. $m=65$, $B=A-A$, $|A|=2$: act/norms 0.0023, pred/norms 0.0154, $\mu=66/4225=0.0156$): the limit in (d) is approached
at the rate $(\log X)^{-1/(2u_m)}$, invisible in any computation. **Theorem LG is an asymptotic statement for fixed $m$.**
(4) What changes for other fields is recorded in §8.

## 3. The norm Kneser inequality

In this section a *local factor* is a triple $(\Lambda,N,\nu)$: $\Lambda=O_w$ for a quadratic étale algebra over a
nonarchimedean local field $F_v$ with ring of integers $\mathfrak o$ (split: $\mathfrak o\times\mathfrak o$, $N(x,y)=xy$; or the ring of
integers of a quadratic field extension), $\nu$ = Haar measure of $\mathfrak o$ restricted to $N(\Lambda)$, normalised. Lemma 1.1
holds verbatim (uniform fibres in the nonsplit case). $G=\prod_{i=1}^r\Lambda_i$, $N=(N_i)$, $\nu=\prod\nu_i$.

**Lemma L (two sets, one factor) [PROVED].** For nonempty compact open $X,Y\subset\Lambda$: $\nu(N(X-Y))\ge\min(|X|,|Y|)$.

*Proof.* Nonsplit: $\nu(N(X-Y))\ge|X-Y|\ge\max(|X|,|Y|)$ by uniform fibres. Split: $\Lambda=\mathfrak o\times\mathfrak o$, uniformiser
$\varpi$, $q=|\mathfrak o/\varpi|$. Let $A,B\subset\mathfrak o$ be the projections of $X,Y$ to the first coordinate (compact open) and
$X_x,Y_x\subset\mathfrak o$ the fibres. Let $j$ be the largest integer with $A\cup B\subset c+\varpi^j\mathfrak o$ for some $c$; replacing
$(x,y)$ by $((x-c)/\varpi^j,y)$ multiplies $|X|,|Y|$ by $q^j$ and $\lambda(N(X-Y))$ by $q^j$ too ($N(X-Y)=\varpi^jN(X'-Y')$), so
we may assume $j=0$. Let $x^*\in A$ maximise $|X_x|$ and $x^{**}\in B$ maximise $|Y_x|$ (finitely many distinct fibres). If
some $x'\in B$ has $x^*-x'\in\mathfrak o^\times$, pick $y'\in Y_{x'}$:
$N(X-Y)\supset(x^*-x')\cdot(X_{x^*}-y')$, of measure $|X_{x^*}|\ge\int_A|X_x|dx=|X|$. Symmetrically if some $x\in A$ has
$x-x^{**}$ a unit: $\ge|Y|$. Otherwise $B\subset x^*+\varpi\mathfrak o$ and $A\subset x^{**}+\varpi\mathfrak o$, and $x^*\in A$ gives
$A\cup B\subset x^*+\varpi\mathfrak o$, contradicting $j=0$. ∎

(The proof gives "$\ge|X|$ or $\ge|Y|$". "$\ge\max$" is false for split factors: $X=\{xy\equiv0\}$, $Y$ a point.
[COMPUTED, `nk_twoset.log`: exhaustive over all pairs for $p=2,3$, level 1, all three kinds: 0 violations of min, 8 and 144
violations of max for split 2, 3.])

**Theorem NK [PROVED].** For every nonempty compact open $X\subset G$: $\nu(N(X-X))\ge|X|$.

*Proof.* Induction on $r$; $r=1$ is Lemma L with $Y=X$ (or start from $r=0$). Let $G=G_1\times\Lambda$, $N=(N_1,N_2)$, and for
$a\in G_1$ let $X_a\subset\Lambda$ be the fibre. Then
$$N(X-X)=\bigcup_{a,a'}\{N_1(a-a')\}\times N_2(X_a-X_{a'}),$$
so the section of $N(X-X)$ over $s$ contains $N_2(X_a-X_{a'})$ for every pair with $N_1(a-a')=s$, and by Lemma L has
$\nu_2$-measure at least $m(s):=\sup\{\min(|X_a|,|X_{a'}|):N_1(a-a')=s,\ X_a,X_{a'}\ne\emptyset\}$. With
$A_\tau:=\{a:|X_a|\ge\tau\}$ ($\tau>0$): $m(s)\ge\tau\iff s\in N_1(A_\tau-A_\tau)$. Fubini and the induction hypothesis:
$$\nu(N(X-X))\ \ge\int m\,d\nu_1=\int_0^1\nu_1\big(N_1(A_\tau-A_\tau)\big)d\tau\ \ge\int_0^1|A_\tau|\,d\tau=\int_{G_1}|X_a|\,da=|X| .\qquad∎$$

**Corollary 3.1 (the inequality NK of the task) [PROVED].** $O$ the ring of integers of an imaginary quadratic field (any
class number), $\mathfrak m$ any nonzero ideal, $A\subset O/\mathfrak m$ nonempty: $\mu_{\mathfrak m}(A-A)\ge|A|/N(\mathfrak m)$. The same
for a CM field $K/F$ with the relative norm and $\nu_v$ on $O_{F,v}$.

### 3.2 Why the induction needs "min" and what else was tested

The statement that is stable under products is the two-set bound with $\min$ at the *new* factor combined with the
one-set bound on the *old* factors (layer cake). Tested and rejected or left open:
- $\nu(N(X-Y))\ge\max(|X|,|Y|)$: [FAILED] (false for one split prime, above).
- $\nu(N(X-Y))\ge\min(|X|,|Y|)$ on products $G$: [CONJECTURE; COMPUTED: no violation in 60000 random and structured
  pairs for each of split 2 × split 2, split 2 × inert 2, split 2 × split 3, split 3 × split 3]. The induction above gives
  only $\int_0^1\min(|A_\tau|,|B_\tau|)d\tau$, which can be smaller. Not needed.
- "Star" version: some $z_0\in X$ has $\nu(N(X-z_0))\ge|X|$: [PROVED for one factor (it is the proof of Lemma L);
  COMPUTED: exhaustive, no violation, for all subsets of split $2$, $3$, $2^2$, split 2 × split 2, split 2 × inert 2,
  ramified $\mathbb Z_2[i]$ mod 2 and 4; random for split 2 × 3, 5, 3 × 3]. Open in general; not needed.
- The route through Freiman's $3/2$ theorem (phase 3, Prop. 2.1) is superseded: counting classes of $C-C$ loses the
  structure that the largest fibre keeps.

### 3.3 Example: where the factor $(v_p+1)$ goes

$X=\{p\mid xy\}$ (union of the two conjugate prime ideals), one split prime: $|X|=2/p-1/p^2$ and $N(X)=p\mathbb Z_p$ has measure
$1/p<|X|$; but $N(X-X)=\mathbb Z_p$. A set can sit in the isotropic cone, its difference set cannot (unless it lies in one line).

### 3.4 Equality

**Theorem NK= [PROOF-DRAFT; COMPUTED].** Equality holds in Theorem NK iff $X$ is a coset of an open ideal of $G$.

*Proof.* "If": for an ideal $J=\prod J_i$, $N(J_i)$ is $\varpi^{\alpha+\beta}\mathfrak o$ (split, $J_i=\varpi^\alpha\mathfrak o\times\varpi^\beta\mathfrak o$)
or $N(\pi^j\Lambda)$, of $\nu_i$-measure $|J_i|$. "Only if": order the factors with the nonsplit ones first.
*All factors nonsplit:* $|X|\le|X-X|\le\nu(N(X-X))$ forces $|X-X|=|X|$, so $X$ is a coset of an open subgroup $H$, and
$H=N^{-1}(N(H))\supset\prod\Lambda_i^1\cdot H$; the norm-one units generate $\Lambda_i$ as an $\mathfrak o$-algebra (inert: an
element of order $q+1>2$ in the residue field; ramified: $i\in\mathbb Z_2[i]$, $\omega\in\mathbb Z_3[\omega]$, in general
$a+\sqrt{-d}$ with $a^2=1-d$), so $H$ is an ideal.
*Adding a split factor $\Lambda$:* equality forces (i) each nonempty $A_\tau$ to be an ideal coset in $G_1$ (induction) and
(ii) $\nu_2(\text{section at }s)=m(s)$ for a.e. $s$. Let $M=\max|X_a|$, $I=A_M=c+I_1$. For $a,a'\in I$ the section over
$N_1(a-a'+\text{ball})$ contains $N_2(X_a-X_{a'})$ and $m=M$ there, so $\nu_2(N_2(X_a-X_{a'}))=M$: for $a=a'$, $X_a=c_a+J_a$ is an
ideal coset ($r=1$ equality: after the rescaling in Lemma L, $A=\mathfrak o$, all fibres have measure $M$, and
$|X_x-X_{x'}|=|X_x|$ for unit $x-x'$ makes them cosets of one $\varpi^b\mathfrak o$ with the same centre); for $a\ne a'$,
$|J_a+J_{a'}|\le M$ gives $J_a=J_{a'}=:J$, and $\nu_2(N_2(c+J))=|J|$ iff $c\in J$ (split: if $c\notin J$ the measure is larger by a
factor $\ge q$, by the formulas of §1), so $c_a-c_{a'}\in J$. If some $a_1\notin I$ had a nonempty smaller fibre: $a-a_1\notin I_1$
for $a\in I$, and for every ideal $I_1$ and $d\notin I_1$ the set $N_1(d+I_1)$ is not contained in $N_1(I_1)$ (some coordinate
$d_i\notin J_i$; then $d_i+J_i$ contains elements whose norm has valuation below that of $N(J_i)$), and the part outside has
positive $\nu_1$-measure; there $m(s)<M$ but the section contains some $N_2(c_a-y+J)$, of measure $\ge|J|=M$: contradiction
with (ii). So $X=I\times(c'+J)$. ∎ (Draft status: the "a.e. $s$" bookkeeping is written tersely.)
[COMPUTED, `nk_exhaust*.log`: in all 12 exhaustive cases of §6 every equality case is an ideal coset.]

## 4. The archimedean place

**Lemma L$_\infty$ [PROVED].** For measurable $W,W'\subset\mathbb C$ of positive finite measure,
$\mathrm{Leb}\{|w-w'|^2:w\in W,w'\in W'\}\ge\frac1\pi\mathrm{area}^*(W-W')\ge\frac1\pi(\sqrt{|W|}+\sqrt{|W'|})^2\ge\frac4\pi\min(|W|,|W'|)$.
(The map $w\mapsto|w|^2$ sends area to $\pi\cdot$Lebesgue: uniform fibres; then Brunn–Minkowski.)

**Theorem NK$_\infty$ [PROVED].** For measurable $X\subset\mathbb C\times G$ of finite measure, with fibres $X_a\subset\mathbb C$
($a\in G$) depending only on $a$ mod some level:
$(\mathrm{Leb}\times\nu)\{(|w-w'|^2,N(a-a')):(w,a),(w',a')\in X\}\ge\frac4\pi(\mathrm{Leb}\times\mathrm{Haar})(X)$.
*Proof.* The induction step of Theorem NK with $G_1=G$ (Theorem NK) and the new factor $\mathbb C$ (Lemma L$_\infty$): the
section over $s\in N(G)$ has measure $\ge\frac4\pi\sup\min(|X_a|,|X_{a'}|)$ and the layer-cake identity gives the claim with
$A_\tau=\{a:|X_a|\ge\tau\}$, $\tau\in(0,\infty)$. ∎
Equality: discs $\times$ ideal coset (isodiametric equality in the first step) [HEURISTIC, not written].
For CM fields of degree $2g$ the same with $\mathbb C^g$, Reinhardt windows and the constant $(4/\pi)^g$ (phase 2, Prop. 3.1).

## 5. MS(K,1) for periodic sets

**Theorem P [PROVED for disc $\cap$ classes; PROOF-DRAFT for general windows (one marked step); uses Delange's theorem,
Chebotarev and Hecke; fixed data, $R\to\infty$].** Let $O$ be the ring of integers of
an imaginary quadratic field of class number one, $A_K$ the area of a fundamental cell, $m\ge1$, and for each $a\in O/m$ let
$W_a\subset\mathbb C$ be bounded and Jordan measurable, not all null. Put $S_R=\{z\in O:\ z/R\in W_{z \bmod m}\}$. Then
$$|S_R|\sim\frac{R^2}{A_K}\sum_a\frac{|W_a|}{N(m)},\qquad
D(S_R)=\big(\Theta+o(1)\big)\,b_K\frac{R^2}{\sqrt{2\log R}},\qquad
\Theta:=(\mathrm{Leb}\times\nu_m)\big\{(|w-w'|^2,\,N(a-a'+m\hat O_m))\big\},$$
the set in $\Theta$ being $\bigcup_{a,a'}\{|w-w'|^2:w\in \mathrm{int}\,W_a,w'\in \mathrm{int}\,W_{a'}\}\times N(a-a'+m\hat O_m)$, and
$$D(S_R)\ \ge\ (1-o(1))\,c_K\,\frac{|S_R|}{\sqrt{\log|S_R|}},\qquad c_K=\frac{4A_K}{\pi}b_K\quad(0.9730\text{ for }\mathbb Z[i],\ 0.7045\text{ for }\mathbb Z[\omega]).$$
In particular for $S_R=\{|z|\le R,\ z \bmod m\in A\}$: $D(S_R)/\mathcal N(4R^2)\to\mu_m(A-A)\ge|A|/N(m)$, so
$D(S_R)\ge(1-o(1))D(\text{disc with }|S_R|\text{ points})$, with asymptotic equality iff $A$ is a coset of an ideal
(Theorem NK=). The $o(1)$ is $O_{m,W}((\log R)^{-1/(2u_m)}\log\log R)$ from Theorem LG(b) plus the unspecified Delange rate in
LG(c); it is **not uniform in $m$**.

*Proof.* $n=N(d)$ is a squared distance of $S_R$ iff some $d$ with $N(d)=n$ has $d=z-z'$, $z/R\in W_a$, $z'/R\in W_{a'}$,
$a-a'\equiv d$. *Upper bound:* then $n/R^2\in\{|w-w'|^2\}$ for the closures and $n\in N(a-a'+m\hat O_m)$; by LG(c) and
Jordan measurability (norms are equidistributed in the archimedean variable $n/R^2$ jointly with $\nu_m$: partial summation
from LG(c), the count in a class being regularly varying) the number of such $n$ is $(\Theta+o(1))\mathcal N(R^2)$-normalised as
stated. *Lower bound:* let $n$ be $m$-typical with $(n/R^2,n)$ in the open set defining $\Theta$, at distance $\ge\eta$ from its
boundary in the first variable. Choose $a,a'$ and interior points $w,w'$ with $|w-w'|^2=n/R^2$ and $n\in N(a-a'+m\hat O_m)$.
By LG(a) there is $d\equiv a-a'$ mod $m$ with $N(d)=n$; but $d/R$ must also point in the direction of $w-w'$ up to $\eta$.
For this use LG(a) for the modulus $m$ together with angular sectors: the elements of norm $n$ in a given class are
$z_0\cdot$(products of $\bar\varpi/\varpi$), and for a typical $n$ these products are $\eta$-dense in angle *within each class*
[PROOF-DRAFT step: replace "two primes in each class $g$" in the definition of typical by "two primes in each class $g$
and each of $\lceil 4\pi/\eta\rceil$ angular sectors for $\arg(\bar\varpi/\varpi)$"; Hecke's equidistribution of prime ideals
in ray classes and sectors gives positive density for each of these finitely many sets of primes, and the proof of LG(b)
is unchanged; from elements $t_j$ of the kernel class with $\arg t_j\in(\eta/2,\eta)$, $j\le4\pi/\eta$ distinct primes,
the partial products reach every sector]. Then $z:=$ a lattice point of class $a$ within $O(m)$ of $Rw$ and $z'=z-d$ lie
in $R\,W_a$, $R\,W_{a'}$ for $R>R_0(\eta)$. Let $\eta\to0$. The last display is Theorem NK$_\infty$:
$\Theta\ge\frac4\pi\sum_a|W_a|/N(m)$, and $\log|S_R|\sim2\log R$. ∎

For $S$ = disc $\cap$ classes the angular step is not needed (the disc is rotation invariant: any $d$ with $|d|\le2R-O(m)$ in
a class of $A-A$ is a difference of two points of $S$), so that case is [PROVED] without the draft step.

**What Theorem P says for the campaign.** MS$(K,1)$ holds for every "adelic step set": finitely many residue classes,
each with its own window. The triangular-lattice disc is not beaten by any congruence construction, and the only
asymptotic ties are discs in ideal cosets (similar copies of the disc). This is the sharp form of phase 3, §2.

## 6. Computations (all [COMPUTED]; no counterexample)

**6.1 Exhaustive branch-and-bound for NK** (`nk_exhaust.py`; complete for violations and equality cases because a subtree
is cut only when $\nu(\text{types})\,|G|>|A|+\#$undecided).

| $G$ (kind : $p$ : level) | $|G|$ | nodes | violations | equality cases ∋ 0 | non-ideal equality |
|---|---|---|---|---|---|
| split 2:1; split 3:1; split 2:2; split 5:1 | 4; 9; 16; 25 | 5; 22; 238; 360 | 0 | 4; 4; 9; 4 | 0 |
| split 2:1 × split 2:1 | 16 | 501 | 0 | 16 | 0 |
| split 2:1 × inert 2:1 | 16 | 290 | 0 | 8 | 0 |
| split 2:1 × split 3:1 | 36 | 285540 | 0 | 16 | 0 |
| $\mathbb Z_2[i]$:1 × split 3:1; $\mathbb Z_3[\omega]$:1 × split 2:1 | 36; 36 | 117136; 20690 | 0 | 12; 12 | 0 |
| inert 2:1 × split 3:1; $\mathbb Z_2[i]$:1 × inert 3:1 | 36; 36 | 5007; 113031 | 0 | 8; 6 | 0 |
| $\mathbb Z_2[i]$:2 × split 2:1 | 64 | 2.2·10^7 | 0 | 20 | 0 |
| split 3:1 × split 3:1; split 2:1 × split 5:1; split 2:1 × 2:1 × 2:1 (7 min each, NOT exhaustive) | 81; 100; 64 | 6·10^7; 10^7; 6·10^7 | 0 | (partial) | 0 |

(Equality counts agree with the number of ideals: e.g. split 2 × split 2 has $4\cdot4=16$ ideals, split $2^2$ has 9.)
Abstract factors "split 2 × split 3" do not occur in a class-number-one field but do in CM fields and for $h>1$.

**6.2 Two-set and star variants**: `nk_twoset.log`, see §3.2.

**6.3 Direct enumeration of $D(S)$** (`nk_direct.py`, FFT autocorrelation, $\mathbb Z[i]$, $m=65$, $R=150,300,500$;
ratio = $D(S)/D$(disc with $|S|$ points); limit = $\mu/\kappa$ of Theorem P):

| $A$ | $\kappa$ | limit | ratio at $R=150,300,500$ |
|---|---|---|---|
| ideal $(2+i)$; ideal $(2+i)(3+2i)$ | 0.2; 0.0154 | 1; 1 | 1.001, 1.000, 1.000; 0.993, 1.000, 1.000 |
| $(2+i)\cup(3+2i)$ | 0.2615 | 3.82 | 3.534, 3.581, 3.604 |
| $(2+i)\cup(2-i)$ | 0.36 | 2.78 | 2.619, 2.643, 2.657 |
| $(2+i)(3+2i)\cup(2-i)(3-2i)$ | 0.0305 | 32.8 | 22.6, 25.6, 26.8 |
| three of the four ideals of norm 65 | 0.0419 | 23.9 | 17.2, 19.1, 20.0 |
| $(2+i)(3+2i)+\{0,1\}$ | 0.0308 | 32.5 | 5.40, 5.91, 6.22 |
| $N(z)\equiv0$ mod 65 | 0.0533 | 18.8 | 14.3, 15.5, 16.0 |
| "cross" $(5)(3+2i)+\{0,1\}\ \cup\ (13)(2+i)+\{0,1\}$ | 0.0083 | 120.7 | 28.7, 33.4, 36.0 |

Ratios increase towards the limit, slowly where $\bar U_m$-coverage matters (rows 7, 9), as Theorem LG(b) predicts.
(0.993 in row 2 at $n=1093$ is the interpolation noise of the reference curve noted in phase 3.)

**6.4 What was not found.** No set with $\mu_m(A-A)<|A|/N(m)$; no non-ideal equality; nothing below ratio 1 in direct
enumeration beyond reference noise at $n\approx10^3$.

**6.5 A caveat for finite configurations [HEURISTIC].** For large $m$ and realistic $R$ the count of norms represented by
$A-A$ is far *below* $\mu_m(A-A)\mathcal N$ (norms with few prime factors are represented by few classes). Theorem P does not
exclude that a periodic set with modulus growing with $R$ has ratio $<1$ at some finite $R$; in the regime
$\log\log R\ll u_m$ the relevant measure is closer to $N_*$(Haar) than to $\nu$, and for $N_*$(Haar) the inequality
"$\ge|X|$" is trivial ($|X-X|\ge|X|$) with equality for all subgroup cosets, not only ideals. I see no mechanism for a
gain (non-ideal sublattices are bad at every $R$ in phase 3), but the uniform statement is not proved.

## 7. Task 2: the bridge to arbitrary sets of positive density

### 7.1 Literature (searched 19 Dec 2026: WebSearch, alphaXiv full text; statements read in the sources named)

- **Følner's theorem** [SOURCE-CLAIM, read in Bienvenu–Griesmer–Le–Lê, *Bohr sets in sumsets III*, arXiv:2603.11376, Thm 1.2,
  citing E. Følner, Math. Scand. 2 (1954) 5–18 and 224–226]: if $A\subset G$ (discrete abelian group, e.g. $\mathbb Z^2$) has
  positive upper Banach density then $A-A\supset B\setminus E$, $B$ a Bohr set, $d^*(E)=0$. The exceptional set is
  unavoidable (Kříž 1987; Griesmer, Discrete Anal. 2021: $A-A$ need contain no Bohr neighbourhood of any point).
- **No quantitative form** [SOURCE-CLAIM, N. Hegyvári, I. Z. Ruzsa, *Additive structure of difference sets and a theorem of
  Følner*, Australas. J. Combin. 64 (2016) 437–443, §4, announced without proof]: "For every $\alpha<1/2$, $k$, $\eta>0$ there
  is $A\subset\mathbb Z$, $d(A)>\alpha$, such that $d(V\setminus(A-A))>0$ for every Bohr $(k,\eta)$-set $V$": rank and radius
  in Følner's theorem cannot be bounded in terms of the density. Their finite statement (also without proof): for
  $A\subset\mathbb Z_m$, $|A|\ge\alpha m$, there are $k,\eta$ depending on $\alpha,\varepsilon$ such that $A+A-A-a$ contains a
  Bohr $(k,\eta)$-set for all but $\varepsilon m$ elements $a\in A$ (three summands, not two). Bienvenu et al. (2026) say of
  their own results: "All the results in our paper are qualitative".
- **Bogolyubov–Ruzsa (four or more summands)** [SOURCE-CLAIM]: $2A-2A\supset$ Bohr set of rank $O(\log^4(1/\alpha))$, radius
  $\gg\alpha^{1/2}$ (Croot–Łaba–Sisask, Combin. Probab. Comput. 22 (2013), Thm 7.5, arXiv:1103.6000; after Sanders, Anal. PDE 5
  (2012) 627–655); rank $O(\log^2(2/\alpha))$ for $3A-3A$ (arXiv:2311.04125, abstract). Not usable: we have two summands.
- **$L^p$ almost periodicity** [SOURCE-CLAIM, Croot–Łaba–Sisask, Thm 1.2]: for $f:G\to\mathbb C$ on a finite abelian group there
  is a Bohr set $T$ of rank $\le Cp/\epsilon^2$ and radius $c\epsilon$ with $\|f(\cdot+t)-f\|_{L^p}\le\epsilon\|\hat f\|_{\ell^1}$,
  $t\in T$; with $f=1_A*1_{-A}$, $\|\hat f\|_{\ell^1}=\alpha$. This gives: $A+B$ contains a *translate* of any $e^{p}$-element
  subset of $T$; it does **not** give "$A-A\supset(1-\varepsilon)$ of a Bohr set of complexity bounded in $\alpha,\varepsilon$",
  because $|T|/|G|\ge(c\epsilon)^{Cp/\epsilon^2}$ is far smaller than the $L^p$ error.
- **Arithmetic regularity** [SOURCE-CLAIM, from memory, not re-read today]: B. Green, GAFA 15 (2005) 340–376; B. Green, T. Tao,
  *An arithmetic regularity lemma, an associated counting lemma, and applications*, Bolyai Soc. Math. Stud. 21 (2010)
  261–334: $1_A=f_{str}+f_{sml}+f_{unf}$ with $f_{str}$ a Lipschitz function of boundedly many characters (complexity $M$),
  $\|f_{sml}\|_2\le\varepsilon$, $\|\hat f_{unf}\|_\infty\le1/\mathcal F(M)$ for any prescribed growth function $\mathcal F$;
  bounds of tower type. This is the version that gives "$(1-\varepsilon)$ of a Bohr-type set" for $A-A$ with complexity
  bounded in $\alpha,\varepsilon$ (tower); I found no better-quantified two-summand statement, and Hegyvári–Ruzsa suggests
  that the $\varepsilon$-dependence is essential.
- Relative (sparse) settings [SOURCE-CLAIM, from memory]: B. Green, T. Tao, *Restriction theory of the Selberg sieve, with
  applications*, J. Théor. Nombres Bordeaux 18 (2006) 147–182 ($\ell^p$ restriction for Selberg majorants); L. Matthiesen,
  *Linear correlations amongst numbers represented by positive definite binary quadratic forms*, Acta Arith. 154 (2012)
  235–306 (pseudorandom majorants for representation functions). To be read before any claim about ML1.

### 7.2 Why "$(1-\varepsilon)$ of a Bohr set" is not the right statement  [PROVED observation]

$D(S)=\#\{n: N^{-1}(n)\cap(S-S)\ne\emptyset\}$. If $S-S\supset\Phi\setminus E$ with $|E|\le\varepsilon|\Phi|$, the norms of $\Phi$
that are lost are those with $N^{-1}(n)\cap\Phi\subset E$; since $\sum_{n\le X}r(n)=\pi X$ against $\mathcal N(X)\asymp X/\sqrt{\log X}$,
a set $E$ of size $\varepsilon X$ can contain the full fibres of *all* norms once $\varepsilon\gg1/\sqrt{\log X}$. Uniform
counting measure on differences is the wrong measure. The right one is the **fibre weight**: for a set $\Phi$ of
differences put $w_\Phi(d)=1_\Phi(d)/\#(N^{-1}(N(d))\cap\Phi)$, so that $\sum_dw_\Phi(d)=\#N(\Phi)$ and
$$\#N(\Phi\setminus E)\ \ge\ \#N(\Phi)-\sum_{d\in E}w_\Phi(d).\tag{7.1}$$
So the bridge needs: $S-S$ contains all of a structured set $\Phi$ up to a set of small $w_\Phi$-mass. Since
$w_\Phi\le C\cdot w$, $w(d):=1/r(N(d))$, for well-distributed fibres, this is a statement about the multiplicative weight
$w$ (mean $\asymp1/\sqrt{\log X}$, a "dimension-1/2 sieve weight" $\approx2^{-\omega_{split}}$): a **relative Følner
theorem**.

### 7.3 The reduction  [HEURISTIC outline; (R2) is proved]

Let $S\subset O\cap\{|z|\le R\}$, $|S|=\delta|O\cap B_R|$, $\varepsilon>0$.
- **(R1) Regularity.** $1_S=f_{str}+f_{sml}+f_{unf}$ on $(\mathbb Z/L)^2$, $L\approx 4R$:
  $f_{str}(z)=F(z/R,\ z \bmod q,\ \psi(z))$, $\psi(z)=(\mathrm{Re}(\alpha_jz))_j\in\mathbb T^k$ with the $\alpha_j$ "irrational"
  (far from rationals of denominator $\le Q$ and $|\alpha_j|\gg1/R$), $F\in[0,1]$ Lipschitz, $\int F=\delta$.
- **(R2) Structured model = NK.** Put $X_\tau=\{(w,a):\int_{\mathbb T^k}F(w,a,\cdot)\ge\tau\}\subset\mathbb C\times O/q$. If ML2
  holds, the irrational coordinates are averaged out on a typical fibre, and the norms represented by
  $\Phi:=\{d:f_{str}*\tilde f_{str}(d)\ge c\}$ are, up to $\varepsilon\mathcal N$, those of the adelic difference sets
  $X_\tau-X_\tau$: by Theorem NK$_\infty$ (applied to $X_\tau$ with $\tau\approx\varepsilon$, of measure $\ge\delta-\varepsilon$ in the
  normalisation of Theorem P) $\#N(\Phi)\ge(1-O(\varepsilon/\delta))\,c_K|S|/\sqrt{\log|S|}$. **So the Bohr-set analogue of NK is "density", as the task
  suspected: an irrational Bohr set of density $\beta$ represents $(1-o(1))$ of the norms that its rational/archimedean
  hull represents (its ratio to the disc is $\to1/\beta$, cf. the Bohr row 3.6 in phase 3), and the sharp inequality is
  entirely Theorem NK$_\infty$.** [the passage from sets to $[0,1]$-valued $F$ and thresholds $c$ costs $\varepsilon$; not written]
- **(R3) Error terms via (7.1).** $E=\{d\in\Phi:1_S*1_{-S}(d)=0\}\subset\{|h(d)|\ge c/2\}$, $h=1_S*1_{-S}-f_{str}*\tilde f_{str}$.
  Terms with $f_{sml}$ are $\le2\varepsilon$ *pointwise* (Cauchy–Schwarz), harmless. Terms with $f_{unf}$: $\hat h$ has
  $\|\hat h\|_{\ell^1}\le2$ and $\|\hat h\|_\infty\le1/\mathcal F(M)$, and
  $\sum_dw(d)|h(d)|^2=\sum_{\theta,\theta'}\hat h(\theta)\overline{\hat h(\theta')}\hat w(\theta'-\theta)\le\|\hat h\|_{\ell^1}^{2-1/p}\|\hat h\|_\infty^{1/p}\|\hat w\|_{\ell^p}$
  (Hölder). With ML1 this is $\le C_p\mathcal F(M)^{-1/p}\hat w(0)$, and $\hat w(0)\asymp\mathcal N/R^2$; the factor
  $1/\beta(M)$ lost in passing from $w$ to $w_\Phi$ is beaten by choosing $\mathcal F$. Then (7.1) gives
  $D(S)\ge\#N(\Phi)-\varepsilon\mathcal N$.

**Conclusion [CONDITIONAL on ML1, ML2 and the unwritten details of (R2), (R3)]:** MS$(K,1)$ for $K=\mathbb Q(i),\mathbb Q(\sqrt{-3})$:
every $S$ of density $\delta$ in a disc has $D(S)\ge(1-o_\delta(1))c_K|S|/\sqrt{\log|S|}$ (rate of tower type in
$1/\delta$, composed with the $(\log R)^{-1/(2u_q)}$ of Theorem LG).

**ML1 (restriction for the fibre weight) [CONJECTURE].** For $w(d)=1/r(N(d))$ on $O\cap B_{2R}$, extended to $(\mathbb Z/L)^2$:
there are $p<\infty$ and $C$ with $\big(\sum_\theta|\hat w(\theta)|^p\big)^{1/p}\le C\,\hat w(0)$, uniformly in $R$.
(Expected from Green–Tao's restriction theorem for sieve majorants: $w\le2^{-\omega_{split,\le R^\gamma}}$, which is a
truncated multiplicative divisor-type weight of dimension $1/2$ over $\mathbb Z[i]$.)

**ML2 (fibres in irrational Bohr sets) [CONJECTURE].** Let $\alpha_1,\dots,\alpha_k\in\mathbb C$ be such that no nontrivial
integer combination of small height is within $R^{-1+\gamma}$ of $q^{-1}O^\vee$ for $q\le Q$. Then for all but
$\varepsilon\mathcal N(X)$ norms $n\le X\asymp R^2$, the points $\big(\arg z,\ z \bmod q,\ (\mathrm{Re}(\alpha_jz))_j\big)$,
$z\in N^{-1}(n)$, come within $\eta$ of every point of the product of the circle, the set $\prod_pR_p(n)$ and $\mathbb T^k$
that is allowed by the local data. (For $k=0$ this is Theorem LG plus Hecke; for $k\ge1$ it is a statement about
$\sum_n\frac1{r(n)}\big|\sum_{N(z)=n}e(\mathrm{Re}(\alpha z))\big|^2$-type sums, i.e. about pairs $z,z'$ of equal norm,
$z'=z\,\bar\beta/\beta$: a bilinear exponential sum over $\beta$ and the cofactor.)

### 7.4 Assessment

- MS$(K,1)$ is now a **theorem for periodic and window-periodic sets** (fixed modulus), with the sharp constant and
  equality cases; the "adelic Brunn–Minkowski inequality" conjectured in phase 3, §2.2 Remark (1) is proved, and it is
  elementary. This removes the main uncertainty about the *truth* of MS$(K,1)$: the extremal problem for the structured
  model is solved, and irrational structure only loses.
- For arbitrary dense sets, MS$(K,1-\varepsilon)$ is **not yet proved, but the missing part is now analytic, not
  combinatorial**: ML1 and ML2. ML1 looks like an application of existing restriction theory (my estimate: provable,
  0.8). ML2 is new; its rational and angular part is done (Theorem LG), the irrational part needs a bilinear
  exponential-sum estimate over norm fibres with the weight $1/r$ (my estimate: provable for fixed $k$, 0.65; a few weeks
  of work for someone fluent in type I/II sums). The regularity bookkeeping (R1)–(R3) with thresholds is routine but
  long. Overall: MS$(\mathbb Q(i),1-\varepsilon)$ and MS$(\mathbb Q(\sqrt{-3}),1-\varepsilon)$ for fixed $\delta$ are within reach
  (0.6), with tower-type dependence on $\delta$.
- **For the application (Targets 4–6) fixed $\delta$ is what is needed** ($\delta\ge\delta_0(T^*)$), but for higher-degree CM
  fields $K$ (Target 4 needs only $\theta>0.46$): Theorem NK and NK$_\infty$ hold verbatim for CM fields (local factors over
  $F_v$, Reinhardt windows); Theorem LG needs class groups, the unit group of $F$ and the elements-versus-ideals issue of
  phase 4 Theorem A; ML1, ML2 need the analogues over $F$. With a factor 2.2 of room it may be easier there to prove a
  non-sharp version: e.g. replace NK by its trivial consequence for one-sided sets.
- Not addressed: uniformity when the structure (modulus, number of frequencies) grows with $R$, i.e. densities
  $\delta\to0$; there MS$(K,1)$ is false in general (subfield sets, phase 3).

## 8. Other fields (what is and is not covered)

- Theorems NK, NK=, NK$_\infty$: any finite set of places of any CM extension $K/F$ (or any quadratic étale situation);
  [PROVED] as stated in §3–4.
- Theorem LG, P: proved for the nine class-number-one imaginary quadratic fields. For $h_K>1$ [HEURISTIC]: replace $O$ by an
  ideal class' worth of norm forms; "norms of elements of $\mathfrak a$" are norms of integral ideals in the class of
  $\mathfrak a^{-1}$ times $N\mathfrak a$; the typical-$n$ argument works in the ray class group mod $m$ (the group generated by
  the classes of $\bar{\mathfrak q}/\mathfrak q$ is the full kernel of the norm on ideal classes only up to genus theory: norms
  in a fixed genus, then all classes of the principal genus coset are hit). At ramified primes the element $\bar\pi/\pi$
  is no longer a global unit when several primes ramify, and the local-global statement must be made for the product
  over ramified primes jointly (a finite 2-group of sign conditions, the genus characters). The measure becomes $\nu_m$
  restricted to a genus. I expect NK to survive (the inequality is about differences, and $0$ is in every genus
  class' closure at high level), but this is not checked.
- Non-maximal orders: the local ring at primes dividing the conductor is not $O_p$; Theorem NK then applies with the
  order's local ring only if its norm map has the same structure, which it does not; phase 3 found these sets worse
  (1.45–2.3), consistent with Theorem P applied to the order as a periodic subset of $O$.

## 9. Files (`../code/D/`)

| file | content | run time |
|---|---|---|
| `nk_local.py`, `nk_local.log` | local factors, type sets $T(d)$ by brute-force lifting, atoms, $\nu_p$, check of Lemma 1.1 | 20 s |
| `nk_exhaust.py`, `nk_exhaust_small.log`, `nk_exhaust_mixed.log`, `nk_exhaust_bg.log` | branch-and-bound for NK; usage `python3 nk_exhaust.py split:2:1 split:3:1 --limit=120`; logs `nk_exhaust_small.log` (first three rows of §6.1), `nk_exhaust_mixed.log`, `nk_exhaust_bg.log` (time-limited runs) | 1 s to 7 min |
| `nk_twoset.py`, `nk_twoset.log` | two-set (min, max) and star inequalities | 3 min |
| `nk_formula_check.py`, `nk_formula_check.log` | act / pred / $\mu$ for $m=3,4,5,10,25,65$ ($\mathbb Z[i]$), $2,3,7,21,91$ ($\mathbb Z[\omega]$), $X\le10^7$ | 5 min |
| `nk_lg_structure.py`, `nk_lg_structure.log` | $R(n)=\prod R_p(n)$ for norms with $J$ split prime factors | 1 min |
| `nk_direct.py`, `nk_direct.log` | $D(S)$ by FFT for periodic sets mod 65, $R\le500$ | 4 min |
