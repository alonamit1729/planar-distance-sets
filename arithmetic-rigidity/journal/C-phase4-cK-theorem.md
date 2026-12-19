# Investigator C, phase 4: the model-set constant $c_K$ as theorems

Written 19 Dec 2026. Scripts and logs: `../code/C/p4/` (list in §9). Text is LaTeX-ready (math in `$...$`).
Tags: **[PROVED]** complete proof here; **[PROVED-GIVEN: X]** complete proof here from the named published theorem X;
**[HYPOTHESIS]**; **[COMPUTED]**; **[HEURISTIC]**. Nothing here has been seen by the reviewer.

## 0. Summary

1. **Theorem A (norms in boxes)** [PROVED-GIVEN: Hecke's theorem (H), Delange's theorem (D), Hasse's norm theorem].
   For every CM field $K$ (any class groups, any unit index), every fractional ideal $\mathfrak a$ of $O_K$:
   the number of totally positive $\delta\in F$ with $\sigma_j(\delta)\le X_j$ $(1\le j\le g)$ that are relative norms
   $N_{K/F}(z)$ of elements $z\in\mathfrak a$ is
   $(\beta_K+o(1))\,x/(\sqrt{d_F}\,N\mathfrak a\,\sqrt{\log x})$, $x=\prod X_j$,
   $\beta_K=2^{1-r}\sqrt{L(1,\chi)E/(\pi\rho_F)}$, **uniformly in the shape of the box**.
2. **Theorem B (distances)** [PROVED-GIVEN: same]. $D(M)=(c_K+o(1))\,n/\sqrt{\log n}$ for $M=\mathfrak a\cap W_R$, every
   polydisc $W_R$ with $\prod R_j\to\infty$ (no balance condition), and for $M=\mathfrak a\cap tW$, $W$ any fixed
   convex body invariant under the coordinate torus ("Reinhardt"), $t\to\infty$; with
   $c_K=2^{1-r}(2/\pi)^g\sqrt{d_FN\mathfrak d}\,\sqrt{L(1,\chi)E/(\pi\rho_F)}$, the formula of phase 2. So items
   (i), (ii), (iii) of the reviewer's list are closed for CM fields; no hypothesis is left in rungs (a), (b), (c).
3. **Theorem C (comparison)** [PROVED-GIVEN: Louboutin's residue bound (L1), Louboutin's bound for $L(1,\chi)$ (L2),
   Chevalley's ambiguous class number formula; COMPUTED: nine certified cyclotomic values].
   **For every CM field $K$ of every degree, other than $\mathbb Q(\sqrt{-3})$ and $\mathbb Q(i)$: $c_K\ge 1.066$.**
   ($c_{\mathbb Q(i)}=0.97304$, $c_{\mathbb Q(\sqrt{-3})}=0.70450$.) There is no $g_0$ and no gap: the new ingredient is
   the genus bound $h^-\ge 2^{r-1}$, which makes every ramified prime help, after which
   $\sqrt{d_F}/(e\log d_F/(2(g-1)))^{g-1}\ge 1$ for **all** $d_F$ and Odlyzko's bounds are not needed. The sextic
   enumeration asked for in the task is not needed either.
4. Not proved: anything for non-CM fields (§7), non-maximal orders in degree $\ge 4$, windows that are not
   Reinhardt (only an upper-bound statement), rates of convergence.

Notation. $K$ a CM field of degree $2g$, embedded in $\mathbb C$ by $\sigma_1=\mathrm{id}$; $c$ complex conjugation;
$F=K\cap\mathbb R$, totally real of degree $g$; $\sigma_1,\dots,\sigma_g$ the embeddings of $F$, each extended to $K$;
$N=N_{K/F}$, so $\sigma_j(N(z))=|\sigma_j(z)|^2$. $d_F$, $d_K$ discriminants, $\mathfrak d$ the relative discriminant,
$|d_K|=d_F^2\,N\mathfrak d$. $\chi$ the quadratic Hecke character of $K/F$; $\rho_F$ the residue of $\zeta_F$ at $1$;
$\mathrm{Ram}$ the set of finite primes of $F$ ramified in $K$, $r=|\mathrm{Ram}|$;
$E=\prod_{\mathfrak p\in\mathrm{Ram}}(1-N\mathfrak p^{-1})^{-1}\prod_{\mathfrak p\ \mathrm{inert}}(1-N\mathfrak p^{-2})^{-1}$.
$U=O_F^\times$, $U^+$ the totally positive units. $I_F$ the group of fractional ideals of $F$, $P^+$ the subgroup of
principal ideals with a totally positive generator, $\mathrm{Cl}^+=I_F/P^+$, $h^+=|\mathrm{Cl}^+|$.
$B(X)=\{v\in\mathbb R^g: 0<v_j\le X_j\}$ for $X\in\mathbb R_{>0}^g$; an element $\delta\in F$ is identified with
$(\sigma_j\delta)_j$. $e(t)=e^{2\pi i t}$.

---

## 1. Statements

**Theorem A.** Let $K$ be a CM field, $\mathfrak a$ a fractional ideal of $O_K$, $\mathfrak n_0=N_{K/F}(\mathfrak a)$
(an ideal of $F$; $N_{F/\mathbb Q}\mathfrak n_0=N_{K/\mathbb Q}\mathfrak a=:N\mathfrak a$). For $X\in\mathbb R^g_{>0}$ let
$$A_{\mathfrak a}(X)=\#\{\delta\in B(X):\ \delta=N_{K/F}(z)\ \text{for some } z\in\mathfrak a\}.$$
Then, as $x=\prod_jX_j\to\infty$, uniformly in $X$,
$$A_{\mathfrak a}(X)=(\beta_K+o(1))\,\frac{x}{\sqrt{d_F}\;N\mathfrak a\;\sqrt{\log x}},\qquad
\beta_K=2^{1-r}\sqrt{\frac{L(1,\chi)\,E}{\pi\,\rho_F}} .$$
The same holds for $A'_{\mathfrak a}(X)=\#\{\delta\in\mathfrak n_0\cap B(X):\delta\in N_{K/F}(K^\times)\}\ \ge A_{\mathfrak a}(X)$,
and $A'_{\mathfrak a}(X)-A_{\mathfrak a}(X)=O\big(x(\log x)^{-1/2-\kappa}\big)$ for some $\kappa=\kappa(K)>0$.

**Theorem B.** Let $K$, $\mathfrak a$ be as above and
$$c_K=\Big(\frac2\pi\Big)^g\sqrt{d_F\,N\mathfrak d}\;\beta_K
=2^{1-r}\Big(\frac2\pi\Big)^g\sqrt{d_F\,N\mathfrak d}\,\sqrt{\frac{L(1,\chi)E}{\pi\rho_F}} .$$
(a) (polydiscs) For $R\in\mathbb R^g_{>0}$ let $M_R=\{z\in\mathfrak a:|\sigma_j z|\le R_j\ (1\le j\le g)\}\subset\mathbb C$,
$n=|M_R|$, and $D(M_R)$ the number of distinct nonzero distances between points of $M_R$. Then, as
$\prod_jR_j\to\infty$, uniformly in $R$,
$$n=(1+o(1))\frac{(2\pi)^g\prod_jR_j^2}{\sqrt{|d_K|}\,N\mathfrak a},\qquad D(M_R)=(c_K+o(1))\frac{n}{\sqrt{\log n}} .$$
(b) (Reinhardt windows) Let $W\subset\mathbb C^g$ be a compact convex set with nonempty interior, invariant under
$(w_j)\mapsto(e^{i\theta_j}w_j)$ for all real $\theta_j$, and $M_t=\{z\in\mathfrak a:(\sigma_jz)_j\in tW\}$. Then
$D(M_t)=(c_K+o(1))\,|M_t|/\sqrt{\log|M_t|}$ as $t\to\infty$, with the same $c_K$.
(c) In both cases $D(M)\le D_{\rm box}(M):=\#N\big((\mathfrak a\cap 2W)\setminus 0\big)$ and
$D(M)/D_{\rm box}(M)\to1$.

In particular $c_K$ does not depend on $\mathfrak a$, on the shape of the polydisc, or on the Reinhardt window.

**Theorem C.** Let $K$ be a CM field of degree $2g$, $K\ne\mathbb Q(\sqrt{-3}),\mathbb Q(i)$. Then $c_K\ge1.066$. More
precisely: $c_K\ge1.118$ if $g=1$; $c_K\ge1.089$ if $g=2$; $c_K\ge1.066$ if $g=3$; $c_K\ge1.19$ if $g\ge4$; in
general $c_K^2\ge\frac{3\sqrt3}{4\pi}(8/\pi)^g/w$ for $g\ge2$, and $c_K\ge0.227\,(8/\pi)^{g/2}/g\to\infty$ as
$g\to\infty$. Consequently, by Theorem B, among all
model sets $\mathfrak a\cap W$ ($K$ CM, $\mathfrak a$ an ideal of the maximal order, $W$ a polydisc or a dilated
Reinhardt body) **only those of the triangular and the square lattice satisfy
$D\le n/\sqrt{\log n}$ for large $n$**, and
$$c_K\ \ge\ 1.066\ >\ 1\ >\ c_{\mathbb Q(i)}=0.9730\ >\ c_{\mathbb Q(\sqrt{-3})}=0.7045 .$$

---

## 2. Cited theorems (the only non-elementary inputs)

**(H) Hecke.** Let $\omega$ be a Grössencharacter of $F$ modulo an integral ideal $\mathfrak m$: a character of the
group $I^{\mathfrak m}$ of ideals prime to $\mathfrak m$ such that $\omega((a))=\omega_f(a)\,\omega_\infty(a)$ for all
$a\in O_F$ prime to $\mathfrak m$, with $\omega_f$ a character of $(O_F/\mathfrak m)^\times$ and $\omega_\infty$ a
continuous character of $(F\otimes\mathbb R)^\times$. Put $L(s,\omega)=\sum_{(\mathfrak n,\mathfrak m)=1}\omega(\mathfrak n)N\mathfrak n^{-s}$.
(H1) If $\omega$ is not of the form $N^{it}$ on $I^{\mathfrak m}$, then $L(s,\omega)$ extends to an entire function;
$\zeta_F(s)$ is meromorphic with only a simple pole at $s=1$, residue $\rho_F$. (H2) $L(1+it,\omega)\ne0$ for
all real $t$ (for $\omega=1$: $t\neq0$). The same for $K$ in place of $F$.
References: E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen. II*,
Math. Z. **6** (1920), 11–51 (continuation, functional equation, non-vanishing on $\mathrm{Re}\,s=1$ and equidistribution
of prime ideals); J. Neukirch, *Algebraic Number Theory*, Springer 1999, Ch. VII, §6 (definition, Def. 6.1 and
Prop. 6.9) and §8 (Theorem 8.5: continuation for primitive characters; an imprimitive $L$-function differs by
finitely many Euler factors, holomorphic and non-zero for $\mathrm{Re}\,s>0$); S. Lang, *Algebraic Number Theory*, 2nd
ed., Springer 1994, Ch. XV (non-vanishing on $\mathrm{Re}\,s=1$ for all Hecke characters, and "equidistribution in
sectors"); W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer 2004, Ch. 7.
[Exact theorem numbers in Lang and Narkiewicz are to be checked against the books; I had no access to them.]

**(D) Delange.** Let $a_n\ge0$, $f(s)=\sum_{n\ge1}a_nn^{-s}$ convergent for $\mathrm{Re}\,s>1$, and suppose that for
$\mathrm{Re}\,s>1$
$$f(s)=(s-1)^{-\omega}g(s)+h(s)$$
with $\omega>0$ real and $g,h$ holomorphic on an open set containing $\{\mathrm{Re}\,s\ge1\}$. Then
$\sum_{n\le y}a_n=\big(g(1)/\Gamma(\omega)+o(1)\big)\,y(\log y)^{\omega-1}$ as $y\to\infty$.
Reference: H. Delange, *Généralisation du théorème de Ikehara*, Ann. Sci. École Norm. Sup. (3) **71** (1954),
213–242, Théorème III; restated in Narkiewicz, loc. cit., Appendix II, Theorem I, and in G. Tenenbaum,
*Introduction to Analytic and Probabilistic Number Theory*, Ch. II.7. ($\omega=1$ is the Wiener–Ikehara
theorem. We only apply it with $g(1)\ne0$.)
[The numbering "Théorème III" is from memory of the paper and of Narkiewicz's appendix; the numdam record
(10.24033/asens.1023) was confirmed, the text was not opened.]

**(N) Hasse's norm theorem and local symbols.** For the quadratic extension $K/F$ and a place $v$ of $F$ let
$\eta_v:F_v^\times\to\{\pm1\}$ be the local norm residue symbol ($\eta_v(a)=1$ iff $a$ is a norm from
$K\otimes_FF_v$). Then: $\eta_v=1$ if $v$ splits; $\eta_v(a)=(-1)^{v(a)}$ if $v$ is finite and inert;
$\eta_v$ is nontrivial on $O_v^\times$ and trivial on $1+\mathfrak p^{f}$ for some $f\geq 1$ if $v=\mathfrak p$ is ramified; $\eta_v=\mathrm{sgn}$ at
the real places (all ramified, $K$ being CM); $\prod_v\eta_v(a)=1$ for $a\in F^\times$; and $a\in N(K^\times)$ iff
$\eta_v(a)=1$ for all $v$. (Neukirch, Ch. V §1 and Ch. VI, Theorem 5.5 and Cor. 4.5; or any class field theory text.)

**(L1) Louboutin's residue bound.** For every number field $F$ of degree $m>1$:
$\rho_F\le\big(e\log d_F/(2(m-1))\big)^{m-1}$. Reference: S. Louboutin, *Explicit bounds for residues of Dedekind zeta
functions, values of L-functions at s = 1, and relative class numbers*, J. Number Theory **85** (2000), 263–282,
Theorem 1; also Canad. J. Math. **53** (2001), 1194–1222, Theorem 1. [Statement confirmed in Louboutin's survey,
RIMS Kôkyûroku 1512-16, Theorem 1, where both sources are given.]

**(L2) Bound for $L(1,\chi)$, even characters.** For a primitive even Dirichlet character $\chi$ of conductor $f>1$:
$|L(1,\chi)|\le\frac12(\log f+\kappa_0)$, $\kappa_0=2+\gamma-\log(4\pi)=0.0462$. References: S. Louboutin, *Majorations
explicites de $|L(1,\chi)|$*, C. R. Acad. Sci. Paris **316** (1993), 11–14; S. Louboutin, J. Number Theory **104**
(2004), 118–131, Theorem 1 with $S=\emptyset$ [as quoted in the same survey, §8.1; the sign of $\kappa_0$ is garbled in
the copy I could read, I use the weaker reading $+\kappa_0$]; sharper: O. Ramaré, *Approximate formulae for
$L(1,\chi)$*, Acta Arith. **100** (2001), 245–266, Cor. 1: $|L(1,\chi)|\le\frac12\log f$ for even primitive $\chi$
[from memory; the sequel, Acta Arith. 112 (2004), which I could open, uses $\kappa_\chi=0$ for even characters].
Only $g=2$, $w=6$ of Theorem C uses (L2), with a margin of 19%; [COMPUTED] $\max_d\,(L(1,\chi_d)-\frac12\log d)=-0.324$ over
the 30394 fundamental $d\le10^5$ (`p4_table.log`).

**(Ch) Chevalley's ambiguous class number formula.** For a cyclic extension $K/F$ with group $G$:
$|\mathrm{Cl}_K^G|=h_F\prod_ve_v\big/\big([K:F]\,[U:U\cap N(K^\times)]\big)$, the product over all places of $F$, finite
and infinite. References: C. Chevalley, J. Fac. Sci. Univ. Tokyo 2 (1933), 365–476; S. Lang, *Cyclotomic Fields I and II*,
Ch. 13, Lemma 4.1; G. Gras, *Class Field Theory*, Springer 2003, II.6.2.3; F. Lemmermeyer, *The ambiguous class
number formula revisited*, J. Ramanujan Math. Soc. 28 (2013).

---

## 3. Proof of Theorem A

### 3.1 Coordinates

Let $H=\{v\in\mathbb R^g:\sum v_j=0\}$ and, for totally positive $\delta\in F$,
$\ell(\delta)=\big(\log\sigma_j(\delta)-\tfrac1g\log N_{F/\mathbb Q}\delta\big)_j\in H$. By Dirichlet's unit theorem
$\ell$ is injective on $U^+$ and $\Lambda=\ell(U^+)$ is a lattice in $H$; $\mathsf T=H/\Lambda$ is a compact
torus (a point if $g=1$). Let $\Delta=\{v\in H:v_j\le1\ \forall j\}$, a compact simplex containing $0$ in its
interior (relative to $H$), and $u\Delta+u'\Delta=(u+u')\Delta$ for $u,u'\ge0$. Write $X_j=x^{1/g}e^{a_j}$ with
$a=a(X)\in H$. Then for totally positive $\delta$
$$\delta\in B(X)\iff \ell(\delta)-a\in u\Delta,\qquad u=u(\delta)=\tfrac1g\log\big(x/N\delta\big)\ \ (\text{and } N\delta\le x). \tag{3.1}$$
For $\theta\in H$, $u\ge0$ put $N_\Lambda(\theta,u)=\#\{\lambda\in\Lambda:\theta+\lambda\in u\Delta\}$; it is
$\Lambda$-periodic in $\theta$, nondecreasing in $u$, and
$$N_\Lambda(\theta,u)\le C_F(1+u)^{g-1}\qquad(\theta\in H,\ u\ge0) \tag{3.2}$$
(lattice points in a translate of a convex body of diameter $O(u)$ in dimension $g-1$).

Fix the narrow ideal class $\mathcal C$ of $\mathfrak n_0^{-1}$. For an integral ideal $\mathfrak m\in\mathcal C$ the
ideal $\mathfrak m\mathfrak n_0$ has a totally positive generator $\delta$, unique up to $U^+$, and
$\theta(\mathfrak m):=\ell(\delta)\bmod\Lambda\in\mathsf T$ is well defined. The totally positive elements of
$\mathfrak n_0$ are exactly these generators: $\delta\in\mathfrak n_0$, $\delta\gg0$ $\iff$ $\mathfrak m=\delta\mathfrak n_0^{-1}$ is
integral and in $\mathcal C$. Let $\Lambda^*$ be the group of linear forms on $H$ that are integer-valued on
$\Lambda$ (the character group of $\mathsf T$ is $\{e(m(\cdot)):m\in\Lambda^*\}$). For each $m\in\Lambda^*$ the map
$(\delta)\mapsto e(m(\ell(\delta)))$ ($\delta\gg0$) is a well-defined character of $P^+$; fix an extension
$\lambda_m$ to $I_F$ (characters of a subgroup of an abelian group extend), with $\lambda_0=1$. For $\psi$ in the dual of
$\mathrm{Cl}^+$, the character $\psi\lambda_m$ of $I_F$ is a Grössencharacter modulo $(1)$ in the sense of (H):
on a principal ideal $(a)$ it equals $e(m(\ell(|a|)))$ times a character of the sign vector of $a$
(because $(a)\mapsto\psi\lambda_m((a))\,e(-m(\ell(|a|)))$ is a character of $F^\times$ trivial on totally positive
elements, and the sign map $F^\times\to\{\pm1\}^g$ is onto). It equals $N^{it}$ only if $m=0$, $\psi=1$ (evaluate on
$P^+$: then $e(m(\ell(\delta)))=N\delta^{it}$ for all $\delta\gg0$, whose images are dense in $\mathbb R^g_{>0}$ modulo
scalars, so $m=0$, $t=0$; then $\psi=1$ since $\lambda_0=1$). Likewise, when $r=0$, $\psi\lambda_m=\chi$ only if
$m=0$, $\psi=\chi$.

Let $S$ be the set of integral ideals $\mathfrak m$ of $F$ with $v_{\mathfrak p}(\mathfrak m)$ even for every prime
$\mathfrak p$ inert in $K$ (the norms of integral ideals of $K$).

### 3.2 Local description of norms

**Lemma 3.1 [PROVED-GIVEN: (N)].** Let $\delta\in\mathfrak n_0$ be totally positive, $\mathfrak m=\delta\mathfrak n_0^{-1}$.
Then $\delta\in N(K^\times)$ iff $\mathfrak m\in S$ and $\eta_{\mathfrak p}(\delta)=1$ for all
$\mathfrak p\in\mathrm{Ram}$. If $\mathfrak m\in S$ then $\prod_{\mathfrak p\in\mathrm{Ram}}\eta_{\mathfrak p}(\delta)=1$.
Hence, with $\eta_T=\prod_{\mathfrak p\in T}\eta_{\mathfrak p}$ for $T\subset\mathrm{Ram}$ ($\eta_\emptyset=1$),
$$\mathbf 1[\delta\in N(K^\times)]=\mathbf 1_S(\mathfrak m)\,2^{-r}\sum_{T\subset\mathrm{Ram}}\eta_T(\delta),\qquad
\eta_{\mathrm{Ram}}(\delta)=1\ \text{ if } \mathfrak m\in S. \tag{3.3}$$

*Proof.* $v_{\mathfrak p}(\mathfrak n_0)$ is even at inert $\mathfrak p$ (a norm of an ideal), so $v_{\mathfrak p}(\delta)$
is even at all inert primes iff $\mathfrak m\in S$. By (N), $\delta$ is a local norm at the real places
($\delta\gg0$), at split primes, and at an inert prime iff $v_{\mathfrak p}(\delta)$ is even. The product formula
then gives the second statement, and Hasse's theorem the first. $\square$

**Lemma 3.2 (ramified symbols are Grössencharacters up to the angle) [PROVED].** Let
$\emptyset\ne T\subset\mathrm{Ram}$. There are a linear form $\mu_T$ on $H$ and a character $\xi_T$ of $I_F$ with
$$\eta_T(\delta)=e\big(\mu_T(\ell(\delta))\big)\,\xi_T\big((\delta)\big)\qquad\text{for all totally positive }\delta\in F^\times, \tag{3.4}$$
and for every $\psi$, $m$ as in §3.1 the restriction of $\xi_T\psi\lambda_m$ to the ideals prime to $T$ is a
Grössencharacter modulo $\mathfrak m_T=\prod_{\mathfrak p\in T}\mathfrak p^{f_{\mathfrak p}}$ whose finite part
$a\mapsto\eta_T(a)$ on $(O_F/\mathfrak m_T)^\times$ is nontrivial at every $\mathfrak p\in T$; in particular it is not
of the form $N^{it}$. If moreover $T\ne\mathrm{Ram}$, the restriction of $\xi_T\psi\lambda_m\chi$ to the ideals prime
to $\mathfrak d$ is a Grössencharacter modulo $\prod_{\mathfrak p\in\mathrm{Ram}}\mathfrak p^{f_{\mathfrak p}}$ with finite part
$\eta_{\mathrm{Ram}\setminus T}$, again not of the form $N^{it}$.

*Proof.* The restriction of $\eta_T$ to $U^+$ is a character of $U^+\cong\Lambda$ with values $\pm1$. Choose a
linear form $\mu_T$ on $H$ with $e(\mu_T(\ell(\varepsilon)))=\eta_T(\varepsilon)$ for $\varepsilon\in U^+$
(prescribe values in $\{0,\frac12\}$ on a basis of $\Lambda$). Then
$(\delta)\mapsto\eta_T(\delta)e(-\mu_T(\ell(\delta)))$ is a well-defined character of $P^+$; let $\xi_T$ be an
extension to $I_F$. This is (3.4). For $a\in O_F$ totally positive and prime to $T$, $\eta_T(a)$ depends only on
$a\bmod\mathfrak m_T$ ($\eta_{\mathfrak p}$ is trivial on $1+\mathfrak p^{f_{\mathfrak p}}$), so on such $(a)$:
$\xi_T\psi\lambda_m((a))=\eta_T(a)\cdot e((m-\mu_T)(\ell(a)))$, finite part times infinite part; for $a$ of
arbitrary signs a sign character is added as in §3.1. The finite part is nontrivial on $O_{\mathfrak p}^\times$ for
each $\mathfrak p\in T$ by (N). If the character were $N^{it}$, evaluating on totally positive
$a\equiv1\ (\mathfrak m_T)$ (whose quotients are dense in $\mathbb R^g_{>0}$) would force the infinite part to be $N^{it}$ on the
positive orthant, hence $\eta_T(a)=1$ for all totally positive $a$ prime to $T$; these cover
$(O_F/\mathfrak m_T)^\times$: contradiction. For the last statement: for $a\gg0$ prime to $\mathfrak d$,
$\chi((a))=\prod_{\mathfrak q\nmid\mathfrak d}\eta_{\mathfrak q}(a)=\eta_{\mathrm{Ram}}(a)$ by the product formula, so
$\xi_T\psi\lambda_m\chi((a))=\eta_{\mathrm{Ram}\setminus T}(a)\cdot(\text{infinite part})$, and
$\mathrm{Ram}\setminus T\ne\emptyset$. $\square$

*Remark.* This is the point raised by the reviewer: $\eta_T$ need not be trivial on $U^+$, so it is not a function
of the ideal $(\delta)$. (3.4) says that the defect is exactly a character of the angle $\ell(\delta)$, which is
absorbed into the test function below; no finer torus is needed.

### 3.3 Dirichlet series and Weyl sums

For a character $\upsilon$ of $I_F$ put $\mathcal D_\upsilon(s)=\sum_{\mathfrak m\in S}\upsilon(\mathfrak m)N\mathfrak m^{-s}$
($\mathrm{Re}\,s>1$).

**Lemma 3.3 [PROVED-GIVEN: (H), (D)].** Let $b=\sqrt{\rho_FL(1,\chi)E/\pi}$.
(a) $\#\{\mathfrak m\in S:N\mathfrak m\le y\}=(b+o(1))\,y/\sqrt{\log y}$.
(b) Let $\upsilon=\xi_T\psi\lambda_m$ with $T\subset\mathrm{Ram}$ ($\xi_\emptyset=1$), $\psi$ a character of
$\mathrm{Cl}^+$, $m\in\Lambda^*$. If $T=\emptyset$ and [$(\psi,m)=(1,0)$, or $r=0$ and $(\psi,m)=(\chi,0)$], then
$\upsilon=1$ on $S$. In all other cases with $T\ne\mathrm{Ram}$:
$\sum_{\mathfrak m\in S,\,N\mathfrak m\le y}\upsilon(\mathfrak m)=o\big(y/\sqrt{\log y}\big)$.
(c) For every $m\in\Lambda^*$ and every narrow class $\mathcal C'$ on which $\chi=1$ if $r=0$:
$$\sum_{\mathfrak m\in S\cap\mathcal C',\ N\mathfrak m\le y}e\big(m(\theta'(\mathfrak m))\big)=\big(c_S\mathbf 1[m=0]+o(1)\big)\frac{y}{\sqrt{\log y}},
\qquad c_S=\frac{2^{[r=0]}\,b}{h^+},$$
and for $\emptyset\ne T\ne\mathrm{Ram}$:
$\sum_{\mathfrak m\in S\cap\mathcal C',\,N\mathfrak m\le y}\xi_T(\mathfrak m)e(m(\theta'(\mathfrak m)))=o(y/\sqrt{\log y})$.
(Here $\theta'$ is defined as $\theta$ in §3.1 with any fixed ideal $\mathfrak n'$ in the class $\mathcal C'^{-1}$.)
(d) $\#\{\mathfrak m\in\mathcal C',\ N\mathfrak m\le y\}$-versions: $\sum_{\mathfrak m\in\mathcal C',N\mathfrak m\le y}e(m(\theta'(\mathfrak m)))=(\frac{\rho_F}{h^+}\mathbf 1[m=0]+o(1))\,y$.

*Proof.* $\upsilon$ is completely multiplicative and unimodular on $I_F$, so for $\mathrm{Re}\,s>1$
$$\mathcal D_\upsilon(s)=\prod_{\mathfrak p\ \text{split or ramified}}\big(1-\upsilon(\mathfrak p)N\mathfrak p^{-s}\big)^{-1}\prod_{\mathfrak p\ \text{inert}}\big(1-\upsilon(\mathfrak p)^2N\mathfrak p^{-2s}\big)^{-1}.$$
Let $\Sigma=T\cup\mathrm{Ram}$ $(=\mathrm{Ram})$ and compare with
$L_1(s)=\prod_{\mathfrak p\notin T}(1-\upsilon(\mathfrak p)N\mathfrak p^{-s})^{-1}$ and
$L_2(s)=\prod_{\mathfrak p\notin\mathrm{Ram}}(1-\upsilon\chi(\mathfrak p)N\mathfrak p^{-s})^{-1}$ ($\chi(\mathfrak p)=1$ split, $-1$ inert):
factor by factor,
$$\mathcal D_\upsilon(s)^2=L_1(s)\,L_2(s)\,\mathcal H_\upsilon(s),\quad
\mathcal H_\upsilon(s)=\prod_{\mathfrak p\in\mathrm{Ram}}\frac{1}{1-\upsilon(\mathfrak p)N\mathfrak p^{-s}}\prod_{\mathfrak p\in T}\frac1{1-\upsilon(\mathfrak p)N\mathfrak p^{-s}}\prod_{\mathfrak p\ \text{inert}}\frac{1}{1-\upsilon(\mathfrak p)^2N\mathfrak p^{-2s}},$$
and $\mathcal H_\upsilon$ is holomorphic and zero-free for $\mathrm{Re}\,s>\frac12$. (Split: $(1-\upsilon N^{-s})^{-2}$ on both sides.
Inert: left $(1-\upsilon^2N^{-2s})^{-2}$, $L_1L_2$ gives $(1-\upsilon^2N^{-2s})^{-1}$. Ramified, not in $T$: left
exponent $-2$, $L_1$ gives $-1$. Ramified in $T$: left $-2$, $L_1L_2$ gives $0$.) By Lemma 3.2 and §3.1,
$L_1=L(s,\upsilon|_{I^T})$ and $L_2=L(s,\upsilon\chi|_{I^{\mathfrak d}})$ are Hecke $L$-functions.

(a) $\upsilon=1$: $\mathcal D_1^2=\zeta_F(s)L(s,\chi)\mathcal H_1(s)$, $\mathcal H_1(1)=E$. $L(s,\chi)$ is entire
($\chi\ne1$) and $L(1,\chi)>0$ since $\zeta_K=\zeta_FL(\cdot,\chi)$ has a simple pole. By (H2) the function
$(s-1)\mathcal D_1(s)^2$ is holomorphic and zero-free on an open set $\Omega\supset\{\mathrm{Re}\,s\ge1\}$ of the form
$\{\mathrm{Re}\,s>1-\epsilon(\mathrm{Im}\,s)\}$, $\epsilon>0$ continuous (zeros are isolated), which is simply connected. So it
has a holomorphic square root $g$ on $\Omega$, positive at real $s>1$, and $\mathcal D_1(s)=(s-1)^{-1/2}g(s)$,
$g(1)=\sqrt{\rho_FL(1,\chi)E}$. (D) with $\omega=\frac12$, $\Gamma(\frac12)=\sqrt\pi$ gives (a).

(b) If $r=0$, $\chi$ is unramified at all finite primes, i.e. a character of $\mathrm{Cl}^+$, and $\chi=1$ on $S$
(on split primes and on squares of inert primes). Otherwise: by Lemma 3.2 (if $T\ne\emptyset$), resp. by §3.1 and
the ramification of $\chi$ when $r\ge1$, resp. $\psi\ne\chi$ when $r=0$ (if $T=\emptyset$), neither
$\upsilon|_{I^T}$ nor $\upsilon\chi|_{I^{\mathfrak d}}$ is of the form $N^{it}$. By (H1), (H2), $\mathcal D_\upsilon^2$ extends to a
holomorphic zero-free function on a simply connected open $\Omega\supset\{\mathrm{Re}\,s\ge1\}$, hence $\mathcal D_\upsilon$
extends holomorphically to $\Omega$ (a holomorphic square root on $\Omega$ agrees with $\pm\mathcal D_\upsilon$ on the
connected set $\mathrm{Re}\,s>1$). Apply (D) to the non-negative coefficients
$a_n=\sum_{\mathfrak m\in S,N\mathfrak m=n}(1+\mathrm{Re}\,\upsilon(\mathfrak m))$, whose series is
$\mathcal D_1+\frac12(\mathcal D_\upsilon+\mathcal D_{\bar\upsilon})=(s-1)^{-1/2}g(s)+h(s)$: the sum of $a_n$ is
$(b+o(1))y/\sqrt{\log y}$, so by (a) $\sum\mathrm{Re}\,\upsilon(\mathfrak m)=o(y/\sqrt{\log y})$. The same with
$\mathrm{Im}$ ($i\upsilon$ is not a character, but $1+\mathrm{Im}\,\upsilon\ge0$ has series
$\mathcal D_1+\frac1{2i}(\mathcal D_\upsilon-\mathcal D_{\bar\upsilon})$).

(c) For $\mathfrak m\in\mathcal C'$: $e(m(\theta'(\mathfrak m)))=\lambda_m(\mathfrak m\mathfrak n')$ and
$\mathbf 1_{\mathcal C'}(\mathfrak m)=\frac1{h^+}\sum_\psi\bar\psi(\mathcal C')\psi(\mathfrak m)$. So the sum is
$\frac{\lambda_m(\mathfrak n')}{h^+}\sum_\psi\bar\psi(\mathcal C')\sum_{\mathfrak m\in S,N\mathfrak m\le y}(\xi_T\psi\lambda_m)(\mathfrak m)$; apply (a), (b)
($\bar\chi(\mathcal C')=1$ by assumption when $r=0$).
(d) The same with $S$ replaced by all integral ideals: the series is $L(s,\psi\lambda_m)$, entire unless
$(\psi,m)=(1,0)$ where it is $\zeta_F$; (D) with $\omega=1$. $\square$

The class $\mathcal C$ of §3.1 satisfies the hypothesis of (c): if $r=0$, then $\chi(\mathfrak n_0)=1$ because
$\mathfrak n_0$ is a norm from $K$ (Artin reciprocity; or: $\chi(N\mathfrak P)=1$ for every prime $\mathfrak P$ of $K$).

### 3.4 From ideals ordered by norm to elements in a box

**Lemma 3.4 (weak convergence) [PROVED from Lemma 3.3].** For $y\ge2$ let $\mu_y$ be the measure on
$\mathsf T\times[0,1]$ and, for $\emptyset\ne T\ne\mathrm{Ram}$, $\nu^T_y$ the complex measure
$$\mu_y=\frac{\sqrt{\log y}}{y}\sum_{\mathfrak m\in S\cap\mathcal C,\ N\mathfrak m\le y}\delta_{(\theta(\mathfrak m),\,N\mathfrak m/y)},\qquad
\nu^T_y=\frac{\sqrt{\log y}}{y}\sum_{\mathfrak m\in S\cap\mathcal C,\ N\mathfrak m\le y}\xi_T(\mathfrak m)\,\delta_{(\theta(\mathfrak m),\,N\mathfrak m/y)} .$$
Let $\mathrm m=\mathrm{Haar}_{\mathsf T}\otimes\mathrm{Leb}_{[0,1]}$ (total mass 1). Then for every bounded
$f:\mathsf T\times[0,1]\to\mathbb C$ whose set of discontinuities is $\mathrm m$-null:
$\mu_y(f)\to c_S\,\mathrm m(f)$ and $\nu^T_y(f)\to0$ as $y\to\infty$. Likewise
$\mu^{\rm all}_y=\frac1y\sum_{\mathfrak m\in\mathcal C,N\mathfrak m\le y}\delta_{(\theta(\mathfrak m),N\mathfrak m/y)}$ satisfies
$\mu^{\rm all}_y(f)\to\frac{\rho_F}{h^+}\mathrm m(f)$.

*Proof.* For $f=e(m(\theta))\mathbf 1_{[0,v]}$, $0<v\le1$: Lemma 3.3(c) at $vy$ gives
$\mu_y(f)=(c_S\mathbf 1[m=0]+o(1))\,v\sqrt{\log y/\log vy}\to c_Sv\mathbf 1[m=0]=c_S\mathrm m(f)$, and
$\nu^T_y(f)\to0$. The masses $\mu_y(\mathsf T\times[0,1])$ are bounded. Finite linear combinations of such $f$
approximate every continuous function uniformly (Stone–Weierstrass in $\theta$, step functions in $v$), so the
claims hold for continuous $f$. For real bounded $f$ with $\mathrm m$-null discontinuity set and $\epsilon>0$
there are continuous $\phi_1\le f\le\phi_2$ with $\mathrm m(\phi_2-\phi_1)<\epsilon$; then
$\limsup|\mu_y(f)-c_S\mathrm m(f)|\le c_S\epsilon$, and since $|\nu^T_y|\le\mu_y$ as measures,
$|\nu^T_y(f)|\le|\nu^T_y(\phi_1)|+\mu_y(\phi_2-\phi_1)\to\le c_S\epsilon$. Complex $f$: real and imaginary parts.
The last statement: the same with Lemma 3.3(d). $\square$

**Lemma 3.5 (tails) [PROVED].** Let $\mathcal A$ be a set of integral ideals in $\mathcal C$ with
$\#\{\mathfrak m\in\mathcal A:N\mathfrak m\le y\}\le C_0\,y/(\log(2+y))^{\beta}$ for all $y\ge1$, some $\beta\ge0$. Then for all
$X$ with $x\ge3$ and all $0<v_0\le1$, with $y=x/N\mathfrak n_0$:
$$\#\{\delta\in\mathfrak n_0\cap B(X),\ \delta\gg0,\ \delta\mathfrak n_0^{-1}\in\mathcal A,\ N(\delta\mathfrak n_0^{-1})\le v_0y\}\ \le\ C_1\,\frac{x}{(\log x)^{\beta}}\;v_0\big(1+\log\tfrac1{v_0}\big)^{g-1}+C_1\sqrt x\,(\log x)^{g-1},$$
$C_1$ depending on $C_0,\beta,F,\mathfrak n_0$ only.

*Proof.* By (3.1) the number of generators $\delta\in B(X)$ of $\mathfrak m\mathfrak n_0$ is
$N_\Lambda(\theta(\mathfrak m)-a,u)\le C_F(1+u)^{g-1}$, $u=\frac1g\log(y/N\mathfrak m)$. Split
$N\mathfrak m\in(ye^{-k-1},ye^{-k}]$, $k\ge k_0=\lfloor\log(1/v_0)\rfloor$. For $e^k\le\sqrt y$ the number of
$\mathfrak m$ is $\le C_0ye^{-k}/(\log(2+\sqrt y))^\beta$ and the weight is $\le C_F(1+(k+1)/g)^{g-1}$;
$\sum_{k\ge k_0}e^{-k}(2+k)^{g-1}\ll v_0(1+\log(1/v_0))^{g-1}$. For $e^k>\sqrt y$: at most $O(\sqrt y)$ ideals,
weight $O((\log x)^{g-1})$. $\square$

**Proposition 3.6 (fixed direction) [PROVED-GIVEN: (H), (D), (N)].** Fix $a\in H$ and let $X=X(x,a)$,
$X_j=x^{1/g}e^{a_j}$. As $x\to\infty$:
$$A'_{\mathfrak a}(X(x,a))=(\beta_K+o(1))\,\frac{x}{\sqrt{d_F}\,N\mathfrak a\,\sqrt{\log x}} .$$

*Proof.* Put $y=x/N\mathfrak n_0$, $u(v)=\frac1g\log(1/v)$. By (3.3), (3.4) and (3.1), grouping the
$\delta$ by the ideal $\mathfrak m=\delta\mathfrak n_0^{-1}$ (if $\delta_0$ is one totally positive generator of
$\mathfrak m\mathfrak n_0$, the others are $\delta_0\varepsilon$, $\varepsilon\in U^+$, and
$\eta_T(\delta_0\varepsilon)=\xi_T(\mathfrak m\mathfrak n_0)\,e(\mu_T(\ell(\delta_0)+\ell(\varepsilon)))$):
$$A'_{\mathfrak a}(X)=2^{-r}\sum_{T\subset\mathrm{Ram}}\Sigma_T,\qquad
\Sigma_T=\xi_T(\mathfrak n_0)\sum_{\mathfrak m\in S\cap\mathcal C,\ N\mathfrak m\le y}\xi_T(\mathfrak m)\;G_T\big(\theta(\mathfrak m),N\mathfrak m/y\big),$$
$$G_T(\theta,v)=\sum_{w\in\theta+\Lambda}e\big(\mu_T(w)\big)\,\mathbf 1\big[w-a\in u(v)\Delta\big]\qquad(\mu_\emptyset=0).$$
$G_T$ is a well-defined function on $\mathsf T\times(0,1]$ (the sum is over a full coset), $|G_T|\le G_\emptyset=N_\Lambda(\theta-a,u(v))\le C_F(1+u(v))^{g-1}$, and on $\mathsf T\times[v_0,1]$ it is bounded with discontinuities
contained in the countable union of the null sets $\{(\theta,v):\theta+\lambda-a\in\partial(u(v)\Delta)\}$.
By (3.3), $\Sigma_{\mathrm{Ram}}=\Sigma_\emptyset$ when $r\ge1$ (the summands $\eta_{\mathrm{Ram}}(\delta)$ are $1$).

*Main terms* ($T=\emptyset$). By Lemma 3.4 applied to $f=G_\emptyset\mathbf 1[v\ge v_0]$ and Lemma 3.5 (with
$\mathcal A=S\cap\mathcal C$, $\beta=\frac12$, from Lemma 3.3(a)), letting $v_0\to0$ after $y\to\infty$:
$$\Sigma_\emptyset=(c_S\,I_g+o(1))\frac{y}{\sqrt{\log y}},\qquad I_g:=\int_0^1\!\!\int_{\mathsf T}N_\Lambda(\theta-a,u(v))\,d\theta\,dv=\int_0^1\frac{\mathrm{vol}(u(v)\Delta)}{\mathrm{vol}(\mathsf T)}dv<\infty,$$
independent of $a$ (unfolding the sum over $\Lambda$).
*Normalisation.* The same argument with all ideals of $\mathcal C$ ($\beta=0$, $\mu^{\rm all}_y$) gives
$\#\{\delta\in\mathfrak n_0\cap B(X(x,a)),\delta\gg0\}=(\frac{\rho_F}{h^+}I_g+o(1))\,y$. On the other hand this is the
number of points of the lattice $\mathfrak n_0\subset\mathbb R^g$ (covolume $\sqrt{d_F}N\mathfrak n_0$) in a box whose
sides all tend to infinity, i.e. $(1+o(1))\,x/(\sqrt{d_F}N\mathfrak n_0)$. Hence
$$I_g=\frac{h^+}{\rho_F\sqrt{d_F}} .$$
(This identity is equivalent to the class number formula for the narrow class group; the double count proves it.)
*Oscillating terms* ($\emptyset\ne T\ne\mathrm{Ram}$). By Lemma 3.4 for $\nu^T_y$ and $f=G_T\mathbf 1[v\ge v_0]$, and
Lemma 3.5 for the rest ($|G_T|\le G_\emptyset$): $\Sigma_T=o(y/\sqrt{\log y})$.
*Sum.* If $r\ge1$: $A'=2^{-r}\cdot2\,\Sigma_\emptyset+o$, and $c_S=b/h^+$. If $r=0$: $A'=\Sigma_\emptyset$ and
$c_S=2b/h^+$. In both cases
$A'=(2^{1-r}\frac b{h^+}\cdot\frac{h^+}{\rho_F\sqrt{d_F}}+o(1))\,y/\sqrt{\log y}$, and $b/\rho_F=\sqrt{L(1,\chi)E/(\pi\rho_F)}$,
$y=x/N\mathfrak a$, $\log y\sim\log x$. $\square$

### 3.5 Integrality: almost every norm from $K^\times$ in $\mathfrak n_0$ is a norm from $\mathfrak a$

Let $\mathcal J=\{\mathfrak J\ \text{fractional ideal of }K: N_{K/F}\mathfrak J=(1)\}$,
$\mathcal P_1=\{(s):s\in K^\times,N_{K/F}(s)=1\}$ and $G=\mathcal J/\mathcal P_1$. $\mathcal J$ is generated by the
$\mathfrak P/c(\mathfrak P)$, $\mathfrak P$ a prime of $K$ above a split prime of $F$ (ramified and inert primes of $K$ have
norms $\mathfrak p$, $\mathfrak p^2$ and cannot occur in an ideal of norm 1), so
$\phi:\mathrm{Cl}_K\to G$, $[\mathfrak B]\mapsto[\mathfrak B/c(\mathfrak B)]$, is a well-defined surjective homomorphism
($\mathfrak B=(t)$ gives $(t/c(t))\in\mathcal P_1$); $G$ is finite, and $\phi(c\,\mathfrak B)=\phi(\mathfrak B)^{-1}$. For a split
prime $\mathfrak p=\mathfrak P\,c(\mathfrak P)$ of $F$ let $\Gamma(\mathfrak p)=\{\phi([\mathfrak P]),\phi([\mathfrak P])^{-1}\}$.
For $\gamma\in G$ let $\mathcal Q_\gamma$ be the set of split primes $\mathfrak p$ with $\gamma\in\Gamma(\mathfrak p)$, and
for an integral ideal $\mathfrak m$ of $F$ let $\omega_\gamma(\mathfrak m)$ be the number of distinct
$\mathfrak p\in\mathcal Q_\gamma$ dividing $\mathfrak m$.

**Lemma 3.7 [PROVED].** Let $\delta\in\mathfrak n_0\cap N(K^\times)$, $\mathfrak m=\delta\mathfrak n_0^{-1}$. If
$\omega_\gamma(\mathfrak m)\ge2|G|$ for every $\gamma\in G\setminus\{1\}$ (no condition if $G=1$), then $\delta=N(z)$ with $z\in\mathfrak a$.

*Proof.* Let $\delta=N(w)$, $w\in K^\times$, $\mathfrak B=(w)\mathfrak a^{-1}$, so $N\mathfrak B=\mathfrak m$ is integral. The
exponents of $\mathfrak B$ at ramified and inert primes are $\ge0$; at a split $\mathfrak p=\mathfrak P\bar{\mathfrak P}$ they are
$(\alpha_{\mathfrak p},\beta_{\mathfrak p})$ with $\alpha_{\mathfrak p}+\beta_{\mathfrak p}=v_{\mathfrak p}(\mathfrak m)\ge0$. For integers
$e_{\mathfrak p}\in[-\beta_{\mathfrak p},\alpha_{\mathfrak p}]$ (almost all $0$) the ideal
$\mathfrak B\cdot\mathfrak J_e$, $\mathfrak J_e=\prod_{\mathfrak p}(\bar{\mathfrak P}/\mathfrak P)^{e_{\mathfrak p}}\in\mathcal J$, is integral. The
classes of the $\mathfrak J_e$ in $G$ are $g_1\cdot\prod_{\mathfrak p}\gamma_{\mathfrak p}^{\,j_{\mathfrak p}}$,
$0\le j_{\mathfrak p}\le v_{\mathfrak p}(\mathfrak m)$, where $\gamma_{\mathfrak p}=\phi([\bar{\mathfrak P}])\in\Gamma(\mathfrak p)$ and $g_1$
is the class for $e=-\beta$. If $g_1\ne1$: among the $\ge2|G|$ primes $\mathfrak p\mid\mathfrak m$ in $\mathcal Q_{g_1}$ at
least $|G|$ have the same $\gamma_{\mathfrak p}=\gamma'\in\{g_1,g_1^{-1}\}$; taking $j_{\mathfrak p}\in\{0,1\}$ on them
gives all powers $\gamma'^k$, $0\le k\le|G|$, among them $g_1^{-1}$. So some $\mathfrak J_e=(s)$ with $N(s)=1$, and
$z=ws$ has $N(z)=\delta$ and $(z)\mathfrak a^{-1}=\mathfrak B\mathfrak J_e$ integral, i.e. $z\in\mathfrak a$. $\square$

**Lemma 3.8 [PROVED-GIVEN: (H) for $K$, (D)].** For $\gamma\in G\setminus\{1\}$ let
$\kappa_\gamma=|\{\gamma,\gamma^{-1}\}|/(2|G|)\in(0,\frac12]$. For every $k\ge0$:
$$\#\{\mathfrak m\in S:\ N\mathfrak m\le y,\ \omega_\gamma(\mathfrak m)<k\}\ \ll_{K,k}\ y\,(\log y)^{-\frac12-\frac{\kappa_\gamma}2}.$$

*Proof.* For $0<z<1$ the function $\mathfrak m\mapsto z^{\omega_\gamma(\mathfrak m)}\mathbf 1_S(\mathfrak m)$ is multiplicative and
$$\sum_{\mathfrak m\in S}z^{\omega_\gamma(\mathfrak m)}N\mathfrak m^{-s}=\mathcal D_1(s)\,P_z(s),\qquad P_z(s)=\prod_{\mathfrak p\in\mathcal Q_\gamma}\big(1-(1-z)N\mathfrak p^{-s}\big)$$
(at a split prime $(1-u)^{-1}$ is replaced by $1+zu/(1-u)=(1-(1-z)u)/(1-u)$, $u=N\mathfrak p^{-s}$). Now
$\log P_z(s)=-(1-z)\sum_{\mathfrak p\in\mathcal Q_\gamma}N\mathfrak p^{-s}+h_1(s)$, $h_1$ holomorphic for $\mathrm{Re}\,s>\frac12$.
Let $\Gamma_\gamma=\phi^{-1}(\{\gamma,\gamma^{-1}\})\subset\mathrm{Cl}_K$, stable under $c$. Each
$\mathfrak p\in\mathcal Q_\gamma$ has exactly two primes of $K$ above it, both in $\Gamma_\gamma$, of norm $N\mathfrak p$,
and the primes of $K$ not above split primes contribute a function holomorphic for $\mathrm{Re}\,s>\frac12$, so
$$\sum_{\mathfrak p\in\mathcal Q_\gamma}N\mathfrak p^{-s}=\frac12\sum_{[\mathfrak P]\in\Gamma_\gamma}N\mathfrak P^{-s}+h_2(s)=\frac1{2h_K}\sum_{\psi\in\widehat{\mathrm{Cl}_K}}\Big(\sum_{C\in\Gamma_\gamma}\bar\psi(C)\Big)\log L_K(s,\psi)+h_3(s).$$
By (H) for $K$, $\log L_K(s,\psi)$ ($\psi\ne1$) and $\log((s-1)\zeta_K(s))$ are holomorphic on a simply connected
open set containing $\mathrm{Re}\,s\ge1$. Since $|\Gamma_\gamma|/(2h_K)=\kappa_\gamma$:
$P_z(s)=(s-1)^{(1-z)\kappa_\gamma}g_z(s)$ and $\mathcal D_1P_z=(s-1)^{-\omega}g(s)g_z(s)$ with
$\omega=\frac12-(1-z)\kappa_\gamma>0$. By (D), $\sum_{\mathfrak m\in S,N\mathfrak m\le y}z^{\omega_\gamma(\mathfrak m)}\ll y(\log y)^{\omega-1}$.
Take $z=\frac12$: the number of $\mathfrak m$ with $\omega_\gamma<k$ is at most $2^k$ times this sum. $\square$

**Proof of Theorem A.** (i) *Fixed direction.* By Lemma 3.7 the $\delta$ counted by $A'_{\mathfrak a}(X)$ but not by
$A_{\mathfrak a}(X)$ have $\mathfrak m=\delta\mathfrak n_0^{-1}\in S\cap\mathcal C$ with $\omega_\gamma(\mathfrak m)<2|G|$ for
some $\gamma\in G\setminus\{1\}$ (none if $G=1$: then $A_{\mathfrak a}=A'_{\mathfrak a}$). By Lemma 3.8 and Lemma 3.5 (with $v_0=1$, $\beta=\frac12+\frac{\kappa}2$,
$\kappa=\min_\gamma\kappa_\gamma\geq 1/(2|G|)$) their number is $O(x(\log x)^{-1/2-\kappa/2})$, uniformly in $X$. With
Proposition 3.6 this gives the asymptotic for $A_{\mathfrak a}(X(x,a))$, $a$ fixed.
(ii) *Uniformity in the shape.* $\Phi=A_{\mathfrak a}$ (and $\Phi=A'_{\mathfrak a}$) is nondecreasing in each $X_j$, and
$\Phi(\varepsilon^2X)=\Phi(X)$ for $\varepsilon\in U$, where $(\varepsilon^2X)_j=\sigma_j(\varepsilon)^2X_j$: multiplication
by $\varepsilon^2=N(\varepsilon)$ maps $N(\mathfrak a)$ and $N(K^\times)\cap\mathfrak n_0$ onto themselves and $B(X)$ onto
$B(\varepsilon^2X)$. In the coordinates $(x,a)$ this leaves $x$ unchanged and translates $a$ by
$\ell(\varepsilon^2)$; these vectors form the lattice $\ell(U^2)=:2\ell(U)\subset H$, with compact quotient. Given $\rho>0$ choose a finite set $a_1,\dots,a_k$
such that every $a\in H$ is within $\rho$ (sup norm) of some $a_i+\lambda$, $\lambda\in2\ell(U)$. Then
$X(xe^{-g\rho},a_i+\lambda)\le X(x,a)\le X(xe^{g\rho},a_i+\lambda)$ coordinatewise, so
$$\Phi(X(xe^{-g\rho},a_i))\le\Phi(X(x,a))\le\Phi(X(xe^{g\rho},a_i)),$$
and (i) for the finitely many $a_i$ gives
$e^{-g\rho}-o(1)\le\Phi(X)\sqrt{d_F}N\mathfrak a\sqrt{\log x}/(\beta_Kx)\le e^{g\rho}+o(1)$ uniformly; let $\rho\to0$. $\square$

*What Theorem A uses.* (H) for Grössencharacters of $F$ with conductor dividing a power of $\mathfrak d$ and for class
group characters of $K$; (D); (N). No zero-free region beyond the line $\mathrm{Re}\,s=1$, hence no rate.

---

## 4. Proof of Theorem B

**Lemma 4.1 (distances are norms) [PROVED].** For a finite $M\subset\mathfrak a$ (viewed in $\mathbb C$ by $\sigma_1$):
$D(M)=\#N\big((M-M)\setminus0\big)$. *Proof.* $|z-z'|^2=N(z-z')$ at $\sigma_1$, and $\sigma_1$ is injective on $F$. $\square$

**Lemma 4.2 (sandwich) [PROVED].** Let $W\subset\mathbb C^g$ be compact, convex, symmetric ($W=-W$), $M=\mathfrak a\cap W$
(coordinates $(\sigma_jz)_j$), and $0<\tau<1$ such that every translate of $\tau W$ contains a point of $\mathfrak a$.
Then $\mathfrak a\cap2(1-\tau)W\subset M-M\subset\mathfrak a\cap2W$.
*Proof.* Right: $W-W=2W$. Left: for $z\in\mathfrak a\cap2(1-\tau)W$ the set $-\frac z2+\tau W$ lies in $W\cap(W-z)$
(convexity: $-\frac z2+\tau w=(1-\tau)\frac{-z}{2(1-\tau)}+\tau w$, and likewise for $+\frac z2+\tau w$); a point $u$
of $\mathfrak a$ in it gives $u,u+z\in M$. $\square$

**Proof of (a).** Since $|\sigma_jz|\le R_j$ iff $\sigma_j(N(z))\le R_j^2$, for every $\varrho\in\mathbb R^g_{>0}$:
$$\#N\big((\mathfrak a\cap W_\varrho)\setminus0\big)=A_{\mathfrak a}\big((\varrho_j^2)_j\big). \tag{4.1}$$
*Balancing.* For $\varepsilon\in U$, $z\mapsto\varepsilon z$ maps $\mathfrak a$ onto $\mathfrak a$ and $W_R$ onto $W_{R'}$,
$R'_j=|\sigma_j\varepsilon|R_j$, and is a similarity of the plane (ratio $|\sigma_1\varepsilon|$); so $n$, $D(M_R)$ and
$D_{\rm box}$ are unchanged, and by Dirichlet's theorem we may assume $c_1\varrho\le R_j\le c_2\varrho$ for all $j$,
$\varrho=(\prod R_j)^{1/g}$, with $c_1,c_2$ depending on $F$ only.
*Count of $n$.* $\mathfrak a$ is a lattice in $\mathbb C^g=\mathbb R^{2g}$ of covolume $2^{-g}\sqrt{|d_K|}N\mathfrak a$, and $W_R$
has volume $\pi^g\prod R_j^2$; for balanced $R$ the number of lattice points is volume/covolume
$\cdot(1+O(1/\varrho))$. Hence the formula for $n$, and $\log n=\log\prod R_j^2+O(1)$.
*Upper bound.* By Lemmas 4.1, 4.2 and (4.1), $D(M_R)\le D_{\rm box}=A_{\mathfrak a}((4R_j^2)_j)$.
*Lower bound.* Let $\varrho_0$ be such that every closed polydisc with all radii $\ge\varrho_0$ contains a point
of $\mathfrak a$, and $\tau=\varrho_0/(c_1\varrho)\to0$. Then
$D(M_R)\ge A_{\mathfrak a}((4(1-\tau)^2R_j^2)_j)$.
By Theorem A with $x=4^g\prod R_j^2$, resp. $(1-\tau)^{2g}x$, both bounds are
$(\beta_K+o(1))\,x/(\sqrt{d_F}N\mathfrak a\sqrt{\log x})$. Dividing by $n/\sqrt{\log n}$:
$$\frac{D(M_R)\sqrt{\log n}}{n}\to\beta_K\,\frac{4^g}{\sqrt{d_F}}\cdot\frac{\sqrt{|d_K|}}{(2\pi)^g}=\Big(\frac2\pi\Big)^g\sqrt{d_FN\mathfrak d}\;\beta_K=c_K. \qquad\square$$

**Proof of (b).** $W$ is convex and invariant under the torus, hence symmetric and *complete*: if $w\in W$ and
$|w'_j|\le|w_j|$ for all $j$ then $w'\in W$ (changing the sign of the $j$-th coordinate of $w$ stays in $W$, and
a convex combination of the two points multiplies that coordinate by any $t_j\in[-1,1]$; do this for each $j$,
then rotate). Let
$\mathrm{Sq}(w)=(|w_j|^2)_j$ and $\Omega=\mathrm{Sq}(W)\subset\mathbb R^g_{\ge0}$: compact, down-closed, with
$w\in W\iff\mathrm{Sq}(w)\in\Omega$, $\partial\Omega$ of measure zero, and
$\mathrm{vol}_{2g}(W)=\pi^g\mathrm{vol}_g(\Omega)$ (polar coordinates in each factor). So
$\#N((\mathfrak a\cap\lambda W)\setminus0)=\#\{\delta\in N(\mathfrak a)\setminus 0:\delta\in\lambda^2\Omega\}$. A down-closed
Jordan-measurable $\Omega$ is approximated from inside and from outside by finite unions of boxes
$B(X^{(i)})$; the indicator of a finite union of boxes $B(\cdot)$ is, by inclusion–exclusion, a signed sum of
indicators of boxes $B(\cdot)$ (intersections of such boxes are such boxes); and for a fixed $X$, Theorem A gives
$A_{\mathfrak a}(\lambda^2X)=(\beta_K+o(1))\lambda^{2g}\mathrm{vol}(B(X))/(\sqrt{d_F}N\mathfrak a\sqrt{2g\log\lambda})$. Hence
$$\#N\big((\mathfrak a\cap\lambda W)\setminus0\big)=(\beta_K+o(1))\frac{\lambda^{2g}\,\mathrm{vol}(\Omega)}{\sqrt{d_F}\,N\mathfrak a\,\sqrt{2g\log\lambda}}\qquad(\lambda\to\infty).$$
By Lemmas 4.1, 4.2 with $\tau=\tau(t)\to0$, $\tau t\to\infty$ ($W$ contains a ball, so every translate of
$\tau tW$ meets $\mathfrak a$ once $\tau t$ is large), $D(M_t)$ lies between the counts for $\lambda=2(1-\tau)t$ and
$\lambda=2t$, and $|M_t|\sim t^{2g}\pi^g\mathrm{vol}(\Omega)2^g/(\sqrt{|d_K|}N\mathfrak a)$. The quotient is the same as
in (a): $4^g\cdot\sqrt{|d_K|}/((2\pi)^g\sqrt{d_F})\cdot\beta_K=c_K$. (c) was shown along the way. $\square$

### 4.1 $D(M)$ versus the box count (the reviewer's 2–4%)

- [PROVED] $D(M)\le D_{\rm box}(M)$ always, with equality iff every nonzero norm value of $\mathfrak a\cap2W$ has a
  representative in $M-M$; and $0\le D_{\rm box}-D(M)\le A_{\mathfrak a}(4R^2)-A_{\mathfrak a}(4(1-\tau)^2R^2)=o(D_{\rm box})$,
  $\tau\asymp n^{-1/(2g)}$. Theorem A has no error term, so no rate is proved for the deficit. $D(M)$ is **not**
  equal to the box count in general (reviewer: 2744 against 2846).
- [HEURISTIC] The true deficit is much smaller than $\tau$. A difference $z\in2W_R$ is missing from $M-M$ only if
  the product of lenses $W_R\cap(W_R-z)$ contains no point of $\mathfrak a$. With $|\sigma_jz|=2R_j(1-s_j)$ the
  lens at place $j$ has area $\asymp R_j^2s_j^{3/2}$, so this requires $\prod_js_j\lesssim n^{-2/3}$; the
  proportion of the box with $\prod s_j\le\epsilon$ is $\asymp\epsilon\log^{g-1}(1/\epsilon)$. Predicted relative
  deficit: a constant times $n^{-2/3}(\log n)^{g-1}$. Reviewer's data, $\mathbb Q(\zeta_{12})$: 3.6% at $n=5257$,
  2.0% at $n=21037$; $n^{-2/3}\log n=2.8\%$, $1.3\%$. $\mathbb Z[\omega]$ ($g=1$): $818$ against $823$ at $n=3001$,
  0.6%; $n^{-2/3}=0.5\%$. So the "enum" columns of phase 2 ($D_{\rm box}$) overestimate $D(M)$ by a term that is
  negligible against the $1/\log n$ corrections from $n\approx10^6$ on.

---

## 5. Theorem C: $c_K>1$ for every CM field except $\mathbb Q(\sqrt{-3})$, $\mathbb Q(i)$

Let $w$ be the number of roots of unity of $K$, $h^-=h_K/h_F$, $Q=[O_K^\times:\mu_KU]\in\{1,2\}$, $R_F$ the regulator.

**Lemma 5.1 (class number form) [PROVED from the analytic class number formulas].**
$$c_K^2=\frac{T'(K)}{Q\,w}\cdot\frac1\pi\Big(\frac8\pi\Big)^g\cdot\frac{\sqrt{d_F}}{\rho_F}\cdot E_{\rm in},\qquad
T'(K)=4^{1-r}\,h^-\prod_{\mathfrak p\in\mathrm{Ram}}\frac{\sqrt{N\mathfrak d_{\mathfrak p}}}{1-N\mathfrak p^{-1}},\quad E_{\rm in}=\prod_{\mathfrak p\ \rm inert}\frac1{1-N\mathfrak p^{-2}}\ \ge1,$$
where $\mathfrak d_{\mathfrak p}$ is the $\mathfrak p$-part of $\mathfrak d$.
*Proof.* $c_K^2=4^{1-r}(2/\pi)^{2g}d_FN\mathfrak d\,L(1,\chi)E/(\pi\rho_F)$; $L(1,\chi)=\rho_K/\rho_F$ with
$\rho_K=(2\pi)^gh_KR_K/(w\sqrt{|d_K|})$, $\rho_F=2^{g-1}h_FR_F/\sqrt{d_F}$, $R_K/R_F=2^{g-1}/Q$, $|d_K|=d_F^2N\mathfrak d$:
$L(1,\chi)=(2\pi)^gh^-/(Qw\sqrt{d_FN\mathfrak d})$. Substituting, $c_K^2=4^{1-r}h^-\sqrt{N\mathfrak d}E\cdot2(4/\pi)^gd_F/(\pi Qwh_FR_F)$
(phase 2, (2.2)), and $d_F/(h_FR_F)=2^{g-1}\sqrt{d_F}/\rho_F$. $\square$
[COMPUTED] The identity was checked to $10^{-9}$ on 7444 CM fields (3546 quartic, 3898 sextic), `p4_scan.log`, and
on the 13 certified fields of `p4_exceptional.log`.

**Lemma 5.2 (genus bound) [PROVED-GIVEN: (Ch)].** $h^-\ge2^{r-1}$. Consequently
$$T'(K)\ \ge\ \begin{cases}4,& r=0,\\[2pt] 2\prod_{\mathfrak p\in\mathrm{Ram}}t'(\mathfrak p),& r\ge1,\end{cases}\qquad
t'(\mathfrak p)=\frac{\sqrt{N\mathfrak d_{\mathfrak p}}}{2(1-N\mathfrak p^{-1})}\ \ge\ \begin{cases}\dfrac{N\mathfrak p^{3/2}}{2(N\mathfrak p-1)}\ \ge\ \dfrac{3\sqrt3}4=1.2990,&\mathfrak p\nmid2,\\[6pt] \dfrac{N\mathfrak p^2}{2(N\mathfrak p-1)}\ \ge\ 2,&\mathfrak p\mid2,\end{cases}$$
so $T'(K)\ge\frac{3\sqrt3}2=2.598$ always, and $T'(K)\ge4$ if no odd prime ramifies in $K/F$.
*Proof.* In (Ch) for $K/F$: $\prod_ve_v=2^{r+g}$ ($r$ finite primes and all $g$ real places ramify),
$[K:F]=2$, and $[U:U\cap N(K^\times)]\le[U:U^2]=2^g$. So $h_K\ge|\mathrm{Cl}_K^G|\ge h_F2^{r-1}$. For the
values: an odd ramified prime is tamely ramified, $\mathfrak d_{\mathfrak p}=\mathfrak p$, and $N^{3/2}/(2(N-1))$ is
increasing for $N\ge3$ (values $1.299,1.398,1.543,1.688,\dots$ at $N=3,5,7,9$); a prime above $2$ has
$v_{\mathfrak p}(\mathfrak d)\ge2$. $T'=4^{1-r}h^-\prod2t'(\mathfrak p)\ge4^{1-r}2^{r-1}2^r\prod t'=2\prod t'$. $\square$
[COMPUTED] No violation of $h^-\ge2^{r-1}$ or of $T'\ge\min(4,2\cdot1.299^r)$ among the 7444 fields; minimum of
$T'$ found: $2.59808$ (attained, e.g. $\mathbb Q(\zeta_9)$, $\mathbb Q(\sqrt{-3})$).

**Lemma 5.3 [PROVED-GIVEN: (L1)].** For $g\ge2$: $\Psi_F:=\sqrt{d_F}/\rho_F\ \ge\ \sqrt{d_F}\big/\big(e\log d_F/(2(g-1))\big)^{g-1}\ \ge1$.
*Proof.* (L1), and $\min_{L>0}e^{L/2}(2(g-1)/(eL))^{g-1}=1$, attained at $L=2(g-1)$. $\square$

**Proof of Theorem C.** By Lemmas 5.1–5.3 and $Q\le2$, $E_{\rm in}\ge1$, for $g\ge2$:
$$c_K^2\ \ge\ \frac{T'(K)}{2w}\cdot\frac1\pi\Big(\frac8\pi\Big)^g\Psi_F\ \ge\ \frac{3\sqrt3}{4\pi}\cdot\frac{(8/\pi)^g}{w}=\frac{0.41350\cdot(2.54648)^g}{w}. \tag{5.1}$$
$w$ is even and $\varphi(w)\mid2g$ ($\mathbb Q(\zeta_w)\subset K$); if $\varphi(w)=2g$ then $K=\mathbb Q(\zeta_w)$.

- $g=1$. $c_K^2=\frac{T'}{w}\cdot\frac8{\pi^2}E_{\rm in}$ (Lemma 5.1 with $\rho_{\mathbb Q}=1$, $Q=1$). For $d_K\ne-3,-4$:
  $w=2$, $r\ge1$, $T'\ge2\prod_{p\mid d_K}t'(p)$. If one prime ramifies it is $p=2$ ($d_K=-8$, $t'=\sqrt8=2.83$) or
  $p\ge7$ ($t'\ge1.543$); if two or more, $\prod t'\ge t'(3)t'(5)=1.815$. So $c_K^2\ge\frac8{\pi^2}\cdot1.5434=1.2510$,
  $c_K\ge1.118$. (True minimum: $c_{\mathbb Q(\sqrt{-7})}=1.2207$.)
- $g=2$. $\rho_F=L(1,\chi_{d_F})\le\frac12(\log d_F+0.0462)$ by (L2), so
  $\Psi_F\ge2\sqrt{d_F}/(\log d_F+0.0462)\ge e^{1-0.0231}=2.656$ (minimum over real $d>1$).
  $w=2$: $c_K^2\ge\frac{2.598}{4}\cdot2.0641\cdot2.656=3.56$. $w=4$: $K=F(i)$ is unramified outside $2$ over $F$, $T'\ge4$:
  $c_K^2\ge\frac48\cdot2.0641\cdot2.656=2.74$. $w=6$: $c_K^2\ge\frac{2.598}{12}\cdot2.0641\cdot2.656=1.187$, $c_K\ge1.089$.
  $w=8,10,12$: $K=\mathbb Q(\zeta_8),\mathbb Q(\zeta_5),\mathbb Q(\zeta_{12})$, $c_K\ge2.2186,1.8085,1.5513$ (below).
  (With (L1) alone, $\Psi_F\ge1$: $w=2$ and $w=4$ still give $c_K^2\ge1.34$ and $1.03$; only $w=6$ needs (L2).)
- $g=3$. $w\in\{2,4,6,14,18\}$. By (5.1): $c_K^2\ge3.41,\ 1.71,\ 1.138$ for $w=2,4,6$; so $c_K\ge1.066$.
  $w=14,18$: $K=\mathbb Q(\zeta_7),\mathbb Q(\zeta_9)$, $c_K\ge5.2566,\ 4.3153$.
- $g=4$. $w\in\{2,4,6,8,10,12,16,20,24,30\}$; (5.1) gives $c_K^2\ge17.387/w\ge1.449$ for $w\le12$.
  $w=16,20,24,30$: $K=\mathbb Q(\zeta_{16}),\mathbb Q(\zeta_{20}),\mathbb Q(\zeta_{24}),\mathbb Q(\zeta_{15})$,
  $c_K\ge18.79,\ 13.97,\ 12.75,\ 10.69$.
- $g=5,6,7$. The even $w$ with $\varphi(w)\mid2g$ are $\{2,4,6,22\}$, $\{2,\dots,42\}$ (largest 42), $\{2,4,6\}$;
  (5.1): $c_K^2\ge44.27/22$, $112.7/42$, $287.1/6$, all $>2$; for $g=5$, $w\le6$: $c_K^2\ge7.3$.
- $g\ge8$. $w\le2\varphi(w)^2\le8g^2$ and $0.4135\,(8/\pi)^g/(8g^2)\ge1.428$ at $g=8$, increasing in $g$.

*The nine exceptional values* [COMPUTED, certified]: `p4_exceptional.gp` computes $c_K$ from
$c_K^2=4^{1-r}(2/\pi)^{2g}d_FN\mathfrak d\,\rho_KE/(\pi\rho_F^2)$ with class numbers, regulators and roots of unity from
`bnfinit` certified unconditionally by `bnfcertify`, and $E$ replaced by the partial product over primes above
$p\le20000$ (every omitted factor is $>1$, so the output is a lower bound). $\square$

Remarks. (1) [COMPUTED, not proved] The smallest values met: $g=2$: $1.5513$ ($\mathbb Q(\zeta_{12})$) among 3546 quartic CM
fields; $g=3$: $4.315$ ($\mathbb Q(\zeta_9)$) among 3898 sextic CM fields over all 96 totally real cubic fields with
$d_F\le3000$ (`p4_scan.log`). The bound $1.066$ is far from sharp; proving that $\mathbb Q(\zeta_{12})$ is the
minimiser in degree $\ge4$ would need the finite enumeration described in phase 2, §5.2.
(2) No lower bound for an $L$-value is used: Siegel zeros play no role. (L1), (L2) are upper bounds.
(3) The earlier route (phase 2, §5.3: $h^-\ge1$, worst case "3, 5, 7, 11, 13 totally split and ramified", then
Odlyzko) is superseded; with $h^-\ge 2^{r-1}$ small ramified primes are no longer harmful.
(4) For $g=1$ and **all** orders (non-maximal included) the corresponding statement is the theorem of
Moree–Osburn: in their normalisation $E(D)=\frac\pi4c$, and $E(D)<1$ only for $D=-3,-4,-7,-15$
(their Example 5.1), so $c<1$ only for $D=-3,-4$.

---

## 6. What is new (Task 3)

Based on what I could read: Moree–Osburn in full (arXiv math/0604163, including their account of Bernays' thesis);
of Odoni only the Cambridge Core first-page extracts of the two 1975 Mathematika papers and the reviewer's reading
of the first pages of the 1978 J. Number Theory paper; Bernays' thesis not at all.

> Bernays (1912) proved that a primitive positive binary quadratic form of discriminant $D$ represents
> $C(D)\,x/\sqrt{\log x}\,(1+o(1))$ integers up to $x$, with a constant depending only on $D$; this is the case
> $g=1$ of Theorem A (boxes are intervals, there are no units, and Lemma 3.7 is Bernays' observation that
> almost all integers represented by a genus are represented by each of its classes). Odoni (Mathematika 22
> (1975) 71–80 and 108–111; J. Number Theory 10 (1978) 324–333) established asymptotics of the shape
> $C\,x(\log x)^{\alpha-1}$ for the number of rational integers, resp. of integral ideals of a base field ordered by
> norm, that are norms of elements of a number field, of a full module, or of a relative extension, with
> $1-\alpha$ a Dirichlet density; the exponent $\frac12$ for a quadratic extension and the mechanism of Lemma 3.8
> are his, and we do not claim them. Moree and Osburn (2006) evaluated Bernays' constant for all discriminants and
> proved that the hexagonal lattice has asymptotically the fewest distances among planar lattices of the same
> covolume, with a finite list below any bound. What appears to be new here is (i) the geometric statement: the
> distance set of a cut-and-project set of a CM field is governed by relative norms, with the exact reduction
> $D(M)\sim D_{\rm box}$; (ii) the count of norm *elements in boxes of arbitrary shape* (not ideals ordered by norm),
> uniformly in the shape, which requires Hecke's Grössencharacters of the angle and the observation (Lemma 3.2)
> that ramified norm-residue symbols, although not functions of the ideal, are Grössencharacters twisted by a
> character of the angle; (iii) the closed form of the constant, including the factor $2^{1-r}$ and its
> independence of the ideal class and of the Reinhardt window; (iv) Theorem C, the analogue for fields of the
> Moree–Osburn theorem for lattices: among all CM fields only $\mathbb Q(\sqrt{-3})$ and $\mathbb Q(i)$ have $c_K<1$.

Caveat [not verified]: we found no earlier statement of (i)–(iv) in about half an hour of searching in two phases
(WebSearch, OpenAlex, alphaXiv); Odoni's 1978 paper must be read in full before (ii)–(iii) are claimed, since
"norm forms from full modules of extension fields" may already contain the count by norm with a constant.

---

## 7. Rung (d): what is not proved

1. **Non-CM fields** [HEURISTIC, unchanged from phase 2 (2.3)]. If $F$ has a real place over which $K$ is real
   (Lorentzian) or a complex place, the relative units of norm 1 have positive rank, a norm $\delta$ has
   infinitely many representatives $z\varepsilon$, and $D(M)$ is no longer a box count: the upper bound
   "$D(M)\le\#\{$norms $\delta$ with $(\sigma\delta)\in\mathrm{Sq}(W-W)\}$" survives, and the count of such $\delta$ can
   be done as in §3 (Lemmas 3.1–3.6 do not use that $K$ is CM, except through the sign conditions at real
   places), but the matching lower bound needs equidistribution of the orbit $\{z\varepsilon\}$ in the window,
   with a number of essentially distinct representatives that grows only like a power of $\log\log$; I have no
   proof. So for non-CM fields even the order of magnitude statement "$D(M)\asymp n/\sqrt{\log n}$ with the
   constant of (2.3)" is a [HYPOTHESIS], and Theorem C says nothing about them. If the set contains one triangle
   with rational ratios of squared sides, $K$ has no real place (phase 2, Prop. 7.1) and only complex places of $F$
   remain to be excluded.
2. **Non-maximal orders, $g\ge2$.** $\mathfrak a$ must be an ideal of $O_K$. For a module over a non-maximal order the
   local conditions at primes dividing the conductor change (as in Bernays' $v(D)$); not treated. For $g=1$:
   Moree–Osburn.
3. **Other windows.** For a convex body $W$ that is not Reinhardt, $M-M\subset\mathfrak a\cap t(W-W)$ and Theorem A
   (a Jordan-measurable region of $\mathbb R^g_{\ge0}$ is approximated by finite unions of differences of boxes
   $B(\cdot)$) give only the upper bound [PROVED-GIVEN: Theorem A]
   $\limsup D\sqrt{\log n}/n\le c_K\cdot\mathrm{vol}_g(\mathrm{Sq}(W-W))/((4/\pi)^g\mathrm{vol}_{2g}W)$;
   the matching lower bound needs equidistribution of the finitely many
   representatives $z\zeta$ ($\zeta$ a root of unity) and of non-associate $z$ of the same norm in the torus fibre.
   [HEURISTIC]. By Brunn–Minkowski (phase 2, Prop. 3.1) the right-hand side is $\ge c_K$.
4. **Rates.** Theorem A is an $o(1)$ statement (Delange). An error term $O(1/\log x)$, or a second term as for
   Landau–Ramanujan, needs the Selberg–Delange method with a zero-free region for Hecke $L$-functions, uniform in
   the Grössencharacter (available: Coleman 1990; not attempted).
5. **Subsets** of model sets: nothing here (phase 3).

---

## 8. Checks done, and points for the reviewer

- [COMPUTED] `p4_exceptional.log`: certified values; also reproduces $0.70450$, $0.97304$, $1.22067$.
- [COMPUTED] `p4_scan.log`: Lemma 5.1 identity, Lemma 5.2 inequalities, (L1) and (L2) numerically
  ($\max\rho_F/\text{(L1) bound}=0.32$) on 7444 fields; no violation.
- [COMPUTED] `p4_table.log`: all numerical constants quoted in §5; lists of $w$ with $\varphi(w)\mid2g$;
  $w\le2\varphi(w)^2$ for $w\le10^5$ (the inequality $\varphi(w)\ge\sqrt{w/2}$ is classical).
- Evidence for Theorem A from earlier phases: the reviewer's exact identity "box count of $\delta$ with even inert
  valuations $=D_{\rm box}$" for $\mathbb Q(\zeta_{12})$, $\mathbb Q(\zeta_5)$; enumeration to $n=10^6$ within 1% for nine
  fields including $r=0,1,2$ and $h=2$.
- Rung (a) of the task ($\mathbb Q(\zeta_{12})$, $\mathbb Q(\zeta_5)$, $\mathbb Q(\zeta_8)$) is the special case in which
  $G=1$ and $r\le1$: then Lemma 3.2, the oscillating terms of Prop. 3.6 and §3.5 are empty, $N(\mathfrak a)\cap F_{\gg 0}=\{\delta\gg0:(\delta)\in S\}$
  exactly (class number one, $U^+=N(O_K^\times)$: $2-\sqrt3=N(1-\zeta_{12})$, and $U^+=U^2$ for $\mathbb Q(\sqrt5)$,
  $\mathbb Q(\sqrt2)$), and the proof is Lemma 3.3(a),(c) with $T=\emptyset$, Lemmas 3.4, 3.5, the normalisation, and §4.
- Points I would like checked: (1) Lemma 3.2 (extension of characters from $P^+$ to $I_F$ and the claim that the
  result is a Grössencharacter in Neukirch's sense; the sign-character step). (2) Lemma 3.3: the Euler-factor
  bookkeeping at primes of $T$ and of $\mathrm{Ram}\setminus T$, and that $\upsilon(\mathfrak p)$ for $\mathfrak p\in T$ (an
  arbitrary unimodular number produced by the extension) is harmless. (3) The normalisation
  $I_g=h^+/(\rho_F\sqrt{d_F})$ by double counting. (4) Lemma 3.7 when $\mathfrak B$ is not integral at split primes.
  (5) Lemma 5.2: the form of Chevalley's formula with infinite places, and $h_K\ge|\mathrm{Cl}_K^G|$.
  (6) The exact statements of (D), (L1), (L2) in the originals.

## 9. Files (`../code/C/p4/`)

- `p4_core.gp`: `cmdata(polF, alpha, B, cert)` for $K=F(\sqrt{-\alpha})$: $g,d_F,N\mathfrak d,r,h_K,h_F,w,Q,E_{\rm ram},E_{\rm in}$
  (truncated), $c_K^2$, $T'$, the bound of Lemma 5.1.
- `p4_exceptional.gp` → `p4_exceptional.log` (`gp -q p4_exceptional.gp`, 1 min): certified lower bounds for
  $\mathbb Q(\sqrt{-3})$, $\mathbb Q(i)$, $\mathbb Q(\sqrt{-7})$, $\mathbb Q(\zeta_m)$, $m=8,5,12,7,9,15,16,20,24,11$.
- `p4_scan.gp` → `p4_scan.log` (`gp -q -s 2000000000 p4_scan.gp`, 1–2 min): audit of Lemmas 5.1, 5.2 on 7444 fields.
- `p4_table.gp` → `p4_table.log` (`gp -q p4_table.gp`, 1 min): constants of §5.

References not listed in §2: P. Bernays, Dissertation, Göttingen 1912; P. Moree, R. Osburn, *Two-dimensional
lattices with few distances*, Enseign. Math. (2) 52 (2006), 361–380, arXiv math/0604163 [read];
R. W. K. Odoni, Mathematika 22 (1975), 71–80; ibid. 108–111; J. Number Theory 10 (1978), 324–333 [extracts only];
M. D. Coleman, *A zero-free region for the Hecke L-functions*, Mathematika 37 (1990), 287–304 [not opened].
