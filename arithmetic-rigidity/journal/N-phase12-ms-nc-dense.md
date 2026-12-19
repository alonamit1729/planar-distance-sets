# N, phase 12: MS$_{\rm nc}$ for dense subsets of non-CM box sets

Investigator N, 19 Dec 2026, one pass of about two hours. Nothing here was read by a second person.
Scripts and logs: `../code/N/phase12/` (`subsets.py`, `subsets.log`, `subsets_13.log`).
Tags: **[PROVED]** (complete proof here), **[PROVED-GIVEN: X]** (complete proof here from X),
**[TRANSFER]** (the proof is a proof of [DS-CM] with named substitutions; I checked every line of that proof against
the substitutions but did not retype it), **[PROOF SKETCH]**, **[COMPUTED]**, **[OPEN]**.
References: [DS-CM] = `paper/dense-subsets-cm.tex` (cited by label and title, since it has no stable numbering yet;
it is itself unaudited), [DS] = `paper/dense-subsets.tex`, [N11] = `N-phase11-ms-nc.md`, [N9] = `N-phase9-non-cm.md`,
[E6] = `E-phase6-cm-periodic.md`.

## 0. Result and status

Notation of [N11]: $K\subset\mathbb C$ conjugation-stable, non-real, $F=K\cap\mathbb R$, $\tau$ complex conjugation,
$N=N_{K/F}$, $e\ge1$ Euclidean, $l$ Lorentzian, $s$ complex places of $F$, $g=e+l+2s$, $k=l+s$,
$U^1=\{u\in O_K^\times:u\,\tau u=1\}\cong\mu_K\times\mathbb Z^k$, $w=|\mu_K|$,
$m_K=\beta\,(\frac2\pi)^e(\frac12)^l(\frac1{2\pi})^s\sqrt{|d_F|N\mathfrak d}$, $\beta=2^{1-r}\sqrt{L(1,\chi)E/(\pi\rho_F)}$.
Box sets: $M(\mathfrak a,R)=\{z\in\mathfrak a:|\sigma z|\le R_\sigma\ \forall\sigma\}$, radii equal at complex conjugate embeddings
(the radii at $\sigma$ and $\sigma\tau$ are independent).

> **Theorem MS$_{\rm nc}$ [PROVED-GIVEN: Input NC-EQ (§6.1), (H), (HP), (M); with the TRANSFER steps listed in §9].**
> Let $K$ be conjugation-stable and non-real (any signature), $\mathfrak a$ a fractional ideal, $\delta>0$, $\tau_0\in(0,1)$. There is
> $n_1=n_1(K,[\mathfrak a],\delta,\tau_0)$ such that for all radii $R$ and all $S\subseteq M(\mathfrak a,R)$ with
> $|S|\ge\max(n_1,\ \delta\,\mathrm{vol}\,\mathsf B(R)/\mathrm{covol}\,\mathfrak a)$:
> $$D(S)\ \ge\ (1-\tau_0)\,m_K\,\frac{|S|}{\sqrt{\log|S|}} .$$
> Ineffective, no rate. More precisely $m_K$ may be replaced by
> $m_K\cdot(2\varkappa_{\rm L})^l(\pi\varkappa_{\rm C})^s$, where $\varkappa_{\rm L}\in[\frac12,1]$, $\varkappa_{\rm C}\in[\frac1\pi,\frac6\pi]$ are the best constants in the
> two-set lemmas of §5.1.

> **Proposition D (the full-box constant is not the constant for dense subsets) [PROVED-GIVEN: Theorem NC-A of [N11], for
> $s=0$; COMPUTED].** If $s=0$, the subset $S^\diamond\subset M(\mathfrak a,R)$ cut out by the diamond $|x|/R_\sigma+|y|/R_{\sigma\tau}\le1$ at
> each Lorentzian place has density $2^{-l}$ and $D(S^\diamond)\le(2^l m_K+o(1))|S^\diamond|/\sqrt{\log|S^\diamond|}$, while the full box
> has $4^lm_K$ ([N11] Theorem NC-B). So the sharp constant $\kappa^{\rm sub}_K$ for dense subsets satisfies
> $m_K\le\kappa_K^{\rm sub}\le2^lm_K<4^lm_K$ (for $s\ge1$: $\le2^l6^sm_K$, sketch).

So the "ideal" form of the task (dense subsets have the full-set constant $4^l16^sm_K$) is **false** for every non-CM
field. The analogue of $c_K$ is a constant in $[m_K,2^l6^sm_K]$; which one is an open problem about a hyperbolic
Brunn–Minkowski inequality (§8). For the Conditional Main Theorem only $m_K$ matters: $m_K\ge1.378$ for non-CM
quartics, $\ge1.1549$ for sextics, $\ge0.983$ in the range of Theorem N9.2, all above $0.9730>0.783$ (§8.3).

| step | statement | status |
|---|---|---|
| §2 | orbit normalisation: $r_*(\nu)=|\Phi_\nu/U^1|$, identity $T_\nu=\int|\widehat{1_S}|^2S_\nu$ with the truncated fibre sum, Lemma Red$_{\rm nc}$ | [PROVED] |
| §3 | Lemma R$_{\rm nc}$ (sifted exponential sums in boxes with interval factors) | [TRANSFER], changes written |
| §4 | Theorem E$_{\rm nc}$ (minor arcs), with reduced window representatives | [PROVED-GIVEN: Lemma R$_{\rm nc}$, (H), (M)] |
| §5 | NK at infinity for all signatures, Proposition N$_{\rm nc}$ | [PROVED] (two-set lemmas from [E6], re-derived) + [TRANSFER] |
| §6.1 | Input NC-EQ: norms by type, with local conditions and arguments at complex places | **[PROOF SKETCH], the one unwritten input** |
| §6.2 | Proposition NC-F (fibre equidistribution on $\Gamma_{\rm nc}$ with compactly supported test functions) | [PROVED-GIVEN: (H), (HP), Lemma R$_{\rm nc}$]; changed steps written |
| §7 | assembly, order of limits, constant | [PROVED-GIVEN the above] |
| §8 | sharpness, Proposition D, numerics, thresholds | as tagged |

Honest summary of the weak points is in §9.

## 1. Conventions

**Places.** Places $\sigma$ of $K$ with $n_\sigma\in\{1,2\}$; above a Euclidean $\rho$ one complex place; above a non-Euclidean
$\rho$ two places $\sigma_\rho,\sigma_\rho\tau$ (both real or both complex). $K_{\mathbb R}=\mathbb C^e\times(\mathbb R^2)^l\times(\mathbb C^2)^s$,
$F_{\mathbb R}=\mathbb R^{e+l}\times\mathbb C^s$, $\mathbf N:K_{\mathbb R}\to F_{\mathbb R}$, $\mathbf N(w)_\rho=|w_\sigma|^2$ (Euclidean), $w_{\sigma}w_{\sigma\tau}$ (otherwise).
$\mathsf B(R)=\{w:|w_\sigma|\le R_\sigma\}$, $\mathsf B_c=\mathsf B((c,\dots,c))$, $x=x(R)=\prod_\sigma R_\sigma^{n_\sigma}$,
$\mathrm{vol}\,\mathsf B(R)=\mathrm{vol}(\mathsf B_1)\,x$, $\mathrm{vol}\,\mathsf B_1=\pi^e4^l\pi^{2s}$. $\mathfrak A:=x/\sqrt{\log x}$ is the unit in which norms are counted.
$\mathrm{covol}\,\mathfrak a=2^{-e-2s}\sqrt{|d_K|}N\mathfrak a$, $\mathrm{covol}\,\mathfrak n_0=2^{-s}\sqrt{|d_F|}N\mathfrak a$ ($\mathfrak n_0=N_{K/F}\mathfrak a$), so
$\mathrm{covol}\,\mathfrak a/\mathrm{covol}\,\mathfrak n_0=2^{-e-s}\sqrt{|d_F|N\mathfrak d}$.

**Pairing.** $\langle\theta,z\rangle=\mathrm{Tr}_{K_{\mathbb R}/\mathbb R}(\theta z)$ (no conjugation; with $\tau$ exchanging coordinates the form of
[DS-CM] is not convenient). $\langle\theta,xy\rangle=\langle\theta x,y\rangle$. $\mathfrak b^*=(\mathfrak b\mathfrak D_K)^{-1}$, $(\mathfrak c\mathfrak b)^*=\mathfrak c^{-1}\mathfrak b^*$,
$\mathfrak f_{\mathfrak a}(t)=\{x\in O_K:xt\in\mathfrak a^*\}$; $y\mapsto e(\langle t,y\rangle)$ is trivial on $\mathfrak c\mathfrak a$ iff $\mathfrak f_{\mathfrak a}(t)\mid\mathfrak c$.
Major arcs, for a vector of radii $R$:
$$\mathfrak M_{\mathfrak a}(Q,\mathsf K;R)=\{\theta\in K_{\mathbb R}:\exists t\in K,\ N\mathfrak f_{\mathfrak a}(t)\le Q,\ |\theta_\sigma-\sigma t|\le\mathsf K/R_\sigma\ \forall\sigma\}.$$

**Types.** For $\nu\in F^\times$: $t(\nu)=t_R(\nu)\in F_{\mathbb R}$, $t_\rho=\rho\nu/R_\sigma^2$ (Euclidean), $\rho\nu/(R_{\sigma}R_{\sigma\tau})$ (otherwise); it is
$\mathbf N(d/R)$ for $N(d)=\nu$. $\mathfrak B_c=\mathbf N(\mathsf B_{\sqrt c})=[0,c]^e\times[-c,c]^l\times\{|v|\le c\}^s$, $\mathrm{vol}\,\mathfrak B_c=c^g2^l\pi^s$.
For $\eta_0>0$: $\mathfrak B_c^{\eta_0}=\{t\in\mathfrak B_c:|t_\rho|\ge\eta_0$ at every non-Euclidean $\rho\}$.
$\mathcal N_{\mathfrak a}=N(\mathfrak a\setminus0)$, $\mathfrak m_\nu=\nu\mathfrak n_0^{-1}$, $\Phi_\nu=\{d\in\mathfrak a:N(d)=\nu\}$ (infinite if $k\ge1$).

**Units.** $\epsilon\in O_K^\times$ maps $M(\mathfrak a,R)\to M(\mathfrak a,(|\sigma\epsilon|R_\sigma))$ by a similarity of the plane, $\Phi_\nu\to\Phi_{N(\epsilon)\nu}$,
$\mathfrak m_\nu$ is unchanged, $|t_\rho|$ is unchanged, and $\theta\in\mathfrak M(Q,\mathsf K;\epsilon R)$ iff $\theta\epsilon\in\mathfrak M(Q,\mathsf K;R)$. The vectors
$(\log|\sigma\epsilon|)_\sigma$ form a lattice of full rank in $\{\sum n_\sigma v_\sigma=0\}$, so every $R$ is equivalent to a **balanced** one,
$c_K^{-1}\varrho\le R_\sigma\le c_K\varrho$, $\varrho=x^{1/2g}$. Every statement below is equivariant; I prove it for balanced $R$. (This
replaces the balancing by $O_F^\times$ of [DS-CM] `eq:balanced`: more radii, more units. $N(\epsilon)$ may be negative at
Lorentzian places, so all sign patterns must be treated together, as they are.)

**Positions** ([N11] §3.1). $\mathrm{pos}:U^1\to\mathbb R^k$, $\Lambda=\mathrm{pos}(U^1)$ a full lattice, kernel $\mu_K$. For $w\in K_{\mathbb R}$ with $\mathbf N(w)_\rho\ne0$
at the non-Euclidean places, $p(w)=(\log|w_{\sigma_\rho}|-\frac12\log|\mathbf N(w)_\rho|)_\rho$; $p(wu)=p(w)+\mathrm{pos}(u)$. Fix $C_\Lambda$ such that every
class of $\mathbb R^k/\Lambda$ has a representative of sup-norm $\le C_\Lambda$; $w$ is **reduced** if $\|p(w)\|_\infty\le C_\Lambda$. Then
$|w_{\sigma_\rho}|,|w_{\sigma_\rho\tau}|\in[e^{-C_\Lambda},e^{C_\Lambda}]\sqrt{|\mathbf N(w)_\rho|}$.
*Orbit count.* For $c\ge1$, $d\in\Phi_\nu$: $|U^1d\cap\mathsf B(cR)|=w\cdot\#(\Lambda\cap$ a translate of $\prod_\rho[0,\log(c^2/|t_\rho|)])$ (the conditions at
$\sigma_\rho$ and $\sigma_\rho\tau$ bound $\mathrm{pos}_\rho(u)$ above and below). Hence, with $C'_\Lambda$ depending on $\Lambda$ only,
$$|U^1d\cap\mathsf B(cR)|\le L_c(\eta_0):=w\,C'_\Lambda\big(1+\log(c^2/\eta_0)\big)^k\qquad\text{if }t(\nu)\in\mathfrak B^{\eta_0}_{c^2}. \tag{1.1}$$

**Cited theorems.** (H), (HP), (M), (RB), (BM), (LC), (H90), (WA) exactly as in [DS-CM] "Cited theorems" and [N11] §1;
(H) is needed for Grössencharacters whose infinity type has factors $|x|^{iy}\mathrm{sgn}(x)^a$ at real places of $K$ and
$|w|^{iy}(w/|w|)^n$ at complex places. [Hecke 1920; cited from memory, as everywhere in the campaign.]

## 2. Step (1): orbits, the identity, the reduction

### 2.1 Algebra of the fibres modulo $U^1$  [PROVED; TRANSFER of [DS-CM] `lem:fibre`, `lem:fibreideals`, `lem:G`, `lem:window`]

$\Phi_\nu$ is a finite union of $U^1$-orbits; $r_*(\nu):=|\Phi_\nu/U^1|$. In each proof of [DS-CM] Section "The algebra of the
fibres" the only use of CM is $\{u\in O_K^\times:u\bar u=1\}=\mu_K$, used to say that a generator of an ideal with
prescribed relative norm is unique up to $\mu_K$. Replace $\mu_K$ by $U^1$ and "$w$-to-one" by "constant on $U^1$-orbits
and injective on orbits". This gives, with $\mathcal J,\mathcal P^1,\mathcal G=\mathcal J/\mathcal P^1$ as there ($\tau$ for the bar):
- (`lem:fibreideals`) $U^1d\mapsto(d/d_0)$ is a bijection from $\Phi_\nu/U^1$ onto $\{\mathfrak J=\prod(\tau\mathfrak P/\mathfrak P)^{k_{\mathfrak p}}:-b_{\mathfrak p}\le k_{\mathfrak p}\le a_{\mathfrak p},\ \mathfrak J\in\mathcal P^1\}$.
- (`lem:G`) $r_*(\nu)\ge2^{\omega_{\rm s}(\mathfrak m_\nu)-|\mathcal G|^2}$.
- (`lem:window`) Window primes: $\mathfrak p\in\mathcal P_{\rm pr}$ (split, $\mathfrak P$ principal), $\varpi_{\mathfrak p}$ a generator, $\pi_{\mathfrak p}=N(\varpi_{\mathfrak p})$ (any sign at
  Lorentzian places). $\nu=\nu_1\nu_2$, $\nu_1=\prod_{\mathcal W}\pi_{\mathfrak p}^{v_{\mathfrak p}(\mathfrak m_\nu)}$; $\nu\leftrightarrow(\nu_1,\nu_2)$ bijective as there. For
  $m=\prod_{\mathfrak p\in T}\pi_{\mathfrak p}$, $T\subseteq\mathcal W$: $\Phi^O_m$ consists of the $2^{|T|}$ orbits $U^1\prod_T\varpi_{\mathfrak p}^{(\pm)}$, $\varpi^{(-)}=\tau\varpi$.

**New: reduced representatives.** For $m$ as above let $\mathcal X_m\subset\Phi^O_m$ contain one **reduced** element of each of the
$2^{|T|}$ orbits. Then:
$$\mathcal X_m\times\Phi^{\mathfrak a}_{\nu_2}\to\Phi^{\mathfrak a}_{m\nu_2},\ (x,y)\mapsto xy\ \text{ is a bijection},\qquad r_*(m\nu_2)=2^{|T|}r_*(\nu_2), \tag{2.1}$$
$$|\sigma x|=\sqrt{\rho m}\ (\text{Euclidean}),\qquad e^{-C_\Lambda}\sqrt{|\rho m|}\le|\sigma x|\le e^{C_\Lambda}\sqrt{|\rho m|}\ (\sigma\mid\rho\text{ non-Euclidean}),\qquad x\in\mathcal X_m. \tag{2.2}$$
*Proof of (2.1).* For $d\in\Phi_{m\nu_2}$ write $(d)\mathfrak a^{-1}=\mathfrak B_1\mathfrak B_2$ with $\mathfrak B_1$ the part above $\mathcal W$; $\mathfrak B_1$ is one of the
$2^{|T|}$ ideals of relative norm $mO_F$, so $\mathfrak B_1=(x)$ for exactly one $x\in\mathcal X_m$, and $y=d/x\in\mathfrak a\mathfrak B_2\subseteq\mathfrak a$ has $N(y)=\nu_2$.
Conversely $xy\in\mathfrak a$, $N(xy)=m\nu_2$, and $x$ is recovered from $xy$ as the generator in $\mathcal X_m$ of the $\mathcal W$-part of
$(xy)\mathfrak a^{-1}$, because $(y)\mathfrak a^{-1}$ is prime to $\mathcal W$. The count follows since $y\mapsto xy$ commutes with $U^1$. $\square$
The point of (2.2): the size of the representatives is controlled by $K$ alone, not by the window. This is what
keeps the order of constants in §4 non-circular.

### 2.2 The identity  [PROVED]

For finite $S\subset\mathfrak a$, $f=1_S*1_{-S}$, $\widehat{1_S}(\theta)=\sum_{z\in S}e(-\langle\theta,z\rangle)$ on $\mathbb T_{\mathfrak a}=K_{\mathbb R}/\mathfrak a^*$. If $S\subseteq\mathsf B(R)$ then $f$ is
supported in $\mathsf B(2R)$, so for every $\nu\in\mathcal N_{\mathfrak a}$
$$T_\nu:=\#\{(z,z')\in S^2:N(z-z')=\nu\}=\sum_{d\in\Phi_\nu\cap\mathsf B(3R)}f(d)=\int_{\mathbb T_{\mathfrak a}}|\widehat{1_S}(\theta)|^2\,S_\nu(\theta)\,d\theta,\qquad S_\nu(\theta)=S^R_\nu(\theta):=\sum_{d\in\Phi_\nu\cap\mathsf B(3R)}e(\langle\theta,d\rangle).$$
$D(S)=\#\{\nu:T_\nu>0\}$ ($\rho_1$ is injective on $F$), and $T_\nu>0$ forces $t(\nu)\in\mathfrak B_4$. The truncation at $3R$ instead of
$2R$ leaves room for the smoothing: $F_\mu*\tilde F_\mu$ below is supported in $\mathsf B((2+\eta)R)$. $S_\nu$ is a finite sum,
$|S_\nu|\le S_\nu(0)=|\Phi_\nu\cap\mathsf B(3R)|\le L_3(\eta_0)\,r_*(\nu)$ for $t(\nu)\in\mathfrak B_9^{\eta_0}$ by (1.1), and
$S_{N(\epsilon)\nu}^{\epsilon R}(\theta)=S^R_\nu(\theta\epsilon)$ for $\epsilon\in O_K^\times$.
So the answer to "how to set up the count": **normalise by the number of orbits $r_*(\nu)$, which is as
multiplicative as $r$ was, and put the window into the fibre sum.** The price is the unbounded factor
$|\Phi_\nu\cap\mathsf B(3R)|/r_*(\nu)\asymp\prod_\rho(1+\log(9/|t_\rho|))$; it is bounded on $\mathfrak B_9^{\eta_0}$, and types outside
$\mathfrak B_9^{\eta_0}$ have measure $O(\eta_0)$. Edge effects (orbits with no point in the box, [N9] §1.3) need no separate
treatment: they are part of the fibre measure of §6.

**Lemma Red$_{\rm nc}$ [PROVED].** Let $S\subseteq M(\mathfrak a,R)$, $\mu$ a probability measure on $\mathfrak a$ with finite support in $\mathsf B(R/2)$,
$F_\mu=1_S*\mu$, $\eta_0,\varepsilon>0$, $Q,\mathsf K\ge1$. Assume (i) $1-|\hat\mu(\theta)|^2\le\varepsilon$ on $\mathfrak M_{\mathfrak a}(Q,\mathsf K;R)$; (ii) for all
$\theta\notin\mathfrak M_{\mathfrak a}(Q,\mathsf K;R)$: $\sum_{\nu\in\mathcal N_{\mathfrak a},\,t(\nu)\in\mathfrak B_9^{\eta_0}}|S_\nu(\theta)|/r_*(\nu)\le\varepsilon\,\mathfrak A$. Then for every $\nu$ with $t(\nu)\in\mathfrak B_9^{\eta_0}$:
$$T_\nu\ \ge\ \sum_{d\in\Phi_\nu}(F_\mu*\tilde F_\mu)(d)-\varepsilon\,|S|\,L_3(\eta_0)\,r_*(\nu)-e_\nu,\qquad e_\nu\ge0,\quad\sum_{t(\nu)\in\mathfrak B_9^{\eta_0}}\frac{e_\nu}{r_*(\nu)}\le\varepsilon\,|S|\,\mathfrak A .$$
*Proof.* $F_\mu*\tilde F_\mu$ is supported in $S-S+\mathrm{supp}\,\mu-\mathrm{supp}\,\mu\subseteq\mathsf B(3R)$ (this is why the support of $\mu$ is
restricted; in §7 it has radii below $\eta_kR_\sigma\le R_\sigma/2$). Then
$\sum_{d\in\Phi_\nu}(F_\mu*\tilde F_\mu)(d)=\int|\widehat{1_S}|^2|\hat\mu|^2S_\nu$ and
$T_\nu-\sum_{\Phi_\nu}(F_\mu*\tilde F_\mu)=\int|\widehat{1_S}|^2(1-|\hat\mu|^2)S_\nu$. On $\mathfrak M$: at most $\varepsilon\int|\widehat{1_S}|^2\cdot L_3r_*(\nu)=\varepsilon|S|L_3r_*(\nu)$.
Put $e_\nu=\int_{\mathbb T\setminus\mathfrak M}|\widehat{1_S}|^2|S_\nu|$ and use (ii) and Parseval. $\square$

## 3. Step (3a): Lemma R with interval factors  [TRANSFER of [DS-CM] Section "A sieve for split primes ..."]

A **box** is $\mathsf B(Y)$ with radii $Y_\sigma$ equal at conjugate embeddings; $\mathfrak y=\prod_\sigma Y_\sigma^{n_\sigma}$ (so $\mathrm{vol}=\mathrm{vol}(\mathsf B_1)\mathfrak y$).
$\rho_{\mathcal Q}(y)=1$ iff no prime of $\mathcal Q$ divides $\mathfrak m_{N(y)}$; $V_{\mathcal Q}=\prod_{\mathcal Q}(1-1/N\mathfrak p)^2$.

> **Lemma R$_{\rm nc}$.** For every $\varepsilon_1\in(0,1)$ there are $Q_1,\mathsf K_1\ge1$, $\gamma_1\ge c_g/\log(2/\varepsilon_1)$ and $Y_0$ such that for all
> boxes with $\mathfrak y\ge Y_0$, all $2\le z\le\mathfrak y^{2\gamma_1}$, all sets $\mathcal Q$ of split primes of norm $\le z$, all integral $\mathfrak e$ with
> $N\mathfrak e\le\log\mathfrak y$ prime to $\mathcal Q$, and all $\phi\in K_{\mathbb R}$:
> (R1) $\sum_{y\in\mathfrak e\mathfrak a\cap\mathsf B(Y)}\rho_{\mathcal Q}(y)\le(1+\varepsilon_1)V_{\mathcal Q}\,\mathrm{vol}\,\mathsf B(Y)/(N\mathfrak e\,\mathrm{covol}\,\mathfrak a)$;
> (R2) $|\sum_{y\in\mathfrak a\cap\mathsf B(Y)}\rho_{\mathcal Q}(y)e(\langle\phi,y\rangle)|\le\varepsilon_1V_{\mathcal Q}\,\mathrm{vol}\,\mathsf B(Y)/\mathrm{covol}\,\mathfrak a$ if $\phi\notin\mathfrak M_{\mathfrak a}(Q_1,\mathsf K_1;Y)$.

*Proof: what changes in [DS-CM].* The block sieve (`lem:comb`, `lem:mainterms`, `lem:splitsieve`) is combinatorial; it uses
the splitting $\mathfrak p O_K=\mathfrak P\,\tau\mathfrak P$ and nothing else. No change. For the rest, line by line:
1. *Equivariance.* Under $O_K^\times$ (§1), so the box may be assumed balanced, $Y_\sigma\asymp\varrho=\mathfrak y^{1/2g}$.
2. `lem:lattice`(a) holds for every number field of degree $2g$. (b): $\prod_\sigma|\sigma y|^{n_\sigma}\ge N\mathfrak b$ and AM–GM give $|y|\ge c\,(N\mathfrak b)^{1/2g}$;
   reduced basis as there. (c): the boundary of a balanced box (product of $e+2s$ discs and $2l$ intervals) has a
   $t'$-neighbourhood of volume $\le C\varrho^{2g-1}t'$; the cell argument is unchanged. Main term $\mathrm{vol}\,\mathsf B(Y)/\mathrm{covol}(\mathfrak b)$.
3. `lem:onelattice` uses only 2(b), (c) and the pairing; with $\langle\phi,y\rangle=\mathrm{Tr}(\phi y)$ the dual of $\mathfrak c\mathfrak a$ is $\mathfrak c^{-1}\mathfrak a^*$ (no bar).
   `lem:dich` uses only `lem:onelattice`, `lem:lattice` and that $t_{\mathfrak c}-t_{\mathfrak c'}$ lies in a fractional ideal. No change.
4. (R1) and the reduction of (R2) to type I sums: no change.
5. *Case (II), the archimedean integral.* $J(\eta,Y)=\int_{\mathsf B(Y)}e(\langle\eta,u\rangle)du$ factorises over the places of $K$. At a complex
   place: the Bessel factor of [DS-CM] `eq:J`, $\le\pi Y_\sigma^2\min(1,(|\eta_\sigma|Y_\sigma)^{-3/2})$. **At a real place:**
   $\int_{-Y_\sigma}^{Y_\sigma}e(\eta_\sigma u)du=\sin(2\pi\eta_\sigma Y_\sigma)/(\pi\eta_\sigma)$, $\le2Y_\sigma\min(1,(|\eta_\sigma|Y_\sigma)^{-1})$. So
   $|J(\eta,Y)|\le\mathrm{vol}\,\mathsf B(Y)\min_\sigma\min(1,(|\eta_\sigma|Y_\sigma)^{-1})$. The decay exponent $1$ instead of $\frac32$ changes only the last
   line: choose $2(2^gQ_1^{-1/2}+\mathsf K_1^{-1})\le\varepsilon_1/4$. The cell comparison `eq:cellint` uses Lipschitz continuity of
   $u\mapsto e(\langle\eta,u\rangle)$ and item 2(c). No change.
6. The Ramanujan-type sum is over $\mathfrak a/M\mathfrak a$ and ideals $\mathfrak d\mid\mathfrak Q$ of $K$: no change (with $\mathfrak f$ for $\bar{\mathfrak f}$). $\square$

So the answer to question (3) for Lemma R is yes: an interval window only weakens the decay of the singular
integral from $(|\eta|Y)^{-3/2}$ to $(|\eta|Y)^{-1}$, and any decay suffices because $\mathsf K_1$ is at our disposal.

## 4. Step (3b): Theorem E$_{\rm nc}$ (minor arcs)

> **Theorem E$_{\rm nc}$ [PROVED-GIVEN: Lemma R$_{\rm nc}$, (H) for class characters, (M)].** For every $\varepsilon>0$, $\eta_0>0$ there are
> $Q,\mathsf K\ge1$, $x_0$ such that for all radii $R$ with $x(R)\ge x_0$ and all $\theta\in K_{\mathbb R}\setminus\mathfrak M_{\mathfrak a}(Q,\mathsf K;R)$:
> $$\sum_{\nu\in\mathcal N_{\mathfrak a},\ t_R(\nu)\in\mathfrak B_9^{\eta_0}}\frac{|S^R_\nu(\theta)|}{r_*(\nu)}\ \le\ \varepsilon\,\frac{x}{\sqrt{\log x}} .$$

*Proof.* $R$ balanced. Fix a window $\mathcal W\subset\mathcal P_{\rm pr}$ (norms in $[P_1,P_2]$, mass $\varkappa$), $\mathcal G_{\mathcal W}=\{m=\prod_T\pi_{\mathfrak p}:\varkappa/4\le|T|\le4\varkappa\}$, sets
$\mathcal X_m$ of reduced representatives (§2.1), $\mathcal B_{\mathcal W}=\{x-x'\ne0:x,x'\in\mathcal X_m,m\in\mathcal G_{\mathcal W}\}$ (finite, nonzero elements of $O_K$),
$b_-=\min_{b,\sigma}|\sigma b|>0$, $N_+=\max_b|N_{K/\mathbb Q}b|$, $m_+=\max_{m,\rho}|\rho m|$, $N_0=\max_m|N_{F/\mathbb Q}m|$.

*Step 1 (factorisation).* Let $\nu=m\nu_2$, $m=\nu_1\in\mathcal G_{\mathcal W}$, $t(\nu)\in\mathfrak B_9^{\eta_0}$. By (2.1),
$$S_\nu(\theta)=\sum_{y\in\Phi_{\nu_2}}\ \sum_{x\in\mathcal X_m}1[xy\in\mathsf B(3R)]\,e(\langle\theta x,y\rangle)=2^{|T|}\sum_{y\in\Phi_{\nu_2}}G_m(\theta;y),\qquad G_m(\theta;y):=2^{-|T|}\sum_{x\in\mathcal X_m}1[xy\in\mathsf B(3R)]e(\langle\theta x,y\rangle).$$
If $G_m(\theta;y)\ne0$ then by (2.2) $y\in\mathsf B(Y^m)$, $Y^m_\sigma:=3e^{C_\Lambda}R_\sigma/\sqrt{|\rho m|}$, and
$|\rho N(y)|=|\rho\nu|/|\rho m|\ge\eta_0R_\sigma R_{\sigma\tau}/|\rho m|$ at the non-Euclidean places. Call $\mathsf P_m^{\eta_0}$ the set of $y\in\mathfrak a\cap\mathsf B(Y^m)$ with
this lower bound. An orbit $U^1y$ has at most $L':=w\,C'_\Lambda(1+\log(9e^{2C_\Lambda}/\eta_0))^k$ points in $\mathsf P_m^{\eta_0}$: as in (1.1), the
two conditions at $\sigma_\rho,\sigma_\rho\tau$ confine $\mathrm{pos}_\rho(u)$ to an interval of length $\log(Y^m_{\sigma}Y^m_{\sigma\tau}/|\rho N(y)|)\le\log(9e^{2C_\Lambda}/\eta_0)$.
**$L'$ depends on $K$ and $\eta_0$ only.** With $W_{\mathcal W}(y)=1/r_*(N(y))$ if $\mathfrak m_{N(y)}$ is prime to $\mathcal W$, and $0$
otherwise, $r_*(\nu)=2^{|T|}r_*(\nu_2)$ gives
$$\Sigma_1:=\sum_{\substack{t(\nu)\in\mathfrak B_9^{\eta_0}\\ \nu_1\in\mathcal G_{\mathcal W}}}\frac{|S_\nu(\theta)|}{r_*(\nu)}\le\sum_{m\in\mathcal G_{\mathcal W}}\sum_{y\in\mathsf P^{\eta_0}_m}W_{\mathcal W}(y)\,|G_m(\theta;y)|
\le\Big(\sum_m\sum_{y\in\mathsf P_m^{\eta_0}}W_{\mathcal W}(y)\Big)^{1/2}\Big(\sum_m\sum_{y\in\mathfrak a\cap\mathsf B(Y^m)}W_{\mathcal W}(y)|G_m(\theta;y)|^2\Big)^{1/2}.$$
*Step 2 (first factor).* For fixed $m$, $\sum_{y\in\mathsf P_m^{\eta_0}}W_{\mathcal W}(y)=\sum_{\nu_2}|\Phi_{\nu_2}\cap\mathsf P_m^{\eta_0}|/r_*(\nu_2)\le L'\cdot\#\{\nu_2\}$, and the pairs
$(m,\nu_2)$ that occur correspond to distinct $\nu=m\nu_2$ with $t(\nu)\in\mathfrak B_{c_1}$, $c_1:=9e^{2C_\Lambda}$ (since $|\rho\nu_2|\le Y^m_\sigma Y^m_{\sigma\tau}$). Their
number is at most $C_4\mathfrak A$:

**Lemma 4.1 (counting norms by reduced representatives) [PROVED-GIVEN: (R1), (M)].** For every set $\mathcal E\subseteq\mathcal N_{\mathfrak a}$ and
balanced $R$, with $c_1=9e^{2C_\Lambda}$ and $R'_\sigma:=\sqrt{c_1}\,e^{C_\Lambda}\sqrt{R_\sigma R_{\sigma\tau}}$ ($\sqrt{c_1}R_\sigma$ at Euclidean places):
$$\#\{\nu\in\mathcal E:t_R(\nu)\in\mathfrak B_{c_1}\}\ \le\sum_{0\ne y\in\mathfrak a\cap\mathsf B(R')}\frac{1_{\mathcal E}(N(y))}{r_*(N(y))}\ \le\ 2^{|\mathcal G|^2}\sum_{0\ne y\in\mathfrak a\cap\mathsf B(R')}1_{\mathcal E}(N(y))\,2^{-\omega^z(y)},$$
$\omega^z(y)$ the number of split primes of norm $\le z$ dividing $\mathfrak m_{N(y)}$. In particular
$\#\{\nu\in\mathcal N_{\mathfrak a}:t(\nu)\in\mathfrak B_{c_1}\}\le C_4\,x/\sqrt{\log x}$.
*Proof.* Every orbit of $\Phi_\nu$ contains a reduced element $y$; if $t(\nu)\in\mathfrak B_{c_1}$ then $|\sigma y|\le e^{C_\Lambda}\sqrt{|\rho\nu|}\le R'_\sigma$. So
$|\Phi_\nu\cap\mathsf B(R')|\ge r_*(\nu)$: the first inequality. The second is Lemma G. For the last, $2^{-\omega^z}=\mathbb E\rho_{\mathbf Q}$ for a random set
$\mathbf Q$ (each split prime of norm $\le z$ with probability $\frac12$), $\mathbb EV_{\mathbf Q}\le C_0/\sqrt{\log z}$ ([DS-CM] `eq:EV`, from (M)), and
(R1) with $\varepsilon_1=\frac12$, $z=x^{\gamma_1(1/2)}$. $\square$
(This replaces the use of Input A in [DS-CM] `thm:E`: no asymptotic count of norms is needed for the minor arcs.)
So the first factor is at most $L'C_4\mathfrak A$.

*Step 3 (second factor).* $W_{\mathcal W}(y)\le2^{|\mathcal G|^2}\mathbb E\rho_{\mathbf Q}(y)$, $\mathbf Q$ = all of $\mathcal W$ and every other split prime of norm $\le z$ with
probability $\frac12$ ([DS-CM] `eq:majorant`). Expand the square:
$$\sum_{y\in\mathfrak a\cap\mathsf B(Y^m)}\rho_{\mathbf Q}(y)|G_m(\theta;y)|^2=4^{-|T|}\sum_{x,x'\in\mathcal X_m}\ \sum_{y\in\mathfrak a\cap\mathsf B(Y^{x,x'})}\rho_{\mathbf Q}(y)\,e(\langle\theta(x-x'),y\rangle),\qquad Y^{x,x'}_\sigma=\min\Big(\frac{3R_\sigma}{|\sigma x|},\frac{3R_\sigma}{|\sigma x'|}\Big),$$
**because the intersection of the two centred boxes $x^{-1}\mathsf B(3R)$ and $x'^{-1}\mathsf B(3R)$ is again a centred box.** This is
where the sharp cut-off is used, and it is the whole effect of the window in the $U^1$-direction on the minor
arcs: the inner sum is of the type treated in Lemma R$_{\rm nc}$. We have $\prod_\sigma(Y^{x,x'}_\sigma)^{n_\sigma}\le3^{2g}x/|N_{F/\mathbb Q}m|$ and, by (2.2),
$Y^{x,x'}_\sigma\ge3e^{-C_\Lambda}R_\sigma/\sqrt{m_+}$.
Diagonal $x=x'$: at most $(1+\varepsilon_1)V_{\mathbf Q}\mathrm{vol}(\mathsf B_3)x/(|Nm|\mathrm{covol}\,\mathfrak a)$ by (R1). Off-diagonal, $b=x-x'\in\mathcal B_{\mathcal W}$: if
$\theta b\in\mathfrak M_{\mathfrak a}(Q_1,\mathsf K_1;Y^{x,x'})$, say $\theta b=t+\eta$, then $\theta=t/b+\eta/b$ with $N\mathfrak f_{\mathfrak a}(t/b)\le Q_1N_+$ (as $\mathfrak f_{\mathfrak a}(t)(b)\subseteq\mathfrak f_{\mathfrak a}(t/b)$) and
$|\eta_\sigma/\sigma b|\le\mathsf K_1e^{C_\Lambda}\sqrt{m_+}/(3b_-R_\sigma)$; so with
$$Q=N_+Q_1,\qquad\mathsf K=\mathsf K_1e^{C_\Lambda}\sqrt{m_+}/b_-$$
$\theta\in\mathfrak M_{\mathfrak a}(Q,\mathsf K;R)$, excluded. Hence (R2) applies and
$\sum_y\rho_{\mathbf Q}|G_m|^2\le(\frac{1+\varepsilon_1}{2^{|T|}}+\varepsilon_1)V_{\mathbf Q}\mathrm{vol}(\mathsf B_3)x/(|Nm|\mathrm{covol}\,\mathfrak a)$. Taking expectations and summing over $m$ with
[DS-CM] `eq:EV` ($(\sum_m1/|Nm|)\mathbb EV_{\mathbf Q}\le C_0/\sqrt{\log z}$, $z=x^{\gamma_1}$): the second factor is at most
$C_3(2^{1-\varkappa/4}+\varepsilon_1)\,x/\sqrt{\gamma_1\log x}$, $C_3=2^{|\mathcal G|^2}C_0\mathrm{vol}(\mathsf B_3)/\mathrm{covol}\,\mathfrak a$.

*Step 4 (norms with $\nu_1\notin\mathcal G_{\mathcal W}$).* [DS-CM] `lem:X` with Lemma 4.1 in place of its first display: their number among
$t(\nu)\in\mathfrak B_9$ is at most $\frac{C_2}{\sqrt{\gamma_1}}(e^{-\varkappa/4}+P_1^{-1})\mathfrak A$ [TRANSFER: the three cases use only Lemma G, (R1), (M)]. Each
contributes $|S_\nu|/r_*(\nu)\le L_3(\eta_0)$.

*Step 5 (order of choices).* Given $\varepsilon,\eta_0$: $L',L_3$ are fixed. Choose $\varepsilon_1$ with $L'C_4C_3\varepsilon_1/\sqrt{\gamma_1}\le\varepsilon^2/8$ (possible,
$\gamma_1\ge c/\log(2/\varepsilon_1)$); this fixes $Q_1,\mathsf K_1,\gamma_1,Y_0$. Then the window: $P_1$, then $P_2$, with
$L'C_4C_32^{1-\varkappa/4}/\sqrt{\gamma_1}\le\varepsilon^2/8$ and $L_3\frac{C_2}{\sqrt{\gamma_1}}(e^{-\varkappa/4}+P_1^{-1})\le\varepsilon/2$. Then $Q,\mathsf K$ as above and $x_0$ as in
[DS-CM] `thm:E`. Result: $\Sigma_1\le\frac\varepsilon2\mathfrak A$, total $\le\varepsilon\mathfrak A$. $\blacksquare$

*Remarks.* (a) If the representatives were not reduced, $L'$ would grow with the window like $(\log\max_x\|p(x)\|)^k$
against the gain $2^{-\varkappa/8}$; reduction removes the issue entirely. (b) A smooth cut-off in the position variable
is not needed and would be worse here: products of two smooth cut-offs are not of the form covered by Lemma R.
(c) No cancellation is extracted from the sum over the window *of one orbit*; the cancellation is, as in the CM
case, between the $2^{|T|}$ different orbits of $\Phi^O_m$, i.e. between different ideals. The $U^1$-direction is passive.
(d) Weakest point of this section: Step 4 and Lemma 4.1 lean on [DS-CM] `lem:X`, which is unaudited.

## 5. Step (2): the norm Kneser inequality with all kinds of places

### 5.1 Two-set lemmas at infinity  [PROVED; from [E6] §6, re-derived]

- Euclidean ([DS] Lemma 3.7): compact nonempty $W,W'\subset\mathbb C$: $\mathrm{Leb}\{|w-w'|^2\}\ge\frac4\pi\min(|W|,|W'|)$.
- **Lorentzian:** compact $W,W'\subset\mathbb R^2$: $\mathrm{Leb}\{(x-x')(y-y')\}\ge\varkappa_{\rm L}\min(|W|,|W'|)$ with $\varkappa_{\rm L}\ge\frac12$.
  *Proof.* $a(x)=|W_x|$, $b(x)=|W'_x|$, $A=\{a>0\}$, $B=\{b>0\}$, say $|A|\ge|B|>0$ (the image is symmetric in $W,W'$). Pick
  $x^{*}\in B$ with $b(x^*)\ge(1-\epsilon)|W'|/|B|$. The interval of radius $(1-\epsilon)|A|/2$ about $x^*$ does not contain $A$: there are
  $x\in A$, $y\in W_x$ with $|x-x^*|\ge(1-\epsilon)|A|/2$. The image contains $(x-x^*)(y-W'_{x^*})$, of measure
  $\ge(1-\epsilon)^2\frac{|A|}2\frac{|W'|}{|B|}\ge(1-\epsilon)^2|W'|/2$. $\square$
- **Complex:** compact $W,W'\subset\mathbb C^2$: $\mathrm{Leb}_{\mathbb C}\{(z_1-z_1')(z_2-z_2')\}\ge\varkappa_{\rm C}\min(|W|,|W'|)$, $\varkappa_{\rm C}\ge\frac1\pi$. Same proof with the
  disc of area $(1-\epsilon)|A|$ about $z^*$.
Upper bounds for the best constants (take $W=W'$): the diamond $|x|+|y|\le1$ has area 2 and image $[-1,1]$, so
$\varkappa_{\rm L}\le1$; $\{|z_1|+|z_2|\le1\}\subset\mathbb C^2$ has volume $\pi^2/6$ and image the unit disc, so $\varkappa_{\rm C}\le6/\pi$. Squares and bidiscs
give $2$ and $16/\pi$. Among convex centrally symmetric $W$ the diamond-type parallelograms are optimal at a
Lorentzian place (a convex symmetric subset of $\{-M_-\le xy\le M_+\}$ has area $\le8\sqrt{M_+M_-}\le4(M_++M_-)$) [PROVED,
elementary: maximal parallelogram tangent to the four branches]. For non-convex sets I do not know. [OPEN]

### 5.2 Finite places, mixed induction, Proposition N$_{\rm nc}$

The local factors $(\mathfrak a_v,N,\nu_v)$ at finite $v$ and [DS-CM] `lem:local`, `thm:NK` are statements about quadratic étale
algebras over nonarchimedean local fields; nothing changes ([N11] §5.1).
**Theorem NK$_\infty^{\rm nc}$ [PROVED].** For nonempty $X\subseteq K_{\mathbb R}\times\hat{\mathfrak a}_M$ of level $M$ with compact windows:
$(\mathrm{Leb}_{F_{\mathbb R}}\times\nu_M)(\mathbf N(X-X))\ge c_\infty\,m(X)$, $c_\infty=(\frac4\pi)^e\varkappa_{\rm L}^l\varkappa_{\rm C}^s\ge(\frac4\pi)^e2^{-l}\pi^{-s}$.
*Proof.* The induction of [DS-CM] `thm:NKinf`, adding one place $\rho$ of $F$ at a time, with $K_\rho=\mathbb C,\mathbb R^2,\mathbb C^2$ in place of $\mathbb C$:
the proof uses, at the new place, only that for compact sections $X_y,X_{y'}\subset K_\rho$ the set $\mathbf N_\rho(X_y-X_{y'})$ has
measure $\ge c_\rho\min(|X_y|,|X_{y'}|)$ (§5.1), upper semicontinuity of $w'\mapsto|(W_a)_{w'}|$, and Fubini. $\square$

**The fibre measure.** $K^1_{\mathbb R}=\{w\in K_{\mathbb R}^\times:\mathbf N(w)=1\}\cong(S^1)^e\times(\mathbb R^\times)^l\times(\mathbb C^\times)^s$; $U^1$ is discrete and cocompact in it.
Let $\mathrm{Haar}^1$ be the Haar measure of $K^1_{\mathbb R}$ with $\mathrm{Haar}^1(K^1_{\mathbb R}/U^1)=1$; explicitly it is
$\mathcal R^{-1}\prod_{\rm Eucl}\frac{d\varphi}{2\pi}\prod_{\rm Lor}\frac{dx}{|x|}\prod_{\rm cx}\frac{d^2w}{|w|^2}$ with $\mathcal R=2^l(2\pi)^s\mathrm{covol}(\Lambda)/w$. For $t\in F_{\mathbb R}$ with $t_\rho\ne0$ at the
non-Euclidean places let $\sigma_{\infty,t}$ be the image of $\mathrm{Haar}^1$ on the torsor $\mathbf N^{-1}(t)$ (at Euclidean places with $t_\rho=0$:
the point mass). **It has infinite mass if $k\ge1$**, and $\sigma_{\infty,t}(\mathsf B_c)=\frac w{\mathrm{covol}\,\Lambda}\prod_{\rho}\log^+(c^2/|t_\rho|)$ (product over the
non-Euclidean places). With $\sigma_{v,\delta_v}$ as in [DS-CM] `def:fibre`: $\sigma_{t,\delta}=\sigma_{\infty,t}\times\prod_v\sigma_{v,\delta_v}$, and
$\Psi_H(t,\delta)=\int H\,d\sigma_{t,\delta}$ for bounded continuous $H$ on $G=K_{\mathbb R}\times\hat{\mathfrak a}$ with support in some $\mathsf B_c\times\hat{\mathfrak a}$.
[DS-CM] `lem:fibreprops` becomes: (a) the support of $\sigma_{t,\delta}$ is the whole fibre; (b) for $H,H'$ supported in
$\mathsf B_3\times\hat{\mathfrak a}$ and $t\in\mathfrak B_9^{\eta_0}$: $|\Psi_H-\Psi_{H'}|\le\Lambda_3(\eta_0)\|H-H'\|_\infty$, $\Lambda_3(\eta_0)=\frac w{\mathrm{covol}\Lambda}(\log\frac9{\eta_0})^k$; (c) for $H$ of
level $M$, continuous with compact support, $\Psi_H$ is continuous on $\{t_\rho\ne0\ \forall$ non-Euclidean $\rho\}\times\Omega_M$; (d) measurable.
[PROVED: (c) because on $\{|t_\rho|\ge\eta_0\}$ the integral runs over a compact part of the torsor depending continuously on $t$;
the finite part verbatim.]

**Proposition N$_{\rm nc}$ [PROVED-GIVEN Theorem NK$_\infty^{\rm nc}$; TRANSFER of [DS-CM] `prop:N`].** For measurable $F:G\to[0,1]$ with
$m(\{F>0\})<\infty$ and bounded support in $K_{\mathbb R}$, $H=F\star\tilde F$:
$(\mathrm{Leb}_{F_{\mathbb R}}\times\nu)\{\Psi_H>0\}\ge c_\infty\,m(\{F>0\})\ge c_\infty\int F$.
*Proof.* The three steps of `prop:N` (density points with the engulfing property, now with constant $3^{2g}$ for cubes in
$K_{\mathbb R}=\mathbb R^{2g}$; compact exhaustion and Theorem NK$_\infty^{\rm nc}$; fibre averages). In the last step exclude also the null set
where some non-Euclidean $t_\rho=0$; then $\sigma_{t,\delta}$ is defined and charges every neighbourhood of every point of the
fibre, so $\Psi_H(t,\delta)>0$ on $\mathbf N(Z-Z)$ minus a null set. $\square$

## 6. Steps (2), (4): types of norms and fibre equidistribution

### 6.1 Input NC-EQ  [PROOF SKETCH; the one input of this note that is written nowhere]

A *cell* $\mathcal D\subset F_{\mathbb R}$ is a product of bounded intervals (inside $(0,\infty)$ at the Euclidean places, not containing $0$ at the
Lorentzian places) and polar rectangles $\{r_1<|v|\le r_2,\ \alpha_1<\arg v\le\alpha_2\}$ at the complex places.

> **Input NC-EQ.** Let $M\ge1$, $\Omega\subseteq\hat{\mathfrak n}_{0,M}$ compact open, $\mathcal D$ a cell. As $x(R)\to\infty$ over balanced $R$:
> $$\#\{\nu\in\mathcal N_{\mathfrak a}:\ t_R(\nu)\in\mathcal D,\ \nu\in\Omega\}=\big(\nu_M(\Omega)\,\mathrm{Leb}(\mathcal D)+o(1)\big)\,\frac{\beta}{\mathrm{covol}\,\mathfrak n_0}\,\frac{x}{\sqrt{\log x}} .$$

Status. For $M=1$ and $s=0$ this is [N11] Theorem NC-A by inclusion and exclusion over signed boxes
[PROVED-GIVEN (H), (D), (N) there, unreviewed]. For $M=1$, $s\ge1$ it is the weak convergence statement of [N11] §2.5 on
$\mathbb T=F^1_{\mathbb R}/U$ (which sees arguments at complex places) applied to $G_\emptyset$ built from $\mathcal D$ instead of a box, plus
uniformity over the compact set of balanced directions modulo $U$ (indicators of the translates of a Jordan
set by a compact set are uniformly approximable from above and below by an equicontinuous family) [sketch]. For
general $M$: twist by characters of $(O_F/\mathfrak M)^\times$ and prescribe valuations at the primes dividing $M$, as in [E6] §2.3 for
CM fields; [N11] Remark after §2.5 says the only change is the replacement of the totally positive cone by $\mathbb T$
[sketch, not written by anyone]. In the CM case the same statement is [DS-CM] Input EQ, whose proof also exists
only in notes. I rate NC-EQ true 0.95; it is Hecke plus Delange plus Hasse, no new idea, but it is 5 to 8 pages.

**Lemma T$_{\rm nc}$ [PROVED-GIVEN NC-EQ].** For $M\ge1$ and $\mathcal V\subseteq\mathfrak B_4\times\hat{\mathfrak n}_{0,M}$ open:
$\liminf\ \#\{\nu\in\mathcal N_{\mathfrak a}:(t_R(\nu),\nu)\in\mathcal V\}\big/\mathfrak A\ \ge\ (\mathrm{Leb}\times\nu_M)(\mathcal V)\,\beta/\mathrm{covol}\,\mathfrak n_0$.
*Proof.* $\mathcal V$ minus the null set $\{t_\rho=0$ for some $\rho\}$ contains finite disjoint unions of sets (cell)$\times\Omega$ of measure
arbitrarily close to its own. $\square$

### 6.2 Proposition NC-F

> **Proposition NC-F [PROVED-GIVEN: (H), (HP), (WA), (H90), Lemma R$_{\rm nc}$ (R1), Lemma 4.1].** Let $M\ge1$, $H:K_{\mathbb R}\times\mathfrak a/M\mathfrak a\to\mathbb R$
> continuous with support in $\mathsf B_3\times\mathfrak a/M\mathfrak a$, $\varepsilon>0$, $\eta_0>0$. There is $\mathcal E=\mathcal E(M,H,\varepsilon,\eta_0)\subseteq\mathcal N_{\mathfrak a}$, stable under
> $\nu\mapsto N(\epsilon)\nu$, $\epsilon\in O_K^\times$, with $\#\{\nu\in\mathcal E:t_R(\nu)\in\mathfrak B_9\}=o(x/\sqrt{\log x})$ uniformly in $R$, such that for all $R$ and
> all $\nu\in\mathcal N_{\mathfrak a}\setminus\mathcal E$ with $t_R(\nu)\in\mathfrak B_9^{\eta_0}$:
> $$\Big|\frac1{r_*(\nu)}\sum_{d\in\Phi_\nu}H(d/R,\ d\bmod M\mathfrak a)-\Psi_H(t_R(\nu),\nu)\Big|\le\varepsilon .$$

The sum is over the whole (infinite) fibre; it is finite because $H$ has compact support. *Proof,* following the
seven steps of [DS-CM] `prop:F`; I write what changes.

*Step 1 (the group).* $\Gamma_f$ as there. $\Gamma^+=K^1_{\mathbb R}\times\Gamma_f$ (locally compact), $\kappa:K^{1,(M)}\to\Gamma^+$. $\kappa(U^1)$ is discrete and
cocompact in $\Gamma^+$ ($U^1$ is a lattice in $K^1_{\mathbb R}$, $\Gamma_f$ is finite), and
$$\Gamma_{\rm nc}=\Gamma^+/\kappa(U^1)$$
is a compact abelian group. $\kappa(K^{1,(M)})$ is dense in $\Gamma^+$: the map $u\mapsto\tau u/u$ sends $K_{\mathbb R}^\times\times\prod_{v\mid M}K_v^\times$ onto
$K^1_{\mathbb R}\times\prod K^1_v$ (at $\mathbb R^2$, $\mathbb C^2$, $F_v^2$: $(t,t^{-1})=\tau u/u$ with $u=(1,t)$; at $\mathbb C/\mathbb R$ and at fields: (H90)), then (WA) and
the open subgroup argument as there. The Haar probability measure of $\Gamma_{\rm nc}$ lifts to the Haar measure $\gamma^+$ of
$\Gamma^+$ with covolume 1 for $\kappa(U^1)$; since the covolume of $\kappa(U^1)$ for $\mathrm{Haar}_\infty\times$counting is
$\mathrm{Haar}_\infty(K^1_{\mathbb R}/U^1)\cdot|\Gamma_f|$, we get $\gamma^+=\mathrm{Haar}^1\times$(uniform probability on $\Gamma_f$). [PROVED]

*Step 2 (the fibre as a set of ideals).* Verbatim with $\Phi^\pi_\nu/U^1$ in place of "$w$-to-one": for each pattern $\pi$,
$U^1d\mapsto(i_{\mathfrak p}(d))_{\mathfrak p\nmid M}$ is a bijection from $\Phi_\nu^\pi/U^1$ onto $\{i'\in\mathrm{Box}':[\mathfrak J'(i')]=g_\pi\}$, and [DS-CM] `eq:orth` holds.

*Step 3 (Hecke characters).* For a character $\xi$ of $\Gamma^+$ trivial on $\kappa(U^1)$ and $\psi$ a character of $\mathcal J^{(M)}$ with
$\psi((s))=\xi(\kappa(s))$ on $K^{1,(M)}$, put $\psi'(\mathfrak c)=\psi(\tau\mathfrak c/\mathfrak c)$. For $\alpha\in O_K$ prime to $M$:
$\psi'((\alpha))=\xi_\infty(\tau\alpha/\alpha)\,\xi_f(\tau\alpha/\alpha\bmod M)$; $\alpha\mapsto\xi_\infty(\tau\alpha/\alpha)$ is a continuous character of $K_{\mathbb R}^\times$ (now with
factors $|\alpha_\sigma/\alpha_{\sigma\tau}|^{iy}\mathrm{sgn}^a$ and their complex analogues), and the second factor is a character of $(O_K/M)^\times$.
So $\psi'$ is a Grössencharacter modulo $M$. $\psi'(\tau\mathfrak c)=\overline{\psi'(\mathfrak c)}$ and $N\tau\mathfrak c=N\mathfrak c$, so $\psi'=N^{it}$ forces $t=0$, $\psi'=1$,
$\psi=1$, as there. Then $\mathcal P_\psi$, `eq:Ppsi`, `eq:Ebound` verbatim.

*Step 4 (which characters).* **This is the step that changes.** For $x=(w,c)\in K_{\mathbb R}\times\mathfrak a/M\mathfrak a$ with $\mathbf N(w)_\rho\ne0$ at the
non-Euclidean places put
$$H^\natural(w,c)=\sum_{u\in U^1}H(wu,cu),\qquad h_x(\gamma)=H^\natural(w\gamma_\infty,c\gamma_f)\quad(\gamma\in\Gamma^+).$$
The sum is finite (at most $L_3(\eta_0)$ nonzero terms if $\mathbf N(w)\in\mathfrak B_9^{\eta_0}$), $H^\natural$ is continuous and $U^1$-invariant, so $h_x$
is a continuous function on $\Gamma_{\rm nc}$, and $h_{xu}=h_x$. Let $Z_0$ be the compact set of $(w,c)$ with $\mathbf N(w)\in\mathfrak B_9^{\eta_0}$ and $w$
reduced. $x\mapsto h_x$ is continuous from $Z_0$ to $C(\Gamma_{\rm nc})$ ($H$ is uniformly continuous and the number of terms is
bounded), so $\{h_x:x\in Z_0\}$ is compact in $C(\Gamma_{\rm nc})$. Characters separate points of the compact abelian group
$\Gamma_{\rm nc}$, so trigonometric polynomials are dense (Stone–Weierstrass). Cover the family by finitely many
$\varepsilon/8$-balls with centres $h_{x_j}$ and choose polynomials $q_j$ with $\|q_j-h_{x_j}\|\le\varepsilon/8$. Let $\Xi_0$ be the finite set of
characters occurring in the $q_j$ and $C_H$ the largest coefficient. So: for every $x\in Z_0$ there is
$q=\sum_{\xi\in\Xi_0}c_\xi\xi$ with $\|h_x-q\|_\infty\le\varepsilon/4$, $|c_\xi|\le C_H$, $|c_1-\int_{\Gamma_{\rm nc}}h_x|\le\varepsilon/4$. (This replaces the Fejér
means in $g$ angles; $\Gamma_{\rm nc}$ is a $g$-dimensional torus times a finite group, but no coordinates are needed.)
Every $\xi\in\Xi_0$ is automatically "unit-trivial". Choose $\tilde\xi$ and the finite set
$\Psi=\{\chi\tilde\xi:(\chi,\xi)\ne(1,1)\}$ as there; each element is nontrivial because $\kappa$ has dense image in $\Gamma^+$.
Typical $\nu$, $\mathcal E$, $\eta=|\mathcal G^{(M)}|(\sqrt3/2)^{k_1}$ as there.

*Step 5.* Verbatim: $|\Phi^\pi_\nu/U^1|=\frac{|\mathrm{Box}'|}{|\mathcal G^{(M)}|}(1+\vartheta_\pi\eta)$, and for $1\ne\xi\in\Xi_0$ the average of $\xi(\kappa(s'))$ over
$d_\pi s'\in\Phi^\pi_\nu$ modulo $U^1$ is at most $2\eta$ in absolute value.

*Step 6.* Fix $\nu$ typical with $t=t_R(\nu)\in\mathfrak B_9^{\eta_0}$ and choose $d_\pi\in\Phi_\nu^\pi$ with $d_\pi/R$ reduced (possible: $U^1$ preserves the
pattern). Then $x_\pi=(d_\pi/R,d_\pi\bmod M)\in Z_0$ and, the set of admissible $s'$ being $U^1$-stable,
$$\sum_{d\in\Phi^\pi_\nu}H(d/R,d\bmod M)=\sum_{s'\bmod U^1}h_{x_\pi}(\kappa(s')),\qquad\Big|\frac1{|\Phi_\nu^\pi/U^1|}\sum_{d\in\Phi_\nu^\pi}H-\int_{\Gamma_{\rm nc}}h_{x_\pi}\Big|\le\frac\varepsilon2+2\eta|\Xi_0|C_H .$$
Unfolding, $\int_{\Gamma_{\rm nc}}h_{x_\pi}=\int_{\Gamma^+}H(x_\pi\gamma)d\gamma^+$, which by Step 1 is the integral of $H$ against $\sigma_{\infty,t}$ times the
image in $\mathfrak a/M\mathfrak a$ of the invariant probability measures on the orbits $d_\pi O^1_{K,v}$. Averaging over the patterns as
there gives $\Psi_H(t,\nu)$; note $|\int h_{x_\pi}|\le\Lambda_3(\eta_0)\|H\|_\infty$, so the pattern weights contribute
$4\eta\Lambda_3(\eta_0)\|H\|_\infty$. Choose $k_1$ last.

*Step 7.* The exceptional set: [DS-CM] Step 7 with Lemma 4.1 for the first display; gives
$O(x(\log x)^{-1/2-1/14})$ for each $\psi\in\Psi$. $\blacksquare$

So the answer to question (4): the test functions live on $K_{\mathbb R}\times\mathfrak a/M\mathfrak a$ with compact support; periodisation
over $U^1$ moves them to the compact group $\Gamma_{\rm nc}$, which is the product of the position torus $\mathbb R^k/\Lambda$, the angles
and signs, and the finite adelic part, glued along $U^1$. The limit is the *infinite* Haar measure on the
hyperbola, normalised by the relative regulator. Equidistribution of positions needs only (HP) for the split
primes dividing $\nu$, as in [N11] Lemma $\Theta$.

## 7. Step (5): assembly and order of limits

Suppose the theorem fails for $K,\mathfrak a,\delta,\tau_0$. By §1 there are balanced $R^{(i)}$, $x_i\to\infty$, and $S_i\subseteq M(\mathfrak a,R^{(i)})$ with
$|S_i|\ge\delta\,\mathrm{vol}(\mathsf B_1)W_i$, $W_i=x_i/\mathrm{covol}\,\mathfrak a$, and $D(S_i)<(1-\tau_0)m_K|S_i|/\sqrt{\log|S_i|}$.

*Step 0 (limit object) [TRANSFER of [DS-CM] Step 0].* $\lambda_i=W_i^{-1}\sum_{z\in S_i}\delta_{(z/R^{(i)},z)}$ on $\mathsf B_1\times\hat{\mathfrak a}$; the cell count holds
for cosets of $M\mathfrak a$ in boxes; subsequence $\lambda_i\to\lambda=F\,dm$, $0\le F\le1$, $F=0$ outside $\mathsf B_1\times\hat{\mathfrak a}$, $\int F=\mathrm{vol}(\mathsf B_1)\delta_\infty$,
$\delta_\infty\ge\delta$. $H=F\star\tilde F$, continuous, supported in $\mathsf B_2\times\hat{\mathfrak a}$.

*Step 1 (smoothing) [TRANSFER of [DS-CM] Step 1 and `lem:transfer`].* $\eta_k=2^{-k}$, $M_k=k!$, $B_k$, $F_k$, $H_k=F_k\star\tilde F_k$ (supported
in $\mathsf B_{2+\eta_k}$, level $M_k$), $\mu_{i,k}$ uniform on $\{u\in M_k\mathfrak a:u/R^{(i)}\in[-\eta_k/2,\eta_k/2]^{2g}\}$ (support in $\mathsf B(R/2)$),
$F_{i,k}=1_{S_i}*\mu_{i,k}$; $\sup_d|W_i^{-1}(F_{i,k}*\tilde F_{i,k})(d)-H_k(d/R^{(i)},d)|\to0$. These are statements about a lattice in
$\mathbb R^{2g}$ and a box; no change.

*Step 2 (parameters), in this order.*
1. $F$, hence $H$ and $\delta_\infty$. Put $c'=\tau_0\delta/8$.
2. $c_0>0$ and $\eta_0>0$ with
   $(\mathrm{Leb}\times\nu)(V)\ge c_\infty\mathrm{vol}(\mathsf B_1)(\delta_\infty-c'/4)$, $V:=\{(t,\delta):\Psi_H>3c_0,\ t\in\mathfrak B_4^{2\eta_0}\}$.
   Possible by Proposition N$_{\rm nc}$, because $\{\Psi_H>0\}$ is, up to a null set, the increasing union of these sets.
   **New: $\eta_0$ is chosen here, from $F$ alone, together with $c_0$.**
3. $\varepsilon=\min\big(\frac{c_0}{4\mathrm{vol}(\mathsf B_1)L_3(\eta_0)},\ \frac{c_0c'c_\infty\beta}{8\,\mathrm{covol}\,\mathfrak n_0}\big)$.
4. $Q,\mathsf K,x_0$ from Theorem E$_{\rm nc}(\varepsilon,\eta_0)$.
5. $k$ with (i) $\Lambda_3(\eta_0)\|H_k-H\|_\infty\le c_0$; (ii) $k\ge Q$; (iii) $2\pi\cdot2g\,\mathsf K\eta_k\le\varepsilon/2$. $M=M_k$.
6. $i\to\infty$.
Hypothesis (i) of Lemma Red$_{\rm nc}$: for $\theta=t+\xi\in\mathfrak M_{\mathfrak a}(Q,\mathsf K;R)$ and $u=Mt'$ in the support of $\mu$, $\langle t,u\rangle\in\mathbb Z$ since
$N\mathfrak f_{\mathfrak a}(t)\mid M$, and $|\langle\xi,u\rangle|\le\sum_\sigma n_\sigma|\xi_\sigma||u_\sigma|\le2g\mathsf K\eta_k$; so $1-|\hat\mu(\theta)|^2\le\varepsilon$. Hypothesis (ii) is Theorem E$_{\rm nc}$.

*Step 3 (most norms of the right type are distances).* Let $i$ be large, $R=R^{(i)}$ etc. For $\nu$ with $t(\nu)\in\mathfrak B_4^{\eta_0}$:
- Lemma Red$_{\rm nc}$: $T_\nu\ge\sum_{\Phi_\nu}(F_{i,k}*\tilde F_{i,k})(d)-\varepsilon|S|L_3r_*(\nu)-e_\nu$, and $\varepsilon|S|L_3\le(1+o(1))\frac{c_0}4W\le\frac{c_0}2W$.
- Markov: $e_\nu\le c_0Wr_*(\nu)$ outside a set of at most $\varepsilon|S|\mathfrak A/(c_0W)\le\frac{c'}4c_\infty\mathrm{vol}(\mathsf B_1)\frac{\beta}{\mathrm{covol}\,\mathfrak n_0}\mathfrak A$ norms (item 3
  and $|S|\le(\mathrm{vol}(\mathsf B_1)+o(1))W$).
- Step 1 and (1.1): $\sum_{\Phi_\nu}(F_{i,k}*\tilde F_{i,k})(d)\ge W\sum_{\Phi_\nu\cap\mathsf B(3R)}H_k(d/R,d)-o(W)L_3r_*(\nu)$, and by Proposition NC-F for $H_k$
  with accuracy $c_0/8$: $\ge Wr_*(\nu)(\Psi_{H_k}(t(\nu),\nu)-c_0/4)$ outside a set of $o(\mathfrak A)$ norms.
So if $\nu$ is outside both exceptional sets and $(t(\nu),\nu)\in V_k:=\{\Psi_{H_k}>2c_0\}\cap(\mathfrak B_4^{\eta_0}\times\Omega_M)$, then
$T_\nu\ge\frac{c_0}4Wr_*(\nu)>0$. $V_k\cap\{|t_\rho|>\eta_0\}$ is open (§5.2 (c)) and lies under every point of $V$ by 5(i) and §5.2 (b). By
Lemma T$_{\rm nc}$:
$$D(S_i)\ \ge\ \Big(c_\infty\mathrm{vol}(\mathsf B_1)\big(\delta_\infty-\tfrac{c'}4\big)-\tfrac{c'}4c_\infty\mathrm{vol}(\mathsf B_1)-o(1)\Big)\frac{\beta}{\mathrm{covol}\,\mathfrak n_0}\,\frac{x_i}{\sqrt{\log x_i}} .$$

*The constant.* $|S_i|\sim\mathrm{vol}(\mathsf B_1)\delta_\infty x_i/\mathrm{covol}\,\mathfrak a$, $\log|S_i|\sim\log x_i$, so
$$\liminf\frac{D(S_i)\sqrt{\log|S_i|}}{|S_i|}\ \ge\ \Big(1-\frac{\tau_0}{16}\Big)\,c_\infty\,\beta\,\frac{\mathrm{covol}\,\mathfrak a}{\mathrm{covol}\,\mathfrak n_0}=\Big(1-\frac{\tau_0}{16}\Big)\Big(\frac4\pi\Big)^e\varkappa_{\rm L}^l\varkappa_{\rm C}^s\,2^{-e-s}\sqrt{|d_F|N\mathfrak d}\;\beta\ \ge\Big(1-\frac{\tau_0}{16}\Big)m_K,$$
a contradiction. $\blacksquare$ (For $k=0$ this is [DS-CM] with $c_K=m_K$.)

*What the proof gives:* $\liminf D(S_i)/\mathfrak A_i\ge\frac{\beta}{\mathrm{covol}\,\mathfrak n_0}(\mathrm{Leb}\times\nu)\{\Psi_{F\star\tilde F}>0\}$ for every limit function $F$. For
$F=1_{\mathsf B_1}$ the right side is $\mathrm{vol}(\mathfrak B_4)$, the full count of [N11] Theorem NC-B; so this proof contains NC-B
(Proposition R of [N11] is hidden in NC-F: a typical fibre has an orbit point near every position).

## 8. Step (6): the constant

### 8.1 Proposition D: the diamond  [PROVED-GIVEN [N11] Theorem NC-A for $s=0$; sketch for $s\ge1$]

$s=0$, $S^\diamond=\{z\in\mathfrak a:|\sigma z|\le R_\sigma$ (Euclidean), $|\sigma_\rho z|/R_{\sigma_\rho}+|\sigma_\rho\tau z|/R_{\sigma_\rho\tau}\le1$ (Lorentzian)$\}$. Then
$|S^\diamond|\sim\pi^e2^lx/\mathrm{covol}\,\mathfrak a$ (density $2^{-l}$ in $M(\mathfrak a,R)$), and differences $d$ satisfy $|\sigma d|/R_\sigma+|\sigma\tau d|/R_{\sigma\tau}\le2$, hence
$|\rho N(d)|\le R_\sigma R_{\sigma\tau}$ (AM–GM) at Lorentzian places and $\rho N(d)\le4R_\sigma^2$ at Euclidean ones. By NC-A for the $2^l$ signed
boxes: $D(S^\diamond)\le(1+o(1))2^l\beta4^ex/(\mathrm{covol}\,\mathfrak n_0\sqrt{\log x})$, so
$D(S^\diamond)\sqrt{\log|S^\diamond|}/|S^\diamond|\le(1+o(1))\beta(\frac4\pi)^e\frac{\mathrm{covol}\,\mathfrak a}{\mathrm{covol}\,\mathfrak n_0}=(1+o(1))\,2^lm_K$. $\square$
(By the "what the proof gives" remark the limit exists and equals $2^lm_K$, given NC-EQ.) So

$$m_K\ \le\ \kappa^{\rm sub}_K\ \le\ 2^l6^s\,m_K\ <\ 4^l16^s\,m_K\quad(k\ge1),\qquad\kappa_K^{\rm sub}:=\inf_\delta\liminf\min_{S}D(S)\sqrt{\log|S|}/|S| .$$
The exact value is $\beta\frac{\mathrm{covol}\,\mathfrak a}{\mathrm{covol}\,\mathfrak n_0}\inf_F(\mathrm{Leb}\times\nu)\{\Psi_{F\star\tilde F}>0\}/\int F$, a measure-theoretic extremal problem on
$K_{\mathbb R}\times\hat{\mathfrak a}$ [PROVED-GIVEN NC-EQ, lower bound; the matching upper bound by regular sets is a sketch]. For CM fields the
infimum is attained by polydiscs times ideal cosets; for a Lorentzian place the extremal window is unknown (§5.1).
**In the CM case "full model set" and "extremal subset" coincide because discs are Brunn–Minkowski extremal;
boxes are not extremal for the hyperbolic norm.** This is the precise sense in which $c_K$ relates to model sets
and $m_K\dots2^l6^sm_K$ relates to non-CM boxes.

### 8.2 Numerics  [COMPUTED, `subsets.py`; exact $D(S)$ by a 4-dimensional FFT]

$K=\mathbb Q(u)$, $u^4-u^3-u^2-u+1=0$, $d_K=-507$, $e=l=1$, $m_K=1.378$, $2m_K=2.756$, $4m_K=5.512$. $\kappa(S)=D(S)\sqrt{\log|S|}/|S|$.

| $S\subseteq M$ (window disc $\times$ square of radius $R$) | density | $\kappa$, $R=6$ | $R=9$ | $R=13$ ($n=31877$) | ratio to full, $R=13$ | predicted limit |
|---|---|---|---|---|---|---|
| full box | 1 | 3.889 | 4.070 | 4.214 | 1 | $4m_K=5.512$ |
| half box $x\ge0$ | 0.5 | 4.129 | 4.384 | 4.566 | 1.084 | 5.512 (a rectangle) |
| quarter box $x,y\ge0$ | 0.25 | 3.567 | 3.933 | 4.156 | 0.986 | 5.512 |
| **Lorentzian diamond** $\lvert x\rvert+\lvert y\rvert\le R$ | 0.5 | 2.489 | 2.605 | **2.629** | **0.624** | $2m_K=2.756$ |
| Lorentzian disc $x^2+y^2\le R^2$ | 0.785 | 2.993 | 3.185 | 3.264 | 0.775 | $\frac8\pi m_K=3.509$ |
| hyperbolic cross $\lvert xy\rvert\le R^2/4$ | 0.595 | 2.707 | 2.925 | 3.038 | 0.721 | (not computed) |
| star $\sqrt{\lvert x\rvert}+\sqrt{\lvert y\rvert}\le\sqrt R$ | 0.167 | 3.022 | 3.926 | 4.803 | 1.140 | |
| Euclidean half disc | 0.5 | 5.375 | 5.908 | 6.250 | 1.483 | (not computed) |
| random, density $\frac12$ | 0.5 | 7.118 | 7.728 | 8.118 | 1.927 | $2\times$ full |
| random, density $\frac14$ | 0.25 | 11.96 | 14.39 | 15.12 | 3.588 | $4\times$ full |
| $a$ even (index 2, not an ideal; 2 is inert in $K$) | 0.5 | 6.216 | 6.752 | 7.131 | 1.692 | $>$ full (NK) |
| $a+b+c+d$ even | 0.5 | 6.358 | 6.881 | 7.256 | 1.722 | |
| $2O_K$ (ideal) | 0.063 | 2.875 | 3.451 | 3.789 | 0.899 | 5.512 (a small box) |
| $\{0,1\}+2O_K$ | 0.125 | 5.001 | 6.118 | 6.692 | 1.588 | |
| diamond, $a$ even | 0.25 | 4.221 | 4.640 | 4.732 | 1.123 | |

Reading: (1) every set is far above $m_K=1.378$; the smallest value is the diamond, $2.63$, within 5% of $2m_K$ and
below it as expected at this size (Delange rate). (2) The diamond has $0.62$ of the full box's $\kappa$; the limit ratio
is $\frac12$, and the full box is itself at $0.76$ of its limit because of unrealised orbits ([N11] §7), so the observed
ratio $0.5/0.8$ is as predicted. (3) Rectangles, random and periodic sets behave as in the CM case (ratios 1, $1/\delta$,
NK factors). (4) The non-convex shapes tried (cross, star) do not beat the diamond. Where the prediction column says "not computed" or is
empty I did not work out the limit.
The numerics test Proposition D and the orders of magnitude; they cannot test the lower bound $m_K$ (no set near it
is known) and say nothing about $n\to\infty$.

### 8.3 Thresholds

MS$^*(K_0,\kappa)$ (`paper/quadratic-rigidity.tex`, `def:MSstar`; there the density is measured against $\prod_\sigma R_\sigma/N\mathfrak a$, a constant multiple of
$\mathrm{vol}\,\mathsf B/\mathrm{covol}\,\mathfrak a$) follows from Theorem MS$_{\rm nc}$ for every $\kappa<m_{K_0}$. With the campaign's bounds for $m_K$
(`N-phase8-non-cm.md`, [N9] Theorem N9.2, audited in R-phase10):

| non-CM $K_0$ | lower bound for $m_{K_0}$ | vs $0.783$ | vs $0.9730$ |
|---|---|---|---|
| quartic | 1.378 (certified minimum, $d_K=-507$) | yes | yes |
| sextic | 1.1549 ($d_K=-22707$) | yes | yes |
| any degree, $l\ge1$, $e\ge3s+3$ | 0.983 (Theorem N9.2) | yes | yes (margin 1%) |
| degree $\ge8$, other signatures | none (NC-C open) | open | open |

So, given Theorem MS$_{\rm nc}$, the hypothesis MS$^*(\kappa_0)$ of the Conditional Main Theorem holds with $\kappa_0=0.97$
for every field except possibly non-CM fields of degree $\ge8$ outside the range of N9.2; for those the proof gives
MS$^*(K_0,\kappa)$ for $\kappa<m_{K_0}$ and the missing piece is only the numerical inequality $m_{K_0}>0.783$. Any improvement of
$\varkappa_{\rm L}$ above $\frac12$ multiplies the bound by $(2\varkappa_{\rm L})^l$: if $\varkappa_{\rm L}=1$ (diamond extremal for two sets), N9.2 would hold with
$0.983\cdot2^l$ and the 1% margin would disappear as an issue.

## 9. What is proved, what is not

1. **Complete proofs written here:** §2.1 reduced representatives (2.1), (2.2); §2.2 identity and Lemma Red$_{\rm nc}$; §4
   Steps 1 to 3 and 5, Lemma 4.1; §5.1; Theorem NK$_\infty^{\rm nc}$; §6.2 Steps 1, 4, 6; §7 Steps 2, 3; Proposition D ($s=0$).
2. **TRANSFER (I compared the [DS-CM] proof line by line with the substitutions, did not retype):** fibre algebra
   modulo $U^1$; the block sieve; Lemma R$_{\rm nc}$ items 2 to 6; [DS-CM] `lem:X` (Step 4 of §4); Proposition N steps; NC-F
   Steps 2, 3, 5, 7; §7 Steps 0, 1. Risk: [DS-CM] is one hour old and unaudited; an error there is inherited.
3. **Input, not proved anywhere:** NC-EQ (§6.1). For $M=1$, $s=0$ it is [N11] Theorem NC-A (unreviewed). If one wants a
   statement free of it: Theorem MS$_{\rm nc}$ is *exactly* equivalent, by the proof, to its special case where $D(S)$ is
   replaced by the number of norms whose type lies in the open set $V_k$; nothing else uses the count of norms.
4. **Weakest steps, in order:** (a) NC-EQ with local conditions and complex places (unwritten; 0.95 true).
   (b) §4 Step 3, the claim that after the expansion every inner sum is over a centred box with radii in a fixed
   ratio range; correct as far as I can see, and it is the only place where the $U^1$-window meets the sieve.
   (c) NC-F Step 4: compactness of $\{h_x\}$ needs $H$ supported in $\mathsf B_3$ and $t\in\mathfrak B_9^{\eta_0}$; the constants $\Xi_0,C_H$ depend on
   $\eta_0$, which is why $\eta_0$ must be fixed before $\varepsilon$ and $k$. (d) §7 item 2: choice of $(c_0,\eta_0)$ from $F$ only.
   (e) Lemma Red$_{\rm nc}$ needs the support of $\mu$ in $\mathsf B(R/2)$, so that the truncation at $3R$ loses nothing.
5. **Not done:** rate or effectivity; windows other than boxes; the sharp constants $\varkappa_{\rm L},\varkappa_{\rm C}$; NC-C in degree $\ge8$;
   the upper-bound half of the extremal problem in §8.1; $s\ge1$ numerics.
My probabilities: Theorem MS$_{\rm nc}$ true with $m_K$: 0.9; the proof as organised here complete given NC-EQ and
[DS-CM]: 0.7; Proposition D: 0.97.

**Corrections to earlier notes.** [N9] §3.3 said "the sharp constant for subsets of non-CM boxes is not $m_K$ and
no equality case is claimed": confirmed and made precise (it lies in $[m_K,2^l6^sm_K]$, and it is not the full-box
constant). [N11] §6 "E$_{\rm nc}$: the only real work is Lemma R with interval factors": confirmed, plus the reduced
representatives. JOURNAL phase 11 "MS$_{\rm nc}$ for arbitrary dense subsets remains open": now a theorem given NC-EQ.
