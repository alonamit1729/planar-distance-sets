# Reviewer, phase 7: audit of E-phase6 (Theorems LG$_{\rm CM}$, P$_{\rm CM}$, S$_{\rm CM}$, NK$_\infty^{\rm gen}$, Prop. 5.1, Lemma E)

Written 19 Dec 2026. Scripts and logs: `../code/R/p7c/` (list in §6; every number below is printed by one of them).
My code is independent of `../code/E/` (written before E's scripts were opened; E's scripts were then rerun
unchanged, §4). "E" = `E-phase6-cm-periodic.md`, "C4" = `C-phase4-cK-theorem.md`, "D5" = `D-phase5-norm-kneser.md`,
"R6" = `R-phase6-norm-kneser-audit.md`.

## 0. Verdicts

| statement (E-phase6) | verdict |
|---|---|
| LG$_{\rm CM}$ (a): $R(\delta)\subset\prod_vR_v(\delta)$; equality for $\mathfrak m$-typical $\delta$ | CORRECT. Proof checked line by line (§2.1); 0 counterexamples in 22 runs to the sharper criterion "box image $=\mathcal G_{\mathfrak m}$ $\Rightarrow$ equality", with $\mathcal G_{\mathfrak m}$ computed in PARI, including non-principal $\mathfrak a$ (§1.2) |
| LG$_{\rm CM}$ (b): exceptional set $O(x(\log x)^{-1/2-\kappa/2})$ | CORRECT given C4 Lemmas 3.5, 3.8 (audited in R5) and (H) for ray class characters of $K$ |
| LG$_{\rm CM}$ (c), incl. §2.3 (Lemmas 2.1, 2.2, Prop. 2.3, tails, uniformity) | CORRECT. The list of main terms and the final sum are right; one sentence to add (§2.3 below, cosmetic) |
| LG$_{\rm CM}$ (d), both forms ($B(X)$ and $\lambda^2E$) | CORRECT |
| Measure: $\nu_v$ = normalised Haar on $N(\mathfrak a_v)$ | CORRECT; it is the measure of the theorem, of the corrected logs, and of the journal's tables (§4) |
| Cor. 2.4, inequality $\mu_{\mathfrak m}(A-A)\ge|A|/|Q_{\mathfrak m}|$ | CORRECT (D5 NK, audited in R6, after the scaling by $\alpha_v$) |
| **Cor. 2.4, equality case; P$_{\rm CM}$ (c)** ("ratio 1 iff $A$ is a coset of $\mathfrak b/\mathfrak m\mathfrak a$, $\mathfrak b$ an ideal") | **WRONG as stated** ("only if" fails): $K=\mathbb Q(\sqrt{-2})$, $\mathfrak m=2$, $A=\{0,1\}$: $\mu=\frac12=\kappa$, $A$ not an $O_K$-module coset. This is R6's counterexample; E repeats the statement with the tag [PROOF-DRAFT] and does not mention it. "If" is correct. Re-confirmed here (`quad_sqrt2.log`) |
| P$_{\rm CM}$ (a): polydisc of any shape, residue set $A$ | CORRECT given LG$_{\rm CM}$ |
| P$_{\rm CM}$ (b): class-dependent torus-invariant windows, all coordinates dilated | CORRECT given LG$_{\rm CM}$, with the hypotheses as E states them (inner approximation and Jordan measurability are assumed explicitly: R6's objection to D5 is met) |
| P$_{\rm CM}$, scope | see §3: (b) dilates **all** coordinates by $t$; a cut-and-project set with a **fixed** internal window that is not a polydisc is covered neither by (a) nor, as written, by (b) (GAP in scope, not in a proof) |
| S$_{\rm CM}$ and the formula for $\theta_K(\delta)$ | CORRECT (all constants rederived, §2.5); fixed $\delta$ only, as stated |
| Prop. 5.1 (i)–(iii) | CORRECT |
| (O1) exponents $\log2$ and $0.153$ | CORRECT (rederived); (O2)–(O4): NOT-CHECKED beyond plausibility (E's own tags: observations / heuristic) |
| Lemma E | CORRECT (both bounds, sharpness example) |
| NK$_\infty^{\rm gen}$, constants $4/\pi$, $\frac12$, $1/\pi$ | CORRECT (two-set lemmas and the layer-cake induction rechecked, §2.6) |
| §6 text on non-CM fields (LG extends, P does not) | NOT-CHECKED (E's tags: PROOF-DRAFT / HEURISTIC / open) |
| §4 numerics | reproduced: 6 of E's logs rerun, identical (§4); counts "399" and "77 (+27)" and the minima 0.999 confirmed from the logs |
| "No instance below 1" (§4.1) | true for E's instances, **but an artefact of $\mathfrak a=O$**: with a non-principal ambient ideal the ratio to the disc *of the same lattice* is 0.83 at $10^7$ (§1.3). Not an error of a theorem; the reference must be the disc of $O$ (or $c_K$), never the ambient lattice |
| MS4 | no overclaim in E, with two qualifications to carry along (§3) |

## 1. Part 1: by hand and by my own code, before the proofs

### 1.1 By hand

*Where principality enters.* If $N(w)=\delta$, all solutions are $z=ws$, $s\in K^1$. Locally every class of
$\prod_vR_v(\delta)$ is reached by some $s_v\in K_v^1$; globally one needs $s\in K^1$ close to the $s_v$ at $v\mid\mathfrak m$
*and* with $(ws)\mathfrak a^{-1}$ integral away from $\mathfrak m$. $s=\bar u/u$ (Hilbert 90) and weak approximation for $u$
give the first; the ideal $(s)$ is then determined up to the ideals $(t)$, $t\in K^1$, $t\equiv1$ mod $\mathfrak m$, and
integrality is a condition on the class of $(s)$ in (norm-one ideals prime to $\mathfrak m$)/(those $(t)$): this is E's
$\mathcal G_{\mathfrak m}$. For an imaginary quadratic field the map $\mathcal G_{\mathfrak m}\to\mathrm{Cl}_{\mathfrak m}(K)$ is injective
(an ideal $(x)$ of norm 1 with $x\equiv1$ has $N(x)=1$), so $\mathcal G_m=(1-\sigma)\mathrm{Cl}_m(K)$, computable.
So: the class group of $K$ enters only through the classes $[\bar{\mathfrak P}/\mathfrak P]$; ideal classes fixed by conjugation
(genus classes) drop out; and the ideal class of $\mathfrak a$ only shifts the box.

*Predictions.* $\mathbb Q(\sqrt{-5})$: $\mathcal G_{(1)}=1$ (one class per genus), $\mathcal G_3=1$ (so equality for **every** norm,
$\mathfrak a$ principal or not), $|\mathcal G_2|=2$: e.g. $29=3^2+5\cdot2^2$ only, so $R(29)=\{1\}$ while
$R_2(29)=\{1,\sqrt{-5}\}$ (both classes have norms $\equiv1,5$ mod 8): primes are not typical. $\mathbb Q(\sqrt{-23})$:
$\mathcal G_{(1)}=\mathbb Z/3$, so even for $m=1$ a positive (slowly vanishing) share of the local norms is not a norm
from $\mathfrak a$. $\mathbb Q(\zeta_{12})$: $K/F$ is unramified at all finite primes ($d_K=d_F^2$), 2 and 3 are inert in $K/F$,
5 and 13 split, 11 inert; $h=1$. Densities by hand for $m=(2)=\mathfrak p_2^2$, $A=\{0,1\}$:
$\nu(N(2O_v))=\frac1{16}$, $N(1+2O_w)=1+2O_{F,v}$, Haar $\frac14$, $\nu=\frac14/\frac23=\frac38$: $\mu=\frac7{16}=0.4375$;
$\{0,1,\zeta\}$: $\frac1{16}+\frac34=0.8125$; $O_F+2O$: $\frac1{16}+\frac38+\frac3{16}=0.625$; $m=3$, $\{0,1\}$:
$\frac1{81}+\frac19/\frac34=0.1605$. All four agree with E's corrected table and with my code.

### 1.2 Quadratic fields, all ideal classes (`quad.py`; `quad_m20.log`, `quad_m23.log`, `quad_nonprincipal_1e7.log`)

Form $f=N(z)/N\mathfrak a$ in a basis of $\mathfrak a$: $(1,0,5)$, $(2,2,3)$ (disc $-20$; the second is $\mathfrak a=\mathfrak p_2$,
non-principal) and $(1,1,6)$, $(2,1,3)$ (disc $-23$; the second non-principal). $R(n)$ exact; $R_p(n)$ by lifting to
$2^{12},3^7,5^5,7^4$ with a Hensel certificate (gradient valuation $g$, $2g+1\le L$; residues with an uncertified
solution are set aside: 0.01–0.3% of the norms). $\mathcal G_m$ in PARI as the subgroup of $\mathrm{Cl}_m(K)$ generated by
$[\bar{\mathfrak P}/\mathfrak P]=[(p)]-2[\mathfrak P]$.

- **(a), inclusion: 0 violations** in all 28 runs ($m=2,\dots,7$; $X=10^6$, and $10^7$ for the non-principal ideals).
- **(a), converse: 0 counterexamples to "box image $=\mathcal G_m\Rightarrow R(n)=\prod R_p(n)$"** in 22 runs ($X=10^6$),
  and 0 to "$m$-typical $\Rightarrow$ equality" (typical $n$ exist below $10^6$ only for $|\mathcal G_m|\le2$: 515, 331, 13, 3
  of them). $|\mathcal G_m|$: disc $-20$: $2,1,2,5,2,3$ for $m=2,\dots,7$; disc $-23$: $3,3,3,9,3$ for $m=2,\dots,6$.
  As predicted $m=3$, disc $-20$: equality for all 153529 (resp. 153505) norms, both classes.
  The box criterion is sufficient, not necessary (up to 35% of the norms are complete without it), as the proof says
  (it fixes one local solution $x_v$).
- Equality share, $X=10^6$, principal form: $-20$: .788, 1, .730, .355, .756, .409 ($m=2..7$): E's table has
  .784, 1, .725, .324, .752, .414 (E sets aside more norms; same picture).
- **(c)**: on the Hasse set $\mathfrak n_0\cap N(K^\times)$ (disc $-23$: all ideal norms) the share of $n$ prime to 2
  is .4813, .4852, .4877 at $10^5,10^6,10^7$ ($d_0=.5$), prime to 3: .6463, .6506, .6534 ($d_0=.6667$); on $N(O)$:
  .366, .375, .382 and on $N(\mathfrak p_2)$: .438, .445, .450 (`fin_nonprincipal.log`). So the product measure is
  right on the Hasse set and the element norms approach it monotonically but very slowly: this is the exceptional
  set of C4 Theorem A, as E says (§4.1(ii)). Unit parts: exactly equidistributed in the allowed classes in all runs.
- **(d)**: $\mu$ (my computation: uniform weight on the residue classes mod $p^L$ that contain local norms) agrees with
  "pred" to 0.01 when $\mathcal G$ is small and $h=2$; NK holds in all 140 (set, run) instances.

### 1.3 A finite-size remark E's numerics do not show (`fin_nonprincipal.log`)

Disc $-23$, $\mathfrak a=\mathfrak p_2$ (non-principal), $m=2$, $A=\{0,e_1\}$ = the sub-ideal $\mathfrak a\bar{\mathfrak p}_2=2O$ (principal),
$\mu=\kappa=\frac12$. Then "act" $=0.4225<\kappa$ at $10^7$: $D(S)/D(\text{disc of }\mathfrak a\text{ with }|S|\text{ points})=
\#N(O)(X/2)/\#N(\mathfrak p_2)(X/2)=0.815,0.821,0.826$ at $10^5,10^6,10^7$, because $x^2+xy+6y^2$ represents 17% fewer
numbers than $2x^2+xy+3y^2$ in this range. The limit is 1 (Theorem P$_{\rm CM}$) and nothing is wrong with the
theorem, but E's sentences "fin $\ge0.999$ in all 399 instances" and "No instance below 1" hold only because all of
E's runs take $\mathfrak a=O$ and compare with the disc of $O$. For $h>1$ the finite-size comparison
"periodic subset $\ge$ disc of the same ambient lattice" is false by 17% at $10^7$; the comparison with the disc of
$O$ (the lattice with the fewest norms) is the one that survives. For MS4 the comparison is with $0.78\,n/\sqrt{\log n}$,
far below, so this is a caveat on how to phrase finite-size evidence, nothing more.

### 1.4 $\mathbb Q(\zeta_{12})$ (`z12.py`, `z12.log`)

All $z\in\mathbb Z[\zeta_{12}]$ in the polydiscs $24\times24$ (1092073 points, 32102 relative norms) and $70\times8$
(a genuine model-set shape; 1031557 points, 30399 norms); exact integer norms $A+B\sqrt3$; local tables mod
$2^5,3^3,5^2$ (all $p^{4L}$ residues).
- (a): **0 inclusion violations**; equality for **100%** of the norms for $m=(2),(3)$ ($\mathcal G$ trivial) and 63.5% for
  $m=(5)$ (split in $K/F$), in both shapes.
- (d): $m=2$: act $=.4388,.8047,.6342$ against $\mu=.4375,.8125,.6250$; $m=3$: $.1622,.3080,.5082$ against
  $.1605,.3086,.5062$; the two shapes agree to 0.001 (uniformity in the shape). $m=5$: pred $=.0425,.0824,.4799$
  against $\mu=.0416,.0816,.4816$, act lower (.028, .054, .306) as (b) allows.
- Measure: for the inert primes the push-forward of Haar under $N$ equals normalised Haar on $N(O_v)$ (TV 0.0005
  at the level of the table); for the split prime 5 it does **not** (TV 0.038, and it gives $\mu(\{0\})=.0047$ instead
  of $.0016$): the measure of the theorem is normalised Haar on local norms, and that is what E's script uses
  (push-forward for nonsplit $p$, uniform for split $p$).

## 2. Part 2: the proofs

### 2.1 LG$_{\rm CM}$ (a)

Checked: $t_v=x_v/w\in K_v^1$; Hilbert 90 in both the field and the split case; the set of $u$ is open and non-empty,
weak approximation applies; $z=ws\in x_v(1+\mathfrak mO_{K,v})\subset x_v+\mathfrak m\mathfrak a_v$ because $x_v\in\mathfrak a_v$;
outside $V$: $(s)=\prod(\bar{\mathfrak P}/\mathfrak P)^{e_{\mathfrak p}}$ with $e_{\mathfrak p}=v_{\bar{\mathfrak P}}(u)-v_{\mathfrak P}(u)$, trivial at
inert and ramified primes; integrality $\iff-\beta\le e\le\alpha$ (signs right; $\alpha,\beta$ may be negative
individually, the interval is non-empty because $\alpha+\beta\ge0$); the other admissible $u$ are $u^0y$ and
$\mathfrak j(u^0y)=\mathfrak j(u^0)\mathfrak j(y)$. Pigeonhole: for each $h\ne1$ at least $|\mathcal G|$ primes with the same
$\gamma'\in\{h,h^{-1}\}$, so the subset sums contain $\langle\gamma'\rangle\ni h$; the image of the box is a translate of
a set containing every element: all of $\mathcal G_{\mathfrak m}$. Finiteness of $\mathcal G_{\mathfrak m}$ and surjectivity of
$\phi_{\mathfrak m}$: right. Every $\gamma$ is $\gamma_{\mathfrak p}$ for a positive density of split $\mathfrak p$ (Chebotarev in the ray
class field, degree-one primes), so typical $\delta$ exist. No gap.

### 2.2 LG$_{\rm CM}$ (b)

$\kappa_\gamma=|\{\gamma^{\pm1}\}|/(2|\mathcal G_{\mathfrak m}|)$: right (each $\mathfrak p\in\mathcal Q_\gamma$ carries two primes of $K$ in the
union of $|\{\gamma^{\pm1}\}||\ker\phi_{\mathfrak m}|$ ray classes). C4 Lemma 3.8 goes through with ray class
$L$-functions of $K$ (non-negative coefficients; Delange as stated). The count is an upper bound for a set of
*ideals*, transferred to elements in a box by C4 Lemma 3.5, uniformly. Fine. (The true rate is
$(\log x)^{-\kappa_\gamma}(\log\log x)^{2|\mathcal G|-1}$; the stated one is weaker and correct.)

### 2.3 LG$_{\rm CM}$ (c): the step E flagged

- Lemma 2.1: right in the three cases (inert: $q^{-e}(1-q^{-1})(1+q^{-1})$; ramified: half of the unit classes,
  factor 2), wild ramification included.
- Lemma 2.2: right. The proof of "not $N^{it}$" needs totally positive $a\equiv1$ modulo the conductors with dense
  directions, and totally positive $a$ prime to $V'$ covering $\prod O_v^\times/(1+\mathfrak p^{f})$: both hold (weak
  approximation with signs).
- Prop. 2.3. Detector: right (the extension $\rho_v(\varpi_v)=1$ makes $\rho(\delta)$ = $\rho$(unit part)). Poles: $L_1$
  has finite part $\rho\eta_T$ on the units at $V\cup T$, so a pole forces $T\subset V$ and $\rho=\rho_T$; $L_2$ has finite
  part $\rho\eta_{\mathrm{Ram}\setminus T}$, so a pole forces $\mathrm{Ram}\setminus T\subset V$ and
  $\rho=\rho_{\mathrm{Ram}\setminus T}$. Hence main terms exactly for $\rho=\rho_{T'}$, $T'\subset\mathrm{Ram}\cap V$,
  $T\in\{T',\mathrm{Ram}\setminus T'\}$ (two different $T$ when $r\ge1$): as E says. E then evaluates these two sums
  **directly** ($\rho_{T'}\eta_{T'}$ is the constant $\kappa(e,T')$ on the $\delta$ of the sum; $\eta_{\mathrm{Ram}\setminus T'}=\eta_{T'}$
  there by (3.3)), which is the right thing to do: going through the characters $\psi$ instead would need the remark
  that $\xi_{\rho_{T'}\eta_{T'}}$ restricted to ideals prime to $V$ is a *nontrivial* narrow class character in general, so
  the pole sits at $\psi=\bar\xi$, not at $\psi=1$. The direct evaluation avoids this; I recommend one sentence saying so.
  $Y_e/Y\to d_e$: Euler factors at $V$ removed from $\mathcal D_1$, times $q_v^{-e_v}\epsilon_v$: right, including $r=0$ (the
  second main term $\psi=\chi$ has $\chi(\mathfrak p_v)^{e_v}=1$ on the support). Sum:
  $2^{-r}|G'|^{-1}\sum_{T'}\eta_{T'}(c)\,2\kappa\,d_eY=d_e|G'|^{-1}\prod_{v\in\mathrm{Ram}\cap V}(1+\eta_v(\delta))A'$: right.
- "C4 Lemma 3.3(b) applies verbatim with the Euler factors at $V$ removed": yes. The imprimitive $L$-functions differ
  by finitely many factors, non-zero on $\mathrm{Re}\,s\ge1$; the complex coefficients are handled by C4's device
  $1+\mathrm{Re}\,\upsilon\ge0$, $1+\mathrm{Im}\,\upsilon\ge0$ applied to the ideals with $v(\mathfrak n)=e_v$ (whose main series is
  $\prod q_v^{-e_vs}\epsilon_v\mathcal D_1^{(V)}$, still of the form $(s-1)^{-1/2}g$). The Euler factors at ramified primes
  outside $V$ in $\mathcal D^{(V)}_\upsilon$ use the arbitrary extension of $\xi$; they are in $\mathcal H$, harmless.
- Tails: $\mathfrak p_v^L\mid\mathfrak n\in S\Rightarrow\mathfrak n=\mathfrak p_v^{2\lfloor L/2\rfloor}\mathfrak n'$, $\mathfrak n'\in S$: right for all three
  types; the bound and the use of C4 Lemma 3.5 are right. Approximation of $\Omega$ by cells, and uniformity in the
  shape (units with $\varepsilon^2\equiv1$ mod $\mathfrak p_v^{k'_v}$, for a fixed finite union of cells): right.
- (d): $\partial\Omega_B\subset\{\delta_v=0$ for some $v\}$: right ($N$ is open at $x$ with $N(x)\ne0$; the trace form is
  nondegenerate).

### 2.4 P$_{\rm CM}$

(a) Upper bound: $N(S_R-S_R)\subset\{\delta\in B(4R^2):R(\delta)\cap(A-A)\ne\emptyset\}$; here the CM property is used
(every $z$ with $N(z)=\delta$ has $|\sigma_jz|^2=\sigma_j\delta$). Lower bound: $u\in(a'+\mathfrak m\mathfrak a)\cap(-\frac d2+\tau W_R)$
exists since $\tau R_j\ge c_0$; $|\sigma_ju|,|\sigma_j(u+d)|\le R_j$: right. Balancing by units $\equiv1$ mod $\mathfrak mO_K$:
right (they act by real similarities of the physical plane). Constant:
$\beta_K4^g\sqrt{|d_K|}/((2\pi)^g\sqrt{d_F})=c_K$ as in C4. So (a) covers genuine model sets (physical radius $\to\infty$,
internal radii fixed) **with polydisc windows centred at 0**.
(b) Upper and lower bounds and the partition into pieces $E_i$: right, under the stated hypotheses. The inequality
$\Theta\ge(4/\pi)^g\sum\mathrm{vol}(W_a)/|Q|$: the layer-cake step is
$\int\nu_1(N_1(A_\tau-A_\tau))\,d\tau\ge c_1\int|A_\tau|\,d\tau$ with the two-set min lemma at the new factor; rechecked.
(c): WRONG as stated, see §0. What survives: "if $A$ is an ideal coset the ratio tends to 1"; and "only if" for
the fields where R6 left NK= as a draft ($\mathbb Z[i]$, $\mathbb Z[\omega]$, ...), unproved.

### 2.5 S$_{\rm CM}$

Rederived: $J>1$ (because $c_1\le(2\pi)^g/\sqrt{|d_K|}<2\cdot4^g$); pigeonhole in $\mathfrak a\cap W_{2R}$;
$N_{K/\mathbb Q}\beta\le(2J)^{2g}=2\cdot16^g/(c_1\delta)=G$; $\mathfrak m_\nu$ is the part of $(m)\mathfrak n_0^{-1}$ prime to the primes of
norm $\le G$, so $m\mapsto(\nu)$ and at most $u_F$ values of $\nu$ in the dyadic box; count by LG$_{\rm CM}$(c) with
$\nu_{\mathfrak m}(\{e=0\})=V_K(G)$ (Lemma 2.1 summed over the unit classes); $x=c_1\delta\prod R_j^2/(2\cdot4^g)$;
final constant $c_1V_K/(u_F2^{g+1}16^g)\cdot c_K$: agrees. $\theta_K(\delta)\asymp(\log(1/\delta))^{-1/2}$ by Mertens for $F$ and
$\chi$. The modulus depends on $\delta$, so the $o(1)$ is for fixed $\delta$: stated. $\theta_K<0.002$ for $g=2$: right
($c_1\le(2\pi)^2/\sqrt{125}=3.53$).

### 2.6 Prop. 5.1, Lemma E, NK$_\infty^{\rm gen}$

Prop. 5.1: (i) $\rho_S\le|S|\mathbf 1_\Delta$; (ii) ideals of norm $n$ with prescribed $\mathcal P$-part: at most
$\prod_{p\notin\mathcal P}(v_p+1)$, each with $\le w_K$ generators; (iii) $h=1$. Right.
Lemma E: $\langle f,\mathcal Kf\rangle=V\sum_T(-1)^{|T|}\prod_{j\in T}(q_j-1)^{-1}\|f^{=T}\|^2$; odd $T$ give $\ge-(y-1)^{-1}$,
even nonempty $T$ give $\le(y-1)^{-2}$ (needs $y\ge2$); $\|f\|_2^2\le\|f\|_\infty\mathbb Ef$. Right. The remark
"$\delta_{\mathfrak d}\ge(1-o(1))\delta$" needs the ideal lattice $\mathfrak d$ to have covering radius $\ll N\mathfrak d^{1/2g}$: true.
NK$_\infty^{\rm gen}$: Lorentzian lemma: an interval of length $(1-\epsilon)|A|$ cannot contain $A$; measure
$\ge(1-\epsilon)^2\frac{|A|}2\frac{|W'|}{|B|}\ge(1-\epsilon)^2\frac{|W'|}2$ when $|A|\ge|B|$, and symmetrically: $\ge\frac12\min$. Complex:
$|z-z^{**}|^2\ge(1-\epsilon)|A|/\pi$, scaling by $|z-z^{**}|^2$ in $\mathbb C$: $\ge\frac1\pi\min$. Induction: every factor has the two-set
min lemma (Euclidean: D5 L$_\infty$; nonarchimedean: D5 Lemma L), which is all the layer cake needs. Right.

## 3. Part 3: what P$_{\rm CM}$ gives for MS4

MS4 (C3 §4.1): for every *conjugation-stable* $K$ of degree $\ge4$ there is $\eta_K>0.783$ with
$D(S)\ge\eta_K|S|/\sqrt{\log|S|}$ for **every** $S\subset M(\mathfrak a,R)$ of density $\ge\delta$, once $|M|\ge n_0(K,\mathfrak a,\delta)$.

P$_{\rm CM}$ proves exactly: for $K$ **CM**, $\mathfrak a$, a **fixed** modulus $\mathfrak m$ and a residue set $A$,
$S=\{z\in M(\mathfrak a,R):z\bmod\mathfrak m\mathfrak a\in A\}$ has $D(S)\ge(1-o(1))c_K|S|/\sqrt{\log|S|}$, $c_K\ge1.089$ ($g=2$),
$1.066$ ($g=3$), $1.19$ ($g\ge4$), with a threshold $n_0(K,\mathfrak a,\mathfrak m)$. It does **not** give:
1. arbitrary subsets of positive density (only S$_{\rm CM}$ applies: constant $<0.002\,c_K$, useless for MS4);
2. a threshold depending on the density alone: periodic sets of density $\ge\delta$ have unboundedly many moduli, and
   the $o(1)$ is not uniform in $\mathfrak m$ (it contains $(\log)^{-1/(4|\mathcal G_{\mathfrak m}|)}$ and unspecified Delange rates).
   So even "MS4 for all periodic sets of density $\ge\delta$" is **not** proved;
3. non-CM conjugation-stable fields (MS4 quantifies over them; E §6 says they are open);
4. windows other than polydiscs centred at the origin with the internal radii fixed ((b) needs all coordinates
   dilated; for a fixed non-polydisc internal window one would need (b) uniformly over a compact family of windows,
   not written).

E's wording ("MS4 holds for periodic sets with the full constant ... The threshold $n_0$ depends on the modulus, not
only on the density"; "MS4 is proved for periodic sets only"; table row "Conjecture U ... not proved") is consistent
with this: **no overclaim**. Two things to carry along whenever it is quoted: "CM", and "modulus fixed". E quotes
only the quartic bound 1.089 for "degree $\ge4$"; the sextic bound 1.066 is the relevant minimum, still above 0.783.

## 4. E's scripts and logs

- Rerun unchanged (`rerun_E.sh`): `lg_quadratic.py` for disc $-20$ ($m=2..7$) and $-23$ ($m=2,3,4,6,8$), $X=10^7$;
  `pcm_zeta.py 12 {2,3,11} 18 12`; `pcm_zeta.py 5 {5,11,2} 18 12`; `check_equidist_lemmaE.py`. After removing the
  SymPy warnings the six outputs are **identical** to `lg_quadratic_m5.log`, `lg_quadratic_m23.log`,
  `pcm_zeta12_p2p3_rerun.log`, `pcm_zeta12_p11_rerun.log`, `pcm_zeta5.log`, `check_equidist_lemmaE.log`.
- The early $\nu$: in `pcm_zeta12.log` the $\mu$ column for $p=2,3,11$ differs from the reruns by sampling noise
  ($.43757$ vs $.43750$; $p=11$, prime ideal: $.00901$ vs $.00826$, i.e. $\mu/\kappa=1.090$ instead of 1). The current
  `nu_weights` takes the exact push-forward histogram for nonsplit $p$ and uniform weights for split $p$; by D5
  Lemma 1.1 (and my `z12.log`: TV 0.0005) this is normalised Haar on local norms, the measure of the theorem. The
  journal's table §4.2 quotes the rerun values for $p=2,3,11$ ($.4375,.8125,.6250$; $.1605,.3086,.5062,.9012$;
  $.2542$), which I also get by hand (§1.1) and from `z12.py`. $p=5,13$ are split in $K/F$ and were not affected.
- Counts: 399 values of "fin" in the four `lg_quadratic` logs, minimum 0.999; 77 ratios in `pcm_zeta12.log` +
  `pcm_zeta5.log`, minimum 0.999; 27 in the two rerun logs, minimum 0.999. As E says.
- Not rerun: the two $10^8$ runs (memory), `lg_typical.py`, and the $p=5,13$ parts of `pcm_zeta12.log`; their logs were read and agree with the journal's
  numbers.

## 5. Requests to E (in order of importance)

1. Replace P$_{\rm CM}$(c) and the equality sentence of Cor. 2.4 by: "equality if $A$ is an ideal coset; the converse
   is false in general ($\mathbb Q(\sqrt{-2})$, $m=2$, $A=\{0,1\}$; R6)". Summary item 2 does not state (c), good.
2. §4.1 (i), (iii): say that "fin $\ge1$" is relative to the disc of $O$ and fails relative to the disc of a
   non-principal ambient ideal (0.83 at $10^7$ for disc $-23$), §1.3 above.
3. P$_{\rm CM}$: state in the theorem that (a) is the only part that covers cut-and-project sets with a fixed
   internal window, and only for polydiscs centred at 0.
4. Prop. 2.3: one sentence on why the main terms are evaluated directly (§2.3 above).
5. "What it gives for MS4": add "CM" and the sextic constant.

## 6. Files (`../code/R/p7c/`)

| file | content |
|---|---|
| `quad.py`; `run_quad.sh`; `quad_m20.log`, `quad_m23.log` ($X=10^6$, with PARI), `quad_nonprincipal_1e7.log`, `quad_sqrt2.log` | $R(n)$, certified $R_p(n)$, box criterion with $\mathcal G_m$ from PARI, valuation distribution, act / pred / $\mu$; usage `python3 quad.py a b c m X [pari]` |
| `fin_nonprincipal.py`, `.log` | finite-size ratio for a non-principal ambient ideal; valuation distribution on the Hasse set |
| `z12.py`, `z12.log` | $\mathbb Q(\zeta_{12})$: LG$_{\rm CM}$ (a), (d), and Haar versus push-forward; usage `python3 z12.py p L R1 R2` |
| `rerun_E.sh`, `rerun_*.log` | E's scripts rerun unchanged |
