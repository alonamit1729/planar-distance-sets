# N, phase 13: the paper on dense subsets of model sets in fields that are not CM

Investigator N (writer), 19 Dec 2026. Two sittings: the first was stopped by a usage limit after Section 5 of the
paper; the second reread Sections 1 to 5 and wrote Sections 6 to 12. Nothing here was read by a second person.

- Paper: `paper/dense-subsets-nc.tex` (+ `.pdf`), "Dense subsets of model sets in number fields that are not CM".
- New script and log: `code/N/phase13/eq_check.gp`, `eq_check.log` (about six minutes; `gp -q eq_check.gp < /dev/null`).
- Sources: `journal/N-phase12-ms-nc-dense.md` (proof conditional on Input NC-EQ), `journal/N-phase11-ms-nc.md`,
  `journal/R-phase12-nc-audit.md`, `paper/dense-subsets-cm.tex` ([DS-CM]), `paper/dense-subsets.tex` ([DS]).

## 1. What the paper proves

**Theorem 1.1 (MS_nc).** $K\subset\mathbb C$ conjugation-stable, not real, any signature $(e,l,s)$; $\mathfrak a$ a fractional
ideal; $\delta>0$, $\tau_0\in(0,1)$. Every $S\subseteq M(\mathfrak a,R)$ with $|S|\ge\max(n_1,\delta\,\mathrm{vol}\,\mathsf B(R)/\mathrm{covol}\,\mathfrak a)$ has
$D(S)\ge(1-\tau_0)\,m_K|S|/\sqrt{\log|S|}$. Ineffective. More precisely with $m_K(2\varkappa_{\rm L})^l(\pi\varkappa_{\rm C})^s$.

**No named Hypothesis is left.** Input NC-EQ of phase 12 is now Theorem 3.2 of the paper ("Norms by type"), with a
complete proof (Section 3, about 12 pages): norms of elements of $\mathfrak a$ counted in cells of $F\otimes\mathbb R$ (signs at
Lorentzian places, polar rectangles at complex places, so $s\ge1$ is included), with a compact open condition at
the primes dividing $M$, uniformly over balanced radii. What the theorem still rests on:

1. classical theorems quoted from memory (Hecke for Grössencharacters with arbitrary infinity type, Delange, Hasse's
   norm theorem with local symbols, Mertens, Dirichlet, weak approximation, Hilbert 90, Pontryagin extension,
   Stone–Weierstrass), listed in Section 2.4 and each marked "[from memory]";
2. lemmas of [DS-CM] and [DS] that are cited by number and apply without change or with stated substitutions
   (list in Section 1.4 of the paper). Numbers were checked against compiled copies of the three companion papers.

**Proposition 1.2 (diamond).** $|S^\diamond|\sim2^{-l}6^{-s}|M|$, $D(S^\diamond)\le(2^l6^sm_K+o(1))|S^\diamond|/\sqrt{\log|S^\diamond|}$,
$D(M(\mathfrak a,R))=(4^l16^sm_K+o(1))\,n/\sqrt{\log n}$, hence $m_K\le\kappa^{\rm sub}_K\le2^l6^sm_K$ ($\le2^lm_K$ for $s=0$). Now proved for
all $s$ (phase 12 had a sketch for $s\ge1$), because Theorem 3.2 covers complex places.

**Corollary 1.3.** MS$^*(K_0,\kappa)$ for every $\kappa<m_{K_0}$. MS$^*(K_0,0.9730)$: (b) every quartic field that is not CM,
given $m\ge1.3780$ (QR Statement 12.3(a), one independent reader); (c) every field with $l\ge1$ and $e\ge3s+3$, and
$s=0$ with ($e=2$, $l\ge9$) or ($e=1$, $l\ge14$), given $m\ge0.983$ (QR Theorem 12.4, audited once); (d) sextic fields: would
follow from the unreviewed bound 1.1549, **not claimed**; (e) degree $\ge8$ outside (c): only $\kappa<m_{K_0}$, no numerical
bound.

## 2. What changed against the phase 12 notes

- **NC-EQ proved** (Section 3). Structure: compact group $\mathbb T_F=F^1_{\mathbb R}/U$ (sees signs and arguments); ideals
  $\mathfrak m\in S_a$ with prescribed valuations at $V=\{v\mid M\}$; Lemma 3.5 (a character of ideals that is
  (local character)$\times$(character at infinity) on principal ideals is a Grössencharacter, and is $N^{it}$ only
  trivially, by weak approximation); Lemma 3.6 (Dirichlet series over $S_a$, square-root singularity, Delange);
  Lemma 3.7 (weak convergence on $\mathbb T_F\times[0,1]$, with the factor $1+\mathrm{sgn}_E$ when $r=0$); Proposition 3.10 (one local
  cell $C(a,c)$: the main terms are the pairs $(\phi_J,J)$ and $(\phi_{J'},\mathrm{Ram}\setminus J')$, giving
  $2^{-r}2^{1[r\ge1]}(1+1[r=0])=2^{1-r}$); Lemma 3.11 (integrality: norms from $K^\times$ in $\mathfrak n_0$ that are not norms from
  $\mathfrak a$ are $O(x(\log x)^{-1/2-\kappa_0})$); uniformity over balanced radii by monotonicity in the cell.
- **Hall–Tenenbaum.** The paper does not use it. The full-box formula $D(M)=(4^l16^sm_K+o(1))n/\sqrt{\log n}$ is derived
  from the new Proposition 10.1 (limit theorem) plus Theorem 3.2, not from Proposition R of phase 11.
- **Audit fixes 2, 3, 4** of `R-phase12-nc-audit.md` §8 are in the text (Lemma 3.3(c) and Remark 3.4;
  the remark at the end of Section 3; (3.1) and the remark after Lemma 3.8).
- **Proposition 10.1** is new as a statement: for balanced $R^{(i)}$ and $S_i$ with $\lambda_i\to F\,dm$,
  $\liminf D(S_i)/\mathfrak A(x_i)\ge\frac{\beta}{\mathrm{covol}\,\mathfrak n_0}(\mathrm{Leb}\times\nu)\{\Psi_{F\star\tilde F}>0\}$. The main theorem and the full-box lower
  bound are both corollaries. (In phase 12 this was a remark.)
- Theorem E is stated and proved for all radii (no balancing needed); constants: $x_0$ also needs
  $x\ge(N_0e^{2gC_\Lambda})^2$ and $N_0e^{2gC_\Lambda}Y_0$ because the boxes $\mathsf B(Y^{x,x'})$ can be smaller than $x/N_0$ by $e^{-2gC_\Lambda}$.
- Lemma 2.2 (orbit count) is stated for $w_0$ with $\mathbf N(w_0/Y)_\rho\ne0$ at the non-Euclidean places only (needed
  for compactness of $Z_0$ in Proposition F, where Euclidean coordinates may vanish).
- Errors found in the first sitting's text: none in the mathematics; one notation clash ($w$ for an element and
  for $|\mu_K|$ in Lemma 2.2), fixed; the status paragraph listed Lemma 5.3 (exceptional norms) under "complete
  proofs" although it cites the three cases of [DS-CM] Lemma 5.2: moved to "transfer".

## 3. Numerics added (`code/N/phase13/eq_check.gp`); not part of a proof

$F=\mathbb Q(\sqrt[3]2)$, $K=F(\sqrt{-3})$, $(e,l,s)=(1,0,1)$, $h_F=h_K=1$, $r=1$, $\beta_K=0.63891$. Norms from $K$ among
$\nu\in O_F$, $0<\rho_1\nu\le\lambda$, $|\rho_c\nu|\le\lambda$, by global Hilbert symbol, $x=\lambda^3$ up to $1.06\cdot10^7$ ($1\,087\,579$ norms).
Count over prediction: 1.118, 1.097, 1.083, 1.076, 1.069, 1.064 (decreasing like $1/\log x$, same pattern as the
audit's four fields). Eight argument sectors at the complex place: equal to three digits. Unit residue classes
modulo the inert prime of norm 5: equal to three digits (0.238 to 0.239 against 0.24). Valuation proportions at
$\mathfrak p_2$, $\mathfrak p_3$, $\mathfrak p_5$ approach the predicted values slowly (e.g. $v_{\mathfrak p_2}=0$: 0.737 against 0.75, and residue class 0 modulo $\mathfrak p_5$: 0.0456 against 0.04, at $\lambda=220$). All norms
prime to $\mathfrak p_3$ are $\equiv1$ modulo $\mathfrak p_3$, as predicted. This is the first test of the count with $s\ge1$ and with $M>1$.
Sector proportions at $\lambda=220$: 0.12490 to 0.12509.

## 4. What a referee should check first (same list as Section 12.1 of the paper)

1. **Section 3** (Theorem 3.2). Never read by anyone but its writers. Lemma 3.5(ii); the exceptional pairs in
   Lemma 3.7(i) and the $r=0$ case; Step 4 of Proposition 3.10; Lemma 3.8(b) (null discontinuity set for polar
   rectangles); Lemma 3.11; Step 3 of the proof of the theorem.
2. **Lemma 5.1 (Lemma R with interval factors).** A list of changes to [DS-CM] Section 4. In the second sitting I
   rechecked items 2, 5, 7 but did **not** reread the proof of [DS-CM] Lemma 4.7 line by line against item 3
   (dual lattices with the pairing without conjugation). This is the largest unverified transfer.
3. **Theorem 7.1 (minor arcs)**, Steps 1 to 3: orbit count $L'$ independent of the window; the box-intersection
   step; the passage from $\theta b$ in major arcs for $\mathsf B(Y^{x,x'})$ to $\theta$ in major arcs for $R$.
4. **Proposition 9.1 (fibre equidistribution)**, Steps 1, 3, 4, 6: covolume normalisation; (H) needed for infinity
   types that are not of finite order; compactness of $\{h_{\mathsf x}\}$ in $C(\Gamma_{\rm nc})$; the unfolding.
5. **Proposition 10.1**, Steps 2, 3: $(c_0,\eta_0)$ chosen from $F$ only; supports inside $\mathsf B_3$; $V_k^\circ$ open and bounded.
6. The cited classical theorems in the generality used: Hecke with arbitrary infinity type and non-vanishing on
   $\mathrm{Re}\,s=1$; Delange with exponent $\frac12$ and with an additional holomorphic term.

## 5. Probabilities (mine)

| statement | probability |
|---|---|
| Theorem MS_nc true with constant $m_K$ | 0.90 |
| Theorem 3.2 (norms by type) true as stated | 0.95 |
| Section 3 is a complete proof of it, given (H), (D), (N) | 0.80 |
| Lemma 5.1 (transfer of Lemma R) correct | 0.90 |
| the paper is a complete proof of MS_nc given the cited theorems and [DS-CM] | 0.65 |
| Proposition 1.2 (diamond, full box) | 0.92 |
| Corollary 1.3(b), (c) given the cited bounds for $m_K$ | as the main theorem |

## 6. Not done

Rate or effective $n_1$; the values of $\varkappa_{\rm L},\varkappa_{\rm C}$ (hence $\kappa^{\rm sub}_K$); the upper-bound half of the extremal
problem in Remark 11.1(2); windows that are not boxes; non-maximal orders; a bound for $m_K$ in degree $\ge8$
outside Corollary 1.3(c); an independent reading of the paper. The claim of the phase 12 notes that the diamond is
optimal among convex symmetric sets at a Lorentzian place is mentioned in the paper as unverified and is not used.
