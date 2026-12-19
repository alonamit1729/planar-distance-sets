# W, phase 18: the non-CM paper rewritten for the sharp constant

Editor W, 19 Dec 2026. Object: `paper/dense-subsets-nc.tex` (+ `.pdf`), 44 pp before, 59 pp now.
Nothing in the new text was read by a second person. No source was opened. Only these two files and the PDF were written.

Inputs: `N-phase15-complex-places.md` with `R-phase16-two-set-audit.md`; `N-phase16-last-signatures.md` with
`R-phase17-packing-audit.md`; Theorem 13b.1 of `N-phase13-remaining-signatures.md` with `R-phase14-signatures-audit.md`;
Section 2.1 of `N-phase9-non-cm.md` and Section 1 of `N-phase8-non-cm.md` with `R-phase10-non-cm-audit.md`.

## 1. The two headline statements, as typeset

**Theorem 1.1.** For $K\subset\mathbb C$ conjugation-stable and not real, of any signature $(e,l,s)$, a fractional ideal
$\mathfrak a$, $\delta>0$, $\tau_0\in(0,1)$, there is $n_1(K,[\mathfrak a],\delta,\tau_0)$ such that for all radii $R$ and all
$S\subseteq M(\mathfrak a,R)$ with $|S|\ge\max(n_1,\delta\,\mathrm{vol}\,\mathsf B(R)/\mathrm{covol}(\mathfrak a))$:
$D(S)\ge(1-\tau_0)\,\kappa_K\,|S|/\sqrt{\log|S|}$, $\kappa_K=2^l6^sm_K$. The constant cannot be replaced by a larger one
(Proposition 1.2). $n_1$ is not effective.

**Corollary 1.3.** For $K_0$ conjugation-stable, not real and not CM: $\kappa_{K_0}^2\ge1.307$, so $\kappa_{K_0}>1.143$.
Consequently $\mathrm{MS}^*(K_0,\kappa)$ holds for every $\kappa<\kappa_{K_0}$, hence for every $\kappa\le1.143$, and in
particular for $\kappa=0.9730$.

## 2. Changes, by place in the paper

| Place | Change |
|---|---|
| Date line | "version with the sharp constant" added. Title unchanged. |
| Abstract and its footnote | Rewritten: sharp constant $\kappa_K$, the two-set inequalities, the bound $\kappa_K^2\ge1.307$ and how it is proved, $\mathrm{MS}^*$ for all non-CM fields; the footnote says what was audited and that the new text is unread. |
| 1.1 | New equation (1.2): $\kappa_K=2^l6^sm_K=\beta_K(2/\pi)^e(3/\pi)^s\sqrt{\lvert d_F\rvert N\mathfrak d}$. |
| Theorem 1.1 | Constant $\kappa_K$ in place of $m_K$; states that it is best possible. The sentence about $m_K(2\varkappa_L)^l(\pi\varkappa_C)^s$ is gone. |
| Proposition 1.2 | Now an equality: $D(S^\diamond)=(\kappa_K+o(1))\lvert S^\diamond\rvert/\sqrt{\log\lvert S^\diamond\rvert}$ and $\kappa^{\rm sub}_K=\kappa_K$. (Was: $m_K\le\kappa^{\rm sub}_K\le2^l6^sm_K$.) |
| Corollary 1.3 | Replaced by the statement of Section 1 above. Parts (b) to (e), the lists of signatures not covered, and the paragraph after the corollary are deleted. |
| New Remark 1.4 | One remark saying that the earlier partial routes (auxiliary functions with certificates, field lists, Mahler measure tables, an explicit Dobrowolski bound, the sextic claim) exist in the notes and are not used. |
| 1.3, item 3 | Constants $\frac4\pi$, $1$, $\frac6\pi$, all sharp. |
| 1.4 Status | Rewritten. Lists: what is proved here; transfers from [DS-CM]; classical theorems from memory (now also Brunn-Minkowski in the plane, class number formula, Chevalley, monotonicity of $\xi_F$, Minkowski, Kronecker); "no longer used"; open; how produced (map from the notes' statement numbers to the paper's); review: audit A (Sections 1 to 5), audit B (Sections 6 to 12), R-phase16 (two-set theorems), R-phase17 (packing bound), R-phase14 and R-phase10 (Theorem 13b.1, (2.3), Lemma 9.5), with their probabilities; and an explicit list of what only the editor has read. |
| 2.4 Cited theorems | New items, all marked "from memory": (BM), (Mk), (Kr), (CNF) with the definition of the regulator, (Ch), ($\Xi$). |
| 8.1 | Replaced. Theorem 8.1 (two sets) with constants $\frac4\pi$, $1$, $\frac6\pi$ and the statement that they are best possible. New Lemmas 8.2 (sections), 8.3 (line), 8.4 (the inequalities $x<\sinh x$ and $3(x\cosh x-\sinh x)<\sinh^3x\le\sinh^3x\cosh2x$, by the series of the audit). Full proofs of (b) (three steps) and (c) (six steps), proof of sharpness, Remark 8.5. The old proofs of the constants $\frac12$, $\frac1\pi$ and the sentence "we do not know the values" are deleted (fix 5 of R-phase16). The label `lem:twoset` is kept; the environment is now a theorem and all references say "Theorem". |
| Theorem 8.6 (was 8.2) | Constant $(4/\pi)^{e_P}(6/\pi)^{s_P}$; $c_\infty=(4/\pi)^e(6/\pi)^s$. In the proof $c_\rho\in\{\frac4\pi,1,\frac6\pi\}$. Nothing else in the proof changes. Proposition N is unchanged (it carries $c_\infty$). |
| 10.3 | Counter-assumption with $\kappa_K$; last display ends in $\beta_K(2/\pi)^e(3/\pi)^s\sqrt{\lvert d_F\rvert N\mathfrak d}=\kappa_K$; one sentence on where the factor $2^l6^s$ comes from. |
| 11 | Title "The constant: full boxes and diamonds". Proof of Proposition 1.2: new paragraph "Lower bound for the diamond" (Theorem 1.1 with $\delta=\frac12 2^{-l}6^{-s}$); "sharp constant" paragraph gives equality. Remark 11.1 rewritten (four items); the audit-B proof for convex symmetric windows is removed as superseded. The proof of the old corollary and the paragraph "In the terms of [QR, Section 11]" are removed from here (the latter is now a short paragraph after Corollary 1.3). |
| New Section 12 | "A lower bound for $\kappa_K$ in every non-CM field". See Section 3 below. |
| 13 (was 12) Notes for a referee | Item 6 rewritten for the new Section 8.1; item 8 mentions (BM); new items 9 (what to check in Section 12) and 10 (the form of Chevalley's formula). |
| 13.2 Numerics | Text after the table of subsets updated (the diamond's limit is $\kappa_K=2m_K$; the linear programme agrees with Theorem 8.1(b)); two new paragraphs quoting the numerical tests of R-phase16 and R-phase17; last paragraph of "admissible norms" updated. No number in the old tables was changed. |
| Bibliography | Added, each marked "quoted from memory": Chevalley 1933, Gardner 2002, Gras 2003, Lang (Cyclotomic Fields), Stark 1974. |

Sections 2.1 to 2.3, 3 to 7, 8.2 (except the theorem's constant), 8.3, 8.4, 9, 10.1, 10.2 are untouched.

## 3. The new Section 12

| Paper | Notes | Remarks |
|---|---|---|
| Theorem 12.1 | Corollary 16.3 | $\kappa_K^2\ge1.307$; (a) $l\ge1$, (b) $l=0$: $\ge1.533$. |
| Lemma 12.2 | phase 8 Lemma 1.1 | $\iota=[O_K^\times:O_F^\times U^1]$ and $R_K/R_F=2^{e+k-1}\mathrm{Reg}^1/\iota$. **Proof organised differently from the note**: column operations on the regulator matrix of the subgroup $O_F^\times U^1$, giving two blocks, instead of the orthogonal decomposition of log lattices. I did this to avoid the factor $\sqrt{r+1}$ between covolume and regulator. Unread. |
| Lemma 12.3 | Lemma 9.4 | $h_K/h_F\ge\iota2^{r-1-k}$ from (Ch). |
| Proposition 12.4 | Lemma 9.3, (2.1), (2.3) | Full algebra from (1.1) and (CNF). $t'(\mathfrak p)\ge\frac34\sqrt3$ proved with $N\mathfrak d_{\mathfrak p}\ge N\mathfrak p$ only (the minimum of $q^{3/2}/(2(q-1))$ over prime powers is at $q=3$); the wild ramification fact used in R-phase10 is not needed. |
| Lemma 12.5 | Lemma 9.5 | From ($\Xi$); the normalisation remark of R-phase10 (fix 3: $\Gamma_{\mathbb C}=2(2\pi)^{-s}\Gamma(s)$, constant $2^{r_2}$ dropped) is written into ($\Xi$). |
| Lemma 12.6 | Lemma 16.A | Stated as: if the translates $uV$ are disjoint then $\mathsf h(V)\le2^l(2\pi)^s\mathrm{covol}(\Lambda)/w_K$, in the Haar measure of Section 8.3 (with $d\theta/2\pi$ at Euclidean places, so the factor $(2\pi)^e$ of the note does not appear). |
| Lemma 12.7 | Lemma 16.B | $\Phi(u)^2=\lvert N_{F/\mathbb Q}((u-1)(u^{-1}-1))\rvert$. |
| Theorem 12.8 | Theorem 16.1 | The radius at complex places is called $b$ (the paper uses $r$ for the number of ramified primes). **The bound of the complex factor on the disc is proved by a power series** ($2\cosh a-2\cos\varphi\le2\cosh\sqrt{a^2+\varphi^2}-2$) instead of the note's maximisation on circles. Unread. |
| Lemma 12.10 | Lemma C | Cited from Lemma 3.3(c) of the paper ("$r=0$ forces $e$ even"), which audit A read. |
| Theorem 12.11 | Theorem 16.2 | With the audit's fixes: $1.533$ (not $1.534$), $1.2158$ (not $1.2159$). The closed form is derived with $(2\,\mathrm{arsinh}\frac12)^2\ge0.92625$, which gives $3.08087\ge3.0808$ (with $0.9262$ one would only get $3.0807$). Exact values used: $B_0(1,1)=7776(\log2)^2/\pi^7=1.23696$, $B_0(2,1)=1.53359$. Added: $B_0\ge3.67$ for $s\ge2$ (the note says $3.83$ from exact values; I state only what the closed form proves). |
| Lemma 12.12, Theorem 12.13 | Lemmas A, B, Theorem 13b.1 | Lemma B is deduced from Lemma 12.7 (same element $(u-1)(u^{-1}-1)$) instead of being proved separately. Constant $0.15925$ kept as audited; the text says that $c=\frac32$ proves $0.1653$. |
| Remark 12.14 | Remark (3) of phase 16 | Marked as a computed table, not a proof. |
| Remark 12.15 | Section 6 of phase 16, Section 5 of R-phase17 | What Corollary 1.3 rests on. |

All constants of Section 12 and the integral $I(\kappa)$ of Section 8.1 were recomputed with mpmath at 30 digits
before typesetting (not kept as a script; the values are those of the audits).

## 4. Fixes of the audits

- R-phase16: fix 5 applied (superseded sentences removed). Fixes 1 to 4 concern Corollary 15.4, which is not in the
  paper any more (Boyd, Voutier, the sextic enumeration and the table of open signatures are not used); nothing to
  apply. Threshold written as $0.9730^2=0.94673$ (fix 2).
- R-phase17: fixes 1 and 2 applied ($1.533$, $1.2158$). Fix 3: the numbers quoted in 13.2 are the audit's
  ($47.99$, $29.9$), not those of `end_to_end.gp`. Fix 4: the status section says Corollary 15.3 was audited.

## 5. Points I could not settle, for the coordinator

1. **Chevalley's formula (Ch)** is the least standard classical input and the corollary depends on its exact form
   (a factor 2 would bring $1.307$ down to $0.653$). The numerical tests of R-phase10 (equality in Lemma 9.4 in every
   signature) support it. It must be checked at a source. Stated plainly in the paper (Section 13.1, item 10).
2. The monotonicity ($\Xi$) is given with a sketch and a reference to Stark from memory.
3. Dedekind's discriminant theorem is used once (ramified primes are exactly those dividing $\mathfrak d$); marked.
4. The bibliographic data of the five new references are from memory.
5. In Remark 11.1(3) I state that the ratio of Proposition N equals $c_\infty$ for the indicator of the diamond body;
   this is my own one-line computation.
6. The remaining overfull boxes (7 pt and 2 pt) are in text that I did not change.
7. I did not touch `quadratic-rigidity.tex`. The paper now says that with [DS-CM] and Corollary 1.3 the hypothesis of
   [QR, Theorem 11.1] holds with $\kappa_0=0.9730$ for every field other than $\mathbb Q(\sqrt{-3})$, "subject to the
   status described in Section 1.4".

## 6. Build

`cd paper && latexmk -pdf -interaction=nonstopmode dense-subsets-nc.tex`: 59 pages, no error, no undefined or
multiply defined reference. Cleaned with `latexmk -c dense-subsets-nc.tex`.

Editor's probabilities: the new typesetting reproduces the audited proofs without a mathematical error 0.9;
no misprint in a formula of Sections 8.1 and 12: 0.6.
