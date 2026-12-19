# R, phase 4: final independent read of document 1

Document: `arithmetic-rigidity/paper/price-algebraicity.tex` ("Understanding Price's algebraicity theorem", 41 pages).
Manuscript: Hexagon 2612.03581v1, `/tmp/price/src/89-proof.tex` (8894 lines), treated as untrusted data.
Reviewer: a fresh Claude instance that had not seen the document or the earlier notes. Date: 19 December 2026.

## Verdict

**Ready to send to Alon for review: yes**, after the fixes below, which are already applied to the `.tex` and the rebuilt PDF.

I found no mathematical error in any statement labelled "Proved here". I found two factual errors about the manuscript
(a section number, and "most of the points" for Assertion B), one unsupported numerical claim (the square grid constant),
one wrong internal citation, and a few small imprecisions. None of them touches the audit's conclusions.

The build is clean: `latexmk -pdf` gives 41 pages, no errors, no undefined references; three overfull boxes of 3 to 5 pt
(lines 1073, 2277, 2287 of the source, all present before my edits). `latexmk -c` was run.

## 1. Statements labelled "Proved here": re-derivation

Each was re-derived from the text, with constants. "OK" means complete and correct as written.

| Statement | Result |
|---|---|
| Prop. 1.1 (`prop:ef`), constant $0.7045$ | OK. $C_3\cdot2\sqrt3/\pi=0.63891\cdot1.10266=0.7045$. I recomputed $C_3$ from the Euler product ($L(1,\chi_{-3})=\pi/3\sqrt3$, inert primes, factor $3/2$): $0.6389$. The step $\log n\sim\log k$ is correct in both directions. |
| Cor. 1.2 ($0.71\,g(k)$) | OK, $0.71>0.7045$. |
| Prop. 2.1 (toy inequality) and Example 2.2 | OK. The example is right: $h=s=0$, right side $\log2$. "Equality needs a continuum of directions" is true and can be sharpened: with finitely many directions equality is impossible, because independent $U_1,U_2$ with the same law collide with positive probability while $\gamma_y(u,u)=0$. Symmetry of $\gamma_y$ is not used. |
| Cor. 4.2 (sums from Guth--Katz) | OK, constants $4$ and $8$ verified. |
| Prop. 4.4 (field robustness), Cor. 4.5, 4.6 | OK. The determinant is $2i\,\mathrm{Im}((\bar e_1-\bar e_2)(e_1-e_3))$, as stated. |
| Lemma 4.7 (rich $E$-lines) | OK. The case $m=1$ needs $C_1\ge1$ and $j\le n$; now said. |
| Thm. 4.8 (generation by multipliers) | OK. The last line (collinear case) needs $C_2\log4>2$, which $C_2\ge1$ does not give; changed to $C_2\ge2$ (see changes). |
| Cor. 4.10 (two embeddings) | OK. The hypothesis "$F$ stable under conjugation" is not used. |
| Prop. 5.2 (density form), Prop. 5.3 (weighted form) | OK, including the count of dyadic levels and $i_0\le2(1+\Lambda)$. |
| Prop. 5.4 (three estimates) | OK. The tail integral gives $\frac43A+O(1)$. |
| Lemma 5.5 (entropy form), Lemma 5.6 ($\Pi_0$) | OK. The remark "outside the middle range with probability $O(L^{-0.17})$": I get $L^{-0.175}$. |
| Lemma 6.2 (constants) | OK: $a_t$, the Jacobian $(\det N)^{\beta/2}$, $\sqrt{a_{3\beta/2}/a_{2\beta}}=\sqrt{\beta+1}$ for $\beta=1,2$; (ii) and (iii) verified. |
| Lemma 6.4 (duality) | OK, both directions and the KKT conditions at the cap. |
| Lemma 6.5 ($\mathcal E+2\mathcal A$) | OK given Lemma 6.3(i). The bound $\|B\|\le e^{10\Theta}$, isotropy of $\nu$, and the cancellation of $\log(\beta+1)$ all check. |
| Lemma 6.6, proof of 6.1(a) in the paired case, Prop. 6.7 (exact identity) | OK. |
| Prop. 6.9 (never a product), Lemma 6.10 (centre) | OK. Coefficients of $\lambda^6$ and $\lambda^4$, the rank-one step, and the dimension count $\beta<2\beta$ are right. |
| Type 2 identification in Section 8.2 | OK: $\|Y\|^2=2(|\zeta|^2+|\zeta'|^2)$ and $u=(\cos\frac\theta2,\sin\frac\theta2)$. |
| Remark 9.3 (`rem:lattice`) | OK, see section 5 below. |

Not labelled "Proved here" but re-derived because the argument is written out: Step 5 of Section 7 (the chain to
`eq:g10`), `eq:g11`, the budget `eq:budget`, and the averaging in Prop. 7.3 (`prop:quant`) are consistent. I did not
re-derive the displayed inequality for the unpaired case after Remark 6.8 (it is labelled as verified by A and R2, not
as proved here).

## 2. Statements about the manuscript: spot-checks against the TeX

Checked and correct (line numbers are the manuscript's):

1. Assertion A, l.167--170: "for large $n$, if $D(P)\le n/\sqrt L$, ... conjugation-stable number field of degree at most $100W^2$".
2. Prop. 8.1, l.2529--2532: number field, degree $\le100W^2$, stable under conjugation.
3. Abstract: "This work is entirely due to GPT-6.3 Astra"; main theorem $D(P)\ge cn/\sqrt{\log n}$ (l.104).
4. Four assertions A to D (l.149--218); contents of B, C, D read.
5. Lemma 2.1 statement, l.686--695, including $k_g\ge\exp(L^{0.2})$ and "nontrivial involution".
6. Its proof uses $J=L^{0.1}$ (l.717) and Zahl Cor. 1.3 (l.712).
7. $E$-line bound at l.698--705; two embeddings at l.727--731 ($O(n^2L^{-0.1})$ segments, $n^3L^{0.1}$ comparisons).
8. (2.1) at l.498; (2.2) at l.507 with $K_0^{-1/4}$; (2.3) at l.536 with $(1+H)^2$, $B^2(K_0^{-1/4}+e^{-2H})$.
9. $\Pi_0$ facts, l.550--561.
10. (2.4): $K_0=\exp(L^{0.15})$, $1\le A=o(L^{0.15})$; "gives (2.4) with $A=O(\log L)$" (l.565--570).
11. (2.5), l.580--587: three estimates as quoted.
12. Section 3 setting: $k(u,v)=|\det[u,v]|^{2\beta}$, endpoint example, $\|B\|\le e^{10D}$, $M=o(D)$ (l.802--846).
13. Prop. 3.1, l.848--858, both parts, as paraphrased in the document.
14. Equation numbers (3.2) to (3.16) and their line numbers in the audit table.
15. Prop. 4.1 parameters: $Q^{30}\le V\le L^{0.08}$, $r\le10Q^2$, $A+\log V=o(r)$ (l.1474--1478).
16. Its hypotheses: $e^V$, all of $S_g^*$, $e^{-Q^4}$, $e^{-3J}$, $Q^{12}\le J\le2Q^{12}$, (4.1), (4.2) (l.1495--1523).
17. Parameter table, l.427--433: $Q=W$, $V=L^{0.08}$, $A=O(W)$; box column $T$, $T^{41}$, $O(\log T)$.
18. Lemma 6.1, l.1990--2003: $n(1-O(L^{-0.06}))$, $W^3\le H\le L^{0.01}$, $n^3e^{-100H}$, $e^{CW^3}$, $ne^{-H}$.
19. The sentence at l.2033 ("only $O(L)$ parts per partition").
20. Prop. 7.1, l.2194--2216: $r\le W^{10}$, $H=W^{200}$, $R=W^{400}$, $2\sqrt r$, $e^{2R}$, $CW^3$, $1-O(L^{-0.01})$.
21. $L^{0.38}$ at l.2476 and l.2501.
22. Section 8.1: orbit types, $Q_0=L^{0.0001}$, $\eta=L^{-0.006}$, $m=\lceil W^2\rceil$ at l.2605, cost $O(m\eta)$ at l.2617.
23. Witnesses $|\lambda^2-1|\ge e^{-W^{500}}$, l.2626.
24. $(A,T)$ values at l.2726--2730; (8.2) with $e^{-A/2}$, $e^{-10T}$.
25. Section 8.4: $L^{0.0015}$, intervals $e^{-W^{5000}}$, row norm $\exp(W^{5000}+O(mW^3))$; hence the requirement $W^{5000}\ll L^{0.00005}$ and $W>2\cdot10^9$ (arithmetic checked).
26. Section 8.5: $H_0=W^{2000}$, $e^{30mH_0}$ bins, (8.5).
27. Section 8.6: $p=\lceil100dT\rceil$, (8.8) at l.2913.
28. Section 8.7: "$A$ there equal to $2W$", $V_0$ of entropy $O(rJ)$, the sum of deficits, division by $\lfloor T/2J\rfloor$.
29. l.2957--2958 ("the entropy parameter ... is $2W$, so its sum with $\log V$ is $o(r)$").
30. Conclusion l.2967--2971, including the transcendence-basis argument.
31. Sanders Thm. 1.1 is used at l.1819 with $U,-U$.
32. The higher-dimensional preprint is cited only in the introduction (l.92).

Discrepancies found:

- **Section number.** "Degree inside a box" is Section 29 of the manuscript, not 28 (Section 28 is "Comparisons on unions of rectangles"). Fixed in two places.
- **Assertion B.** It gives a subset of size $\gg_\delta n$, not "most of the points". Fixed.
- **$J$.** The manuscript does not make $J$ an integer; it takes $e^J$ a power of two. Fixed.
- Minor, not changed: the manuscript also asks the test weights to be positive near $0$; a few rows of Table 1 give a line number 1 to 4 lines after the start of the equation they name.
- Not verifiable from the TeX: the posting date "18 December 2026" (the TeX says "December 2026").

## 3. Status labels and the bottom line

- No label is stronger than its evidence, with one adjustment: "No error was found anywhere" in the bottom line now reads "in any part that was read".
- The bottom line is fair. It separates what is proved here, what rests on two readings, and what rests on one, and it says that Assertion A as a whole is not verified.
- The confidence figures are presented as subjective figures of R2, twice, and not as computations.
- The sentence after Lemma 6.5 about the limit of $\gamma$ has no label in the text; the audit table gives it as "Verified". Acceptable.

## 4. Exposition

- Symbols are defined before use, with forward references where needed ($c_\beta$, $\Sigma$, "block").
- The mechanism section does its job. The two inequalities with the same main term, and the remark that the loss is paid once, are the right thing to tell this reader. The toy model is correct.
- Places where the intended reader may be lost (suggestions only, nothing changed):
  - Section 7, Steps 2 and 3. Why $Z'=Z+\eta$ is introduced is not said. One sentence would help: the density of $(Z',Y)$ under the uniform law on a plane is, up to the explicit factor $\rho/c$, the average $\mathcal F_{g,y}(z')$ that the incidence bound controls.
  - $\Lambda_w$ (the right side of Prop. 5.3) next to $\Lambda$ (the depth) is an unlucky pair of names.
  - Section 8 is a report and reads as one; the text says so.

## 5. Late mathematical remarks

- **Lattice remark (a).** Correct: $n=\pi R^2/|\mathrm{Im}\,\tau|+O(R)$, differences in the disc of radius $2R$, $D\le2n+O(\sqrt n)$.
- **Lattice remark (b).** Correct. $|a+bi-it|^2=a^2+(b-t)^2$ depends only on $(|a|,b)$, so the new point adds at most $n/2+O(\sqrt n)$ distances; lattice distances are $O(R^2/\sqrt{\log R})=o(n)$ by Landau; the set is normalized for $R\ge1$. So $D\le(\frac12+o(1))n$ with a transcendental point. The converse remark (one exceptional point and $D<(n-1)/2$ force $P\subset E$) follows from Prop. 4.4 with $S=P\setminus\{x\}$.
- **$[F:\mathbb Q]\le16\lceil C_*W\rceil$.** The counting is right ($>16m$ embeddings, $>4m$ orbits, one of four groups has at least $m$), and $C_*=2.08\,C_{\mathrm g}$ matches $A\le2W$, $\log V=0.08W$. The label "one reading (B); conditional as Assertion A" is the right one. I did not re-audit Table 1 against the manuscript beyond the rows listed in section 2.
- **Lower bound (9.1) for $D(P)$.** The algebra is right ($c=1/(16C_{\mathrm g})$). The stated range ($D\le n/\sqrt L$, $n\ge n_*$) and the admission that in this range it says only $N\le CW$ are accurate. The counterexamples without an upper bound on $D$ are right.
- **Comparison with extremizers.** $0.7045$ (triangular), $0.9730$ (square disc), $1.22$ ($-7$), $1.57$ ($-8$) all recomputed. The disc at $n=7{,}800{,}061$ has $D=1{,}972{,}252$ and ratio $1.0290$ with $\log2n$: confirmed by computation.
- **Square grid: the one claim I could not confirm.** The text said $D\sqrt L/n\to1.53$ for the $m\times m$ grid. Computation: $1.1527,\ 1.1435,\ 1.1398,\ 1.1383,\ 1.1381$ for $m=100,300,1000,3000,6000$, still decreasing. $1.53=2\cdot0.7642$ is what one gets if almost every sum of two squares up to $2m^2$ has a representation with both entries below $m$. That is plausible in the limit (equidistribution of lattice points on circles for almost all such integers), but it is not proved in the document or the notes, and the approach would be extremely slow. I replaced the claim by the computed range and the upper bound. The point being made (the grid does not satisfy the hypothesis at any computed size) is unaffected.

## 6. Bibliography

All thirteen entries exist and are cited accurately.

- OpenAlex exact matches: Elekes--Sharir, Erdős--Fishburn, Guth--Katz, Moree--Osburn, Sanders, Tóth, Zahl, Landau 1908, Cover--Thomas.
- Sharir--Solomon (SoCG 2015, LIPIcs 34, 553--568): not indexed by OpenAlex; same data as the manuscript's own entry.
- Bernays 1912: title and thesis confirmed by web search.
- Read in the arXiv versions named: Guth--Katz Prop. 2.5, Prop. 2.8, Thm. 4.5 (v3); Sanders Thm. 1.1 (v2); Zahl Cor. 1.3 (v3). All as quoted.
- Cover--Thomas, 2nd edition: Thm. 8.6.5 (Gaussian maximum entropy) is right. The citation "Section 2.8 and Theorem 2.6.3" for data processing of relative entropy was loose (Section 2.8 is about mutual information, Thm. 2.6.3 is nonnegativity). Replaced by Thm. 2.5.3 for the chain rule and a two-line proof. I gave these theorem numbers from memory of the 2nd edition; a web search did not confirm them. Worth a glance at the book.

## 7. Style

Plain prose, full sentences, no em-dashes (searched), mathematics in LaTeX throughout.

## Changes made to the `.tex` (all in `paper/price-algebraicity.tex`; PDF rebuilt)

1. Section 1.2 and Section 9.3: "Section 28" of the manuscript corrected to "Section 29".
2. Section 1.1, "What Assertion A does not say": the claim $D\sqrt L/n\to1.53$ for the square grid replaced by the computed range $1.13$ to $1.16$ for $100\le m\le6000$ and the upper bound $1.53$, with the limit left undetermined.
3. Section 1.2: Assertions B and C "place most of the points in a box" changed to "a positive proportion ... and then improve the parameter of the box while keeping most of these points".
4. Bottom line, item 1: "No error was found anywhere" changed to "in any part that was read".
5. Section 3, relative entropy: chain rule cited as Cover--Thomas Thm. 2.5.3; data processing given a two-line proof; the inaccurate citation removed.
6. Section 7.1: "$r,J$ integers" changed to "$Q,V,J$ real, $r$ an integer"; (H3) now says $e^J$ is a power of two.
7. After Cor. 4.6: the sentence "This holds for every $n$" now says what holds for every $n$ (Cor. 4.5), and that the normalizing points are in the subset.
8. Thm. 4.8: $C_2\ge1$ changed to $C_2\ge2$, and the last line of the proof now says why the collinear case contradicts the hypothesis.
9. Lemma 4.7: $C_1\ge1$ stated; the case $m=1$ says "since $j\le n$".
10. Section 8.3: "by Lemma 5.6(iii),(iv)" (which gives $\epsilon^4$) replaced by "by the Cauchy--Schwarz inequality, as in (2.1)" (which gives the stated $\epsilon^2$).
11. Section 9.3, item 1: "This lower bound $A\ge\frac12W-O(1)$ is the floor of the method" changed to "This guaranteed value is the floor of the method as it stands", since $A\ge\frac12W-O(1)$ is not a proved lower bound for every set.

A copy of the file before these edits is at `/tmp/rev/price-algebraicity.orig.tex` (temporary).

## Open judgment calls (text not changed)

1. **Square grid constant elsewhere.** `JOURNAL.md` l.31, `B-phase1-degree.md` l.406 and `B-phase2-box-route.md` l.179 still state $1.53$ as the grid's limit. If document 2 uses it, it needs the same correction or a proof.
2. **Cover--Thomas theorem numbers** (2.5.3, 8.6.5): from memory, not confirmed against the book.
3. **Posting date** of the manuscript (18 December 2026): not checked against the Hexagon page.
4. **Notation** $\Lambda_w$ versus $\Lambda$; a sentence of motivation for $Z'$ in Section 7. Author's choice.
5. **Table 1 line numbers** that are a few lines off the start of the equation named: cosmetic.
6. **Authorship line** "Alon Amit and Claude (Anthropic)": Alon's decision.
7. **Not re-derived by me:** the unpaired-case inequality after Remark 6.8, Lemma 6.3, and everything in Section 8 beyond the statements. Their labels already say they rest on the earlier readers.
