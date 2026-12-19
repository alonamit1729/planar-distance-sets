# W, phase 21: Part I of the Hexagon paper

Writer of Part I ("Rigidity theorems and the constants of number fields") of
"Arithmetic rigidity of planar sets with few distinct distances". 19 December 2026.

## Files written

- `hexagon/part1.tex`: Part I, no preamble. Starts with the front matter block
  (`%%FRONTMATTER-BEGIN` ... `%%FRONTMATTER-END`: title, authors, date, abstract of 226 words),
  wrapped in `\iffalse ... \fi` so that `\input{part1}` typesets nothing from it; the integrator
  copies the lines between the two markers into `master.tex`. Then
  `\part{Rigidity theorems and the constants of number fields}\label{part:I}\label{qr:part:one}`.
- `hexagon/part1-bib.tex`: `\bibitem` entries (Doc 2 keys; `Price`, `Goel`, `erdos46`,
  `rosser-schoenfeld` new).
- `hexagon/part1-standalone.tex`: test wrapper (Doc 2 preamble, the macros, `\input{part1}`,
  bibliography). `latexmk -pdf` gives 50 pages, no errors, no overfull boxes; the only warnings
  are the 19 references to labels `ds:`, `cm:`, `nc:` of Parts II to IV. `latexmk -c` was run;
  `part1-standalone.pdf` is left in `hexagon/` (a test product, not part of the package).
- No other file was touched. No git command was run.

Test in the master: a copy of `hexagon/` in a scratch directory, with `\newcommand{\csq}{c_{\square}}`
added to the copy of `preamble.tex`, compiles `master.tex` to 175 pages with no error, no undefined
reference or citation and no multiply defined label.

## What the integrator must do

1. Add `\newcommand{\csq}{c_{\square}}` to `hexagon/preamble.tex` (the only macro of Part I that
   the shared preamble lacks).
2. Move the front matter (between the markers) into `master.tex`.
3. Bibliography. `part1-bib.tex` defines every key that `parts-bib.tex` leaves out when
   `\ifpartonebib` is true (it keeps `hall-tenenbaum` and `iwaniec-kowalski`, not cited in Part I,
   for that reason). Two devices, both switched on only when `\partonebibtrue` exists, that is, in
   the master: (a) `erdos46` is not defined by `part1-bib.tex` there, because `parts-bib.tex`
   defines it unconditionally; (b) Parts II to IV cite Price's manuscript as `price`, Part I as
   `Price` (as instructed); `part1-bib.tex` writes a `\bibcite{price}` alias to the aux file, so
   both keys print the same number and there is one entry. The alias has no hyperlink anchor
   (hyperref may print a "destination" warning). Cleaner: rename the key in Parts II to IV, or in
   Part I, and delete the alias lines.
4. Part I writes "Part II", "Part III", "Part IV" as words, not as `\ref{part:..}`.

## Sections

1 Introduction (Theorems A to D, Corollary E; what depends on what; credit). 2 Fields of a
configuration (Doc 2 Sec. 2). 3 Boxes, model sets, structure hypotheses (Doc 2 Sec. 6 and 4; Price's
assertions as Hypotheses 3.6, 3.7; Theorem B2 with proof; Goel's Theorem 6.1 as Hypothesis 3.12).
4 Model sets of CM fields (Doc 2 Sec. 7 in full, table, and the equidistribution theorem with proof).
5 The constants and dense subsets (unified formula, MS*, gap). 6 Proofs of C, D, E. 7 Earlier work
and open problems. 8 How this paper was produced and checked.

## Labels that Parts II to IV need (QR-labels-needed.txt): all defined

`qr:thm:A`, `qr:thm:B`, `qr:thm:C`, `qr:thm:PCM`, `qr:def:MSstar`, `qr:thm:main`,
`qr:rem:mainremarks`, `qr:cor:CMcase`, `qr:sec:modelsets`, `qr:sub:cited`, `qr:sec:main`,
`qr:eq:mK`, `part:I`. Changes of meaning that the integrator should check at the citing places:

- `qr:thm:NCA` (Doc 2 Theorem 12.5, "NC-A") is now attached to a **Remark** (5.1, "The three
  constants of a field that is not CM") that points to `nc:thm:EQ`; Doc 2 Section 12 is not in
  Part I, since Part IV supersedes it. A citation "Theorem~\ref{qr:thm:NCA}" in Part IV will print
  "Theorem 5.1" for a remark; better to replace such citations by `nc:thm:EQ` itself.
- `qr:thm:PCM` is now only part (a) of Doc 2 Theorem 9.11 (stated for one cell, general modulus);
  "Theorem 9.11(a)" should be cited as the theorem without "(a)".
- `qr:thm:main` (Doc 2 Theorem 11.1): the sentence "Target 6 holds" and the proof paragraph
  "Extremizers" are removed; hypothesis is now "(A), (B'), (C) and MS*(kappa_0)".
- `qr:cor:CMcase`: the last sentence (use of the Z[i] theorem alone) moved to the text after it.
- Doc 2 labels NOT carried over (Sections 3, 5, 8, 9 except 9.11(a), 10 except Def. 10.1, 12, 14
  and later; `st:MSCM`, `thm:priceonly`, `cor:noncm`, `tab:headline`, `rem:exactlyk`, `cor:T1`,
  `hyp:A`). `hyp:A` is absorbed into `qr:hyp:BC`(A).

## Statements, with origin

"Doc 2" = `paper/quadratic-rigidity.tex`; the label after it is the original label. Statements
from Doc 2 are verbatim except for: removal of status lines and bookkeeping, `price` -> `Price`,
"; given ..." clauses removed from ten statements in Section 4 (the dependence on the classical
theorems (H), (D), (N), (L1), (L2), (Ch) is stated once, at the head of Section 4 and in
Section 4.3).

| statement | label | title | origin |
|---|---|---|---|
| Theorem 1.1 | `qr:thm:introA` | Theorem A: dense subsets of boxes | NEW |
| Theorem 1.2 | `qr:thm:introB` | Theorem B: the gap | NEW |
| Theorem 1.3 | `qr:thm:introC` | Theorem C: rigidity on Price's assertions | NEW |
| Theorem 1.4 | `qr:thm:introD` | Theorem D: rigidity on Goel's structure theorem | NEW |
| Corollary 1.5 | `qr:cor:introE` | Corollary E: the conjectures of Erd\H{o}s and Fishburn for large $k$ | NEW |
| Definition 2.1 | `qr:def:fields` |  | Doc 2 `def:fields` |
| Lemma 2.2 | `qr:lem:invariance` |  | Doc 2 `lem:invariance` |
| Proposition 2.4 | `qr:prop:structure` | Structure | Doc 2 `prop:structure` |
| Corollary 2.5 | `qr:cor:CM` |  | Doc 2 `cor:CM` |
| Proposition 2.6 | `qr:prop:quadratic` | Quadratic fields and lattices | Doc 2 `prop:quadratic` |
| Theorem 2.7 | `qr:thm:robust` | Field robustness | Doc 2 `thm:robust` |
| Remark 2.8 | `qr:rem:pentagon` |  | NEW |
| Definition 3.1 | `qr:def:box` | Box; {\cite[Definition~1.1]{Price}} | Doc 2 `def:box` |
| Definition 3.2 | `qr:def:modelset` | Model set | Doc 2 `def:modelset` |
| Lemma 3.3 | `qr:lem:boxdense` | A box set is a dense subset of a model set | Doc 2 `lem:boxdense` |
| Lemma 3.4 | `qr:lem:boxfield` | The field of a bounded box | Doc 2 `lem:boxfield` |
| Lemma 3.5 | `qr:lem:boxMS` | A box set in the normalisation of the dense-subset theorems | NEW |
| Hypothesis 3.6 | `qr:hyp:BC` |  | Doc 2 `hyp:BC` |
| Hypothesis 3.7 | `qr:hyp:P` | Price's assertions with the constants read from the proofs | NEW |
| Remark 3.8 | `qr:rem:readings` | The relation to the text of \cite{Price} | NEW |
| Lemma 3.9 | `qr:lem:circum` | Circumcentre lemma | Doc 2 `lem:circum` |
| Theorem 3.10 | `qr:thm:B2` | Bounded box and bounded degree | Doc 2 `thm:B2` |
| Remark 3.11 | `qr:rem:B2` |  | Doc 2 `rem:B2` |
| Lemma 3.13 | `qr:lem:goelbox` | Goel's box is a dense subset of a model set | NEW |
| Theorem 4.1 | `qr:thm:A` | Norms in boxes | Doc 2 `thm:A` |
| Theorem 4.2 | `qr:thm:B` | Distances of model sets | Doc 2 `thm:B` |
| Theorem 4.3 | `qr:thm:C` | Only two CM fields have $c_K<1$ | Doc 2 `thm:C` |
| Lemma 4.4 | `qr:lem:31` |  | Doc 2 `lem:31` |
| Lemma 4.5 | `qr:lem:32` | Ramified symbols are Gr\"ossencharacters up to the angle | Doc 2 `lem:32` |
| Lemma 4.6 | `qr:lem:33` |  | Doc 2 `lem:33` |
| Lemma 4.7 | `qr:lem:34` | Weak convergence | Doc 2 `lem:34` |
| Lemma 4.8 | `qr:lem:35` | Tails | Doc 2 `lem:35` |
| Proposition 4.9 | `qr:prop:36` | Fixed direction | Doc 2 `prop:36` |
| Lemma 4.10 | `qr:lem:37` |  | Doc 2 `lem:37` |
| Lemma 4.11 | `qr:lem:38` |  | Doc 2 `lem:38` |
| Lemma 4.12 | `qr:lem:41` | Distances are norms | Doc 2 `lem:41` |
| Lemma 4.13 | `qr:lem:42` | Sandwich | Doc 2 `lem:42` |
| Remark 4.14 | `qr:rem:boxcount` | $D(M)$ versus the box count | Doc 2 `rem:boxcount` |
| Lemma 4.15 | `qr:lem:51` | Class number form | Doc 2 `lem:51` |
| Lemma 4.16 | `qr:lem:52` | Genus bound | Doc 2 `lem:52` |
| Lemma 4.17 | `qr:lem:53` |  | Doc 2 `lem:53` |
| Conjecture 4.19 | `qr:conj:zeta12` |  | Doc 2 `conj:zeta12` |
| Proposition 4.20 | `qr:prop:BM` | Brunn--Minkowski for the norm map | Doc 2 `prop:BM` |
| Lemma 4.21 | `qr:lem:localnorms` | Local norms | NEW |
| Theorem 4.22 | `qr:thm:PCM` | Equidistribution of norms | Doc 2 `thm:PCM` |
| Lemma 4.23 | `qr:lem:cell` | The measure of a cell | NEW |
| Lemma 4.24 | `qr:lem:localchar` | Local characters are Gr\"ossencharacters up to the angle | NEW |
| Lemma 4.25 | `qr:lem:Seps` | Dirichlet series with prescribed valuations | NEW |
| Proposition 4.26 | `qr:prop:onecell` | One cell, fixed direction | NEW |
| Remark 4.27 | `qr:rem:EQuse` |  | NEW |
| Remark 5.1 | `qr:thm:NCA` | The three constants of a field that is not CM | Doc 2 `thm:NCA` |
| Definition 5.2 | `qr:def:MSstar` |  | Doc 2 `def:MSstar` |
| Theorem 5.3 | `qr:thm:MSall` | Dense subsets of model sets, all fields | NEW |
| Corollary 5.4 | `qr:cor:MSstarCM` |  | Doc 2 `cor:MSstarCM` |
| Remark 5.5 | `qr:rem:quadraticMS` | The two quadratic fields | NEW |
| Theorem 5.6 | `qr:thm:gap` | The gap | NEW |
| Theorem 6.1 | `qr:thm:main` | Conditional main theorem | Doc 2 `thm:main` |
| Remark 6.2 | `qr:rem:mainremarks` |  | Doc 2 `rem:mainremarks` |
| Corollary 6.3 | `qr:cor:CMcase` | The CM case | Doc 2 `cor:CMcase` |
| Theorem 6.4 | `qr:thm:headline` | Theorem C | Doc 2 `thm:headline` |
| Remark 6.5 | `qr:rem:thresholds` | The numbers | Doc 2 `rem:thresholds` |
| Remark 6.6 | `qr:rem:lower` | A lower bound on the same hypothesis | Doc 2 `rem:lower` |
| Theorem 6.7 | `qr:thm:spectrum` | The constant of the field of a set with few distances | NEW |
| Theorem 6.8 | `qr:thm:goelmain` | Theorem D | NEW |
| Corollary 6.9 | `qr:cor:sharpconstant` | The sharp constant in the distinct distances problem | NEW |
| Remark 6.10 | `qr:rem:spectrum` | The spectrum of constants | NEW |
| Proposition 6.11 | `qr:prop:applies` | Large sets with at most $k$ distances have few distances | Doc 2 `prop:applies` |
| Corollary 6.12 | `qr:cor:extremizers` | Large sets with $g(k)$ points | Doc 2 `cor:extremizers` |
| Lemma 6.13 | `qr:lem:exactk` | Subsets of the triangular lattice with exactly $k$ distances | Doc 2 `lem:exactk` |
| Corollary 6.14 | `qr:cor:exactk` | Corollary E | Doc 2 `cor:exactk` |
| Remark 6.15 | `qr:rem:proportions` | The proportions | NEW |
| Hypothesis 3.12 | `qr:hyp:G` | Goel, Theorem 6.1 | NEW (quotation) |

(The automatic table misses a few statements whose optional title runs over two lines; they are
all from Doc 2 with the same label, except Hypothesis 3.12. Hypothesis 3.6 contains (A) of Doc 2 `hyp:A`. Remark 5.1 is new text
under the old label `thm:NCA`, see above.)

## NEW deductions (not in Doc 2; nobody but the writer has read them)

1. **Lemma 3.5 (`qr:lem:boxMS`)**: a box set of parameter T lies in M(M^{-1}a, R) with density
   delta' = e^{-T} M^{-d}. This is the paragraph "the box set is a dense subset of a model set" of
   the proof of Doc 2 Theorem 11.1, made a lemma. Low risk.
2. **Lemma 3.13 (`qr:lem:goelbox`)**: the set S of Goel's Theorem 6.1 lies in M(O_K, R) with all
   R_sigma = M_eps n^{1/d}; prod R_sigma = M_eps^d n; density delta' = (1-eps) M_eps^{-d}; it is a
   box in Price's sense with parameter T = max(log|disc K|, d log M_eps + log 2) (uses |S| >= n/2).
3. **Theorem 6.7 (`qr:thm:spectrum`)**, on Goel's Theorem 6.1: D(P) <= c n/sqrt(log 2n), n large,
   implies kappa_{K(P)} <= c. Proof: Step 1, K(P) = Goel's K, from Lemma 3.13(c) + Lemma 3.4
   (`qr:lem:boxfield`) + field robustness (|S| >= n/2 > 2D(P)); Step 2, finiteness of K_C gives
   eta with (1-eta)^2 kappa_K > c for the fields with kappa_K > c; apply Hypothesis G with
   eps = eta and MS*(K,(1-eta)kappa_K) (Theorem 5.3). Uses of Goel: only the statement of
   Theorem 6.1 with the finite list of Theorem 4.10. His Theorem 5.2 is NOT used.
4. **Theorem 6.8 (`qr:thm:goelmain`) = Theorem D**: c < c_square = 0.97303 gives K(P) = Q(sqrt-3);
   all but eps n points in a disc of Z[omega] with at most 9 M_eps^2 n lattice points; sharpness by
   Gaussian discs.
5. **Corollary 6.9 (`qr:cor:sharpconstant`)**, on Goel: (a) c < 1.066 leaves Q(sqrt-3), Q(i);
   (b) min_{|P|=n} D(P) = (c_tri + o(1)) n/sqrt(log n) (Conjecture 4.1 of Balaji et al.); upper
   bound by n points of the smallest lattice disc with at least n points; (c) g(k), g_=(k) =
   (1/c_tri + o(1)) k sqrt(log k).
6. **Corollary 6.14 (`qr:cor:exactk`) = Corollary E**, improved proportion: on Goel, every
   theta > c_tri/c_square = 0.72401 (Doc 2 had 0.805 on Price's assertions, kept as the second
   case). Sharpness of the proportion: Gaussian discs with at most k distances have
   (1/c_square + o(1)) k sqrt(log k) = (c_tri/c_square + o(1)) g(k) points (needs (c) of item 5,
   so the sharpness is also conditional on Goel). Corollary 6.12 (`qr:cor:extremizers`) is given
   in both versions as well. Proposition 6.11 (`qr:prop:applies`)(b) is restated for every
   theta > 0 with the constant c_tri/theta (Doc 2 had theta > c_tri and the conclusion
   D <= n/sqrt(log 2n)).
7. **Unified formula** (1.2) = (5.2): kappa_K = 2^{1-r} (2/pi)^e (3/pi)^s sqrt(|d_F| N d)
   sqrt(L(1,chi) E/(pi rho_F)) = 2^l 6^s m_K, equal to c_K for CM fields. **Theorem 5.3
   (`qr:thm:MSall`)**: MS*(K_0, kappa) holds for kappa < kappa_{K_0} and fails for kappa >
   kappa_{K_0}, all fields; the conversions of densities: CM, delta = delta' sqrt|d_K|/(2 pi)^g;
   not CM, vol B(R) = pi^{e+2s} 4^l prod R_sigma, covol(a) = 2^{-e-2s} sqrt|d_K| N a. **Theorem 5.6
   (`qr:thm:gap`)** collects the values for Q(sqrt-3), Q(i) (computed from the unified formula; the
   Euler products were evaluated numerically over p < 2*10^6: 0.7044984, 0.9730398), Theorem C of
   Doc 2 (CM) and `nc:thm:kappa` (not CM, kappa^2 >= 1.307).
8. **Section 4.7 (`qr:sub:EQ`), Theorem 4.22 (`qr:thm:PCM`) with a complete typeset proof.**
   Source: `journal/E-phase6-cm-periodic.md`, Sections 1 to 2.4, and Doc 2 Theorem 9.11(a). New in
   the typeset form: the statement is for one cell C(j, gamma) with prescribed valuations j and
   unit classes gamma mod (1 + p^k), ramified primes included; Lemmas 4.21 (local norms), 4.23
   (measure of a cell), 4.24 (local characters as Groessencharacters up to the angle), 4.25
   (Dirichlet series with prescribed valuations), Proposition 4.26 (one cell, fixed direction),
   then tails, approximation and uniformity through a unit subgroup U_k. The valuation vector is
   written \mathbf j and the local constant \varsigma(\mathbf j, T).
9. **Remark 6.10 (`qr:rem:spectrum`)**: on Goel, for every c only finitely many fields have
   kappa_K < c (every field with kappa_K < c is K(P) for arbitrarily large sets with
   D <= c n/sqrt(log 2n), by Theorem A, and then lies in K_{max(c,1)}). That the field of a
   balanced model set or diamond subset of K is K is deduced from Lemma 3.4; the sentence is brief.
10. **Remark 2.8 (`qr:rem:pentagon`)**, **Remark 5.5**, **Remark 6.15**, Remark 6.5 (numbers; the
   margin 1.38 = 1.307/0.9468), Remark 6.6 (lower bound 0.634 on Price's assertions, from Doc 2
   `rem:lower`, shortened).

## Macros used in part1.tex

From the Doc 2 preamble: `\R \C \Q \Z \fa \fb \fc \fd \fm \fn \fp \fP \fB \fJ \cO \cC \cD \cH \cL
\cQ \cW \Ram \Cl \Sq \vol \disc \im \re \ctri \conj`. From the shared preamble, not in Doc 2:
`\cN`. NEW: `\csq` = `c_{\square}`. Not used: `\status` and its shorthands, `\src`, `\cT`, `\Aut`,
`\Sym`, `\Gal`, `\Ext`. Packages used: amsmath, amssymb, amsthm, enumitem (labels of lists),
booktabs (the table), hyperref (`\texorpdfstring`, `\url`). Environments: theorem, proposition,
lemma, corollary, conjecture, hypothesis, definition, example, remark; equation, gather*,
multline*, align*, table, tabular.

## Open issues for the checker

1. **The proof of Theorem 4.22 (Section 4.7) is newly typeset and unread.** About nine pages. It
   is the input "EQ" of Part III. Check in particular Lemma 4.24 at ramified primes and the
   bookkeeping of the principal pairs in Proposition 4.26 (the sum over T of rho_T(gamma)
   varsigma(j,T)), and the uniformity in the radii.
2. **Section 6.2 (Theorems 6.7, 6.8, Corollary 6.9) is unread.** Points to check: (i) the
   quotation of Goel's Theorem 6.1 in Hypothesis 3.12 against `sources/goel-2612.04101v1.txt`
   (quantifiers: K_C finite and depending on C only; n_2 and M_eps depending on C and eps; the
   similarity direct; "at least (1-eps)n points"); (ii) in Step 1 of Theorem 6.7 the box of
   Definition 3.1 needs prod R_sigma <= |S| e^T N(a), which holds with T >= d log M_eps + log 2;
   (iii) the monotonicity step |S|/sqrt(log|S|) >= (1-eta) n/sqrt(log n).
3. **Goel's constants and reading (b).** Goel states c_B = 1/5 (Prop. 3.9) and c_* = 1/10 (proof
   of Thm 4.10), with "one may take". Remark 3.8 says that these are not optimised and neither
   confirm nor contradict our reading c_0 = 0.9 - o(1) of Price's proof. Theorem C depends on that
   reading; Theorem D and Corollary E (first case) do not.
4. Corollary E (i) is identified with the strong Erdos-Fishburn conjecture in the wording of
   secondary sources only; the paper says so in Sections 1, 6.3 and 7.
5. Section 8 says: every proof re-derived at least once by an independent instance, except the
   two items 1 and 2 above, which it names; Chevalley's formula verified numerically on 11,624
   fields that are not CM (journal, phase 19). If a checker reads items 1 and 2, that sentence of
   Section 8 can be updated.
6. The numbers in Section 6.3 after Proposition 6.11 (0.795, 0.789, ... for discs) and the table of
   Section 4 are copied from Doc 2 and were not recomputed in this phase.
7. Remark 6.2 (`qr:rem:mainremarks`) and Corollary 6.3 are kept from Doc 2 for the citations
   of Parts III and IV; with Theorem 5.3 available they are logically superseded by Theorem 6.4.
8. Section 7 says that Theorem B2 "was written before we saw Goel": true of Doc 2 (phase 3 to 8
   against Goel's posting); the integrator may prefer a more neutral wording.
9. Length: 50 pages in the standalone build, the upper end of the range asked for.
