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

## Revision after the referee report

Source: `sources/chatgpt-referee-report-2026-12-19.txt` (ChatGPT, OpenAI, 19 December 2026), treated
as a colleague's report; each point was checked before use. Edited: `hexagon/part1.tex` (outside
Sections 4.13 `qr:sub:EQ` and 6.2 `qr:sub:goelmain`, which another session reviews) and
`hexagon/part1-bib.tex`; new file `hexagon/anc/constants.py`. Statement numbers are those of the
standalone build of Part I after the revision (54 pages, no errors, no undefined `qr:` reference, no
overfull box).

### Owner's instructions
- Author in the front matter: Alon Amit only. Abstract: last sentences replaced ("The proofs were
  produced by an AI model, Claude Fable 5.2, and have been checked only by AI models; see the section
  AI Provenance"); constants in the abstract written as c_triangle, c_square with truncated decimals.
- Section 8 is now "AI Provenance" (labels `qr:sec:produced` and `qr:sec:provenance`): who produced
  the solution, the human contribution, the dates, the checks, the two contributions of ChatGPT
  (note \cite{astra}; referee report \cite{referee}) with the list of corrections made in Part I, no
  human verification. The sentence on the two subsections without a second reading sits between the
  comment lines `%%STATUS-OF-CHECKS` and `%%STATUS-OF-CHECKS-END`.
- Campaign history outside Section 8 removed: "each by two readers" (Remark 3.8), "written before we
  saw Goel" (Section 7.1), "communicated by A. Amit" (Sections 1.4, 7.1 and the bib item astra). No
  subjective probabilities, phase numbers or journal file names were present in Part I.

### Report points

| Report | Verified | Change in Part I |
|---|---|---|
| p.1 verdict, pp.8,10 constants | `anc/constants.py` run: lo/hi of both Euler products equal the report's integers; enclosures 0.70449843 < c_tri < 0.70449847, 0.97303977 < c_sq < 0.97303983 (pi by Machin, sqrt 3 by squaring, all in integers); 0.9 c_sq in (0.87573579, 0.87573585); c_tri/c_sq in (0.72401807, 0.7241); c_tri/0.805 < 0.87516 | New display (1.2) `qr:eq:enclosures`, cited in Theorem 5.6(a). Thresholds symbolic: Theorem 1.3 and Theorem 6.4 "c < 0.9 c_sq" (was c < 0.8757), with "in particular every c <= 0.8757"; Corollaries 1.5, 6.12, 6.14 on Hypothesis 3.6: "theta > c_tri/(0.9 c_sq) = 0.80446..., in particular theta >= 0.805" (the draft printed 0.80447, a rounding up; corrected); 0.7045/0.9730 used as values replaced by c_tri, c_sq with truncations; "0.724 g(k)" replaced. 0.97304 did not occur in Part I. 0.9262 does not occur in Part I. 1.066 is a proved lower bound (sqrt 1.138 = 1.0668), unchanged. |
| pp.1-2, point 1: Price dependence | Section numbers and the parameters a = delta/100, R = L^a, eta = a/10^5, cutoff 10 eta W, the three-range density hypothesis of Section 22 were located in `/tmp/price/src/89-proof.tex` (Sections 22, 25). The estimates themselves were not re-derived. | Hypothesis 3.6 `qr:hyp:P` is now one self-contained statement (P1), (P2), (P3) with all quantifiers; Hypothesis 3.7 `qr:hyp:BC` is kept as notation for the proofs. Remark 3.8 `qr:rem:readings` rewritten: the stated Assertions A, B, C do not give the constants; where the margins come from (Sections 18, 21; 25; 22 with the inequality (0.9 - o(1)) omega n^2 <= (1 + o(1)) omega |E| and the role of the leading coefficient one; 28 to 32); neither we nor the referee verified Price. |
| p.3: order of quantifiers | The proof of Theorem 3.10 already chose T_* before n; the constants of the report correspond to alpha = (1 - s) c_0. | "Order of the choices" paragraph in the proof of Theorem 3.10; in Theorem 6.1 the list L(T_*) (subfields of C, all embeddings) and the finite data for n_1^* are spelled out; proof of Theorem 6.4 starts from (6.1) `qr:eq:constants`: kappa_0 < c_sq, c/kappa_0 < alpha < c_0 < 0.9, c/alpha < theta < 1, c < c_1 < 1, with the report's numerical example. M = lcm(1..floor e^{T_*}) and "a real box field is impossible" were already in Lemma 3.5 and Theorem 6.1. |
| p.8: second paragraph of the main theorem | The report's choice max(c', c/kappa) < alpha < c_0 < 0.9 works for every c' < 0.9. | Theorems 1.3 and 6.4: "for every c' < 0.9" (was c/c_sq < c' < 0.9; the old statement is the special case). Remark 6.6 adjusted. |
| point 2, p.5: which dense-subset theorem | `nc:thm:main` is stated for every signature. In Part III, Input EQ (`qr:thm:PCM`(a)) is used only in Lemma `cm:lem:T`, which is not among the lemmas that Part IV imports (list in `nc:sub:status`); Part IV has its own count `nc:thm:EQ`. The density conversion delta = delta' sqrt|d_K| (2 pi)^{-e-2s} 4^{-l} reduces to the CM conversion at l = s = 0. | Proof of Theorem 5.3 `qr:thm:MSall` now cites `nc:thm:main` for all signatures and gives Part III as a second proof for CM fields. Section 1.4 `qr:sub:depends` has a five-item account of the dependence (Part IV all fields; Part III second proof, the only user of Section 4.13; Part II third proof for the two quadratic fields; sharpness; gap). Section 1.3 and the text before Theorem 6.4 adjusted. |
| p.4: Theorem 9.11(a) false as stated | Not examined here: it concerns `qr:sub:EQ`, reserved for the other session. | None. With the change above no rigidity theorem depends on Section 4.13. |
| p.7: shorter separation argument | Verified in full: h^- >= Q 2^{r-1} (if Q = 2, N(eps) is not a square in U, so the unit index in Chevalley's formula is at most 2^g/Q); residue bound = Lemma `nc:lem:residue` of Part IV; inequality c_K^2 >= (48/pi^2)^g T J/(pi w); numbers 2.034, 5.936, 4.330 for g = 3, 4, 5 and monotone after; table for g = 2 (1.2548 for w <= 10, 1.0195 for w = 12; 2 ramified in Q(sqrt 2), 2 inert in Q(sqrt 5), 2 and 3 ramified and 5 inert in Q(sqrt 3)). | New Remark 4.19 `qr:rem:shortgap` with (4.7) `qr:eq:shortgap`. It gives c_K > 1, not 1.066; Theorem 4.3 is unchanged. Corollary 5.4 cites it as an alternative. "0.9262 -> 0.92625": the computation is in Part IV only, which already has 0.92625. |
| p.8: exact k versus at most k | Lemma 6.13 compared with the report's summary step by step (caps, rotation by a unit, rounding 1/sqrt 3, rectangle 8 by 8 sqrt R, 104 sqrt R, points y and w_t, margin eps R/4 >= 4 + 104 sqrt(3R), area loss): agreement, no change needed. Guth-Katz: the monotonicity of sqrt(log 2t)/t for t >= 1 gives the bound directly. | g_= and g_<= from Section 1.1 on (the reserved Section 6.2 still writes g(k); Section 1.1 says that a bare g means g_<=). Proposition 6.11(b) restated for a general function gamma and reproved without Guth-Katz; Corollary 6.14 uses it with gamma = g_=. Section 6.4: new items (no explicit threshold; no classification; no proof of g_= = g_<=; c = c_sq undecided). Remark 6.15(2): retention above 0.8994 needed for 0.805. |
| p.8: Erdos-Fishburn p.115 | Not verifiable here (paper not available). | Sections 1.1, 6.3, 7.1 say that the report states this and that we have not seen the paper. |
| p.9 item 1: geometric mean | Concerns Part IV. | One clause in Section 8 only. |
| p.9 item 2: retuning of Price Section 25 | Not verified. | One sentence in Remark 3.8, as a suggestion of the referee that we did not verify and do not use; Goel's theorem gives the same conclusion. The old sentence "a larger choice [of the constant 10] would give c_0 closer to 1" was removed, since the report points out that the cutoff is tied to other parameters. |
| p.10: two unrelated edits | Condition (T) and the automorphism discussion of QR Sections 5 are not in Part I. Section 2.2 defines the normalized Heron number with squared sides relative to a unit segment, which is the normalization the report asks for. | None. |
| point 4: history and probabilities | See "Owner's instructions". | Section 8 rewritten. |
| pp.5-6: NC Sections 3 to 10, measure correction | Parts II to IV. | None here. |

### Not adopted
- The retuning of Price's Section 25 (p.9 item 2) as a result: unverified, mentioned only.
- No change to the bound 1.066 of Theorem 4.3: the shorter argument gives only c_K > 1 at g = 2,
  w = 12, so both are kept.

### For Parts II to IV (not edited here)
- `part3.tex` line 1859 has "c_{K_0} >= 0.97304" (rounded up; should be c_square or 0.9730), and
  line 82 has "0.97304..." as a truncation (should be 0.97303...). `part2.tex` line 2638 has
  c_{Z[i]} = 0.973040 (a rounding; harmless if marked as rounded).
- Part IV presents itself as the part for fields that are not CM, while Theorem `nc:thm:main` is
  stated for every signature and Part I now relies on that for CM fields too. Its opening should say
  that the proof covers l = s = 0.
- Section 6.2 (reserved) still writes g(k) for g_<=(k).
