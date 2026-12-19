# W, phase 21: merging dense-subsets, dense-subsets-cm, dense-subsets-nc into Parts II, III, IV

Technical editor's journal. Date: 19 December 2026.

## 1. What was made

In `arithmetic-rigidity/hexagon/`:

| file | content |
|---|---|
| `preamble.tex` | unified preamble (packages, theorem environments, macros) |
| `part2.tex` | Part II, from `paper/dense-subsets.tex` (labels `ds:`) |
| `part3.tex` | Part III, from `paper/dense-subsets-cm.tex` (labels `cm:`) |
| `part4.tex` | Part IV, from `paper/dense-subsets-nc.tex` (labels `nc:`) |
| `parts-bib.tex` | merged bibliography of Parts II to IV (41 items) |
| `master.tex` | assembly with placeholder front matter; `master.pdf` is the test compilation |
| `QR-labels-needed.txt` | the `qr:` labels that Part I must define (written early for the Part I writer) |
| `tools/` | the scripts and their inputs, see below |

The parts are generated. Do not edit `part2.tex`, `part3.tex`, `part4.tex` by hand: change
`tools/edits-<p>.txt` or `tools/opening-<p>.tex` and rerun.

To rerun everything:

```
sh hexagon/tools/compile_sources.sh      # scratch compilation of the four sources in /tmp/merge (for the .aux files)
python3 hexagon/tools/merge.py           # writes part2.tex, part3.tex, part4.tex, tools/merge-report.txt, tools/edit-log-*.md
python3 hexagon/tools/build_bib.py       # writes parts-bib.tex
python3 hexagon/tools/verify.py          # writes tools/verify-report.txt; exit status 1 if a difference is not explained
python3 hexagon/tools/write_journal.py   # writes this file
cd hexagon && latexmk -pdf -interaction=nonstopmode master.tex
python3 hexagon/tools/flatten.py         # writes hexagon/arithmetic-rigidity.tex from master.tex
```

`tools/`: `merge.py` (the pipeline), `auxmap.py` (number to label maps from the `.aux` files),
`edits-ds.txt`, `edits-cm.txt`, `edits-nc.txt` (the hand edits, each an exact old text and its new text;
the script stops if an old text does not match exactly once), `opening-*.tex` (opening paragraphs),
`build_bib.py`, `verify.py`, `flatten.py`, `write_journal.py`, `journal-head.md`, `part1-stub.tex`,
`compile_sources.sh`, and the reports.

## 2. Preamble

Packages: the four sources load the same list; it is kept unchanged.

Theorem environments, one counter, numbered by section:

| environment | printed name | style | used in the source of |
|---|---|---|---|
| theorem, proposition, lemma, corollary | | plain | all four |
| conjecture | Conjecture | plain | QR, DS |
| hypothesis | Hypothesis | plain | QR |
| definition | Definition | definition | all four |
| example | Example | definition | QR, DS |
| computation | Computation | definition | QR |
| statement | Statement | definition | QR. DS defined `draftclaim` (printed "Statement") in its body; both uses are removed by hand edits, so Parts II to IV do not use it |
| inputthm | Input | definition | DSCM (Inputs 14.1 and 14.2 of the test compilation). Not in the list given to me; kept because Part IV cites "Inputs" of Part III by that name |
| remark | Remark | remark | all four |

Macro conflicts. The union of the four preambles has 95 names. Exactly one name is defined differently
in two papers:

- `\E`: `\mathbb E` in dense-subsets and dense-subsets-cm, `\operatorname{\mathsf{Ex}}` in dense-subsets-nc.
  Resolution: `\E` keeps the meaning `\mathbb E` (Parts II, III; quadratic-rigidity.tex does not define `\E`);
  Part IV uses `\ncE`, substituted in its body (9 places).

Not carried over: `\status`, `\Srev`, `\Snrev`, `\Scond`, `\Scomp`, `\Sheur`, `\Sconj`, `\Squoted`, `\src`
(QR; Part I writer's business), `\tbc` (DSCM), `\mem` (DSNC), `\gapbox`, `\placeholder` (DS, never used).
The three sources of Parts II to IV contain no `\status{...}`; the script deletes it if it meets one.
`preamble.tex` also defines `\ifpartonebib` (see the bibliography).

## 3. Mechanical rules (tools/merge.py)

1. Body = text after `\tableofcontents` and before the bibliography; title, abstract, table of contents and
   bibliography are dropped. The abstract is rewritten as the opening paragraph of the part.
2. Hand edits (section 9 below).
3. `\tbc` (6 in Part III) and `\mem` (10 in Part IV) are deleted with the space before them. They marked
   theorem numbers in books and classical theorems as not checked at the source. The information is kept as
   neutral sentences: in Part III in the subsection "Inputs and classical theorems", in Part IV in the
   subsection "Transferred statements and classical theorems" and in the first sentence of "Cited theorems".
4. `\appendix` deleted (dense-subsets has one appendix; it is now Section 12 of the test compilation), and
   `Appendix~\ref` becomes `Section~\ref`.
5. `\E` to `\ncE` in Part IV.
6. Every key of `\label`, `\ref`, `\eqref`, `\pageref`, `\autoref`, `\nameref`, `\cref`, `\Cref`, `\hyperref[..]`
   gets the prefix `ds:`, `cm:` or `nc:`.
7. Citations of the companion papers (keys `QR`, `doc2` = QR in dense-subsets, `DS`, `DSCM`, `DSNC`):
   - without a locator: `Part~\ref{part:I}` etc.;
   - with a locator: each number after Theorem, Lemma, Proposition, Corollary, Definition, Remark, Input (singular
     or plural) is looked up among the theorem-counter labels of the cited paper's `.aux`, each number after
     Section among its section labels, each `(a.b)` among its equation labels, and replaced by `\ref` or `\eqref`
     of the prefixed label. "Step 2", "case (i)", "(a)" are kept as text.
   - when the citation followed a noun ("the block sieve [DSCM, Lemmas 4.1 to 4.3]", "for every other CM field
     [QR, Theorem 7.3]") it is put in parentheses; after a preposition or a verb it is read in line. The list of
     nouns is `PAREN_AFTER` in the script (13 citations).
8. Bibliography keys: `odoni-module` to `odoni2`, `odoni-relative` to `odoni3` (the keys of quadratic-rigidity.tex).
9. `\part{...}\label{part:II}` (III, IV) and the opening paragraph are put in front.

The sections of each paper stay sections (numbered continuously through the paper by default).
"Notes for a referee" in DSCM and DSNC: the subsection "Where to look first" is deleted, the subsection
"Numerical sanity checks" becomes a section "Numerical checks".

## 4. Citations that could not be resolved mechanically

- `\cite[Section~7.2]{DSCM}` (three times in Part IV): the subsection "The compactness argument" of
  dense-subsets-cm had no label. A hand edit adds `\label{sub:compact}` there, and the map gets the entry by
  hand (`EXTRA` in merge.py).
- Numbers of [DSCM] quoted in Part IV without `\cite`: "Lemma 4.3", "Lemma 4.6", "Lemma 4.7" (proof of
  Lemma nc:lem:R) and "Input 2.1" (proof of Lemma nc:lem:X). Hand edits turn them into `\cite[...]{DSCM}`, which
  the script then resolves (cm:lem:splitsieve, cm:lem:onelattice, cm:lem:dich, cm:in:A).
- "Statement 10.4 ($\MSCM$) of [QR]" in Section cm:sec:cons: reworded by hand without the number (it is the
  statement that Theorem cm:thm:main proves), so that Part I need not keep that statement.
- `\cite{QR,DSCM}` (one, Part IV): resolved by the script as "Part I and Part III".
- All other locators resolved mechanically; the full table was printed and read. Every
  label found has the kind that the citation names (lem: for Lemma, and so on).
- Text that referred to places by plain numbers ("Sections 1 to 5", "Sections 6 to 12", "Theorems 15.1, 15.2
  of the note") occurred only in passages about the production process and went with them.

## 5. Bibliography (parts-bib.tex)

One list, 41 items, alphabetical by key, all cited. Removed: DS, DSCM, DSNC, QR, doc2. Kept: `astra` (the note
of ChatGPT-Astra, as cited in dense-subsets). `hooley` was in the bibliography of dense-subsets-cm but never
cited; a hand edit adds `\cite{hooley}` where the Brun--Hooley sieve is introduced. `hecke`: the fuller entry
of DSCM and DSNC (parts I and II of Hecke's paper) is used; quadratic-rigidity.tex has part II only.
30 of the 41 keys are also in the bibliography of quadratic-rigidity.tex: astra, balaji, bernays,
bjorklund-bulinski, chevalley, croot, delange, erdos-fishburn, erdos-hall, fkw, fish, goswami-liu, gras,
guth-katz, hall-tenenbaum, hecke, iwaniec-kowalski, katai-kornyei, kemnitz, lang-ant, lang-cyc, magyar,
moree-osburn, narkiewicz, neukirch, odoni2, odoni3, price, skinner, tenenbaum. In `parts-bib.tex` these are
wrapped in `\ifpartonebib\else ... \fi`; `master.tex` sets `\partonebibtrue` when `part1-bib.tex` exists, so
that each key is defined once. New keys (not in quadratic-rigidity.tex): bsz, erdos46, gardner, hooley, katai,
landau, lll, prachar, rosen, shanks-schmid, stark. The remarks "(Reference quoted from memory.)" at single
items were removed from the items; the list of the items concerned is in a comment at the head of
`parts-bib.tex`. If Part I's writer changes a key, change `BIBKEYS` in merge.py and the key in build_bib.py.

## 5a. Compilation

`latexmk -pdf -interaction=nonstopmode master.tex` in `hexagon/`, with `tools/part1-stub.tex` in place of
Part I (`hexagon/part1.tex` did not exist yet): no LaTeX error, 126 pages, no multiply defined label, no
undefined citation. Undefined references: only the 13 `qr:` labels of section 6 (41 uses). In a scratch copy
with a dummy Part I that defines these 13 labels and with the bibliography of quadratic-rigidity.tex as
`part1-bib.tex`, the compilation has no undefined reference, no undefined citation and no duplicate.
The output of `tools/flatten.py` was compiled in a scratch folder: same 126 pages, no error.
Numbering in the test PDF: Part II is Sections 2 to 12 (Main Theorem = Theorem 2.1), Part III Sections 13 to
21 (Theorem 13.1, Inputs 14.1 and 14.2), Part IV Sections 22 to 34 (Theorem 22.1). Tables are numbered
through the paper. A few small overfull boxes come from the sources.

## 5b. Points for the final integrator

- Part II, Section ds:sec:EF, and Parts III and IV now say that MS* is proved for all fields (Parts II to IV)
  and that the conditional theorem is Theorem qr:thm:main of Part I. The restated conditional theorem of
  dense-subsets (Statement st:EF) and its proof draft for CM fields (Statement st:MSCM) are removed; Part I
  should state the conditional theorem and should not present MS* for CM or non-CM fields as open.
- Input cm:in:EQ of Part III is Theorem qr:thm:PCM(a) of Part I, whose proof was "in the notes, not reproduced"
  in quadratic-rigidity.tex. Part III now adds that for CM fields both inputs are contained in Theorem nc:thm:EQ
  of Part IV (this is what the first paragraph of Section nc:sec:EQ says). The integrator should make sure Part I
  says the same thing about that proof.
- Remarks that classical theorems were quoted without a check at the source are kept (Part II: subsection
  "External theorems and numerical evidence" and "Texts that were not consulted"; Part III: "Inputs and classical
  theorems"; Part IV: "Transferred statements and classical theorems", "Cited theorems", items (Ch) and (Xi)).
- The numerical sections still name scripts by their paths in the code folder (for example `R/phase9/checks.py`,
  `code/R/phase17/`). These are file names, kept on purpose. Part II says the code is "in the folder
  arithmetic-rigidity/code/ of the repository that accompanies this paper": add the URL or tag in the front
  matter if wanted.
- "We" now stands where the sources said "the referee", "the auditor", "an AI agent" for computations and checks
  that were made (the paper's authors include Claude).
- `master.tex` has a placeholder abstract and the date of the sources.

## 6. Labels of Part I that Parts II to IV reference

Part I must define each of these (the label of `paper/quadratic-rigidity.tex` with the prefix `qr:`,
and `\label{part:I}` on its `\part`). Locations are lines of the generated files.

- `part:I`: hand edit in part2.tex; hand edit in part3.tex; hand edit in part4.tex; whole part (part2.tex line~2177); whole part (part2.tex line~2398); whole part (part2.tex line~2404); whole part (part2.tex line~2434); whole part (part3.tex line~232); whole part (part3.tex line~42); whole part (part3.tex line~69); whole part (part4.tex line~106); whole part (part4.tex line~108); whole part (part4.tex line~568)
- `qr:cor:CMcase`: thm 11.3 (part3.tex line~1851)
- `qr:def:MSstar`: hand edit in part4.tex; thm 10.1 (part3.tex line~1835); thm 10.1 (part3.tex line~54); thm 10.1 (part4.tex line~139); thm 10.1 (part4.tex line~3644)
- `qr:eq:mK`: eq 12.1 (part4.tex line~57)
- `qr:rem:mainremarks`: thm 11.2 (part3.tex line~1850)
- `qr:sec:main`: sec 11 (part3.tex line~1845); sec 11 (part3.tex line~1847)
- `qr:sec:modelsets`: sec 7 (part3.tex line~1817); sec 7 (part3.tex line~73); sec 7 (part3.tex line~77); sec 7 (part4.tex line~564)
- `qr:sub:cited`: sec 7.3 (part3.tex line~277)
- `qr:thm:A`: thm 7.1 (part3.tex line~1815); thm 7.1 (part3.tex line~22); thm 7.1 (part3.tex line~252); thm 7.1 (part3.tex line~71)
- `qr:thm:B`: thm 7.2 (part2.tex line~2141); thm 7.2 (part3.tex line~22); thm 7.2 (part3.tex line~25); thm 7.2 (part3.tex line~48)
- `qr:thm:C`: thm 7.3 (part2.tex line~2141); thm 7.3 (part2.tex line~2432); thm 7.3 (part3.tex line~1841); thm 7.3 (part3.tex line~27); thm 7.3 (part3.tex line~55); thm 7.3 (part3.tex line~89)
- `qr:thm:NCA`: thm 12.5 (part4.tex line~641)
- `qr:thm:PCM`: thm 9.11 (part3.tex line~268); thm 9.11 (part3.tex line~74)
- `qr:thm:main`: hand edit in part3.tex; thm 11.1 (part2.tex line~2397); thm 11.1 (part2.tex line~2424); thm 11.1 (part3.tex line~1856); thm 11.1 (part3.tex line~1863); thm 11.1 (part3.tex line~58); thm 11.1 (part3.tex line~62); thm 11.1 (part4.tex line~167); thm 11.1 (part4.tex line~173)

## 7. Report of tools/merge.py (without the list of leftover candidates)

```
== ds dense-subsets.tex body chars 161849
hand edits: 44
\status blocks removed: 0
\tbc removed: 0
\mem removed: 0
\appendix removed: 1
Appendix~\ref -> Section~\ref: 4
label/ref keys prefixed: 402
companion citations: whole paper 4, with locator 4 (of these 0 put in parentheses)
== cm dense-subsets-cm.tex body chars 109609
hand edits: 15
\status blocks removed: 0
\tbc removed: 6
\mem removed: 0
\appendix removed: 0
Appendix~\ref -> Section~\ref: 0
label/ref keys prefixed: 240
companion citations: whole paper 6, with locator 36 (of these 4 put in parentheses)
== nc dense-subsets-nc.tex body chars 230999
hand edits: 41
\status blocks removed: 0
\tbc removed: 0
\mem removed: 10
\appendix removed: 0
Appendix~\ref -> Section~\ref: 0
rename \E -> \ncE 9
label/ref keys prefixed: 534
companion citations: whole paper 21, with locator 78 (of these 10 put in parentheses)
== unresolved
== qr labels needed

```

Leftover candidates that the script prints for a human look (literal numbers, process words). All were
read; those that remain are citations of outside works by number, numerical constants in parentheses,
names of code folders such as `R/phase9/`, and the neutral remarks on sources:

```
LEFT [literal statement number] part2.tex:243: ...ma of sieve theory in the form of \cite[Lemma~6.3]{iwaniec-kowalski}; the inequality of H...
LEFT [literal statement number] part2.tex:278: ...30$ and $0.7045$), and conjecture \cite[Conjecture~4.1]{balaji} that $c_{\Z[\omega]}\,n/\sqrt{...
LEFT [literal statement number] part2.tex:1386: ...ma of sieve theory in the form of \cite[Lemma~6.3]{iwaniec-kowalski}: \emph{for $\kappa_0...
LEFT [literal section number] part2.tex:60: ...charo, Phillips, Rice and Tsegaye \cite[Section~4.3]{balaji}, who conjecture that $c_{\Z[...
LEFT [process word] part2.tex:294: ...lues of binary quadratic forms; we know this paper by its title and bibliographic record o...
LEFT [process word] part2.tex:356: ... arguments adapt sections of a parallel draft of its own project and that it makes no...
LEFT [process word] part2.tex:358: ...h their source; they are not results of this paper, and the proof of Theorem~\ref{ds:thm:m...
LEFT [process word] part2.tex:2305: ...:sec:NK}. \emph{They are not results of this paper.} We do not reproduce the proofs. The n...
LEFT [process word] part2.tex:2472: ...de/} of the repository that accompanies this paper; every number quoted in this part is pr...
LEFT [process word] part2.tex:2597: ...ked on $400$ random cases (\texttt{R/p7/audit\_tests.py}).  \begin{table}[ht] \center...
LEFT [process word] part2.tex:2636: ...tion{Further checks}  Scripts \texttt{R/phase9/checks.py} and \texttt{R/phase9/eisenst...
LEFT [process word] part2.tex:2636: ...exttt{R/phase9/checks.py} and \texttt{R/phase9/eisenstein\_checks.py}, with logs of th...
LEFT [literal statement number] part3.tex:269: ...ced basis has $C_n=2^{n(n-1)/4}$, \cite[Proposition~1.6]{lll}). \item[(BM)] The Brunn--Minkowsk...
LEFT [literal statement number] part4.tex:577: ...ey \cite{chevalley}; Lang \cite[Ch.~13, Lemma~4.1]{lang-cyc}; Gras \cite{gras}. \emph{The...
LEFT [process word] part4.tex:2256: ...tion}  Parts (b) and (c) are due to the referee report \cite{chatgpt-report}, which obs...
LEFT [process word] part4.tex:3715: ...conditions.} A script in \texttt{code/N/phase13/} (\texttt{eq\_check.gp}, log \texttt{e...
LEFT [process word] part4.tex:3804: ...(c) (scripts and logs in \texttt{code/R/phase16/}). In $\R^2$: an optimiser over pairs ...
LEFT [process word] part4.tex:3820: ...30$ (scripts and logs in \texttt{code/R/phase17/}): the group $U^1$, the lattice $\Lamb...
LEFT [process word] part4.tex:3841: ... CM (scripts and logs in \texttt{code/R/phase19/}: \texttt{chev.gp}, \texttt{scan.gp}, ...
```

## 8. Report of tools/verify.py

```
== part2.tex: 2727 source lines, 2631 generated lines, 64 differing hunks, 44 hand edits, 44 edits seen in the diff, 0 hunks not explained
   mathematics: 3246 pieces in the generated body, 14 not verbatim in the source
     (in the new text of a hand edit) \begin{equation}\label{eq:cO} D\sim c_{\cO}\,\frac{n}{\sqrt{\log n}},\qquad c_{\cO}=\frac{4A_{\cO}}{\pi}\,b_{\cO},\qquad c_{\Z[i]}=0.97303\ldots,\quad c_{\Z[\om
     (in the new text of a hand edit) $c_{\Z[\omega]}\,n/\sqrt{\log n}$
     (in the new text of a hand edit) $c_{\Z[i]}$
     (in the new text of a hand edit) $c_{\Z[\omega]}$
     (in the new text of a hand edit) $c_{\Z[\omega]}\,n/\sqrt{\log n}$
     (in the new text of a hand edit) \[ \cN(4R_j^2)\sim\frac{4b_{\Z[\omega]}R_j^2}{\sqrt{\log4R_j^2}},\qquad \frac{4b_{\Z[\omega]}}{2\pi/\sqrt3}=\frac{2\sqrt3\,b_{\Z[\omega]}}{\pi}=c_{\Z[\omega]}=0
     (in the new text of a hand edit) $0.70449\ldots$
     (in the new text of a hand edit) $0.97303\ldots$
     (in the new text of a hand edit) $M_R$
     (in the new text of a hand edit) $\kappa_0<c_{\Q(i)}=0.97303\ldots$
     (in the new text of a hand edit) $c_{\kk}\ge c_{\Q(i)}$
     (in the new text of a hand edit) $c<0.9\,c_{\Q(i)}=0.87573\ldots$
     (in the new text of a hand edit) $c_{\Q(\sqrt{-3})}=0.70449\ldots$
     (in the new text of a hand edit) $c_{\Q(i)}$
   opening paragraph: 18 pieces of mathematics, 1 not verbatim in the source (abstract)
     $c_{\Z[\omega]}=0.70449\ldots$
== part3.tex: 1975 source lines, 1882 generated lines, 22 differing hunks, 15 hand edits, 15 edits seen in the diff, 0 hunks not explained
   mathematics: 2224 pieces in the generated body, 5 not verbatim in the source
     (in the new text of a hand edit) $c_{\Q(\sqrt{-3})}=0.70449\ldots$
     (in the new text of a hand edit) $c_{\Q(i)}=0.97303\ldots$
     (in the new text of a hand edit) $\kappa_0<c_{\Q(i)}=0.97303\ldots$
     (in the new text of a hand edit) $c_{\Q(\sqrt{-3})}/0.9=0.78277\ldots$
     (in the new text of a hand edit) $c_{K_0}\ge c_{\Q(i)}$
   opening paragraph: 28 pieces of mathematics, 1 not verbatim in the source (abstract)
     $\kappa_0<c_{\Q(i)}=0.97303\ldots$
== part4.tex: 4019 source lines, 3863 generated lines, 48 differing hunks, 41 hand edits, 40 edits seen in the diff, 0 hunks not explained
   edits not seen as a hunk of their own (no line-level difference): [35]
   mathematics: 4500 pieces in the generated body, 52 not verbatim in the source
     (in the new text of a hand edit) $\sum_{p\le y}1/p=\log\log y+B+O(1/\log y)$
     (in the new text of a hand edit) $B$
     (in the new text of a hand edit) $O(1/\log y)$
     (in the new text of a hand edit) $O(1)$
     (in the new text of a hand edit) $w_0$
     (in the new text of a hand edit) $\sum_{w\le p\le w^2}1/p+6/\sqrt w\le1$
     (in the new text of a hand edit) $w\ge w_0$
     (in the new text of a hand edit) $\log2<1$
     (in the new text of a hand edit) $w\to\infty$
     (in the new text of a hand edit) $\cD=\prod_\rho(0,1]$
     (in the new text of a hand edit) $X_\rho(R)$
     (in the new text of a hand edit) $\Omega=\hnM$
     (in the new text of a hand edit) $\covol(\fn_0)=\sqrt{|d_F|}\,N\fa$
     (in the new text of a hand edit) $R=\epsilon R'$
     (in the new text of a hand edit) $N(\epsilon)$
     (in the new text of a hand edit) $X_\rho(R')$
     (in the new text of a hand edit) $X_\rho(R)$
     (in the new text of a hand edit) $N(\epsilon)\Omega$
     (in the new text of a hand edit) $N(\epsilon)\Omega$
     (in the new text of a hand edit) $\sn_M(N(\epsilon)\Omega)=\sn_M(\Omega)$
     (in the new text of a hand edit) $N(\epsilon)$
     (in the new text of a hand edit) $M^j\hnM$
     (in the new text of a hand edit) $j\ge1$
     (in the new text of a hand edit) $N(\epsilon)\Omega$
     (in the new text of a hand edit) $N(\epsilon)$
     (in the new text of a hand edit) $M^j$
     (in the new text of a hand edit) $N(\epsilon)\Omega$
     (in the new text of a hand edit) $\Leb\{|w-w'|^2:\ w\in W,\ w'\in W'\}\ge\frac4\pi\sqrt{|W|\,|W'|}$
     (in the new text of a hand edit) $\Leb\{(x-x')(y-y'):\ (x,y)\in W,\ (x',y')\in W'\}\ge\sqrt{|W|\,|W'|}$
     (in the new text of a hand edit) $\{(z_1-z'_1)(z_2-z'_2):\ z\in W,\ z'\in W'\}$
     (in the new text of a hand edit) $\frac6\pi\sqrt{|W|\,|W'|}$
     (in the new text of a hand edit) $\min(|W|,|W'|)\le\sqrt{|W|\,|W'|}$
     (in the new text of a hand edit) $A=|W|$
     (in the new text of a hand edit) $B=|W'|$
     (in the new text of a hand edit) $\frac1\pi(\sqrt A+\sqrt B)^2\ge\frac4\pi\sqrt{AB}$
     (in the new text of a hand edit) $\lambda=h_a/h_b$
     (in the new text of a hand edit) $A+\lambda B\le2M$
     (in the new text of a hand edit) \[ A+\lambda B\ \le\ 2M\,\frac{\lambda x}{1-\lambda}\qquad(\lambda=e^{-x}<1,\ x>0). \]
     (in the new text of a hand edit) $A+\lambda B\ge2\sqrt{\lambda AB}$
     (in the new text of a hand edit) $\sqrt{AB}\le M$
     (in the new text of a hand edit) \[ \sqrt{AB}\ \le\ M\,\frac{x\sqrt\lambda}{1-\lambda}=M\,\frac{x}{e^{x/2}-e^{-x/2}} =M\,\frac{x/2}{\sinh(x/2)}\ <\ M \]
     (in the new text of a hand edit) $\kappa=q_b/q_a$
     (in the new text of a hand edit) $c^2=\pi M$
     (in the new text of a hand edit) $A+\kappa^{-4}B\le c^2I(\kappa)$
     (in the new text of a hand edit) $A+\kappa^{-4}B\ge2\kappa^{-2}\sqrt{AB}$
     (in the new text of a hand edit) $I(1)=\frac13$
     (in the new text of a hand edit) $2\sqrt{AB}\le\pi M/3$
     (in the new text of a hand edit) $\kappa=e^{-x}<1$
     (in the new text of a hand edit) \[ 2e^{2x}\sqrt{AB}\ \le\ \pi M\,\frac{e^{2x}(x\cosh x-\sinh x)}{\sinh^3x},\qquad \sqrt{AB}\ \le\ \frac{\pi M}2\cdot\frac{x\cosh x-\sinh x}{\sinh^3x}\ <\ \frac{
     (in the new text of a hand edit) $M\ge\frac6\pi\sqrt{AB}$
     (in the new text of a hand edit) $(\mathsf D\times\Gamma_f)\kappa(u)$
     (in the new text of a hand edit) $0.9730^2=0.946729<0.94673$
   opening paragraph: 42 pieces of mathematics, 0 not verbatim in the source (abstract)
```

## 9. Every hand edit, with before and after

The texts are those of the source files (before label prefixing and citation resolution). `\XREF{..}` in a
new text is a reference to a label of another part and becomes `\ref{..}`; `\cite[..]{QR}` and the like in a
new text are resolved by the script like the citations of the source.

### Hand edits applied to paper/dense-subsets.tex (source text before label prefixing)

#### ds-1. "this paper" -> "this part" (main result)

Before:

```latex
directions) are further candidates. The main result of this paper is that no subset of
```

After:

```latex
directions) are further candidates. The main result of this part is that no subset of
```

#### ds-2. Subsection "Status of the results" replaced by a neutral account of the external theorems (kept: the remark that they were not checked at the source) and of the numerical evidence

Before:

```latex
\subsection{Status of the results}\label{sec:status}

This paper is a draft, and the reader should know exactly how much checking stands behind
it.

\begin{itemize}[leftmargin=2em]
\item \emph{How it was produced.} The statements were found, the proofs written and the
audits carried out within about one day (18 and 19 December 2026) by AI agents (Claude,
Anthropic) working under the direction of the first author. No human has yet verified the
proofs line by line.
\item \emph{Independent audits of the working notes.} Each part of the proof for $\Z[i]$
was audited once, in the form of the working notes, by an agent that had not written it
and that first attempted its own derivation. One reviewer audited the norm Kneser
inequality, its archimedean form, the local-global theorem and the theorem on periodic
sets (Sections~\ref{sec:NK} and~\ref{sec:LG}); that audit found the error in the original
equality statement that is corrected in Proposition~\ref{prop:equality}. A second
reviewer audited Theorem~\ref{thm:introE} and Lemma~\ref{lem:R} (Section~\ref{sec:E}). A
third audited the structural half: the reduction, Proposition~\ref{prop:F},
Proposition~\ref{prop:N} and the proof of the Main Theorem given
Theorem~\ref{thm:introE} (Sections~\ref{sec:red}, \ref{sec:F} and~\ref{sec:proof}). The
corrections they listed are incorporated here. Those audits covered $\Z[\omega]$ only for
Sections~\ref{sec:NK} and~\ref{sec:LG}.
\item \emph{One referee pass over this text.} The present text, which is a rewriting of
the working notes, was then read once from beginning to end by a further agent acting as
referee, who rederived the proofs line by line. That pass included the three parts that
no earlier audit had covered: the bound for the exceptional set in
Theorem~\ref{thm:LG}(b), the bookkeeping at the ramified prime in
Lemma~\ref{lem:normsAP}, and the list of changes for the Eisenstein integers in
Section~\ref{sec:eis}. It found no gap in the proofs of the statements listed as proved
below. It corrected one numerical statement in Remark~\ref{rem:Enecessary}, made the
attributions of Section~\ref{sec:intro} and of the paragraph on related work, and added
small clarifications; its numerical checks are listed in Appendix~\ref{sec:num}. One
reading by one agent is not a verification, and the referee, like the authors of the
proofs, could not consult the books cited for the external theorems.
\item \emph{Classification of the statements.}
\begin{itemize}[leftmargin=1.5em]
\item \emph{Proved in this paper, given the external theorems listed below:}
Theorems~\ref{thm:NK} and~\ref{thm:NKinf}, Proposition~\ref{prop:equality},
Theorem~\ref{thm:LG}, Theorem~\ref{thm:P}, Theorem~\ref{thm:E} with Lemma~\ref{lem:R},
Proposition~\ref{prop:F}, Proposition~\ref{prop:N}, Theorem~\ref{thm:main} for $\Z[i]$
(Section~\ref{sec:proof}), and Proposition~\ref{prop:S}. Theorem~\ref{thm:main} for
$\Z[\omega]$ is proved in the form of a complete list of changes to the proof for $\Z[i]$
(Section~\ref{sec:eis}); it has had the referee pass only.
\item \emph{Proof drafts that are not claimed:} Statement~\ref{st:MSCM} (CM fields), the
general equality statement of Remark~\ref{rem:eqstatus}, and the extension of the Main
Theorem to the seven other imaginary quadratic fields of class number one
(Section~\ref{sec:ext}).
\item \emph{Conditional:} Statement~\ref{st:EF}, which depends on unverified assertions of
\cite{price} and on \cite{doc2}.
\item \emph{Conjecture:} Conjecture~\ref{conj:RNK}; the questions of Section~\ref{sec:open}
are open, except those on the cases of equality and on two sets.
\item \emph{Quoted from an external note, not ours:} Theorems~\ref{thm:astraA},
\ref{thm:astraB} and~\ref{thm:astraC} in Section~\ref{sec:astra}, which answer those two
questions. They are due to \cite{astra}; their proofs are not reproduced here, and
Section~\ref{sec:astra} says how they were checked.
\item \emph{Computed:} the numerical values in Section~\ref{sec:examples} that are quoted
as exact counts, and everything in Appendix~\ref{sec:num}. The limits in the table of
Section~\ref{sec:examples} are proved (they are evaluations of $\mu_m$).
\end{itemize}
\item \emph{External theorems.} The following results are used in standard form. Their
exact statements were checked only against secondary sources or quoted from memory, not
against the original texts: the fundamental lemma of sieve theory in the form of
\cite[Lemma~6.3]{iwaniec-kowalski} (checked against a verbatim quotation in a later
paper); the inequality of Halberstam and Richert in the form of
\cite[Theorem~01]{hall-tenenbaum} (checked against a secondary source); Hecke's prime
ideal theorem for Gr\"ossencharacters modulo $M$ \cite{hecke} (from memory), which
contains the prime ideal theorem in ray classes used in Section~\ref{sec:LG}; Delange's
Tauberian theorem \cite{delange} (from memory); Mertens' theorem for primes in a residue
class; the theorems of Landau and Bernays \eqref{eq:landau}. The Brunn--Minkowski
inequality, Vitali's covering argument and the bound $|J_1(x)|\le x^{-1/2}$ for the Bessel
function (the supremum of $\sqrt x\,|J_1(x)|$ is $0.825$ numerically) are also used. The
statements quoted agree with the referee's recollection of the sources, which is not an
independent confirmation. The fundamental lemma is applied to rational integers only:
the sifted quantity is the integer $N(y)$, the sifting primes are rational primes, and
the passage to Gaussian or Eisenstein divisors is the exact identity before
\eqref{eq:Vpm}. No sieve over number fields is needed.
\item \emph{Numerical evidence.} The mechanisms of the proof were tested numerically
(Appendix~\ref{sec:num}). The asymptotic statement itself cannot be tested: the
quantity bounded in Theorem~\ref{thm:introE} is about $0.23$ at $X=10^7$ and decays like
a small negative power of $\log X$.
\item \emph{Novelty.} The constants $c_{\cO}$ and the asymptotic formula for discs are
known (\cite{balaji}, \cite{moree-osburn}). For the rest we make no claim of novelty
beyond the following statement: a search of the literature carried out by an AI agent in
one session, described in the next subsection, did not find Theorem~\ref{thm:main},
Theorem~\ref{thm:introNK} for unions of cosets, or Theorem~\ref{thm:introE}. Several
original texts could not be opened during that search; they are named there.
\end{itemize}
```

After:

```latex
\subsection{External theorems and numerical evidence}\label{sec:status}

The following results are used in standard form: the fundamental lemma of sieve theory in
the form of \cite[Lemma~6.3]{iwaniec-kowalski}; the inequality of Halberstam and Richert
in the form of \cite[Theorem~01]{hall-tenenbaum}; Hecke's prime ideal theorem for
Gr\"ossencharacters modulo $M$ \cite{hecke}, which contains the prime ideal theorem in ray
classes used in Section~\ref{sec:LG}; Delange's Tauberian theorem \cite{delange};
Mertens' theorem for primes in a residue class; the theorems of Landau and Bernays
\eqref{eq:landau}. The Brunn--Minkowski inequality, Vitali's covering argument and the
bound $|J_1(x)|\le x^{-1/2}$ for the Bessel function (the supremum of $\sqrt x\,|J_1(x)|$
is $0.825$ numerically) are also used. The exact statements of these theorems were
checked against secondary sources only, or are quoted as we remember them; they were not
checked against the original texts. The fundamental lemma is applied to rational integers
only: the sifted quantity is the integer $N(y)$, the sifting primes are rational primes,
and the passage to Gaussian or Eisenstein divisors is the exact identity before
\eqref{eq:Vpm}. No sieve over number fields is needed.

Theorem~\ref{thm:main} for $\Z[\omega]$ is proved in the form of a complete list of
changes to the proof for $\Z[i]$ (Section~\ref{sec:eis}).
Theorems~\ref{thm:astraA}, \ref{thm:astraB} and~\ref{thm:astraC} in
Section~\ref{sec:astra} are quoted from \cite{astra}; their proofs are not reproduced
here. The numerical values in Section~\ref{sec:examples} that are quoted as exact counts,
and everything in Section~\ref{sec:num}, are computed; the limits in the table of
Section~\ref{sec:examples} are proved (they are evaluations of $\mu_m$). The mechanisms of
the proof were tested numerically (Section~\ref{sec:num}). The asymptotic statement itself
cannot be tested: the quantity bounded in Theorem~\ref{thm:introE} is about $0.23$ at
$X=10^7$ and decays like a small negative power of $\log X$. The constants $c_{\cO}$ and
the asymptotic formula for discs are known (\cite{balaji}, \cite{moree-osburn}); the
relation of the other results to the literature is described in the next subsection.
```

#### ds-3. Related work: opening sentence about the literature search made neutral

Before:

```latex
This paragraph reports a search of the literature made for this project on 19 December
2026 (full-text search of arXiv, publisher and index records, web search). For each item
we say whether the source was read. Where we write that something was not found, this
describes the search and is not a claim that it does not exist.
```

After:

```latex
Where we write below that something was not found, this describes our search of the
literature and is not a claim that it does not exist.
```

#### ds-4. Related work: "(read)" removed

Before:

```latex
\emph{Discs, lattices and the constants.} Balaji et al.\ \cite{balaji} (read) prove
```

After:

```latex
\emph{Discs, lattices and the constants.} Balaji et al.\ \cite{balaji} prove
```

#### ds-5. Related work: "(read)" removed

Before:

```latex
Moree and Osburn \cite{moree-osburn} (read) show that the corresponding constant of a
```

After:

```latex
Moree and Osburn \cite{moree-osburn} show that the corresponding constant of a
```

#### ds-6. Related work: "in an audit" removed

Before:

```latex
two of them (checked numerically in an audit, not located as a statement in
```

After:

```latex
two of them (checked numerically, not located as a statement in
```

#### ds-7. Related work: how the paper of Croot et al. was consulted, neutral wording

Before:

```latex
Sheffer and Yip \cite{croot} (the first part of the paper was read, through an automatic
summary). They prove that if $Q$ is a primitive positive definite binary quadratic form
```

After:

```latex
Sheffer and Yip \cite{croot} (we consulted only the first part of that paper). They
prove that if $Q$ is a primitive positive definite binary quadratic form
```

#### ds-8. Related work: "(neither paper was read)", "(read)"

Before:

```latex
Erd\H{o}s and Hall \cite{erdos-hall} (neither paper was read), and Fainsilber, Kurlberg
and Wennberg \cite[Proposition~6]{fkw} (read) bound the mean over the radius of the sums
```

After:

```latex
Erd\H{o}s and Hall \cite{erdos-hall} (we did not consult either paper), and Fainsilber,
Kurlberg and Wennberg \cite[Proposition~6]{fkw} bound the mean over the radius of the sums
```

#### ds-9. Related work: Statement st:MSCM is now the theorem of Part III

Before:

```latex
the field $K(P)$ of Section~\ref{sec:EF}. For Statement~\ref{st:MSCM} one needs the number
of integers of the real subfield in a box that are relative norms. By its title, the
paper of Odoni \cite{odoni-relative} on norm forms from full modules of extension fields
is the first place to look for this count. We could not consult it: no abstract is
available online and the text was not accessible to us. Accordingly no novelty is claimed
for that counting step, and Statement~\ref{st:MSCM} is not claimed at all.
```

After:

```latex
the field $K(P)$ of Section~\ref{sec:EF}. For the extension to CM fields in
Part~\XREF{part:III} one needs the number of integers of the real subfield in a box that
are relative norms. By its title, the paper of Odoni \cite{odoni-relative} on norm forms
from full modules of extension fields is the first place to look for this count. We could
not consult it. Accordingly no novelty is claimed for that counting step.
```

#### ds-10. Related work: the note of ChatGPT-Astra, neutral wording

Before:

```latex
\emph{A note written in response to this draft.} After the draft of 19 December 2026 was
circulated, the first author communicated to us a research note by another AI system,
ChatGPT-Astra \cite{astra} (read in full and audited, see Section~\ref{sec:astra}). It
answers the questions on the cases of equality and on two sets that we had left open,
and it corrects the last sentence of Proposition~\ref{prop:equality}(b) as it stood in
that draft. The note says that its arguments adapt sections of a parallel draft of its
```

After:

```latex
\emph{A note on the cases of equality.} A research note by
ChatGPT-Astra \cite{astra} was written in response to an earlier version of this part
(see Section~\ref{sec:astra}). It answers the questions on the cases of equality and on
two sets that we had left open, and it corrected the last sentence of
Proposition~\ref{prop:equality}(b) as it stood in that version. The note says that its
arguments adapt sections of a parallel draft of its
```

#### ds-11. Related work: texts not consulted (kept, neutral wording)

Before:

```latex
\emph{Texts that were not opened.} The original papers \cite{erdos-fishburn},
\cite{katai-kornyei}, \cite{erdos-hall}, \cite{odoni-module}, \cite{odoni-relative},
\cite{kemnitz}, and the books \cite{hall-tenenbaum} and \cite{iwaniec-kowalski}, were not
opened; what we say about them rests on reference lists, reviews, quotations in other
```

After:

```latex
\emph{Texts that were not consulted.} The original papers \cite{erdos-fishburn},
\cite{katai-kornyei}, \cite{erdos-hall}, \cite{odoni-module}, \cite{odoni-relative},
\cite{kemnitz}, and the books \cite{hall-tenenbaum} and \cite{iwaniec-kowalski}, were not
consulted; what we say about them rests on reference lists, reviews, quotations in other
```

#### ds-12. Two-set statement after Theorem NK: "added after the draft" removed

Before:

```latex
with the minimum on the single new factor. We do not know whether the two-set statement
$\nu(N(X-Y))\ge\min(|X|,|Y|)$ holds on products; no violation was found in numerical
tests, and it is not needed. (Added after the draft of 19 December 2026: it does hold, in
the stronger form with $\sqrt{|X|\,|Y|}$, by \cite{astra}; see
Theorem~\ref{thm:astraA}.)
```

After:

```latex
with the minimum on the single new factor. The two-set statement
$\nu(N(X-Y))\ge\min(|X|,|Y|)$ on products is not needed. It does hold, in
the stronger form with $\sqrt{|X|\,|Y|}$, by \cite{astra}; see
Theorem~\ref{thm:astraA}.
```

#### ds-13. Remark rem:eqstatus: working notes and audit removed, mathematics kept

Before:

```latex
\begin{remark}[Status of the general equality statement]\label{rem:eqstatus}
When split factors are present we expect that the cases of equality are again the cosets
of open subgroups $H$ with $\nu(N(H))=|H|$, and that for $\Z[i]$ and $\Z[\omega]$ these
are exactly the cosets of ideals. The working notes contain a draft of a proof by
induction along the proof of Theorem~\ref{thm:NK}; the audit did not verify it, and we do
not claim it. It is supported by exhaustive enumeration: in twelve groups $G$ with at
```

After:

```latex
\begin{remark}[The general equality statement]\label{rem:eqstatus}
When split factors are present one expects that the cases of equality are again the cosets
of open subgroups $H$ with $\nu(N(H))=|H|$, and that for $\Z[i]$ and $\Z[\omega]$ these
are exactly the cosets of ideals. We do not prove this here. It is supported by exhaustive
enumeration: in twelve groups $G$ with at
```

#### ds-14. Remark rem:eqstatus, last sentence

Before:

```latex
(Appendix~\ref{sec:num}). (Added after the draft of 19 December 2026: the expectation is
correct when the primes are distinct, and the general case is settled as well; see
Theorem~\ref{thm:astraB}, quoted from \cite{astra}.)
```

After:

```latex
(Appendix~\ref{sec:num}). The expectation is
correct when the primes are distinct, and the general case is settled as well; see
Theorem~\ref{thm:astraB}, quoted from \cite{astra}.
```

#### ds-15. Remark rem:repeated: history of the draft removed

Before:

```latex
The hypothesis that the primes are pairwise distinct in the last sentence of
Proposition~\ref{prop:equality}(b) was missing in the draft of 19 December 2026, and the
sentence is false without it. The omission and the following example were pointed out
by \cite{astra}. Let $G=\Z_2[i]\times\Z_2[i]$ and
```

After:

```latex
The hypothesis that the primes are pairwise distinct in the last sentence of
Proposition~\ref{prop:equality}(b) cannot be dropped: the
sentence is false without it. This and the following example were pointed out
by \cite{astra}. Let $G=\Z_2[i]\times\Z_2[i]$ and
```

#### ds-16. Remark rem:repeated: "the error in the earlier proof" reworded as the reason

Before:

```latex
$(1,1)\in H$ and $(1,0)\notin H$. The error in the earlier proof was the assertion that
every closed subgroup of $G$ is a module over $\prod_i\Z_{p_i}$; when a prime is
repeated it is only a module over the diagonal copy of $\Z_p$. Our enumeration in
\texttt{R/phase17b} confirms the example: at level $2$ this group has $67$ sets with
equality, of which $18$ are not cosets of ideals. In the applications of this paper $G$ is
```

After:

```latex
$(1,1)\in H$ and $(1,0)\notin H$. The reason is that a closed subgroup of $G$ need not
be a module over $\prod_i\Z_{p_i}$: when a prime is
repeated it is only a module over the diagonal copy of $\Z_p$. An enumeration (scripts in
\texttt{R/phase17b}) confirms the example: at level $2$ this group has $67$ sets with
equality, of which $18$ are not cosets of ideals. In the applications in this part $G$ is
```

#### ds-17. Remark after Theorem LG(b): working notes and referee pass removed

Before:

```latex
The working notes prove (b) with the exponent $1/(2u_m)$ and a factor $\log\log X$, by
Delange's theorem applied to the norms free of primes of $\cP_g$. The argument above is
shorter and uses the same tool as Sections~\ref{sec:E} and~\ref{sec:F}; it was written
for this paper. It was not covered by the audits of the working notes; the referee pass
described in Section~\ref{sec:status} rederived it and found it correct. Only the fact that the exceptional set has
```

After:

```latex
One can also prove (b) with the exponent $1/(2u_m)$ and a factor $\log\log X$, by
Delange's theorem applied to the norms free of primes of $\cP_g$. The argument above is
shorter and uses the same tool as Sections~\ref{sec:E} and~\ref{sec:F}. Only the fact that the exceptional set has
```

#### ds-18. Remark after Lemma normsAP (only about the working notes and the referee pass): deleted

Before:

```latex
\begin{remark}
In the working notes the same Dirichlet series argument is given more briefly; the audit
asked for the reduction to nonnegative coefficients and for the Euler factor at $p_0$,
which are included above. The bookkeeping of the cases at the ramified prime is written
out here for the first time. It was not covered by the audits of the working notes; the
referee pass described in Section~\ref{sec:status} checked each case ($f\mid M'$,
$f\nmid M'$, and $p_0\nmid M$) and found it correct.
\end{remark}

```

After:

```latex
(deleted)
```

#### ds-19. Table reference "in the appendix"

Before:

```latex
Table~\ref{tab:dense} in the appendix compares the
```

After:

```latex
Table~\ref{tab:dense} in Section~\ref{sec:num} compares the
```

#### ds-20. Section on the Eisenstein integers: audit history removed, numerical confirmation kept

Before:

```latex
and~\ref{sec:proof}. As stated in Section~\ref{sec:status}, this list was not covered by
the audits of the working notes. It has been checked once, item by item, in the referee
pass over this text, which found the list complete and correct and added the remark on
the constants in the rational approximation below; the dual lattice, the formula for
$r(n)$, the window identity and the main term of \eqref{eq:smallq} for $\Z[\omega]$ were
also confirmed numerically (Appendix~\ref{sec:num}).
```

After:

```latex
and~\ref{sec:proof}. The dual lattice, the formula for
$r(n)$, the window identity and the main term of \eqref{eq:smallq} for $\Z[\omega]$ were
also confirmed numerically (Appendix~\ref{sec:num}).
```

#### ds-21. Eisenstein: "the working notes use"

Before:

```latex
$\alpha/\conj\alpha$ is not a root of unity. (The working notes use $1+M+M\omega$, which
fails for $M=1$.) Split primes have density $\frac12$, and the rest is unchanged.
```

After:

```latex
$\alpha/\conj\alpha$ is not a root of unity. (The simpler choice $1+M+M\omega$
fails for $M=1$.) Split primes have density $\frac12$, and the rest is unchanged.
```

#### ds-22. Eisenstein: closing caveat about the referee pass removed

Before:

```latex
This proves Theorem~\ref{thm:main} for $\Z[\omega]$. The caveat is the one stated at the
beginning of this section: the list of changes has had one referee pass and no other
independent audit.
```

After:

```latex
This proves Theorem~\ref{thm:main} for $\Z[\omega]$.
```

#### ds-23. Local theorem environment "draftclaim" removed (no longer used)

Before:

```latex
\newtheorem{draftclaim}[theorem]{Statement}

```

After:

```latex
(deleted)
```

#### ds-24. Other imaginary quadratic fields: working notes removed; pointer to Part III, which covers these fields

Before:

```latex
Sections~\ref{sec:NK} and~\ref{sec:LG} apply as
written, and the working notes assert that the proof of the Main Theorem goes through
with the changes of Section~\ref{sec:eis} adapted in the obvious way (unit group of order
$2$, dual lattice $\frac{2}{\sqrt{d_{\kk}}}\cO$, lattice density $2/\sqrt{|d_{\kk}|}$). The
only new feature noted there is that for $d_{\kk}=-7$ the prime $2$ splits, so that there
```

After:

```latex
Sections~\ref{sec:NK} and~\ref{sec:LG} apply as
written, and one expects that the proof of the Main Theorem goes through
with the changes of Section~\ref{sec:eis} adapted in the obvious way (unit group of order
$2$, dual lattice $\frac{2}{\sqrt{d_{\kk}}}\cO$, lattice density $2/\sqrt{|d_{\kk}|}$). The
only new feature is that for $d_{\kk}=-7$ the prime $2$ splits, so that there
```

#### ds-25. Other imaginary quadratic fields: "not audited" removed; pointer to Part III

Before:

```latex
$Q_1\ge4$. We have not written this case out, and it has not been audited. For class
number greater than one the squared distances of a subset of an ideal are values of a
binary form in a fixed class, the function $r$ is no longer multiplicative, and the
argument must be reorganised with ideals; this is the case of degree two of the
statement below.
```

After:

```latex
$Q_1\ge4$. We have not written this case out in this form; these fields are covered by
Theorem~\XREF{cm:thm:main} of Part~\XREF{part:III}. For class
number greater than one the squared distances of a subset of an ideal are values of a
binary form in a fixed class, the function $r$ is no longer multiplicative, and the
argument must be reorganised with ideals; this is the case of degree two of
Theorem~\XREF{cm:thm:main}.
```

#### ds-26. Subsection on CM fields: the "proof draft under review" (Statement st:MSCM) is replaced by a pointer to Part III, where the statement is Theorem cm:thm:main; the list of changes is kept

Before:

```latex
\subsection{CM fields and model sets: a proof draft under review}
```

After:

```latex
\subsection{CM fields and model sets}
```

#### ds-27. CM subsection: the count of distances of model sets is Theorems qr:thm:B, qr:thm:C of Part I

Before:

```latex
squared distances are relative norms $N_{\kk/\kk_0}(z-z')$. According to the campaign's
second document \cite{doc2}, $D(M_R)\sim c_{\kk}|M_R|/\sqrt{\log|M_R|}$ with an explicit
constant $c_{\kk}$, equal to $0.7045$ for $\Q(\sqrt{-3})$, to $0.9730$ for $\Q(i)$, and at
least $1.066$ for every other CM field.

\begin{draftclaim}[Dense subsets of CM model sets; proof draft, under review, not
claimed]\label{st:MSCM}
Let $\kk$ be a CM field, $\fa$ a fractional ideal, $\delta>0$ and $\tau>0$. There is
$n_1=n_1(\kk,[\fa],\delta,\tau)$ such that for all $R\in\R_{>0}^g$ and all $S\subset M_R$
with $|S|\ge\max(n_1,\delta|M_R|)$,
\[
D(S)\ \ge\ (1-\tau)\,c_{\kk}\,\frac{|S|}{\sqrt{\log|S|}} .
\]
\end{draftclaim}

A draft of a proof exists in the working notes. It follows the proof of
Theorem~\ref{thm:main} step by step, and it has not been audited; in addition it rests on
results of \cite{doc2} whose audits are recorded there. We describe the changes, each of
which replaces a use of unique factorisation.
```

After:

```latex
squared distances are relative norms $N_{\kk/\kk_0}(z-z')$. By
\cite[Theorems~7.2 and 7.3]{QR}, $D(M_R)\sim c_{\kk}|M_R|/\sqrt{\log|M_R|}$ with an explicit
constant $c_{\kk}$, equal to $0.70449\ldots$ for $\Q(\sqrt{-3})$, to $0.97303\ldots$ for $\Q(i)$, and at
least $1.066$ for every other CM field.

The analogue of Theorem~\ref{thm:main} for subsets of positive density of $M_R$, with the
constant $c_{\kk}$, is Theorem~\XREF{cm:thm:main} of Part~\XREF{part:III}. Its proof
follows the proof of Theorem~\ref{thm:main} step by step. We describe the changes, each of
which replaces a use of unique factorisation.
```

#### ds-28. CM subsection, item "Inputs": sources are now Parts I and III

Before:

```latex
\item \emph{Inputs.} The norm Kneser inequality with $g$ archimedean places (constant
$(4/\pi)^g$ for polydisc windows), the local-global theorem and the count of relative
norms in boxes for CM fields are taken from \cite{doc2} and the notes behind it.
\end{itemize}
The author of the draft lists as the places to check first: the type I dichotomy, the
constants of the window for $g\ge2$, the reduction to balanced boxes before the passage
to the limit, and the lower bound for the fibres. For conjugation-stable fields that are
not CM the fibres of the relative norm are infinite (they are unions of orbits of a
group of relative units of positive rank), and the corresponding statement is open.
```

After:

```latex
\item \emph{Inputs.} The norm Kneser inequality with $g$ archimedean places (constant
$(4/\pi)^g$ for polydisc windows) is Theorem~\XREF{cm:thm:NKinf}. The count of relative
norms in boxes for CM fields and their equidistribution in residue classes are taken from
\cite{QR} (Inputs~\XREF{cm:in:A} and~\XREF{cm:in:EQ}).
\end{itemize}
For conjugation-stable fields that are
not CM the fibres of the relative norm are infinite (they are unions of orbits of a
group of relative units of positive rank); these fields are treated in
Part~\XREF{part:IV}.
```

#### ds-29. Effectivity: "working notes contain a sketch", "a reviewer observed"

Before:

```latex
$c$ must depend on $\delta$. The working notes contain a sketch that the statement holds
with \emph{some} $c(\tau,\delta)>0$, by a compactness argument that uses
Theorem~\ref{thm:E} and Proposition~\ref{prop:F}; the sketch has not been checked and
would in any case not give an explicit constant. With an explicit $c(\tau,\delta)$ the
proof of Section~\ref{sec:proof} becomes direct: choose $\eps$ in terms of
$c(\tau,\delta)$, then $(Q,K)$ and one smoothing level, with no limit object. A reviewer
also observed that an energy increment over a tower of smoothing levels should give an
effective bound of tower type without Conjecture~\ref{conj:RNK}; this has not been
written. Even an effective version would say nothing in any computable range: the
```

After:

```latex
$c$ must depend on $\delta$. A compactness argument that uses
Theorem~\ref{thm:E} and Proposition~\ref{prop:F} suggests that the statement holds
with \emph{some} $c(\tau,\delta)>0$; we have not written this out, and it
would in any case not give an explicit constant. With an explicit $c(\tau,\delta)$ the
proof of Section~\ref{sec:proof} becomes direct: choose $\eps$ in terms of
$c(\tau,\delta)$, then $(Q,K)$ and one smoothing level, with no limit object. An
energy increment over a tower of smoothing levels should also give an
effective bound of tower type without Conjecture~\ref{conj:RNK}; this has not been
written. Even an effective version would say nothing in any computable range: the
```

#### ds-30. Open problems: "open in the draft"

Before:

```latex
disc. This question was open in the draft of 19 December 2026. It is answered in
\cite{astra}; see Section~\ref{sec:astra}.
```

After:

```latex
disc. This question is answered in
\cite{astra}; see Section~\ref{sec:astra}.
```

#### ds-31. Open problems: "open in the same draft"

Before:

```latex
factors? This was open in the same draft, and it is answered in \cite{astra}: yes, see
```

After:

```latex
factors? This is answered in \cite{astra}: yes, see
```

#### ds-32. Section on the note of ChatGPT-Astra: "draft of this paper"

Before:

```latex
2026, communicated by A.~Amit), which was written in response to the draft of this paper
of the same date. We state its results here because they complete
```

After:

```latex
2026, communicated by A.~Amit), which was written in response to an earlier version of
this part. We state its results here because they complete
```

#### ds-33. Section on the note of ChatGPT-Astra: how the statements were checked, neutral wording

Before:

```latex
\emph{How these statements were checked.} One AI agent, acting as referee for this
project, read the note line by line and rederived each step, supplying the details that
the note leaves to the reader. It found no error and no gap in the proofs of
```

After:

```latex
\emph{How these statements were checked.} We read the note line by line and rederived
each step, supplying the details that
the note leaves to the reader. We found no error and no gap in the proofs of
```

#### ds-34. Section on the note of ChatGPT-Astra: Brunn--Minkowski equality case not checked at a source (kept, neutral)

Before:

```latex
external theorem (quoted from memory, not checked against a source). The finite
```

After:

```latex
external theorem (which we did not check against a source). The finite
```

#### ds-35. Section on the note of ChatGPT-Astra: closing sentence

Before:

```latex
cannot be tested in this way. This is one reading by one agent and is not a
verification; no human has checked these statements.

\emph{What this gives for the present paper.} Nothing in the proof of
```

After:

```latex
cannot be tested in this way. Our reading is not an independent verification of the note.

\emph{What this gives for the Main Theorem.} Nothing in the proof of
```

#### ds-36. Erdos--Fishburn section: the conditional theorem is Theorem qr:thm:main of Part I; opening paragraph

Before:

```latex
Erd\H{o}s--Fishburn problem. We state the conditional result; its proof, the precise
form of the hypotheses and their status are in \cite{doc2}. Nothing in this section is
claimed here as a theorem.
```

After:

```latex
Erd\H{o}s--Fishburn problem. The conditional result is \cite[Theorem~11.1]{QR}; its
proof and the precise form of the hypotheses are in \cite{QR}. Here we recall the
hypotheses and say how the results of this part enter.
```

#### ds-37. Erdos--Fishburn section: "the subject of this paper"

Before:

```latex
is the subject of this paper:
```

After:

```latex
is the subject of Parts~\XREF{part:II} to~\XREF{part:IV}:
```

#### ds-38. Erdos--Fishburn section: the restated conditional theorem (Statement st:EF) is replaced by a reference to Theorem qr:thm:main; the closing paragraph now points to Parts III and IV for the other fields

Before:

```latex
\begin{draftclaim}[Conditional theorem on extremal sets; see \cite{doc2}]\label{st:EF}
Assume \textup{(A)}, \textup{(B$'[c_1,c_0,\delta]$)},
\textup{(C$[\theta,\delta_0,C_0,T_\theta]$)} with $\delta<\delta_0/3$, and
\textup{MS$^*(\kappa_0)$}. Let $0<c\le\min(c_1,1)$ and $c<c_0\min(\theta,\kappa_0)$. Then
there is $n_0$ such that every planar set $P$ with $n\ge n_0$ points and
$D(P)\le c\,n/\sqrt{\log2n}$ satisfies $K(P)=\Q(\sqrt{-3})$; equivalently, $P$ is similar to
a subset of the triangular lattice. Moreover a subset of $P$ with at least a fixed
positive proportion of the points lies, after the similarity, in a disc of a lattice
$\frac1M\Z[\omega]$ that contains $O(n)$ lattice points. In particular, if
$c_0\min(\theta,\kappa_0)>c_{\Z[\omega]}=0.7045\ldots$, then for all sufficiently large $k$
every planar set with at most $k$ distinct distances and the maximum number of points is
similar to a subset of the triangular lattice.
\end{draftclaim}

The role of the present paper is the following. For $\kk=\Q(i)$ every fractional ideal
is principal, so MS$^*$ for this field with every $\kappa_0<0.9730$ is
Theorem~\ref{thm:main}. For the other CM fields MS$^*$ with every $\kappa_0<c_{\kk}$ is
Statement~\ref{st:MSCM}, and $c_{\kk}\ge0.9730$ for all CM fields other than
$\Q(\sqrt{-3})$ according to \cite{doc2}. With the readings of \cite{price} adopted in
\cite{doc2} (any $c_1<1$, $c_0=0.9-o(1)$, any $\theta<1$) this gives the threshold
$c<0.9\times0.9730=0.8757$, which exceeds $0.7045$. The constant $0.9730$ is sharp for a
statement of this kind, since discs of $\Z[i]$ attain it. Two things are missing for an
unconditional result: the verification of Price's assertions, and MS$^*$ for
conjugation-stable fields that are not CM, which is open. Given Price's assertions
alone, the argument of \cite{doc2} yields the weaker conclusion that $K(P)=\Q(\sqrt{-3})$
or $K(P)$ is not a CM field, conditionally on Statement~\ref{st:MSCM}.
```

After:

```latex
Under \textup{(A)}, \textup{(B$'[c_1,c_0,\delta]$)},
\textup{(C$[\theta,\delta_0,C_0,T_\theta]$)} with $\delta<\delta_0/3$, and
\textup{MS$^*(\kappa_0)$}, and for $0<c\le\min(c_1,1)$ with $c<c_0\min(\theta,\kappa_0)$,
\cite[Theorem~11.1]{QR} states that every sufficiently large planar set $P$ with
$D(P)\le c\,n/\sqrt{\log2n}$ satisfies $K(P)=\Q(\sqrt{-3})$; equivalently, $P$ is similar to
a subset of the triangular lattice.

The role of this part is the following. For $\kk=\Q(i)$ every fractional ideal
is principal, so MS$^*$ for this field with every $\kappa_0<c_{\Q(i)}=0.97303\ldots$ is
Theorem~\ref{thm:main}. For the other CM fields MS$^*$ with every $\kappa_0<c_{\kk}$ is
Corollary~\XREF{cm:cor:MSstar}, and $c_{\kk}\ge c_{\Q(i)}$ for all CM fields other than
$\Q(\sqrt{-3})$ by \cite[Theorem~7.3]{QR}. For conjugation-stable fields that are not CM,
MS$^*$ is Corollary~\XREF{nc:cor:MSstar}. With the readings of \cite{price} adopted in
\cite{QR} (any $c_1<1$, $c_0=0.9-o(1)$, any $\theta<1$) this gives the threshold
$c<0.9\,c_{\Q(i)}=0.87573\ldots$, which exceeds $c_{\Q(\sqrt{-3})}=0.70449\ldots$. The constant
$c_{\Q(i)}$ is sharp for a
statement of this kind, since discs of $\Z[i]$ attain it. What is missing for an
unconditional result is the verification of Price's assertions.
```

#### ds-39. Numerical section: repository

Before:

```latex
All computations are in the repository of the campaign, folder
\texttt{arithmetic-rigidity/code/}; every number quoted in this paper is printed in one
```

After:

```latex
All computations are in the folder \texttt{arithmetic-rigidity/code/} of the
repository that accompanies this paper; every number quoted in this part is printed in one
```

#### ds-40. Numerical section: "a second reviewer"

Before:

```latex
computation. A second reviewer reproduced the logs for $X=10^5$ exactly and added tests
```

After:

```latex
computation. An independent computation reproduced the logs for $X=10^5$ exactly and added tests
```

#### ds-41. Numerical section: title of the last subsection

Before:

```latex
\subsection{Checks made in the referee pass}
```

After:

```latex
\subsection{Further checks}
```

#### ds-42. Referee report, numerical precision: $c_{\Z[\omega]}=0.70449843\ldots$, so "0.7045..." is not a truncation; Balaji et al.'s conjecture stated with the constant itself

Before:

```latex
\begin{equation}\label{eq:cO}
D\sim c_{\cO}\,\frac{n}{\sqrt{\log n}},\qquad c_{\cO}=\frac{4A_{\cO}}{\pi}\,b_{\cO},\qquad
c_{\Z[i]}=0.9730\ldots,\quad c_{\Z[\omega]}=0.7045\ldots .
\end{equation}
Neither the constants nor \eqref{eq:cO} are new: both asymptotic formulas are proved by
Balaji, Edwards, Loftin, Mcharo, Phillips, Rice and Tsegaye \cite[Section~4.3]{balaji},
who conjecture that $0.7045\,n/\sqrt{\log n}$ is the minimum number of distances of $n$
```

After:

```latex
\begin{equation}\label{eq:cO}
D\sim c_{\cO}\,\frac{n}{\sqrt{\log n}},\qquad c_{\cO}=\frac{4A_{\cO}}{\pi}\,b_{\cO},\qquad
c_{\Z[i]}=0.97303\ldots,\quad c_{\Z[\omega]}=0.70449\ldots .
\end{equation}
Neither the constants nor \eqref{eq:cO} are new: both asymptotic formulas are proved by
Balaji, Edwards, Loftin, Mcharo, Phillips, Rice and Tsegaye \cite[Section~4.3]{balaji},
who conjecture that $c_{\Z[\omega]}\,n/\sqrt{\log n}$ is the minimum number of distances of $n$
```

#### ds-43. Referee report, numerical precision (related work): the constants are named, the rounded values are marked as rounded

Before:

```latex
$0.9730$ and $0.7045$, and conjecture \cite[Conjecture~4.1]{balaji} that
$0.7045\,n/\sqrt{\log n}$ is the asymptotic minimum of the number of distances over all
```

After:

```latex
$c_{\Z[i]}$ and $c_{\Z[\omega]}$ (rounded: $0.9730$ and $0.7045$), and conjecture
\cite[Conjecture~4.1]{balaji} that
$c_{\Z[\omega]}\,n/\sqrt{\log n}$ is the asymptotic minimum of the number of distances over all
```

#### ds-44. Referee report, numerical precision: truncation of $c_{\Z[\omega]}$

Before:

```latex
\[
\cN(4R_j^2)\sim\frac{4b_{\Z[\omega]}R_j^2}{\sqrt{\log4R_j^2}},\qquad
\frac{4b_{\Z[\omega]}}{2\pi/\sqrt3}=\frac{2\sqrt3\,b_{\Z[\omega]}}{\pi}=c_{\Z[\omega]}=0.7045\ldots .
\]
```

After:

```latex
\[
\cN(4R_j^2)\sim\frac{4b_{\Z[\omega]}R_j^2}{\sqrt{\log4R_j^2}},\qquad
\frac{4b_{\Z[\omega]}}{2\pi/\sqrt3}=\frac{2\sqrt3\,b_{\Z[\omega]}}{\pi}=c_{\Z[\omega]}=0.70449\ldots .
\]
```


#### Opening paragraph of the part (tools/opening-ds.tex), written from the abstract

```latex
This part treats the Gaussian and the Eisenstein integers. Let $\cO$ be the ring of
Gaussian integers $\Z[i]$ or the ring of Eisenstein integers $\Z[\omega]$, and let
$c_{\cO}$ be the constant for which the lattice points of a disc determine
$(c_{\cO}+o(1))\,n/\sqrt{\log n}$ distinct distances, $n$ being the number of points;
$c_{\Z[i]}=0.9730\ldots$ and $c_{\Z[\omega]}=0.70449\ldots$. We prove that a subset of
positive density of a lattice disc cannot do better: for every $\delta>0$, every set $S$
of at least a proportion $\delta$ of the points of $\cO$ in a disc of radius $R$
determines at least $(1-o_\delta(1))\,c_{\cO}\,|S|/\sqrt{\log|S|}$ distinct distances as
$R\to\infty$. The error term is ineffective. The proof has three components. The first is
an inequality of Kneser type for the image of a difference set under the norm map of a
product of local quadratic algebras, together with its archimedean form, in which the
constant $4/\pi$ of the disc appears through the Brunn--Minkowski inequality. The second
is an estimate for exponential sums over the lattice points on a circle, normalised by the
number of points and averaged over the radius: the average is small for every frequency
that is not close to a rational point of bounded height. The third is a compactness
argument that passes to a limit function on $\C\times\prod_p\cO_p$ and so avoids a
circular dependence of constants. For sets that are periodic modulo a fixed integer we
obtain the exact asymptotic number of distances and a description of the cases of
equality, which corrects a natural guess: in $\Z[\sqrt{-2}]$ a set that is not a coset of
an ideal ties with the disc. The extension to all CM fields is the subject of
Part~\XREF{part:III}, the fields that are not CM are treated in Part~\XREF{part:IV}, and
the conditional consequence for the Erd\H{o}s--Fishburn problem that motivated the work
is in Part~\XREF{part:I}.
```

### Hand edits applied to paper/dense-subsets-cm.tex (source text before label prefixing)

#### cm-1. Theorem cm:thm:main, last sentence: "proved in this paper given"

Before:

```latex
The theorem is proved in this paper given Inputs~\ref{in:A} and \ref{in:EQ} below
\textup{(}two theorems of \cite{QR} on norms in boxes\textup{)} and the classical
theorems listed in Section~\ref{sub:cited}.
```

After:

```latex
The proof uses Inputs~\ref{in:A} and \ref{in:EQ} below
\textup{(}two theorems of \cite{QR} on norms in boxes\textup{)} and the classical
theorems listed in Section~\ref{sub:cited}.
```

#### cm-2. After Corollary cm:cor:MSstar: fields that are not CM are now treated in Part IV

Before:

```latex
gives for the conditional main theorem of \cite{QR}: the hypothesis
$\mathrm{MS}^*(\kappa_0)$ of that theorem quantifies over all conjugation-stable non-real
number fields, and fields that are not CM are not touched by this paper.
```

After:

```latex
gives for the conditional main theorem \cite[Theorem~11.1]{QR}: the hypothesis
$\mathrm{MS}^*(\kappa_0)$ of that theorem quantifies over all conjugation-stable non-real
number fields, and fields that are not CM are treated in Part~\XREF{part:IV}.
```

#### cm-3. Subsections "Status" and "The gaps listed by the audit, and how each is closed" replaced by a neutral subsection on the inputs and the classical theorems. Kept: what the theorem depends on; the remark that the sources of the classical theorems were not consulted. New mathematical pointer: by the first paragraph of Section nc:sec:EQ of Part IV, Theorem nc:thm:EQ contains both inputs for CM fields.

Before:

```latex
\subsection{Status}\label{sub:status}

\paragraph{Proved here, with complete proofs.} The algebra of the norm fibres
(Section~\ref{sec:alg}); a fundamental lemma of the sieve for prime ideals, with a
self-contained proof (Lemmas~\ref{lem:comb}, \ref{lem:mainterms}, \ref{lem:splitsieve});
exponential sums over sifted ideal lattices (Lemma~\ref{lem:R}); the minor arc estimate
(Theorem~\ref{thm:E}); the equidistribution of the norm fibres at a fixed level
(Proposition~\ref{prop:F}); the norm Kneser inequality with $g$ archimedean places for
sets of finite level (Theorem~\ref{thm:NKinf}) and its measurable form
(Proposition~\ref{prop:N}); the compactness argument (Section~\ref{sec:proof}). Steps
that are word for word those of \cite{DS} are cited with their numbers in \cite{DS}; each
such citation says what is substituted.

\paragraph{Conditional on named inputs from the campaign.} Theorem~\ref{thm:main}
depends on:
\begin{itemize}[leftmargin=2em,itemsep=2pt]
\item Input~\ref{in:A} $=$ \cite[Theorem~7.1]{QR} (the number of relative norms of
elements of $\fa$ in a box, uniformly in the shape). Its proof is typeset in
\cite[Section~7]{QR} and was audited once.
\item Input~\ref{in:EQ} $=$ the equidistribution statement in \cite[Theorem~9.11(a)]{QR}
(relative norms of elements of $\fa$ in a box are equidistributed in residue classes with
respect to the local norm measures). Its proof exists only in the working notes of the
campaign (\texttt{journal/E-phase6-cm-periodic.md}, Section~2.3), where it was audited
once. \emph{It is not typeset in any paper.} A reader who does not accept it should read
Theorem~\ref{thm:main} as conditional on Input~\ref{in:EQ}; we did not have the time to
reproduce its proof, which runs through the Dirichlet series machinery of
\cite[Section~7]{QR}.
\end{itemize}
Corollary~\ref{cor:MSstar} in its uniform form also uses \cite[Theorem~7.3]{QR}
($c_K\ge1.066$ for CM fields other than $\Q(i)$, $\Q(\sqrt{-3})$), audited once.

\paragraph{Classical theorems used.} Hecke's theorem on $L$-functions of
Gr\"ossencharacters and the prime ideal theorem for them; Mertens' theorem for a number
field; Hilbert's Theorem~90; weak approximation; the index of the local norm group of a
quadratic extension; the existence of a reduced basis of a lattice; the Brunn--Minkowski
inequality; Lebesgue differentiation. They are listed with sources in
Section~\ref{sub:cited}. \emph{None of the sources was opened while writing this paper;
theorem numbers in books are quoted from memory and are marked \tbc.} No statement of
this paper depends on a theorem number being right, only on the theorem.

\paragraph{Open, not addressed.} Any rate of convergence or effective $n_1$; windows
that are not products of discs centred at $0$; orders that are not maximal; fields that
are not CM.

\paragraph{How this paper was produced.} It was written by an AI agent in one sitting
of about two hours from the campaign's proof draft (\texttt{journal/D-phase7-general-fields.md})
and its audit (\texttt{journal/R-phase8-general-fields-audit.md}). It has not yet been
read by a second agent or by a human. Section~\ref{sub:referee} lists where a referee
should look first.

\subsection{The gaps listed by the audit, and how each is closed}\label{sub:gaps}

\begin{longtable}{@{}p{0.36\linewidth}p{0.60\linewidth}@{}}
\toprule
Gap in the audit of the draft & Here \\
\midrule
\endhead
Fundamental lemma of the sieve for prime ideals: unchecked citation &
Replaced by a self-contained sieve of Brun--Hooley type
(Lemmas~\ref{lem:comb} to \ref{lem:splitsieve}). It uses no property of the primes beyond
a size function and Mertens' theorem for rational primes. \\
Sieve dimension, lower bound for $V_{\cQ}$ (fix F1 of the audit) &
The sieve lemma has no dimension hypothesis. Only the crude bound
$V_{\cQ}\ge c(\log z)^{-2g}$ is used (\eqref{eq:Vlower}), and the exponent of the
logarithm in the type I dichotomy is chosen accordingly (Lemma~\ref{lem:dich} with
$H=(\log\sy)^{4g+1}$). \\
Class group when $h_K>1$ & Window primes with principal prime factors
(Lemma~\ref{lem:window}); Lemma~\ref{lem:G} (a lower bound for the fibre size valid for
every norm); characters of the finite group $\cG^{(M)}$ in Proposition~\ref{prop:F}. All
written out. \\
Unit index, roots of unity & Only $\mu_K$ acts on fibres (Lemma~\ref{lem:fibre}); the
units of $F$ are used only to balance boxes (\eqref{eq:equiv}). No unit index enters. \\
Hecke equidistribution of fibres for $g\ge2$ (torus of $g$ angles, product of $g$ discs) &
Proposition~\ref{prop:F}, written in full: weak approximation for the norm one torus
(Step~1), the fibre as a walk conditioned on a class (Step~2), verification that the
characters are Gr\"ossencharacters of $K$ in the classical sense (Step~3), Fej\'er
approximation in $g$ angles (Step~6). \\
Uniformity in the frequency $\theta$ in the dual of the lattice & Major arcs are defined
coordinatewise in $\KR/\fa^*$ (\eqref{eq:major}); Lemma~\ref{lem:R} and
Theorem~\ref{thm:E} hold for all $\theta\in\KR$ outside them, with constants independent
of $\theta$ and of the shape. The type I sums are over ideal lattices and are handled by
a dichotomy (Lemma~\ref{lem:dich}) instead of a Dirichlet approximation. \\
Proposition N for $\KR\times\ha$ not written & Section~\ref{sub:NK}: local factors over
$F_v$, Theorem~\ref{thm:NKinf} by induction on the number of archimedean places within
the class of sets of finite level, Proposition~\ref{prop:N}. \\
Steps 0, 1, 3 of the compactness argument not written & Section~\ref{sec:proof}, in
full. \\
Slow convergence for nontrivial class group quotients & This is a fact about finite
sizes, not a gap in the proof: Theorem~\ref{thm:main} is asymptotic and ineffective, and
it compares with the limit constant $c_K$. See Remark~\ref{rem:slow}. \\
\bottomrule
\end{longtable}
```

After:

```latex
\subsection{Inputs and classical theorems}\label{sub:status}

Theorem~\ref{thm:main} depends on two results on norms in boxes that are stated in
\cite{QR}:
\begin{itemize}[leftmargin=2em,itemsep=2pt]
\item Input~\ref{in:A} $=$ \cite[Theorem~7.1]{QR} (the number of relative norms of
elements of $\fa$ in a box, uniformly in the shape). Its proof is in
\cite[Section~7]{QR}.
\item Input~\ref{in:EQ} $=$ the equidistribution statement in \cite[Theorem~9.11(a)]{QR}
(relative norms of elements of $\fa$ in a box are equidistributed in residue classes with
respect to the local norm measures). Its proof runs through the Dirichlet series
machinery of \cite[Section~7]{QR}.
\end{itemize}
Both inputs are proved a second time in Part~\XREF{part:IV}: they are contained in
Theorem~\XREF{nc:thm:EQ}, as is explained at the beginning of Section~\XREF{nc:sec:EQ}. The
proof of Theorem~\XREF{nc:thm:EQ} uses the classical theorems only; it uses no statement
of Part~\XREF{part:I} and, from this part, only Definition~\ref{def:local}. So
Theorem~\ref{thm:main} can be read without the subsection of Part~\XREF{part:I} on norms in
boxes with local conditions. Moreover Theorem~\XREF{nc:thm:main} is stated for every
signature; for a CM field it is Theorem~\ref{thm:main}, and its proof cites lemmas of this
part but neither the two inputs nor Theorem~\ref{thm:main} or
Corollary~\ref{cor:MSstar}. There is therefore no circularity between this part and
Part~\XREF{part:IV}.
Corollary~\ref{cor:MSstar} in its uniform form also uses \cite[Theorem~7.3]{QR}
($c_K\ge1.066$ for CM fields other than $\Q(i)$, $\Q(\sqrt{-3})$).

Steps that are word for word those of \cite{DS} are cited with their numbers there; each
such citation says what is substituted.

The classical theorems used are: Hecke's theorem on $L$-functions of
Gr\"ossencharacters and the prime ideal theorem for them; Mertens' theorem for a number
field; Hilbert's Theorem~90; weak approximation; the index of the local norm group of a
quadratic extension; the existence of a reduced basis of a lattice; the Brunn--Minkowski
inequality; Lebesgue differentiation. They are listed with sources in
Section~\ref{sub:cited}. The sources were not consulted while writing this part;
chapter and theorem numbers in books are quoted as we remember them and have not been
checked. No statement of this part depends on a theorem number being right, only on the
theorem.

Not addressed here: any rate of convergence or effective $n_1$; windows
that are not products of discs centred at $0$; orders that are not maximal. Fields that
are not CM are the subject of Part~\XREF{part:IV}.
```

#### cm-4. Input cm:in:EQ, title: "proof in the campaign notes" removed

Before:

```latex
\begin{inputthm}[Equidistribution of norms; {\cite[Theorem~9.11(a)]{QR}}, proof in the
campaign notes]\label{in:EQ}
```

After:

```latex
\begin{inputthm}[Equidistribution of norms; {\cite[Theorem~9.11(a)]{QR}}]\label{in:EQ}
```

#### cm-5. After the inputs: "Their status is described in"

Before:

```latex
norm theorem; see \cite[Section~7.3]{QR}. Their status is described in
Section~\ref{sub:status}.
```

After:

```latex
norm theorem; see \cite[Section~7.3]{QR}. They are discussed in
Section~\ref{sub:status}.
```

#### cm-6. Remark on window primes: "the audit verified this numerically"

Before:

```latex
\eqref{eq:window} would fail for most $\nu_2$ (the audit verified this numerically for
```

After:

```latex
\eqref{eq:window} would fail for most $\nu_2$ (we verified this numerically for
```

#### cm-7. Citation of Hooley added where the Brun--Hooley sieve is introduced (the bibliography item was not cited in the source)

Before:

```latex
The following two lemmas are a form of the Brun--Hooley sieve. They are purely
```

After:

```latex
The following two lemmas are a form of the Brun--Hooley sieve \cite{hooley}. They are purely
```

#### cm-8. Label added to the subsection "The compactness argument" (Part IV cites it as Section 7.2 of [DSCM])

Before:

```latex
\subsection{The compactness argument}

Suppose that Theorem~\ref{thm:main} fails for some $K$, $\fa$, $\delta$, $\tau_0$. By
```

After:

```latex
\subsection{The compactness argument}\label{sub:compact}

Suppose that Theorem~\ref{thm:main} fails for some $K$, $\fa$, $\delta$, $\tau_0$. By
```

#### cm-9. Section cm:sec:cons, first item: "proof draft", "status" removed

Before:

```latex
\item The proof draft ``Statement~10.4 ($\MSCM$)'' of \cite{QR} is replaced by
Theorem~\ref{thm:main}, with the status of Section~\ref{sub:status}: proved in full
given Inputs~\ref{in:A} and \ref{in:EQ}. The constant is the sharp one, $c_K$; no
weakening to a smaller explicit $\kappa$ was needed.
```

After:

```latex
\item Theorem~\ref{thm:main} gives the statement $\MSCM$ of \cite[Section~11]{QR},
given Inputs~\ref{in:A} and \ref{in:EQ}. The constant is the sharp one, $c_K$; no
weakening to a smaller explicit $\kappa$ is needed.
```

#### cm-10. Section cm:sec:cons, third item: fields that are not CM are treated in Part IV

Before:

```latex
norm fibres are infinite and the constant is different; nothing in this paper applies
to them. So \cite[Theorem~11.1]{QR} itself remains conditional on $\mathrm{MS}^*$ for
non-CM fields.
```

After:

```latex
norm fibres are infinite and the constant is different; nothing in this part applies
to them. They are treated in Part~\XREF{part:IV}
(Corollary~\XREF{nc:cor:MSstar}).
```

#### cm-11. Section "Notes for a referee": the subsection "Where to look first" is deleted; the numerical checks are kept as a section, without the pointer to the audit file

Before:

```latex
\section{Notes for a referee}\label{sec:referee}

\subsection{Where to look first}\label{sub:referee}

\begin{enumerate}[leftmargin=2em,itemsep=3pt]
\item \emph{Input~\ref{in:EQ}.} It is the one ingredient whose proof is not in a
typeset document. Its use is confined to Lemma~\ref{lem:T}. The statement needed is
only a lower bound for compact open $\Omega$ (an upper bound follows by complement).
\item \emph{The block sieve} (Lemmas~\ref{lem:comb} to \ref{lem:splitsieve}) is new in
this campaign and replaces a citation. Points to check: the inequality
$u_j-x_j\le\binom{\omega_j}{k_j+1}$; that $\cE(\cD)$ is itself a combination of
indicator functions of divisibility with coefficients in $\{-1,0,1\}$ (this is what
makes the error term a type I sum); the level $2b+6$; the bound $G_j\le2g$, which is
where the constant $w_0$ and Mertens' theorem for rational primes enter. The script of
Section~\ref{sub:numerics} tests the first three on random data.
\item \emph{Lemma~\ref{lem:dich}.} The exponents: ideals of norm up to
$\Delta=\sy^{1/10}$, minimal distance $c\sy^{-1/(10g)}$ in the lattices
$(\conj\fc\conj{\fc'})^{-1}\fa^*$, against $2H\sy^{-1/(2g)}$.
\item \emph{Lemma~\ref{lem:R}, case (II).} The bookkeeping in residue classes modulo
$M\fa$ with $M$ a power of $\log\sy$, and the Ramanujan-type sum; the claim that
$\cR$ and $\cQ'$ decouple ($\rho_\cQ=1_\cR\,\rho_{\cQ'}$).
\item \emph{Proof of Theorem~\ref{thm:E}.} The passage
$\theta\conj b\in\fM_\fa(Q_1,\sK_1;X/m)\Rightarrow\theta\in\fM_\fa(Q,\sK;X)$ with the
window constants \eqref{eq:windowconst}, and the order of the choices
($\eps_1$ with $\gamma_1$; then the window; then $Q,\sK,x_0$). The dependence
$\gamma_1\ge c_g/\log(2/\eps_1)$ is what allows step~1.
\item \emph{Proposition~\ref{prop:F}, Steps 2 to 5.} The class $g_\pi$ attached to a
pattern; formula \eqref{eq:orth}; the verification that $\psi'$ is a
Gr\"ossencharacter modulo $M$ (its finite part must be a function of $\alpha$ modulo
$M$, for all $\alpha$ prime to $M$, not only for $\alpha\equiv1$); nontriviality of
every $\psi\in\Psi$; the bound \eqref{eq:Ebound} for $e_\fp\ge2$.
\item \emph{Theorem~\ref{thm:NKinf}.} The induction stays inside the class of sets of
level $M$ with compact windows; upper semicontinuity of the section measure is used.
\item \emph{Citations into \cite{DS}} at Lemma~\ref{lem:local}, Theorem~\ref{thm:NK},
Lemma~\ref{lem:fibreprops}, Proposition~\ref{prop:N}, Lemmas~\ref{lem:red} and
\ref{lem:transfer}: each says what is substituted; the proofs in \cite{DS} were read
while writing this paper and use nothing specific to $\Q_p$ or to $g=1$ beyond what is
listed.
\end{enumerate}

\subsection{Numerical sanity checks}\label{sub:numerics}
```

After:

```latex
\section{Numerical checks}\label{sub:numerics}
```

#### cm-12. Numerical checks: pointer to the audit file replaced

Before:

```latex
$(0,200)$. The numerical evidence for the statements inherited from the draft (window
identity with principal and non-principal primes, Lemma~\ref{lem:G}, coordinatewise
major arcs for sifted sums in $\Q(\zeta_{12})$, the pattern equidistribution in
$\Q(\sqrt{-23})$) is in the audit \texttt{journal/R-phase8-general-fields-audit.md},
Section~4. None of these computations is part of a proof.
```

After:

```latex
$(0,200)$. Further numerical checks (the window
identity with principal and non-principal primes, Lemma~\ref{lem:G}, coordinatewise
major arcs for sifted sums in $\Q(\zeta_{12})$, the pattern equidistribution in
$\Q(\sqrt{-23})$) were made and are not reproduced here. None of these computations is part of a proof.
```

#### cm-13. Referee report, numerical precision: truncations of $c_{\Q(\sqrt{-3})}=0.70449843\ldots$ and $c_{\Q(i)}=0.97303977\ldots$

Before:

```latex
$\prod_jR_j\to\infty$. One has $c_{\Q(\sqrt{-3})}=0.7045\ldots$, $c_{\Q(i)}=0.9730\ldots$,
```

After:

```latex
$\prod_jR_j\to\infty$. One has $c_{\Q(\sqrt{-3})}=0.70449\ldots$, $c_{\Q(i)}=0.97303\ldots$,
```

#### cm-14. Referee report, numerical precision (Corollary cm:cor:MSstar): $0.97304$ exceeds $c_{\Q(i)}$; the value needed is $c_{\Q(\sqrt{-3})}/0.9$

Before:

```latex
$K_0\ne\Q(\sqrt{-3})$ and every $\kappa_0<c_{\Q(i)}=0.97304\ldots$; for instance for
$\kappa_0=0.97$, which exceeds the value $0.7045/0.9=0.783$ needed in
```

After:

```latex
$K_0\ne\Q(\sqrt{-3})$ and every $\kappa_0<c_{\Q(i)}=0.97303\ldots$; for instance for
$\kappa_0=0.97$, which exceeds the value $c_{\Q(\sqrt{-3})}/0.9=0.78277\ldots$ needed in
```

#### cm-15. Referee report, numerical precision (proof of Corollary cm:cor:MSstar): the bound of Theorem qr:thm:C is $c_{K_0}\ge c_{\Q(i)}$, and $0.97304>c_{\Q(i)}$

Before:

```latex
$\mathrm{MS}^*(K_0,\kappa)$. By \cite[Theorem~7.3]{QR}, $c_{K_0}\ge0.97304$ for every CM
```

After:

```latex
$\mathrm{MS}^*(K_0,\kappa)$. By \cite[Theorem~7.3]{QR}, $c_{K_0}\ge c_{\Q(i)}$ for every CM
```


#### Opening paragraph of the part (tools/opening-cm.tex), written from the abstract

```latex
This part extends the theorem of Part~\XREF{part:II} to all CM fields. Let $K$ be a CM
field of degree $2g$ with maximal totally real subfield $F$, let $\fa$ be a fractional
ideal of $K$, and for radii $R\in\R^g_{>0}$ let $M(\fa,R)=\{z\in\fa:|\sigma_jz|\le R_j\}$
be the cut-and-project set (model set) whose window is a product of discs at the $g$
complex places. By Part~\XREF{part:I}, $M(\fa,R)$ determines
$(c_K+o(1))\,n/\sqrt{\log n}$ distinct distances in the physical plane, $n$ being the
number of points, with an explicit constant $c_K$. We prove that no subset of positive
density does better: for every $\delta>0$, a set $S\subseteq M(\fa,R)$ with
$|S|\ge\delta|M(\fa,R)|$ determines at least $(1-o(1))\,c_K\,|S|/\sqrt{\log|S|}$ distinct
distances, uniformly in the shape of $R$; the error term depends on $K$, the ideal class
of $\fa$ and $\delta$, and is ineffective. For $K=\Q(i)$ and $\Q(\sqrt{-3})$ this is the
theorem of Part~\XREF{part:II}. We write out every step that changes for a general CM
field: class group and unit bookkeeping, the sieve over prime ideals (for which we give a
self-contained fundamental lemma of Brun--Hooley type), the exponential sums over sifted
ideal lattices with frequencies in a $2g$-dimensional torus, the equidistribution of norm
fibres on a torus of $g$ angles and in residue classes, the norm Kneser inequality with
$g$ archimedean places, and the compactness argument. The proof uses two results on norms
in boxes, which we state as named inputs; they are proved in Part~\XREF{part:I}, and again,
independently of Part~\XREF{part:I} and of this part, in Part~\XREF{part:IV}
(Theorem~\XREF{nc:thm:EQ}). As a consequence, the
hypothesis $\mathrm{MS}^*(K_0,\kappa_0)$ of the conditional main theorem of
Part~\XREF{part:I} (Theorem~\XREF{qr:thm:main}) holds for every CM field
$K_0\ne\Q(\sqrt{-3})$ and every $\kappa_0<c_{\Q(i)}=0.97303\ldots$\,.
```

### Hand edits applied to paper/dense-subsets-nc.tex (source text before label prefixing)

#### nc-1. "The constant of this paper"

Before:

```latex
This is the constant $m_K$ of \cite[(12.1)]{QR}. The constant of this paper is
```

After:

```latex
This is the constant $m_K$ of \cite[(12.1)]{QR}. The constant of this part is
```

#### nc-2. Theorem nc:thm:main, last sentences: "proved in this paper given", "quoted from memory" (kept in neutral wording)

Before:

```latex
theorem is proved in this paper given the classical theorems listed in
Section~\ref{sub:cited}, whose statements are quoted from memory, and given those lemmas
of \cite{DSCM} and \cite{DS} that are cited by number in the text and apply without
change. No further hypothesis is used.
```

After:

```latex
proof uses the classical theorems listed in
Section~\ref{sub:cited}, whose statements were not checked at a source, and those lemmas
of \cite{DSCM} and \cite{DS} that are cited in the text and apply without
change. No further hypothesis is used.
```

#### nc-3. After the theorem: "an earlier version of this paper"

Before:

```latex
(Theorem~\ref{lem:twoset}); an earlier version of this paper proved the theorem with
$m_K$ in place of $\kappa_K$, from weaker forms of these inequalities.
```

After:

```latex
(Theorem~\ref{lem:twoset}); weaker forms of these inequalities give the theorem with
$m_K$ in place of $\kappa_K$.
```

#### nc-4. "subject to the status described in"

Before:

```latex
$\kappa_0=0.9730$, with no exceptional field, subject to the status described in
Section~\ref{sub:status}. The thresholds $n_1$ depend on $K_0$, the class of $\fa$ and
```

After:

```latex
$\kappa_0=0.9730$, with no exceptional field, given the theorems named in
Section~\ref{sub:status}. The thresholds $n_1$ depend on $K_0$, the class of $\fa$ and
```

#### nc-5. Remark nc:rem:routes: project history removed, the mathematical content (other routes exist, none is used) kept

Before:

```latex
\begin{remark}[Earlier partial routes]\label{rem:routes}
Before the sharp constant was known, the notes of this project bounded $m_K$ itself from
below, signature by signature: by auxiliary functions with computer certificates and
lists of totally real fields of small discriminant when $F$ is totally real, and by
tables of small Mahler measures and an explicit form of Dobrowolski's bound when $l=0$
and $s=1$; a bound for sextic fields was claimed and not reviewed; and infinitely many
signatures with $s\ge1$ stayed open. These routes are recorded in
\texttt{journal/N-phase13-remaining-signatures.md} and
\texttt{journal/N-phase15-complex-places.md} with their audits. \emph{None of them is
used in this paper}, and no statement here depends on them. An earlier version of
Corollary~\ref{cor:MSstar} listed the signatures that those routes did not cover; the
list is now empty.
\end{remark}
```

After:

```latex
\begin{remark}[Other routes]\label{rem:routes}
One can also try to bound $m_K$ itself from
below, signature by signature: by auxiliary functions with computer certificates and
lists of totally real fields of small discriminant when $F$ is totally real, and by
tables of small Mahler measures and an explicit form of Dobrowolski's bound when $l=0$
and $s=1$. Such routes leave infinitely many
signatures with $s\ge1$ open. \emph{None of them is
used here}, and no statement here depends on them.
\end{remark}
```

#### nc-6. Subsection "Status" replaced by a neutral subsection: the list of transferred statements and the list of classical theorems are kept; the remark that the classical theorems were not checked at a source is kept in neutral wording, with the remark on Chevalley's formula taken from item 10 of the deleted subsection "Where to look first"; production history, review paragraphs and lists of probabilities are deleted

Before:

```latex
\subsection{Status}\label{sub:status}

\paragraph{Proved here, with complete proofs.} Theorem~\ref{thm:EQ} (norms by type) and
Lemma~\ref{lem:T}; the algebra of the fibres modulo $U^1$ and reduced representatives
(Section~\ref{sec:alg}, except Lemma~\ref{lem:fibre}(c)); the counting
lemma~\ref{lem:count}; the identity and the reduction (Lemmas~\ref{lem:identity},
\ref{lem:red}); Theorem~\ref{thm:E} given Lemmas~\ref{lem:R} and \ref{lem:X}; the sharp
two-set inequalities (Theorem~\ref{lem:twoset}(b), (c), given the Brunn--Minkowski
inequality in dimension $2$) and Theorem~\ref{thm:NKinf}; the fibre measure and
Lemma~\ref{lem:fibreprops}(b), (d) and the archimedean part of (c);
Steps 1, 4 and 6 of Proposition~\ref{prop:F}; Steps 2 and 3 of
Proposition~\ref{prop:limit} and the deduction of Theorem~\ref{thm:main}
(Section~\ref{sec:proof}); Proposition~\ref{prop:D}; and, given the classical theorems
(CNF), (Ch), ($\Xi$), (Mk), all of Section~\ref{sec:kappa}: the class number form of
$m_K$ (Proposition~\ref{prop:23}), the residue bound (Lemma~\ref{lem:residue}), the
packing bound for units of relative norm $1$ (Theorem~\ref{thm:packing}), the two lower
bounds (Theorems~\ref{thm:l0} and \ref{thm:l1}), Theorem~\ref{thm:kappa} and
Corollary~\ref{cor:MSstar}.

\paragraph{Proved by transfer from \cite{DSCM} and \cite{DS}.} The following are used in
```

After:

```latex
\subsection{Transferred statements and classical theorems}\label{sub:status}

\paragraph{Proved by transfer from \cite{DSCM} and \cite{DS}.} The following are used in
```

#### nc-7. Status, transfer paragraph: closing sentences

Before:

```latex
\emph{Lemma~\ref{lem:R} is the largest of these transfers and
the one a reader should recheck first} (Section~\ref{sub:referee}). The paper \cite{DSCM} was audited once by an independent reader,
who found no gap (\texttt{journal/R-phase12-ms-cm-audit.md}). An error there would be
inherited here.

\paragraph{Given classical theorems, quoted from memory.} Hecke's theorem for
```

After:

```latex
Lemma~\ref{lem:R} is the largest of these transfers.

\paragraph{Classical theorems.} The proofs use Hecke's theorem for
```

#### nc-8. Status, classical theorems: remark that they were not checked at a source (kept, neutral); Chevalley's formula

Before:

```latex
\emph{No source was opened while writing this paper. Every statement of this kind is
marked \mem{} where it is stated, in Section~\ref{sub:cited}, and is still to be checked
at a source.} No proof here depends on a theorem number being right. Of these, Chevalley's
formula in the form (Ch) is the one whose exact statement matters most and is least
standard; see Section~\ref{sub:referee}, item~10.

\paragraph{No longer used.} The earlier lower bounds for $m_K$ (computer certificates,
lists of fields, tables of Mahler measures, the unreviewed bound for sextic fields) are
not used anywhere; see Remark~\ref{rem:routes}.
```

After:

```latex
These theorems are stated in Section~\ref{sub:cited}. \emph{They are quoted as we
remember them: no source was consulted while writing this part, and every statement of
this kind is still to be checked
at a source.} No proof here depends on a theorem number being right. Of these, Chevalley's
formula in the form (Ch) is the one whose exact statement matters most and is least
standard. It is needed in exactly the form stated: ordinary class groups, the product of
ramification indices over all places with the real places that become complex counted,
and the unit index $[\cO_F^\times:\cO_F^\times\cap N(K^\times)]$. An error by a factor $2$
there would change \eqref{eq:23} by that factor, and the bounds $1.307$ and $1.533$ would
become $0.653$ and $0.766$, below $0.94673$; so Corollary~\ref{cor:MSstar} does depend on
the exact form. We verified (Ch), in the form stated, by counting the classes fixed by
$\tau$ in $11\,624$ fields (Section~\ref{sub:numerics}); this is evidence for the form of
the statement, not a substitute for a source.
```

#### nc-9. Status: paragraphs "How this paper was produced" and "Review" (with the lists of probabilities) deleted

Before:

```latex
\paragraph{How this paper was produced.} The first version was written by an AI agent in
two sittings from the campaign's notes\\ \texttt{journal/N-phase12-ms-nc-dense.md} and
\texttt{journal/N-phase11-ms-nc.md},\\ with the audit
\texttt{journal/R-phase12-nc-audit.md}; it proved Theorem~\ref{thm:main} with the
constant $m_K$. The present version was made on 19 December 2026 by an editor session
(an AI agent) from four further notes and their audits:
\begin{itemize}[leftmargin=2em,itemsep=1pt]
\item \texttt{journal/N-phase15-complex-places.md} (Theorems~15.1, 15.2 and
Corollary~15.3 there are Theorem~\ref{lem:twoset}(b), (c) and the constant $\kappa_K$
of Theorem~\ref{thm:main} here), audited in\\ \texttt{journal/R-phase16-two-set-audit.md};
\item \texttt{journal/N-phase16-last-signatures.md} (Lemmas~16.A, 16.B, Theorems~16.1,
16.2 and Corollary~16.3 there are Lemmas~\ref{lem:vol}, \ref{lem:avoid},
Theorems~\ref{thm:packing}, \ref{thm:l0} and \ref{thm:kappa} here), audited in
\texttt{journal/R-phase17-packing-audit.md};
\item \texttt{journal/N-phase13-remaining-signatures.md}, Section~1.1 (Theorem~13b.1
there is Theorem~\ref{thm:l1} here), audited in
\texttt{journal/R-phase14-signatures-audit.md};
\item \texttt{journal/N-phase9-non-cm.md}, Section~2.1 (Lemmas~9.3 to 9.5 and inequality (2.3)
there are Proposition~\ref{prop:23} and Lemma~\ref{lem:residue} here), audited in\\
\texttt{journal/R-phase10-non-cm-audit.md} and derived again in the audit of the
packing bound.
\end{itemize}
The changes are listed in \texttt{journal/W-phase18-nc-paper-update.md}.
Section~\ref{sec:referee} lists where a referee should look first.

\paragraph{Review.} All readers were AI agents that took no part in writing the text
they read. \emph{No human has read this paper.}
\begin{itemize}[leftmargin=2em,itemsep=2pt]
\item \emph{Sections 1 to 5 of the first version} (audit A,
\texttt{journal/R-phase14-nc-paper-audit-A.md}), with the parts of \cite{DSCM} that are
transferred there: no error or gap. Probabilities: Theorem~\ref{thm:EQ} true as stated
$0.97$; Section~\ref{sec:EQ} a complete proof of it, given the classical theorems (H),
(D), (N), (P), (WA), (SW), $0.92$; Lemma~\ref{lem:R} correct $0.95$;
Lemmas~\ref{lem:fibre}, \ref{lem:reduced}, \ref{lem:count} and \ref{lem:X} correct
$0.96$. Sections~\ref{sec:not} to \ref{sec:sieve} are unchanged since that audit,
except for the new items (BM), (CNF), (Ch), ($\Xi$), (Mk), (Kr) in
Section~\ref{sub:cited}.
\item \emph{Sections 6 to 12 of the first version} (audit B,
\texttt{journal/R-phase14-nc-paper-audit-B.md}), taking Sections 3 to 5 and the cited
lemmas of \cite{DSCM} as given: no error or gap. Probabilities: the theorem with the
constant $m_K$ true as stated $0.93$; Sections 6 to 12 a complete proof of it, given
the inputs, $0.88$. The corrections requested by audits A and B were made
(\texttt{journal/W-phase15-nc-paper-fixes.md}). Sections~\ref{sec:setup},
\ref{sec:E}, \ref{sec:F} and the proof of Proposition~\ref{prop:limit} are unchanged
since that audit. In Sections~\ref{sec:NK}, \ref{sec:proof} and \ref{sec:cons} the
constant was changed; see the last item.
\item \emph{The sharp two-set inequalities} (\texttt{journal/R-phase16-two-set-audit.md},
an audit of the note, not of this text): both theorems correct and their proofs
complete, every displayed line derived again, the integrals checked to $30$ digits, no
counterexample in numerical searches. Probabilities: Lorentzian inequality $0.98$;
complex inequality $0.97$; that the constant of the first version becomes
$2^l6^sm_K$ when the new inequalities are inserted (the two-set inequality is used
once per place, in the form with the minimum, in the proof of
Theorem~\ref{thm:NKinf}, and nowhere else) $0.95$, given the first version.
\item \emph{The packing bound and the lower bound for $l=0$}
(\texttt{journal/R-phase17-packing-audit.md}, an audit of the note): correct, after two
rounding corrections that are made here ($1.533$ and $1.2158$ in
Theorem~\ref{thm:l0}). Probabilities: Lemmas~\ref{lem:vol} and \ref{lem:avoid} $0.99$;
Theorem~\ref{thm:packing} $0.98$; Theorem~\ref{thm:l0} $0.97$ given
Proposition~\ref{prop:23}, Lemma~\ref{lem:residue} and the sharp constant;
Theorem~\ref{thm:kappa} $0.96$ given its inputs, about $0.90$ with them. The same audit
derived Proposition~\ref{prop:23} and Lemma~\ref{lem:residue} again for $l=0$ and
arbitrary $w_K$, and tested every inequality on $1347$ fields.
\item \emph{The lower bound for $l\ge1$} (\texttt{journal/R-phase14-signatures-audit.md},
an audit of the note): Theorem~\ref{thm:l1} correct, probability $0.96$; the constant
$0.15925$ in it is not the best the proof gives.
Proposition~\ref{prop:23} and Lemma~\ref{lem:residue}: audited as statements of the
notes in \texttt{journal/R-phase10-non-cm-audit.md} (correct; tested on $4924$ pairs
$(F,q)$).
\item \emph{The present text of Section~\ref{sub:twoset} and of
Section~\ref{sec:kappa}, and the changes made to state the sharp constant}
(\texttt{journal/R-phase19-nc-paper-new-sections.md}; one reader, on 19 December 2026).
Read line by line as typeset: Lemmas~\ref{lem:sections} to \ref{lem:hyp}, both proofs
of Theorem~\ref{lem:twoset}(b), (c) and the proof of optimality; the induction of
Theorem~\ref{thm:NKinf} (the two-set inequality is used once for each place, for two
compact sections with unweighted Lebesgue measure, in the form with the minimum); the
last display of Section~\ref{sec:proof} and the upper bounds of
Proposition~\ref{prop:D} (both give exactly $\kappa_K=2^l6^sm_K$ with $m_K$ as in
\eqref{eq:mK}); all of Section~\ref{sec:kappa}, including the determinant computation
of Lemma~\ref{lem:reg}(b) and the power series bound for the complex factor in
Theorem~\ref{thm:packing}, the two proofs that are organised differently from the
notes; and the deduction of Corollary~\ref{cor:MSstar} from
\cite[Definition~10.1]{QR}. No error or gap was found, and every constant agrees with
the audited notes. One statement about the numerical searches was wrong and is
corrected: the smallest value of $\kappa_K^2$ found is $7.596$ (discriminant $-507$,
$l=1$), not $47.99$, which is the smallest value found with $l=0$. Chevalley's formula
(Ch), Lemma~\ref{lem:chev}, \eqref{eq:cnf1}, \eqref{eq:23} and
Theorem~\ref{thm:kappa} were tested on $11\,624$ fields with $h_F>1$, $r$ up to $6$
and $e$ up to $4$ included, without a failure (Section~\ref{sub:numerics}).
Probabilities given by this reader: Theorem~\ref{lem:twoset}(b) and (c) true $0.98$
and $0.97$; Section~\ref{sub:twoset} a complete proof of them, given (BM), $0.96$;
Section~\ref{sec:kappa} a complete proof of Theorem~\ref{thm:kappa}, given (CNF),
(Ch), ($\Xi$), (Mk), (Kr), (N), $0.96$; (Ch) correct in the form stated $0.98$;
Theorem~\ref{thm:kappa} true $0.97$; Corollary~\ref{cor:MSstar} true $0.85$, the
difference being the risk in Theorem~\ref{thm:main} itself.
\item \emph{Not read by anyone but the editor who typeset it:} the abstract, this
section and Section~\ref{sec:referee}, apart from the passages named above.
\end{itemize}
What the review did not do: the classical theorems were stated from memory by the
writers and by the referees and are \emph{still to be checked at a source}: Hecke's
theorem in the generality used here, Delange's theorem with an exponent that is not an
integer and with an additional holomorphic term, Hasse's norm theorem, and for
Section~\ref{sec:kappa} the class number formula, Chevalley's formula (Ch) and the
monotonicity ($\Xi$). Theorem~\ref{thm:EQ} was not tested numerically with $r=0$ and
$s\ge1$ together, with $h_F>1$, or with a nontrivial group $\cG$.
```

After:

```latex
Theorem~\ref{thm:EQ} was not tested numerically with $r=0$ and
$s\ge1$ together, with $h_F>1$, or with a nontrivial group $\cG$.
```

#### nc-10. Cited theorems: opening sentence (kept, neutral wording)

Before:

```latex
All statements in this subsection are quoted from memory; none was checked at a source.
```

After:

```latex
All statements in this subsection are quoted as we remember them; none was checked at a source.
```

#### nc-11. "the rest of the paper"; referee report: the section is independent of Parts I and III, and the passage from balanced boxes to the boxes of Inputs cm:in:A, cm:in:EQ is written out

Before:

```latex
This section proves the count of relative norms that the rest of the paper uses. For
CM fields it contains \cite[Inputs~2.1 and 2.2]{DSCM}; the proof follows
\cite[Section~7]{QR}, with the cone of totally positive elements replaced by a compact
group that remembers signs and arguments, and with local conditions at finite places.
It uses (H) for $F$ and for class characters of $K$, (D), (N), (P), (WA) and nothing
else.
```

After:

```latex
This section proves the count of relative norms that the rest of this part uses. The
proof is modelled on \cite[Section~7]{QR}, with the cone of totally positive elements
replaced by a compact
group that remembers signs and arguments, and with local conditions at finite places.
It uses (H) for $F$ and for class characters of $K$, (D), (N), (P), (WA) and nothing
else; in particular it uses no statement of \cite{QR} or of \cite{DSCM}.

For CM fields Theorem~\ref{thm:EQ} contains \cite[Inputs~2.1 and 2.2]{DSCM}. The theorem
is stated for balanced radii and the inputs for boxes of every shape, so we say how one
passes from one to the other. Let $K$ be a CM field. For the cell $\cD=\prod_\rho(0,1]$
the condition $t_R(\nu)\in\cD$ says that $\nu$ lies in the box with sides $X_\rho(R)$.
The theorem with $\Omega=\hnM$ is the first input for balanced radii
\textup{(}$\covol(\fn_0)=\sqrt{|d_F|}\,N\fa$\textup{)}, and dividing the count for $\Omega$
by the count for $\hnM$ gives the second input for balanced radii. For arbitrary radii
$R$ choose a unit $\epsilon\in\cO_K^\times$ with $R=\epsilon R'$ and $R'$ balanced
(Section~\ref{sub:units}). Multiplication by $N(\epsilon)$ maps $\cN_\fa$ onto itself, the
box with sides $X_\rho(R')$ onto the box with sides $X_\rho(R)$, and $\Omega$ onto
$N(\epsilon)\Omega$. The set $N(\epsilon)\Omega$ is compact and open, and
$\sn_M(N(\epsilon)\Omega)=\sn_M(\Omega)$, because at every $v\mid M$ multiplication by the
unit $N(\epsilon)$ preserves the Haar measure of $\fn_{0,v}$ and the set $N(\fa_v)$. A
compact open set $\Omega$ is a finite union of cosets of $M^j\hnM$ for some $j\ge1$, so
$N(\epsilon)\Omega$ depends only on the class of $N(\epsilon)$ modulo $M^j$, and only finitely
many sets $N(\epsilon)\Omega$ occur. Applying the theorem to each of them gives both inputs
uniformly in the shape of the box.
```

#### nc-12. "Theorem NC-A of the notes"

Before:

```latex
For $M=1$ and $\cD=\prod_\rho(0,c]\times\dots$ a signed box this is Theorem NC-A of the
notes \cite[Theorem~12.5]{QR}. Since $t_R(\nu)\in\cD$ means $\nu\in X\cD$ with
```

After:

```latex
For $M=1$ and $\cD=\prod_\rho(0,c]\times\dots$ a signed box this is
\cite[Theorem~12.5]{QR}. Since $t_R(\nu)\in\cD$ means $\nu\in X\cD$ with
```

#### nc-13. Reference to the audit removed

Before:

```latex
instance has $(e,l,s)=(2,1,0)$. (This is fix~2 of the audit
\texttt{journal/R-phase12-nc-audit.md}.)
```

After:

```latex
instance has $(e,l,s)=(2,1,0)$.
```

#### nc-14. Remark with numerical checks at the end of Section nc:sec:EQ: audits removed

Before:

```latex
\begin{remark}[Numerical checks from the audit]
The audit \texttt{journal/R-phase12-nc-audit.md} counted norms in signed boxes for four
fields with signatures $(1,1,0)$ and $(2,1,0)$, $r\in\{0,1,2\}$, up to $x=2^{27}$, by
Hasse's local test. Normalised by $x$ and $\sqrt{\log x}$ the counts are $5$ to $7\%$
above the limit and decrease like $1/\log x$; normalised by the number $n$ of points of
the box set and $\sqrt{\log n}$, as in the notes, the same data read $3\%$ below (this
is fix~3 of the audit). The counts for the two signs at the Lorentzian place agree to
```

After:

```latex
\begin{remark}[Numerical checks]
We counted norms in signed boxes for four
fields with signatures $(1,1,0)$ and $(2,1,0)$, $r\in\{0,1,2\}$, up to $x=2^{27}$, by
Hasse's local test. Normalised by $x$ and $\sqrt{\log x}$ the counts are $5$ to $7\%$
above the limit and decrease like $1/\log x$; normalised by the number $n$ of points of
the box set and $\sqrt{\log n}$, the same data read $3\%$ below. The counts for the two signs at the Lorentzian place agree to
```

#### nc-15. Same remark: "The audit of this paper found"

Before:

```latex
the density $1/\sqrt{\log|\mathrm N\nu|}$ is larger). The audit of this paper
(\texttt{journal/R-phase14-nc-paper-audit-A.md}, Section~4) found differences of $3.5\%$
```

After:

```latex
the density $1/\sqrt{\log|\mathrm N\nu|}$ is larger). A further computation found differences of $3.5\%$
```

#### nc-16. Bare number of [DSCM] made a citation (Lemma 4.3)

Before:

```latex
\emph{0. The block sieve.} \cite[Lemmas~4.1, 4.2, 4.3]{DSCM} are combinatorial. Lemma~4.3
```

After:

```latex
\emph{0. The block sieve.} \cite[Lemmas~4.1, 4.2, 4.3]{DSCM} are combinatorial. \cite[Lemma~4.3]{DSCM}
```

#### nc-17. "the form of this paper"

Before:

```latex
there. The dual basis is now taken for the form $\ip\cdot\cdot$ of this paper, which
```

After:

```latex
there. The dual basis is now taken for the form $\ip\cdot\cdot$ of this part, which
```

#### nc-18. Bare numbers of [DSCM] made citations (Lemmas 4.6, 4.7)

Before:

```latex
$\fc\fa$ is $\fc^{-1}\fa^*$, without conjugation. So: in Lemma~4.6 read
$\dist(\phi,\fc^{-1}\fa^*)$; in the proof of Lemma~4.7 the points $t_\fc$ lie in
```

After:

```latex
$\fc\fa$ is $\fc^{-1}\fa^*$, without conjugation. So: in \cite[Lemma~4.6]{DSCM} read
$\dist(\phi,\fc^{-1}\fa^*)$; in the proof of \cite[Lemma~4.7]{DSCM} the points $t_\fc$ lie in
```

#### nc-19. Bare number of [DSCM] made a citation (Input 2.1)

Before:

```latex
$x/\sqrt{\log x}$ into the count of norms by Input~2.1, is not needed.)
```

After:

```latex
$x/\sqrt{\log x}$ into the count of norms by \cite[Input~2.1]{DSCM}, is not needed.)
```

#### nc-20. Two-set theorem: reference to the note and its audit removed

Before:

```latex
Part (a) is quoted. Parts (b) and (c) are Theorems~15.1 and 15.2 of the note on the
two-set constants named in Section~\ref{sub:status}; the proofs below follow that note
and its audit. In both proofs the image set is unchanged when $W$ and $W'$ are exchanged,
```

After:

```latex
Part (a) is quoted. Parts (b) and (c) are proved below. In both proofs the image set is unchanged when $W$ and $W'$ are exchanged,
```

#### nc-21. Remark, item (4) about an earlier version: deleted

Before:

```latex
measure $4^e2^l\pi^s$, and $\vol\mathsf D=\pi^e2^l(\pi^2/6)^s$.
(4) An earlier version of this paper contained a proof, due to the referee of
Sections 6 to 12, that the diamond is optimal in Theorem~\ref{lem:twoset}(b) among
convex centrally symmetric sets $W=W'$. That statement is now a special case of the
theorem and the proof was removed.
\end{remark}
```

After:

```latex
measure $4^e2^l\pi^s$, and $\vol\mathsf D=\pi^e2^l(\pi^2/6)^s$.
\end{remark}
```

#### nc-22. Dedekind's discriminant theorem: "quoted from memory" in neutral wording

Before:

```latex
prime does (Dedekind's discriminant theorem, a classical fact that is also quoted
from memory), so $N\fd=\prod_{\fp\in\Ram}N\fd_\fp$; the
```

After:

```latex
prime does (Dedekind's discriminant theorem, a classical fact that is also quoted
without a check at a source), so $N\fd=\prod_{\fp\in\Ram}N\fd_\fp$; the
```

#### nc-23. "the constant of the notes, which is what was audited"

Before:

```latex
(We keep the constant $0.15925$ of the notes, which is what was audited; any constant up
to $0.1653$ is proved.) Finally $36\cdot0.15925=5.733>1$, $l\ge1$ and $e\ge1$, so
```

After:

```latex
(Any constant up
to $0.1653$ is proved; we keep $0.15925$.) Finally $36\cdot0.15925=5.733>1$, $l\ge1$ and $e\ge1$, so
```

#### nc-24. Remark nc:rem:l1: "the notes of Remark", pointer to the journal

Before:

```latex
For $m_K$ itself it gives $m_K\ge0.973$ only when $e\ge2.068\,s+2.20$; the notes of
Remark~\ref{rem:routes} were written to cover the other signatures and are not needed
once the constant is $\kappa_K$. (2) Theorem~\ref{thm:packing} can be used for $l\ge1$
```

After:

```latex
For $m_K$ itself it gives $m_K\ge0.973$ only when $e\ge2.068\,s+2.20$; the routes of
Remark~\ref{rem:routes} address the other signatures and are not needed
once the constant is $\kappa_K$. (2) Theorem~\ref{thm:packing} can be used for $l\ge1$
```

#### nc-25. Remark nc:rem:l1: pointer to the journal

Before:

```latex
less than $0.94673$ (a computed table in the note
\texttt{journal/N-phase16-last-signatures.md}, not a proof). This is why the two cases
```

After:

```latex
less than $0.94673$ (a computed table, not a proof). This is why the two cases
```

#### nc-26. Section "Notes for a referee": the subsection "Where to look first" and the paragraph on the fixes requested by the audit are deleted; the numerical checks are kept as a section

Before:

```latex
\section{Notes for a referee}\label{sec:referee}

\subsection{Where to look first}\label{sub:referee}

\begin{enumerate}[leftmargin=2em,itemsep=3pt]
\item \emph{Section~\ref{sec:EQ} \textup{(}Theorem~\ref{thm:EQ}\textup{)}.} It is new,
long, and was read by its two writers and then by the referee of Sections 1 to 5, who
checked the points below and found them correct. Points to check:
(a) Lemma~\ref{lem:char}(ii): that a character of ideals which agrees on principal
ideals with (local character)$\times$(character at infinity) is a Gr\"ossencharacter in
the sense of (H), and the argument by weak approximation that it is of the form $N^{it}$
only in the trivial case;
(b) the list of exceptional pairs $(\psi,\omega)$ in the proof of
Lemma~\ref{lem:weak}(i), in particular the case $r=0$, where the character $\sgn_E$
produces the factor $1+\sgn_E$;
(c) Step~4 of Proposition~\ref{prop:onecell}: the two families of pairs $(\phi,J)$ and
the identity $2^{-r}2^{1[r\ge1]}(1+1[r=0])=2^{1-r}$;
(d) Lemma~\ref{lem:G0}(b): the function $G_{h_0}$ is discontinuous only on a null set,
for cells with polar rectangles at complex places;
(e) Lemma~\ref{lem:integral}: the passage from norms of elements of $K$ to norms of
elements of $\fa$;
(f) Step~3 of the proof of Theorem~\ref{thm:EQ}: uniformity over balanced radii by
monotonicity in the cell.
The statement was tested numerically in one field with a complex place and with local
conditions (Section~\ref{sub:numerics}).
\item \emph{Theorem~\ref{thm:E}, Steps 1 to 3.} The orbit count \eqref{eq:Lprime} and
the claim that $L'$ does not depend on the window; the count of pairs $(m,\nu_2)$ by
\eqref{eq:C4}; the box-intersection step and the bounds \eqref{eq:Ybounds}; the passage
$\theta b\in\fM_\fa(Q_1,\sK_1;Y^{x,x'})\Rightarrow\theta\in\fM_\fa(Q,\sK;R)$; the order of
the choices in Step~5.
\item \emph{Lemma~\ref{lem:R}.} The proof is a list of changes to
\cite[Section~4]{DSCM}. The list was written in the first sitting; in the second
sitting items 2, 5 and 7 were rechecked (the inequality $|y|^2\ge g(N\fb)^{1/g}$, the
dual basis for the indefinite pairing, the interval factor), but the proof of
\cite[Lemma~4.7]{DSCM} was not reread line by line against item~3. The referee of
Sections 1 to 5 has since done this, for \cite[Lemmas~4.1 to 4.8]{DSCM}, and found the
transfer correct (\texttt{journal/R-phase14-nc-paper-audit-A.md}, Section~3).
\item \emph{Proposition~\ref{prop:F}, Steps 1, 3, 4, 6.} The normalisation
\eqref{eq:unfold} (covolume $1$); that $\psi'$ is a Gr\"ossencharacter modulo $M$ whose
infinity type is not of finite order at the places that are not Euclidean, so that (H)
is needed in its general form; compactness of $\{h_{\mathsf x}:\mathsf x\in Z_0\}$ in
$C(\Gamma_{\rm nc})$; the choice of reduced $d_\pi$; the identification of
$\int_{\Gamma_{\rm nc}}h_{\mathsf x_\pi}$ with an integral against $\sigma_{\infty,t}$.
\item \emph{Proposition~\ref{prop:limit}, Steps 2 and 3.} That $c_0$ and $\eta_0$ are
chosen from $F$ alone, before $\eps$; that both $H$ and $H_k$ vanish outside
$\sB_3\times\ha$, which is needed for Lemma~\ref{lem:red}, for
Lemma~\ref{lem:fibreprops}(b) and for Proposition~\ref{prop:F}; that $V^\circ_k$ is open
and bounded in $\FR^\circ\times\hnM$, as Lemma~\ref{lem:T} requires.
\item \emph{Theorem~\ref{lem:twoset}\textup{(b)}, \textup{(c)} and
Theorem~\ref{thm:NKinf}.} The text of Section~\ref{sub:twoset} is new and unread. Points
to check in (c): the two uses of (BM), for the sections and for the level sets
$A_t$, $B_u$; that \eqref{eq:cx3} follows from \eqref{eq:cx1} for all points of $G_a$ and
$G_b$, not only for boundary points; the weight $4q^3$ in \eqref{eq:cx4}; the step from
\eqref{eq:cx3} to \eqref{eq:cx5} through Lemma~\ref{lem:line}(ii); that $E_q\ne\emptyset$
for all $q<q_a$; the integration by parts and the antiderivative in Step~6; the algebra
that leads to $(x\cosh x-\sinh x)/(2\sinh^3x\cosh2x)$; Lemma~\ref{lem:hyp}. In (b): the
pairing $u(t)$ and the integral in Step~3. In Theorem~\ref{thm:NKinf} the two-set
inequality is used once for each place, for two compact sections with Lebesgue measure,
in the form with the minimum; the induction stays inside the class of sets of level $M$
with compact windows. The auditor of the note checked that the constant enters the
first version of this paper only there, in Proposition~\ref{prop:N} and in the last
display of Section~\ref{sec:proof}.
\item \emph{Citations into \cite{DSCM}} at Lemma~\ref{lem:fibre}(c),
Lemma~\ref{lem:reduced}(a), Lemma~\ref{lem:R}, Lemma~\ref{lem:X},
Theorem~\ref{thm:NKinf}, Lemma~\ref{lem:fibreprops}, Propositions~\ref{prop:N},
\ref{prop:F} (Steps 2, 3, 5, 7) and \ref{prop:limit} (Steps 0, 1). Each says what is
substituted. Numbers of statements and equations of \cite{DSCM}, \cite{DS} and \cite{QR}
were checked against compiled copies of the versions of 19 December 2026.
\item \emph{The cited theorems.} (H) is used for characters with arbitrary infinity
type, including the non-vanishing on $\re s=1$; (D) is used with exponents $\frac12$
and $\frac12-(1-z)\kappa_\gamma$ and in the form with an additional holomorphic term.
Both are quoted from memory, by the writers and by the referees, and are still to be
checked at a source, together with (N) and (BM).
\item \emph{Section~\ref{sec:kappa}, the arithmetic.} The text is new and unread.
Points to check: Lemma~\ref{lem:reg}(b), the column operations and the two blocks (the
note proves the same formula by an orthogonal decomposition of logarithmic lattices;
the auditors confirmed the formula numerically on several thousand fields);
Lemma~\ref{lem:chev}, the bookkeeping of the indices; the powers of $2$ and $\pi$ in the
proof of Proposition~\ref{prop:23}; the values $\xi(1)$ and $\xi(2)$ in
Lemma~\ref{lem:residue}; in Lemma~\ref{lem:avoid}, that a complex place enters $\Phi$ with
the first power of $2\cosh a-2\cos\varphi$ and the norm with the second; in
Theorem~\ref{thm:packing}, the measure of $V$ and the bound for the complex factor on
the disc of radius $2b'$ (the proof here uses a power series and differs from the
note, which maximises on circles); the constants $1.2158$, $3.0808$, $1.533$ of
Theorem~\ref{thm:l0} and $0.1344$, $2.4317$, $0.15925$ of Theorem~\ref{thm:l1}. All
numerical constants in Section~\ref{sec:kappa} were recomputed by the editor with $30$
digits and are rounded in the safe direction.
\item \emph{The classical inputs of Section~\ref{sec:kappa}.} (Ch) must be checked at a
source in exactly the form stated: ordinary class groups, the product of ramification
indices over all places with the real places that become complex counted, and the unit
index $[\cO_F^\times:\cO_F^\times\cap N(K^\times)]$. An error by a factor $2$ there would
change \eqref{eq:23} by that factor. The numerical tests of the audits support the form
used: the inequality of Lemma~\ref{lem:chev} was found to hold with equality in fields
of every signature tested, and \eqref{eq:23} to hold within $1\%$ of equality. The
referee of this section has since verified (Ch) itself, in the form stated, by counting
the classes fixed by $\tau$ in $11\,624$ fields (Section~\ref{sub:numerics}); this is
evidence for the form of the statement, not a substitute for a source. ($\Xi$)
is a standard consequence of the Hadamard product; the normalisation at complex places
is discussed where it is stated. If the true formula were smaller by a factor $2$, the bounds
$1.307$ and $1.533$ would become $0.653$ and $0.766$, below $0.94673$; so the corollary
does depend on the exact form.
\end{enumerate}

\paragraph{The fixes requested by the audit of the notes.} The audit of the notes on
which this paper is based (Section~8 of the file
\texttt{journal/R-phase12-nc-audit.md}) asked for four changes. (1) The statement attributed to Hall and Tenenbaum
(Theorem~01 of their book \emph{Divisors}) was misquoted in the notes; it was used there
for Proposition~R and the count of distances of full box sets. \emph{This paper does not
use that theorem}: the formula for $D(M(\fa,R))$ in Proposition~\ref{prop:D} is derived
from Proposition~\ref{prop:limit} and Theorem~\ref{thm:EQ}. (2) ``$r=0$ forces $e$ even''
and the remaining sign characters: Lemma~\ref{lem:hasse}(c) and the remark after it.
(3) The normalisation of the numerical data: stated in the remark at the end of
Section~\ref{sec:EQ}. (4) The exponent $e+l+s-1$: \eqref{eq:cosetcount} and the remark
after Lemma~\ref{lem:G0}.

\subsection{Numerical sanity checks}\label{sub:numerics}
```

After:

```latex
\section{Numerical checks}\label{sub:numerics}
```

#### nc-27. Numerical checks: "the fields of the audit"

Before:

```latex
decreases roughly like $1/\log x$, as for the fields of the audit.
```

After:

```latex
decreases roughly like $1/\log x$, as for the fields of the remark at the end of
Section~\ref{sec:EQ}.
```

#### nc-28. Numerical checks: "The referee of Sections 6 to 12 computed", pointer to the journal

Before:

```latex
\paragraph{Distances of subsets: an attempt to break the lower bound.} The referee of
Sections 6 to 12 computed $D(S)$ exactly for subsets of box sets of the quartic field of
discriminant $-507$ ($e=l=1$, $m_K=1.378$; scripts and logs in
\texttt{code/R/phase14b/}, \texttt{nc\_subsets.py}, \texttt{run\_R15.log}; the table is
taken from Section~4 of \texttt{journal/R-phase14-nc-paper-audit-B.md}). Let
```

After:

```latex
\paragraph{Distances of subsets: an attempt to break the lower bound.} We
computed $D(S)$ exactly for subsets of box sets of the quartic field of
discriminant $-507$ ($e=l=1$, $m_K=1.378$; scripts and logs in
\texttt{code/R/phase14b/}, \texttt{nc\_subsets.py}, \texttt{run\_R15.log}). Let
```

#### nc-29. Numerical checks: history of the computation, "The referee also solved"

Before:

```latex
diamond, whose limit is $\kappa_K=2m_K$. This is what Theorem~\ref{thm:main} now
asserts; when the computation was made, only the lower bound $m_K$ was proved and a
violation would have needed a ratio tending to less than $\frac12$. The referee also
solved, on grids of $60$, $120$ and $240$ cells, the linear programme for the best
```

After:

```latex
diamond, whose limit is $\kappa_K=2m_K$. This is what Theorem~\ref{thm:main}
asserts. We also
solved, on grids of $60$, $120$ and $240$ cells, the linear programme for the best
```

#### nc-30. Numerical checks: "The auditor of the note on" (two-set inequalities)

Before:

```latex
\paragraph{The two-set inequalities.} The auditor of the note on
Theorem~\ref{lem:twoset}(b), (c) searched for counterexamples (scripts and logs in
\texttt{code/R/phase16/}; the numbers are from Section~3 of
\texttt{journal/R-phase16-two-set-audit.md}). In $\R^2$: an optimiser over pairs of
```

After:

```latex
\paragraph{The two-set inequalities.} We searched for counterexamples to
Theorem~\ref{lem:twoset}(b), (c) (scripts and logs in
\texttt{code/R/phase16/}). In $\R^2$: an optimiser over pairs of
```

#### nc-31. Numerical checks: "The auditor of the note on" (lower bound)

Before:

```latex
\paragraph{The lower bound for $\kappa_K$.} The auditor of the note on
Section~\ref{sec:kappa} computed, in PARI, for $1347$ fields $K=F(\sqrt d)$ with $l=0$
or $l=1$, of degree up to $24$ and with $w_K$ up to $30$ (scripts and logs in
\texttt{code/R/phase17/}; Section~3 of \texttt{journal/R-phase17-packing-audit.md}):
```

After:

```latex
\paragraph{The lower bound for $\kappa_K$.} We computed, in PARI, for $1347$ fields $K=F(\sqrt d)$ with $l=0$
or $l=1$, of degree up to $24$ and with $w_K$ up to $30$ (scripts and logs in
\texttt{code/R/phase17/}):
```

#### nc-32. Numerical checks: "in the earlier audit"

Before:

```latex
$(F,q)$ of degree $4$ to $12$ in the earlier audit
\texttt{journal/R-phase10-non-cm-audit.md}.
```

After:

```latex
$(F,q)$ of degree $4$ to $12$ in an earlier computation.
```

#### nc-33. Numerical checks: "The referee of Sections ... of the present text computed"

Before:

```latex
\paragraph{Chevalley's formula and the lower bound, a second search.} The referee of
Sections~\ref{sub:twoset} and \ref{sec:kappa} of the present text computed, in PARI, for
```

After:

```latex
\paragraph{Chevalley's formula and the lower bound, a second search.} We computed, in PARI, for
```

#### nc-34. Numerical checks: "the counts of the audit"

Before:

```latex
\paragraph{Earlier checks.} See the remark at the end of Section~\ref{sec:EQ} for the
counts of the audit (signatures $(1,1,0)$ and $(2,1,0)$, $r=0,1,2$, both signs).
```

After:

```latex
\paragraph{Further checks.} See the remark at the end of Section~\ref{sec:EQ} for
counts of norms in signed boxes (signatures $(1,1,0)$ and $(2,1,0)$, $r=0,1,2$, both signs).
```

#### nc-35. Referee report ("Which result is needed?"): the theorem includes CM fields, and its proof does not use the inputs of Part III or any theorem of Part I

Before:

```latex
For CM fields the full model set has $D(M)\sim c_K\,n/\sqrt{\log n}$, so the full model
set is extremal there.
```

After:

```latex
The theorem includes the CM fields ($l=s=0$). For a CM field it is
\cite[Theorem~1.1]{DSCM}: there the lower bound for $|S|$ is written with the same
quantity, the volume of the window divided by the covolume of $\fa$. The proof given in
this part does not use \cite[Inputs~2.1 and 2.2]{DSCM}, and it uses neither
\cite[Theorem~1.1]{DSCM} nor \cite[Corollary~1.2]{DSCM}. The count of relative norms that
it needs is Theorem~\ref{thm:EQ}, which is proved in Section~\ref{sec:EQ} from the
classical theorems alone. The statements of \cite{DSCM} that are cited
(Section~\ref{sub:status} lists them) are lemmas whose proofs do not use the two inputs;
where a proof in \cite{DSCM} does use the asymptotic count of norms, the step is replaced
here (Lemma~\ref{lem:count}, the last line of the proof of Lemma~\ref{lem:X}, Step~7 of
the proof of Proposition~\ref{prop:F}). From \cite{QR} this part takes the definitions of
$m_K$ and of $\mathrm{MS}^*$ and no theorem. So for a CM field the present part proves
\cite[Theorem~1.1]{DSCM} without the theorems of \cite{QR} on norms in boxes.

For CM fields the full model set has $D(M)\sim c_K\,n/\sqrt{\log n}$, so the full model
set is extremal there.
```

#### nc-36. Referee report (rational Mertens estimate): the full form is restated, since the choice of $w_0$ in the block sieve of Part III needs the limit $\log2$ of the block sums

Before:

```latex
$y\ge3$; and \textbf{(M$_\Q$)}: $\sum_{p\le y}1/p=\log\log y+O(1)$,
$\prod_{p\le y}(1-1/p)\ge c/\log y$.
```

After:

```latex
$y\ge3$; and \textbf{(M$_\Q$)}: $\sum_{p\le y}1/p=\log\log y+B+O(1/\log y)$ with a constant
$B$, and
$\prod_{p\le y}(1-1/p)\ge c/\log y$, for $y\ge2$. This is the form stated in
\cite[Section~2.2]{DSCM}. The remainder $O(1/\log y)$ is needed, and a remainder $O(1)$
would not be enough: the block sieve \cite[Lemmas~4.1 to 4.3]{DSCM}, which is used in
Section~\ref{sec:sieve}, chooses its constant $w_0$ so that
$\sum_{w\le p\le w^2}1/p+6/\sqrt w\le1$ for all $w\ge w_0$, and this is possible because
the sum tends to $\log2<1$ as $w\to\infty$.
```

#### nc-37. Referee report (measure correction in Step 1 of the proof of Proposition nc:prop:F): the Haar probability measure of the quotient is the image of the restriction of $\gamma^+$ to a fundamental domain; identity (nc:eq:unfold) is unchanged

Before:

```latex
$\mathsf D$ a fundamental domain of $U^1$ in $K^1_\R$, so it has $\gamma^+$-measure $1$:
the Haar probability measure of $\Gamma_{\rm nc}$ is the image of $\gamma^+$, and for
every continuous function $h$ on $\Gamma^+$ of the form
```

After:

```latex
$\mathsf D$ a measurable fundamental domain of $U^1$ in $K^1_\R$, so it has
$\gamma^+$-measure $1$. The Haar probability measure of $\Gamma_{\rm nc}$ is the image,
under the quotient map, of the restriction of $\gamma^+$ to $\mathsf D\times\Gamma_f$:
this image has mass $1$, and it is invariant because $\gamma^+$ is invariant and every
translate of $\mathsf D\times\Gamma_f$ is again a fundamental domain. (The image of
$\gamma^+$ itself is not a probability measure; it has infinite mass when $k\ge1$.) The
translates $(\mathsf D\times\Gamma_f)\kappa(u)$, $u\in U^1$, are disjoint and cover
$\Gamma^+$. Summing the integrals of $h_0$ over these translates we get, for
every continuous function $h$ on $\Gamma^+$ of the form
```

#### nc-38. Referee report, page 9, item 1: the question of Remark nc:rem:twoset(4) is answered; the geometric-mean form is stated as Proposition nc:prop:geomean with the proof of the report, which was checked against Step 3 of the proof of (b), (nc:eq:cx7), the value of $I(\kappa)$ and Lemma nc:lem:hyp

Before:

```latex
(4) The inequalities are proved with $\min(|W|,|W'|)$, which is the form that
Theorem~\ref{thm:NKinf} needs. We do not know whether they hold with
$\sqrt{|W|\,|W'|}$; the proofs above do not give this.
\end{remark}
```

After:

```latex
(4) The inequalities are stated with $\min(|W|,|W'|)$, which is the form that
Theorem~\ref{thm:NKinf} needs. They also hold with $\sqrt{|W|\,|W'|}$; see
Proposition~\ref{prop:geomean}.
\end{remark}

\begin{proposition}[Geometric mean form]\label{prop:geomean}
Let $W,W'$ be nonempty compact sets as in Theorem~\ref{lem:twoset}. Then
\begin{enumerate}[label=\textup{(\alph*)}]
\item if $W,W'\subset\C$, then
$\Leb\{|w-w'|^2:\ w\in W,\ w'\in W'\}\ge\frac4\pi\sqrt{|W|\,|W'|}$;
\item if $W,W'\subset\R^2$, then
$\Leb\{(x-x')(y-y'):\ (x,y)\in W,\ (x',y')\in W'\}\ge\sqrt{|W|\,|W'|}$;
\item if $W,W'\subset\C^2$, then the planar measure of
$\{(z_1-z'_1)(z_2-z'_2):\ z\in W,\ z'\in W'\}$ is at least $\frac6\pi\sqrt{|W|\,|W'|}$.
\end{enumerate}
The constants are best possible, by the examples of Theorem~\ref{lem:twoset}, in which
$W=W'$.
\end{proposition}

Parts (b) and (c) are due to the referee report \cite{chatgpt-report}, which observed that the proofs of
Theorem~\ref{lem:twoset}(b), (c) give them if the weighted sum of the two measures is
kept until the last step. Since $\min(|W|,|W'|)\le\sqrt{|W|\,|W'|}$, the proposition
contains Theorem~\ref{lem:twoset}. It concerns the local inequalities only: a theorem on
the distances between two different dense subsets of a box set would need its own
transfer argument, which we do not give.

\begin{proof}
We may assume $|W|>0$ and $|W'|>0$, and we write $A=|W|$, $B=|W'|$. Both sides of each
inequality are unchanged when $W$ and $W'$ are exchanged.

(a) By \cite[Lemma~3.7]{DS} the measure is at least
$\frac1\pi(\sqrt A+\sqrt B)^2\ge\frac4\pi\sqrt{AB}$.

(b) We use the notation of the proof of Theorem~\ref{lem:twoset}(b), with $h_a\le h_b$
and $\lambda=h_a/h_b$. Step~3 of that proof gives $A+\lambda B\le2M$ if $\lambda=1$, and
\[
   A+\lambda B\ \le\ 2M\,\frac{\lambda x}{1-\lambda}\qquad(\lambda=e^{-x}<1,\ x>0).
\]
By the inequality of arithmetic and geometric means, $A+\lambda B\ge2\sqrt{\lambda AB}$. For
$\lambda=1$ this gives $\sqrt{AB}\le M$. For $\lambda<1$ it gives
\[
   \sqrt{AB}\ \le\ M\,\frac{x\sqrt\lambda}{1-\lambda}=M\,\frac{x}{e^{x/2}-e^{-x/2}}
   =M\,\frac{x/2}{\sinh(x/2)}\ <\ M
\]
by Lemma~\ref{lem:hyp}.

(c) We use the notation of the proof of Theorem~\ref{lem:twoset}(c), with $q_b\le q_a$,
$\kappa=q_b/q_a$ and $c^2=\pi M$. By \eqref{eq:cx7}, $A+\kappa^{-4}B\le c^2I(\kappa)$, and
$A+\kappa^{-4}B\ge2\kappa^{-2}\sqrt{AB}$. For $\kappa=1$ we have $I(1)=\frac13$, so
$2\sqrt{AB}\le\pi M/3$. For $\kappa=e^{-x}<1$ the value of $I(\kappa)$ found in Step~6 gives
\[
   2e^{2x}\sqrt{AB}\ \le\ \pi M\,\frac{e^{2x}(x\cosh x-\sinh x)}{\sinh^3x},\qquad
   \sqrt{AB}\ \le\ \frac{\pi M}2\cdot\frac{x\cosh x-\sinh x}{\sinh^3x}\ <\ \frac{\pi M}6
\]
by Lemma~\ref{lem:hyp}. In both cases $M\ge\frac6\pi\sqrt{AB}$.
\end{proof}
```

#### nc-39. Open problems of the introduction: the geometric-mean form is no longer open (Proposition nc:prop:geomean)

Before:

```latex
Theorem~\ref{lem:twoset}(b), (c), and the form of these inequalities with
$\sqrt{|W|\,|W'|}$ in place of $\min(|W|,|W'|)$ (Remark~\ref{rem:sharp}); the true
```

After:

```latex
Theorem~\ref{lem:twoset}(b), (c), and in Proposition~\ref{prop:geomean}
(Remark~\ref{rem:sharp}); the true
```

#### nc-40. Numerical checks: "this form is not proved" replaced by the reference to Proposition nc:prop:geomean

Before:

```latex
optimiser found no ratio below $1.0078$ in $\R^2$; this form is not proved.
```

After:

```latex
optimiser found no ratio below $1.0078$ in $\R^2$, in agreement with
Proposition~\ref{prop:geomean}(b).
```

#### nc-41. Referee report, numerical precision: $0.9730^2=0.946729$ exactly; $0.94673$ is an upper bound for it

Before:

```latex
The number to beat is $0.9730^2=0.94673$ (Corollary~\ref{cor:MSstar} and the paragraph
```

After:

```latex
The number to beat is $0.9730^2=0.946729<0.94673$ (Corollary~\ref{cor:MSstar} and the paragraph
```


#### Opening paragraph of the part (tools/opening-nc.tex), written from the abstract

```latex
This part treats the conjugation-stable fields that are not CM. Let $K\subset\C$ be a
number field that is stable under complex conjugation and not contained in $\R$, and let
$F=K\cap\R$. Among the places of $F$ let $e$ be real with $K\otimes_FF_\rho=\C$
(Euclidean), $l$ real with $K\otimes_FF_\rho=\R\times\R$ (Lorentzian) and $s$ complex.
The field is CM exactly when $l=s=0$. For a fractional ideal $\fa$ of $K$ and radii $R$
let $M(\fa,R)$ be the set of $z\in\fa$ all of whose conjugates satisfy
$|\sigma z|\le R_\sigma$: a finite subset of the plane. We prove that for every
$\delta>0$ every subset $S\subseteq M(\fa,R)$ of density at least $\delta$ determines at
least $(1-o(1))\,\kappa_K\,|S|/\sqrt{\log|S|}$ distinct distances, where
\[
  \kappa_K=2^l6^s\,m_K,\qquad
  m_K=\beta_K(2/\pi)^e(1/2)^l(1/2\pi)^s\sqrt{|d_F|\,N\fd_{K/F}},
\]
and $\beta_K$ is the density constant of relative norms. The constant $\kappa_K$ is best
possible: a diamond-shaped subset of positive density attains it. The error term is
ineffective. For CM fields this is the theorem of Part~\XREF{part:III}, with
$\kappa_K=m_K=c_K$. When $l+s\ge1$ the norm fibres are infinite (they are finite unions of
orbits of a unit group of rank $l+s$), and the proof has to be reorganised: fibres are
counted modulo that group, the window is put into the fibre sums, and types of norms
with a small coordinate at a place that is not Euclidean are discarded. We give complete
proofs of every step that differs from Part~\XREF{part:III}, including the count of
relative norms by sign, argument and local type. The value of the constant comes from two
sharp inequalities for two compact sets, proved here: for $W,W'\subset\R^2$ the set of
products $(x-x')(y-y')$ has measure at least $\min(|W|,|W'|)$, and for $W,W'\subset\C^2$
the set of products $(z_1-z_1')(z_2-z_2')$ has planar measure at least
$\frac6\pi\min(|W|,|W'|)$. Unlike the CM case, $\kappa_K$ is not the constant of the full
model set, which is $4^l16^sm_K$. Our second result is a lower bound that holds in every
field that is not CM, in every degree and signature: $\kappa_K^2\ge1.307$, so
$\kappa_K>1.143$. Its proof is a packing argument for the group of units of relative
norm $1$, which uses that $N_{F/\Q}\bigl((u-1)(u^{-1}-1)\bigr)$ is a nonzero integer,
together with the analytic class number formula; it uses no list of fields, no table
and no computer certificate. Consequently the hypothesis $\mathrm{MS}^*(K,\kappa)$ of
Part~\XREF{part:I} (Definition~\XREF{qr:def:MSstar}) holds for every field $K$ that is
not CM and every $\kappa\le1.143$, in particular for $\kappa=0.9730$. The proofs rest on
classical theorems (Hecke, Delange, Hasse, Brunn--Minkowski, the class number formula,
Chevalley's formula for ambiguous classes, the monotonicity of the completed zeta
function) whose statements were not checked at a source; see
Section~\XREF{nc:sub:status}.
```

## 10. Revision after the referee report

Date: 19 December 2026. The report is `sources/chatgpt-referee-report-2026-12-19.txt` (ChatGPT, on QR, ST, CM,
NC). It was read as a colleague's report: each point about ST, CM or NC was located in the sources, checked,
and applied only where it is right. All changes are entries of `tools/edits-{ds,cm,nc}.txt` (new entries at
the end of each file, or changed new texts of earlier entries) and of `tools/opening-{ds,cm}.tex`; the parts
were regenerated with `merge.py`. `part1.tex`, `part1-bib.tex`, `preamble.tex`, `master.tex` and `paper/` were
not touched. Part II now has 44 hand edits, Part III 15, Part IV 41 (sections 7 to 9 above are regenerated).

### 10.1 Rational Mertens estimate (report p. 5, "CM §4 and NC §§5-7")

Checked: NC item (M$_\Q$) read $\sum_{p\le y}1/p=\log\log y+O(1)$, while the block sieve of Part III
(before Lemma cm:lem:comb) chooses $w_0$ with $\sum_{w\le p\le w^2}1/p+6/\sqrt w\le1$ for $w\ge w_0$, which
needs the block sum to tend to $\log2$; a remainder $O(1)$ does not give this. The report is right. Part IV
uses that block sieve by citation (Lemma nc:lem:R, item 0).
Changed (nc): item (M$_\Q$) of "Cited theorems" now states $\log\log y+B+O(1/\log y)$, as in Part III, and
says why the remainder is needed.

### 10.2 Measure in Step 1 of the proof of Proposition nc:prop:F (report p. 6, "NC §9")

Checked: the text said that the Haar probability measure of $\Gamma_{\rm nc}=\Gamma^+/\kappa(U^1)$ is the image
of $\gamma^+$. The image of $\gamma^+$ has infinite mass when $l+s\ge1$ (and mass $w_K$ when $l=s=0$). The
report is right. With $\mathsf D$ a measurable fundamental domain, the image of the restriction of $\gamma^+$
to $\mathsf D\times\Gamma_f$ is an invariant measure of mass 1, and
$\int_{\Gamma_{\rm nc}}h=\sum_u\int_{(\mathsf D\times\Gamma_f)\kappa(u)}h_0\,d\gamma^+=\int_{\Gamma^+}h_0\,d\gamma^+$,
which is identity (nc:eq:unfold) as printed. The identity is the only thing used later (in Step 6 of the same proof),
so nothing downstream changes.
Changed (nc): the sentence before (nc:eq:unfold).

### 10.3 Numerical precision (report pp. 7, 8)

- $1296\cdot0.9262/(4\pi^4)$: Part IV already has $0.92625$ in the proof of the bound
  ($b^2\ge0.92625\cdot2^{-2-e/s}$, $1296\cdot0.92625/(4\pi^4)=3.08087\ldots\ge3.0808$). No change. The
  constant $0.9262$ is in QR (Part I), not in Parts II to IV. The neighbouring decimals were recomputed:
  $12/\pi^2=1.215854$, $7776(\log2)^2/\pi^7=1.23696$, $\frac1\pi1.2158^3\cdot3.0808=1.7624$,
  $\frac1\pi1.2158\cdot3.0808^2=3.673$, $1.143^2=1.3064<1.307$; all are rounded in the safe direction.
- $c_\square=c_{\Q(i)}=0.97303977\ldots$ and $c_\triangle=c_{\Q(\sqrt{-3})}=0.70449843\ldots$ (values of the
  report; they agree with $0.973040$, $0.704498$ in the numerical section of Part II). Wrong or unsafe uses
  found and changed:
  - cm, proof of Corollary cm:cor:MSstar ("CM p. 28"): "$c_{K_0}\ge0.97304$" was false for $K_0=\Q(i)$; now
    "$c_{K_0}\ge c_{\Q(i)}$".
  - cm, Corollary cm:cor:MSstar: "$c_{\Q(i)}=0.97304\ldots$" now "$0.97303\ldots$"; "$0.7045/0.9=0.783$" now
    "$c_{\Q(\sqrt{-3})}/0.9=0.78277\ldots$".
  - cm, introduction and opening paragraph; ds, (ds:eq:cO), the display at the end of the Eisenstein section and
    the opening paragraph: "$0.7045\ldots$" (not a truncation) now "$0.70449\ldots$", "$0.9730\ldots$" now
    "$0.97303\ldots$" (as in Part I).
  - ds, CM subsection and the Erdős–Fishburn section: the constants are named; the threshold is
    "$c<0.9\,c_{\Q(i)}=0.87573\ldots$".
  - ds, two statements of the conjecture of Balaji et al.: "$c_{\Z[\omega]}\,n/\sqrt{\log n}$" in place of
    "$0.7045\,n/\sqrt{\log n}$"; where their rounded values are quoted they are marked "rounded".
  - nc: "$0.9730^2=0.94673$" now "$0.9730^2=0.946729<0.94673$" (the later comparisons with $0.94673$ are
    comparisons from above or of numbers far from it, and stay).
- Left as they are: "$\kappa_0<0.9730$", "$\kappa=0.9730$", "$c<c_0\min(\theta,0.9730)$" (here $0.9730$ is a
  lower bound of $c_{\Q(i)}$, which is the safe direction), and limits quoted in the numerical sections.

### 10.4 Geometric-mean form of the two-set inequalities (report p. 9, item 1)

Checked against the proof of Theorem nc:lem:twoset. (b): Step 3 gives $A+\lambda B\le2M\lambda x/(1-\lambda)$
($\lambda=e^{-x}$), with $A=|W|$, $B=|W'|$, after the exchange that makes $h_a\le h_b$, which does not change
$\sqrt{AB}$ or the image; with $A+\lambda B\ge2\sqrt{\lambda AB}$ this is
$\sqrt{AB}\le M(x/2)/\sinh(x/2)<M$. (c): (nc:eq:cx7) gives $A+\kappa^{-4}B\le\pi M\,I(\kappa)$ with
$I(\kappa)=e^{2x}(x\cosh x-\sinh x)/\sinh^3x$; with $A+\kappa^{-4}B\ge2e^{2x}\sqrt{AB}$ and Lemma nc:lem:hyp
this is $\sqrt{AB}<\pi M/6$. The cases $\lambda=1$, $\kappa=1$ are direct. Both derivations of the report are
correct. The Euclidean case is immediate from Lemma ds:lem:Linf, which has $(\sqrt A+\sqrt B)^2/\pi$.
Changed (nc): Remark nc:rem:twoset(4) now points to the new Proposition nc:prop:geomean (statement, proof,
attribution to the report, `\cite{chatgpt-report}`); the "Open" paragraph of the introduction and the last
sentence of the numerical paragraph on the two-set inequalities no longer call this form open. The
proposition says that it concerns the local inequalities only (no theorem on two different dense sets is
claimed). `tools/build_bib.py`: new item `chatgpt-report` (42 items). Part I cites the same report with the
key `referee`, which `part1-bib.tex` did not define when this was written: the integrator should keep one
key (if `chatgpt-report` moves to `part1-bib.tex`, remove it from `ITEMS` in `build_bib.py`).

### 10.5 Points that the report confirms, and whether Part IV says them explicitly

- Order of the choices in the proof of Proposition nc:prop:limit ("NC §§8 and 10"): stated before the proof
  ("the limit function $F$; the constants $c_0$ and $\eta_0$; $\eps$; $(Q,\sK)$; the smoothing level $k$; the
  index $i$") and in Step 2. No change.
- "The window is fixed before letting the box grow": Step 5 of the proof of Theorem nc:thm:E ("the order of
  the choices": $\eps_1$, then the window, then $Q$, $\sK$, $x_0$) and Remark nc:rem:Eremarks(1). No change.
- Exceptional characters in Section nc:sec:EQ (twists of the form $N^{it}$ are isolated; weak approximation
  leaves the trivial and the quadratic character): written out there. No change.
- The factor $2^{1-r}$: the identity $2^{-r}2^{1[r\ge1]}(1+1[r=0])=2^{1-r}$ is in the proof of Theorem
  nc:thm:EQ. No change.
- The covolume conversion: (nc:eq:covolratio) and the last display of the proof of Theorem nc:thm:main. No
  change.
- New sentence (nc, beginning of Section nc:sec:EQ): how Theorem nc:thm:EQ, stated for balanced radii, gives
  Inputs cm:in:A and cm:in:EQ for boxes of every shape (multiply by the norm of a unit; a compact open set is
  a union of cosets of $M^j\hat{\mathfrak n}_{0,M}$, so only finitely many sets $N(\epsilon)\Omega$ occur). This
  is the argument that the report gives under "Which result is needed?".

### 10.6 Dependence between the parts (report p. 5, "Which result is needed?")

Checked by listing every reference to a label `qr:` in the generated parts and every use of Inputs cm:in:A,
cm:in:EQ.

- Part II: no statement of Part I is used in a proof. `qr:thm:B`, `qr:thm:C` occur in the survey subsection
  on CM fields and `qr:thm:main`, `qr:thm:C` in the section on the Erdős–Fishburn problem.
- Part III: the proof of Theorem cm:thm:main uses Input cm:in:A $=$ `qr:thm:A` (in the proofs of Lemma
  cm:lem:X, of Proposition cm:prop:F, Step 7, of Lemma cm:lem:T and in the final computation of the constant)
  and Input cm:in:EQ $=$ `qr:thm:PCM`(a) (in the proof of Lemma cm:lem:T). Corollary cm:cor:MSstar uses
  `qr:def:MSstar` (a definition) and, for the uniform statement, `qr:thm:C`. `qr:thm:B` is used for the
  definition of $c_K$ and in remarks; `qr:sec:modelsets`, `qr:sub:cited`, `qr:sec:main`, `qr:rem:mainremarks`,
  `qr:cor:CMcase`, `qr:thm:main` occur in comments on the consequences.
- Part IV: no theorem of Part I is used. `qr:eq:mK` and `qr:def:MSstar` are definitions; `qr:sec:modelsets`
  (the model of the proof of Theorem nc:thm:EQ), `qr:thm:NCA` (a special case, for comparison) and
  `qr:thm:main` (the application) are not used in proofs. Part IV cites lemmas of Part III; where the proof in
  Part III uses Input cm:in:A the step is replaced in Part IV (Lemma nc:lem:count; the last line of the proof
  of Lemma nc:lem:X; Step 7 of Proposition nc:prop:F), and the count of norms is Theorem nc:thm:EQ, whose proof
  cites nothing from Parts I and III except Definition cm:def:local. Theorem nc:thm:main is stated for every
  signature, and for $l=s=0$ it is Theorem cm:thm:main.
- So the main theorem of Part IV for a CM field does not depend on the subsection `qr:sub:EQ` of Part I
  ("Norms in boxes with local conditions"), nor on `qr:thm:A`. The report is right on this point. There is no
  circularity: Part IV uses neither Theorem cm:thm:main, nor Corollary cm:cor:MSstar, nor the two inputs.
- Changed (cm): the subsection "Inputs and classical theorems" and the opening paragraph now say that the two
  inputs are proved in Part I and again, independently, in Part IV, and that there is no circularity.
  Changed (nc): a paragraph after Theorem nc:thm:main states the same from the side of Part IV; the first
  paragraph of Section nc:sec:EQ says that the proof uses no statement of Parts I and III.
- Not checked line by line: that every lemma of Part IV remains correct in the degenerate case $l=s=0$
  (empty products over the places that are not Euclidean). The statement of Theorem nc:thm:main, the last
  sentence of its proof and the report all include this case.

### 10.7 Authorship and provenance wording

Part II: "A research note by another AI system, ChatGPT-Astra" now "A research note by ChatGPT-Astra". No
other sentence about authorship, sessions, phases, journal files or probabilities was found in the generated
parts (search for session, probabilit, AI, agent, Claude, author, campaign, journal/, audit, referee, reviewer,
working notes, draft, phase). Kept on purpose: names of code folders (`R/phase9/`, `code/R/phase17/`, ...),
the remarks that classical theorems are "quoted as we remember them" and were not checked at a source, and
"an earlier version of this part" in the two places of Part II that describe the note of ChatGPT-Astra.
The sentence of section 5b above, "the paper's authors include Claude", describes the earlier state; with a
human author line "we" needs no change in Parts II to IV.

### 10.8 Report points not adopted, or outside Parts II to IV

- Pages 1 to 4 and 8 (the dependence on Price, the reduction, QR Theorem 9.11(a), QR Lemma 11.11, the
  corrections to QR pp. 20, 66, 69, 71, 75), the shorter separation argument for CM fields (p. 7) and item 2
  of p. 9 concern Part I. Nothing was changed for them here.
- "Use NC Theorem 1.1 for all signatures" (p. 1, item 2): Part III keeps its own proof with the two inputs
  from Part I; the independent route through Part IV is now stated in both parts. Removing the inputs from
  Part III would be a rewriting of its proofs, which was not asked.
- The other confirmations on NC §§3, 5 to 7, 9, 10 and 12 (p. 5 to 7) call for no change.

### 10.9 Tools and compilation

`merge.py` unchanged. `build_bib.py`: one new item. `write_journal.py`: appends this file
(`tools/journal-revision.md`). `verify.py`: 0 hunks not explained in the three parts; every piece of
mathematics that is not verbatim in the sources lies in the new text of a hand edit (14, 5 and 52 pieces) or in
an opening paragraph (2 pieces, the two truncated constants). In Part IV edit 35 (the paragraph after Theorem
nc:thm:main) is reported as "not seen as a hunk of its own" because it is adjacent to edit 3.
Compilation of `master.tex` (output directory `/tmp/agentB`): 179 pages; no multiply defined label; no
undefined reference to a label `ds:`, `cm:`, `nc:`; no undefined citation of Parts II to IV. The errors and
warnings that remain come from Part I as it stood during this revision: `\csq` is used in `part1.tex` and is
not defined in `preamble.tex` (72 errors, all of this kind; with `\providecommand{\csq}{c_{\square}}` the
compilation has no error), the citation `referee` and the label `qr:sec:provenance` are undefined.
The labels of Part I that Parts II to IV reference (section 6) are unchanged.
