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
