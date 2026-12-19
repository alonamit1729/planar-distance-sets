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
