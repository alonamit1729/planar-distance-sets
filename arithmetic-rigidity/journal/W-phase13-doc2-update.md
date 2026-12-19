# W, phase 13: Document 2 updated for phases 11 and 12

Date: 2026-12-19. Writer session. File changed: `paper/quadratic-rigidity.tex` (and `.pdf`, now 86 pages; was 77).
Build: `latexmk -pdf -interaction=nonstopmode quadratic-rigidity.tex`, exit 0, no undefined references, no
LaTeX warnings; one overfull box (13.6pt, the display of Theorem 12.4, which this update did not touch).
`latexmk -c` run afterwards (without a file argument, so it cleaned aux files of every `.tex` in `paper/`; if another
writer was compiling at that moment, they only need to recompile).
No git command was run. No other paper was edited. Nobody has read this update.

Sources read: `JOURNAL.md` phases 9 to 12; `D-phase11-ms-cm.md`, `R-phase12-ms-cm-audit.md`, `N-phase11-ms-nc.md`,
`R-phase12-nc-audit.md`, `N-phase12-ms-nc-dense.md`, `P2-audit-sec18-22.md`, `R-phase10-doc2-final-read.md`;
`paper/dense-subsets-cm.tex` (abstract, Theorem 1.1, Corollary 1.2, its citations of this report).

## 0. Numbering

All earlier numbers are unchanged. `dense-subsets-cm.tex` cites this report by number (Theorems 7.1, 7.2, 7.3,
9.11(a), Definition 10.1, Statement 10.4, Theorem 11.1, Remark 11.2(3), Corollary 11.3); all still correct.
- Statement 10.4 is now **Theorem 10.4** (label `st:MSCM` kept).
- New: Corollary 10.5 (`cor:MSstarCM`); Theorem 11.5 (`thm:priceonly`), Corollary 11.6 (`cor:noncm`), in a new
  Section 11.3 placed after Remark 11.4; Theorem 12.5 (`thm:NCA`), Proposition 12.6 (`prop:R`), Theorem 12.7
  (`thm:NCB`), Theorem 12.8 (`thm:MSnc`), Proposition 12.9 (`prop:D`), Computation 12.10 (`comp:diamond507`), in a
  new Section 12.4 placed after "Lower bounds for m_K".
- Corollary 11.3 was kept as a corollary (not renamed) because the CM paper cites it by that name; the
  "displayed theorem" asked for is Theorem 11.5.
- Section numbers after 11.2 and 12.3 shift by one (11.3 "What the theorem does not say" is now 11.4; 12.4, 12.5
  are now 12.5, 12.6). Section 14.5 is unchanged.

## 1. List of changes

Front matter
1. Date line: "second version, updated after phases 11 and 12".
2. Abstract rewritten from "The main outcome ..." on: three outcomes (i) unconditional, (ii) conditional on Price
   only, (iii) open; states NC-B, the status of MS_nc, and what remains.
3. "Who did what": D also phase 11, N phases 8, 9, 11, 12; three sentences on phases 11 to 13 and that the update
   is unread.

Section 1
4. 1.1 Summary rewritten. (i) dense-subset theorems for all CM fields with sharp constant (auditor's 0.95 / 0.85),
   c_K >= 1.066, norm Kneser. (ii) on Price only: K(P) = Q(sqrt -3) or not CM, for c < 0.8757 (Theorem 11.5).
   (iii) open: the manuscript (second reading of Sections 18 to 22 mentioned); non-CM fields (NC-B, MS_nc and its
   status, Corollary 11.6, the remaining ranges, 18 signatures, sextic bound unreviewed); exact extremizers versus
   near-extremal; effectivity.
5. 1.4 Main chain: one sentence added to the lead; the bullets on "other CM fields" and "not CM" rewritten; the
   closing "Consequently" paragraph now says "on Price's three assertions alone" and adds Corollary 11.6.
6. 1.5 Status table: new rows in "Proved here, and reviewed or audited" for MS_CM (Theorem 10.4, Corollary 10.5)
   and for NC-A, Proposition R, NC-B; the MS_CM row removed from "Proof draft"; row for Corollary 11.3 / Theorem
   11.5 now "on (A), (B'), (C_theta) only"; new row for Corollary 11.6; new group "Written in notes, conditional
   on an unwritten input, not reviewed" with MS_nc and Proposition D; the "open" row on non-CM fields reworded
   (NC-EQ; m_K in degree >= 8 outside Theorem 12.4; sharp dense-subset constant).
7. "Relation to the companion documents": paragraph on [DSCM] and the numbers it cites.

Section 3
8. 3.2 Targets table: rows 4 and 6 updated (CM: theorem audited once; non-CM: not established, pointer to
   Theorem 12.8; conclusion on Price alone). Paragraph after the table: "once the proof draft is completed"
   replaced by a reference to Theorem 10.4.

Section 6 (Price)
9. 6.5 (a) and (b): the second reader's confirmations added (list of uses of the distance hypothesis; the
   quantitative form of the box proposition).
10. 6.6 intro: "each segment exactly one reader, except Sections 18 to 22".
11. Table 2, row "Sections 18-22": verdict and probabilities of the second reading added (0.80 / 0.95 next to
    0.65 / 0.90).
12. New paragraph "Second reading of Sections 18 to 22 (phase 11)": all 23 statements correct, three wording
    points (l. 5564, 5595-5597, 6247), the three riskiest steps resolved, remaining dependency on Sections 13 to
    17, probabilities, citations still from memory.
13. The product of the readers' numbers: 0.25 / 0.65 with the first reader's figures, 0.31 / 0.69 with the
    second's (0.75 x 0.80 x 0.80 x 0.85 x 0.75 = 0.306; 0.92 x 0.92 x 0.95 x 0.95 x 0.90 = 0.688). My arithmetic.

Section 8
14. Computation 8.x: "Statement 10.4" -> "Theorem 10.4".

Section 10
15. Intro: MS_CM now a theorem. Remark 10.2: status of MS(K,1) and MS4 updated.
16. Section 10.3 retitled "All CM fields" and rewritten: Theorem 10.4 with the statement of [DSCM] Theorem 1.1
    (density measured by volume / covolume, n_1 depends on the ideal class, all shapes, ineffective) and status
    "Theorem, audited once; full proof in [DSCM]; given Hecke, Delange, Hasse; true 0.95, proof complete 0.85";
    Corollary 10.5 (MS*(K_0, kappa) for kappa < c_{K_0}; kappa_0 < 0.9730 uniformly over CM fields other than
    Q(sqrt -3)) with the two-line deduction; "How the proof goes"; "Status" (what [DSCM] proves; the two inputs,
    one typeset only in `E-phase6-cm-periodic.md` 2.3; the audit and its probabilities, also 0.25 / 0.04 for
    slips, and the author's 0.90 / 0.70; what was not done; ineffective). The old list "What the audit found (R,
    phase 8)" is removed; its content is summarised in one sentence.

Section 11
17. Intro bullet on MS*: theorem for every CM field; not established for non-CM.
18. Corollary 11.3: hypothesis is now Price only; proof cites Corollary 10.5; the paragraph after it says
    "conditional once".
19. Remark 11.4: "open" -> "not established"; MS*(Q(sqrt -3)) now also a case of Corollary 10.5.
20. New Section 11.3 "What follows from Price's assertions alone": Theorem 11.5 (c < 0.8757, readings stated
    as part of the hypothesis), proof; Corollary 11.6 (non-CM quartic, and l >= 1, e >= 3s+3, excluded, conditional
    on Theorem 12.8, hence on NC-EQ), proof; paragraph "What remains, precisely".

Section 12
21. Intro rewritten with four layers of status.
22. 12.1 item 3: "superseded by Theorem 12.7" added to its status.
23. "What m_K is and is not" rewritten (removed: "has not been written", "proof draft and heuristic", the list of
    three unproved lemmas, the investigator's 0.8).
24. "The heuristic formula of the first version": boxes now Theorem 12.7; diamonds: upper bound proved
    (Proposition 12.9), limit only in unreviewed notes. (Removed: "It remains a heuristic for the full model
    set".)
25. Computation 12.2: "heuristic limit" removed three times; 4m_K and 16m_K are limits by Theorem 12.7; 2m_K is
    an upper bound for the limit.
26. New Section 12.4: notation; Theorem 12.5 (NC-A); Proposition 12.6 (R); Theorem 12.7 (NC-B); status paragraph
    (audit verdicts and probabilities, the Hall-Tenenbaum citation fix, numerics on four fields, slow
    convergence, NK for all quadratic extensions, P_nc a sketch); Input NC-EQ (displayed, "not proved anywhere in
    this generality"); Theorem 12.8 (MS_nc) with hypothesis and status; Proposition 12.9 (D); paragraph
    "Correction: the constant for dense subsets is not 4^l 16^s m_K" (sharp constant in [m_K, 2^l m_K] for s = 0,
    lower end conditional); Computation 12.10 (d_K = -507, R = 13: diamond 2.63, full box 4.21, random half 8.12).
27. "The best statement" rewritten around Corollary 11.6; the form with Statement 12.3(b) kept as the second
    form.

Section 14
28. 14.1 items 1, 3, 4 updated (second reading; non-CM: what is missing; CM theorem audited once, 0.85).
29. 14.2 Targets 4 and 5/6 updated.
30. 14.3 Open problems: old problem 1 (write MS_CM) removed; problem 1 is now NC-EQ and MS_nc; problem 2 m_K with
    the three ranges; new problems: sharp non-CM constant (is the diamond extremal), exact extremal sets, a
    human reading of [DSCM] and a typeset proof of its second input; effectivity problem extended to Theorem
    10.4.
31. 14.4 Next steps: items 4, 5 replaced (human reading of [DSCM]; NC-EQ and MS_nc; review of Statement
    12.3(b), (c)).
32. 14.5: the "read by nobody" list corrected (beta^nc and 4^l 16^s m_K are audited now; MS_nc, NC-EQ,
    Proposition D added); new paragraph "After the final reading: phases 11 to 13" (who read what; what this
    update changed; what in it is the writer's own and unread).

Back matter
33. Reproducibility table: rows for `code/D/p11`, `code/R/phase12`, `code/N/phase11`, `code/R/phase12nc`,
    `code/N/phase12`.
34. Bibliographic caveats: the fundamental lemma for prime ideals is no longer used; classical citations of
    [DSCM] unchecked; the Hall-Tenenbaum form used in Proposition R verified in a secondary source only.
35. Bibliography: `\bibitem{DSCM}` added after `DS`.

## 2. Search for contradicted sentences

Searched for "proof draft", "has not been written", "not even written", "heuristic limit", "16m_K", "4m_K",
"Statement~\ref{st:MSCM}", "is open for". Remaining hits, all intended:
- the definition of the label "Proof draft" in the conventions; the table group "Proof draft" (one row left, NK
  equality with split factors); Remark on NK equality and Section 9 remarks (other statements, unchanged);
- "Until phase 11 this statement was a proof draft" (twice) and "listed as the proof draft Statement 10.4";
- "heuristic limit" once, in "Routes that failed", about intervals of Z[(1+sqrt5)/2] in the Minkowski plane; that
  is a different quantity and no phase 11 or 12 result covers it. Left as is.

## 3. Things the coordinator should know

1. **Corollary 11.6 and "What remains, precisely" are my deduction**, not taken from a journal. The deduction is
   Remark 11.2(3) with the family F = CM fields, non-CM quartic fields (Statement 12.3(a), 1.3780) and fields with
   l >= 1, e >= 3s+3 (Theorem 12.4, 0.983). It uses that the density scale of Definition 10.1 is a constant multiple
   of vol B(R) / covol a (N-phase12 8.3 says the same).
2. **Degree 6.** N-phase12 8.3 treats sextic fields as covered (1.1549) and says only degree >= 8 is open. Following
   the task, the document says degree >= 6 remains, with the sextic bound "claimed, not reviewed". The count
   of 18 signatures with F totally real uses that claim for (1,2) and (2,1); I say so and give 20 without it.
   This count (remaining s = 0 signatures by Theorem 12.4: (1,l), l <= 13 and (2,l), l <= 8, minus (1,1), (1,2),
   (2,1)) is my arithmetic.
3. **Dependence of MS_nc on [DSCM].** N-phase12 says its transfers inherit any error of [DSCM], "unaudited" at the
   time. The document says [DSCM] has been audited since, and that the transfers themselves are unread.
4. **Input EQ of [DSCM]** = Theorem 9.11(a) here, already labelled "reviewed, R phase 7; proof in notes, not
   reproduced". I did not change that status; the phase 12 audit confirms it. It is still typeset nowhere.
5. **Lower end of [m_K, 2^l m_K]** is conditional (MS_nc given NC-EQ); the upper end is Proposition D, unreviewed
   (author's 0.97). Both are labelled so. The statement "the dense-subset constant is not the full-box constant"
   rests on Proposition D (unreviewed) and Theorem NC-B (audited).
6. The second Price reader gives the box proportion as c_ret / C_0 - o(1) with C_0 the constant of the upper
   passing bound; the document keeps its earlier wording (c_ret - o(1) when that constant is 1 + o(1)).
7. Not done: no proof was re-derived; no computation rerun; the PDF was checked for compilation, numbering and
   the first pages only, not proofread page by page.
