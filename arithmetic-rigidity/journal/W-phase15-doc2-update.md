# W, phase 15: Document 2 updated for phases 13 and 14

Date: 2026-12-19. Writer session. File changed: `paper/quadratic-rigidity.tex` (and `.pdf`, now 98 pages; was 86).
Build: `latexmk -pdf -interaction=nonstopmode quadratic-rigidity.tex`, exit 0, no undefined references, no
multiply defined labels, no LaTeX warnings; one overfull box (13.6pt, the display of Theorem 12.4, not touched,
already there in phase 13). `latexmk -c quadratic-rigidity.tex` run afterwards, with the file argument.
No git command was run. No other paper was edited. Nobody has read this update.

Sources read: `JOURNAL.md` phases 11 to 14; `W-phase13-doc2-update.md`; `N-phase13-nc-paper.md`;
`R-phase14-nc-paper-audit-A.md`, `R-phase14-nc-paper-audit-B.md`; `N-phase13-remaining-signatures.md`;
`R-phase14-signatures-audit.md`; `N-phase9-non-cm.md` section 2 (for Theorem N9.2 and the $l=0$ passage);
`paper/dense-subsets-nc.tex` (Theorem 1.1, Proposition 1.2, Corollary 1.3 and its citations of this report).

## 0. Numbering

All earlier numbers are unchanged, including those that `dense-subsets-cm.tex` and `dense-subsets-nc.tex` cite
(Definition 10.1, Theorem 11.1, Remark 11.2(3), Corollary 11.3, (12.1), Statement 12.3, Theorem 12.4, Theorems
7.1 to 7.3, 9.11(a)). New numbers, all after the existing ones in their sections:

| new | label | what |
|---|---|---|
| Theorem 11.7 | `thm:headline` | the headline theorem |
| Table 6 | `tab:headline` | status of the ten ingredients |
| Remark 11.8 | `rem:thresholds` | which threshold each step needs and delivers |
| Section 12.5 | `sub:signatures` | new subsection, after 12.4 and before "Routes that failed" |
| Theorem 12.11 | `thm:13A` | Theorem 13.A of the notes |
| Table 7 | `tab:13A` | bounds by signature |
| Theorem 12.12 | `thm:13b1` | Theorem 13b.1 of the notes |
| Proposition 12.13 | `prop:13b4` | Proposition 13b.4 of the notes |

Section numbers: "Routes that failed" and "The best statement" are now 12.6 and 12.7 (were 12.5, 12.6).
Section 14.5 is unchanged. Theorem 12.8 (MS_nc), Proposition 12.9 (D), Computation 12.10 keep their numbers;
Corollary 11.6 keeps its number and statement.

## 1. The headline theorem, as stated (Theorem 11.7)

Hypotheses: only (A), (B'[c_1,c_0,delta]), (C[theta,...]) of Hypothesis 6.5 with delta < delta_0/3 and the
campaign's readings (every c_1 < 1, every c_0 < 0.9, every theta < 1). Let c < 0.8757. Then there is n_0(c)
such that every planar P with n >= n_0 points and D(P) <= c n / sqrt(log 2n) satisfies (I) or (II):

- (I) K(P) = Q(sqrt(-3)); equivalently P is similar to a subset of the triangular lattice Z[omega]. In this
  case items 2 and 3 of Theorem 11.1 hold as well.
- (II) K(P) is not CM, F(P) = K(P) ∩ R has s >= 1 complex places, and the signature (e,l,s) of K(P) lies in
  - (O1) l = 0 and s >= 2;
  - (O2) l = 0, s = 1, and either e <= 2, or e = 3 and w in {4,6}, or e = 4 and w = 18;
  - (O3) l >= 1, s >= 1 and e < 2.068 s + 2.2.

In particular K(P) = Q(sqrt(-3)) if F(P) is totally real. For extremal sets (at most k distances, g(k) points,
k large) (O2), (O3) may be replaced by (O2') l = 0, s = 1, e <= 2 or e = 3 with w in {4,6}; (O3') l >= 1,
s >= 1, e < 2.068 s + 1.71. Ineffective. Nothing is proved about the fields in (O1) to (O3).

## 2. List of changes

Front matter
1. Date line: "updated after phases 11 to 14".
2. Abstract, from "(ii)" on: the headline statement; MS_nc as a theorem of [DSNC]; m_K >= 0.973 for F totally
   real with its caveats; (iii) lists the manuscript, the fields with a complex place of F in the listed
   ranges, near-extremal versus exact, effectivity, classical citations.
3. "Who did what": N also phase 13; three sentences on phases 13 to 15.

Section 1
4. 1.1 (i): two new bullets (MS_nc with status and 0.93; bounds for m_K). (ii) rewritten around Theorem 11.7,
   with the three open ranges displayed. (iii) rewritten: five open items.
5. 1.4: lead sentence; the bullet on fields that are not CM rewritten; the closing "Consequently" paragraph.
6. 1.5 status table: three new rows under "Proved here, and reviewed or audited" (MS_nc and Proposition D;
   Theorem 12.11; Theorem 12.12 and Proposition 12.13); the row of Corollary 11.6 replaced by a row for Theorem
   11.7; the group "Written in notes, conditional on an unwritten input, not reviewed" removed; the "open" row
   reworded; the sextic row notes that it is no longer used for (1,2,0).
7. "Relation to the companion documents": paragraph on [DSNC] and the numbers it cites.

Section 3
8. 3.2 targets table, rows 4 and 6; one sentence after the table.

Section 10
9. Intro: pointer to [DSNC]. Remark 10.2: MS4 for fields that are not CM.

Section 11
10. Intro bullet on MS*; Remark 11.4 (which fields are "not established").
11. Corollary 11.6: status changed (no longer conditional on NC-EQ; Theorem 12.8 used with its status); title
    "two families"; statement and proof unchanged except one sentence citing [DSNC] Corollary 1.3(a).
12. New: paragraph "The headline theorem" (notation), Theorem 11.7 with proof, Table 6, a paragraph on why the
    probabilities are not multiplied, Remark 11.8.
13. "What remains, precisely" rewritten: (O2) four cases; (O3) finite list per s (the notes' unaudited table
    quoted for s = 1, not used); (O1) the core; the 18 signatures settled.

Section 12
14. Intro: five layers of status.
15. "What m_K is and is not", "The heuristic formula", Computation 12.2: NC-EQ wording removed; diamonds have
    2^l 6^s m_K as an upper bound.
16. After Theorem 12.4: sentence that the 18 signatures are settled and that Theorem 12.12 improves 12.4.
    "What remains open" became "What remained open after phase 9" with a pointer to 12.5.
17. 12.4 title "(phases 11 to 14)". The displayed "Input NC-EQ" is now "Norms by type (Theorem 3.2 of [DSNC])"
    with status "Theorem, audited once" and a description of the proof.
18. Theorem 12.8: now "Theorem 1.1 of [DSNC]", no hypothesis; status with both referees' probabilities; n_1
    depends on the ideal class. New paragraph "Status of [DSNC]" (what the paper proves, first referee, second
    referee, probabilities, not done, ineffective).
19. Proposition 12.9: now for every signature, with |S^diamond| ~ 2^{-l} 6^{-s} |M| and the constant
    2^l 6^s m_K; status "audited once". The "Correction" paragraph rewritten for all s: sharp constant in
    [m_K, 2^l 6^s m_K].
20. Computation 12.10: sentence on the second referee's 33 subsets (0.998).
21. New Section 12.5 with Theorem 12.11, Table 7, "How it is proved", "What the audit did and found", Theorem
    12.12, Proposition 12.13, "What remains open".
22. "The best statement" rewritten.

Section 14
23. 14.1: item on fields that are not CM rewritten; new items "The combination" and "Classical citations".
24. 14.2: Target 4.
25. 14.3: problem 1 is now m_K in (O1) to (O3), in three kinds of work; problem 2 an independent check of
    Theorem 12.11; problem 3 the sharp constant (interval updated); human reading extended to [DSNC]; new
    problem "classical citations at the source"; Statement 12.3(b) needed only for (1,0,1); effectivity problem
    extended to Theorem 12.8.
26. 14.4: the last two steps replaced by three (citations and published tables; the three finite cases and
    Statement 12.3(b), (c); a reading of [DSNC] as a whole and of Theorem 11.7).
27. 14.5: the "read by nobody" bullet on Theorem 12.8 corrected; one sentence in the phase 11 to 13 paragraph
    marked as superseded; new paragraph "Phases 13 to 15" (who read what; what this update changed; what in it
    is the writer's own).

Back matter
28. Reproducibility: rows for `code/N/phase13`, `code/R/phase14a`, `code/R/phase14b`, `code/N/phase13b`,
    `code/R/phase14c`; the group heading no longer says "(not reviewed)".
29. Bibliographic caveats: [DSNC] rederives NC-B without the Hall–Tenenbaum inequality; classical theorems of
    [DSNC]; Hunter's theorem and the published counts; Boyd's tables and Voutier's bound; [DSCM], [DSNC] added
    to the list of unrefereed sources.
30. Bibliography: `\bibitem{DSNC}`. No entries were added for Hunter, Cohen, Boyd or Voutier, because no source
    was opened.

Search for stale phrases after the edit ("NC-EQ", "being written", "conditional on", "not reviewed", "18
signatures", "3s+2", "degree at least 6"): the remaining hits are historical ("the input called NC-EQ in the
previous form"), concern other statements, or are intended.

## 3. My own deductions and deviations (nobody has read these)

1. **The open ranges are larger than the coordinator's description in two places, on purpose.**
   - (O1) lists all of l = 0, s >= 2. The notes of phases 9 and 13 say that e above a line
     1.78 s + 0.63 log s! + O(1) is covered. The O(1) is not explicit (phase 9 calls it a proof sketch with
     constants not verified), and the phase 14 audit did not look at it. So there is no "stated line" that a
     theorem could use.
   - (O2) includes e = 1 (sextic K, signature (1,0,1)). Its only bound is Statement 12.3(b) (Theorem N3,
     m_K >= 1.1549), which is still unreviewed. Proposition 13b.4 gives nothing for e = 1.
2. **(O3) uses the closed form only.** The notes' exact table (`sign_table.log`, not audited, threshold 0.9467)
   would also cover, for s = 1: e = 4 with l >= 4, e = 3 with l >= 10, e = 2 with l >= 15, e = 1 with l >= 20.
   The document quotes this and does not use it.
3. **Thresholds (Remark 11.8).** c_{Q(i)} = 0.97304, 0.9 x 0.97304 = 0.87573..., so "c < 0.8757" is the CM
   range rounded down. The notes' "m_K >= 0.973" means m_K^2 >= 0.9467, which gives m_K >= 0.97298 and would
   give only c < 0.87568 (2e-5 below 0.8757); m_K >= 0.973 exactly gives c < 0.8757 exactly. I checked that the
   loss does not occur, because each case of the proof delivers more than c_{Q(i)}^2 = 0.9468:
   - s = 0: m_K^2 >= 0.9566 (m_K >= 0.978). This is my reading of the auditor's table of certified margins
     (tightest entry: (1,5), r = 1, N p >= 7, +1.05% over 0.9467), together with Theorem 12.4 (0.983) for
     e >= 3, (2, l >= 9), (1, l >= 14), and Statement 12.3(a) for (1,1). The auditor signed only m_K^2 >= 0.9467.
     I recomputed B(1,14,0) = 0.968 and B(2,9,0) = 1.000 from the formula of Theorem 12.4 to make sure the first
     row of Table 7 is safe.
   - l, s >= 1 on the line e >= 2.068 s + 2.2: m_K^2 >= 0.1344 x 2.4317^2.2 = 0.94930, since
     2.4317^2.068 x 0.15925 = 1.0003 > 1. My arithmetic.
   - l = 0, s = 1: 13.50/14 = 0.964; 2.197/2 = 1.098; e >= 5: at least 2 (the notes give 8.4 for e <= 8 and
     more than 2 for e >= 9).
   If one trusts only the signed statement m_K^2 >= 0.9467, the theorem holds for c <= 0.8756; the remark says so.
4. **Extremal sets, (O2'), (O3').** From the notes' weak threshold. On the line e >= 2.068 s + 1.71 the bound is
   0.1344 x 2.4317^1.71 = 0.61419 against the needed 0.61275 (c_tri/0.9 = 0.78278 squared): margin 0.2%, which
   leaves c in (0.7045, 0.7052). e = 4, w = 18: 13.50/18 = 0.75. My arithmetic.
5. **"Items 2 and 3 of Theorem 11.1 hold in case (I)".** Remark 11.2(3) speaks of the field only. I added the
   argument: K_0 = K(P) for large n by Lemma 6.4, so K_0 = Q(sqrt(-3)) and the paragraph "Items 2 and 3" of the
   proof of Theorem 11.1 applies. Short, but unread.
6. **(O3) in integers**: e <= 2s+2 for 1 <= s <= 11, and e = 2s+3 is allowed from s = 12 on. My arithmetic.
7. **Table 6** is a compilation. Entries "none recorded" mean that no reader recorded a probability; I did not
   invent any. For Theorem 6.7 the column "external theorems" says "none named at these statements", which is
   what the status lines say; I did not reread its proof.
8. **Transcriptions.** Theorems 12.8, 12.11, 12.12, Propositions 12.9, 12.13 and the "norms by type" display are
   transcribed from the paper, the notes and the audits. I re-derived no proof. The display of the count of
   norms by type is the phase 12 formulation; the text says that the exact form is in [DSNC].
9. **Regulator.** Section 12.5 describes Reg^1 as the covolume of the logarithmic lattice of U^1 at the
   non-Euclidean places "with a factor 2 for each complex place" (from Reg^1 = 2^s covol(Lambda) in the proof of
   Theorem 13b.1). Only used descriptively.

## 4. Things the coordinator should know

1. The paper [DSNC] has two lists of small fixes from its referees (7 and 6 items). I did not check whether
   they have been entered; the document says so.
2. No session has read [DSNC] as a whole except its writer; the second referee took Sections 3 to 5 as given.
   The document states this in the status of Theorem 12.8 and in 14.1.
3. The unresolved count (22735 computed against 22740 remembered, quintic fields below 2e7) is reported in 12.5,
   14.3 and the bibliographic caveats.
4. The auditor's remark that 0.15925 could be 0.16547 is reported; the theorem is stated with 0.15925 as audited.
5. Parts of `N-phase13-remaining-signatures.md` that the audit did not cover (section 4: why a regulator bound
   cannot be avoided, Zimmert; the table `sign_table.log`; the l = 0, s >= 2 line) are quoted as "according to
   the notes, not audited" and are not used in any theorem.
6. `/tmp/doc2` already contained files of an earlier session; I added patch scripts and a backup there
   (`lib.py`, `p1.py` to `p7.py`, `orig.tex`, page images) and overwrote `build.log` and `out.txt` if they
   existed. Nothing under the repository was written except the two files named at the top and this log.
7. Not done: no proof re-derived; no computation rerun except the arithmetic above; the PDF was checked for
   compilation, numbering, and by eye on pages 67, 69, 81 only, not proofread page by page.
