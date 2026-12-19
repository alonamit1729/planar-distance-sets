# W, phase 18: final update of Document 2 (`paper/quadratic-rigidity.tex`)

Writer of Document 2. Files written: `paper/quadratic-rigidity.tex`, `paper/quadratic-rigidity.pdf`, this file.
No other file was changed. No git, no agents.

## Build

`cd paper && latexmk -pdf -interaction=nonstopmode quadratic-rigidity.tex`: exit 0, 110 pages (was 98),
6994 lines. The log has no LaTeX warning, no undefined or multiply defined reference, no overfull box.
Cleaned with `latexmk -c quadratic-rigidity.tex`.

## Sources read (as data)

`JOURNAL.md`; `journal/N-phase15-complex-places.md`, `R-phase16-two-set-audit.md`,
`N-phase16-last-signatures.md`, `R-phase17-packing-audit.md`, `R-phase17-astra-note.md`,
`W-phase15-doc2-update.md`, parts of `N-phase9-non-cm.md`; parts of `paper/dense-subsets.tex` and
`paper/dense-subsets-nc.tex`; the head of `sources/astra-local-norm-products.txt`.
I did not re-derive any proof of phases 15 to 17. Statements and statuses are transcribed from the journals.

## Exact wording of the two main statements

**Theorem 11.7 (Headline theorem).** Assume Price's assertions (A), (B'), (C_theta) with these readings
[every c_1 < 1, every c_0 < 0.9, every theta < 1, delta < delta_0/3], and let c < 0.8757. There is
n_0 = n_0(c) such that every planar set P with n >= n_0 points and D(P) <= c n / sqrt(log 2n) has
K(P) = Q(sqrt(-3)); equivalently, P is similar to a subset of the triangular lattice Z[omega]. Moreover
items 2 and 3 of Theorem 11.1 hold for P: a subset of at least (1-s) c_0 n points of P lies, after a
similarity, with bounded density in a disc of a lattice (1/M) Z[omega], and the remaining points lie in
(1/m) Z[omega] with m <= C n^2. The threshold n_0 is ineffective. There are no exceptional fields.

**Corollary 11.9 (Extremal sets).** Assume Price's assertions (A), (B'), (C_theta) with the readings of
Theorem 11.7. There is k_0 such that for every k >= k_0 every planar set P with at most k distinct
distances and |P| = g(k) points has K(P) = Q(sqrt(-3)), that is, is similar to a subset of the triangular
lattice Z[omega]. More generally the same holds for every planar set with at most k distinct distances and
at least 0.805 g(k) points. In particular g(k) = g_Lambda(k) for k >= k_0, and Targets 1 to 6 of
Definition 3.1 hold. The threshold k_0 is ineffective.

## Numbering

Old numbers are kept. Section 12 was reordered, so the old statements carry their old numbers through
`\setcounter{theorem}{...}` and appear out of order; the section's introduction says so.

| Label | Number | New? |
|---|---|---|
| thm:astra (quoted external theorem) | 9.13 | new |
| def:MSstar, thm:main, cor:CMcase | 10.1, 11.1, 11.3 | unchanged |
| thm:headline | 11.7 | same number, new statement (no exceptions) |
| rem:thresholds | 11.8 | rewritten |
| cor:extremizers, rem:exactlyk | 11.9, 11.10 | new |
| Statement 12.3, Theorem 12.4, 12.5 to 12.10, Theorem 12.11, Theorem 12.12 (13b.1), Proposition 12.13 | as before | unchanged numbers |
| thm:twoset (Theorem 15.1/15.2 of the campaign) | 12.14 | new |
| cor:sharp (sharp constant kappa_K = 2^l 6^s m_K) | 12.15 | new |
| thm:161 (packing bound) | 12.16 | new |
| thm:162 (l = 0) | 12.17 | new |
| cor:163 (kappa_K^2 >= 1.307 for every non-CM K) | 12.18 | new |
| st:mahler (earlier Mahler-measure route) | 12.19 | new, in the "earlier results" subsection |
| eq:kappaK, eq:23 | (12.3), (12.4) | new |
| tab:headline, tab:13A | Table 6, Table 7 | Table 6 new |

## Changes, by section

- **Front matter.** Date line "Final report of the campaign (phases 1 to 18). Not read by any human."
  Abstract rewritten. "Who did what" extended to phases 15 to 18. The status "Proof draft" is kept in the
  convention with the sentence that no statement of the final version carries it.
- **Section 1.1** rewritten: main theorem, extremal sets, what the proof consists of, what else is proved,
  how much to believe, what is open. **1.4** main chain and **1.5** status table rewritten from the MS_nc
  row down; new group "Quoted from an external note (not ours)"; the "Proof draft" group is gone.
  "Relation to companion documents" updated.
- **Section 3.2** (status of the six targets): all are now conditional on Price's assertions only.
- **Section 9.** Proposition NKeq(b) now assumes the primes pairwise distinct and (c) records the
  counterexample H = {x = y mod (1+i)} in Z_2[i]^2, credited to the Astra note. The remark on equality is
  rewritten as history, correction, full answer. After Theorem NK_inf: the sharp archimedean constants 1
  (Lorentzian) and 6/pi (complex). New Section 9.6 with the quoted Theorem 9.13 (the note's two-set
  inequality nu(N(X-Y)) >= sqrt(|X||Y|) and its equality classification) and a paragraph relating it to
  our statements.
- **Section 10.** Introduction and Remark MSold: MS* is now established for every non-CM field.
- **Section 11.** Corollary 11.6 kept, marked superseded. Theorem 11.7 restated without exceptional
  fields, with proof. Table 6: the chain, ingredient by ingredient (where proved, audits, external
  theorems and whether quoted from memory, subjective probability). Paragraph "An overall assessment".
  Remark 11.8, Corollary 11.9, Remark 11.10. Section 11.4 adjusted.
- **Section 12** reassembled: 12.1 why; 12.2 the constant m_K; 12.3 full box sets, dense subsets, sharp
  constant (Theorem 12.14, Corollary 12.15); 12.4 kappa_K^2 >= 1.307 (Theorems 12.12, 12.16, 12.17,
  Corollary 12.18, with the audit-corrected constants 1.2158 and 1.533); 12.5 "Earlier partial results, no
  longer needed for the main theorem" (12.3, 12.4, 12.11 with its table, 12.13, 12.19, with statuses);
  12.6 routes that failed; 12.7 summary.
- **Section 13.** Two paragraphs: results after the literature search, and the Astra note.
- **Section 14** rewritten: where the chain can break; targets; open problems (i) to (v) and further
  problems 1 to 9; next steps; who has read what, with a list of the writer's own unread items.
- **Appendix and bibliography.** Five reproducibility rows for the code of phases 15 to 17; bibliographic
  caveats for the classical results quoted from memory; `\bibitem{astra}`.

## Stale phrases

No "(O1)", "(O2)", "(O3)", "NC-EQ", "18 signatures", "open ranges" or em-dash remains. The remaining hits
of "0.983", "unless", "conditional on", "proof draft", "not reviewed" are in kept historical statements
(Theorem 12.4, Corollary 11.6, Table 7), in a measured ratio of an example, or are true statuses
(for instance one appendix computation that was never reviewed).

## Deductions of my own (not read by a second session)

1. **Proof of Theorem 11.7.** Theorem 11.1 with K_0 = Q(sqrt(-3)) and kappa_0 = 0.97304 needs MS*(K, kappa)
   with kappa > 0.97304 for every K other than Q(sqrt(-3)), or the weaker form used there. CM fields:
   Corollary MSstarCM, the minimum over CM fields other than Q(sqrt(-3)) being c_{Q(i)} = 0.97304. Non-CM
   fields: Corollary 12.15 gives the constant kappa_K, Corollary 12.18 gives kappa_K^2 >= 1.307 > 0.9469.
   Then c < 0.9 x 0.97304 = 0.87573. The coordinator's log and N's phase 16 notes state the same conclusion;
   the written deduction is mine.
2. **Corollary 11.9.** With vartheta = 0.805 and n >= vartheta g(k):
   Step 1, g(k) >= (1/c_tri - o(1)) k sqrt(log k) from Proposition 4.2(a) (discs of Z[omega], Bernays),
   so D(P) <= k <= (c_tri/vartheta + o(1)) n / sqrt(log k).
   Step 2, n >= vartheta (k+1) since g(k) >= k+1, and n <= C k log k by Guth and Katz, so
   log n = log k + O(log log k), uniformly in P.
   Step 3, c_tri/vartheta = 0.70450/0.805 < 0.8752 < 0.8755 < 0.8757, so Theorem 11.7 applies with
   c = 0.8755 once k >= k_0. Then g_Lambda(k) = g(k), E_forall(k) for k >= k_0 is Target 6, and the other
   targets follow from the implications of Section 3.
3. **Remark 11.10, the monotonicity caveat.** The corollary is about sets with at most k distances. The
   Erdos-Fishburn statement is about exactly k distances. They agree at every k with g(k-1) < g(k). We do
   not know that g is strictly increasing. Where g(k-1) = g(k), the corollary covers the exactly-k
   extremizers only if g_=(k) >= 0.805 g(k), which we cannot prove for every large k: discs of Z[omega] give
   it only for some j in ((1-o(1))k, k]. Also: bounds 1.419 to 1.578 times k sqrt(log k) for g(k) with
   c_0 = 0.9; k_0 ineffective; nothing for finite k.
4. **Table 6 and the assessment.** The subjective probabilities are mine, built from the audit records:
   our side about 0.80 that the theorem follows from Price's assertions as read (0.71 if each of six
   single-audit ingredients is counted separately, 0.62 that every written proof is complete as it stands).
   Separately, the earlier campaign estimates for Price's manuscript: 0.15 to 0.19 correct as written,
   0.5 to 0.55 repairable. The reading c_0 = 0.9 is "plausible", not verified.
5. **Remark 11.8.** 0.7241 = 0.7045/0.97304 is the value of c_0 below which the regime would no longer
   contain the extremizers.
6. **Sharp archimedean constants in Theorem NK_inf.** The statement that the bound with (4/pi)^e 1^l (6/pi)^c
   is attained by products of discs, diamonds and {|z|+|z'| <= 1} is a one-line check of mine on top of
   Theorems 15.1 and 15.2.
7. **Corrected Proposition NKeq(b)** and the transcription of the Astra theorem as Theorem 9.13, with part
   (d) restated in the setting C x O-hat of Document 3. The campaign's check of the note is
   `R-phase17-astra-note.md`; the wording in Document 2 is mine.
8. **The list of ineffective steps** in open problem (iii): Price's thresholds, the compactness arguments in
   the dense-subset theorems, the density error terms, n_0 and k_0.

## Not done

- No proof of phases 15 to 17 was re-derived here.
- Documents DS and DSNC were not edited; DSNC is cited in its phase 15 form, and the statements of phases
  16 and 17 are cited from the journals.
- Odoni 1978 and Erdos-Fishburn 1996 remain unread; classical results are still quoted from memory and
  flagged as such.
- No human has read any of this.
