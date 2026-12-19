# R, phase 19: final read of Document 2 (`paper/quadratic-rigidity.tex`)

Role: independent final reviewer, one session, 19 Dec 2026. Object: the phase 18 version (110 pp, 6994 lines);
after my edits 115 pp, 7358 lines. Files written: `paper/quadratic-rigidity.tex`, `paper/quadratic-rigidity.pdf`,
this report. No git, no agents, no other paper edited. Build: `latexmk -pdf -interaction=nonstopmode
quadratic-rigidity.tex`, exit 0, no LaTeX warning, no undefined or multiply defined reference, no overfull box;
cleaned with `latexmk -c quadratic-rigidity.tex`. Old statement numbers are unchanged; new: Lemma 11.11,
Corollary 11.12 (placed after Remark 11.10 so that nothing is renumbered).

Read: `JOURNAL.md`; `W-phase18-doc2-update.md`, `W-phase18-nc-paper-update.md`, `R-phase10-doc2-final-read.md`,
`R-phase17-astra-note.md`; the verdict and probability sections of the audits of phases 3, 5, 8, 12, 14, 16, 17;
Price's Definition 1.1 and Assertions A, B in `/tmp/price/src/89-proof.tex`; in Document 2: front matter,
Sections 1, 3, 4.1, 6.1 to 6.6, 9.6, 10, 11, 12.1 to 12.4, 14, bibliographic caveats; the introductions of
`dense-subsets-nc.tex` (phase 18 form) and the label tables of all three companion papers (compiled in /tmp).

## Verdict

**Ready to deliver as a conditional research report.** Theorem 11.7 and Corollary 11.9 are correct deductions
from the cited statements. No wrong mathematical statement found. One statement was vague and is now precise
(second paragraph of Theorem 11.7). The citations of [DSNC] were stale (that paper was rewritten in phase 18 in
parallel) and are corrected. The "exactly k" caveat is settled by a new lemma with a full proof in the text
(mine, unread by anyone else, and labelled so). Nothing else was strengthened.

## 1. Theorem 11.7 (headline): correct

Re-derived, in this order.

- **Theorem B2** (6.7). Step 0: (A) needs c <= 1, (B') needs c <= c_1; L^delta <= T_0 = (log 2n_0')^{delta_0/2}
  from delta < delta_0/3; 100 W^2 <= (log T_0)^3 for large n. Step 1: the sum of the losses is at most
  (16/15) C_0/(log T_*)^4 <= s; D(P_i) <= theta n_i/sqrt(L_i) is exactly s <= 1 - c/(theta c_0). Step 2:
  |S| > 2D(P) gives K(P) = K(S) (a point outside S has three points of S at one distance) and K(S) in K_0.
  What it gives: S with |S| >= (1-s) c_0 n in a box of parameter T_*, degree <= (log T_*)^3, in a
  conjugation-stable K_0 containing K(P) = K(S); points outside S with denominators <= C n^2.
- **The box against the model sets of [DSCM], [DSNC].** Price's Definition 1.1 (TeX l. 151 to 165) bounds
  |sigma z| at every embedding sigma of K_0 into C and makes radii equal at complex conjugate embeddings only.
  So for a non-CM K_0 the window is bounded at every archimedean place of K_0: at a Lorentzian place of F
  the two real embeddings of K_0 above it have independent radii (a rectangle), at a complex place of F the two
  pairs of embeddings have independent radii (a bidisc). This is the box set M(a,R) of [DSNC] Section 1.1
  (radii indexed by the places of K). With M = lcm(1..e^{T_*}), phi(S) lies in M(a/M, R).
- **Density.** MS* measures density by prod_sigma R_sigma / N a; |S| >= delta' prod R/N(a/M) with
  delta' = e^{-T_*} M^{-d}, depending on T_* only (d <= (log T_*)^3). No balance or size condition on single
  radii is needed: [DSCM] Theorem 1.1 and [DSNC] Theorem 1.1 are for all radii. vol B(R)/covol a of [DSNC] is
  pi^{e+2s} 4^l 2^{e+2s} |d_K|^{-1/2} prod R/N a: a constant multiple, so [DSNC] Corollary 1.3 does give MS*.
- **Uniformity.** n_1(K_0,[a],delta',kappa_0) is needed for finitely many data: subfields of C with
  |disc| <= e^{T_*} (Hermite), ideal classes, finitely many delta'.
- **Constants.** Needs only c < kappa_0 (1-s) c_0 with kappa_0 < c_{Q(i)} = 0.97304, c_0 < 0.9: c < 0.87573.
  theta enters only through s and is not binding. CM fields: c_K >= 0.97304 (Theorem 7.3). Non-CM:
  kappa_K^2 >= 1.2369 (1.307 with Lemma C) > 0.9468; recomputed 0.1344 x 2.4317 x 4 = 1.3073 and
  B(1,1) = 1.2369. For K_0 = Q(sqrt -3) no contradiction arises (c_tri = 0.7045 < c is consistent).
- **"Equivalently" and "Moreover".** K(P) = Q(sqrt -3) iff P similar to a subset of Z[omega] (Prop. 2.6, P not
  collinear). The phase 18 wording of the second sentence used s, c_0, M, m, C without quantifiers and
  "bounded density" without direction. Rewritten: for every c' with c/0.97304 < c' < 0.9 there are T_*, C with
  |S| >= c' n, phi(S) in a disc of (1/M) Z[omega] with at most C n lattice points, other points in (1/m) Z[omega],
  m <= C n^2; with a proof (choice c_0 in (c',0.9), s = 1 - c'/c_0, kappa_0 with c < kappa_0 c', theta with
  c <= theta c') and a paragraph on what is not claimed (no density statement for P as a whole).

Status in the text: written by the phase 18 writer, re-derived by the final reader of phase 19 (single
independent reader). I did not read the proofs behind ingredients 0 and 3 to 8 of Table 6.

## 2. Corollary 11.9 and Remark 11.10: correct; caveat settled

- Definitions: g(k) is "at most k" (Definition 1.1); Targets (Definition 3.1) are about Ext(k) in that sense. So
  "Targets 1 to 6 hold" is exactly what the definitions say, not an overclaim. g(k) = g_Lambda(k) follows.
- 0.805: c_tri/0.805 = 0.704499/0.805 = 0.87515 < 0.8755 < 0.87573. The o(1) is uniform in P and tends to 0 with
  k; all inequalities go the right way. Prop. 4.2(a) re-derived (disc of radius sqrt(x_k)/2, Bernays).
- **Exactly k.** New **Lemma 11.11** (unconditional, given Bernays): for every k there is a subset of Z[omega]
  with exactly k distances and (1/c_tri - o(1)) k sqrt(log k) points. Proof (5 steps, in the text): truncated
  discs V_r = {|z| <= r, |Re z| <= (1-eps) r}; all Loeschian numbers <= (2r-2)^2 occur in V_r; adding one point of
  V_{r+1} creates at most 104 sqrt(r+1) new distances; so a chain of sets reaches a value in (k - 104 sqrt(r+1), k];
  then the points y = r+2 and w_t = -(r+2) + t sqrt(3) i add exactly one new distance each, (2r+4)^2 + 3t^2,
  because every other distance from them is at most 2r-2. **Corollary 11.12**: on Price's assertions, for
  k >= k_0' every planar set with at most k distances and at least 0.805 g_=(k) points has K(P) = Q(sqrt -3); in
  particular the sets with exactly k distances and g_=(k) points, and g_=(k) = g^Lambda_=(k). No assumption on
  monotonicity of g. Numerical sanity checks (not a proof): Step 1 for r = 8, 20, 40, 80; the step bound
  (largest observed 30 at r = 80 against 936); the gadget at r = 100, 150 (scripts in /tmp, not kept).
  Status in the text: proved by the final reader, read by nobody else. Remark 11.10(1), Sections 1.1, 1.5, 3.2,
  11.4, 14 updated accordingly. Still open and said so: whether g is strictly increasing; the wording of the
  conjectures must be compared with the original paper.

## 3. Table 6 and status labels: no misattribution; rows updated

Every row compared with JOURNAL.md and the audits. Probabilities match: (A) 0.6/0.8; Parts II to IV products
0.249 to 0.306 and 0.651 to 0.687; [DSCM] 0.95/0.85; [DSNC] 0.93, 0.97/0.92, 0.88; two-set 0.98, 0.97, 0.95;
13b.1 0.96, 15.4(a) 0.94; packing 0.98, 0.97, 0.96, about 0.90. Products 0.80, 0.71, 0.62 and 0.15 to 0.19,
0.5 to 0.55 recomputed. Changes: rows 5 to 8 now say that [DSNC] was rewritten in phase 18 (Theorem 1.1 with
kappa_K, Theorem 8.1, Section 12, Corollary 1.3) and that this typeset text is unread, the audits being of the
notes; row 9 now names its reader; new row 10 for the exact-k addition. Abstract and Section 1.1 claim nothing
beyond Theorem 11.7 and Corollary 11.9 except the new Corollary 11.12, flagged as unread wherever it appears.
The Astra note is credited correctly (Theorem 9.13 quoted as not ours; correction of Prop. 9.4(b); probabilities
0.99, 0.97, 0.98, 0.95, 0.88 as in the audit).

## 4. Consistency sweep

- Stale [DSNC] citations fixed in Sections 1.4, 1.5, "Relation to the companion documents", 11, 12.3, 12.4, 14
  and the bibliography: "Theorem 1.1 of [DSNC]" for Theorem 12.8 and "Corollary 1.3(a)" now say "in the form read
  by its referees"; page count 59; [DSNC] cites this report for Definition 10.1, Theorem 11.1, (12.1) and
  Theorem 12.5 (not 12.3, 12.4). All these numbers are unchanged here.
- [DS]: Proposition 3.5(b), Section 9.5 correct; "Section 1.3" (idea of the proof) is now Section 1.4: fixed.
  [DSCM]: Theorem 1.1, Corollary 1.2 correct; its citations of this report (7.1 to 7.3, 9.11(a), 10.1, 11.1,
  11.2(3), 11.3) still match.
- 0.983, 1.534, 1.2159, "proof draft", "exceptional": every remaining occurrence is a historical statement
  (Theorem 12.4, Corollary 11.6, "where the notes have"), a measured ratio, or "no exceptional fields". No em-dash.
- Section 14 rewritten where it said that Section 12.4 exists only in notes and that the combination is unread;
  new paragraph "Phase 19" in Section 14.5.

## Remaining doubts

1. The manuscript and the readings c_1, theta < 1, c_0 < 0.9: unverified, by far the largest doubt.
2. Sections 8.1 and 12 of [DSNC] (typeset in phase 18, two proofs rearranged) are unread; Document 2's statuses
   for these results rest on the audits of the notes. Chevalley's formula should be checked at a source first.
3. Lemma 11.11 and Corollary 11.12 are mine and have no second reader. The proof is elementary; the points to
   check are Step 2 (the rectangle of size 8 by 8 sqrt R) and Step 4 (largest distance from the outside points).
4. Classical theorems quoted from memory; Erdős and Fishburn 1996 and Odoni 1978 not consulted.
5. I did not re-read Sections 2 to 9 and 12.5, nor any proof of the companion papers or of phases 13 to 17.
