# Writer, phase 9: integration of phases 5 to 8 into Document 2

Written 19 Dec 2026. File changed: `paper/quadratic-rigidity.tex` (+ `.pdf`, 73 pages; the first version had 56).
Nothing else was touched. `paper/dense-subsets.tex` is cited as `[DS]` by name of result, not by number, because
it was being edited at the same time. Build: `latexmk -pdf` runs clean (no errors, no undefined references, no
overfull boxes); aux files removed with `latexmk -c`.

Sources used: JOURNAL.md; R-phase5-cK-audit; D-phase5-norm-kneser; R-phase6-norm-kneser-audit; E-phase6-cm-periodic;
R-phase7-cm-periodic-audit; R-phase7-theoremE-audit; R-phase7-main-theorem-audit; D-phase7-general-fields;
R-phase8-general-fields-audit; N-phase8-non-cm; L-phase8-literature; `paper/dense-subsets.tex` (as it stood when read).
Not read: D-phase6-dense-subsets.md (I used [DS] and the two audits instead); the audits of phases 2 to 4 (their
corrections were already in the first version; I verified the nine corrections of item 9 of the brief in the text).

## 1. What changed, section by section

| part | change |
|---|---|
| Title page, abstract, conventions | rewritten. New status labels: "Theorem, audited once; full proof in X", "Proof draft", "Proved here; not reviewed". "Reviewed/audited" is defined as one session, one to two hours, not a human referee. |
| §1 Introduction | rewritten: problem; exactly-k versus at-most-k remark; the Erdős–Fishburn wording with the sentence that the 1996 paper could not be consulted; the constants 0.7045 and 0.9730 credited to Balaji et al. and Moree–Osburn; the main chain in three steps; the state of MS* field by field; a status table in six groups (established / proved and reviewed / proof draft / conditional on Price / computed / conjectured or open). |
| §2 Fields | one sentence added: (ii)⇔(v) of the quadratic proposition is Kemnitz's "characteristic" for integral point sets. |
| §3 Targets | the table "status of each target" replaced by "Where the targets stand" (§3.2), in terms of MS* and Theorem 11.1. |
| §4 | credit to Balaji et al. for the disc construction. |
| §5 | Remark on Galois-stable model sets: status updated (Theorem B is reviewed). |
| §6 Box route | Lemma 6.3 (box set ⊂ model set): status changed, see §3 below. New Lemma 6.4 (the field of a bounded box is K(S); D7 Lemma 8.1) with full proof; I use only the factor M^{-1}, as R8 noted suffices. |
| §7 Model sets | the placeholder box is replaced by a status paragraph; all 14 labels "not yet independently reviewed" become "reviewed: R, phase 5"; Theorem A now says κ ≥ 1/(4\|G\|); Theorem C says "large" depends on K; a finite-size caveat paragraph is placed next to Theorem B; credit to Moree–Osburn for g = 1; the subsection "what the investigator asked to have checked" is replaced by §7.11 "The audit of this section" (confirmed items, the three clarifications, slow convergence with the reviewer's examples, inputs confirmed only in secondary sources, what was not audited). New Remark 7.21 after the conjecture on min c_K. Subsections "Fields that are not CM" and "Earlier work" moved to §12 and §13. |
| §8 Subsets | retitled "elementary bounds and experiments". The one-prime proposition (reviewed in phase 4) is replaced by a three-line remark, because NK supersedes it. Theorem S kept; item 4 of its remark (proof draft for CM) now points to Theorem 9.12. Conjectures MS, MS_abs, MS4, the reduction theorem and the placeholder on periodic sets are removed. |
| §9 Periodic sets (new) | local factors; two-set lemma and NK with proofs; Corollary for CM fields; equality proposition in the corrected form with the Z_2[√-2] counterexample and a remark on what is not proved with split factors; NK with archimedean places for all signatures with proof; LG and P for class number one (statements, idea, three qualifications including the boundary hypothesis); examples; Example 9.10 (x²+8y², ratios 0.983 to 0.988); LG_CM / P_CM (a),(b) as Theorem 9.11 with four remarks from the audit (equality claim wrong, scope, reference set for non-principal ideals, no uniformity); S_CM as Theorem 9.12; numerical checks. |
| §10 Dense subsets (new) | Definition of MS*; remark translating the old conjectures; Theorem 10.3 = MS(Q(i),1) with a five-step sketch (smoothing, Theorem E with the window factorisation, major arcs, NK, limit object); "Status" with the auditors' probabilities exactly as recorded (0.97 / 0.90 / 0.97; 0.93; about 0.85), the three unchecked citations, and the Z[ω] caveat; Statement 10.4 = MS_CM as a proof draft with the R8 assessment (fix F1: sieve dimension 2; not written out: N_CM and Steps 0, 1, 3 for g ≥ 2; probabilities 0.90 and 0.60). |
| §11 Main theorem (new) | hypotheses separated into Price's claims and MS*; Theorem 11.1 with full proof; Corollary 11.3 (K(P) = Q(√-3) or not CM) stated with c < c_0 min(θ, 0.9730) as R8 asked; "The numbers" (0.8757 and what it rests on); Remark 11.4; §11.3 "What the theorem does not say" (near-extremal versus extremal, no finite k, no exact extremizers, effectivity). |
| §12 Non-CM (new) | why they are not excluded; m_K formulas; what m_K is and is not; the old heuristic formula as 2^l m_K, 4^l m_K; Proposition on diamonds (kept, reviewed in phase 3); computation table extended with m_K; Theorem 12.3 (quartic 1.3780 at d_K = -507; sextic 1.1549 at d_K = -22707; finiteness per degree) with status "not reviewed"; degree ≥ 8 open; failed routes; "best statement" given as text, not as a theorem. |
| §13 Literature (new) | consolidated from L8: what is published and not claimed, nearest results, what was not found, the two sources not consulted (Odoni 1978; Erdős–Fishburn 1996). |
| §14 Open problems | rewritten; ends with §14.5, the list of unreviewed material. |
| Appendix, caveats, bibliography | script table extended (code/D, E, N, R/p5 to p8); caveats updated; 12 references added (DS, Balaji et al., Björklund–Bulinski, Croot et al., Erdős–Hall, FKW, Goswami–Liu, Hall–Tenenbaum, Iwaniec–Kowalski, Kátai–Környei, Kemnitz, Skinner; Fish completed). |

## 2. Statements weakened, removed, or not reconciled

1. **Equality in NK / P / P_CM.** "Equality only for cosets of ideals" is removed everywhere and replaced by
   Proposition 9.4. With split factors the equality statement is a remark with status "proof draft".
2. **Theorem P for class-dependent windows.** Only the lower bound is stated; the two-sided formula is said to need
   a boundary hypothesis. P_CM(b) of E6 (class-dependent torus-invariant windows) is stated in words ("converges to
   c_K times an explicit ratio ≥ 1"), without E's formula for Θ.
3. **LG(b).** Stated as o_m(N(X)) only. [DS] proves a rate by an argument that is not the audited one; I did not
   quote either rate.
4. **The one-prime proposition** of the first version (reviewed, R4) is no longer in the document. If the
   coordinator wants every reviewed statement kept, restore lines 2829–2901 of the first version.
5. **Conjectures MS, MS_abs, MS4 and the reduction theorem** are gone. Remark 10.2 says how they map to MS*. The
   reduction theorem's content is Theorem 11.1; its threshold numbers (0.724/c′ and so on) are replaced by "The
   numbers" in §11.2. The old statements were "for every fixed density"; nothing was lost, but nothing uniform in
   the density is claimed either.
6. **Theorem 10.3 is my paraphrase of the Main Theorem of [DS]** (δ, τ, R_0 form; any centre). It should be compared
   with the final wording of [DS], which was changing while I wrote.
7. **Table of c_K** (Table 4) is unchanged. The audit recommended restricting such tables to fields with trivial G
   or comparing with A′; I added the caveat in §7.2 and §7.11 and left the Q(√-23) row with its existing remark.
8. **N8's results are presented as "Theorem 12.3" with status "proved in the notes with certified computations;
   not reviewed".** R8 wrote that nothing from D7 §8.3–8.5 may be quoted as a result; N8 is later and has proofs,
   but no reviewer has seen it. If the coordinator prefers, relabel it "Claim".
9. **"Best statement" of N8** (Q(√-3) or non-CM of degree ≥ 8 with m_K < 0.973) is given as prose with its four
   hypotheses, not as a numbered theorem, because MS_nc is not written.
10. **Not reconciled: runtimes.** All new rows of the reproducibility table say "not recorded".
11. **Not reconciled: the Ahmed–Snevily paper.** L8 has only a machine paraphrase of its abstract (strong
    conjecture versus monotonicity of g). I mention it in §13 as unchecked and draw no conclusion.
12. **Numbers taken from audits without rerunning anything:** 0.83 at 10^7 (non-principal ideal, disc -23); 19 %,
    0.678 / 0.815, 0.695 (R5); 399 and 77 instances with minimum 0.999 (E6, confirmed by R7); seventeen families
    with ratio ≥ 0.998 (R7 structural audit, my count of its table); 0.23 at X = 10^7 and (log X)^{-0.146}
    ([DS], D6 via JOURNAL). I ran no computation in this phase.

## 3. Written in this phase and NOT independently reviewed

1. **Lemma 6.3** (a box set is a dense subset of a model set). I re-derived the proof (m = lcm ≤ e^{T}; m^{-1}a = αc_i;
   balancing by a unit; volume bound 8^d; the small case excluded by n_1) and found it correct. Status in the text:
   "re-derived by the writer of the second version; not seen by the reviewer role". It is not used in the proof
   of Theorem 11.1, which carries its own version (from D7 §9.2, audited by R8).
2. **Remark 11.4**: conditional lower bound D(P) ≥ (c_0·0.7045 − ε) n/√log n ≈ 0.634 for all large P, given Price,
   MS*(κ_0), and MS for Z[ω]. My own two-line deduction from the proof of Theorem 11.1 (s can be taken
   arbitrarily small).
3. **Remark 7.21**: the bound 0.227 (8/π)^{g/2}/g of Theorem C is 1.69 at g = 9 and 1.19 at g = 8, so the conjecture
   min c_K = 1.5513 in degree ≥ 4 is open only for degrees 4 to 16. My arithmetic.
4. **Remark 10.2** (old conjectures ↔ MS*), **§11.3** (what the theorem does not say; includes the example "a
   subset of proportion 0.81 of a triangular disc is in the range", 0.7045/0.81 = 0.870 < 0.8757), **the paragraph
   after the table in §3.2** (0.724 = 0.7045/0.9730), and "The numbers" in §11.2 (room factors 1.24, 1.43, 1.36,
   1.98).
5. **The proof of Lemma 6.4 as written here** is my rewriting of D7 Lemma 8.1 (audited by R8 in D7's form). I
   changed M^{-2} to M^{-1} and spelled out the lattice-point bound by reference to the proof of Lemma 6.3.
6. **The proof of Corollary 11.3** and Remark 11.2(3) ("known only for a family F") are my formulation of D7 §9.2's
   closing paragraph; R8 audited the corollary as an implication.
7. **§9 proofs** (Lemma 9.1, Theorem 9.2, sketch of 9.4, Theorem 9.6) are abbreviations of [DS] §3 and E6 §6. The
   underlying proofs were audited (R6, R7); my abbreviations were not.
8. **The five-step sketch in §10.2** is my condensation of [DS] §1.3.
9. **All of §12** reports N8, which no reviewer has seen, including the identification "old heuristic formula =
   2^l m_K (diamond), 4^l m_K (square)", which I checked only on the three quartic examples (5.05, 6.86, 10.27
   against 2 × 2.527, 3.430, 5.137).
10. **§13** condenses L8; nobody re-checked L's searches, and the "not found" paragraph is a report of a search,
    not a novelty claim.
11. The status table of §1.3 and the table of §3.2 are my classification.

## 4. For the coordinator

- Labels that other documents might cite and that no longer exist: `sub:checks`, `sub:nonCM`, `sub:lit7`,
  `prop:local`, `rem:adelic`, `sub:MS`, `def:MS`, `conj:MS`, `conj:MS4`, `thm:reduction`, `rem:numbers`,
  `sub:periodic`, `eq:nonCM`. New: `lem:boxfield`, `sub:auditcK`, `rem:zeta12`, `sec:periodic`, `lem:L`, `thm:NK`,
  `cor:NK`, `prop:NKeq`, `rem:NKeqsplit`, `thm:NKinf`, `thm:LG`, `thm:P`, `ex:sqrt2`, `thm:PCM`, `thm:SCM`,
  `sub:numNK`, `sec:dense`, `def:MSstar`, `thm:MSQi`, `st:MSCM`, `sec:main`, `thm:main`, `cor:CMcase`,
  `rem:lower`, `sub:gap`, `sec:noncm`, `eq:mK`, `thm:N`, `sec:lit`, `sub:unreviewed`.
- The date line reads "19 December 2026, Draft for review, second version".
- Two sources remain unread and are flagged in §1, §13, the caveats and the bibliography: Odoni, J. Number Theory
  10 (1978) 324–333; Erdős–Fishburn, Discrete Math. 160 (1996) 115–125.
