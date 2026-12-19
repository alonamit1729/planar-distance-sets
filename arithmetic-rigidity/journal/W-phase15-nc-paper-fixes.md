# W, phase 15: fixes to `paper/dense-subsets-nc.tex` after the two referee reports

Editor W, 19 Dec 2026. Sources: `R-phase14-nc-paper-audit-A.md` (Sections 1 to 5), `R-phase14-nc-paper-audit-B.md`
(Sections 6 to 12), `N-phase13-remaining-signatures.md` with its audit `R-phase14-signatures-audit.md`.
Files changed: `paper/dense-subsets-nc.tex`, `paper/dense-subsets-nc.pdf` (44 pages, clean `latexmk` build, no
undefined references; two overfull boxes of 7pt and 2pt that were there before). No mathematics was changed
beyond the listed fixes. Every listed fix was applied; none was refused.

## 1. Fixes of audit A

| fix | where | change |
|---|---|---|
| A1 | proof of Lemma 3.12 (types of norms) | "neighbourhood base of open cells" replaced by "cells that are neighbourhoods of the point (they need not be open sets: polar rectangles are half-open)" |
| A2 | (D), Section 2.4 | hypothesis `g(1) != 0` added |
| A3 | proof of Lemma 5.2 | `x_1 := max(Y_0, 2^{1/gamma_1})`, with the reason (`z >= 2`, as Lemma 5.1 requires) |
| A4 | remark at the end of Section 3 | "signs and shapes" replaced by "signs (and likewise arguments and unit residue classes)"; added: cells with a different distribution of `|N t|` differ at relative order `1/log x`, with the referee's figures (3.5%, 4%; `2e-4`, `1e-3` after dividing by the local density) |
| A5 | (H) | the sum defining `L(s, omega)` is over integral ideals prime to `m` |
| A6 | notation | see section 3 below |
| A7 | status | the classical theorems are said to be still unchecked at a source (abstract footnote, Section 1.4, item 8 of Section 12.1) |

## 2. Fixes of audit B

| fix | where | change |
|---|---|---|
| B1 | Proposition 10.1, Step 2 | `eps = min(1/2, ...)` |
| B2 | Lemma 8.1(b), proof | added "which is at least `(1-eps)^2 min(|W|,|W'|)/2`" |
| B3 | Proposition 10.1, condition (i) and Step 3 | added "`Lambda_3` is decreasing in `eta_0`" at both places |
| B4 | Proposition 10.1, check of hypothesis (i) | added: `|u_sigma| <= eta_k R_sigma/2` at real places, `<= eta_k R_sigma/sqrt 2` at complex places |
| B5 | Remark 11.1(1) | the statement (convex centrally symmetric `W = W'`: image of measure at least `|W|`, equality for the diamond) with the referee's proof. Label: found by the referee of Sections 6 to 12, read by nobody else, not used in the paper. I added the degenerate case `M_+ = 0` (that part of `W` is a null set) and the reason for `ab <= 4 M_+` (largest value of `xy` on the line is `ab/4`); I checked the argument and agree with it |
| B6 | Section 12.2 | the paragraph "Distances of subsets" is replaced by the referee's table of 30 sets at `R = 15` (pairs such as "quarter / half diamond" are split into two rows), the sentence on the smallest ratios at `R = 7, 11, 15`, the linear-programme evidence (marked as proving nothing), and a second paragraph with the coverage table and the reason why the full box is far from its limit while the diamond is not |

The numbers in the tables are copied from audit B and were not recomputed. The diamond at `R = 15` has 28209
points in the first table and 28205 in the second, as in the audit (two scripts).

## 3. Notation changes (A6)

- `w = |mu_K|` is now `w_K` everywhere (Sections 2.1, 2.3, 4, 7, 8.3, 9); `w` is left for elements of `K_R`.
- `b` of Section 3.4 is now `b_K` (10 places in Section 3).
- The numbers of prime divisors `omega_gamma`, `omega_s`, `omega^z`, `omega_W`, `omega^z_psi` are now
  `p_gamma`, `p_s`, `p^z`, `p_W`, `p^z_psi` in sans serif (`\mathsf p`); `omega` is left for characters. The
  referee named two of the five; all were renamed to keep one notation.
- Lemma 3.11(b): `k` is now `n`. Proof of Lemma 3.11(a): `g_1` is now `gamma_0`.
- The expectation is now written `Ex` (macro `\E`), with the words "denotes expectation" at its first use; `E`
  is left for the Euler product of (1.1).
- Not changed: `k` as the index of `H_k`, `M_k`, `eta_k` in Section 10 and `k_v`, `k_p` (not listed by the referee).

## 4. Status section and abstract

- Abstract: the last sentence now describes the new Corollary 1.3; a footnote gives the review status.
- Section 1.4: new paragraph "Review" (two referee sessions, Sections 1 to 5 and 6 to 12, no error found;
  probabilities 0.97, 0.92, 0.95, 0.96, 0.93, 0.88, 0.98; classical theorems still to be checked at a source;
  no human has read the paper; what was not tested numerically). It also says that parts (b) to (e) of the
  corollary were rewritten after the review and have not been read by a referee.
- Section 12.1: item 1 (Section 3 has now been read by a referee), item 3 (the line by line reading of [DSCM]
  Lemmas 4.1 to 4.8 has been done), item 8 (still from memory).

## 5. Corollary 1.3

New statement, for `K_0` not CM, with every bound cited as a statement of the note
`journal/N-phase13-remaining-signatures.md` and its audit, not as a published result:

- (a) unchanged.
- (b) `s = 0`: `MS*(K_0, 0.9730)` for every field, given Theorem 13.A (probability 0.88; computer certificates
  and field lists). Contains the quartic case.
- (c) `l >= 1`, `e >= 2.068 s + 2.20`: given Theorem 13b.1, `m_K^2 >= 0.1344 * 2.4317^e * 0.15925^s`.
- (d) `l = 0`, `s = 1`: `e >= 5`; `e = 4` and `w_K != 18`; `e = 3` and `w_K = 2`; given Proposition 13b.4.
- (e) not covered: (i) `l >= 1`, `s >= 1`, `e < 2.068 s + 2.20`; (ii) `l = 0`, `s = 1` with `e = 1`, or `e = 2`, or
  `e = 3` and `w_K in {4, 6}`, or `e = 4` and `w_K = 18`; (iii) `l = 0`, `s >= 2`, every `e`.

The old parts (c), (d), (e) are absorbed: sextic `(2,1,0)` and `(1,2,0)` are now in (b); `(1,0,1)` is in (e)(ii).
The paragraph after the corollary, the status paragraph "Cited bounds", the paragraph "Open", the proof of the
corollary and the paragraph "In the terms of [QR, Section 11]" were rewritten to match.

Points where I had to decide something:

1. **Strict inequality.** Theorem 13.A says `m_K^2 >= 0.9467`, and `sqrt(0.9467) = 0.97298 < 0.9730`, while
   part (a) gives `MS*` only for `kappa < m_K`. So the proof of (b) does not use the threshold but the
   certified bounds by signature from the audit (smallest `m_K^2 >= 0.9566`, signature `(1,5)`), `1.3780` for
   `(1,1)` and `0.983` of [QR, Theorem 12.4] for the rest: `m_K >= 0.978`. For (c): `2.4317^{2.068} * 0.15925 > 1`,
   so the bound is at least `0.1344 * 2.4317^{2.20} > 0.949` on the stated range. For (d) the bounds of 13b.4
   are at least 0.964. These three small computations are mine and are not in the audits.
2. **What is not used.** The note's exact table for `s = 1` (which would shorten (e)(i) to `e = 1, l <= 19`;
   `e = 2, l <= 14`; `e = 3, l <= 9`; `e = 4, l <= 3`) and its bound for `l = 0`, `s >= 2` with an `O(1)` are
   mentioned after the corollary as not used: the audit did not recheck them. So (e) is larger than the
   note's own list of open cases.
3. The audit's remarks on the note (0.15925 is not the maximum, the true value is 0.16547; `deg u in {6,12}`)
   do not change any statement quoted in the paper; the paper quotes 0.15925 as in the note.

## 6. For the caller

- The corollary's new parts and the three computations in point 1 have not been read by a second session.
- The paper still cites [QR] Statement 12.3(a) and Theorem 12.4 by number; I did not open
  `quadratic-rigidity.tex` to recheck those numbers.
