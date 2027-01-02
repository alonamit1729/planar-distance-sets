# Arithmetic rigidity of planar few-distance sets

A 24-hour research campaign (18 to 19 December 2026) built on Price and GPT-6.3 Astra, *A proof of the planar
Erdős distinct distances conjecture*, [Hexagon 2612.03581v1](https://hexagonmath.org/2612.03581v1), in particular
its Assertion A: a set $P$ of $n$ points with $D(P)\le n/\sqrt{\log 2n}$ distinct distances lies, after a
similarity, in a conjugation-stable number field of degree at most $100(\log\log 2n)^2$.

Everything here was written by Claude sessions (investigators, independent reviewers, a coordinator), except
the Lean proof of Assertion A in [`assertion-a/`](assertion-a) and, in [`price-library/every-ratio/`](price-library/every-ratio),
the patch that proves Assertion C at every fixed ratio and the bridge to Goel's Proposition 4.5, which are ChatGPT's;
that folder also holds four files of Dave Goel's Lean definitions, unchanged. Liam Price's Lean library itself is in
[`price-library/every-ratio-4.37.1/`](price-library/every-ratio-4.37.1), with those patches and our port to Lean 4.37.1. **No human
has checked any of it.** Each document says, statement by statement, whether it is established in the literature,
proved here and independently audited, a proof draft, conditional on Price's unrefereed manuscript, computed, or
conjectural. External theorems were mostly confirmed from secondary sources only.

## On Hexagon

The paper is [Hexagon 2612.04304](https://hexagonmath.org/2612.04304), *Arithmetic rigidity of planar sets with few distinct distances*.
Versions 1 and 2 (181 and 182 pages) were built from [`hexagon/`](hexagon), described below.
Version 3 (51 pages, posted 21 December 2026) is a restructuring built from [`v3/`](v3): its results on norms and on
lattice points on circles moved to two companion papers, *Norms in number fields*, [Hexagon 2612.05376](https://hexagonmath.org/2612.05376)
([`../norms-in-number-fields/`](../norms-in-number-fields)), and *Lattice points on almost all circles against additive
characters*, [Hexagon 2612.05389](https://hexagonmath.org/2612.05389) ([`../lattice-circles/`](../lattice-circles)). See [`v3/README.md`](v3/README.md).
A draft of version 4 (2 January 2027, not yet posted), in which the structure theorem of Price and Goel is a theorem and
Theorem D and Corollary E have no hypothesis, is in [`v4/`](v4); see [`v4/README.md`](v4/README.md).

## The paper, versions 1 and 2 (19 December 2026)

**`hexagon/arithmetic-rigidity.tex` / `.pdf`** (181 pages) is the single paper prepared for
Hexagon, "Arithmetic rigidity of planar sets with few distinct distances". It supersedes the
five drafts in `paper/`, which are kept as they were and do not contain the corrections made
after the referee report of 19 December. Upload package: `hexagon/arithmetic-rigidity-v1-hexagon.zip`;
title, abstract, MSC classes and tags: `hexagon/hexagon-metadata.txt`. The flat file is generated
(`python3 hexagon/tools/flatten.py`) from `hexagon/master.tex` and the part files.

## Documents (`paper/`)

| file | what it is |
|---|---|
| `quadratic-rigidity.pdf` (.tex) | Document 2, *Toward quadratic arithmetic rigidity of extremal planar distance sets*: the main report. Start with its Section 1.1. |
| `price-algebraicity.pdf` (.tex) | Document 1, *Understanding Price's algebraicity theorem*: a guide to the proof of Assertion A, an audit of it, and the degree accounting. |
| `dense-subsets.pdf` (.tex) | *Dense subsets of the square and triangular lattices determine as many distances as discs*. |
| `dense-subsets-cm.pdf` (.tex) | *Dense subsets of model sets in CM fields*: the same theorem for every CM field, with the sharp constant $c_K$. |
| `dense-subsets-nc.pdf` (.tex) | *Dense subsets of model sets in number fields that are not CM*: sharp constant $\kappa_K=2^l6^sm_K$, and $\kappa_K^2\ge1.307$ for every such field. |

## Main results and where they are proved

**Headline (Document 2, Theorem 11.7, conditional).** Assume Price's assertions (A), (B'), (C) with the campaign's
readings of the constants, and let $c<0.8757$. Then every sufficiently large planar set $P$ with
$D(P)\le c\,n/\sqrt{\log 2n}$ has $K(P)=\mathbb{Q}(\sqrt{-3})$, that is, $P$ is similar to a subset of the triangular
lattice. Corollary 11.9: for large $k$ every set with at most $k$ distances and at least $0.805\,g(k)$ points is of this
kind. Everything on the campaign's side of this chain has had at least one independent audit by another session;
the chain rests on Price's unrefereed manuscript.

| result | status | where |
|---|---|---|
| Assertion A of the manuscript, as printed; the same conclusion for sets with at most $n/(\log 2n)^{9/20}$ distances, and so for every constant in front of $n/\sqrt{\log 2n}$ | proved in Lean by ChatGPT (GPT-6.3 Astra), 30 December 2026; replayed here, and accepted by Lean's kernel and by a second, independent kernel; the Lean proofs were not read as mathematics, and no human has checked the statements; since 31 December 2026 a theorem of our Lean library (`price_P1`) | [`assertion-a/`](assertion-a); `lean/ArithmeticRigidity/AssertionA.lean` |
| No counterexample to Assertion A; Lemma 2.1 and the entropy core (Sections 3, 4) of the manuscript correct | two independent readings of every section from 3 on (`JOURNAL.md`, phase 20) | Document 1; `journal/R-phase1-kill-test.md`, `R-phase2-entropy-audit.md`, `P-audit-*.md`, `P2-audit-*.md` |
| Proof of Assertion B (Sections 9 to 25 of the manuscript, with what they use from Sections 2, 5, 6 and 8): no error found; it gives every fixed constant in the bound on distances and the proportion 9/10, and every proportion below 1 when one cut of Section 25.6 is moved | three readings by sessions of Claude: two on 19 December in 4 segments, one on 30 December by one reader with every constant followed; no human check; in Lean only 59 passages: the 3 counts that decide the proportion; Proposition 22.1 in the form that Assertion B uses, with no hypothesis from outside; estimate (5.3) from a theorem of Sanders; Proposition 21.1 with Section 21.5, the end product of Sections 9 to 21, from that theorem and 2 statements, Proposition 18.1 and the height assertion of Section 21.2; the height assertion itself, Sections 19.2 to 21.3, from Price's elimination estimates (19.1) and (19.2), stated as hypotheses; Proposition 18.1 from Sections 15 to 18, with estimates (13.1), (15.2), (15.4), (15.5), (15.7), (15.8), (16.1), (17.2) and (17.3), from the theorems of Stevens and de Zeeuw and of Murphy, Petridis, Pham, Rudnev and Stevens and from Propositions 10.1 and 13.1 as Section 15 uses them, Lemma 14.1 and the joint test (12.1), all stated as hypotheses; estimate (2.6) of Section 2.3, which Section 18 uses, from the incidence bound of Guth and Katz in ChatGPT's Lean proof of Assertion A; and Lemma 14.1 itself, all of Section 14, from Tao's noncommutative Balog–Szemerédi–Gowers theorem, stated as a hypothesis; and Sections 12.2 and 12.3, the last 2 parts of the proof of the joint test (12.1), and the additive combinatorics of Sections 11.4 and 11.5, as abstract statements; and the estimates (2.9) and (11.3) of Sections 2.4 and 11.3, which the joint test uses, from the point-line theorem and the bound of Guth and Katz in ChatGPT's Lean proof of Assertion A, (11.3) also for points of a number field with the parents, children and parts of Sections 11.1 and 11.3, and the comparison of masses (11.2) of Section 11.2 from the same bound, and the choice of depths (11.4) of Section 11.3 from (11.2), and the restrictions of Section 11.4 with the count of the comparisons at unpopular sums from (5.4) and (5.5), and Proposition 11.1, the extraction of additive label sets (11.1), at S = L from these and the rectangle bound, and the family M with (11.7) and the comparability at first residues of Section 11.5 from (11.1) and the rectangle bound, and of Section 12 itself the long directions, the bound (12.2) and the spaces V_i of Sections 12.1 and 12.2, with estimate (5.3) in every abelian group from the theorem of Sanders for abelian groups, and the rest of Section 12, so that the joint test (12.1) itself is proved from the theorem of Sanders alone. Missing in Lean: the theorems of Sanders, of Stevens and de Zeeuw, of Murphy, Petridis, Pham, Rudnev and Stevens and of Tao, Propositions 10.1 and 13.1 as Section 15 uses them (Sections 9, 10 and 13, with the test in large characteristic of Proposition 12.1 that Section 13.1 uses), the 2 elimination estimates, and Sections 23 to 25. The table of all passages is in [`assertion-b/README.md`](assertion-b/README.md) | [`assertion-b/`](assertion-b); `journal/P-audit-sec*.md`, `P2-audit-sec*.md`; `lean/ArithmeticRigidity/AssertionB/` |
| (P2) and (P3) of Hypothesis P, the forms of Assertions B and C that Theorem C uses (every ratio $D(P)\sqrt{\log 2n}/n$ below 1; in (P2) every proportion below 0.9) | proved in Lean 4.35.0 from Liam Price's own Lean library erdos-89, word for word as our Lean project states them (`price_P2_P3`), 1 January 2027; the library records weaker constants (proportion 1/80 at ratio 1/4 for B, ratio 1/2 for C), and the proofs are copied with the constants their inputs already give; 3 standard axioms, two independent kernels; the definitions print identically in Lean 4.35.0 and 4.37.1; ratios 1 and above: next row | [`price-library/`](price-library) |
| Goel's Propositions 3.9 and 4.5 for every constant $C$ in the bound on distances (`GoelInputA` of our Lean project), the input of Goel's route to Theorem D and to Corollary E in full | proved in Lean 4.35.0, 2 January 2027, from Price's Lean library extended to every ratio bound (our patch for Assertions A and B, on top of the patch of ChatGPT (GPT-6.3 Astra) that proves Assertion C at every fixed ratio): our `PriceB (9/10)`, word for word as our Lean project states it (`priceB`), which gives Proposition 3.9 for every constant, and Goel's `Prop45 C` for every $C$ in his own definitions (`prop45`, with a bridge by ChatGPT); the published statements of the library do not change; 3 standard axioms, two independent kernels; the definitions print identically in Lean 4.35.0 and 4.37.1; in our Lean project, `GoelAudit.lean` derives Theorem D from these two statements and the literature list `Asm5.Remaining5`, and the first statement of Corollary E also from Bernays' theorem; that list holds 30 classical statements, each of which was compared with its source (`lean/LITERATURE-CHECK.md`); until 2 January 2027 it also held the sieve lemma as printed in Iwaniec–Kowalski (Lemma 6.3), which is false in part of its range, and a corrected lemma, proved in Lean, has replaced it | [`price-library/every-ratio/`](price-library/every-ratio); `lean/GoelAudit.lean` |
| Theorems C and D and Corollary E in one Lean build, from the classical statements cited from the literature alone (`Asm5.Remaining5`, and Bernays' theorem for the statements about constants and Corollary E) | proved in Lean 4.37.1, 2 January 2027: Price's Lean library extended to every ratio bound, ported to Lean 4.37.1 (19 of its 401 files changed, for the newer Mathlib), is a package of our Lean project, and the project's library `PriceLibrary` proves from it the statements of the two `sorry`s left for Price and Goel, `price_P2_P3` and `goel_inputs_a`, as the same Lean expressions, and then the theorems (`PriceLibrary.theoremC`, `theoremD`, `theoremD_full`, `spectrum`, `corollaryE`, `erdos_fishburn_strong_large_k`, with all the statements of Theorem D and Corollary E); 3 standard axioms; two independent kernels accept the 142,884 declarations beneath them; no step between two versions of Lean is left; the list `Asm5.Remaining5` holds 28 different classical statements, each of which was compared with its source (`lean/LITERATURE-CHECK.md`), since two that are proved in Lean from the others left it on 2 January 2027; until that day it also held the sieve lemma as printed in Iwaniec–Kowalski (Lemma 6.3), which is false in part of its range, and a corrected lemma, proved in Lean, has replaced it | [`price-library/every-ratio-4.37.1/`](price-library/every-ratio-4.37.1); [`lean/PriceLibrary/`](lean/PriceLibrary); `lean/PriceLibraryAudit.lean` |
| Degree bound is really $[F:\mathbb{Q}]\le 16\lceil C_*W\rceil$; $(\log\log)^2$ is a parameter choice | reading of the manuscript | Document 1; `journal/B-phase1-degree.md` |
| Field robustness, Theorem R, $[F:\mathbb{Q}]=[\mathrm{Aut}:\mathrm{Sym}]$ for the 13 extremizers with $k\le 7$ | proved and audited; computed | Document 2 Sections 2 to 5; `code/C/pattern_aut*.py` |
| Conditional box theorem B2 | implication audited; hypotheses are Price's | Document 2 Section 6; `journal/R-phase3-box-audit.md` |
| Model-set constant $c_K$; $c_K\ge 1.066$ for every CM field other than $\mathbb{Q}(\sqrt{-3})$ (0.7045) and $\mathbb{Q}(i)$ (0.9730) | proved and audited, given cited theorems | Document 2 Section 7; `journal/R-phase5-cK-audit.md`; `code/C/cK_*.gp` |
| Norm Kneser inequality, local-global theorem, periodic sets | proved and audited; equality cases and geometric-mean form due to ChatGPT-Astra's note (`sources/astra-local-norm-products.txt`), checked in `journal/R-phase17-astra-note.md` | `dense-subsets` Sections 3, 4, 9.5 |
| Dense subsets of Gaussian and Eisenstein discs have at least $(1-o(1))\,c\,\lvert S\rvert/\sqrt{\log\lvert S\rvert}$ distances, $c=0.9730$, $0.7045$ | proved; audited twice in notes, paper read once | `dense-subsets`; `journal/R-phase7-*.md`, `R-phase9-doc3-referee.md` |
| The same for every CM field with constant $c_K$ | proved; audited once | `dense-subsets-cm`; `journal/R-phase12-ms-cm-audit.md` |
| The same for every non-CM field with sharp constant $\kappa_K=2^l6^sm_K$ | proved; audited in halves, new sections read once | `dense-subsets-nc`; `journal/R-phase14-nc-paper-audit-*.md`, `R-phase16-two-set-audit.md`, `R-phase19-nc-paper-new-sections.md` |
| $\kappa_K^2\ge 1.307$ for every non-CM field (packing bound for relative units) | proved; audited; tested on over 11,000 fields | `dense-subsets-nc` Section 12; `journal/R-phase17-packing-audit.md`; `code/R/phase17`, `code/R/phase19` |
| Earlier partial bounds on $m_K$ (quartic 1.3780; totally real $F$ by certificates and field lists) | audited; no longer needed | `journal/N-phase8-non-cm.md`, `N-phase13-remaining-signatures.md`, `R-phase14-signatures-audit.md` |
| Literature comparison | search only; Odoni (J. Number Theory 10, 1978) and Erdős–Fishburn (1996) not read | Document 2 Section 13; `journal/L-phase8-literature.md` |
| The 30 classical theorems that the Lean proof of Theorems C, D and Corollary E assumed on 2 January 2027 agree with their sources, and 2 of them (Prachar's theorem for $\mathbb Z[\omega]$, and the separation of points by characters) are now proved in Lean from the others, so 28 remain; the fundamental lemma of the sieve, the 31st until that day, is false as printed in Iwaniec–Kowalski (Lemma 6.3) and is now proved in Lean in a corrected form, with Lemma R for $\gamma\le1/560$ | each statement compared with a source and tested at the ends of its range, by sessions of Claude, 2 January 2027, and read a second time by GPT-6.3 Astra the same day, which found no false statement; no human check; the counterexample, the corrected lemma and the two reductions are checked in Lean | [`lean/LITERATURE-CHECK.md`](lean/LITERATURE-CHECK.md); [`sieve-lemma/`](sieve-lemma) |

## Layout

- `JOURNAL.md`: the coordinator's log, phase by phase, with every correction. Start here.
- `journal/`: one file per investigator or reviewer pass. Prefixes `R-`, `P-`, `P2-` are independent reviews; `A`, `B`,
  `C`, `D`, `E`, `N` are investigators; `L` is the literature review; `W` the Document 2 integration.
- `code/<role>/`: every script with its log. Python 3 (numpy, sympy, mpmath, scipy, cypari2) and PARI/GP.
- `paper/`: LaTeX sources and PDFs.
- `assertion-a/`: the Lean proof of Price's Assertion A by ChatGPT (GPT-6.3 Astra), published here on
  31 December 2026: two folders as Astra sent them and a third with one lemma renamed, on which the Lean
  project in `lean/` depends. See its README for what it proves, where it comes from and how it was checked.
- `assertion-b/`: a reading of the proof of Price's Assertion B with its constants (30 December 2026): report,
  log of the checks, and the statement that a formal proof should target. See its README. The parts of that
  proof that are proved in Lean are in `lean/ArithmeticRigidity/AssertionB/`.
- `sieve-lemma/`: a note of 2 January 2027 on the fundamental lemma of the sieve. As Iwaniec and Kowalski print
  it (Lemma 6.3), it is false when the sifting range is close to the level; the note gives a counterexample, proves
  the lemma in a smaller range, and says what this changes in Lemma R (the range of $\gamma$). Both the
  counterexample and the proof are checked in Lean. GPT-6.3 Astra refereed it the same day; the second version
  makes its clarifications and adds its two results (Section 6): at the level the relative error of every lower
  sieve is unbounded, already for a fixed density, and the same weights work for $z\le D^c$ for every fixed $c<1$.

## Checking

- Papers: `cd paper && latexmk -pdf <name>.tex`.
- Scripts are standalone and rerunnable: `python3 code/<role>/<script>.py`, `gp -q code/<role>/<script>.gp < /dev/null`.
  Each `.log` beside a script is the output of the run reported in the journals. All runs take seconds to minutes.
- Price's manuscript is not copied here; download it from Hexagon. Line numbers in the journals refer to its
  TeX source `89-proof.tex` in `https://hexagonmath.org/src/2612.03581v1`.
