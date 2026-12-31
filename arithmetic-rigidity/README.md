# Arithmetic rigidity of planar few-distance sets

A 24-hour research campaign (18 to 19 December 2026) built on Price and GPT-6.3 Astra, *A proof of the planar
Erdős distinct distances conjecture*, [Hexagon 2612.03581v1](https://hexagonmath.org/2612.03581v1), in particular
its Assertion A: a set $P$ of $n$ points with $D(P)\le n/\sqrt{\log 2n}$ distinct distances lies, after a
similarity, in a conjugation-stable number field of degree at most $100(\log\log 2n)^2$.

Everything here was written by Claude sessions (investigators, independent reviewers, a coordinator), except
the Lean proof of Assertion A in [`assertion-a/`](assertion-a), which is ChatGPT's. **No human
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
| Proof of Assertion B (Sections 9 to 25 of the manuscript, with what they use from Sections 2, 5, 6 and 8): no error found; it gives every fixed constant in the bound on distances and the proportion 9/10, and every proportion below 1 when one cut of Section 25.6 is moved | three readings by sessions of Claude: two on 19 December in 4 segments, one on 30 December by one reader with every constant followed; no human check; in Lean only 22 passages: the three that decide the proportion (the count of Section 22.6, the cut and the colours of Section 25.6, the last paragraph), Section 22.2 in two parts (estimate (22.4) with the step of Section 25.2 that uses it; the count of the rotations of small height with the omissions that rest on it, with the theorem of Guth and Katz on rich motions taken from Astra's Lean proof of Assertion A), Section 22.3 in five parts (the additive estimate; the basis of monomials, its integral multiples and the level `H`; the discriminant of the basis and the count of evaluations, at most `n e^{R⁷}`; the rounding in the basis and estimate (22.5), at most `n e^{R⁷}` lattice points in the convex body; the long indices, with one integer `D ≤ e^{R¹⁰}` for the 2 consequences), Section 22.4 (the lifted motion equation (22.7)), and the first count of Section 22.5 for one pair of offsets, in two parts (estimate (22.9) with the constants `18r` and `1/14`, and for a nonzero class a nonzero integer `ζ` of the field of rotations, with conjugates at most `e^{R¹¹}`, whose ideal the denominator of every rotation that occurs divides; then the count at a fixed ideal that Section 22.2 states, at most `(2q + 2)^m e^{9m²}` rotations in a field of degree `m`, the sum over the denominators, in which the product (22.10) is at most `e`, and the count itself, at most `9^r |B| exp(18r − F₀/(28d)) (2R² + 2)^m e^{9m² + 1}` times the length of the list of (22.3)), and the second count of Section 22.5 for one pair of offsets (its main estimate (22.11) for one rotation `u`: when the long directions span a space of dimension at least 2, at most `8^r ∏(2M_i + 1) / Q²` displacements of class 0, where `Q` is the part prime to one integer `m ≤ e^{R¹⁰ + R³}` of the least positive integer `q` with `q u` integral; then the sum over the rotations, at most `8^r ∏(2M_i + 1) exp(9r/2 − F₀/(112d)) (2R² + 2)^m e^{9m² + 1} · 4` times the length of the list), and the sum over the pairs of offsets, which ends Section 22.5 (in the ranges of the manuscript and for `224 d ≤ R^0.02`, the pairs of a rotation and a displacement that the section counts, with those of the pairs of offsets that have one rotation only, number at most `n exp(−R^0.18)`), and Section 22.6 in two parts (the comparisons of segments in the exceptional cases of Section 22.5, with a passing first segment and a ratio from the list of (22.3), number at most `3 R^{C₀} e^{−R^0.18} ω n³`, under the second and third lines of the bound (22.2) for the passing pairs; this is below `ω n³ R^{−100}` for large `R`; then the relation of (22.12) as a set of pairs of labels, and the proof that the comparisons between retained segments of one colour outside it are all counted, at most `(c₂ + 12 C₁ C + 3) ω n³ R^0.21` of them, so that with the count of the first passage the relation has at least `(θ − o(1)) n² / C₁` pairs and `dim_E W₀ = 1`; the 2 passages of that section that Assertion B does not use are left out), and Section 22.7 in two parts (the fractional ideal `𝔞` with `Λ ∩ W₀ = 𝔞 w∗`, the radii `T_σ`, and the volume estimate `∏ T_σ ≤ n e^{R⁷} √|disc E| N𝔞`, by a version of Minkowski's theorem for many lattice points; then the points of the box: for every pair `(p, q)` of the relation the number `z = (p − q)/γ` lies in `E`, with `|σz| ≤ e^{2R³} T_σ` and `m z ∈ 𝔞` for an integer `1 ≤ m ≤ e^{R³}`, with `log|disc E| ≤ R¹⁰` and box parameters at most `R²⁰`, and some point `q` has at least the average number of partners), and the assembly of Proposition 22.1 (the theorems for Sections 22.2 to 22.7 each have hypotheses of their own on the field `E`, the rotations, the level `H` and the long indices; these are derived in one setting from the hypotheses of Section 22.1, with the field of rotations stable under complex conjugation, a long index and one threshold `R₀` proved on the way; so the first conclusion of Proposition 22.1 is a theorem, with no hypothesis from outside the proposition: for `R ≥ R₀`, a degree at most `A₁ (log R)²` and every `b` with `b C₁ ≤ θ − ε`, a similarity puts at least `b n` of the points into a box of parameter `R²⁰` in a conjugation-stable subfield, with `n` in the bound for the radii), and estimate (5.3) of Section 5.1 (a finite set `U` with `|U − U| ≤ e^κ |U|`, `κ ≥ 1`, is covered by few translates of `2B` for a proper progression `B ⊆ 2(U − U)` of rank at most `25 C κ⁶`; this rests on a theorem of Sanders, with the constant `C`, which is a hypothesis; it replaces the progression among the hypotheses of Proposition 22.1 by the bound `|P − P| ≤ exp(R^0.001) |P|`); that bound and the other hypotheses of the proposition, which Sections 9 to 21 and 23 to 25 supply, are not formalized | [`assertion-b/`](assertion-b); `journal/P-audit-sec*.md`, `P2-audit-sec*.md`; `lean/ArithmeticRigidity/AssertionB/` |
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

## Checking

- Papers: `cd paper && latexmk -pdf <name>.tex`.
- Scripts are standalone and rerunnable: `python3 code/<role>/<script>.py`, `gp -q code/<role>/<script>.gp < /dev/null`.
  Each `.log` beside a script is the output of the run reported in the journals. All runs take seconds to minutes.
- Price's manuscript is not copied here; download it from Hexagon. Line numbers in the journals refer to its
  TeX source `89-proof.tex` in `https://hexagonmath.org/src/2612.03581v1`.
