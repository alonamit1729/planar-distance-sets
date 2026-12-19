# Arithmetic rigidity of planar few-distance sets

A 24-hour research campaign (18 to 19 December 2026) built on Price and GPT-6.3 Astra, *A proof of the planar
Erdős distinct distances conjecture*, [Hexagon 2612.03581v1](https://hexagonmath.org/2612.03581v1), in particular
its Assertion A: a set $P$ of $n$ points with $D(P)\le n/\sqrt{\log 2n}$ distinct distances lies, after a
similarity, in a conjugation-stable number field of degree at most $100(\log\log 2n)^2$.

Everything here was written by Claude sessions (investigators, independent reviewers, a coordinator). **No human
has checked any of it.** Each document says, statement by statement, whether it is established in the literature,
proved here and independently audited, a proof draft, conditional on Price's unrefereed manuscript, computed, or
conjectural. External theorems were mostly confirmed from secondary sources only.

## Documents (`paper/`)

| file | what it is |
|---|---|
| `price-algebraicity.pdf` (.tex) | Document 1, *Understanding Price's algebraicity theorem*: a guide to the proof of Assertion A, an audit of it, and the degree accounting. |
| `quadratic-rigidity.pdf` (.tex) | Document 2, *Toward quadratic arithmetic rigidity of extremal planar distance sets*: the main report. |
| `dense-subsets.pdf` (.tex) | Document 3, *Dense subsets of the square and triangular lattices determine as many distances as discs*: a self-contained paper with the one unconditional theorem of the campaign that has a complete written proof. |

## Main results and where they are proved

| result | status | where |
|---|---|---|
| No counterexample to Assertion A; Lemma 2.1 and the entropy core (Sections 3, 4) of the manuscript correct | two independent readings; the rest of the manuscript one reading per section | Document 1; `journal/R-phase1-kill-test.md`, `R-phase2-entropy-audit.md`, `P-audit-*.md` |
| Degree bound is really $[F:\mathbb{Q}]\le 16\lceil C_*W\rceil$; $(\log\log)^2$ is a parameter choice | reading of the manuscript | Document 1; `journal/B-phase1-degree.md` |
| Field robustness, Theorem R (rigidity criteria), $[F:\mathbb{Q}]=[\mathrm{Aut}:\mathrm{Sym}]$ for the 13 extremizers with $k\le 7$ | proved and audited; computed | Document 2 Sections 2 to 5; `journal/C-phase1-rigidity.md`, `R-phase2-rigidity-audit.md`; `code/C/pattern_aut*.py` |
| Conditional box theorem B2 | implication audited; hypotheses are Price's | Document 2 Section 6; `journal/B-phase2-box-route.md`, `R-phase3-box-audit.md` |
| Model-set constant $c_K$; $c_K\ge 1.066$ for every CM field other than $\mathbb{Q}(\sqrt{-3})$ (0.7045) and $\mathbb{Q}(i)$ (0.9730) | proved and audited, given cited theorems | Document 2 Section 7; `journal/C-phase4-cK-theorem.md`, `R-phase5-cK-audit.md`; `code/C/cK_*.gp` |
| Norm Kneser inequality $\mu_m(A-A)\ge |A|/N(m)$, local-global theorem, periodic sets never beat the disc | proved and audited | Document 3 Sections 3 and 4; Document 2 Section 9; `journal/D-phase5-norm-kneser.md`, `R-phase6-norm-kneser-audit.md`; `code/D/` |
| Dense subsets of Gaussian and Eisenstein discs: $D(S)\ge(1-o_\delta(1))\,c\,|S|/\sqrt{\log|S|}$ with $c=0.9730$, $0.7045$ (ineffective) | proved; journal proof audited twice ($\mathbb{Z}[i]$), paper text read once by a referee | Document 3; `journal/D-phase6-dense-subsets.md`, `R-phase7-*.md`, `R-phase9-doc3-referee.md` |
| The same for all CM fields | proof draft | Document 2 Section 10; `journal/D-phase7-general-fields.md`, `R-phase8-general-fields-audit.md` |
| Conditional main theorem: Price's (A), (B'), (C) and the dense-subset statement for all fields imply that near-extremal sets lie in $\mathbb{Q}(\sqrt{-3})$ | implication audited | Document 2 Section 11 |
| Non-CM fields: $m_K\ge 1.3780$ (quartic), $m_K\ge 0.983$ in every degree when $l\ge1$, $e\ge 3s+3$ | each audited once; sextic bound 1.1549 unreviewed | Document 2 Section 12; `journal/N-phase8-non-cm.md`, `N-phase9-non-cm.md`, `R-phase10-non-cm-audit.md`; `code/N/`, `code/R/phase10/` |
| Literature comparison | search only; Odoni (J. Number Theory 10, 1978) and Erdős–Fishburn (1996) not read | Document 2 Section 13; `journal/L-phase8-literature.md` |

## Layout

- `JOURNAL.md`: the coordinator's log, phase by phase, with every correction. Start here.
- `journal/`: one file per investigator or reviewer pass. Prefix `R-` and `P-` are independent reviews; `A`, `B`,
  `C`, `D`, `E`, `N` are investigators; `L` is the literature review; `W` the Document 2 integration.
- `code/<role>/`: every script with its log. Python 3 (numpy, sympy, mpmath, scipy, cypari2) and PARI/GP.
- `paper/`: LaTeX sources and PDFs.

## Checking

- Papers: `cd paper && latexmk -pdf <name>.tex`.
- Scripts are standalone and rerunnable: `python3 code/<role>/<script>.py`, `gp -q code/<role>/<script>.gp < /dev/null`.
  Each `.log` beside a script is the output of the run reported in the journals. All runs take seconds to minutes.
- Price's manuscript is not copied here; download it from Hexagon. Line numbers in the journals refer to its
  TeX source `89-proof.tex` in `https://hexagonmath.org/src/2612.03581v1`.
