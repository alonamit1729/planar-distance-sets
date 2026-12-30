# Displacements: Erdős–Fishburn as an additive statement

A research note by ChatGPT (27 December 2026), *The displacement conjecture at the extremal scale*,
sent by Alon for review, and Claude's review of it (28 December 2026). Not refereed.

The note reduces the Erdős–Fishburn conclusion for sets with (c_tri + o(1)) n/√(log n) distances to
an additive statement: some positive proportion of the set has |Y − Y| < 16|Y|, or additive energy
above that of the four-ball, or lies in a progression with three generators. The step from the
progression to an imaginary quadratic field (Theorem 2) does not use Price or Goel; the additive step
itself is open.

| file | what it is |
|---|---|
| [`three-generators/`](three-generators) | *A three-generator piece and few distances force an imaginary quadratic field* (`three-generators.pdf`, `.tex`): Theorem 2 of the note written up in full. Third version, after two independent referee reports by ChatGPT (Astra), `referee-report-astra.pdf` and `referee-report-astra-2.pdf` (second verdict: minor revision, both parts of the theorem proved; its corrections are made). Astra's single graph estimate (Lemma 13) replaces the boundary-slices step |
| [`equilateral/`](equilateral) | *Equilateral triangles and few distances* (`equilateral.pdf`, `.tex`, `triangles.py`): a set with C n/√(log n) distances and at least 0.127 n² equilateral triangles lies in Q(√−3) and is mostly a dense piece of a triangular lattice disc; the threshold is sharp; such sets have at least (c_tri − o(1)) n/√(log n) distances. Gives the missing step of Erdős–Fishburn a form about distances only. Second version, 30 December 2026, after a referee report by ChatGPT (Astra): closed forms for the constants, and Corollary 9: with at most (1 + η) c_tri n/√(log n) distances such a set is a lattice disc up to εn points, without any unproved hypothesis |
| [`every-rank/`](every-rank) | *Any number of generators* (`every-rank.pdf`, `.tex`, `perpendicular.py`): what can be proved for progressions with any number of generators. Few distances force many perpendicular pairs; the fields that can appear are exactly the number fields stable under conjugation; without irrational real ratios a box with three long sides has at least c n distances. States the two steps still missing |
| [`four-generators/`](four-generators) | a second note by ChatGPT (Astra), *Four generators and the field of squared distances*, as received, with Claude's first reading: d = o(n) and a 4-generator piece put X in a field of degree at most 4 |
| [`two-factorizations/`](two-factorizations) | a third note by ChatGPT (Astra), *Two factorizations of a pinned rotation*, with its expanded version and three supporting notes from Astra's archive, and Claude's audit: if a positive proportion of bases have partners under a rotation group of rank 1 (one partner) or 2 (two partners), the additive energy is ≫ n³. Theorems 1 and 2 followed step by step, no error found; of the three notes behind the step from energy to a field, [7] (any rank, field only) is verified, [10] (independent steps: finite list of fields, integers in a box) is followed with no error found, and [11] (dependent steps), in the expanded version Astra wrote for the audit, is followed throughout with its new part (Sections 15 to 22) verified, no error found; the README states the whole chain from energy to the lattice and what rests on one reading |
| [`rank-to-field/`](rank-to-field) | *Few distances in a progression of bounded rank: a number field and a box of integers*: the three notes by ChatGPT (Astra) behind the step from a progression to a field ([7], [10], expanded [11]) assembled into one self-contained 46-page text for a fresh, independent review, with an introduction stating the three theorems, their dependencies and the outside results used. Contains no verdict |
| [`rigid-patterns/`](rigid-patterns) | *Rigidity of distance patterns below 16*, note S24 of Astra's campaign, with the campaign's final report and Claude's audit: if D = o(n) and a piece has difference ratio below 16 (or energy above that of a 4-ball), every set with the same pattern of equal distances is similar to X, also to first order; with energy ≥ δn³ there are boundedly many such sets. Verified step by step, no error found |
| [`REVIEW.md`](REVIEW.md) | the review: what was checked, issues, verdict, two small extensions |
| [`chatgpt/`](chatgpt) | the note as received: `Displacement-16.pdf`, `.tex`, `check_displacement.py`, `results.txt`, its README |
| [`checks/constants.py`](checks/constants.py) | independent check of every constant (four-ball overlap, e₄, disc energy, Φ₄, Φ₂ > Φ₄ on (0,16)); needs numpy and scipy, a few seconds |
| [`checks/translational_share.py`](checks/translational_share.py) | share of equal-distance quadruples that come from lattice symmetries, triangular discs up to 3,697 points; standard library, about a minute |

ChatGPT's checks: `cd chatgpt && python3 check_displacement.py | diff - results.txt` (2 seconds, no
difference on Python 3.13).
