# Eight distances: the largest planar set has nineteen points and is unique

Software and data for the paper *The largest planar eight-distance set* by Alon Amit and Claude (Anthropic): a planar set with at most
eight distinct distances has at most 19 points, and the only one with 19, up to similarity, is the hexagon H₂ of side 2 in the
triangular lattice. There are exactly five such sets with 18 points.

- Paper: [Hexagon 2612.12529](https://hexagonmath.org/2612.12529), posted on 30 December 2026; version 2, of 2 January 2027, corrects only the description of GPT-6.3 Astra. The same text is here as [`paper/eight-distances.pdf`](paper/eight-distances.pdf) (source `paper/eight-distances.tex`).
- Version 2 cites the code at the tag [`g8-v2`](https://github.com/alonamit1729/planar-distance-sets/tree/g8-v2), and version 1 at [`g8-v1`](https://github.com/alonamit1729/planar-distance-sets/tree/g8-v1). The programs and data are the same. [`hexagon/`](hexagon) has the file that was uploaded and the text of the submission form.
- It extends the complete lists of 12-point and 11-point sets with at most seven distances in
  [`../seven-distances/twelve`](../seven-distances/twelve) and [`../seven-distances/eleven`](../seven-distances/eleven). Keep the two folders side by side.

| Paper | Here |
|---|---|
| Theorem 6 (the 972 twelve-point sets) | `../seven-distances/twelve`, `../seven-distances/thirteen`, `../seven-distances/six` |
| Proposition 7 (the two exceptional sets) | `../seven-distances/twelve/convex.py` |
| Lemma 8 (the 61 curves), and the modular shortcuts of Section 3.3 | `../seven-distances/thirteen/curves_check.py` → `curves_check.log` |
| Proposition 9 (extending them to 19 points) | `extensions/extend.py 12 19` → `extend-12-19.json`, `.log` |
| Theorem 13 (18 points) | `extensions/extend.py 11 18` → `extend-11-18.json`, `.log`; `extensions/eighteen.py` |
| Section 8, second route | `extensions/extend.py 11 19` → `extend-11-19.json`, `.log` |
| Section 8, checks | `extensions/check_numeric.py n N` (needs a checkout of `affinemess-website` next to this repository), `extensions/subsets_check.py n`, `extensions/count_check.py` |

`extend.py` needs `python-flint`, SymPy and `cypari2`; the three runs take 40 seconds, 100 seconds and 160 seconds on three or four cores.
All comparisons are exact: floating point only proposes which conjugate of an algebraic number is meant, and the proposal is certified. The ratios in
`shapes` in the output files are rounded for reading; `exact_ratios` has the exact ones.

GPT-6.3 Astra, an AI model developed by OpenAI, refereed the paper twice (December 2026). The second report led to shorter proofs of Lemmas 5 and 10, to Lemma 8, to the exact comparisons
in `extend.py`, and to `count_check.py`. No result changed.

# Fourteen to seventeen points

[`ranks/`](ranks): exactly 27 sets with 17 points, 137 with 16 points, 572 with 15 points and 1906 with 14 points have eight distances (note
[`ranks/smaller-sets.pdf`](ranks/smaller-sets.pdf)).

# The first proof that g(8) = 19

The rest of this folder belongs to the first version, *Planar eight-distance sets have at most nineteen points* (4 December 2026),
[`paper/first-proof.pdf`](paper/first-proof.pdf). It proves the bound in another way, without the lists of 11 and 12 points, and remains as an
independent check. It uses the 84 fourteen-point seven-distance sets of `../seven-distances/fourteen`.

## Layout

| First proof | Here |
|---|---|
| Proposition 9 (extending the 84 fourteen-point sets) | `partA.py` → `partA.json` |
| Proposition 11 (diameter graphs) | `thrackles.py` → `graphs13.json`, `graphs14.json`, `graphs15.json` |
| Proposition 12 (rank search, m = 14, 15) | `endpoints.py`, `run_subset.py`, `cycles_run.py` → `sub14_leaf.jsonl`, `sub15_leaf.jsonl`, `result15_0_775.jsonl` |
| Proposition 16 (thirteen-cycle lemma) | `c13/certify2.py` (see `c13/README.md`, `c13/STATUS.md`); final run `c13/w_a.jsonl.gz`, `c13/w_b.jsonl.gz` |
| Corollary 18 (regular 13-gon) | `circles_check.py` |
| Separate checks | `independent/` (see its README) |
| Replay in a fresh environment | `REPLAY.md`, `replay-2026-11-20/` |
| Not in the paper: the nineteen-point set is unique | `nineteen/` (note `nineteen-points.pdf`) |
| Not part of the proof: how big a lemma-free search would be | `search-scale/` (note `search-scale.pdf`) |

`NOTES.md` is the working log of the check (18–20 Nov 2026), with the commands used.

## Running

Python 3 with `python-flint` 0.9.0, SymPy, NumPy, SciPy and mpmath (`pip install -r requirements.txt`).
The commands are listed in `NOTES.md` under *Running*. The large outputs of the certificate are gzipped
(`gunzip -k c13/*.jsonl.gz` restores them).

## Changes from the research copy

This folder is a copy of `research/g8-dot-check` from the private repository
`alonamit1729/erdos-fishburn-research` (branch `g8-paper-review`, 4 Dec 2026). Changes: absolute paths in
`partA.py` and `circles_check.py` replaced by paths relative to this folder; the five JSONL files in `c13/`
over 1 MB gzipped; the two referee reports left out (they also cover unrelated unpublished work). No
computation was changed.

On 4 December 2026 the folder moved to this repository from a branch of the website repository (commit
`9dbe11f`); `partA.py` now finds the seven-distance code in
`../seven-distances`, and the paper's links point here. No computation was changed.

