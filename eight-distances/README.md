# (19, 8) proof: planar eight-distance sets have at most nineteen points

Software and data for the paper *Planar eight-distance sets have at most nineteen points* by Alon Amit and
Claude (Anthropic): every set of twenty points in the plane determines at least nine distinct distances, and
the hexagon H₂ of nineteen triangular-lattice points has eight, so g(8) = 19.

- Paper: [`paper/eight-distances.pdf`](paper/eight-distances.pdf) (source `paper/eight-distances.tex`).
- It builds on the seven-distance paper and its code in [`../seven-distances`](../seven-distances): the 84
  fourteen-point seven-distance sets come from `../seven-distances/fourteen`, and `partA.py` imports
  `fewdist.py` and `fourteen.py` from there, so keep the two folders side by side.

## Layout

| Paper | Here |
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

