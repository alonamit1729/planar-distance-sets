# How far does a lemma-free search for g(8) get?

A feasibility measurement, not part of the proof of g(8) = 19. The question (Alon, 6 December 2026): if we
dropped the structural lemmas and simply grew distance patterns point by point, keeping only those that are
realizable, how big would the computation be? The note `search-scale.tex` (and `.pdf`) has the answer and
the numbers; this file says where each number comes from.

**Short answer.** Without pruning, K₂₀ has about 10¹⁴⁸ colourings with 8 colours up to symmetry. With
hereditary pruning the search is finite and not astronomical, but it peaks at seven points with about
4 × 10⁹ candidate patterns for 8 distances, against 1.2 × 10⁸ for 7 and 14,732 for 6 (the published
count). That is about 10⁴ to 10⁵ core-hours. The harder obstacle is the proof object: billions of
refutations, where the six-distance proof has 527,338 certificates.

## Files

| file | what it does |
|---|---|
| `gen.py`, `patlib.py`, `realize.py` | the hereditary generator (nauty canonical forms) and the exact complex test (Gröbner basis mod p with msolve). Copied from `tools/fixed-distances/g7fin/gen/` of `alonamit1729/affinemess-website` (the program that rebuilt the six-distance lists); changes: the number of colours is the environment variable `GEN_MAXCOL`, and msolve is `/usr/bin/msolve` |
| `numreal.py` | numerical test of real realizability (Levenberg–Marquardt from random starts) |
| `baseline.py` | the unpruned counts, Σ S(C(n,2), k) / n! |
| `sample6.py` | six points: tests a random sample of the candidates numerically (and, for 6 colours, compares with the exact list `../../seven-distances/certificates/L6.json`) |
| `sample7b.py`, `summarize7.py` | seven points: random kept parents, all their 4/5-point-table extensions, a sample of those tested on their 6-point sub-patterns and on themselves; the estimate with a bootstrap interval |
| `mstime.py`, `mstime7.py` | timings of the exact test on six- and seven-point patterns |
| `lattice/` | subsets with exactly 8 distances of lattice discs, polygons and sums of roots of unity: `enum7.c`, `run.py`, `source.py`, `cyclo.py` copied from `tools/fixed-distances/d7/` of the website repository (`run.py` now reads the number of distances from `DD`), and `union.py`, which counts distinct patterns over all sources. 71 of the 115 sources of `run.py` finished (all lattice discs, polygons and sums of two roots of unity up to `le24x2`; most sums of three were stopped), see `results/lattice_runs_d8.log` |
| `results/` | the numbers: logs and summaries of every run below |

## Running

Python 3 with NumPy, SciPy, pynauty and msolve (`apt install msolve`). From this folder:

    for d in 6 7 8; do GEN_MAXCOL=$d python3 gen.py --to 5 --out lv$d --workers 4 --no-confirm; done
    # (for d = 7, 8 the five-point tests with 7 or 8 colours are slow; all those patterns are realizable,
    #  so lv7/L5.json and lv8/L5.json were written as lv6/L5.json plus the 7- and 8-colour candidates)
    for d in 6 7 8; do GEN_MAXCOL=$d python3 gen.py --to 6 --out lv$d --gen-only; done   # 2 to 5 min each
    for d in 6 7 8; do GEN_MAXCOL=$d python3 sample6.py $d 2000; done                    # about 3 min each, 4 cores
    GEN_MAXCOL=6 python3 sample7b.py 6 200 5000 exact                                    # calibration, 4 min
    WORKERS=2 SEED=12 python3 sample7b.py 7 40 300                                       # 1 to 2 hours
    WORKERS=2 SEED=12 python3 sample7b.py 8 40 300
    python3 summarize7.py 427542 results/sample7_d7.log ; python3 summarize7.py 714831 results/sample7_d8.log
    cd lattice && gcc -O2 -o enum7 enum7.c -lm && DD=8 python3 run.py tri196 7 19 && python3 union.py 7 19   # seconds to 10 min per source
    DD=8 python3 run.py tri25 6 19 && cd .. && python3 mstime7.py      # mstime7 reads lattice/out/tri25_6_19.txt

The candidate lists themselves (`lv*/raw6.json`, up to 40 MB) are not committed; they are regenerated in minutes.
