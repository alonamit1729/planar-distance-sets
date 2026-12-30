# Exact check of the (6,7) list

A second, exact computation of the cell (6,7), by a method and code that share nothing with `../solve6.py` beyond the
statement of the problem. It covers 570,369 of the 579,529 patterns: all except the 9,160 with positive-dimensional
solution sets, which ChatGPT's audit of 27 December 2026 settled exactly (see `../README.md`, Checks).

**Status: ready to run, not run yet.** Tested on a sample (below).

## What it proves

For each pattern it finds a certificate and checks it in exact rational arithmetic (`engine/Six67-exact.pdf` has the proofs):

1. every solution with seven distinct non-zero values is a root of one explicit polynomial f in one variable, so there are
   finitely many and the pattern carries no family;
2. every root of f is such a solution;
3. all real roots are counted (Sturm–Tarski), and the sign of one trace decides which are planar point sets;
4. sets that differ by relabelling the points are counted once.

The count comes from these steps alone. Only then is it compared with the published list, one set to one row.
If all patterns pass, the list is complete and free of duplicates on them: 1,651,096 rigid sets, and with the 2,668 of the audited
9,160 patterns, 1,653,764. It also confirms that no other pattern has a family.

It does not use msolve or floating point. It relies on python-flint, on the checker in `engine/`, and for the 9,160 patterns on
the earlier audit, which is also ChatGPT's work.

## Who did what

`engine/` is by ChatGPT (OpenAI), December 2026, unchanged (`engine/SHA256SUMS`). Its own plan covered 504,483 patterns and took
the other 65,886 from its earlier work. `verify_all.py` runs those too:

| group | patterns | sets in the list |
|---|---:|---:|
| 0: dimension undecided by the earlier audit | 446,806 | 1,509,456 |
| 1: known finite, count not checked | 57,677 | 139,556 |
| 2: set aside as empty (five of the points already impossible) | 63,857 | 0 |
| 3: with an identically zero minor | 2,029 | 2,084 |

Before starting, `verify_all.py` compares the pattern list with our own enumeration (`../enum.c`).

## Tests so far (30 December 2026)

* ChatGPT's sample of 1,280 patterns from groups 0 and 1, solved afresh: all 4,145 sets match.
* All of group 3: 2,029 patterns, 2,084 sets, all match. A sample of 240 from group 2: all empty.
* Planted errors on 40 patterns, five kinds (a row dropped, a row duplicated, the 14th digit changed, a certificate cut short, its degree
  lowered): all 200 rejected, and the 40 unaltered ones accepted.

## Run it

On Ubuntu 24.04, about 100 to 300 core-hours:

    git clone https://github.com/alonamit1729/planar-distance-sets.git
    cd planar-distance-sets/seven-distances/six-points/exact
    bash run_aws.sh

It runs in the background and writes `run.log`. Running it again continues an interrupted run. The result is `six67-check.tar`: the
certificates, and `summary.json`, which says `ALL PROVED` if every pattern passed. **The script shuts the machine down** 4 hours after it finishes.
To check saved certificates again: `venv/bin/python verify_all.py release.gz out --replay 1`.
