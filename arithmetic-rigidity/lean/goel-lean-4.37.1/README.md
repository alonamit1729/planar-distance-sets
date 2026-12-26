# Dave Goel's Lean development at Lean 4.37.1

> **Adopted.** Dave Goel put this patch into his repository on 25 December 2026, commit
> [`2c968b4`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/commit/2c968b4cda0b42ab68978cc5e1605f540eda6145).
> Use [his repository](https://github.com/david44hello/paper_few-distinct-distances-rich-lines) directly;
> there is no need to apply the patch. This page stays as a record.

A patch that moves the Lean code of D. Goel, "Planar Sets with Few Distinct Distances Have Number-Field
Structure, Rich Lines and Sharp Line Covers", from Lean and Mathlib 4.35.0 to 4.37.1. The code is his:
[paper_few-distinct-distances-rich-lines](https://github.com/david44hello/paper_few-distinct-distances-rich-lines),
folder `lean/`, Copyright (C) Dave Goel 2026, Apache License 2.0. The patch is offered under the same license.

It applies to his commit
[`d4bb694`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/commit/d4bb694989d8a100461645af646d59c487d7f703)
(23 December 2026). In a checkout of that repository:

```sh
curl -LO https://raw.githubusercontent.com/alonamit1729/planar-distance-sets/main/arithmetic-rigidity/lean/goel-lean-4.37.1/lean-4.37.1.patch
git apply lean-4.37.1.patch
bash lean/scripts/check.sh
```

## What changes

- **Proofs: 8 lines in 3 files**, `Thm56Main.lean` (5), `Thm56Step4.lean` (2) and `Thm56Setup.lean` (1), all in
  `lean/PlanarDistinctDistances/Proofs/`: renamed Mathlib lemmas (`finset_sum_apply` to `finsetSum_apply`, and
  `finset_sum_coeff`), the argument order of `Ideal.comap_isPrime`, the case name of `Nat.strong_induction_on`, and
  the direction of one disequality. No statement or definition changes.
- **Versions: 3 files.** `lean-toolchain` (4.37.1), `lakefile.toml` (Mathlib v4.37.1; Tau Ceti at
  `8da081f38942c3b2b4930ac863f772106d6ef9d8`, its tag v4.37.0) and `lake-manifest.json` (written by `lake update`).

Not changed: the places in the documentation, `NOTICE` and the root `SHA256SUMS` that name version 4.35.0,
the old Tau Ceti commit, or the old hashes of these files.

## What was checked

His own `lean/scripts/check.sh` passes at Lean 4.37.1: the frozen statement files have their published hashes,
everything builds, and the 34 audited theorems use only `propext`, `Classical.choice` and `Quot.sound`, as in his
`AUDIT.md`. The output is in [`check.log`](check.log), without the linter and deprecation warnings. The separate
NanoDa check described in his `WHAT_TO_READ.md` was not repeated.

The eight proof lines were written by ChatGPT, the version files by Claude, who also ran the check.
