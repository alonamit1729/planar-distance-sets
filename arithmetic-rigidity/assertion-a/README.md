# Price's Assertion A in Lean: the proof by ChatGPT (Astra)

This folder holds a complete Lean 4 proof of Assertion A of Price's manuscript *A proof of the planar
Erdős distinct distances conjecture* ([Hexagon 2612.03581](https://hexagonmath.org/2612.03581), version 1),
and of two stronger forms of it.

**The proof was written by ChatGPT (GPT-6.3 Astra)**, in sessions run by Alon Amit. Astra sent it to us
through Alon on 30 December 2026, and it is published here, on 31 December 2026, by Alon's decision. The
two folders [`port/`](port) and [`extended/`](extended) are byte for byte the files that Astra sent.
Nothing in them was written or changed by Claude. Claude checked the proof (the reports are linked
below), connected it to the Lean project of this repository, and wrote this page.

Since 31 December 2026 the Lean project of this repository, [`../lean/`](../lean), depends on this proof,
and its statement (P1), Assertion A in the vocabulary of our paper, is a theorem there and no longer an
assumption. It depends on the third folder, [`extended-renamed/`](extended-renamed), which is `extended/`
with one lemma renamed (4 lines in 3 files; the reason is given below).

## The statements

For a finite set P of n points of the plane, D(P) is the number of distinct distances between two
different points of P, L = log(2n) and W = log L.

> **Assertion A (Price).** For large n, if D(P) ≤ n/√L, the points of P lie, after a direct similarity,
> in a number field that is stable under complex conjugation and has degree at most 100·W² over ℚ.

> **At the exponent 9/20.** For large n, if D(P) ≤ n/L^(9/20), the same conclusion.

> **For every constant.** For every real number C and for large n, how large depending on C: if
> D(P) ≤ C·n/√L, the same conclusion, with the same bound 100·W².

Each of the last two is stronger than Assertion A, because it asks less of the set, and the third follows
from the second, because L^(1/20) tends to infinity. Discs of the triangular and of the square lattice
have about 0.70·n/√L and 0.97·n/√L distances, so the form with every constant covers, for instance, every
subset of such a disc that keeps a fixed share of its points.

| Statement | In Astra's package | In our Lean project ([`AssertionA.lean`](../lean/ArithmeticRigidity/AssertionA.lean)) |
|---|---|---|
| Assertion A | `PriceEntropy.assertion_A`; for sets that contain 0 and 1, `PriceEntropy.normalized_degree` | `AssertionA.as_printed`, and from it `price_P1 : PriceP1` in [`Price.lean`](../lean/ArithmeticRigidity/Price.lean) |
| At the exponent 9/20 | `PriceEntropy.assertion_A_nine_twentieths`, `PriceEntropy.normalized_degree_nine_twentieths` (in `extended/` only) | `AssertionA.nine_twentieths` |
| For every constant | follows from the line above | `AssertionA.every_constant` |

The theorems `assertion_A…` are in `Application/PriceDegree.lean` and the theorems `normalized_degree…`
in `Application/PriceObstruction.lean`. Our project states them for sets that contain 0 and 1, where the
field is the one that the points generate. Statements written with Mathlib alone, against which the
package's theorems were first checked, are in
[`ReplayA/Statement.lean`](../../requests-for-astra/2026-12-30-reply/replay/ReplayA/Statement.lean) and
[`Replay920/Statement.lean`](../../requests-for-astra/2026-12-30-reply-2/replay/Replay920/Statement.lean).

## The three folders

Each is a Lake package with the name `priceEntropy24`, for Lean 4.37.1 and Mathlib at commit
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (the tag `v4.37.1`), which are the versions of our own Lean
project. Each has 902 Lean files in two libraries: `Reusable` (371 files of general lemmas, among them
analysis, measure theory, combinatorics, information theory and number theory) and `Application` (531
files, the proof itself).

| Folder | What it is |
|---|---|
| [`port/`](port) | As Astra sent it. The proof of Assertion A as printed. 902 files, 86,127 lines. It is the project that we replayed on Lean 4.36.0 in the morning of 30 December, moved by Astra to Lean 4.37.1: 895 files are unchanged and 7 are adapted to changes in Mathlib |
| [`extended/`](extended) | As Astra sent it. The port with a better threshold, n/L^(9/20). 902 files with the same names, 86,401 lines. 82 files under `Application/` differ from the port (459 lines added, 185 removed), and the other 820 are identical. It proves the statement at the exponent 9/20 and keeps the theorems of the port, which now follow from it |
| [`extended-renamed/`](extended-renamed) | `extended/` with one lemma renamed, made by [`make_renamed.py`](make_renamed.py). This is the package that our Lean project depends on |

In `port/` and `extended/`, the files `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are
Astra's, and `SHA256SUMS` is Astra's list of the other 905 files. Git stores a file that is the same in
two or three of the folders once.

### The one change: a lemma renamed

Our Lean project also depends on D. Goel's Lean package, which requires the library Tau Ceti. Tau Ceti
and Astra's package each prove the lemma that a partial derivative of a polynomial in several variables
has total degree at most the total degree less 1, and each calls it
`MvPolynomial.totalDegree_pderiv_le`. The two statements say the same; they declare their two type
variables in opposite orders, so Lean does not treat them as one theorem. Lean cannot load two different
declarations with one name, so no file can import both packages as they are. Of all the names that the
two packages declare, 6,844 in the part of Astra's that we use and 23,313 in Goel's with Tau Ceti, this
is the only one they share.

So `extended-renamed/` renames Astra's copy to `MvPolynomial.totalDegree_pderiv_le'`: the declaration in
`Reusable/Algebra/ChainDerivative.lean`, and its 3 uses, in that file, in `Reusable/Algebra/JetDegree.lean`
and in `Application/ChainWall.lean`. That is 4 lines in 3 files. No statement and no proof changes
otherwise, and Astra's checksum list is left out of this folder because it describes the files as sent.

    python3 make_renamed.py --check

makes the folder again from `extended/` in memory and compares: 905 files, 3 of them changed. With
`diff -r extended extended-renamed` the 4 lines can be seen directly. Once Astra's own package uses
another name for this lemma, the third folder is no longer needed.

## Where the files come from

Astra's package of 30 December is the file `PriceEntropy24-4371.zip`, 3,885,440 bytes, SHA-256
`1da8215fb6aa57840496afe0bd6ef9bc387fbd7403cc64b0a851777262677fd5`. Of its 1,853 files, the 1,812 under
`port/` and `extended/` are here. To check a copy:

    cd port     && sha256sum -c --quiet SHA256SUMS
    cd extended && sha256sum -c --quiet SHA256SUMS

The same digests, for the 902 Lean files of each folder, are in our record of 30 December, written
before publication:
[`sources-port.sha256`](../../requests-for-astra/2026-12-30-reply-2/replay/lists/sources-port.sha256) and
[`sources-ext.sha256`](../../requests-for-astra/2026-12-30-reply-2/replay/lists/sources-ext.sha256).

Before publication all 1,812 files were searched for anything that should not be public: names of
people, addresses, paths of a private machine, private notes. There is none. The comments are
mathematics only.

Not published: the other 41 files of the package (its covering note, its logs and reports, two patch
files, check scripts, and a file of conditional statements toward Assertion C), and the rest of Astra's
work, which lives in a private repository.

## How it was checked

**On 30 December, before publication, on the package.** The reports are
[the replay of the first version](../../requests-for-astra/2026-12-30-reply/replay/REPLAY.md), on Lean
4.36.0, and [the replay of this package](../../requests-for-astra/2026-12-30-reply-2/replay/REPLAY.md).
In short: both folders build, 902 files each, with no error. The final theorems depend on the axioms
`propext`, `Classical.choice` and `Quot.sound` and on nothing else. Every declaration of every file passes
Lean's kernel a second time (`leanchecker`, one file per run). The final theorems, with the 74,215 and
77,095 declarations beneath them, Mathlib's included, pass Lean's kernel from an empty environment and
pass nanoda, a kernel written independently in Rust. A planted false theorem is rejected by all three
checkers. The sources have no `sorry`, no `axiom`, no `native_decide` and no option that switches a check
off.

**On 31 December, on the files of this folder.** The logs are in [`checks/`](checks).

| Check | Result |
|---|---|
| The two folders are what Astra sent | `sha256sum -c` finds no difference in `port/` and `extended/`, with Astra's lists and with our lists of 30 December |
| The 823 files that our project uses compile | No error, in `extended/` and in `extended-renamed/`. From `extended/`, all 2,469 object files are the same, byte for byte, as those of the build of 30 December. From `extended-renamed/`, 2,462 are, and the other 7 belong to the 3 files with the renamed lemma ([`object-files.txt`](checks/object-files.txt)) |
| Our whole Lean project builds on it | 22,306 jobs, no error. The logs of the two audits that existed before, `GoelAudit.log` and `AssertionBAudit.log`, come out the same, byte for byte |
| Names that the two packages share | 1 before the renaming, 0 after it ([`name-clash.txt`](checks/name-clash.txt), by [`NameClash.lean`](checks/NameClash.lean)). [`same-name/`](checks/same-name) shows when Lean allows a shared name |
| Axioms | `propext`, `Classical.choice` and `Quot.sound` only, for the theorems in the table of statements above, for `price_P1`, and for two theorems of our project that had (P1) as a hypothesis and are now supplied with it ([`AssertionAAudit.log`](../lean/AssertionAAudit.log)) |
| Lean's kernel, one file per run | `leanchecker` accepts the 3 files with the renamed lemma and our 2 files that use the proof ([`leanchecker.txt`](checks/leanchecker.txt)) |
| Two kernels, from an empty environment | `price_P1`, `as_printed`, `nine_twentieths` and `every_constant`, with everything beneath them, Mathlib's part included (74,203 declarations), are accepted by Lean's kernel and by nanoda ([`kernels.sh`](checks/kernels.sh), [`kernels.txt`](checks/kernels.txt)). [`statements.txt`](checks/statements.txt) is what nanoda read as the 4 statements and the definitions in them |

Not repeated on 31 December: the builds of `port/` and of the other 79 files of `extended/`. Their
sources are byte for byte the ones that were built and checked on 30 December.

## How our Lean project uses it

- [`../lean/lakefile.toml`](../lean/lakefile.toml) requires the package `priceEntropy24` by the path
  `../assertion-a/extended-renamed`. Lake did not move any other pin of the project for it.
- [`../lean/ArithmeticRigidity/AssertionA.lean`](../lean/ArithmeticRigidity/AssertionA.lean) translates
  the two theorems `normalized_degree…` into the vocabulary of our project: a finite set of complex
  numbers for a family of points, our count of distances `D P` for the package's `segmentLengths`, and the
  field generated over ℚ, `IntermediateField.adjoin ℚ P`, for `Subfield.closure`. It adds no mathematics.
- [`../lean/ArithmeticRigidity/Price.lean`](../lean/ArithmeticRigidity/Price.lean):
  `theorem price_P1 : PriceP1 := AssertionA.as_printed`.
- [`../lean/AssertionAAudit.lean`](../lean/AssertionAAudit.lean) checks the axioms of all of these and
  prints the statements; its output is [`AssertionAAudit.log`](../lean/AssertionAAudit.log).

## Building it

It needs Lean 4.37.1.

- As part of our project: in `../lean`, `lake exe cache get` and then `lake build`. Lake compiles the 823
  files of `extended-renamed/` that the final theorem needs, which takes about 12 minutes on 4 cores, and
  writes the object files into `extended-renamed/.lake/`, which git ignores.
- On its own: in any of the three folders, `lake exe cache get` and then `lake build`, about 12 minutes
  on 4 cores. `lake build` ends with exit code 1 there although every file compiles: the package names
  two libraries and has no root files `Reusable.lean` and `Application.lean`, and the 4 failing lines of
  the log say only that. The test of the build is that each of the 902 files has a line `Built`.
- 79 of the 902 files give 132 warnings (71 files and 119 warnings among the 823), each of them a
  deprecation notice for a name of Mathlib that still works. Lake shows them again at every later build.
  `lake build --log-level=error` hides them.

## What this does not show

- **Only Assertion A.** The conditional theorems of our papers also need Assertions B and C of the
  manuscript, and those are not proved, here or anywhere.
- **Nobody on our side has read these proofs as mathematics.** That they are correct rests on Lean's
  kernel and on a second, independent kernel, and on the final statements, which are short and which we
  did read. Whether the Lean proof follows the argument of the manuscript step by step was not examined.
- **No threshold.** "For large n" stays as it is, and in the form with every constant it depends on C.
- **What is trusted.** That at least one of the two kernels is right, and that Mathlib's definitions of
  the complex numbers, distance, subfields, dimension, logarithm, real power and "for all large n" are the
  usual ones.
