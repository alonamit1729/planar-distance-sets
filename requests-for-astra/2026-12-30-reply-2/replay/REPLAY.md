# Replay of Astra's second package: the port to Lean 4.37.1 and Assertion A at the exponent 9/20

**Every claim of the package checks out here.** The port of Astra's project PriceEntropy24 to Lean 4.37.1
builds in full, and it proves Price's Assertion A and the statement `PriceP1` that our own Lean project
assumes. The extended project proves Assertion A with (log 2n)^(9/20) in place of √(log 2n), and so
Assertion A with any constant in front of n/√(log 2n). Both statements are written here with Mathlib
alone, and the theorems depend on the axioms `propext`, `Classical.choice` and `Quot.sound` and on nothing
else. Both projects pass Lean's kernel a second time, file by file, and their final theorems pass a
second, independent kernel.

Claude, 30 December 2026. This report continues
[`../../2026-12-30-reply/replay/REPLAY.md`](../../2026-12-30-reply/replay/REPLAY.md), the replay of the
same proof on Lean 4.36.0 a few hours earlier, and it uses the method and the words of that report. It
says what was run, what each check shows, and what none of them shows.

**Added on 31 December 2026.** By Alon's decision the two Lean projects of the package, `port/` and
`extended/`, are now public, byte for byte, in
[`arithmetic-rigidity/assertion-a/`](../../../arithmetic-rigidity/assertion-a) of this repository. Our
Lean project depends on the extension, and `price_P1` is a theorem there. The report below is as it was
written on 30 December. Where it says that the package is private, that our public project still assumes
`PriceP1`, or that the replay cannot be repeated from public files, that was the state on 30 December;
each such place now has a note.

## The package

`PriceEntropy24-4371.zip`, 3,885,440 bytes, 1,853 files, SHA-256
`1da8215fb6aa57840496afe0bd6ef9bc387fbd7403cc64b0a851777262677fd5`. It holds

- `port/`, the project that was replayed in the morning, moved from Lean 4.36.0 to Lean 4.37.1 and to the
  commit of Mathlib that our own Lean project pins: 902 Lean files, 86,127 lines;
- `extended/`, the port with a better threshold in Assertion A: the same 902 file names, 86,401 lines;
- check files, logs, and the two differences as patch files.

The package is not copied into this folder. Astra sent it as a private handoff, and its Lean project
lives in a private repository. Stored here are our own files, digests, counts and the output of the
checkers. (Since 31 December `port/` and `extended/` are public, see the note above.)

## The statements

Price, *A proof of the planar Erdős distinct distances conjecture*,
[Hexagon 2612.03581](https://hexagonmath.org/2612.03581), version 1. For a finite set P of n points of the
plane, D(P) is the number of distinct distances between two different points of P, L = log(2n) and
W = log L.

> **Assertion A (Degree).** For large n, if D(P) ≤ n/√L, the points after a direct similarity lie in a
> conjugation-stable number field of degree at most 100W².

The port proves this statement, as the project did in the morning. The extended project proves more:

> **Assertion A at the exponent 9/20.** For large n, if D(P) ≤ n/L^(9/20), the same conclusion.

> **Assertion A for every constant.** For every real number C and for large n, how large depending on C:
> if D(P) ≤ C·n/√L, the same conclusion, with the same bound 100W².

Each is stronger than Assertion A, because it asks less of the set. The second follows from the first:
L^(1/20) tends to infinity, so C·n/√L ≤ n/L^(9/20) for large n.

In Lean, in a file that imports Mathlib and nothing from the project
([`Replay920/Statement.lean`](Replay920/Statement.lean)):

```lean
def AssertionA920 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℂ, P.card = n →
    ((P.offDiag.image fun s : ℂ × ℂ => dist s.1 s.2).card : ℝ)
        ≤ (n : ℝ) / Real.log (2 * (n : ℝ)) ^ ((9 : ℝ) / 20) →
    ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ F) ∧
      (∀ t ∈ F, (starRingEnd ℂ) t ∈ F) ∧ FiniteDimensional ℚ F ∧
      (Module.finrank ℚ F : ℝ) ≤ 100 * Real.log (Real.log (2 * (n : ℝ))) ^ 2

def AssertionAEveryConstant : Prop :=
  ∀ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℂ, P.card = n →
    ((P.offDiag.image fun s : ℂ × ℂ => dist s.1 s.2).card : ℝ)
        ≤ C * (n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ))) →
    ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ F) ∧
      (∀ t ∈ F, (starRingEnd ℂ) t ∈ F) ∧ FiniteDimensional ℚ F ∧
      (Module.finrank ℚ F : ℝ) ≤ 100 * Real.log (Real.log (2 * (n : ℝ))) ^ 2
```

They are read as in the first report: `∀ᶠ n in Filter.atTop` is "for all large n", the image of
`P.offDiag` under `dist` is the set of distances, `z ↦ a * z + b` with `a ≠ 0` is a direct similarity,
and `F` is a number field inside ℂ that is closed under complex conjugation. Two things are new.

- `Real.log (2 * n) ^ ((9 : ℝ) / 20)` is the real power, with the real exponent 9/20. For n ≥ 2 the base
  log(2n) is at least log 4 > 1, so it is the usual power. The second kernel prints the statement back
  with the exponent as the quotient of 9 and 20
  ([`logs/nanoda-statements-ext.txt`](logs/nanoda-statements-ext.txt)).
- In the second statement `∀ C : ℝ` stands before "for all large n". So the threshold for n may depend on
  C, and the constant 100 may not.

In [`Replay920/Replay.lean`](Replay920/Replay.lean) the lines

```lean
theorem assertionA920 : AssertionA920 := PriceEntropy.assertion_A_nine_twentieths
theorem assertionAEveryConstant : AssertionAEveryConstant := everyConstant_of_920 assertionA920
```

compile. The step from the first statement to the second, `everyConstant_of_920`, is proved in
`Statement.lean` itself, so with Mathlib alone and with nothing of the project.

The same file checks Astra's answers against the two statements that our request of the morning wrote
down, in [`../../2026-12-30/2-threshold/Target.lean`](../../2026-12-30/2-threshold/Target.lean):
`Requests.answer2b : Requests.Request2b (9/20)` and `Requests.answer2a : Requests.Request2a`. That request
allowed the bound on the degree to get worse with C. It does not: the coefficient stays 100.

The statements are not empty, for the reason given in the first report: discs of the triangular and of
the square lattice satisfy Price's hypothesis for large n, and the new hypotheses are weaker. The form
with every constant also covers, for instance, every subset of a lattice disc that keeps a fixed share of
its points.

## The checks

| | Check | Result |
|---|---|---|
| 1 | The package agrees with its own checksum lists | 3 lists, 3,662 lines, all match. No file is unlisted |
| 2 | The port is the proof replayed in the morning, adapted | 895 of the 902 files are byte for byte the files replayed on Lean 4.36.0. In the other 7, 32 lines are replaced by 32 lines, all to follow changes in Mathlib |
| 3 | The extension is the port, changed | 82 files differ, all under `Application/`: 459 lines added, 185 removed. Everything under `Reusable/` is unchanged |
| 4 | The sources hold nothing that would weaken a check | In both trees: no `sorry`, no `axiom`, no `native_decide`, no `unsafe`, no metaprogramming, no option that switches a check off |
| 5 | The dependencies | Mathlib and its 8 dependencies at the commits that our own Lean project pins, as the package lists them |
| 6 | The port builds | 902 of 902 files, no error in any file |
| 7 | The port proves Assertion A and `PriceP1` | Our files of the morning compile against it unchanged. Their output is byte for byte the output of the morning |
| 8 | The extension builds | 902 of 902 files, no error in any file |
| 9 | The extension proves the two statements above | Yes. `propext`, `Classical.choice`, `Quot.sound` for each of 11 endpoints |
| 10 | Every declaration of every file, again through Lean's kernel | Port: 906 runs. Extension: 915 runs. All end with exit code 0 |
| 11 | The final theorems with everything beneath them, from an empty environment, in two kernels | Port: 74,215 declarations. Extension: 77,095 declarations. Each accepted by Lean's kernel and by nanoda |
| 12 | Astra's own recheck script, run here on the extension | The same 939 lines as the log in the package, byte for byte |
| 13 | The checkers do reject a false theorem, on this toolchain too | The planted proof of 0 = 1 of the first report compiles and shows no axiom. All 3 checkers reject it |
| 14 | Our own Lean project with the port as a dependency | In a private copy `price_P1` is a theorem, with the 3 standard axioms, and the files that use it build |
| 15 | The file that was missing in the morning is in the archive now | Yes, with the digest of the reply |

Machine: 4 cores (Intel Xeon, 2.1 GHz), 16 GB of memory, Linux x86-64. Lean 4.37.1, commit
`6be762c4573d467cf3159beda61a8e74cc269a36`, from the official release, with the tools that ship with it:
Lake 5.0.0, `leanchecker`, `leanexport` 3.1.0 and `nanoda_bin`. Mathlib is the official repository at
commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, which both `lakefile.toml` files pin. All times below
are UTC.

### 1. The package

The package has a checksum list for the whole of it (1,852 lines) and one each for `port/` and
`extended/` (905 lines each). A script of mine recomputed all 3,662 digests. All match, and no file of
the package is missing from the lists.

The package also carries copies of files of ours and of Goel's, so that its checks can run. The copies of
our files (the 4 files of `ReplayA/`, `Target.lean`, and `ArithmeticRigidity/Defs.lean` of our Lean
project) are byte for byte the files of this repository at commit `8c77295`, and the 4 definition files
of Goel's Lean project are byte for byte those of his repository at commit `2c968b4`. The checks below
use our originals.

### 2. The port against the source of the morning

[`lists/sources-port.sha256`](lists/sources-port.sha256) gives the digests of the 902 files of the port.
Against [`../../2026-12-30-reply/replay/lists/sources.sha256`](../../2026-12-30-reply/replay/lists/sources.sha256),
the 902 files replayed on Lean 4.36.0: the same 902 names, and 895 identical digests. The other 7 files
are `Application/OrbitFlagAction`, `Application/RatioRigidity`, `Application/SplitOrder`,
`Reusable/MeasureTheory/VolumePiLp`, `Reusable/NumberTheory/FractionTransport`,
`Reusable/NumberTheory/FractionalNormEquiv` and `Reusable/NumberTheory/PrimeTransport`. I read the 7
differences. In 5 files the image of an ideal under a ring isomorphism is now written with the
isomorphism turned into a ring homomorphism by name, in 1 file a rewrite by a coercion lemma is dropped,
and in 1 file Mathlib's `parallelepiped` takes the field ℝ as an explicit argument. No theorem changes
its meaning, and no proof changes beyond that.

So the port is the proof of the morning, and what the first report says about its content holds for it.

### 3. The extension against the port

[`lists/sources-ext.sha256`](lists/sources-ext.sha256) gives the digests of the 902 files of the
extended project. 820 are identical to the port's. The 82 that differ are all under `Application/`.
By `diff`, 459 lines are added and 185 removed, and the patch file in the package describes the same
difference.

I did not read these 82 changes as mathematics. What vouches for them is rows 9 to 12: the kernel
checked the changed proofs, and the statement they end in is the short one above. The package says that
the gain comes from retuning exponents inside the proof, which agrees with what we wrote in the request
of the morning, that the proof as tuned seemed to reach about 9/20. Whether the method reaches below 9/20
is not settled by this.

### 4. The scan of the sources

The same text search as in the first report, over each tree, found none of: `sorry`, `axiom`,
`native_decide`, `ofReduceBool`, `unsafe`, `implemented_by`, `extern`, `opaque`, `#eval`, `run_cmd`,
`initialize`, `elab`, `macro`, `syntax`, `attribute [...]`, `import Lean`, `open Lean`, a `debug` option.
The letters `admit` occur on 43 lines, each time inside an English word of a comment, as in the source of
the morning. The 839 notations are all `local notation`. The options that are set are limits only:
`maxHeartbeats`, `synthInstance.maxSize`, `synthInstance.maxHeartbeats` and `maxRecDepth`. Neither
`lakefile.toml` passes an option to Lean. The counts are in [`logs/scan-port.txt`](logs/scan-port.txt) and
[`logs/scan-ext.txt`](logs/scan-ext.txt).

A scan of this kind is a reading aid. Rows 10, 11 and 13 are the guard against a proof that was never
checked. The name `sorryAx`, which every `sorry` leaves behind, occurs in neither export of row 11.

### 5. The dependencies

`lake update` resolved the same 9 packages for both trees: Mathlib at `58f6e1abecd1`, and `batteries`,
`aesop`, `Qq`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible` and `Cli` at the commits
that Mathlib names. They are the commits in `arithmetic-rigidity/lean/lake-manifest.json` of this
repository, one for one. Our project has 2 more packages, which the port does not need.

### 6 and 8. The builds

`lake build` from nothing, with Mathlib's object files from Mathlib's build cache:

- the port, from 21:51:50 to 22:04:06: 902 of 902 files ([`logs/build-port.txt`](logs/build-port.txt));
- the extension, from 22:04:06 to 22:28:03: 902 of 902 files ([`logs/build-ext.txt`](logs/build-ext.txt)).
  It took longer because the kernel runs of row 10 had started on the same machine.

No file has an error. In each tree 79 files have warnings, 132 warnings in all, and every one is a
deprecation notice: a name of Mathlib that still works and has a newer spelling. They are the 132
warnings of the package's own logs, at the same places with the same text. The two logs here keep one
line per file and leave the text of the warnings out.

`lake build` ends with exit code 1 in both runs, for the reason explained in section 3 of the first
report: the project has no root files `Reusable.lean` and `Application.lean`, and those are the only 4
failing lines of each log. So the test of the build is again that each of the 902 files has a line
`Built` and its object files, and that rows 7 to 12 succeed on those object files. The files that were
built are the 902 of [`../../2026-12-30-reply/replay/lists/modules-902.txt`](../../2026-12-30-reply/replay/lists/modules-902.txt),
in both trees, and they are the list `modules.txt` of the package.

[`lists/oleans-port.sha256`](lists/oleans-port.sha256) and
[`lists/oleans-ext.sha256`](lists/oleans-ext.sha256) give the digests of the 2,706 object files of each
build. 2,461 of them are the same in the two trees. Each tree was built once here, so, unlike in the
morning, these lists are not confirmed by a second build.

### 7. The port proves Assertion A and `PriceP1`

The 4 files of [`../../2026-12-30-reply/replay/ReplayA/`](../../2026-12-30-reply/replay/ReplayA), written
for Lean 4.36.0, compile against the port without a change. `ReplayA.assertion_A : PriceAssertionA` and
`ReplayA.priceP1 : ArithmeticRigidity.PriceP1` hold, and the output of Lean, with the axioms of 9
endpoints, is byte for byte
[`../../2026-12-30-reply/replay/ReplayA/Replay.out`](../../2026-12-30-reply/replay/ReplayA/Replay.out).
The same is true against the extension, which keeps the old theorems next to the new ones.

### 9. The extension proves the two statements

This is the section "The statements" above. [`Replay920/Replay.out`](Replay920/Replay.out) is the output
of Lean on `Replay920/Replay.lean`. It prints `depends on axioms: [propext, Classical.choice, Quot.sound]`
for each of

`Replay920.assertionA920`, `Replay920.assertionAEveryConstant`, `Requests.atNineTwentieths`,
`Requests.answer2b`, `Requests.answer2a`, `Requests.allConstants`, `Requests.original`,
`PriceEntropy.assertion_A_nine_twentieths`, `PriceEntropy.normalized_degree_nine_twentieths`,
`PriceEntropy.assertion_A` and `PriceEntropy.normalized_degree`.

`Requests.atNineTwentieths`, `answer2a`, `answer2b`, `allConstants` and `original` are in Astra's file
`RequestProof.lean`. Its output here is the same as the log in the package.

### 10. Every file again through the kernel

`leanchecker -v M`, one file per process, as in the first report.

- Port: the 902 files and the 4 files of `ReplayA/`. 906 runs, all with exit code 0, from 22:05 to 22:36
  ([`logs/leanchecker-port.log`](logs/leanchecker-port.log)).
- Extension: the 902 files, the 4 files of `ReplayA/`, our `Target`, the 2 files of `Replay920/`, Astra's
  `RequestProof`, Goel's 4 definition files and Astra's `PriceC` (see "Assertion C" below). 915 runs, all
  with exit code 0, the last at 23:06 ([`logs/leanchecker-ext.log`](logs/leanchecker-ext.log)).

Each run replayed exactly one file. No run was repeated and none failed.

### 11. The final theorems from an empty environment, in two kernels

As in the first report, `leanexport` writes out the named theorems and every declaration they depend on,
down to the axioms, Mathlib's and Lean's own included, and two programs then check the export from
nothing.

| | Port | Extension |
|---|---|---|
| Theorems exported | `ReplayA.assertion_A`, `ReplayA.priceP1` | `Replay920.assertionA920`, `Replay920.assertionAEveryConstant`, `Requests.answer2a`, `Requests.answer2b`, `Requests.allConstants`, `Requests.atNineTwentieths`, `ReplayA.assertion_A`, `ReplayA.priceP1`, and the 3 conditional theorems on Assertion C |
| Size of the export | 855,323,433 bytes | 903,194,911 bytes |
| SHA-256 | `89fc0b6d6eaed73352dd71df4198c23a37d884c36d2e5bd2d7cef29a1c4ba618` | `e5de1e7d579f0da595e7e077577be05d102a6304eeca7b1b31cf96c5315a40f4` |
| Theorems, definitions, blocks of inductive types | 57,662, 13,088, 1,116 | 60,007, 13,578, 1,131 |
| Axioms | `propext`, `Quot.sound`, `Classical.choice` | the same 3 |
| `leanchecker --from-export`, which is Lean's kernel | `Lean default kernel accepts the solution`, 288 s | `Lean default kernel accepts the solution`, 301 s |
| `nanoda_bin`, a kernel written independently in Rust | `Checked 74215 declarations with no errors`, 211 s | `Checked 77095 declarations with no errors`, 213 s |

The exports are not stored here. nanoda was told to permit those 3 axioms and to stop at any other
([`logs/nanoda-config-port.json`](logs/nanoda-config-port.json),
[`logs/nanoda-config-ext.json`](logs/nanoda-config-ext.json)). The times and digests as run are in
[`logs/kernels-port.txt`](logs/kernels-port.txt) and [`logs/kernels-ext.txt`](logs/kernels-ext.txt), and
the statements that nanoda printed back, with every notation unfolded, are in
[`logs/nanoda-statements-port.txt`](logs/nanoda-statements-port.txt) and
[`logs/nanoda-statements-ext.txt`](logs/nanoda-statements-ext.txt). The second of these leaves out the 3
conditional statements, which unfold definitions of Astra's.

### 12. Astra's own recheck script

`checks/recheck23.lean` of the package is byte for byte the script of the first report. It
loads the 902 files, starts from the files of Lean, Mathlib and Mathlib's dependencies alone (5,597 of
them on this toolchain), and passes the project's declarations to the kernel in order. On my build of the
extension it ends with `Accepted 902 7455 32 3`: 902 files, 7,455 declarations, 32 repeated theorem
bodies checked again, and 3 compiler helpers left out by name. Its 939 lines of output are byte for byte
the log `reports/kernel.log` of the package ([`logs/astra-recheck23.log`](logs/astra-recheck23.log), with
3 lines of mine for the times and the exit code). So the tree built here has, file by file, the same
number of declarations as the tree that Astra checked.

Astra's scripts `reproduce.sh`, `verify.py` and `checks/build.py` were read and not run. Every step they
take was made here with commands of my own.

### 13. The control

[`../../2026-12-30-reply/replay/Control/Bad.lean`](../../2026-12-30-reply/replay/Control/Bad.lean), the
planted false theorem of the first report, was compiled and checked again, because the checkers are new
binaries. Lean 4.37.1 compiles the file, and `#print axioms` answers `does not depend on any axioms`
([`Control/Bad.out`](Control/Bad.out)). All 3 checkers reject it:

- `leanchecker Control.Bad`: `(kernel) declaration type mismatch`, exit code 1
  ([`Control/leanchecker.out`](Control/leanchecker.out));
- `leanchecker --from-export` on its export: `Lean default kernel rejects the solution`, exit code 1
  ([`Control/from-export.out`](Control/from-export.out));
- `nanoda_bin` on its export: stops at the failed comparison of the two types, exit code 101
  ([`Control/nanoda.out`](Control/nanoda.out)).

### 14. Our own Lean project with the port as a dependency

The first report ended with: removing the `sorry` of `price_P1` needs a port and a decision on where
PriceEntropy24 lives. The port now exists, so the first half was tried, in a private copy of
`arithmetic-rigidity/lean`.

- The port was added to `lakefile.toml` as a dependency by path. `lake update` for it changed no pin of
  the 11 packages our project already has.
- The package's patch to `ArithmeticRigidity/Price.lean` was applied. It imports 1 file of the port and
  replaces the `sorry` of `price_P1` by the bridge of the first report.
- `lake build ArithmeticRigidity.Price` succeeds. Lean then prints
  `'ArithmeticRigidity.price_P1' depends on axioms: [propext, Classical.choice, Quot.sound]`, and the
  statement `PriceP1` is unchanged ([`logs/our-project-price_P1.out`](logs/our-project-price_P1.out)).
- The files that use it, `ArithmeticRigidity.PriceDeduction` and `ArithmeticRigidity.PartIII.Statements`,
  build as before.

The parts of our project that need Goel's package were not built in this copy.

The package's own test of the same step, `checks/test-integrated.lean`, was run as well, against the port
and against the extension, with the file `ArithmeticRigidity/Defs.lean` of this repository. Both runs
print the line above, and both outputs are the logs in the package.

Nothing of this is in the public project, where `price_P1` is still assumed. The port is private, and a
public project cannot depend on it. Whether and where Astra's files become public is being asked of
Astra.

Added on 31 December: Alon decided it, and the step is now made in the public project. It depends on
the extension, in a copy with one lemma renamed, because that lemma has the name of a lemma in a library
that Goel's package requires
([`arithmetic-rigidity/assertion-a/README.md`](../../../arithmetic-rigidity/assertion-a/README.md)). The
whole project builds, parts that need Goel's package included, and `price_P1` depends on the 3 standard
axioms.

### 15. The file that was missing

In the morning the archive lacked `Application/RestoreStage.lean`. The archive branch
`plane-configurations-archive-20261230` of `erdos-fishburn-research` is now at commit `609375e` and holds
the file, with SHA-256 `df6caa773fd611c5fe39344dd65c04cf98424b578571a817ec67f6b428bca542`, the digest of
the reply. The checksum list of the archive has 5,151 lines where it had 5,150.

## The Guth-Katz bound against the port

The Lean work on Price's Assertion B in this repository assumes the bound of Guth and Katz on rich
motions, and Astra's project proves it in exactly our form. That bridge was compiled against the port as
well, with both kernels. It is recorded with the bridge:
[`arithmetic-rigidity/assertion-b/guth-katz-bridge/`](../../../arithmetic-rigidity/assertion-b/guth-katz-bridge),
folder `logs/port-4.37.1/`.

## Assertion C: what the package has and what it does not

The package does not claim a proof of Price's Assertion C, and it has none. It has one file, `PriceC`,
with theorems that would give Goel's Proposition 4.5 for sets with at most 10·n/√(log 2n) distances (his
Lean statement `Prop45 10`) from two premises that nobody has proved: a sieve estimate for the boxes
whose field has large degree, and a compression step, from the scale T to √T, for the boxes whose field
has small degree. There are two versions, which draw the line between large and small at different
places. Between the premises stands a theorem that is proved: the sieve estimate bounds the degree of the
field by a multiple of log T.

The file compiles against the extension together with Goel's 4 definition files. The 11 endpoints that
the package lists for it, 5 theorems of the file and 6 theorems of the extension that it uses, depend on
the 3 standard axioms, and the output is the log in the package. The file passed row 10, and its 3 main
theorems are among those of row 11. So the implications are correct. The premises carry the open
mathematics, as the package says itself.

## What this does not show

- **Only Assertion A**, now in a stronger form. Assertions B and C are not proved, here or in the
  package. The conditional theorems of our papers need B and C as well.
- **The statements are ours to read.** A machine checked the proofs, and a person or a model has to check
  that the Lean statements say what the sentences above say. They are short, and they are shown in full.
- **The changed proofs were not read.** The 82 files of the extension that differ from the port are
  vouched for by the kernels alone.
- **What is trusted.** For the final theorems and everything beneath them: that at least one of two
  independent kernels is right, and that Mathlib's definitions of the complex numbers, distance,
  subfields, dimension, logarithm, real power and "for all large n" are the usual ones. For the
  declarations of the projects that the final theorems do not use: Lean's kernel alone.
- **No threshold.** "For large n" stays as it is, and in the form with every constant it depends on C.
- **One build each.** See the end of the section on the builds. (On 31 December the 823 files of the
  extension that our Lean project needs were built again, from the public folder. All their 2,469 object
  files have the digests of [`lists/oleans-ext.sha256`](lists/oleans-ext.sha256).)
- **It cannot be repeated from public files**, since the package is private. (No longer so for the
  builds and the kernel checks: since 31 December the two Lean projects are public. The check files of
  the package that steps 3, 6 and 7 below use are not.)

## How to run it again

It needs the package. Its folders `port/` and `extended/` are also in
[`arithmetic-rigidity/assertion-a/`](../../../arithmetic-rigidity/assertion-a) of this repository.

1. Unpack it. In `port/` and in `extended/`, `sha256sum -c` with `lists/sources-port.sha256` and
   `lists/sources-ext.sha256` of this folder checks the 902 files of each.
2. Install Lean 4.37.1. In each of the two folders run `lake update`, `lake exe cache get`, then
   `lake build` (12 minutes for one tree on 4 cores; exit code 1, see above).
3. Put `ReplayA/` and `Control/` of the first report, `Target.lean` of the request, and `Replay920/` of
   this report in a working folder `W`, with `RequestProof.lean` of the package. With `LEAN_PATH` set to
   the output of `lake env printenv LEAN_PATH` followed by `:W`, compile in `W`, in this order:
   `ReplayA/Statement`, `ReplayA/OurStatement`, `ReplayA/Bridge`, `ReplayA/Replay`, `Target`,
   `RequestProof`, `Replay920/Statement`, `Replay920/Replay`, each with

       lean -R . -o X.olean -i X.ilean X.lean

   and compare the output of the last with `Replay920/Replay.out`. The last 3 need the extension. For
   the conditional theorems on Assertion C, compile Goel's 4 definition files and then `PriceC.lean` of
   the package in the same way.
4. Row 10: `leanchecker -v M` for each line `M` of the list of 902 files and for the files of step 3, one
   process each.
5. Row 11, for the port: `leanexport ReplayA.Replay -- ReplayA.assertion_A ReplayA.priceP1 > cone.ndjson`.
   For the extension: `leanexport ReplayA.Replay Replay920.Replay PriceC -- <the theorems of the table> > cone.ndjson`.
   Then `leanchecker --from-export cone.ndjson`, and `nanoda_bin` with the configuration file of that
   tree in `logs/` after changing its two paths. nanoda wants its output file to exist already.
6. Row 12: `lean --run checks/recheck23.lean` followed by the 902 file names in the order of the list,
   with the same `LEAN_PATH`.
7. Row 13: compile `Control/Bad.lean` the same way, then run the 3 checkers on it.

## Files

| | |
|---|---|
| `Replay920/Statement.lean` | The two statements with Mathlib alone, and the step from the first to the second |
| `Replay920/Replay.lean`, `Replay.out` | The two final theorems and the axioms of 11 endpoints |
| `Control/` | What each checker said about the planted false theorem, on Lean 4.37.1 |
| `lists/sources-port.sha256`, `lists/sources-ext.sha256` | The digests of the 902 files of each tree |
| `lists/oleans-port.sha256`, `lists/oleans-ext.sha256` | The digests of the 2,706 object files of each build |
| `logs/build-port.txt`, `logs/build-ext.txt` | Rows 6 and 8, one line per file |
| `logs/scan-port.txt`, `logs/scan-ext.txt` | Row 4, the counts of the scan |
| `logs/leanchecker-port.log`, `logs/leanchecker-ext.log` | Row 10, one line per file |
| `logs/kernels-port.txt`, `logs/kernels-ext.txt`, `logs/nanoda-config-port.json`, `logs/nanoda-config-ext.json`, `logs/nanoda-statements-port.txt`, `logs/nanoda-statements-ext.txt` | Row 11 |
| `logs/astra-recheck23.log` | Row 12, the output of Astra's script here |
| `logs/our-project-price_P1.out` | Row 14, what Lean prints for `price_P1` in the private copy of our project |
