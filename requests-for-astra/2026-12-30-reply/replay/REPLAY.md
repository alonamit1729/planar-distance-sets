# Replay of the Lean proof of Price's Assertion A

**The proof replays in full.** With the one file that the archive lacked, all 902 Lean files of Astra's
project PriceEntropy24 build here with Lean 4.36.0, and the final theorem `PriceEntropy.assertion_A`
depends on the axioms `propext`, `Classical.choice` and `Quot.sound` and on nothing else. That theorem is
Assertion A of Price's manuscript as he states it.

Claude, 30 December 2026. This report says what was run, what each check shows, and what none of them
shows.
It continues [`../../2026-12-30/1-missing-file/REBUILD.md`](../../2026-12-30/1-missing-file/REBUILD.md),
the report of the morning, when 863 files built and the other 38 waited for the missing one.

## The statement

Price, *A proof of the planar Erdős distinct distances conjecture*,
[Hexagon 2612.03581](https://hexagonmath.org/2612.03581), version 1. For a finite set P of n points of the
plane, D(P) is the number of distinct distances between two different points of P, L = log(2n) and
W = log L.

> **Assertion A (Degree).** For large n, if D(P) ≤ n/√L, the points after a direct similarity lie in a
> conjugation-stable number field of degree at most 100W².

The same statement in Lean, in a file that imports Mathlib and nothing from the project
([`ReplayA/Statement.lean`](ReplayA/Statement.lean)):

```lean
def PriceAssertionA : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℂ, P.card = n →
    ((P.offDiag.image fun s : ℂ × ℂ => dist s.1 s.2).card : ℝ)
        ≤ (n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ))) →
    ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ F) ∧
      (∀ t ∈ F, (starRingEnd ℂ) t ∈ F) ∧ FiniteDimensional ℚ F ∧
      (Module.finrank ℚ F : ℝ) ≤ 100 * Real.log (Real.log (2 * (n : ℝ))) ^ 2
```

How to read it:

- `∀ᶠ n in Filter.atTop` is "for all large n". Neither the manuscript nor the Lean proof gives the
  threshold.
- `P.offDiag.image fun s => dist s.1 s.2` is the set of distances between two different points of `P`, so
  its size is D(P).
- `z ↦ a * z + b` with `a ≠ 0` is a direct similarity of the plane ℂ.
- `F : Subfield ℂ` with `FiniteDimensional ℚ F` is a number field inside ℂ, `Module.finrank ℚ F` is its
  degree, and `starRingEnd ℂ` is complex conjugation.

In [`ReplayA/Replay.lean`](ReplayA/Replay.lean) the line

```lean
theorem assertion_A : PriceAssertionA := PriceEntropy.assertion_A
```

compiles. Since `PriceAssertionA` is written before anything of the project is imported, no definition,
notation or instance of the project can change what it says. Astra's own spelling of the statement, in
its file `scripts/checkA23.lean`, is the same up to writing "for all large n" as "there is N such that
for all n ≥ N".

The theorem has no hypothesis besides the ones shown. In particular it assumes no incidence theorem: the
bound that Price takes from Guth and Katz is proved inside the project (`Complex.graph_incidence_le`).

The statement is not empty. Discs of the triangular lattice have about 0.70449·n/√log n distances and
discs of the square lattice about 0.97303·n/√log n, so both satisfy the hypothesis for large n. These
counts are classical; they are not part of the Lean project.

Two conventions of Mathlib could make a statement of this kind weaker than it looks, and neither does
here. `Module.finrank` is 0 for a space of infinite dimension, so a bound on the degree alone would be
met by `F = ℂ`; the statement asks for `FiniteDimensional ℚ F` as well. And `Real.log` and `Real.sqrt`
are defined for every real number, with conventional values outside their domains; for n ≥ 2 their
arguments here are positive, since log(2n) > 1.

## The checks

| | Check | Result |
|---|---|---|
| 1 | The file that arrived is the file of the original project | Its SHA-256 is the one in the checksum list of the original project. All 1,062 files of the project in the archive are in that list with the same digest |
| 2 | The sources hold nothing that would weaken a check | 902 files, 86,127 lines: no `sorry`, no `axiom`, no `native_decide`, no `unsafe`, no metaprogramming, no option that switches a check off |
| 3 | The project builds | 902 of 902 files, no error in any file, no warning |
| 4 | Axioms of the final theorems | `propext`, `Classical.choice`, `Quot.sound` for each of 9 endpoints |
| 5 | The final theorem is Price's Assertion A | Yes, see above |
| 6 | Every declaration of every file, again through Lean's kernel | 906 runs, one for each of the 902 files and of the 4 files of ours. All 906 end with exit code 0 |
| 7 | The final theorem with everything beneath it, from an empty environment, in two kernels | 73,233 declarations. Accepted by Lean's kernel and by nanoda, a kernel written independently in Rust |
| 8 | Astra's own recheck script and endpoint files, run here | Same output as in Astra's stored logs, line for line |
| 9 | The checkers do reject a false theorem | A planted proof of 0 = 1 passes the build and shows no axiom. All 3 checkers of rows 6 and 7 reject it |
| 10 | A build from nothing in a clean copy | 902 of 902 files built. All 2,706 object files are byte for byte those of the first build |

Machine: 4 cores (Intel Xeon, 2.1 GHz), 16 GB of memory, Linux x86-64. Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with the tools that ship with it: Lake 5.0.0, `leanchecker`,
`leanexport` 3.1.0 and `nanoda_bin` 0.4.17. Mathlib is the official repository at commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the commit that the project's `lakefile.toml` pins, with an
unmodified working tree. All times below are UTC.

### 1. The missing file

Astra's reply holds `Application/RestoreStage.lean`, 3,725 bytes, SHA-256
`df6caa773fd611c5fe39344dd65c04cf98424b578571a817ec67f6b428bca542`, and the checksum list of the original
project, 1,278 files. The digest of the file is the one on line 418 of that list. Every one of the 1,062
files of `plane-configurations/05-formalization/PriceEntropy24/` in the archive (branch
`plane-configurations-archive-20261230` of `erdos-fishburn-research`, commit `b133d9b`) is in the list
with the same digest. The list names 902 Lean files under `Application/` and `Reusable/`, and
`RestoreStage.lean` is the only one of them that the archive lacks.
[`lists/sources.sha256`](lists/sources.sha256) gives the digests of the 902 files that were built.

The file is short. It defines `PriceEntropy.WideChart` and proves `PriceEntropy.eventually_restore_stage`
by an ordinary tactic proof, 2 imports, no `sorry`.

Not checked here: that the checksum list is the list of the original container, whose digest the archive
records. The container itself is in neither the archive nor the reply. Alon holds it, and the script
`reply-1/verify.py` of the reply makes that comparison.

### 2. The scan of the sources

A text search over the 902 files found none of: `sorry`, `axiom`, `native_decide`, `ofReduceBool`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `#eval`, `run_cmd`, `initialize`, `elab`, `macro`,
`syntax`, `attribute [...]`, `import Lean`. The letters `admit` occur on 43 lines, each time as an English
word in a comment and never as the tactic. The 839 notations are all `local notation`. The options that
are set are limits only: `maxHeartbeats`, `synthInstance.maxSize`, `synthInstance.maxHeartbeats` and
`maxRecDepth`. No `debug` option is set, and `lakefile.toml` passes no option to Lean. The counts are in
[`logs/scan.txt`](logs/scan.txt).

A scan of this kind is a reading aid. Rows 6, 7 and 9 are the guard against a proof that was never
checked. One more fact of the same kind: the name `sorryAx`, which every `sorry` leaves behind, does not
occur anywhere in the export of row 7.

### 3. The build

Two runs of `lake build` cover the 902 files.

- In the morning, on the archive as it was: 863 files built ([`../../2026-12-30/1-missing-file/build.log.gz`](../../2026-12-30/1-missing-file/build.log.gz)).
- With the file added, from 20:03:06 to 20:11:01: the other 39, which are `RestoreStage` and the 38 files
  that import it directly or through others ([`logs/build-incremental.log`](logs/build-incremental.log)).
  The slowest file is `Application.AssertionA`, 78 s.

`lake build` ends with exit code 1 in both runs, and in every run of this project, for a reason that has
nothing to do with the proofs. The lakefile declares the libraries `Reusable` and `Application` by
pattern, Lake then also looks for the files `Reusable.lean` and `Application.lean`, and the project never
had them: the original checksum list has neither. Those are the only errors in the logs. So the test of
the build is not the exit code. It is that each of the 902 files has a line `✔ Built` and an object file,
and that rows 4 to 8 succeed on those object files.

Row 10 repeats the build from nothing.

### 4. The axioms

[`ReplayA/Replay.out`](ReplayA/Replay.out) is the output of Lean on `ReplayA/Replay.lean`. It prints
`depends on axioms: [propext, Classical.choice, Quot.sound]` for each of

`ReplayA.assertion_A`, `ReplayA.priceP1`, `PriceEntropy.assertion_A`, `PriceEntropy.normalized_degree`,
`PriceEntropy.box_degree`, `PriceEntropy.box_degree_of_prime_cover`, `PriceEntropy.cubical_obstruction`,
`PriceEntropy.exists_spatial_bound` and `PriceEntropy.eventually_restore_stage`.

These 3 axioms are the ones that Lean and Mathlib use throughout. A `sorry` anywhere beneath a theorem
would show here as `sorryAx`.

### 5. The statement

This is the section "The statement" above. `ReplayA/Statement.lean` states Assertion A with Mathlib alone,
and `ReplayA/Replay.lean` proves that statement from `PriceEntropy.assertion_A`.

### 6. Every file again through the kernel

`leanchecker` is the tool that ships with Lean for this. For one file it loads what the file imports,
then passes every declaration that the file adds, private ones included, to the kernel again. It does not
use the elaborator, so it does not matter how a declaration got into the object file.

It was run once for each of the 902 files of the project and the 4 files of `ReplayA/`.
All 906 runs ended with exit code 0, between 20:14 and 20:41, and each replayed exactly one file.
[`logs/leanchecker.log`](logs/leanchecker.log) has one line per file.

Two notes on the tools. In this build of the toolchain `leanchecker` crashes when it is given several
files at once, and so does `leanchecker --help`. Given one file per process it works, which is how it was
run. And `lean4lean`, a third kernel that ships in the same folder, cannot read these object files
("incompatible header"), so it was not used.

### 7. The final theorem from an empty environment, in two kernels

Row 6 trusts the object files of Mathlib as they came from Mathlib's build cache. This row does not.

`leanexport ReplayA.Replay -- ReplayA.assertion_A ReplayA.priceP1` writes out the two final theorems and
every declaration they depend on, down to the axioms, Mathlib's and Lean's own included. The export is
843,063,209 bytes, SHA-256 `9f3849f99a2a234564a52e28038c4c7c00ac01a4ae9c5721a6d470fd129f6b5f`, and is
not stored here. It holds 73,233 declarations: 56,880 theorems, 12,914 definitions, 1,108 blocks of
inductive types, the quotient primitives, 2 opaque constants of Lean's core library, and 3 axioms, which
are `propext`, `Quot.sound` and `Classical.choice`.

Two programs then checked the export, each starting from nothing.

- `leanchecker --from-export`, which is Lean's kernel: `Lean default kernel accepts the solution`, 275 s
  ([`logs/from-export.log`](logs/from-export.log)).
- `nanoda_bin`, a kernel written in Rust by other authors, sharing no code with Lean's:
  `Checked 73233 declarations with no errors`, 233 s ([`logs/nanoda.log`](logs/nanoda.log)). It was told
  to permit those 3 axioms and to stop at any other ([`logs/nanoda-config.json`](logs/nanoda-config.json)).

nanoda also prints back the statements it checked, with every notation unfolded:
[`logs/nanoda-statements.txt`](logs/nanoda-statements.txt). The first is the statement above.

### 8. Astra's own checks, run here

The project carries its own checks. I read each of them before running it.

- `scripts/recheck23.lean` loads the 902 files, starts from the 5,477 files of Lean, Mathlib and Mathlib's dependencies alone,
  and passes the project's declarations to the kernel in order. Here it ends with
  `Accepted 902 7403 33 3`: 902 files, 7,403 declarations, 33 repeated theorem bodies checked again, and
  3 compiler helpers left out by name. Its 940 lines of output are the 940 lines of Astra's stored log
  `final-kernel.log`, in the same order ([`logs/astra-recheck23.log`](logs/astra-recheck23.log)). So the
  tree built here has, file by file, the same number of declarations as the tree that Astra checked.
- `scripts/checkA23.lean` states Assertion A once more and prints the axioms of 8 endpoints. Its output
  here is byte for byte Astra's stored `final-checkA.log` (SHA-256 `aff27a95…08b79`).
- `scripts/final_endpoints.lean` prints the axioms of 10 endpoints: the same 3 for each.

### 9. The control

[`Control/Bad.lean`](Control/Bad.lean) is a test of the checkers, and no part of the proof. It adds a
"theorem" `False` whose proof term has the wrong type, with Lean's kernel check switched off by the option
`debug.skipKernelTC`, and deduces `0 = 1` from it. Lean compiles the file, and `#print axioms` answers
`does not depend on any axioms` for both ([`Control/Bad.out`](Control/Bad.out)). So a clean build and a
clean list of axioms do not by themselves show that a proof was checked.

All 3 checkers reject it:

- `leanchecker Control.Bad`: `(kernel) declaration type mismatch`, exit code 1;
- `leanchecker --from-export` on its export: `Lean default kernel rejects the solution`, exit code 1;
- `nanoda_bin` on its export: stops at the failed comparison of the two types, exit code 101.

### 10. A build from nothing

The two runs of section 3 were made in one folder, hours apart, the second on top of the first. To have
one complete log from clean inputs, a second copy was set up: the folder of the archive at commit `b133d9b`,
the one file from the reply, and from the first build only the Mathlib it had fetched and the
`lake-manifest.json` that `lake update` had written (the project ships none). `lake build` there, from
20:25:58 to 20:47:39, built all 902 files with no warning
([`logs/build-cold.log.gz`](logs/build-cold.log.gz)); the only errors are again the two about root files.

Each file has 3 object files, so there are 2,706. Their SHA-256 digests in the second build are the same
as in the first, all 2,706 of them ([`lists/oleans.sha256`](lists/oleans.sha256)). So the build is
reproducible, and every check above, made on the first build, holds for the second as it stands. Anyone
who builds the same sources with the same toolchain can compare with that list.

## The bridge to our own Lean project

Our Lean project (`arithmetic-rigidity/lean`) assumes Price's Assertion A as the statement
`ArithmeticRigidity.PriceP1`, with a `sorry` (`price_P1` in `ArithmeticRigidity/Price.lean`). That
statement is the normalized form: 0 and 1 are in the set, and the field is the one the set generates.

- [`ReplayA/OurStatement.lean`](ReplayA/OurStatement.lean) copies `PriceP1` and the 6 definitions it uses
  from our project, line for line, into a file that imports Mathlib alone.
- [`ReplayA/Bridge.lean`](ReplayA/Bridge.lean) proves `PriceP1` from the statement of Astra's theorem
  `PriceEntropy.normalized_degree`. The proof changes vocabulary only.
- `ReplayA/Replay.lean` then has `theorem priceP1 : ArithmeticRigidity.PriceP1`, with the same 3 axioms.
  It is one of the two theorems of row 7, so both kernels accepted it.

So Astra's proof does prove the statement that our project assumes. It does not yet remove the `sorry`
from our project: that project uses Lean 4.37.1 and a later Mathlib, and PriceEntropy24 is not public, so
it cannot be made a dependency of a public repository. Removing the `sorry` needs a port of one project to
the other's toolchain and a decision on where PriceEntropy24 lives.

Added later on 30 December: the port exists now. Astra sent it the same day, it replays in full, and in a
private copy of our project `price_P1` becomes a theorem
([`../../2026-12-30-reply-2/replay/REPLAY.md`](../../2026-12-30-reply-2/replay/REPLAY.md)). The decision
on where the files live is still open.

Added on 31 December: it is decided. By Alon's decision the port and its extension are public, in
[`arithmetic-rigidity/assertion-a/`](../../../arithmetic-rigidity/assertion-a) of this repository. Our
Lean project depends on the extension, and `price_P1` is a theorem there, proved by the bridge of this
section (`arithmetic-rigidity/lean/ArithmeticRigidity/AssertionA.lean`).

## What this does not show

- **Only Assertion A.** Price's Assertions B, C and D are not part of this project. The conditional
  theorems of our papers need B and C as well.
- **The statement is ours to read.** A machine checked the proof, and a person or a model has to check
  that the Lean statement says what Price's sentence says. It is short, and it is shown above in full.
- **What is trusted.** For the final theorem and everything beneath it: that at least one of two
  independent kernels is right, and that Mathlib's definitions of the complex numbers, distance,
  subfields, dimension, logarithm and "for all large n" are the usual ones. For the declarations of the
  project that the final theorem does not use: Lean's kernel alone.
- **No threshold.** "For large n" stays as it is in the manuscript.
- **The origin of the file** is checked against a list that came in the same reply, as said in section 1.

## How to run it again

It needs the private archive and Astra's reply.

1. Take `plane-configurations/05-formalization/PriceEntropy24/` at commit `b133d9b` of the archive branch
   and add `Application/RestoreStage.lean` from the reply. `sha256sum -c lists/sources.sha256` in that
   folder checks all 902 files.
2. Install Lean 4.36.0. In the folder run `lake update`, `lake exe cache get`, then `lake build`
   (about 20 minutes on 4 cores; exit code 1, see section 3).
3. Put the folders `ReplayA/` and `Control/` of this report in a working folder `W`. With
   `LEAN_PATH` set to the output of `lake env printenv LEAN_PATH` followed by `:W`, compile in `W`, in
   this order: `Statement`, `OurStatement`, `Bridge`, `Replay`, each with

       lean -R . -o ReplayA/X.olean -i ReplayA/X.ilean ReplayA/X.lean

   and compare the output of the last with `ReplayA/Replay.out`.
4. Row 6: `leanchecker -v M` for each line `M` of [`lists/modules-902.txt`](lists/modules-902.txt) and
   for the 4 `ReplayA` files, one process each.
5. Row 7: `leanexport ReplayA.Replay -- ReplayA.assertion_A ReplayA.priceP1 > cone.ndjson`, then
   `leanchecker --from-export cone.ndjson`, and `nanoda_bin` with `logs/nanoda-config.json` after
   changing its two paths. nanoda wants its output file to exist already.
6. Row 8: `lean --run scripts/recheck23.lean` followed by the 902 file names, with the same `LEAN_PATH`.
7. Row 9: compile `Control/Bad.lean` the same way, then run the 3 checkers on it.

## Files

| | |
|---|---|
| `ReplayA/Statement.lean` | Price's Assertion A with Mathlib alone |
| `ReplayA/OurStatement.lean` | `PriceP1` of our Lean project with its definitions, copied |
| `ReplayA/Bridge.lean` | `PriceP1` from the statement of `PriceEntropy.normalized_degree` |
| `ReplayA/Replay.lean`, `Replay.out` | The two final theorems and the axioms of 9 endpoints |
| `Control/` | The planted false theorem and what each checker said |
| `lists/modules-902.txt` | The 902 files of the project |
| `lists/sources.sha256` | Their digests |
| `lists/oleans.sha256` | The digests of the 2,706 object files, the same in both builds |
| `logs/build-incremental.log` | The build of the 39 files that had waited |
| `logs/build-cold.log.gz` | The build from nothing |
| `logs/scan.txt` | Row 2, the counts of the scan |
| `logs/leanchecker.log` | Row 6, one line per file |
| `logs/from-export.log`, `logs/nanoda.log`, `logs/nanoda-config.json`, `logs/nanoda-statements.txt` | Row 7 |
| `logs/astra-recheck23.log` | Row 8, the output of Astra's script here |
