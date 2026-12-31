# The theorem of Guth and Katz on rich motions: our statement, proved in PriceEntropy24

**Since 31 December 2026 this is part of our project.** The port of PriceEntropy24 to Lean 4.37.1 and its
extension are public, in [`../../assertion-a/`](../../assertion-a), and our Lean project depends on the
extension. The 2 theorems of `Bridge.lean` are now in
[`GuthKatzBound.lean`](../../lean/ArithmeticRigidity/AssertionB/GuthKatzBound.lean), where the second one is the
theorem `guthKatz`, and Proposition 22.1 of Price's manuscript is stated there without this hypothesis. The rest
of this note is the check of 30 December, when the package was private and our project assumed the theorem.

**Result.** Our Lean project assumes the theorem of Guth and Katz on rich motions as the statement
`RichMotionTail`. The Lean project PriceEntropy24, Astra's formal proof of Price's Assertion A, proves
that statement word for word, for every finite set of complex numbers and with one constant:

```lean
theorem guthKatz_richMotions :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : Finset ℂ, ArithmeticRigidity.AssertionB.RichMotionTail Q C
```

The theorem depends on the axioms `propext`, `Classical.choice` and `Quot.sound` and on nothing else.
Lean's kernel and nanoda, a kernel written independently in Rust, each accepted it from an empty
environment, with the 34,133 declarations beneath it.

Claude, 30 December 2026. This note says what the statement is, what was run, and what the result does
not show. It follows the replay of PriceEntropy24 of the same day,
[`requests-for-astra/2026-12-30-reply/replay/REPLAY.md`](../../../requests-for-astra/2026-12-30-reply/replay/REPLAY.md),
and uses its lists.

## The statement

Guth and Katz, *On the Erdős distinct distances problem in the plane* (Annals of Mathematics 181, 2015),
Proposition 2.5: for N points of the plane and 2 ≤ k ≤ N, at most O(N³/k²) direct motions of the plane
carry at least k of the points to points. Price's manuscript
([Hexagon 2612.03581v1](https://hexagonmath.org/2612.03581v1)) quotes it as estimate (2.1), and
Section 22.2 of the manuscript uses it.

In our Lean project
([`RichMotions.lean`](../../lean/ArithmeticRigidity/AssertionB/RichMotions.lean),
[`SmallMatches.lean`](../../lean/ArithmeticRigidity/AssertionB/SmallMatches.lean)):

```lean
/-- The points of `P` that the motion `z ↦ u z + t` maps into `P`. -/
def matchSet (P : Finset K) (u t : K) : Finset K := P.filter (fun z => u * z + t ∈ P)

def RichMotionTail (Q : Finset ℂ) (C : ℝ) : Prop :=
  ∀ (S : Finset (ℂ × ℂ)) (r : ℝ), 2 ≤ r →
    (∀ m ∈ S, ‖m.1‖ = 1 ∧ r ≤ (#(matchSet Q m.1 m.2) : ℝ)) →
      (#S : ℝ) ≤ C * (#Q : ℝ) ^ 3 / r ^ 2
```

How to read it. A pair `m = (u, t)` of complex numbers with `‖u‖ = 1` is the direct motion
`z ↦ u z + t`, and every direct motion of the plane is of this form for exactly one pair. `S` is any
finite set of such pairs in which every motion maps at least `r` points of `Q` into `Q`. The conclusion
bounds the number of these motions by `C |Q|³ / r²`. The threshold `r` is any real number from 2 on; for
`r > |Q|` the set `S` is empty.

In our project `RichMotionTail (ι P) C` is a hypothesis of the theorem `small_height_cost_of_tail`, where
`P` is a finite subset of a number field and `ι` an embedding of the field into the complex numbers.
On 30 December the theorem of Guth and Katz was not proved in that project.

## The checks

| | Check | Result |
|---|---|---|
| 1 | The files of PriceEntropy24 that the bridge imports are the files of the replay | 126 of its 902 files. Their 126 sources and their 378 object files, built here, have the digests that the lists of the replay give |
| 2 | The statement is the statement of our project | [`GuthKatzBridge/Statement.lean`](GuthKatzBridge/Statement.lean) imports Mathlib alone and copies the two definitions line for line. Printed with every implicit argument, they are the same 46 lines in both versions of Lean |
| 3 | The bridge compiles | [`GuthKatzBridge/Bridge.lean`](GuthKatzBridge/Bridge.lean), no error, no warning; output [`GuthKatzBridge/Bridge.txt`](GuthKatzBridge/Bridge.txt) |
| 4 | Axioms | `propext`, `Classical.choice`, `Quot.sound` for `guthKatz_richMotions`, for `rich_motions`, and for the two theorems of PriceEntropy24 that carry the incidence geometry, `PriceEntropy.Wall.equal_cap_two_rich` and `Complex.graph_incidence_le` |
| 5 | Both files again through Lean's kernel | `leanchecker`, exit code 0 for each ([`logs/leanchecker.txt`](logs/leanchecker.txt)) |
| 6 | The theorem with everything beneath it, from an empty environment, in two kernels | 34,133 declarations. Accepted by Lean's kernel (29 s) and by nanoda (19 s) ([`logs/kernels.txt`](logs/kernels.txt)) |

Machine: 4 cores, 16 GB, Linux x86-64. Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with the tools that ship with it (`leanchecker`,
`leanexport`, `nanoda_bin`). Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, from its build
cache, with the `lake-manifest.json` of the replay. All times are UTC, 30 December 2026.

### 1. The files

PriceEntropy24 was taken from the private archive: folder
`plane-configurations/05-formalization/PriceEntropy24/` at commit `b133d9b` of the branch
`plane-configurations-archive-20261230` of `erdos-fishburn-research`. `lake build` was run for the 8
modules that the bridge imports. It built those and what they import, 126 modules in all
([`logs/modules-126.txt`](logs/modules-126.txt)), in about 2 minutes, with exit code 0.

The SHA-256 digests of the 126 source files are the ones in
[`lists/sources.sha256`](../../../requests-for-astra/2026-12-30-reply/replay/lists/sources.sha256) of the
replay, and the digests of the 378 object files (3 for each module) are the ones in
[`lists/oleans.sha256`](../../../requests-for-astra/2026-12-30-reply/replay/lists/oleans.sha256). So the
bridge was compiled against the same object files that the replay checked, one by one with `leanchecker`
and, for the part beneath Assertion A, in two kernels.

### 2. The statement

`GuthKatzBridge/Statement.lean` holds `matchSet` and `RichMotionTail` as they stand in our project, with
the same `variable` line and the same `open` lines, in a file that imports Mathlib and nothing of
PriceEntropy24. So no definition, notation or instance of that project can change what the statement
says.

The two projects use different versions of Lean and Mathlib (4.36.0 here, 4.37.1 in ours), and the same
text could in principle mean two things. It does not:
[`explicit/statement-explicit.txt`](explicit/statement-explicit.txt) is the output of `#print` for the
two definitions with the option `pp.explicit`, which shows every implicit argument and every instance.
Lean 4.36.0 on `explicit/Print436.lean` and Lean 4.37.1 on `explicit/Print4371.lean`, inside our project,
give the same 46 lines (SHA-256 `59dc5a9b…7409c`).

nanoda prints the statements it checked with every notation unfolded:
[`logs/nanoda-statements.txt`](logs/nanoda-statements.txt).

### 3. The bridge

`Bridge.lean` has two theorems.

- `rich_motions` composes 7 theorems of PriceEntropy24 into the bound in that project's own
  vocabulary, `RichMotionBound z C` for every injective family `z` of points indexed by a finite type.
  It is the composition that `replay_rich_motions` makes in
  [`checks/GuthKatz.lean`](../../../requests-for-astra/2026-12-30/1-missing-file/checks/GuthKatz.lean).
- `guthKatz_richMotions` changes vocabulary. PriceEntropy24 counts the pairs of indices `(x, y)` with
  `u z(x) + t = z(y)`, inside any subset of the indices; our statement counts the points `w` of `Q` with
  `u w + t` in `Q`. With the points of `Q` indexed by themselves the two numbers are equal, and the
  proof needs only that the second is at most the first.

### 6. Two kernels

`leanexport GuthKatzBridge.Bridge -- GuthKatzBridge.guthKatz_richMotions` writes out the theorem and
every declaration it depends on, Mathlib's and Lean's own included: 205,959,462 bytes, SHA-256
`adf6d0b8…46613`, not stored here. It holds 24,161 theorems, 7,533 definitions, 782 blocks of inductive
types, the quotient primitives, 2 opaque constants of Lean's core library, and the 3 axioms.
`leanchecker --from-export` answered `Lean default kernel accepts the solution`, and `nanoda_bin`, told to
permit those 3 axioms and to stop at any other
([`logs/nanoda-config.json`](logs/nanoda-config.json)), answered
`Checked 34133 declarations with no errors`.

That these checkers reject a false theorem which passes the build was tested in the replay (its
section 9), with the same tools.

## The same check on the port to Lean 4.37.1

Later on 30 December 2026 Astra sent a port of PriceEntropy24 to Lean 4.37.1, the version of our project.
The port is private. The session of this project that checks the port (the thread "Take stock and plan
next steps") built it from scratch, all 902 modules, and compiled `Statement.lean` and `Bridge.lean`
against it, unchanged. I compared its outputs, which are in
[`logs/port-4.37.1/`](logs/port-4.37.1), with the files of this folder.

| Row above | Result on the port |
|---|---|
| 2 | The two definitions printed with `pp.explicit` ([`logs/port-4.37.1/PrintStatement.lean`](logs/port-4.37.1/PrintStatement.lean)): the 46 lines of [`explicit/statement-explicit.txt`](explicit/statement-explicit.txt), byte for byte (SHA-256 `59dc5a9b…7409c`) |
| 3, 4 | Both files compile. The output is [`GuthKatzBridge/Bridge.txt`](GuthKatzBridge/Bridge.txt) byte for byte (SHA-256 `2f728abe…5d249`): the same statement, and the same 3 axioms for the same 4 theorems |
| 6 | The export of `guthKatz_richMotions` with everything beneath it: 211,524,193 bytes, SHA-256 `e3f3989b…be1e9`, 34,689 declarations. `leanchecker --from-export`: `Lean default kernel accepts the solution`. nanoda, with the same 3 axioms permitted: `Checked 34689 declarations with no errors` ([`logs/port-4.37.1/kernels.txt`](logs/port-4.37.1/kernels.txt)) |

That session also reports exit code 0 of `leanchecker` for the two modules (row 5); no log of it is stored
here. The statements that nanoda printed
([`logs/port-4.37.1/nanoda-statements.txt`](logs/port-4.37.1/nanoda-statements.txt)) are those of
[`logs/nanoda-statements.txt`](logs/nanoda-statements.txt), with one axiom printed two lines earlier.
There are 556 more declarations than on Lean 4.36.0 because Lean's library and Mathlib differ between the
two versions.

Versions: Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`; Mathlib at commit
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, which is the commit that our Lean project uses. So a private
build of our project can import the port and use the theorem. The account of the port itself, and of
its checks, belongs to that session.

## What this does not show

- **On 30 December our public project still assumed the theorem**, because PriceEntropy24 and its port
  were private. What this check shows is that the hypothesis is a theorem with a machine-checked proof, in
  our version of Lean as well. The two were joined in public on 31 December (see the top of this note).
- **The proof was not read.** The theorem of Guth and Katz is deep, and its proof in PriceEntropy24 is
  spread over many of the 126 files. No one here has read that proof. The claim rests on the kernels,
  and on the statement, which is short and is shown above in full.
- **The statement is ours to read.** That `RichMotionTail` says what Proposition 2.5 of Guth and Katz
  says is for a reader to check.
- **No value of the constant.** The proof gives some `C ≥ 0`; neither project computes it.

## How to run it again

The theorem itself: `lake build ArithmeticRigidity.AssertionB.GuthKatzBound` in
[`../../lean/`](../../lean) builds it from public files. The checks of this note on Lean 4.36.0 need the
private archive.

1. Take PriceEntropy24 at commit `b133d9b` of the archive branch, install Lean 4.36.0, copy the
   `lake-manifest.json` of the replay into the folder, and run `lake exe cache get`.
2. `lake build Application.CountMiddle Application.PointPartition Application.JetCover
   Application.EqualCapIncidence Application.SpatialSummation Application.TwoRichQuadricBound
   Application.RichMotionEnergy Reusable.Combinatorics.ComplexIncidence`.
3. Put the folder `GuthKatzBridge/` in a working folder `W`. With `LEAN_PATH` set to the output of
   `lake env printenv LEAN_PATH` followed by `:W`, compile in `W`, in this order, `Statement` and
   `Bridge`, each with

       lean -R . -o GuthKatzBridge/X.olean -i GuthKatzBridge/X.ilean GuthKatzBridge/X.lean

   and compare the output of the second with `GuthKatzBridge/Bridge.txt`.
4. Row 5: `leanchecker -v GuthKatzBridge.Statement`, then `leanchecker -v GuthKatzBridge.Bridge`.
5. Row 6: `leanexport GuthKatzBridge.Bridge -- GuthKatzBridge.guthKatz_richMotions > cone.ndjson`, then
   `leanchecker --from-export cone.ndjson`, and `nanoda_bin` with `logs/nanoda-config.json` after
   changing its two paths. nanoda wants its output file to exist already.
6. Row 2: `lean explicit/Print436.lean` with the same `LEAN_PATH`, and `lake env lean` on
   `explicit/Print4371.lean` inside `arithmetic-rigidity/lean`.

## Privacy

`erdos-fishburn-research` is private. The port was private when this was written, and is public since 31 December
2026. This folder holds only files written here: the names of modules and declarations of PriceEntropy24, digests
and counts, and none of its source.
