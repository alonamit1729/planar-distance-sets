# Price's Assertions B and C at every ratio bound: `PriceB (9/10)` and Goel's Proposition 4.5

Goel's route to rigidity below $c_\square$ (Theorem D of our paper) and to Corollary E in full needs Price's
Assertions B and C for every constant $C \ge 1$ in the bound $D(P) \le Cn/\sqrt{\log 2n}$: these are Goel's
Propositions 3.9 and 4.5, `GoelInputA` in our Lean project ([`../../lean`](../../lean)). The parent folder
([`..`](..)) proves (P2) and (P3) from Price's Lean library [erdos-89](https://github.com/Leeham06972452/erdos-89),
but only for ratios $D(P)\sqrt{\log 2n}/n$ below $1$, where the statements of that library apply. This folder
extends the library itself to every ratio bound.

**This folder proves both halves of `GoelInputA`** from Price's library (commit
`67b7fdf2b2a0d928684fc9c16f3d07635a594814`, Lean and Mathlib 4.35.0) extended to every ratio bound:

```lean
theorem PriceKBridge.priceB : ArithmeticRigidity.PriceB (9 / 10)
theorem PriceCBridge.prop45 (C : ℝ) : PlanarDistinctDistances.Prop45 C
```

* `PriceB c` is the statement of our [`ArithmeticRigidity/PriceB.lean`](../../lean/ArithmeticRigidity/PriceB.lean),
  copied word for word: for every constant $C$, every $\delta > 0$ and every $c_0 < c$, every large enough set
  $P$ of $n$ points with $D(P) \le Cn/\sqrt{\log 2n}$ that lies, after a similarity, in a number field of degree
  at most $100W^2$ stable under complex conjugation has a subset of at least $c_0 n$ points that admits a box of
  parameter $L^\delta$ and degree at most $100W^2$ (here $L = \log 2n$ and $W = \log L$). With
  `prop39_of_priceB_of_constant` of our project it gives Goel's Proposition 3.9 for every constant $C$ and every
  $\delta > 0$.
* `Prop45 C` is Goel's Proposition 4.5 for the constant $C$, in his own Lean definitions: there are
  $\delta_0 > 0$, $C_0 \ge 0$ and $T_3$ such that if $D(P) \le Cn/\sqrt{\log 2n}$ and $P$ admits a box of
  parameter $T$ and degree at most $(\log T)^3$ with $T_3 \le T \le L^{\delta_0}$, then a subset of at least
  $n(1 - C_0/(\log T)^4)$ points admits a box of parameter $\sqrt T$ and degree at most $(\log \sqrt T)^3$. The
  four files of [`PlanarDistinctDistances/Defs/`](PlanarDistinctDistances/Defs) are Goel's, unchanged, from his
  repository at commit `2c968b4`, the commit that our project uses. The bridge
  [`PriceCBridge/BridgeC.lean`](PriceCBridge/BridgeC.lean) is by ChatGPT (GPT-6.3 Astra).

With `goelInputA_of_priceB` of our project the two theorems give `GoelInputA`, the input of Goel's route that was
still assumed. In our project, `audit_theoremD_every_ratio` in [`GoelAudit.lean`](../../lean/GoelAudit.lean)
derives Theorem D from exactly these two statements and the list `Asm5.Remaining5` of classical statements cited
from the literature, and `audit_corollaryE_every_ratio` derives the first statement of Corollary E from them and
Bernays' theorem, with the three standard axioms. These deductions establish the two results only if that list is
correct. Until 2 January 2027 it held a false statement, the sieve lemma as printed in Iwaniec–Kowalski (Lemma
6.3), which fails in part of its range. A corrected lemma, proved in Lean, has replaced it, and the classical
statements that remain, 28 different ones, were each compared with a source
([`../../lean/LITERATURE-CHECK.md`](../../lean/LITERATURE-CHECK.md)). The proofs in this folder do not use that
list.

The proofs here depend only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and two
independent kernels accept them, together with the main theorems of the library and the 102,910 declarations
beneath them all ([`kernels/`](kernels)).

As in the parent folder, one step is not done by Lean itself: our project (Lean 4.37.1) cannot import Price's
library (Lean 4.35.0). So `PriceB` is copied into a file of this folder, Goel's definitions are compiled in both
versions from the same four files, and every definition that the two statements use is printed in full in both
versions and compared ([`explicit/`](explicit)). Nobody has read these proofs as mathematics; the kernels check
them.

Since 2 January 2027 this step is gone for our project: [`../every-ratio-4.37.1/`](../every-ratio-4.37.1) holds
this library ported to Lean 4.37.1, and our project proves `priceB` and `prop45` from it for its own definitions
and Goel's (the library `PriceLibrary`, in [`../../lean/PriceLibrary/`](../../lean/PriceLibrary)).

## The extension

In Price's library, the statements of Assertions A, B and C assume that the ratio of the set is at most $1$ (some
assume $1/2$ or $1/4$). The extension is a patch in two parts, applied in this order to a checkout at `67b7fdf`.

1. [`parts/1-c-fixed-ratio.patch`](parts/1-c-fixed-ratio.patch) (8 files) proves Assertion C at every fixed ratio
   (`Erdos89.box_improvement_fixed`). It is byte for byte the patch that ChatGPT (GPT-6.3 Astra) released on
   2 January 2027 (SHA-256 `0f471bea85ff3d44dbf3e09c3a3e478f7e405789e51f6f8562b0327ca7967c6c`): seven of its files
   are Astra's, and the eighth, `EnergyFloor.lean`, holds our two repairs. Among other things it replaces the
   assumption `ratio P ≤ 1` of the rotation step (`Bounds.Data`) by a budget on the number of distances,
   $D \cdot e^{0.4X} \le n\omega$.
2. [`parts/2-ab-every-ratio.patch`](parts/2-ab-every-ratio.patch) (30 files) is ours. It replaces the assumption
   `ratio P ≤ 1` of Assertions A and B by `ratio P ≤ exp (W / 100)`. That bound grows with $n$, so it eventually
   exceeds every constant, and the proofs absorb the extra factor in slack they already have. It also puts a
   notice of change after the first line of each changed file that has none yet; in `EnergyFloor.lean` that
   notice is its only change.
   * For Assertion A (17 files), `Scale.Regime` assumes `ratio P ≤ exp q` with $q = W/100$, so the bound on
     the number of distances in `Scale.Large.distances` becomes $e^{\log n - 49q}$ in place of
     $e^{\log n - 50q}$, and each use of it has that much room. The new theorem `DegreeBound.degree_bound_exp`
     gives the field of degree at most $100W^2$ under the new assumption.
   * For Assertion B (16 files, four of which also change for A), the exponent $0.5$ of `CutPlaces` becomes
     $0.49$, `FirstDoubling` uses $0.19$ in place of $0.2$, and the rotation step (`Scene.few`) assumes
     `ratio P ≤ exp (0.01 X)`, where $X = W/b$ with $b > 1000$; this bound also grows with $n$. To meet the
     budget of part 1, the choices of the rotation step carry a passing bound with the margin $e^{0.41X}$ in
     place of $e^{0.4X}$ (`Choices.strong`), which `PassingDensity.half_pass_strong` proves: the passing rate
     times $\sqrt L$ is at least $e^{X/2 - 6.5}$.

   The published statements of the library (`erdos_89`, `first_box_finite`, `box_improvement` and six others)
   do not change: `check.sh` prints them with every implicit argument against the unmodified and against the
   extended library and compares the two prints.

[`PriceKBridge/FirstBoxK.lean`](PriceKBridge/FirstBoxK.lean) then redoes the bookkeeping of the parent folder's
`FirstBoxTheta.lean` at every ratio bound. `Erdos89.first_box_all` gives every proportion $c_0 < 9/10$ at every
ratio bound $\theta$, with a box of parameter $e^{\delta W} = L^\delta$ for every $0 < \delta \le 0.01$.
[`PriceKBridge/BridgeB.lean`](PriceKBridge/BridgeB.lean) turns it into `priceB`. The hypothesis of `PriceB` that
$P$ lies in a number field of degree at most $100W^2$ is not used: the extended library finds the field itself.

## The bridge to Goel's Proposition 4.5

`Erdos89.box_improvement_fixed C` is Assertion C at the constant $C$ in the vocabulary of Price's library.
[`PriceCBridge/BridgeC.lean`](PriceCBridge/BridgeC.lean) translates it into Goel's: `count_eq` identifies Goel's
count of distances with the library's, `ratio_of_bound` turns Goel's bound `DistBound C P` into `ratio P ≤ C`,
and `input_box` and `output_box` translate between Goel's boxes (`PriceBoxIn`) and the library's (`InBox`).
Then `of_fixed` derives `Prop45 C` from the fixed-ratio theorem at $C$, with $\delta_0 = 10^{-14}$, $C_0 = 1$ and
$T_3 = \max(2, e^{t_0})$, where $t_0$ comes from that theorem; since $T \le L^{\delta_0}$, the bound $T \ge 2$
excludes sets of fewer than two points. `prop45` applies `of_fixed` to `box_improvement_fixed`, and
`prop45_ten` is the case $C = 10$.

## Files

| file | what it is |
|---|---|
| [`parts/`](parts) | The two parts of the patch, described above. |
| [`PriceKBridge/Statement.lean`](PriceKBridge/Statement.lean) | The 16 definitions that (P2), (P3) and `PriceB` use, copied line for line, with their docstrings, from our [`Defs.lean`](../../lean/ArithmeticRigidity/Defs.lean), [`Price.lean`](../../lean/ArithmeticRigidity/Price.lean) and [`PriceB.lean`](../../lean/ArithmeticRigidity/PriceB.lean). It imports Mathlib and nothing of Price's library. |
| [`PriceKBridge/Common.lean`](PriceKBridge/Common.lean) | The dictionary between the two vocabularies, copied from the parent folder's `Bridge.lean`. |
| [`PriceKBridge/FirstBoxK.lean`](PriceKBridge/FirstBoxK.lean) | `Erdos89.first_box_all`: Assertion B of the extended library at every ratio bound with every proportion below $9/10$ (adapted from 8 files of the library, listed in its header). |
| [`PriceKBridge/BridgeB.lean`](PriceKBridge/BridgeB.lean) | `priceB : PriceB (9 / 10)`. |
| [`PriceCBridge/BridgeC.lean`](PriceCBridge/BridgeC.lean) | `prop45` and `prop45_ten`: Goel's Proposition 4.5 from the extended library, by ChatGPT (GPT-6.3 Astra). |
| [`PlanarDistinctDistances/Defs/`](PlanarDistinctDistances/Defs) | Goel's four files of definitions, unchanged, from commit [`2c968b4`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/2c968b4cda0b42ab68978cc5e1605f540eda6145/lean/PlanarDistinctDistances/Defs) of his repository; his license and notice are in [`goel-licenses/`](goel-licenses). |
| [`Roots.lean`](Roots.lean) | The module that the kernel check exports; it imports both bridges. |
| [`check.sh`](check.sh), [`rebuild_revdeps.py`](rebuild_revdeps.py), [`Statements.lean`](Statements.lean), [`Checks.lean`](Checks.lean), [`logs/`](logs) | The script that builds the extended library next to a built checkout of erdos-89, checks it and compiles the two bridges; its helpers; and its output. |
| [`kernels/`](kernels) | The check by two kernels: the script, the configuration of nanoda, our output (`kernels.txt`) and nanoda's print of the main statements (`pp.txt`). |
| [`explicit/`](explicit) | The definitions that the two statements use, printed with every implicit argument, instance and universe (`pp.all`) in Lean 4.35.0 and in Lean 4.37.1, and the differences. |
| [`CREDITS.md`](CREDITS.md) | Who wrote what. |
| [`LICENSE-erdos-89`](LICENSE-erdos-89) | The license of Price's repository (Apache 2.0), which covers the patches and the adapted file. |

## How the statements are matched

* The 16 definitions that `PriceB` uses are printed from `PriceKBridge/Statement.lean` in Lean 4.35.0
  ([`explicit/Print435.lean`](explicit/Print435.lean)) and from our project in Lean 4.37.1
  ([`explicit/Print4371.lean`](explicit/Print4371.lean)). The two printouts have 4,388 lines each and agree
  except in six lines ([`explicit/diff.txt`](explicit/diff.txt)). In each of them Lean names an auxiliary proof of
  `Nat.AtLeastTwo (1+1)` or of `Nat.AtLeastTwo (99+1)` (for the numerals $2$ and $100$) after the first
  declaration that needed it. The files `explicit/aux-*.txt` show that the proofs with different names have the
  same statement, and since they are proofs of a proposition, which one is used does not matter.
* The 7 definitions of Goel's that `Prop45` uses are printed in Lean 4.35.0 from the four files of this folder
  ([`explicit/PrintGoel435.lean`](explicit/PrintGoel435.lean)) and in Lean 4.37.1 from Goel's package in our
  project ([`explicit/PrintGoel4371.lean`](explicit/PrintGoel4371.lean)). The two printouts have 2,042 lines each
  and are identical ([`explicit/goel-diff.txt`](explicit/goel-diff.txt) is empty).
* One level further down, the 199 constants of Mathlib and of Lean's core library that these definitions
  mention have identical types in the two versions, and their definitions differ only in proofs and in two
  changes of Mathlib that do not change their meaning on the arguments that occur: nonnegative rationals are
  packaged differently, which touches only the literal `0.9` of (P2), and the absolute norm of the zero ideal
  is now $0$ by definition, as it already was in infinite rings such as rings of integers
  ([`explicit/depth-one/`](explicit/depth-one)).

## How to check

1. Clone [erdos-89](https://github.com/Leeham06972452/erdos-89), check out commit `67b7fdf`, and run
   `lake exe cache get && lake build` in it (about 30 minutes on 4 cores, and 8 GB of disk for Mathlib).
2. In this folder, run `./check.sh /path/to/erdos-89 /path/to/empty-scratch` with Lean 4.35.0 (with elan, the
   file `lean-toolchain` here selects it). It applies the two parts to a fresh copy of the library in the scratch
   directory, rebuilds the modules that changed or depend on a changed one, compiles the library's `Solution` and
   `Audit` (whose guards check the axioms of the published theorems), compares the published statements, and
   compiles the four files of `PriceKBridge/`, Goel's four files and `PriceCBridge/BridgeC.lean`, printing the
   statements and axioms of the main theorems. Our output is in `logs/`.
3. For the two kernels, run `kernels/run.sh /path/to/erdos-89 /path/to/scratch` with the same two paths. It
   exports the declarations beneath the main theorems (about 1 GB) and checks them with Lean's kernel
   (`leanchecker`) and with nanoda, an independent kernel; both ship with the Lean 4.35.0 toolchain used here. It
   takes about 8 minutes.
4. To repeat the comparison of definitions, run `lean explicit/Print435.lean` and `lean explicit/PrintGoel435.lean`
   here with `LEAN_PATH` as in step 5 of `check.sh`, and `lake env lean ../price-library/every-ratio/explicit/Print4371.lean`
   and the same for `PrintGoel4371.lean` in `../../lean` after building our project.

## What is not covered

* The step between the two versions of Lean, described above, is the only step of the proofs of `priceB` and
  `prop45` in this folder that Lean does not check; the port in
  [`../every-ratio-4.37.1/`](../every-ratio-4.37.1) does without it.
* This folder does not check the classical statements from which our project deduces Theorems C and D and
  Corollary E. They are listed and compared with their sources in
  [`../../lean/LITERATURE-CHECK.md`](../../lean/LITERATURE-CHECK.md).

## License

The two parts of the patch and `PriceKBridge/FirstBoxK.lean` change or adapt files of Price's repository, which is
licensed under the Apache License 2.0 (copy in [`LICENSE-erdos-89`](LICENSE-erdos-89)). Each file that the
patch changes says so in a comment after its first line, and the header of `FirstBoxK.lean` says what was
changed. `PriceCBridge/BridgeC.lean` is offered by its author under the Apache License 2.0. The files in
`PlanarDistinctDistances/Defs/` are Dave Goel's, under the Apache License 2.0 ([`goel-licenses/`](goel-licenses)).
The other files are ours. [`CREDITS.md`](CREDITS.md) says who wrote what.
