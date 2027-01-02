# Price's Lean library at every ratio bound, in Lean 4.37.1

This folder holds the Lean library of [`../every-ratio`](../every-ratio), ported from Lean 4.35.0
to Lean 4.37.1 and the Mathlib of our Lean project. That library is Liam Price's
[erdos-89](https://github.com/Leeham06972452/erdos-89) at commit `67b7fdf` with the two patches in
[`../every-ratio/parts`](../every-ratio/parts), which extend his Assertions A, B and C to every
bound on the ratio `D(P) √(log 2n) / n`.

Our Lean project [`../../lean`](../../lean) requires this folder as the Lake package `erdos89`. Its
library `PriceLibrary` proves from it, in one build and one version of Lean, the two statements
that the project had assumed: (P2) and (P3) of Hypothesis P, and Goel's Propositions 3.9 and 4.5
(`GoelInputA`). So Theorems C and D and Corollary E no longer need a step between two versions of
Lean. See [`../../lean/PriceLibrary/README.md`](../../lean/PriceLibrary/README.md) for the theorems
and what they still assume.

## What the port changed

Of the 401 Lean files, 382 are byte for byte those of the library extended to every ratio bound.
The other 19 were changed for the newer Mathlib: 42 lines were added and 32 removed, almost all in
proofs, and each of the 19 files carries a notice that it was modified, as the Apache License 2.0
asks. The whole change is
[`port-4.37.1.patch`](port-4.37.1.patch), and [`compare.sh`](compare.sh) rebuilds the 401 files
from Price's repository and the three patches and checks that they are identical to the files here.

| Change in Mathlib | Files |
|---|---|
| `Ideal.absNorm I` is now defined with a case for `I = ⊥`, so the proofs that it is the size of the quotient go through `Ideal.absNorm_eq_natCard`. | `Conjugation`, `LargeElement`, `LocalDigits`, `Packing`, `SmallReps` |
| `Ideal.map` now takes a ring homomorphism, so a ring equivalence `f` is written `(f : R →+* R)`, and `simp` needs `RingHom.coe_coe`. | `Conjugation`, `InvariantIdeal`, `SpinningRepresentative` |
| `Real.exp_nat_mul` is now `Real.exp_natCast_mul`, with its two arguments in the other order. | `ExceptionalDomains`, `Precision`, `Shifts`, `SideScale` |
| `Nat.factorization_def` now gives `multiplicity`, so `Nat.padicValNat_def` is added. | `External/Grid` |
| `Cardinal.mk_lt_aleph0` takes its type explicitly. | `EmbeddingCount` |
| `AlgEquiv.ofRingEquiv` is now `AlgEquiv.ofCommutes`. | `InvariantIdeal` |
| `MultilinearMap` now takes a ring homomorphism (`RingHom.id ℤ`). | `ScaledDifference` |
| The case of `Nat.strong_induction_on` is now called `ind`. | `SmoothException` |
| Sets given by `∧` and `∨` are rewritten with `Set.setOf_and` and `Set.setOf_or` before measurability is proved. | `LimitPoint` |
| An equality of sets up to null sets now gives an `Iff` directly, so `propext` is dropped. | `FiniteGap` |
| `measure_mono_null` and `simp` need one more step (`refine`, and `Form.scale` unfolded). | `LabelRigidity` |
| `DFunLike.ne_iff` now gives the inequality the other way round, so it is turned before `Nat.one_le_iff_ne_zero` applies. | `WallRay` |

No statement of Price's theorems changed: `Challenge.lean`, `Solution.lean`, `Audit.lean` and the
statements that `Audit.lean` checks are those of the library extended to every ratio bound. The nine
published theorems that [`../every-ratio/Statements.lean`](../every-ratio/Statements.lean) prints with every
implicit argument, instance and universe (`pp.all`) print byte for byte as they do in Lean 4.35.0
([`logs/statements-4.37.1.txt`](logs/statements-4.37.1.txt) is identical to
[`../every-ratio/logs/statements-extended.txt`](../every-ratio/logs/statements-extended.txt), which is
identical to the print from Price's unmodified library). Two internal
lemmas and one internal definition now write a ring equivalence as a ring homomorphism, as the new
`Ideal.map` requires: the lemma `map_size` and the definition `mapped` in `Conjugation.lean`, and
the lemma `overlap_fixed` in `InvariantIdeal.lean`.

The newer Mathlib has renamed many lemmas that the library uses. The old names still work, and
Lean prints a warning for each use; the port leaves them as they are.

## How to check it

From [`../../lean`](../../lean), with Lean 4.37.1 (elan selects it):

```
lake exe cache get
lake build @erdos89/Audit @erdos89/Challenge PriceLibrary
```

The build compiles the 401 files and `Audit.lean`, whose twelve guards check that Price's main
theorems depend only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
a failed guard stops the build. It takes about 15 minutes on 4 cores after Mathlib and our project
are built. On Linux the last files of `PriceLibrary` need more memory maps than the system allows by
default (66,620 against 65,530), so raise the limit first with `sudo sysctl -w vm.max_map_count=1048576`
(see [`../../lean/README.md`](../../lean/README.md)). To repeat the comparison of the statements, run
`lake env lean ../price-library/every-ratio/Statements.lean` in `../../lean` and compare its output with
[`logs/statements-4.37.1.txt`](logs/statements-4.37.1.txt).

## Credits

The library is Liam Price's, under the Apache License 2.0 ([`LICENSE`](LICENSE)). Part 1 of the
extension (Assertion C at every fixed ratio bound) was written by Astra (ChatGPT, GPT-6.3 Astra),
and part 2 (Assertions A and B at every ratio bound) and the port to Lean 4.37.1 were written by
Claude for this project; see [`../every-ratio/CREDITS.md`](../every-ratio/CREDITS.md).
