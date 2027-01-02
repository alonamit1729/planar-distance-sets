# One level further down: the constants of Mathlib and Lean that the definitions use

The printouts one folder up compare our 16 definitions and Goel's 7 in the two versions of Lean, but they name
constants of Mathlib and of Lean's core library, such as `NumberField.discr` or `FractionalIdeal.absNorm`, whose
own definitions could differ between the two versions of Mathlib (4.35.0 and 4.37.1). This folder compares
those constants too.

1. [`Names4371.lean`](Names4371.lean), run in our project (`lake env lean` in `../../../../lean`), follows the 23
   definitions and the auxiliary definitions they use (46 in all) and lists every other constant that their
   types and values mention: 199 constants ([`names.txt`](names.txt)). Since the printouts one folder up agree,
   the list is the same in both versions.
2. [`Types435.lean`](Types435.lean) and [`Types4371.lean`](Types4371.lean) print the type of each of the 199
   constants with every implicit argument, instance and universe (`pp.all`). The two outputs,
   [`types-4.35.0.txt`](types-4.35.0.txt) and [`types-4.37.1.txt`](types-4.37.1.txt), are identical.
3. [`Values435.lean`](Values435.lean) and [`Values4371.lean`](Values4371.lean) print their definitions in the same
   way. The outputs differ in 9 places ([`values-diff.txt`](values-diff.txt)). Eight of them change only proofs:
   lemmas renamed between the versions, auxiliary proofs numbered differently, and, in
   `FractionalIdeal.absNorm`, a proof that the ring is infinite, which `Ideal.absNorm` asks for in 4.35.0 only. A
   proof of a proposition does not change what a definition means. The ninth, in `NNRatCast.toOfScientific`, is a change of
   Mathlib, and so is the change of `Ideal.absNorm` behind the eighth. [`Depth2435.lean`](Depth2435.lean) and
   [`Depth24371.lean`](Depth24371.lean) print both one level further down ([`depth2-diff.txt`](depth2-diff.txt)).
   * `NNRat`, the type of nonnegative rationals, is a subtype of `ℚ` in 4.35.0 and the structure `Nonneg ℚ` in
     4.37.1. It enters only through the decimal literal `0.9` in (P2) (`PriceP2`), which is neither in `PriceB`
     nor in `Prop45`, and the literal stands for the same rational number in both versions, since
     `Rat.ofScientific` is the same.
   * `Ideal.absNorm`, the absolute norm of an ideal, is the index of the ideal in 4.35.0, where it also asks for
     a proof that the ring is infinite, and in 4.37.1 it is $0$ at the zero ideal and the index otherwise. The
     index (`Submodule.cardQuot`) is the same in both versions. In an infinite ring, such as the ring of integers
     of a number field, the zero ideal has index $0$ as well, so the two definitions agree on every ideal of
     such a ring. `FractionalIdeal.absNorm`, which the boxes use, is built from it.

So every constant that the definitions mention has the same type in both versions, and the same meaning on the
arguments that occur. Constants deeper down were not compared.
