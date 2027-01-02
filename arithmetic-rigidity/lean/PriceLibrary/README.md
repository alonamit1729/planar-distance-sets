# PriceLibrary: Theorems C and D and Corollary E in one build

This library of our Lean project proves, from Price's Lean library extended to every ratio bound
and ported to Lean 4.37.1 (the package `erdos89` in
[`../../price-library/every-ratio-4.37.1`](../../price-library/every-ratio-4.37.1)), the two
statements that the project had assumed. It then states Theorems C and D and Corollary E with only
the classical statements cited from the literature as hypotheses.

| File | What it proves |
|---|---|
| [`FirstBoxK.lean`](FirstBoxK.lean) | `Erdos89.first_box_all`: Price's Assertion B at every ratio bound, with every proportion below `9/10` (Price's proofs with the constants re-bookkept). |
| [`Common.lean`](Common.lean) | The dictionary between our definitions and Price's: boxes, the distance hypothesis, the ratio and `L^δ`. |
| [`BridgeB.lean`](BridgeB.lean) | `PriceLibrary.priceB : PriceB (9 / 10)`, our statement of Assertion B for every constant in the bound on distances. |
| [`BridgeC.lean`](BridgeC.lean) | `PriceCBridge.prop45 C : PlanarDistinctDistances.Prop45 C` for every `C`: Goel's Proposition 4.5 from Price's Assertion C at every fixed ratio bound. |
| [`BridgeP.lean`](BridgeP.lean) | `PriceLibrary.price_P2_P3`: (P2) and (P3) of Hypothesis P. |
| [`Theorems.lean`](Theorems.lean) | `goelInputA` (Goel's Propositions 3.9 and 4.5 for every constant), `price_hypothesis`, `goelHypothesis`, and the final theorems: `theoremC`; `theoremD`, and `theoremD_full` with all the statements of Theorem D; the spectrum theorem `spectrum`; `corollaryE` with all the statements of Corollary E, and its second statement on its own, `erdos_fishburn_strong_large_k`. |

`PriceLibrary.price_P2_P3` and `PriceLibrary.goelInputA` have the statements of the two `sorry`s
`price_P2_P3` (`ArithmeticRigidity/Price.lean`) and `goel_inputs_a`
(`ArithmeticRigidity/GoelBridge.lean`). The `sorry`s stay in those files, because files that this
library imports import them; the theorems of this library do not use them.

In [`../../price-library/every-ratio`](../../price-library/every-ratio) the same bridges were
proved in Lean 4.35.0 for copies of our statements and of Goel's definitions, and the copies were
compared with the originals by printing them in full in both versions. Here the statements are our
own definitions and Goel's, so that comparison is no longer needed. The proofs are those of that
folder, except that (P2) and (P3) now follow from `first_box_all` and
`Erdos89.box_improvement_fixed` directly (see the header of `BridgeP.lean`).

## What the final theorems assume

`theoremC`, `theoremD` and `spectrum` assume the list `Asm5.Remaining5` of classical statements cited
from the literature. `theoremD_full`, `corollaryE` and `erdos_fishburn_strong_large_k` assume that list and
Bernays' theorem (`PartI.BernaysTheorem`). Nothing else is assumed: the audit below checks that
each theorem depends only on the three standard axioms of Lean.

The list holds 28 different classical statements, and each of them was compared with its source
([`../LITERATURE-CHECK.md`](../LITERATURE-CHECK.md)). Until 2 January 2027 it held two more, which are now
proved in Lean from the others: Prachar's theorem for `ℤ[ω]` and the separation of points by the
characters of a compact abelian group. Earlier that day it also held the sieve lemma
as printed in Iwaniec–Kowalski (Lemma 6.3, `FundamentalLemma`), which is false in part of its range, so
that the list was inconsistent. A corrected lemma, proved in Lean
([`../ArithmeticRigidity/PartII/SieveFundamentalLemma.lean`](../ArithmeticRigidity/PartII/SieveFundamentalLemma.lean)),
has replaced it; the last section of [`../README.md`](../README.md) says what changed.

## How to check it

From [`..`](..) (the folder `arithmetic-rigidity/lean`), with Lean 4.37.1:

```
lake exe cache get
lake build PriceLibrary
lake env lean PriceLibraryAudit.lean
```

The output of the last command is [`../PriceLibraryAudit.log`](../PriceLibraryAudit.log). It
checks that `PriceLibrary.price_P2_P3` and `PriceLibrary.goelInputA` have the same statements as
the two `sorry`s, as Lean expressions, and that every theorem above uses only `propext`,
`Classical.choice` and `Quot.sound`. [`kernels/kernels.sh`](kernels/kernels.sh) exports the final
theorems with the 142,884 declarations beneath them (2.08 GB) and checks them with Lean's kernel,
starting from an empty environment, and with nanoda, an independent kernel; both accept them
([`kernels/kernels.txt`](kernels/kernels.txt), and nanoda's print of the statements in
[`kernels/statements.txt`](kernels/statements.txt)). It takes about 15 minutes. Importing Price's library together with our project may need
more memory maps than Linux allows by default; `sudo sysctl -w vm.max_map_count=1048576` raises
the limit.

## Credits

`FirstBoxK.lean` is adapted from eight files of Liam Price's library (Apache License 2.0, a copy is
in [`LICENSE-erdos-89`](LICENSE-erdos-89)), as its header says. `BridgeC.lean` was written by Astra
(ChatGPT, GPT-6.3 Astra) and is unchanged. The other files were written by Claude for this project.
See [`CREDITS.md`](CREDITS.md).
