# Hypothesis P from Price's Lean library: (P2) and (P3)

Our paper *Arithmetic rigidity of planar sets with few distinct distances*
([Hexagon 2612.04304](https://hexagonmath.org/2612.04304)) assumes Hypothesis P, three statements read from Price's
manuscript [Hexagon 2612.03581v1](https://hexagonmath.org/2612.03581v1). In our Lean project ([`../lean`](../lean))
they are `PriceP1`, `PriceP2` and `PriceP3` of
[`ArithmeticRigidity/Price.lean`](../lean/ArithmeticRigidity/Price.lean). `PriceP1` (Assertion A) is a theorem
there, from ChatGPT's Lean proof of Assertion A. The other two form the statement `price_P2_P3`, which is still a
`sorry` there.

**This folder proves `price_P2_P3`, word for word,** from Liam Price's own Lean library
[erdos-89](https://github.com/Leeham06972452/erdos-89) (commit `67b7fdf2b2a0d928684fc9c16f3d07635a594814`, Lean and
Mathlib 4.35.0), with $\delta_0 = 10^{-14}$, the constant `exponent` of that library:

```lean
theorem price_P2_P3 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ PriceP2 δ₀ ∧ PriceP3 δ₀
```

The proof depends only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and two
independent kernels accept the 102,886 declarations beneath it (`kernels/`). So every statement of Hypothesis P is
now proved in Lean, and Theorem C of the paper (rigidity below $0.9\,c_\square$, `Asm5.theoremC_of_literature`)
follows in Lean from the cited results collected in `Remaining5`. These are 28 different classical statements, and
each of them was compared with its source ([`../lean/LITERATURE-CHECK.md`](../lean/LITERATURE-CHECK.md)); two more,
which are now proved in Lean from the others, left the list on 2 January 2027. Until that day the list also held the sieve lemma as printed in Iwaniec–Kowalski (Lemma 6.3), which is false in part of its
range; a corrected lemma, proved in Lean, has replaced it. One step is not done by Lean itself: our project (Lean
4.37.1) cannot import Price's library (Lean 4.35.0), so the statement is copied, and the definitions it uses are
compared, printed in full, in the two versions (`explicit/`). Nobody has read these proofs as mathematics; the
kernels check them. Since 2 January 2027 that step is gone: the library extended to every ratio bound, ported to
Lean 4.37.1 in [`every-ratio-4.37.1/`](every-ratio-4.37.1), proves the same statement inside our project
(`PriceLibrary.price_P2_P3`, in [`../lean/PriceLibrary/`](../lean/PriceLibrary)).

## What Price's library proves, and what we changed

Price's library proves the distinct distances theorem (`Erdos89.erdos_89`) through four assertions. It measures a
set by `ratio P` $= D(P)\sqrt{\log 2n}/n$. Two of its assertions are recorded with weaker constants than our
(P2) and (P3) need.

* Its Assertion B, `first_box_finite`, puts $1/80$ of the points of a set with ratio at most $1/4$ in a box of
  parameter $L^\delta$ and degree at most $100W^2$. Our (P2) asks for every proportion below $0.9$ at every ratio
  below $1$.
* Its Assertion C, `box_improvement`, is stated for sets with ratio at most $1/2$. Our (P3) asks for every ratio
  below $1$.

In both cases the proofs give more than the statements record. [`PriceBridge/Theta.lean`](PriceBridge/Theta.lean)
and [`PriceBridge/FirstBoxTheta.lean`](PriceBridge/FirstBoxTheta.lean) copy the proofs and replace each recorded
constant by the bound that its inputs already prove. Every changed lemma keeps its name with a suffix (`_theta`,
`_hon` or a prime), and the header of each file lists the changes. No definition of the library is changed, and the
library itself is used unmodified.

* For C, the proof passes to a subset $V$ that misses at most $e^{-dt}$ of the points and needs `ratio V ≤ 1`. The
  library gets this from `ratio P ≤ 1/2` and $|P| \le 2|V|$; at ratio $\theta < 1$ it follows from
  $|V| \ge \theta |P|$, which holds for all large $t$. The loss stays $1/t^4$.
* For B, the $1/80$ is $1/4$ (two halvings in the height reduction) times $1/20$ (the passage from many pairs to
  many points, with a margin of one half, a density constant $2$ and a kept proportion $1/5$). All of it is
  bookkeeping except one Markov cut: the pairs with more than $0.02X$ fringe marks are discarded, while the average
  number of fringe marks is about $0.002X$, so at most one tenth of the pairs is lost. That is where $9/10$ comes
  from: `Erdos89.first_box_theta` gives every proportion $c_0 < 9/10$ at every ratio $\theta < 1$, with a box of
  parameter $e^{\delta W} = L^\delta$ for every $0 < \delta \le 0.01$.

## Files

| file | what it is |
|---|---|
| [`PriceBridge/Statement.lean`](PriceBridge/Statement.lean) | The 15 definitions that (P2) and (P3) use, copied line for line, with their docstrings, from our [`Defs.lean`](../lean/ArithmeticRigidity/Defs.lean) and [`Price.lean`](../lean/ArithmeticRigidity/Price.lean). It imports Mathlib and nothing of Price's library. |
| [`PriceBridge/Theta.lean`](PriceBridge/Theta.lean) | `Erdos89.box_improvement_theta`: Price's Assertion C at every ratio $\theta < 1$ (adapted from `Erdos89/BoxImprovement.lean`). |
| [`PriceBridge/Bridge.lean`](PriceBridge/Bridge.lean) | The dictionary between the two vocabularies, and `priceP3 : PriceP3 exponent`. |
| [`PriceBridge/FirstBoxTheta.lean`](PriceBridge/FirstBoxTheta.lean) | `Erdos89.first_box_theta`: Price's Assertion B at every ratio $\theta < 1$ with every proportion below $9/10$ (adapted from 8 files of the library, listed in its header). |
| [`PriceBridge/BridgeP2.lean`](PriceBridge/BridgeP2.lean) | `priceP2 : PriceP2 exponent` and `price_P2_P3`. |
| [`check.sh`](check.sh), [`logs/`](logs) | The script that compiles the five files and prints the axioms of the main theorems, and its output. |
| [`kernels/`](kernels) | The check by two kernels: the script, the configuration of nanoda, our output (`kernels.txt`) and nanoda's print of the main statements (`pp.txt`). |
| [`explicit/`](explicit) | The 15 definitions printed with every implicit argument, instance and universe (`pp.all`), in Lean 4.35.0 from `Statement.lean` and in Lean 4.37.1 from our project, and the difference. |
| [`LICENSE-erdos-89`](LICENSE-erdos-89) | The license of Price's repository (Apache 2.0), which covers the adapted files. |
| [`every-ratio/`](every-ratio) | Price's library extended to every ratio bound, and from it our `PriceB (9/10)` and Goel's `Prop45 C` for every `C`, which give `GoelInputA` (added 2 January 2027; its own README). |
| [`every-ratio-4.37.1/`](every-ratio-4.37.1) | The library of `every-ratio/` ported to Lean 4.37.1, a package of our Lean project, whose library `PriceLibrary` proves `price_P2_P3` and `GoelInputA` there with no step between two versions of Lean (added 2 January 2027; its own README). |

## How the two statements are matched

`Statement.lean` is a copy of our definitions, so the statement proved here is the statement of our project in
Lean 4.35.0. The two printouts in `explicit/` have 4,347 lines each and agree except in four lines
([`explicit/diff.txt`](explicit/diff.txt)). In each of them Lean names an auxiliary proof after the first
declaration that needed it: a proof of `Nat.AtLeastTwo (1+1)` or of `Nat.AtLeastTwo (99+1)`, for the numerals $2$
and $100$. The files `explicit/aux-*.txt` show that the proofs with different names have the same statement, and
since they are proofs of a proposition, which one is used does not matter.

The two vocabularies differ only in form, and `Bridge.lean` converts between them. Price's `ratio P ≤ θ` is our
`FewDistances θ P` for $n \ge 1$; his box parameter $e^{\delta W}$ is our $L^\delta$; his field of a box is a
`Subfield ℂ` with a `NumberField` instance, ours an `IntermediateField ℚ ℂ` of finite dimension, with the same
carrier, degree, discriminant, ring of integers, fractional ideals, embeddings and norms. The hypothesis of (P2)
that $P$ lies in a number field of degree at most $100W^2$ is not used: Price's library finds the field itself.

## How to check

1. Clone [erdos-89](https://github.com/Leeham06972452/erdos-89), check out commit `67b7fdf`, and run
   `lake exe cache get && lake build` in it (about 30 minutes on 4 cores, and 8 GB of disk for Mathlib).
2. In this folder, run `./check.sh /path/to/erdos-89` with Lean 4.35.0 (with elan, the file `lean-toolchain`
   here selects it). It compiles the five files in about 30 seconds and prints the axioms of `priceP2`, `priceP3`,
   `price_P2_P3`, `first_box_theta` and `box_improvement_theta`; our output is in `logs/`.
3. For the two kernels, run `kernels/run.sh /path/to/erdos-89 /path/to/scratch`. It exports the declarations
   beneath the main theorems (about 1 GB) and checks them with Lean's kernel (`leanchecker`) and with nanoda, an
   independent kernel; both ship with the Lean 4.35.0 toolchain used here. It takes about 8 minutes.
4. To repeat the comparison, run `lean explicit/Print435.lean` here with `LEAN_PATH` as in `check.sh`, and
   `lake env lean ../price-library/explicit/Print4371.lean` in `../lean` after building our project.

## What is not covered

* Sets with ratio $1$ or more. Goel's route to the rigidity theorem at $c_\square$ (Theorem D) and to Corollary E in
  full needs Price's Assertions B and C for every constant $C \ge 1$ in the bound on distances (Goel's
  Propositions 3.9 and 4.5, `GoelInputA` in our project). Price's library states them for ratios at most $1/4$
  and $1/2$, and this folder lifts them only to ratios below $1$. The subfolder [`every-ratio/`](every-ratio)
  extends the library itself to every ratio bound and proves both: our `PriceB (9/10)`, which gives Goel's
  Proposition 3.9 for every constant, and his Proposition 4.5 for every constant.
* The step between the two versions of Lean, described above, for the files of this folder;
  [`every-ratio-4.37.1/`](every-ratio-4.37.1) removes it.

## License

`PriceBridge/Theta.lean` and `PriceBridge/FirstBoxTheta.lean` are adapted from Price's repository, which is licensed
under the Apache License 2.0 (copy in [`LICENSE-erdos-89`](LICENSE-erdos-89)); their headers say what was changed.
The other files are ours.
