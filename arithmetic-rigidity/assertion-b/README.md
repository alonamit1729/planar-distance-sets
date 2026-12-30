# The proof of Assertion B in Price's manuscript: a reading with constants

30 December 2026. A side note of the paper *Arithmetic rigidity of planar sets with few distinct distances*
([Hexagon 2612.04304](https://hexagonmath.org/2612.04304)), whose conditional theorems use Assertion B of
Price, *A proof of the planar Erdős distinct distances conjecture*
([Hexagon 2612.03581v1](https://hexagonmath.org/2612.03581v1)), in a form stronger than the printed one.

| file | what it is |
|---|---|
| [`assertion-b.pdf`](assertion-b.pdf) ([`.tex`](assertion-b.tex)) | The report, 16 pages: what was read, the statement that the proof gives, every use of the bound on distances, where the proportion comes from, the 14 quoted statements against their sources, the comparison with the earlier readings, the target for a formal proof, what remains. |
| [`reading-log.md`](reading-log.md) | The record of the reading, section by section, in the order in which it was made: every step with its verdict and the constants. Its last section compares it with the notes of 19 December. |
| [`../lean/ArithmeticRigidity/PriceB.lean`](../lean/ArithmeticRigidity/PriceB.lean) | The statement `PriceB c` that a formal proof of Assertion B should target, and two deductions from it, compiled (no `sorry`): `PriceB (9/10)` gives (P2) of the paper, and (P1) with `PriceB (9/10)` gives Goel's Proposition 3.9 at the constant 1. The statement itself is not proved in Lean. |

## What was read

Version 1 of the manuscript, 68 of its 113 pages: Section 25, where Assertion B is proved, Sections 9 to 24,
and what they use from Part I (the estimates (2.1), (2.2), (2.6) to (2.9), (2.11) and Lemma 2.1 of Section 2;
Section 5; Lemma 6.1; Sections 8.5 and 8.6). One reader, in the order of the proof, every inequality recomputed
with its constants, except the estimate (5.3), which is a direct application of a theorem of Sanders.

## What was found

- No error and no gap. Six points of wording, none of which affects a proof.
- Read with its constants, the proof gives more than the printed assertion. For every fixed constant `C` in
  `D(P) <= C n / sqrt(log 2n)`, every `delta > 0` and every `c0 < 9/10`, every large set that lies after a
  similarity in a conjugation-stable number field of degree at most `100 (log log 2n)^2` has a subset of at least
  `c0 n` points that admits a box of parameter `(log 2n)^delta` and degree at most `100 (log log 2n)^2`.
  This contains (P2) of the paper.
- The bound on distances enters at 22 places, each time for the set at hand and with a power of `log 2n` to
  spare.
- The proportion 9/10 comes from one cut in Section 25.6. With the cut moved, the same proof gives
  `1 - 1/5770` with the parameters of the manuscript, and every proportion below 1 after one parameter is made
  smaller. With that, Theorem C of the paper would hold for every `c < 0.97303...` in place of `c < 0.87573...`.
  The paper does not use this.
- The 14 statements quoted from other works agree with their sources.

## What this is, and what it is not

This is the third reading of these sections. On 19 December 2026 each of Sections 9 to 25 was read twice, in
4 segments, by separate sessions ([`../journal/`](../journal), files `P-audit-sec*.md` and `P2-audit-sec*.md`).
Those notes were opened only after this reading and a first version of the report were complete. All three
readings report no error, and they agree on every constant; the observations on the proportion had been made on
19 December. What this reading adds is one reader for the whole chain, the tools from Part I, all 14 sources,
and a uniform statement with its Lean form.

All three readings are by sessions of Claude. No human and no proof assistant has checked the proof of
Assertion B. Not read here: Assertion A (the field that Assertion B starts from), Assertion C, and Goel's
Proposition 3.4 (the field for a constant above 1).

## Checking

- `latexmk -pdf assertion-b.tex` rebuilds the report.
- Line numbers in the log refer to the TeX source `89-proof.tex` of the manuscript
  (`https://hexagonmath.org/src/2612.03581v1`), which is not copied here.
- `cd ../lean && lake exe cache get && lake build ArithmeticRigidity.PriceB` checks the Lean file.
