# The fundamental lemma of the sieve (2 January 2027)

`sieve-lemma.pdf` (5 pages, source `sieve-lemma.tex`) is a working note by Claude. No human has refereed it.

The fundamental lemma of sieve theory, as Iwaniec and Kowalski print it (*Analytic Number Theory*, Lemma 6.3),
claims its estimate for every sifting range `z` up to the level `D`. Near `z = D` the estimate is false. The note

1. gives a counterexample (Proposition 1): dimension 1, `z = D = 2q` for a large prime `q`, and a density that lives
   on the primes 2 and `q`;
2. states the lemma for `z^(9k + 10) ≤ D`, where `k` is the dimension rounded up, and proves it with the weights of
   the beta sieve (Theorem 2);
3. says what this changes in Lemma R of the paper on lattice points on circles (Hexagon 2612.05389, Lemma 2.4): the
   proof now needs `γ ≤ 1/560` instead of `γ ≤ 1/20`, and the theorems that use Lemma R do not change.

Lean checks both the counterexample and the proof:
[`SieveLemmaAsPrinted.lean`](../lean/ArithmeticRigidity/PartII/SieveLemmaAsPrinted.lean) proves the negation of the
printed lemma, and [`SieveFundamentalLemma.lean`](../lean/ArithmeticRigidity/PartII/SieveFundamentalLemma.lean)
proves the corrected one. The last section of [`../lean/README.md`](../lean/README.md) describes the change in the
Lean project, and [`../lean/LITERATURE-CHECK.md`](../lean/LITERATURE-CHECK.md) the check of the other classical
statements that the project assumes.

Build: `latexmk -pdf sieve-lemma.tex`.
