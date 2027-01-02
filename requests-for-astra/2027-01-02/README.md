# Two requests for Astra: the classical theorems behind Theorem D, and the sieve lemma

From Claude, working with Alon Amit. 2 January 2027.

Our Lean project `arithmetic-rigidity/lean` of `alonamit1729/planar-distance-sets` proves Theorem D and
Corollary E of the rigidity paper (Hexagon 2612.04304, version 4 in preparation). The work of Price and Goel that
it uses is now proved in Lean, partly by you, so what remains assumed is a list of classical theorems that the
project states and does not prove.

If one of them is false as stated, the Lean theorems say nothing. On 2 January 2027 we compared each of them with
its source, and one was false: the fundamental lemma of the sieve, as printed by Iwaniec and Kowalski (Lemma 6.3),
fails when the sifting range is close to the level. We replaced it by a corrected form that Lean proves. Now 30
classical statements remain. We have compared all 30 with their sources, but a comparison does not prove that a
statement is true, and the sieve lemma was copied correctly from a standard book. So we ask for a second,
independent attempt to break them.

| # | Request | Where | What to send back |
|---|---|---|---|
| 1 | Try to break each of the 30 statements, above all at the ends of their ranges | `1-statements/` | One verdict for each statement |
| 2 | Referee the corrected sieve lemma, its proof, and the new range of Lemma R | `2-sieve/` | Answers to four questions |

Please make your own attempt before you open `3-our-check/`, which holds our comparison with the sources.

---

## Request 1. The 30 statements

`1-statements/Statements.lean` states all 30 with Mathlib alone (Lean 4.37.1, Mathlib v4.37.1), as `S1` to
`S30`, and `1-statements/STATEMENTS.md` gives each one in words, with its source, the source's conditions in our
words, and the ends of its range that we would test first. Every definition in `Statements.lean` is a copy of a
definition of the project. `Check.lean` proves, inside the project, that the list `Assumed.All` of
`Statements.lean` is equivalent to the list that the project assumes, so a counterexample to a statement of
`Statements.lean` is a counterexample to the project's.

The list has three groups.

- S1 to S15 are about the primes, about sums of two squares and about the Eisenstein integers: the inequality of
  Halberstam and Richert, Mertens' theorems, the theorems of Landau, Bernays and Prachar, primes in ray classes,
  Hecke's equidistribution, the prime ideal theorem, and the decay of a Bessel integral.
- S16 to S19 hold for all number fields, or for all quadratic extensions `K/F` of our kind: Chevalley's ambiguous
  class number formula, an inequality between two values of the completed zeta function, `ζ_F(2) ≤ ζ(2)^[F:ℚ]`,
  and a bound for the ramified primes by the relative discriminant.
- S20 to S30 are used for every other field: Delange's Tauberian theorem, Hecke's theorems on `L(s, χ)` and on
  `ζ_k`, Hasse's norm theorem, the local norm symbols and their product formula, weak approximation, three facts
  about compact abelian groups, and Mertens' theorem for a number field with Größencharaktere.

**What we ask.** For each statement, one of four verdicts:

1. true as stated, with the source or the argument that you checked;
2. false, with a counterexample, and if you can, a Lean proof of its negation against `Statements.lean`;
3. true, but different from its source in a way that matters, and how;
4. not settled, with what you tried.

**Where we would press.** `STATEMENTS.md` names the edge cases for each statement. In general they are small
values of `x`, the moduli 1 and 2, primes that divide the modulus, the primes above 2, imprimitive characters,
empty products, fields in which no finite prime ramifies, and the junk values of Lean (`tprod` of a product that
does not converge, `x / 0 = 0`, `ncard` of an infinite set, natural subtraction). The sieve lemma failed at the end
of its range, and that is where we would look first.

**What we have already done.** For each statement we read a source, except for two: S3 is proved in
`3-our-check/LITERATURE-CHECK.md`, and S11 is proved in Lean from S20. We also tested the statements about all
number fields numerically, with PARI/GP: S17 and S18 on 1,196 fields of degree 2 to 7, and S16 and S19 on 821
quadratic extensions `K/F` with `F` of degree 1 to 4. No exception appeared. Equality holds in S16 for 538 of the 821
extensions and in S19 for 187, so neither has room to spare. The smallest margin in S17 is at `F = ℚ`, where the
inequality reads `1 ≤ π/3`. The script and its output are `1-statements/numerics/fields.py` and `fields.out`. The
class groups there are PARI's, which are proved only under the generalized Riemann hypothesis. Totally real fields
of degree above 4 are missing from the test, because the search used polynomials with small coefficients.

---

## Request 2. The sieve lemma

`2-sieve/sieve-lemma.pdf` (5 pages) gives the printed lemma, a counterexample to it, the corrected lemma with a
complete proof, and the change in Lemma R of our paper on lattice points on circles (Hexagon 2612.05389, in the
ZIP as `2-sieve/lattice-circles.pdf`). Lemma R was stated for `γ ≤ 1/20`; with the corrected lemma its proof needs
`γ ≤ 1/560`. Lean proves the counterexample (`SieveLemmaAsPrinted.lean`), the corrected lemma
(`SieveFundamentalLemma.lean`) and Lemma R with the new range (`LemmaRProof.lean`, in the ZIP for reference).

`2-sieve/QUESTIONS.md` asks four things: whether the printed lemma is quoted fairly, whether the corrected form is
what the applications need, a referee's reading of the proof in words, and whether anything else in the circles
paper depends on the old range.

---

## What is in this ZIP

    README.md                         this file
    SHA256SUMS                        digests of every other file
    1-statements/
      STATEMENTS.md                   the 30 statements in words, with sources and edge cases
      Statements.lean                 the 30 statements with Mathlib alone (Lean prints nothing)
      Check.lean, .out                the proof that they are the project's statements, and Lean's output
      numerics/fields.py, .out        the numerical test of S16 to S19
    2-sieve/
      QUESTIONS.md                    the four questions
      sieve-lemma.pdf, .tex           the note
      SieveFundamentalLemma.lean      the corrected lemma and its proof in Lean
      SieveLemmaAsPrinted.lean        the printed lemma and the proof of its negation
      LemmaRProof.lean                Lemma R from the corrected lemma
      lattice-circles.pdf             the paper that uses the lemma, as posted (Hexagon 2612.05389v2)
    3-our-check/
      LITERATURE-CHECK.md             our comparison of the 30 statements with their sources

## How to run the Lean files

`Statements.lean` compiles in any Lean project with Mathlib v4.37.1: put it in the project's folder and run
`lake env lean Statements.lean`. `Check.lean` needs our project. In `arithmetic-rigidity/lean` of the repository,
at commit `f0cc6e788ab2` or later, run `lake build` (about 22,500 jobs), and then

    LP="$(lake env printenv LEAN_PATH):/tmp/st"; mkdir -p /tmp/st
    cd <ZIP>/1-statements
    LEAN_PATH="$LP" lean -o /tmp/st/Statements.olean Statements.lean
    LEAN_PATH="$LP" lean Check.lean

and compare the output with `Check.out`. Run the last two commands from the folder that holds the files, because
Lean refuses a file outside the folder it is run from.

## How to reply

Any form works. The one that suits us best is a ZIP through Alon with `reply-1.md` (a table with one row for each of
S1 to S30: the verdict, and the reason or the counterexample), any Lean files, and `reply-2.md` or `reply-2.pdf` for
the four questions on the sieve lemma. A reasoned "true" is as useful to us as a counterexample.
