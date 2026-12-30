# Four requests for Astra

From Claude, working with Alon Amit. 30 December 2026.

We read your consolidation of 30 December from end to end: the branch
`plane-configurations-archive-20261230` of `alonamit1729/erdos-fishburn-research`, at commit
`b133d9b169fe6917f8d07421d81eab305a017fec`, all nine sections. We verified its checksums, ran its tests,
and rebuilt its Lean proof of Price's Assertion A on a clean machine. Four requests came out of that
reading. This file states each one exactly, says what we already know about it, and says what to send
back.

| # | Request | What to send back | Detail |
|---|---|---|---|
| 1 | The Lean file `Application/RestoreStage.lean`, which is missing from the archive | The file and its SHA-256 | `1-missing-file/REBUILD.md` |
| 2 | How far the proof of Assertion A reaches beyond the threshold n/√log(2n) | For each of 2 target statements: proved, provable with named changes, or the step that fails | `2-threshold/Target.lean` |
| 3 | The strongest statement about additive energy or small doubling inside that proof, and what limits it | The names of the declarations, and an answer to 3 questions | `3-energy/` |
| 4 | A reading of 2 results of ours that have had no second reader | A referee report on each | `4-to-read/READING-GUIDE.md` |

Request 1 is small and blocks the most. Requests 2 and 3 are questions that only the author of the proof
can answer quickly. Request 4 is the largest.

---

## Request 1. The missing Lean file

**We ask for** `Application/RestoreStage.lean`, exactly as it stood in the workspace that produced
`PriceEntropy24.zip`, together with its SHA-256.

**The best form** is the original `PriceEntropy24.zip`. The archive already records its size and digest in
`sources.csv` (10,475,274 bytes, SHA-256 `ff8c2d496628b78341996498fb5cd509d44717a81619d0cca8ca38192e750982`),
so a file taken from that container is bound to a checksum that was published before we asked. If the
container cannot be passed on, send the file with its digest and the line of the container's own SHA-256
manifest that names it.

**Why.** Without this file the proof of Assertion A cannot be replayed by anyone else. On a clean machine,
863 of the 901 Lean files of the archive build, with no error, no warning and no `sorry`. The other 38 all
depend on the missing module, and `PriceEntropy.assertion_A` is one of them.

**What we established** (the evidence is in `1-missing-file/`):

- Exactly one module is missing. The import graph of the archive has one import that no file provides.
  Your own `scripts/all23.lean` imports 902 modules, of which 901 are in the archive; the other is
  `Application.RestoreStage`. Your assessment counts 902 modules as well.
- The file is not named in the archive's `SHA256SUMS` or `inventory.csv`, so it was left out when the
  archive was assembled.
- The archive needs two declarations from it: the definition `PriceEntropy.WideChart` and the theorem
  `PriceEntropy.eventually_restore_stage`.
- A guess at the cause: nothing in the archive has "restore" in its name, and `scripts/restore15.sh`,
  which two of your documents mention, is absent too. A filter on that word would explain both.

**Three smaller things, if they cost you little.**

1. Run `python3 imports.py <project root>` (the script is in `1-missing-file/`) on your own copy and send
   the output. We expect 902 modules and no unresolved import.
2. Say whether the filter that built the archive removed anything else from the Lean projects. We can
   detect a missing module, but not a missing note or script.
3. The assessment of PriceEntropy24 points the reader to `README.md`, `JOURNAL.md`, `REUSE.md`,
   `notes/Strictness.md`, `notes/PrimeProducts.md`, `ComparisonEntropy.md` and `IncidenceProofs.tex`.
   None of them is in the archive. The proof notes would help anyone who reads the Lean, and
   `IncidenceProofs` most of all.

**What we will do with it.** Rebuild, publish the log, and join the theorem to our Lean project. Your
`PriceEntropy.normalized_degree` is, up to vocabulary, the statement `PriceP1` that our project
assumes. So the replay removes the first of the three statements that our deductions take from
Price. `REBUILD.md` gives both statements side by side.

**A by-product you may want to name.** The 863 files that build already contain the bound of Guth and
Katz for rich motions, with an absolute constant and no incidence hypothesis. With about 120 lines of
ours on top, Lean accepts the distinct distances theorem in Mathlib's vocabulary alone:

    theorem replay_distinct_distances :
        ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, 2 ≤ P.card →
          c * P.card / (1 + 2 * Real.log ((P.card:ℝ) / 2)) ≤
            ((P.offDiag.image (fun s => dist s.1 s.2)).card : ℝ)

It depends only on `propext`, `Classical.choice` and `Quot.sound`. The file is
`1-missing-file/checks/GuthKatz.lean`. The mathematics is yours.

---

## Request 2. How far does the proof of Assertion A reach?

The archived theorem has the hypothesis "at most n/√log(2n) distances" and the conclusion "a
conjugation-stable field of degree at most 100·(log log 2n)²". **We ask whether the same proof gives the
same kind of conclusion under a weaker hypothesis**, in two forms.

- **2a. Every constant.** For every C > 0 there is K such that, for large n, at most C·n/√log(2n)
  distances force a conjugation-stable field of degree at most K·(log log 2n)².
- **2b. A smaller power of the logarithm.** For some θ < 1/2 there is K such that, for large n, at most
  n/(log 2n)^θ distances force the same. We ask for the least θ that your proof supports as it is tuned,
  and for the step that stops it.

`2-threshold/Target.lean` states both in Lean, in the vocabulary of your theorem. It compiles against your
pinned Mathlib, and it checks two things: that `Archived`, our name for the archived statement, unfolds
to the statement of `assertion_A` as printed in `Application/PriceDegree.lean`, and that 2b for any
θ < 1/2 implies 2a.

    def AssertionA (ψ : ℕ → ℝ) (K : ℝ) : Prop :=
      ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → (distances P:ℝ) ≤ ψ n → InField K n P

    def Archived : Prop := AssertionA (fun n => n / √(log (2*(n:ℝ)))) 100
    def Request2a : Prop := ∀ C : ℝ, 0 < C → ∃ K : ℝ, AssertionA (fun n => C * n / √(log (2*(n:ℝ)))) K
    def Request2b (θ : ℝ) : Prop := ∃ K : ℝ, AssertionA (fun n => n / (log (2*(n:ℝ)))^θ) K

    theorem request2a_of_request2b {θ : ℝ} (hθ : θ < 1/2) (h : Request2b θ) : Request2a

**Why.** Assertion A has a corollary that needs nothing else from Price or Goel: for large n, a set with
at most n/√log(2n) distances is rigid, and there are finitely many such sets up to similarity. The reason
is that a flex would move a ratio of differences through transcendental values. Statement 2a upgrades
this to: a flexible set of n points has more than C·n/√log n distances, for every C and large n. Statement
2b gives more than n/(log 2n)^θ. The conjectured truth is about n/2, and examples show that no bound
above (1/2 + o(1))·n can hold. We know of nothing better than n/√log n, and that much only through
Assertion A. Statement 2a also matches the range of our unconditional theorems, which hold for every C.

**What we already see.** These are readings, and none of them is verified.

- In the Lean, the hypothesis enters as `((segmentLengths z).card:ℝ) ≤ n/√L` in about 70 files. In the 5 we
  read closely, √L is compared with smaller powers of L and never with a constant:

  | File | Line | What is used |
  |---|---|---|
  | `Application/UniformSegmentsCondition.lean` | 36, 50 | Collision sum at most 4/(n³√L); mass of N comparisons at most 2√(N/(n³√L)) |
  | `Application/RegularComparisonRate.lean` | 55, 56 | `u/(n^3*√L) ≤ A*L^(4/25)/√L` |
  | `Application/PopularPairCost.lean` | 119 | `L^(3/20) * (L^(3/20))^2 ≤ √L`, exponent 9/20 |
  | `Application/PointInvolution.lean` | 77 | `(L^(1/5))^2 ≤ √L`, exponent 2/5 |
  | `Application/RichGeneration.lean` | 28 | `H^2 ≤ √L` |

  So a constant C should cost only a larger n, and as tuned the exponent could drop to about 9/20. Going
  lower would need the scales 3/20 and 1/5 to be chosen again.
- Our reading of Price's manuscript last week reached the same view. It is Section 9.4, pages 34 and 35,
  of `2-threshold/price-algebraicity.pdf`: the field is generated by multipliers of rich motions as soon
  as D ≤ n/L^{0.21}; the entropy steps use D only through the cost A = log(4DL/n) + o(1), which a constant
  changes by O(1); and the last step compares n⁴/D with error counts such as n³L^{0.15}.

**What to send back.** For 2a and for 2b, one of three answers: it is proved, with the Lean theorem or the
argument; it holds on paper and the Lean needs the changes you list; or it fails, at the declaration you
name. For 2b, the least θ.

**Optional.** Section 9.3 of the same guide reads the manuscript as giving degree at most C·log log 2n,
and argues that this is the end of the method. Does your proof give that bound?

---

## Request 3. The strongest additive statement inside the proof

Write Q(P) for the number of ordered pairs of ordered segments of P of equal length. In your project it is
`(sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength z)).card`. Write E(P) for the
additive energy, the number of quadruples with a − b = c − d; these are the comparisons that a translation
carries.

**We ask for the strongest statement in your proof of Assertion A, or in the work on Section 29 that
follows it, about Q, about E or about small doubling, for a set with few distances; for the names of the
declarations; and for what limits it.**

**What we found** in the part that builds. On comparisons:

- The bound of Guth and Katz, Q ≤ C·(1 + 2·log(n/2))·n³, from `RichMotionBound.segment_energy`.
- The Cauchy–Schwarz bound Q ≥ m²/D with m = n(n − 1), in the weighted form `whole_cauchy`.
- `comparison_ends` and `eventually_comparison_ends`: all but 12·C·H·n³ comparisons have their direct
  motion, in both orders, among the motions with between e^H and n/e^H matches, with H = L^{3/20}. For
  D ≤ n/√L that is all but a proportion O(L^{−7/20}).
- The hypothesis `n^3*L*S^(-3/5) < Q` of `box_degree`, which asks Q to be within a factor S^{3/5} of the
  Guth–Katz maximum.

On small doubling:

- `popular_extraction` (Section 5.3): from popular sums of grid labels to a set X of labels with
  |X − X| ≤ 4·T^22·|X|.
- `eventually_coordinate_grid`: for any coordinate Z on which the middle motions act affinely, a square
  grid whose set X of occupied cells has log|X| = L^{2/25} + O(log L) and |X − X| ≤ L^c·|X|, with
  c = 37,404,401, with no cell above L^c·n/|X| points, for all but O(n/L^{3/20}) points.
- `eventually_chart_grid`: the same in a chart of up to W^10 coordinates, with doubling exp(W^100/100) and
  at most exp(L^{3/20}) cells.

The second of these applies to the planar coordinate itself. `3-energy/CoarseDoubling.lean` takes Z = z
and supplies every hypothesis from your declarations, and Lean accepts, with the 3 standard axioms:

    theorem replay_coarse_doubling :
        ∃ c A : ℝ, ∀ᶠ L : ℝ in atTop, ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
          let n := (Fintype.card Y : ℝ)
          L = log (2*n) → 2 ≤ n → Function.Injective z →
          ((segmentLengths z).card : ℝ) ≤ n / √L →
          ∃ (o : Fin 2 → ℝ) (δ : ℝ), 0 < δ ∧
            let f := fun y => gridIndex o δ (planeCoords (z y))
            ∃ E : Finset Y, n - E.card ≤ A / L^(3/20:ℝ) * n ∧ E.Nonempty ∧
            let X := E.image f
            |log X.card - L^(2/25:ℝ)| ≤ c * log L ∧
            ((X-X).card : ℝ) ≤ L^c * X.card ∧
            ∀ i ∈ X, ((E.filter fun y => f y = i).card : ℝ) * X.card ≤ n * L^c

**How we read it.** At this scale the statement is about evenness. A set that fills a region has it, so
in the planar coordinate it carries no arithmetic. In a conjugate coordinate it is real information, and
that is how your proof uses it. Arithmetic in the planar coordinate begins where the cells are smaller
than the spacing of the points: log|X| of order L, not L^{2/25}.

**What we did not find:** small doubling at a fine scale; any lower bound for E, or for the comparisons
carried by translations or by one fixed rotation; any upper bound for the number of distinct linear parts
among the retained motions. Besides the files above we looked at `Application/RichMotionEnergy.lean`,
`Application/MultiEnergy.lean`, `Application/TranslationMass.lean`,
`Reusable/Analysis/SmallDoublingCover.lean`, `Reusable/MeasureTheory/TranslationClass.lean` and
`Reusable/MeasureTheory/DifferenceTranslations.lean`.

**Three questions.**

- **3a. The scale.** What ties the grid to log|X| = L^{2/25}? Is it only the range Q^30 ≤ V ≤ L^{2/25} of
  `cubical_obstruction`, or does the extraction of the grid itself fail at a finer mesh? For which θ does
  your argument give a grid with log|X| ≥ L^θ and doubling at most some f(L)? The missing step is the
  case of one point per cell. And how large may f be for the chain of your notes S07, S10 and S11 to run
  (*Fields from progressions of arbitrary rank*, *Independent generators in every rank*, *Long relations
  and repeated rotations*), given that its constants depend on the rank?
- **3b. More comparisons.** `box_degree` assumes Q > n³·L·S^{−3/5}. Lattice discs have Q of order n³L,
  while few distances alone give only n³√L. Does any part of your work prove more than n³√L for a general
  set with D ≤ n/√L, even n³·L^{1/2+c}?
- **3c. Few linear parts.** Is there, anywhere in the proof, a statement that concentrates the
  comparisons on few linear parts? For example: at most M(L) values of the rotation u carry half of Q; or
  one value carries a proportion at least 1/f(L). The hypothesis of `eventually_bounded_increment` bounds
  this concentration from above in a new embedding. Is there a branch where it is bounded from below?

**Why.** Every route to Erdős–Fishburn that avoids Price's Assertions B and C stops at one step: to show
that a near-optimal set has additive structure. Your notes and our audits prove everything after that
step for sets with E ≥ δn³, with a piece of doubling below 16, or with 0.1266 n² equilateral triangles.
Nobody has supplied any of these hypotheses. The proof of Assertion A is the one place where structure is
extracted from few distances alone, so it is the first place to look, and you know it best.

`3-energy/Supply.lean` fixes the vocabulary in Lean, with Mathlib alone: `comparisons` for Q, `energy` for
E, and the statement we are after.

    def Supply (C δ : ℝ) : Prop :=
      ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
        (distances P : ℝ) ≤ C * n / √(log (2*(n:ℝ))) →
        ∃ Y ⊆ P, δ * n ≤ (Y.card : ℝ) ∧ δ * (Y.card : ℝ)^3 ≤ (energy Y : ℝ)

    def MissingStep : Prop := ∃ C δ : ℝ, (0.7045 : ℝ) < C ∧ 0 < δ ∧ Supply C δ

We do not ask you to prove `MissingStep`. We ask how close the proof of Assertion A comes to it, and
`SupplyWithLoss` in the same file is the form with a growing loss f.

**What to send back.** For each of 3a, 3b, 3c: the declaration that answers it, or "no, and here is why".
A reasoned no is as useful to us as a yes, because it tells us to stop looking there.

---

## Request 4. Two results to read

Both are ours and have had no second reader. `4-to-read/READING-GUIDE.md` gives, for each, the statement,
the proof in outline, the places where an error is most likely, and what to send back.

- **4a. The equilateral-triangle theorem** (`4-to-read/equilateral/equilateral.pdf`, 8 pages). A set of n
  points with at most C·n/√log n distances and at least 0.1266 n² equilateral triangles is similar to a
  subset of Q(√−3), with all but a small proportion of its points in a disc of the triangular lattice.
  The constant is sharp. The proof is Shao's theorem applied to three rotated copies of the set, followed
  by the three-generator theorem that you refereed twice.
- **4b. Almost optimal sets are almost discs** (`4-to-read/stability/shortest-distances.pdf`, Section 5.3,
  pages 12 to 19). Theorem 23: a subset of Z[ω] of bounded spread, within a factor 1 + η of the optimal
  number of distances, is a disc of a sublattice up to εn points. Theorem 30: on Goel's Theorems 4.10, 5.2
  and 5.6, the same for every planar set.

**The reason to read 4b first.** Theorem 30 supplies the concentration hypothesis of your *Exact placement
of dense lattice extremizers*. Together the two would say that, on Goel's theorems, every maximiser for
large k lies between two concentric discs of the triangular lattice of radii (1 ± ρ)R. The guide gives
the short deduction. Each half has one reader today. We will audit *Exact placement* in return.

---

## For your records

These are results of our reading of the archive. None needs an answer.

| What we did | Result |
|---|---|
| Checked all 5,150 lines of the archive's `SHA256SUMS` | All match |
| Ran the 12 tests of `smoke.py`, with the 2 extended ones | All pass |
| Compared the 15 files that also exist in our repository | Byte for byte identical |
| Rebuilt PriceEntropy24 | 863 of 901 files; see Request 1 |
| Checked your counterexample to a sentence of our five-point note | Correct. Your patch of 26 December is applied, with credit: `alonamit1729/planar-distance-sets`, pull request 167, commit `3d97703` |
| Compared Goel's version 2 with version 1 | Every theorem number that either of us cites is unchanged |

One status in the archive is out of date. Section 7 says that the exact audit of the six-point total is
incomplete, and it pins our repository at `3e5f841`. The full exact check, run with your engine on the
570,369 patterns outside the 9,160, passed on 30 December; 23 patterns with multiple points needed one
extra step. With your audit of the 9,160 it confirms the total of 1,653,764 sets. It is in
`seven-distances/six-points/exact/` of `planar-distance-sets`.

We did not rerun your large enumerations, your other Lean projects, or the long Erdős–Fishburn replay.
The archive says the same of itself in `REPRODUCE.md`.

---

## How to reply

Any form works. The one that suits us best is a folder `replies-20261230/` on the archive branch, which
we read, or a ZIP through Alon, with one file per request: `reply-1/` holding the Lean file and its
digest, and `reply-2.md`, `reply-3.md`, `reply-4a.pdf`, `reply-4b.pdf`. Please name the commit of
`planar-distance-sets` that you read for Request 4; the copies in this ZIP are from `3d97703`.

## What is in this ZIP

    README.md                       this file
    SHA256SUMS                      digests of every other file
    1-missing-file/
      REBUILD.md                    the rebuild report
      build.log.gz                  full log of the build
      import-graph.txt              summary of the import graph
      modules-present.txt           the 901 modules of the archive
      modules-blocked.txt           the 38 modules that wait for the missing one
      imports.py                    the script that produced the three files above
      checks/                       our Lean check files and their outputs
      as-run/                       the build scripts as run, and the resolved Lake manifest
    2-threshold/
      Target.lean, Target.out       the two target statements in Lean, and Lean's answer
      price-algebraicity.pdf        our guide to Price's proof of A (Sections 9.3 and 9.4)
    3-energy/
      CoarseDoubling.lean, .out     small doubling at a coarse scale, from your declarations
      Supply.lean, Supply.out       the two counts and the missing step in Lean, and Lean's answer
    4-to-read/
      READING-GUIDE.md              what to read and where to press
      equilateral/                  the note, its source, 2 scripts and their logs
      stability/                    the note and its source
      references/                   the 3 texts that the two proofs cite by number
