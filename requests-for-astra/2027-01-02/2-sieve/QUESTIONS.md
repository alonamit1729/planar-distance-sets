# The sieve lemma: what to check

`sieve-lemma.pdf` (5 pages) contains the printed lemma, the counterexample (Proposition 1), the corrected lemma with
its proof (Theorem 2), and the change in Lemma R (Section 4). `SieveLemmaAsPrinted.lean` and
`SieveFundamentalLemma.lean` are the Lean versions. They need Mathlib v4.37.1 only, except that the first file
imports the second. `lattice-circles.pdf` is our paper that uses the lemma. It is the version that is published as
Hexagon 2612.05389, so it still has the old range.

Lean has checked Proposition 1 and Theorem 2. So the questions are about what Lean does not see.

## Q1. Is the printed lemma quoted fairly?

Iwaniec and Kowalski print it as Lemma 6.3 on p. 159 of *Analytic Number Theory* (2004). We read it as follows. The
weights depend on $\kappa$ and on the level $y$ only. The estimate is claimed for every multiplicative $g$ with
$0\le g(p)<1$ that satisfies their dimension condition (6.35), uniformly in all $z\le y$ and $K$, with an implied
constant that depends only on $\kappa$. The counterexample uses this uniformity: $K=\log D$ grows with $D$. If a fixed
$K$ was meant, the example is no longer a counterexample to the lemma, although it is still one to the lemma as we had it in Lean.

1. Is there a reading of the printed text under which the counterexample fails?
2. Is there a counterexample with $K$ bounded, for $z=D$ or for $z=D^{c}$ with some $c<1$? We have not looked for one.
3. Is the error known? We found no erratum, but we did not search beyond the book and the web.

## Q2. Is Theorem 2 what the applications need?

1. The weights depend only on $k=\lceil\kappa\rceil$ and $D$. They must not depend on $g$ or on $z$, because Lemma R is
   uniform in the set of primes $\mathcal Q$. Please check the order of the quantifiers in the Lean definition
   `FundamentalLemma`.
2. The dimension condition is assumed for $2\le w<z\le D$ and not for all $w<z$. The sign conditions are claimed only for
   $n\mid P(D)$.
3. Is the range $z^{9k+10}\le D$ far from the truth? Koukoulopoulos (Theorem 19.1) has $z^{7.6}\le D$ for $\kappa=2$, with an
   error term that depends on the constant $K$ in an unspecified way. A short proof of our statement with a larger range would
   be welcome, but nothing of ours needs it.

## Q3. The proof in words

Please referee Section 2 of the note as you would referee a paper. The Lean proof follows the same steps, but the text
was written separately, and an error in the text would be invisible to Lean.

## Q4. Lemma R

Lemma R is Lemma 2.4 of `lattice-circles.pdf`, and its proof is in the section "Proof of Lemma 2.4". It was stated for
$0<\gamma\le\frac1{20}$, and it used the printed sieve lemma with $\kappa=2$, level $D=Y^{1/10}$ and $z\le Y^{2\gamma}$.

1. With Theorem 2 the proof needs $z^{28}\le Y^{1/10}$, hence $\gamma\le\frac1{560}$. In Lean Lemma R is now
   `FibreSums.LemmaR` with this range, and it is proved from S2, S3 and S7 of our list. Is the sieve lemma used anywhere else in
   that paper in a way that the new range does not cover?
2. Theorem E of that paper (Theorem 1.1) uses Lemma R for small $\gamma$ only. Lean confirms that its statement does not change.
   Do you see another result of the paper whose statement depends on $\frac1{20}$?
3. Section 4 of the note says that Lemma R is true for all $\gamma\le\frac1{20}$, with a larger constant $C_3$. We have not
   formalized this. Is the argument complete?
