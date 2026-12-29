# Any number of generators

Working note, 28 December 2026 (Alon Amit and Claude), not refereed: `every-rank.pdf`, `every-rank.tex`.

The target (Problem 8 of [`../equilateral`](../equilateral)): a set with C n/√(log n) distances, a piece of
which lies in a progression with r generators and volume O(n), lies in a number field. Proved for r ≤ 3
([`../three-generators`](../three-generators)), in a weaker form for r = 4
([`../four-generators`](../four-generators)). This note says what can be proved for every r and where the
argument stops.

| result | where |
|---|---|
| few distances in a dense subset of a box force many pairs of perpendicular vectors: P ≥ (\|Y\|−1)²/D(Y) − 2\|B*\| | Lemma 1 |
| P is at most the number of pairs of parallel vectors | Lemma 2 |
| if no two vectors of the progression have an irrational real ratio, and the box has three long sides, every dense subset has at least c n distances | Theorem 3 |
| every vector has perpendicular partners in dimension ≥ r/2 exactly when the generators span c·K, K a number field of degree r stable under conjugation (not necessarily CM from r = 4 on; corrected 29 December, the first version said r = 6) | Theorem 4, Corollary 5, Remark 6 |

Added 29 December 2026: ChatGPT (Astra) answered Problem 7 for boxes with comparable sides in Sections 1 to 3 of
[`../two-factorizations/archive/Independent-generators.pdf`](../two-factorizations/archive/Independent-generators.pdf);
we checked that argument (Section 5 of the note, with one step completed).

Not proved here (Section 5): the count that connects Lemma 1 to Theorem 4 (Problem 7), thin boxes and smaller
fields inside the progression, and the sieve in K that bounds the field and the denominators. The proofs
have been read by their author only.

`perpendicular.py` checks Theorem 4 on subspaces of Q(i, √2, √3) in exact arithmetic and counts
perpendicular and parallel pairs in small boxes (floating point); output in `perpendicular.log`.
Run `python3 perpendicular.py > perpendicular.log` (numpy, sympy; under a minute).
