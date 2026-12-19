# Lean formalization (started 19 December 2026)

Lean 4.37.1 with Mathlib v4.37.1. Build: `lake exe cache get && lake build`.

What is machine-checked (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only):

- `Geometry.lean`: invariance and monotonicity of the number of distances; the circumcentre
  lemma; if more than `2 D(P)` points of `P` are mapped into `ℚ(ω)` by a similarity, then `P` is
  similar to a subset of the triangular lattice.
- `Constants.lean`, `cTri_pos`, `cTri_lt_cSq`, `cSq_lt`: the numerical facts `0 < c_△ < c_□ < 1.066`,
  from `1 ≤ P₃ ≤ 5/3` and `9/8 ≤ P₄ ≤ 21/16` (each Euler product is compared with a telescoping
  product over all integers).
- `Main.lean`, `theoremD_of_inputs`: Goel's structure theorem, the dense-subset bound and the gap
  imply rigidity for every `c < c_□` (Theorem D of the paper, first statement).
- `ErdosFishburn.lean`, `corollaryE_of_inputs`: Theorem D and the exact-`k` construction imply
  Corollary E (every set with at most `k` distances and at least `ϑ` times as many points as any
  set with exactly `k` distances, `ϑ > c_△/c_□`, lies in the triangular lattice, for large `k`).

- `PriceDeduction.lean`, `theoremC_of_inputs`: the Price hypothesis, the dense-subset theorem for
  all fields and the gap imply rigidity for every `c < 0.9 c_□` (Theorem C, first statement):
  descent through the boxes, Hermite's finiteness, uniformity over ideal classes.

What is assumed, as theorems whose proof is `sorry`, with a tag:

| statement | file | tag |
|---|---|---|
| `goel_structure_theorem` | Inputs.lean | GOEL: Theorem 6.1 of Hexagon 2612.04101v1 (rests on Price) |
| `price_P1`, `price_P2_P3` | Price.lean | PRICE: Assertions A, B, C of Hexagon 2612.03581v1 as read in Hypothesis `qr:hyp:P` |
| `paper_dense_subsets_and_gap`, `paper_dense_subsets_general` | Inputs.lean, Price.lean | PAPER: Theorems A and B (Parts II to IV), not formalized |
| `paper_exact_k_construction` | Inputs.lean | PAPER: Lemma `qr:lem:exactk`, not formalized |

`theoremD`, `erdos_fishburn_strong_large_k` and `theoremC` are the final statements; they depend
on the `sorry`s above and on nothing else. The numerical facts `0 < c_△ < c_□ < 1.066` are proved in
Lean (`Constants.lean`); they are no longer part of the `Gap` input.
