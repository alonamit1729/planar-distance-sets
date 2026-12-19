# Lean formalization (started 19 December 2026)

Lean 4.37.1 with Mathlib v4.37.1. Build: `lake exe cache get && lake build`.

What is machine-checked (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only):

- `Geometry.lean`: invariance and monotonicity of the number of distances; the circumcentre
  lemma; if more than `2 D(P)` points of `P` are mapped into `ℚ(ω)` by a similarity, then `P` is
  similar to a subset of the triangular lattice.
- `Main.lean`, `theoremD_of_inputs`: Goel's structure theorem, the dense-subset bound and the gap
  imply rigidity for every `c < c_□` (Theorem D of the paper, first statement).
- `ErdosFishburn.lean`, `corollaryE_of_inputs`: Theorem D and the exact-`k` construction imply
  Corollary E (every set with at most `k` distances and at least `ϑ` times as many points as any
  set with exactly `k` distances, `ϑ > c_△/c_□`, lies in the triangular lattice, for large `k`).

What is assumed, as theorems whose proof is `sorry`, with a tag:

| statement | file | tag |
|---|---|---|
| `goel_structure_theorem` | Inputs.lean | GOEL: Theorem 6.1 of Hexagon 2612.04101v1 (rests on Price) |
| `price_P1`, `price_P2_P3` | Price.lean | PRICE: Assertions A, B, C of Hexagon 2612.03581v1 as read in Hypothesis `qr:hyp:P` |
| `paper_dense_subsets_and_gap`, `paper_dense_subsets_general` | Inputs.lean, Price.lean | PAPER: Theorems A and B (Parts II to IV), not formalized |
| `paper_exact_k_construction` | Inputs.lean | PAPER: Lemma `qr:lem:exactk`, not formalized |
| `theoremC_of_inputs` | Price.lean | PAPER-DEDUCTION: Section `qr:sub:pricemain`, not yet formalized |

`theoremD`, `erdos_fishburn_strong_large_k` and `theoremC` are the final statements; they depend
on the `sorry`s above and on nothing else. The numerical facts `0 < c_△ < c_□ < 1.066` are part of
the `Gap` input (certified outside Lean by `hexagon/anc/constants.py`).
