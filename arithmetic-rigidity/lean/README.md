# Lean formalization (started 19 December 2026)

Lean 4.37.1 with Mathlib v4.37.1. Build: `lake exe cache get && lake build`.

Dependency: D. Goel's Lean development for "Planar Sets with Few Distinct Distances Have
Number-Field Structure, Rich Lines and Sharp Line Covers" (Hexagon 2612.04101), the folder `lean/` of
https://github.com/david44hello/paper_few-distinct-distances-rich-lines at commit
`d90cd7f69bb08e5e0aa1e94402fd6f1787da1a5f` (his release v3), licensed Apache-2.0 (Copyright Dave Goel
2026). It is a lake dependency (`planar_distinct_distances` in `lakefile.toml`), fetched by lake and
not copied here; it was written for Lean 4.35.0 and builds unchanged with our Lean 4.37.1 and
Mathlib v4.37.1 (deprecation warnings only). Do not run `lake update`: Goel's own manifest pins the
packages of Mathlib v4.35.0, and an update takes them over. `lake-manifest.json` is the manifest
of Mathlib v4.37.1 with the entry for his package added by hand.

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
- `GoelBridge.lean`, `goelHypothesis_of_inputs`: Goel's Theorem 6.1 (our `GoelHypothesis`) from his
  Propositions 3.9 and 4.5 (`GoelInputA`) and from the part of his Theorems 5.2 and 5.6 that his
  Remark 6.2 uses (`GoelInputB`), by his machine-checked `thm_4_10_of_props`,
  `thm_5_2_field_of_thmA1` and `rem_6_2`; with the dictionary between our definitions and his
  (`fewDistances_iff_distBound`, `mem_intBox_iff_boxPt`, `CField.ofGoel`).

- `GoelEveryPoint.lean`, `goel_input_52`: Goel's Theorem 5.2 (every point of `P` lies in `K`, with
  denominator times height at most `J √(log 2n)`), proved in full; and the reduction of the projection
  data to the tail bounds of his Theorem 5.6.

What is assumed, as theorems whose proof is `sorry`, with a tag:

| statement | file | tag |
|---|---|---|
| `goel_inputs_a` | GoelBridge.lean | PRICE/GOEL: Propositions 3.9 and 4.5 of Goel, i.e. Price's Assertions B and C with fixed constants |
| `goel_input_56` | GoelEveryPoint.lean | GOEL: the tail bounds of Theorem 5.6 (coordinate projections), not formalized (needs Mertens-type prime ideal estimates) |
| `price_P1`, `price_P2_P3` | Price.lean | PRICE: Assertions A, B, C of Hexagon 2612.03581v1 as read in Hypothesis `qr:hyp:P` |
| `paper_dense_subsets_and_gap`, `paper_dense_subsets_general` | Inputs.lean, Price.lean | PAPER: Theorems A and B (Parts II to IV), not formalized |
| `paper_exact_k_construction` | Inputs.lean | PAPER: Lemma `qr:lem:exactk`, not formalized |

`goel_structure_theorem` (GoelEveryPoint.lean) is proved from `goel_inputs_a` and `goel_input_56`.

`theoremD`, `erdos_fishburn_strong_large_k` and `theoremC` are the final statements; they depend
on the `sorry`s above and on nothing else. The numerical facts `0 < c_△ < c_□ < 1.066` are proved in
Lean (`Constants.lean`); they are no longer part of the `Gap` input.

## Part II (started 19 December)

`ArithmeticRigidity/PartII/`: the formalization of Part II of the paper, in progress.

- `Reduction.lean`: the Main Theorem of Part II stated for `ℤ[i]` and `ℤ[ω]` (`partII_main_gauss`,
  `partII_main_eisenstein`, both `sorry`); proved: it implies the `DenseSubsetBound` instances at
  `ℚ(i)` and `ℚ(ω)` (`denseSubsetBound_at_Qi_Qω`), the boxes of these fields are the lattice discs,
  and the elementary facts of Section 2. Lemmas `ds:lem:red` and `ds:lem:HR` are stated only.
- `NormKneser.lean`, `NormKneserAux.lean`: Section 3. Definitions level by level (finite quotients).
  Proved with no `sorry`: the local counts of norms modulo `p^K` (`lem_local_a`, `lem_local_b`,
  `lem_local_c`, `lem_L`) and the norm Kneser inequality `thm_NK`, `cor_NK`. Open: the pushforward
  form `lem_local_b_pushforward`, and the archimedean inequality `lem_Linf` (needs Brunn–Minkowski,
  not in Mathlib).
- `Equality.lean`: the equality cases of Section 3 under primed names; five of seven proved
  (the unprimed statements in `NormKneser.lean` are still `sorry` and are to be rewired).
- `LocalGlobal.lean`: Section 4 for `ℤ[i]`. Proved: the CRT identification of `𝒪/m` with the product
  of local levels, the local conditions for norms, `thm_P_ge`. Stated with `sorry`: the analytic
  parts of the local-global theorem (Hecke ray classes, Delange, Halberstam–Richert) and the examples.

Still to do, with the Mathlib gaps: Section 4 (norms in progressions: Tauberian theorem with
characters), the counting function of norms (Landau, Halberstam–Richert), Section 5 (fundamental
lemma of the sieve), Section 6 (Hecke equidistribution), Sections 7 and 8.
