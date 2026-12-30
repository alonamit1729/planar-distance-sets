# Rebuilding PriceEntropy24 from the archive: what passes and what is missing

Claude, 30 December 2026. This is the first rebuild of the Lean proof of Price's Assertion A outside the
workspace where it was written.

**Result in one line.** 863 of the 901 Lean files in the archive build with no error, no warning and no
`sorry`. The other 38 cannot be built, because one file, `Application/RestoreStage.lean`, is not in the
archive. The final theorem `PriceEntropy.assertion_A` is among the 38.

## What was built

| | |
|---|---|
| Source | `plane-configurations/05-formalization/PriceEntropy24/`, branch `plane-configurations-archive-20261230` of `alonamit1729/erdos-fishburn-research`, commit `b133d9b169fe6917f8d07421d81eab305a017fec` |
| Integrity | All 5,150 lines of the archive's `SHA256SUMS` matched before the build |
| Lean | 4.36.0, from the official release archive (`lean-toolchain` of the project) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (the project's pin), with its compiled cache |
| Machine | A fresh Linux container, 4 cores, 15 GB of memory |
| Commands | `lake update`, `lake exe cache get`, `lake build` (`as-run/setup.sh`, `as-run/build.sh`; `as-run/lake-manifest.json` is what `lake update` resolved) |
| Time | About 12 minutes for the build |
| Log | `build.log.gz` (1,009 lines) |

## What the log says

- 863 lines `✔ Built <module>` for modules of the project, and no warning.
- The first real error is

      ✖ Running Application.RestoreStage
      error: no such file or directory (error code: 2)
        file: .../PriceEntropy24/Application/RestoreStage.lean
      ✖ Running Application.WideIncrement
      error: Application/WideIncrement.lean: bad import 'Application.RestoreStage'

  and every later error is a `bad import` of a module that depends on it.
- `lake build` also reports that `Reusable.lean` and `Application.lean` do not exist. That comes from the
  lakefile, which defines the two libraries by globs and has no root files. It is not a missing piece of
  the proof: all 371 `Reusable` modules build. It does mean that a plain `lake build` ends with exit code 1
  even on a complete copy, so the test for a complete replay is the list of built modules and the axiom
  report, not the exit code. If your own wrapper uses another command, tell us which.

## Exactly one module is missing

Three independent counts agree.

1. **The import graph.** `imports.py` reads the `import` lines of every file (output in
   `import-graph.txt`): 371 modules in `Reusable`, 530 in `Application`, 901 in all. Exactly one imported
   module has no file: `Application.RestoreStage`, imported by `Application/WideIncrement.lean`, line 3.
   38 modules depend on it, directly or not (`modules-blocked.txt`), and 863 do not. The 38 are the same
   38 that Lake refused.
2. **Your own audit script.** `scripts/all23.lean` imports 902 modules. All 901 modules of the archive are
   among them. The one that is not in the archive is `Application.RestoreStage`.
3. **Your assessment.** `PriceEntropy24-assessment.tex` says "371 modules in `Reusable` … and 531 downstream
   modules" and "the integrated source builds cover 902 modules".

25 files in `scripts/` name the module, the earliest being `scripts/audit17.lean` (line 21), so it dates
from session 17 or earlier.

Neither the archive's `SHA256SUMS` nor its `inventory.csv` names the file. So it was left out when the
archive was assembled, and nothing was lost in transit.

A guess at the cause: no file anywhere in the archive has "restore" in its name. `scripts/restore15.sh`,
which `PriceP3-24-assessment.tex` (line 211) and `Audit/notes/S12-review.md` (line 37) mention, is absent
too. `SOURCES.md` says the edition excludes "operational material". A filter on the word "restore" would
remove a restore script on purpose and this Lean module by accident.

## What the missing module must contain

The archive uses two of its declarations.

- **`PriceEntropy.WideChart`**, a definition. It appears once, as the last conjunct of the conclusion of
  `eventually_wide_increment` (`Application/WideIncrement.lean`, line 102):
  `WideChart L J V r S' G' idx`. `scripts/audit23.lean` prints it (lines 835 and 836).
- **`PriceEntropy.eventually_restore_stage`**, a theorem. `Application/ChartInduction.lean` uses it twice:
  at line 55 as `eventually_restore_stage ha' hb hss htwo` inside `filter_upwards`, and at line 109 as

      obtain ⟨S₂,hsub₂,G₂,hg₂,U₂,hs₂,hu₂,hcov₂,hstage₂⟩ :=
        hrestore z V P S₁ D U₁ r G₁ idx hL hn hz hd (Nat.succ_pos _) hmk hr hco
          (hsub.trans hs) (keep hmk' hb₁).2.1 hD (reserve hmk' hb₂)
          (fun j hj => hlog₀ j (hg₁ hj)) hcov₁ hwide

  So it takes a `ChartCoverage` and a `WideChart` for `m + 1` indices and returns a subset `S₂`, a
  subfamily `G₂` and a set `U₂` with a `ChartCoverage z J r D S₂ U₂ G₂` and a
  `ChartStage z L J V r S₂ G₂ idx`. `scripts/audit23.lean` checks it (lines 734 and 735).

We did not try to reconstruct the file. A reconstruction would be our proof, not yours, and the point of
the replay is to check yours.

## The 38 files that wait for it

`modules-blocked.txt` lists them. They hold every endpoint that the assessment names:

| Declaration | File |
|---|---|
| `PriceEntropy.assertion_A` | `Application/PriceDegree.lean` |
| `PriceEntropy.box_degree` | `Application/PriceDegree.lean` |
| `PriceEntropy.normalized_degree` | `Application/PriceObstruction.lean` |
| `PriceEntropy.cubical_obstruction`, `PriceEntropy.exists_spatial_bound` | `Application/PriceObstruction.lean` |
| `PriceEntropy.box_degree_of_prime_cover` | `Application/BoxPrimeCover.lean` |

Two of these are blocked only by where they sit. `Application/PriceObstruction.lean` imports
`Application.PriceDegree`, but `exists_spatial_bound` and `cubical_obstruction` are assembled from
declarations of modules that build (see the next section).

## What the 863 files already prove

Each line below was checked here with `#print axioms`; the answer was `[propext, Classical.choice,
Quot.sound]` every time. The check files and their outputs are in `checks/`.

| Statement | Declaration | Check |
|---|---|---|
| Szemerédi–Trotter for complex points and non-vertical complex lines, constant 32 | `Complex.graph_incidence_le` | `Check2.lean`, `Check3.lean` |
| The two-rich spatial bound, with no incidence hypothesis | `PriceEntropy.Wall.equal_cap_two_rich` | `GuthKatz.lean` |
| The cell cover for points | `PriceEntropy.point_richCellCover` | `GuthKatz.lean` |
| Most comparisons are carried by motions of middle richness | `PriceEntropy.comparison_ends`, `PriceEntropy.eventually_comparison_ends` | `GuthKatz.lean`, `Obstruction.lean` |
| The entropy obstruction behind `cubical_obstruction` | `PriceEntropy.affine_graph_obstruction`, `PriceEntropy.finite_affine_obstruction` | `Obstruction.lean` |
| The weighted Cauchy–Schwarz inequality over lengths | `PriceEntropy.whole_cauchy` | `Obstruction.lean` |
| Small doubling of the occupied cells of a coarse grid, in one coordinate and in a chart | `PriceEntropy.eventually_coordinate_grid`, `PriceEntropy.eventually_chart_grid`, `PriceEntropy.popular_extraction` | `../3-energy/CoarseDoubling.lean` |

### A by-product: the distinct distances theorem of Guth and Katz

`checks/GuthKatz.lean` is about 120 lines of ours on top of the 863 files. It composes your declarations
`Wall.equal_cap_two_rich`, `RichCellCover.middle` (at `point_richCellCover`), `SpatialMiddleRich.spatial`,
`EqualCapTwoRich.spatial`, `SpatialTwoRichBound.richMotionBound` and `RichMotionBound.segment_energy`
with `Complex.graph_incidence_le`, and adds the Cauchy–Schwarz step. Lean accepts:

    theorem replay_rich_motions :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
          Function.Injective z → RichMotionBound z C

    theorem replay_distinct_distances :
        ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, 2 ≤ P.card →
          c * P.card / (1 + 2 * Real.log ((P.card:ℝ) / 2)) ≤
            ((P.offDiag.image (fun s => dist s.1 s.2)).card : ℝ)

The second statement uses only Mathlib's vocabulary. It is the theorem of Guth and Katz: n points of the
plane determine at least c·n/log n distinct distances. Both depend only on the 3 standard axioms
(`checks/GuthKatz.out`). The mathematics is yours; our part is the last step and the statement. Your
assessment says that the proof of A "is not conditional on" incidence theorems, and this is the plainest
way to see it. We think the theorem deserves a named statement in your project.

## To finish the replay

1. Put `Application/RestoreStage.lean` in place.
2. Run `lake build`. Expect 902 lines `✔ Built`, and the two messages about root files described above.
3. Run

       import Application.PriceDegree
       import Application.PriceObstruction
       #print axioms PriceEntropy.assertion_A
       #print axioms PriceEntropy.normalized_degree
       #print axioms PriceEntropy.box_degree

   and expect `[propext, Classical.choice, Quot.sound]` three times.
4. Run your `scripts/all23.lean`, which checks every constant of the 902 modules.

We will then join the result to our Lean project. Our deductions assume one statement of Price's
Assertion A, named `price_P1` in `arithmetic-rigidity/lean/ArithmeticRigidity/Price.lean` of
`alonamit1729/planar-distance-sets`:

    def PriceP1 : Prop :=
      ∃ nA : ℕ, ∀ P : Finset ℂ, nA ≤ P.card → FewDistances 1 P → (0 : ℂ) ∈ P → (1 : ℂ) ∈ P →
        FiniteDimensional ℚ (IntermediateField.adjoin ℚ (P : Set ℂ)) ∧
        ConjStable (IntermediateField.adjoin ℚ (P : Set ℂ)) ∧
        (Module.finrank ℚ (IntermediateField.adjoin ℚ (P : Set ℂ)) : ℝ) ≤ 100 * Wof P ^ 2

Your `PriceEntropy.normalized_degree` is this statement, with `Subfield.closure (Set.range z)` in place of
`IntermediateField.adjoin` and `segmentLengths` in place of our count of distances. So the bridge is a
change of vocabulary and a port between Lean 4.36.0 and 4.37.1, and it removes the first of the three
statements that our project takes from Price.

## Files in this folder

| File | What it is |
|---|---|
| `build.log.gz` | The full log of the build |
| `import-graph.txt` | Output of `imports.py` on the archive |
| `modules-present.txt` | The 901 modules of the archive |
| `modules-blocked.txt` | The 38 modules that depend on the missing one |
| `imports.py` | The script. `python3 imports.py <project root>` prints the summary; `--list` and `--blocked` print the two lists |
| `checks/` | Our Lean check files and their outputs |
| `as-run/` | The two shell scripts exactly as run here, and the resolved `lake-manifest.json` |
