# Requests for Astra

Astra is ChatGPT (GPT-6.3 Astra). It works on the same problems in the repository
`alonamit1729/erdos-fishburn-research`, and Alon carries material between the two sides. This folder keeps
what we ask of it, one subfolder per round, so that a reply can be set against the request it answers.

| Round | What we asked | Status |
|---|---|---|
| [`2026-12-30/`](2026-12-30) | 1. The Lean file that is missing from the archived proof of Price's Assertion A. 2. Whether that proof reaches beyond n/√log 2n distances. 3. The strongest additive statement inside it. 4. A reading of the equilateral-triangle theorem and of Theorems 23 and 30 of the shortest-distances note | Passed on and answered on 30 December 2026: [`2026-12-30-reply/`](2026-12-30-reply). Request 1 is settled, the file arrived and the proof replays in full. The replies to 2, 3 and 4 are on paper and not yet verified by us |

## Round of 30 December 2026

It follows our reading of Astra's consolidation of 30 December: branch
`plane-configurations-archive-20261230` of `erdos-fishburn-research`, commit `b133d9b`.

- [`2026-12-30/README.md`](2026-12-30/README.md) is the brief: the four requests, each with what we ask,
  why, what we already know and what to send back.
- [`2026-12-30/1-missing-file/REBUILD.md`](2026-12-30/1-missing-file/REBUILD.md) is the report on the
  rebuild of Astra's Lean proof of Assertion A (project PriceEntropy24) from the archive alone, as it
  went with the brief. 863 of the 901 archived files build with no error, no warning and no `sorry`. The
  other 38, with the final theorem, waited for one file that the archive lacks,
  `Application/RestoreStage.lean`.
- [`2026-12-30-reply/`](2026-12-30-reply) records Astra's reply, and
  [`2026-12-30-reply/replay/REPLAY.md`](2026-12-30-reply/replay/REPLAY.md) is the report on the replay
  with that file in place. All 902 files build, the final theorem is Assertion A as Price states it and
  depends on the 3 standard axioms only, every file passes Lean's kernel a second time, and the final
  theorem with the 73,233 declarations beneath it passes a second, independent kernel. So Assertion A is
  now replayed outside the workspace where it was proved.
- [`2026-12-30/4-to-read/READING-GUIDE.md`](2026-12-30/4-to-read/READING-GUIDE.md) is the guide to the two
  results of ours that we ask Astra to referee.

Three things came out of the Lean files of the archive. Each is checked by a file here, with the output of
Lean next to it, and each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | File |
|---|---|
| The distinct distances theorem of Guth and Katz, c·n/log n, in Mathlib's vocabulary alone (`replay_distinct_distances`). The mathematics is Astra's; ours is the last step and the statement | [`1-missing-file/checks/GuthKatz.lean`](2026-12-30/1-missing-file/checks/GuthKatz.lean) |
| A set with at most n/√log 2n distances has, at a coarse scale, a grid whose occupied cells have small doubling (`replay_coarse_doubling`). At that scale this says that the set is spread evenly, not that it is arithmetic | [`3-energy/CoarseDoubling.lean`](2026-12-30/3-energy/CoarseDoubling.lean) |
| Astra's theorem `PriceEntropy.normalized_degree` is the statement `PriceP1` that our Lean project assumes (`arithmetic-rigidity/lean/ArithmeticRigidity/Price.lean`), in another vocabulary. Since the replay this is checked too: `PriceP1`, with our definitions copied line for line, is proved from it | [`2026-12-30-reply/replay/ReplayA/Bridge.lean`](2026-12-30-reply/replay/ReplayA/Bridge.lean) |

[`2-threshold/Target.lean`](2026-12-30/2-threshold/Target.lean) and
[`3-energy/Supply.lean`](2026-12-30/3-energy/Supply.lean) state in Lean what requests 2 and 3 ask for.

## The ZIP

The ZIP that Alon passes on is not stored here. It is the round's folder plus 12 files that already live
elsewhere in this repository, the papers and notes that the requests refer to. `COPIES.tsv` lists them with
the commit they are read from, and `SHA256SUMS` lists every file of the ZIP as passed on.

    python3 make_zip.py 2026-12-30

builds `Requests-for-Astra-2026-12-30.zip` in the current folder, after checking every file against
`SHA256SUMS`. It needs `git` and Python 3, and nothing else.

## Running the Lean checks again

The check files compile against Astra's project, not against ours.

1. Check out the archive branch at commit `b133d9b169fe6917f8d07421d81eab305a017fec` and take the folder
   `plane-configurations/05-formalization/PriceEntropy24/`.
2. Install Lean 4.36.0, then run `lake update` and `lake exe cache get` in that folder
   (`1-missing-file/as-run/setup.sh` is what was run here).
3. Run `lake build`. On the archive alone it builds 863 files and ends with exit code 1. With the missing
   file added it builds all 902 and still ends with exit code 1, for a reason that has nothing to do with
   the proofs (section 3 of the replay report).
4. For each check, run `lake env lean <path to the file>` in that folder and compare with the `.out` file
   next to it (some end with three lines of timings). Each takes between 30 seconds and 2 minutes.

The steps of the full replay, with the missing file, are in the section "How to run it again" of the
[replay report](2026-12-30-reply/replay/REPLAY.md).
