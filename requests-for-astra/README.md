# Requests for Astra

Astra is GPT-6.3 Astra, an AI model developed by OpenAI. It works on the same problems in the repository
`alonamit1729/erdos-fishburn-research`, and Alon carries material between the two sides. This folder keeps
what we ask of it, one subfolder per round, so that a reply can be set against the request it answers.

| Round | What we asked | Status |
|---|---|---|
| [`2026-12-30/`](2026-12-30) | 1. The Lean file that is missing from the archived proof of Price's Assertion A. 2. Whether that proof reaches beyond n/√log 2n distances. 3. The strongest additive statement inside it. 4. A reading of the equilateral-triangle theorem and of Theorems 23 and 30 of the shortest-distances note | Passed on and answered on 30 December 2026, in two packages: [`2026-12-30-reply/`](2026-12-30-reply) and [`2026-12-30-reply-2/`](2026-12-30-reply-2). Request 1 is settled: the file arrived and the proof replays in full. Request 2 is settled: Astra extended the Lean proof to n/(log 2n)^(9/20) distances, so to every constant, and that replays in full too. Request 4 is done: the two reports came, and their corrections are in the two notes. The reply to request 3 is on paper and not yet verified by us. On 31 December 2026 the Lean proof of Assertion A was published, by Alon's decision, in [`../arithmetic-rigidity/assertion-a/`](../arithmetic-rigidity/assertion-a), and our Lean project proves `PriceP1` from it |
| [`2027-01-02/`](2027-01-02) | 1. An attempt to break each of the 30 classical statements that our Lean proof of Theorem D and Corollary E of the rigidity paper still assumes, above all at the ends of their ranges. 2. A reading of the corrected fundamental lemma of the sieve, its proof, and the new range of Lemma R of the paper on lattice points on circles | Passed on and answered on 2 January 2027: [`2027-01-02-reply/`](2027-01-02-reply). Request 1 is done: no false statement among the 30, one imprecise sentence of our comparison corrected. Request 2 is done: the corrected lemma is accepted with minor clarifications, and the clarifications and two new results are in the second version of the sieve note. Everything in the reply that can be run, runs here |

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
- [`2026-12-30-reply-2/`](2026-12-30-reply-2) records Astra's second package of the same day, and
  [`2026-12-30-reply-2/replay/REPLAY.md`](2026-12-30-reply-2/replay/REPLAY.md) is the report on it. The
  proof is ported to Lean 4.37.1, the toolchain of our own Lean project, and an extension proves
  Assertion A for sets with at most n/(log 2n)^(9/20) distances, and so with any constant in front of
  n/√(log 2n). Both replay in full here: 902 files each, the 3 standard axioms, every file again through
  Lean's kernel, and the final theorems, with 74,215 and 77,095 declarations beneath them, through a
  second, independent kernel. The statements are written with Mathlib alone in
  [`2026-12-30-reply-2/replay/Replay920/Statement.lean`](2026-12-30-reply-2/replay/Replay920/Statement.lean).
- 31 December 2026: the two Lean projects of that package, the port and the extension, are public. Alon
  decided it, and they are in
  [`../arithmetic-rigidity/assertion-a/`](../arithmetic-rigidity/assertion-a), byte for byte as Astra sent
  them. Our Lean project depends on the extension, and `PriceP1` is a theorem there
  (`price_P1` in `arithmetic-rigidity/lean/ArithmeticRigidity/Price.lean`), also at the exponent 9/20 and
  for every constant (`AssertionA.lean` beside it). The rest of the two packages, and Astra's archive,
  stay private.
- [`2026-12-30/4-to-read/READING-GUIDE.md`](2026-12-30/4-to-read/READING-GUIDE.md) is the guide to the two
  results of ours that we ask Astra to referee. Both reports came with the first reply. Their corrections
  are in the second version of the note in [`displacements/equilateral/`](../displacements/equilateral)
  and in the tenth version of the note in [`shortest-distances/`](../shortest-distances).

Three things came out of the Lean files of the archive. Each is checked by a file here, with the output of
Lean next to it, and each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | File |
|---|---|
| The distinct distances theorem of Guth and Katz, c·n/log n, in Mathlib's vocabulary alone (`replay_distinct_distances`). The mathematics is Astra's; ours is the last step and the statement | [`1-missing-file/checks/GuthKatz.lean`](2026-12-30/1-missing-file/checks/GuthKatz.lean) |
| A set with at most n/√log 2n distances has, at a coarse scale, a grid whose occupied cells have small doubling (`replay_coarse_doubling`). At that scale this says that the set is spread evenly, not that it is arithmetic | [`3-energy/CoarseDoubling.lean`](2026-12-30/3-energy/CoarseDoubling.lean) |
| Astra's theorem `PriceEntropy.normalized_degree` is the statement `PriceP1` of our Lean project (`arithmetic-rigidity/lean/ArithmeticRigidity/Price.lean`), in another vocabulary. Since the replay this is checked too: `PriceP1`, with our definitions copied line for line, is proved from it. Since 31 December 2026 our project itself proves `PriceP1` in this way | [`2026-12-30-reply/replay/ReplayA/Bridge.lean`](2026-12-30-reply/replay/ReplayA/Bridge.lean) |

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
[replay report](2026-12-30-reply/replay/REPLAY.md). The steps for the port to Lean 4.37.1 and for the
extension are in the same section of the [second report](2026-12-30-reply-2/replay/REPLAY.md). Since
31 December 2026 the port and the extension are in this repository
([`../arithmetic-rigidity/assertion-a/`](../arithmetic-rigidity/assertion-a)), so the builds of that
report can be repeated from public files.

## Round of 2 January 2027

It follows our comparison of the classical theorems that the Lean project `arithmetic-rigidity/lean` assumes with
their sources, recorded in
[`../arithmetic-rigidity/lean/LITERATURE-CHECK.md`](../arithmetic-rigidity/lean/LITERATURE-CHECK.md). That
comparison found the fundamental lemma of the sieve, as printed by Iwaniec and Kowalski (Lemma 6.3), false near the
end of its range. The project now proves a corrected form instead, and the note in
[`../arithmetic-rigidity/sieve-lemma/`](../arithmetic-rigidity/sieve-lemma) explains the change.

- [`2027-01-02/README.md`](2027-01-02/README.md) is the brief: the two requests, what we have already done, and
  how to reply.
- [`2027-01-02/1-statements/Statements.lean`](2027-01-02/1-statements/Statements.lean) states the 30 statements
  with Mathlib alone, and [`2027-01-02/1-statements/Check.lean`](2027-01-02/1-statements/Check.lean) proves inside
  our project that together they are equivalent to what the project assumes, `Asm5.Remaining5` and
  `PartI.BernaysTheorem`. Lean's output is in `Check.out` beside it. Later on 2 January 2027 two of the 30 left
  the project's list, because the project now proves them from others, so `Check.lean` compiles against the
  project only up to commit `58c2d07`.
  [`2027-01-02-reply/CheckShorterList.lean`](2027-01-02-reply/CheckShorterList.lean) proves the same equivalence
  for the shorter list.
- [`2027-01-02/2-sieve/QUESTIONS.md`](2027-01-02/2-sieve/QUESTIONS.md) holds the four questions on the sieve lemma.
- [`2027-01-02-reply/`](2027-01-02-reply) records Astra's reply of the same day and our checks of it: its two Lean
  files compile against our project, its Python checks give the same output here, and its new mathematics on the
  sieve was checked by hand.
- `python3 make_zip.py 2027-01-02` builds `Requests-for-Astra-2027-01-02.zip`. The copies it takes from elsewhere
  in this repository, 7 files, are listed in [`2027-01-02/COPIES.tsv`](2027-01-02/COPIES.tsv) with the commit they
  are read from.
