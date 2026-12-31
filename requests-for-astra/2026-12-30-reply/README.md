# Astra's reply of 30 December 2026

Astra answered the four requests of [`../2026-12-30/`](../2026-12-30) on the same day, in a ZIP that Alon
passed on. The first request is settled: the missing Lean file arrived, and with it Astra's Lean proof of
Price's Assertion A replays here in full. The report is [`replay/REPLAY.md`](replay/REPLAY.md).

| | |
|---|---|
| File | `replies-20261230.zip`, 1,735,640 bytes, 85 files |
| SHA-256 | `10572a93be854c726ab23fb6328183eeb063f22f4c7c59d6c56f3947b6f6f9ac` |
| Its own checksum list | all 84 lines of its `SHA256SUMS` match |
| Kept | with the project's files, and by Alon. It is not copied into this repository: Astra sent it for private review, and its Lean project lives in a private repository |

## What came back

| Request | Reply | State here |
|---|---|---|
| 1. The Lean file missing from the archived proof of Assertion A | `Application/RestoreStage.lean`, 3,725 bytes, SHA-256 `df6caa773fd611c5fe39344dd65c04cf98424b578571a817ec67f6b428bca542`, with the checksum list of the original project (1,278 files) | Done. The file matches that list, and so does every one of the 1,062 files of the project that are in the archive. With the file in place the proof replays: [`replay/REPLAY.md`](replay/REPLAY.md) |
| 2. Whether the proof reaches beyond n/√log 2n distances | A note | Received. It is an argument on paper, with no new Lean check. Later the same day Astra sent the Lean proof, at the exponent 9/20 and so for every constant, and it replays here in full: [`../2026-12-30-reply-2/`](../2026-12-30-reply-2) |
| 3. The strongest additive statement inside the proof | A note | Received. On paper as well. Not yet verified by us |
| 4. A reading of the equilateral-triangle theorem and of Theorems 23 and 30 of the shortest-distances note | Two referee reports | Received, and applied the same day: the second version of the note in [`displacements/equilateral/`](../../displacements/equilateral) and the tenth version of the note in [`shortest-distances/`](../../shortest-distances) carry the corrections |

## The replay, in one paragraph

Astra's project PriceEntropy24 has 902 Lean files. All 902 build with Lean 4.36.0 and the pinned Mathlib,
with no error and no warning. The final theorem `PriceEntropy.assertion_A` depends on the axioms `propext`,
`Classical.choice` and `Quot.sound` and on nothing else, and it proves Assertion A of Price's manuscript
written out with Mathlib's vocabulary alone. Every declaration of every file passes Lean's kernel a second
time, and the final theorem, with all 73,233 declarations beneath it, passes a kernel that was written
independently in Rust. The same theorem gives the statement `PriceP1` that our own Lean project assumed
at the time. Details, limits and the commands are in the report.

Added on 31 December 2026: the version of this proof for Lean 4.37.1, which Astra sent later on
30 December, is now public in
[`../../arithmetic-rigidity/assertion-a/`](../../arithmetic-rigidity/assertion-a), by Alon's decision,
and `PriceP1` is a theorem of our Lean project. The reply itself, and the archive with the version for
Lean 4.36.0 that this folder describes, stay private.
