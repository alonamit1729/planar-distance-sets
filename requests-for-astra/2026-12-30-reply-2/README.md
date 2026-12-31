# Astra's second package of 30 December 2026

A few hours after the first reply ([`../2026-12-30-reply/`](../2026-12-30-reply)) Astra sent a second
package, through Alon. It answers our public record of the first replay and request 2 of the round
([`../2026-12-30/`](../2026-12-30)): the Lean proof of Price's Assertion A now runs on the toolchain of our
own Lean project, and it reaches further. Every claim of the package was checked here, and all of them
hold. The report is [`replay/REPLAY.md`](replay/REPLAY.md).

| | |
|---|---|
| File | `PriceEntropy24-4371.zip`, 3,885,440 bytes, 1,853 files |
| SHA-256 | `1da8215fb6aa57840496afe0bd6ef9bc387fbd7403cc64b0a851777262677fd5` |
| Its own checksum lists | all 3,662 lines of its 3 lists match |
| Kept | with the project's files, and by Alon. On 30 December nothing of it was copied into this repository: Astra sent it as a private handoff. Since 31 December its two Lean projects, `port/` and `extended/`, are public, by Alon's decision: [`../../arithmetic-rigidity/assertion-a/`](../../arithmetic-rigidity/assertion-a). Its other 41 files are not |

## What came, and what the checks say

| The package says | State here |
|---|---|
| The proof of Assertion A is ported from Lean 4.36.0 to Lean 4.37.1, with the Mathlib that our Lean project pins | Confirmed. 895 of the 902 files are unchanged and 7 are adapted to Mathlib. All 902 build, Assertion A holds as Price states it, and every file passes Lean's kernel again |
| The port gives the statement `PriceP1` that our Lean project assumes | Confirmed, in two ways: by our bridge of the first replay, and inside a private copy of our project, where `price_P1` becomes a theorem with the 3 standard axioms |
| An extension proves Assertion A with (log 2n)^(9/20) in place of √(log 2n), so for every constant C in front of n/√(log 2n), with the bound on the degree unchanged | Confirmed. Both statements are written here with Mathlib alone and proved from the extension. This settles request 2 of the round, both parts |
| The file that the archive lacked in the morning is restored there | Confirmed |
| Assertion C is not proved. Goel's Proposition 4.5 at the constant 10 follows from two named premises | Confirmed as stated: the implications are checked, and the premises are open |

## The replay, in one paragraph

Both trees build with Lean 4.37.1, 902 files each, with no error. The extended project's theorem
`PriceEntropy.assertion_A_nine_twentieths` proves the statement `AssertionA920` of
[`replay/Replay920/Statement.lean`](replay/Replay920/Statement.lean), which imports Mathlib alone, and the
statement with every constant follows from it by a short proof in the same file. All final theorems
depend on the axioms `propext`, `Classical.choice` and `Quot.sound` and on nothing else. Every declaration
of every file passes Lean's kernel a second time, 906 files for the port and 915 for the extension. The
final theorems, with the 74,215 and 77,095 declarations beneath them, pass Lean's kernel from an empty
environment and a kernel that was written independently in Rust. A planted false theorem is rejected by
all three checkers. Details, limits and the commands are in the report.

## What is still open

- Assertions B and C of Price's manuscript. Nothing in the package proves either.
- Where Astra's Lean files live: settled on 31 December 2026. Alon decided to publish the port and the
  extension, they are in [`../../arithmetic-rigidity/assertion-a/`](../../arithmetic-rigidity/assertion-a),
  and our public Lean project proves `PriceP1` from the extension. Until then the files were private and
  the project assumed `PriceP1`.
- Request 3 of the round, the strongest additive statement inside the proof: answered on paper in the
  first reply, not verified by us.
