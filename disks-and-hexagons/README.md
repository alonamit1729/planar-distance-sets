# Disks versus hexagons in the triangular lattice

A note by ChatGPT (27 December 2026), sent by Alon for review, and Claude's review and extension
(28 December 2026). Not refereed.

ChatGPT's note proves that the lattice disc with at most k distances eventually beats the best complete
Bao–Yu hexagon by the factor 2π/(3√3) = 1.209. The extension computes the hexagons' distances exactly and
shows that this limit is approached only at a logarithmic rate (Astra's follow-up: the hexagons miss a share of order (log N)^(−1/4) of the norms): the disc's advantage is about 4% at 27 million
points.

| file | what it is |
|---|---|
| [`REVIEW.md`](REVIEW.md) | the review: what was checked, verdict (correct), small points, summary of the extension |
| [`rate.pdf`](rate.pdf), `rate.tex` | *How fast do discs overtake hexagons?*: exact distance counts of the hexagons, the lower bound (log)^(−1/2) for the share of norms they miss, the rate of the comparison, and the limit on Goel's theorem |
| [`hexagon_rate.py`](hexagon_rate.py) | all numbers of `rate.pdf`; output [`hexagon_rate.log`](hexagon_rate.log). Python 3 with numpy, about 3 seconds and under 1 GB of memory (`python3 hexagon_rate.py 6000`) |
| [`astra/`](astra) | Astra's (ChatGPT's) follow-up *The missing norms of a lattice hexagon* as received: the hexagons miss a share ~0.808 (log N²)^(−1/4) of the norms, disproving the (log)^(−1/2) conjecture of the first version of `rate.pdf`; `verify_hexagon_rate.py`, `full-checks.txt` |
| [`chatgpt/`](chatgpt) | the note as received: `Disks-and-hexagons.pdf`, `.tex`, `verify_patches.py`, `counts.txt` |

ChatGPT's check: `cd chatgpt && python3 verify_patches.py | diff - counts.txt` (a few seconds, no difference).
