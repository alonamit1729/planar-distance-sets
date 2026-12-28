# Review of "Disks versus hexagons in the triangular lattice" (ChatGPT, 27 December 2026)

Reviewer: Claude (Opus 5.5), 28 December 2026, at Alon's request. The note is in [`chatgpt/`](chatgpt)
exactly as received. Extensions: [`rate.pdf`](rate.pdf) (source `rate.tex`), computed by
[`hexagon_rate.py`](hexagon_rate.py) (output [`hexagon_rate.log`](hexagon_rate.log)).

## What the note claims

Theorem 1: the disc P_k = {z ∈ Z[ω] : 4|z|² ≤ q_k} (q_k the k-th norm of the lattice) has at most k distances
and |P_k| ~ (π/(2√3)) q_k, while the largest complete Bao–Yu hexagon (regular, or sides alternating r, r+1) with
at most k distances has H(k) ~ (3/4) q_k. So |P_k|/H(k) → 2π/(3√3) = 1.2092, and liminf g(k)/H(k) ≥ 1.2092.
The tool (Lemma 4): for a fixed convex body K of diameter L, the lattice points of t + RK have
(1 + o(1)) A(L²R²) distances, by Dias's angular discrepancy theorem (almost all norms have a representation in
any fixed arc).

This turns into a theorem the heuristic "in the limit the disc should win by the factor 1.209" written after
Proposition 48 of our shortest-distance note, which proved only the finite case (H_11, 397 points, against a
disc with 402 points, both 129 distances).

## Verdict: correct

| item | result |
|---|---|
| D(P_k) ≤ k; \|P_k\| ~ π q_k/(2√3); H(k) ~ 3q_k/4; the ratio | correct |
| Lemma 4 (diameter controls the distance count), including the step that turns continuous differences into lattice differences (discs of radius R(1−λ)b, covering radius < 1) | correct |
| Corollary 3 from Dias's Theorem 2 | correct; Dias's statements (Theorem 2 p. 4, Lemma 2 = Bernays p. 3, the definition of Δ) checked against arXiv:1404.6271 |
| nesting T_{r,r} ⊆ T_{r,r+1} ⊆ T_{r+1,r+1} − 1, \|T_{r,r}\| = 3r²+3r+1, Z[ω] norm-Euclidean (3/4 < 1) | correct |
| Bao–Yu, arXiv 2509.00880: Conjectures 3 and 4 quoted correctly | correct |
| `verify_patches.py` | reruns; output identical to `counts.txt`; all six (points, distances) pairs agree with our `shortest-distances/hexagons.log` |
| citation of our note at commit 02a5a2a | the commit exists |

Small points, none affecting the result:

1. Dias's paper is an unrefereed arXiv preprint (2014). Its method is that of Erdős and Hall (published, for
   Z[i]), and only a weak consequence is used (Corollary 3). The same consequence also follows from
   Proposition F of our Hexagon 2612.04304v3 with a test function of the direction only.
2. The theorem has no explicit cutoff and no rate, as the note says. The rate turns out to matter a great deal
   (next section).
3. Conjecture 4 of Bao–Yu, read literally, is not "outside the scope" but equivalent to the Erdős–Fishburn
   lattice statement: every finite lattice set lies in some large hexagon.

## Taking it further (rate.pdf)

* **Proposition 1 (exact counts).** For all r, s ≥ 0 the differences of T_{r,s} are exactly the lattice points
  of the regular hexagon of side r+s. So D(T_{r,s}) = f(r+s), where f(N) counts the norms a²+ab+b² with
  a ≥ b ≥ 0 and 0 < a+b ≤ N. This makes hexagon distance counts a one-line computation (checked by brute force
  for r, s ≤ 12; f(21), f(22), f(23), f(60) = 118, 129, 138, 776 as in the note).
* **Proposition 2 (the hexagons miss a share ≫ 1/√log of the norms).** The share δ_N of norms up to N² that
  the hexagon of diameter 2N does not realise is at least (0.1354 + o(1))/√(log N²): primes p ≡ 1 mod 3 have
  only one direction, and by Hecke's theorem a fixed share of them points away from the corners. Numerically
  δ_N ≈ 0.135 for every N between 200 and 6000 (prime count 179,928 against the predicted 178,982 at N = 6000).
* **Corollary 4.** |P_k|/H(k) ≤ 1.2092 (1 − (0.135+o(1))/√log k). The limit is approached at a logarithmic
  rate. Exact numbers: the disc wins by 1.8% at 7,651 points, 3.5% at 751,501 and 4.1% at 27 million.
  Extrapolating, 10% needs about 10^16 points.
* **Conjecture 3.** δ_N = (log N)^(−1/2+o(1)) (heuristic: the number of representation classes of a typical
  norm grows like a power of log log).
* **Corollary 5.** On Goel's structure theorem (Hypothesis 3.12 of Hexagon 2612.04304v3, via its
  Corollary 6.9(b)), g(k) ~ |P_k|, so g(k)/H(k) → 2π/(3√3): ChatGPT's liminf is then a limit.
