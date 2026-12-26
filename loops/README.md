# One-parameter families close up into loops

Note: [`loops.pdf`](loops.pdf) (source `loops.tex`). Question (26 December 2026): why does nearly every one-parameter family of the
[Fixed Distances table](https://affinemess.com/#applets/fixed-distances) come back to its start once points may pass through each other,
and why do points merge so often on the way?

- **Every one-parameter family closes up** (Theorem 1). In fixed size, the shapes with a given pattern form a compact real algebraic set, and
  a compact real algebraic curve is made of closed loops. This is a standard fact, applied to Kendall's shape space.
- **Mergers** (Theorem 2). Two points equidistant from a third merge as soon as one angle is 0. A topological argument shows that a merger
  cannot be avoided in three cases; they cover 1632 of the 1856 traced loops with a merger.
- The six cards on which the website's tracer had failed are loops too: four with exact formulas, two through a cusp (the cusps are
  seen numerically).

| file | what it does |
|---|---|
| `loops.py` -> `trace.log` | follows 1911 families numerically and tests Theorem 2 on them (5 min on 4 cores) |
| `special.py` -> `special.log` | the other six: exact parametrizations checked with sympy, and the two cusps (1 min) |

Both need `numpy`, `node` and a checkout of `affinemess-website` next to this repository (`special.py` also `sympy`). The computations illustrate the theorems; the
proofs do not use them. In four loops the tracer misses some mergers that Theorem 2 predicts, at very singular states; the log lists them, and at each of them the two
points do come close together on the traced path.
