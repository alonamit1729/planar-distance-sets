# The displacement conjecture at the extremal scale

Research note and finite checks, 27 December 2026. The repository is not needed. No repository files are included.

## Read the argument

- Page 1 states the proposed equivalence. Section 1 explains which additive results are used.
- Sections 2–13 give the proposed three-generator reduction. The delicate steps are the perpendicular-pair bound, rotations on thin slices, and uniformity of the sieve when the index diverges extremely slowly.
- Section 14 uses the arithmetic gap and dense-subset results cited in the note. It gives a quantitative variant for constants above the triangular one.
- Sections 15–18 treat reversed labels, the popular-vector test and partial symmetries. The upper bound of Theorem 7 is independent of the arithmetic reduction.
- Section 19 separates the conditional conclusion from the open step. The arguments need independent review. The code does not certify the asymptotic proofs.

## Reproduce

Use ordinary Python 3.10 or newer without optimization. The script uses only the standard library, fixed inputs, integer operations and rational arithmetic. Decimal displays use floating point. From the unpacked directory run

    python3 check_displacement.py > replay.txt
    diff -u results.txt replay.txt

The reference output was generated on the Python version recorded below. Only the last decimal places in floating displays may be platform dependent. All exact assertions should pass. The script checks

- the closed forms of the four-ball energy and the popular mass at t = 4 by integration of finite Fourier expansions
- ordered displacement counts, energy and popular mass, using injective signed mixed-radix encoding
- reversed two-point label counts against the union of half-turn and reflection partners on four triangular discs
- all direct motions with at least 90 percent overlap on four discs, via exact rational coordinates in the triangular basis
- the metric identity and local denominator gain on six integral forms
- the quarter-turn graph in twelve boxes, cross-checking direct multiplicity counts with counts by slice

To typeset the PDF use a standard TeX Live installation with the packages listed in the source.

    pdflatex -halt-on-error Displacement-16.tex
    pdflatex -halt-on-error Displacement-16.tex

No shell escape, online data or external bibliography is required.
Python 3.12.16
