# Two factorizations of a pinned rotation

Start with Two-factors-collected.pdf. Its opening page links to each manuscript. Part I is also supplied as S19/Two-factors-expanded.pdf. It contains the two rotation proofs and all the campaign lemmas they use. Pages 17–25 of the separate PDF give the supporting proofs. Pages 26–29 give the new extensions, including the rank minus transcendence degree bound. Pages 30–33 separate the progression argument and the conditional application. Theorem 2 is proved before Theorem 1.

## Reading the earlier references

Numbers in the original Two-factors.pdf match the folders S01 through S18. The original [D] is in baseline. The collected volume follows the logical dependencies rather than the numerical order.

- The graph argument from [16] Section 9 is proved in A. The constant-doubling dilation statement from [13] is proved in B–D. The elementary argument in E–F replaces the two incidence inputs used in the original version.
- G–I supply the required field and moment facts from [14]. Sections 10–14 include the landmark, lifting and mark arguments. The new proof does not require the previous thresholds in [15]–[17].
- Appendix L gives a direct proof of the progression consequence used here. The finer dimension threshold from Shao in [7] is separate.
- For the conditional application see [7] Sections 1–12, [10] Sections 2 and 4–21, [11] Sections 1–23, [D] Section 14, and [9] Sections 12–17 for the limitation. The statements in older notes concerning what was open at the time are historical.
- Correction. The angular claims of [3] Sections 15–16 were withdrawn in [4] Sections 11–12. Do not use them. The earlier papers are included for reference. The core proof in Part I is independent of that argument.

These are mathematical research drafts. The energy supply for extremizers remains open. The field and support consequences use the unrefereed arithmetic inputs isolated in Appendices N–O. External papers are cited in the manuscripts and are not reproduced. In particular see [Arithmetic rigidity v3](https://hexagonmath.org/pdf/2612.04304v3) for the arithmetic statements and construction. The bounded-rank rotation tests use neither those arithmetic hypotheses nor the forward theorems of Price and Goel.

## Reproduction

Use Python 3.10 or newer without optimization. Run inside the extracted root.

    python3 S19/replay.py

This checks stored output for each included verification script. For just Part I run the following.

    (cd S18 && python3 check_factors.py) | diff -u S18/results.txt -
    (cd S19 && python3 check_expanded.py) | diff -u S19/results.txt -

To build the standalone paper, use a normal TeX Live installation.

    cd S19
    pdflatex -halt-on-error Two-factors-expanded.tex
    pdflatex -halt-on-error Two-factors-expanded.tex
    cd ..

The expanded TeX source is a single file. To reassemble the bookmarked volume from the supplied PDFs run python3 S19/assemble.py with PyMuPDF installed. It writes S19/Two-factors-collected.pdf. The individual tests use the standard library only. They check finite examples and identities, not the asymptotic proofs.

S19/Opposite-scales.pdf is a separate two-page research supplement on the residual mixed case. It uses the classical Guth–Katz bound and is not required by the main note. Its exact Gaussian examples are included in check_expanded.py.
