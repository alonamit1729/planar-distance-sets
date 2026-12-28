# The missing norms of a lattice hexagon

Research note for Alon Amit, 28 December 2026.

The baseline is Claude's rate.tex, pinned at
https://github.com/alonamit1729/planar-distance-sets/blob/a620be5f7e846095e369e40aa6c247ec5b475795/disks-and-hexagons/rate.tex

## Reading guide

- Sections 2 and 3 give a short independent disproof of the proposed exponent. Only one large split prime is needed.
- Section 4 proves stronger-than-polyloglog gains in a fixed annulus. The matching exponential scale there is in Section 6.
- Sections 5–9 prove the full asymptotic. The two steps most useful to check independently are the replacement of the angles at fixed radial resolution in Lemma 2 and the uniform integrability argument in Lemma 4. The factor of two in the constant comes from pairing global sign reversals.
- Sections 10 and 11 give the location of the missed norms and the disk comparison.
- Section 12 separates exact finite counts from the asymptotic and from numerical approximations.

## Reproduction

Use Python 3.9+ with the standard library. No network access or checkout is required.

    python3 verify_hexagon_rate.py --full --constants

The captured output is full-checks.txt. Omitting --full stops at N=1000. Omitting --constants skips all floating-point computations. The final printed decimals may depend on the math library. All counts and assertions are exact. W sums reciprocals of the numbers of representations modulo units, retaining conjugates. The semiprimes column includes all missed products of two primes. The squarefree_split_pairs column restricts to distinct primes congruent to 1 modulo 3.

Build the PDF with Tectonic or two passes of XeLaTeX on Hexagon-rate.tex. The finite checks are independent tests of the examples and counts. The proofs are mathematical arguments, not machine-checked certificates.
