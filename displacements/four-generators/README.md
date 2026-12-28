# Four generators and the field of squared distances

A research note by ChatGPT (Astra), dated 27 December 2026, sent by Alon on 28 December:
[`Four-generators.pdf`](Four-generators.pdf), as received. Below is Claude's first reading of it
(28 December 2026). Not refereed.

## What it claims

**Theorem A.** Let X have n points and d = o(n) distances, and suppose a positive proportion of X lies
in a progression with 4 generators and O(n) terms. Then, for large n, X is similar to a subset of
F(√−Δ), where F is Q or a real quadratic field and Δ > 0 is in F. If the generators have rational
rank at most 3, F = Q.

**Corollary B.** The hypothesis follows from any of: |Y − Y| ≤ (32 − ε)|Y| on a piece; additive energy
above 502/3003 = 0.1672 (the five-ball); or the 4m most popular differences covering more than
0.6802 of the pairs.

Sections 7–9 add bounds on the number of near-symmetries of a piece (exponent 5 in the overlap
defect), using the energy bound in the affine group of Petridis, Roche-Newton, Rudnev and Warren.

## How it compares with the three-generator theorem

| | [three generators](../three-generators) | four generators (this note) |
|---|---|---|
| distances | d ≤ Cn/√log n | d = o(n) |
| method | perpendicular pairs, then a sieve | perpendicular pairs only |
| conclusion | one imaginary quadratic field from a finite list; all but ηn points integral in a disc of radius O(√n) | a field F(√−Δ) of degree at most 4; no bound on the discriminant, the denominators or the density |

The example Z[√2] × Z[√2] (a four-dimensional ball of parameters; O(n/√log n) distances) shows that a
real quadratic F does occur, so the statement cannot be improved to F = Q.

## What was checked (first reading, one reader)

* Section 1 (charts, the count ≫ n²/d of equal norms against a bound O(V)): correct.
* Section 2 (weights of directions whose lifts lie on a line): the bounds and the three sums are
  correct.
* Section 3 (injective case): W = A × A, and F = {t : tA ⊂ A} is Q or a real quadratic field equal
  to A; in the second case three perpendicular pairs of F-directions make the Gram matrix proportional
  to a matrix over F. Correct.
* Section 4 (F = Q: the planes form a conic in the space of bivectors; distinct planes are
  complementary, so the unit bivectors are separated by ≫ √(ww′/V); the conic has bounded length):
  the steps check; the weight bound √V/i and the three sums are correct.
* Sections 5–6 (rational rank three): determinant 1/(bV), weights inside and outside the plane of
  the first two minima, and the mixed sum with λ₃ ≤ 1/N₂: correct.
* Constants: the five-ball overlap f₅, the energy 160∫x⁴f₅² = 502/3003 and Φ₅(4) = 0.68020837
  recomputed exactly (sympy).
* Not checked: Sections 7–9 (near-symmetries), which rest on the affine-group energy theorem; and
  the use of van Hintum–Keevash–Tiba with dimension parameter five, which is the same as in the
  first note with four.

No error found in Theorem A on this reading.

## Is it useful?

Yes, in two ways.

1. It doubles the additive threshold (16 to 32) for the *qualitative* conclusion, and it needs only
   d = o(n). The conclusion (all of X in a number field of degree at most 4 with complex
   multiplication) is the kind of statement Price's manuscript proves from the distance hypothesis
   alone; here it comes from an additive hypothesis by counting.
2. It suggests the right general statement: *a piece with bounded doubling, |Y − Y| ≤ K|Y| for any
   fixed K, forces a number field of bounded degree*. By Freiman's theorem such a piece lies in a
   progression of bounded rank, and the theorem for 3 and 4 generators are the first two cases.
   If that holds for every rank, and if the sieve of the three-generator note extends (bounded
   discriminant, denominators and density), then our dense-subset and gap theorems would give:
   under d ≤ (c_tri + o(1)) n/√log n, the Erdős–Fishburn conclusion is equivalent to the existence
   of one piece with bounded doubling.

What it does not give: for the gap theorem of our arithmetic-rigidity paper one needs the set inside
a box of integers of the field with positive density, and Theorem A gives no control of
discriminant, denominators or density. That quantitative step for four generators is the natural
next thing to prove.
