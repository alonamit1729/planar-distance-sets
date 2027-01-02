#!/usr/bin/env python3
"""Points and distinct distances of discs of the triangular and the square lattice.

No proof of the paper uses this script. It supports the remark after Corollary E
(Section 1.3), which compares the regular (2k+1)-gon, with 2k+1 points and exactly k
distinct distances, with subsets of the triangular lattice Z[omega].

For each lattice the script grows discs around three centres (a lattice point, the
midpoint of an edge, the centre of a triangle of the triangular lattice, or of a square
of the square lattice) and records, for every k up to KMAX, the largest number L(k) of
points of such a disc with at most k distinct distances. Squared distances between
lattice points are norms, so every count is exact; squared distances from a centre are
compared exactly, after scaling to integers.

It prints
  * the k in 2..KMAX for which the regular (2k+1)-gon has at least the proportion
    c_tri/c_sq of L_tri(k), that is, L_tri(k) <= (2k+1) c_sq/c_tri, using the
    enclosure 0.72401807 < c_tri/c_sq < 0.7241 certified by constants.py (a k for
    which the enclosure does not decide is reported as such);
  * L_tri(k), L_sq(k) and their ratio for a few k, and the smallest and largest ratio
    L_sq(k)/L_tri(k) for 10 <= k <= KMAX.

L(k) is only a lower bound for the largest number of points with at most k distances,
since the extremal sets need not be discs (for k = 7 the best disc has 14 points, and
g(7) = 16).

Usage: python3 discs.py [KMAX]      (default KMAX = 400; about a minute)
"""
import sys
from fractions import Fraction

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 400

# Centres as (u, v) in the basis (1, omega) of Z[omega] or (1, i) of Z[i].
TRI_CENTRES = [(Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(0)),
               (Fraction(2, 3), Fraction(1, 3))]
SQ_CENTRES = [(Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(0)),
              (Fraction(1, 2), Fraction(1, 2))]


def norm(kind, s, t):
    """Squared absolute value of s + t*omega (kind 'tri') or s + t*i (kind 'sq')."""
    return s * s - s * t + t * t if kind == 'tri' else s * s + t * t


def disc_counts(kind, centre, kmax):
    """best[D] = largest number of points of a disc around centre with exactly D
    distinct distances, for the discs met while D <= kmax."""
    u, v = centre
    best = {}
    radius = 4
    while True:
        pts = []
        for a in range(-2 * radius - 2, 2 * radius + 3):
            for b in range(-2 * radius - 2, 2 * radius + 3):
                d2 = norm(kind, a - u, b - v)
                if d2 <= radius * radius:
                    pts.append((d2, a, b))
        pts.sort()
        norms = set()
        i, n = 0, len(pts)
        done = False
        while i < n:
            j = i
            while j < n and pts[j][0] == pts[i][0]:
                j += 1
            for (_, a, b) in pts[i:j]:
                for (_, c, d) in pts[:j]:
                    if (a, b) != (c, d):
                        norms.add(norm(kind, a - c, b - d))
            D = len(norms)
            if D > kmax:
                done = True
                break
            if j > best.get(D, 0):
                best[D] = j
            i = j
        if done:
            return best
        radius *= 2  # the disc never exceeded kmax distances: start again, larger


def largest(kind, centres, kmax):
    best = {}
    for c in centres:
        for D, m in disc_counts(kind, c, kmax).items():
            best[D] = max(best.get(D, 0), m)
    L, cur = [0] * (kmax + 1), 0
    for k in range(1, kmax + 1):
        cur = max(cur, best.get(k, 0))
        L[k] = cur
    return L


def main():
    lt = largest('tri', TRI_CENTRES, KMAX)
    ls = largest('sq', SQ_CENTRES, KMAX)
    lo, hi = Fraction(72401807, 10 ** 8), Fraction(7241, 10 ** 4)  # lo < c_tri/c_sq < hi
    keeps, undecided = [], []
    for k in range(2, KMAX + 1):
        if (2 * k + 1) >= hi * lt[k]:
            keeps.append(k)          # (2k+1)/L_tri(k) >= hi > c_tri/c_sq
        elif (2 * k + 1) > lo * lt[k]:
            undecided.append(k)
    print(f"KMAX = {KMAX}")
    print("k in 2..KMAX where the (2k+1)-gon has at least c_tri/c_sq of L_tri(k):")
    print("  ", keeps)
    if keeps:
        print(f"  largest such k: {max(keeps)}; for every k from {max(keeps) + 1} to {KMAX}"
              " the discs have more than (2k+1) c_sq/c_tri points"
              + ("" if not [k for k in undecided if k > max(keeps)] else " (except undecided k)"))
    print("undecided by the enclosure:", undecided)
    print()
    print("   k  L_tri(k)  L_sq(k)  L_sq/L_tri  (2k+1)/L_tri")
    for k in [7, 8, 10, 20, 30, 40, 49, 50, 60, 80, 100, 150, 200, 300, 400]:
        if k <= KMAX:
            print(f"{k:4d}  {lt[k]:8d}  {ls[k]:7d}  {ls[k] / lt[k]:10.3f}  {(2 * k + 1) / lt[k]:12.3f}")
    ratios = [ls[k] / lt[k] for k in range(10, KMAX + 1)]
    print()
    print(f"L_sq(k)/L_tri(k) for 10 <= k <= {KMAX}: min {min(ratios):.3f}, max {max(ratios):.3f}")


if __name__ == '__main__':
    main()
