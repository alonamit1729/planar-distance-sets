"""Checks for the note "Any number of generators" (every-rank.tex).

V is a Q-subspace of the field Q(i, sqrt2, sqrt3) with a given basis u_1..u_r.
For a in V, L(a) = V cap iRa (the elements of V perpendicular to a).

Part 1 (exact, rational arithmetic): the dimension of L(a) for random a, which is r minus the
rank over Q of the numbers Re(conj(a) u_j).  Theorem 4 of the note: dim L(a) >= r/2 for all a
if and only if V = cK for a field K stable under conjugation.

Part 2 (floating point, directions compared to 1e-10): the number P(N) of pairs (a, b) of nonzero
elements with coordinates in [-N, N] and Re(conj(a) b) = 0, and the number R(N) of pairs with
b in Ra, both divided by the number of points.  Lemma 2 of the note: P <= R.

Run: python3 perpendicular.py > perpendicular.log   (numpy, sympy; under a minute)
"""
import itertools, random
import numpy as np
from sympy import Matrix, Rational

# elements of Q(i, sqrt2, sqrt3): dict index (bit0 = i, bit1 = sqrt2, bit2 = sqrt3) -> coefficient
SQ = {0: -1, 1: 2, 2: 3}

def mul(x, y):
    out = [0] * 8
    for p in range(8):
        if x[p] == 0: continue
        for q in range(8):
            if y[q] == 0: continue
            c = x[p] * y[q]
            for bit in range(3):
                if (p >> bit) & 1 and (q >> bit) & 1: c *= SQ[bit]
            out[p ^ q] += c
    return out

def conj(x):
    return [(-c if p & 1 else c) for p, c in enumerate(x)]

def elem(**kw):
    names = {'one': 0, 'i': 1, 's2': 2, 'is2': 3, 's3': 4, 'is3': 5, 's6': 6, 'is6': 7}
    x = [0] * 8
    for k, v in kw.items(): x[names[k]] = v
    return x

def value(x):
    vals = [1, 1j, 2 ** .5, 1j * 2 ** .5, 3 ** .5, 1j * 3 ** .5, 6 ** .5, 1j * 6 ** .5]
    return sum(c * v for c, v in zip(x, vals))

EXAMPLES = [
    ("Q(i)                       basis 1, i", [elem(one=1), elem(i=1)]),
    ("Q(i, sqrt2)                basis 1, i, sqrt2, i sqrt2", [elem(one=1), elem(i=1), elem(s2=1), elem(is2=1)]),
    ("Q(sqrt-3, sqrt2)           basis 1, i sqrt3, sqrt2, i sqrt6", [elem(one=1), elem(is3=1), elem(s2=1), elem(is6=1)]),
    ("not a field                basis 1, i, sqrt2, i sqrt3", [elem(one=1), elem(i=1), elem(s2=1), elem(is3=1)]),
    ("Q(i) + Q sqrt2 + Q sqrt3   basis 1, i, sqrt2, sqrt3", [elem(one=1), elem(i=1), elem(s2=1), elem(s3=1)]),
    ("Q(i) + Q sqrt2             basis 1, i, sqrt2", [elem(one=1), elem(i=1), elem(s2=1)]),
    ("Q(sqrt2) + Q(sqrt2) i sqrt3, basis 1, sqrt2, i sqrt3, i sqrt6 (a field: Q(sqrt2, sqrt-3))",
     [elem(one=1), elem(s2=1), elem(is3=1), elem(is6=1)]),
    ("not a field, rank 6        basis 1, i, sqrt2, i sqrt2, sqrt3, i sqrt3",
     [elem(one=1), elem(i=1), elem(s2=1), elem(is2=1), elem(s3=1), elem(is3=1)]),
    ("Q(i, sqrt2, sqrt3), rank 8", [[int(p == q) for p in range(8)] for q in range(8)]),
]

def dimL(basis, coeffs):
    a = [sum(c * u[p] for c, u in zip(coeffs, basis)) for p in range(8)]
    rows = []
    for u in basis:
        w = mul(conj(a), u)
        rows.append([Rational(w[p]) for p in (0, 2, 4, 6)])   # real part
    return len(basis) - Matrix(rows).rank()

def counts(basis, N):
    r = len(basis)
    vals = np.array([value(u) for u in basis])
    grid = np.array(list(itertools.product(range(-N, N + 1), repeat=r)))
    z = grid @ vals
    z = z[np.abs(z) > 1e-12]
    th = np.mod(np.angle(z), np.pi)
    th[th > np.pi - 1e-10] = 0.0
    th.sort()
    starts = np.concatenate(([0], np.nonzero(np.diff(th) > 1e-10)[0] + 1))
    reps = th[starts]
    sizes = np.diff(np.concatenate((starts, [len(th)])))
    R = int((sizes.astype(np.int64) ** 2).sum())
    perp = np.mod(reps + np.pi / 2, np.pi)
    perp[perp > np.pi - 1e-10] = 0.0
    j = np.searchsorted(reps, perp - 1e-10)
    j[j == len(reps)] = 0
    ok = np.abs(reps[j] - perp) < 2e-10
    P = int((sizes[ok].astype(np.int64) * sizes[j[ok]]).sum())
    return len(z), P, R

random.seed(1)
print("Part 1: dim L(a) for 20 random a with coordinates in [-50, 50] (minimum, maximum), against r/2")
for name, basis in EXAMPLES:
    r = len(basis)
    ds = [dimL(basis, [random.randint(-50, 50) for _ in range(r)]) for _ in range(20)]
    print(f"  r = {r}   dim L(a): min {min(ds)}, max {max(ds)}   r/2 = {r/2:g}   {name}")

print()
print("Part 2: P(N)/points and R(N)/points")
for name, basis in EXAMPLES[:6]:
    r = len(basis)
    print(" ", name)
    for N in ([4, 8, 16, 32, 64, 128] if r == 2 else [4, 8, 16, 32] if r == 3 else [2, 4, 6, 8, 10]):
        n, P, R = counts(basis, N)
        print(f"    N = {N:4d}   points {n:8d}   P/points {P/n:8.3f}   R/points {R/n:8.3f}")
