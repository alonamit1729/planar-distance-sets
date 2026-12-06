"""How far does each fourteen-point seven-distance set extend?

Checks the statements after the proof of Theorem 22 (fourteen points) of the paper
(../paper/seven-distances.pdf), using the 81 lattice sets of result.json, the sixteen-point sets
E1, E2 and the fifteen-point set F:

* deleting a point of F gives five congruence classes; one of them, F minus (1,-2), (-2,2) or (2,1),
  is also E1 minus two points, so exactly four lie in no sixteen-point set;
* of the 81 lattice sets, 77 are contained in E1 or E2 and the other four are F minus a point;
* the ratios of squared distances of R13, R14 and R15 are irrational (degree > 1), so none of
  these, nor R13 with its centre, lies in a lattice set.

Hence the 84 fourteen-point classes split 77 (extend to 16) / 5 (to 15 but not 16:
R15 minus a vertex and four F minus a point) / 2 (R14, R13 with centre: not even to 15).

Points are in triangular coordinates (a, b) = a*(1,0) + b*(1/2, sqrt(3)/2).
Congruence is decided by fewdist.congruence_key (canonical form of the full table of squared
distances). Run:  python3 extensions.py   (a few seconds)
"""
import json
import os
import sys
from fractions import Fraction
from itertools import combinations

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import fewdist  # noqa: E402

H = [(a, b) for a in range(-2, 3) for b in range(-2, 3) if a * a + a * b + b * b in (0, 1, 3)]
E1 = H + [(-2, 0), (-2, 2), (0, -2)]
E2 = H + [(-2, 0), (0, 2), (2, -2)]
F = [p for p in H if p not in [(-1, -1), (-2, 1)]] + [(2, 0), (0, 2), (-2, 2), (2, 1)]


def key(points):
    conf = fewdist.Configuration([(Fraction(a), Fraction(b)) for a, b in points],
                                 Fraction(1), Fraction(1), Fraction(1, 2))
    return fewdist.congruence_key(conf)


def minus(S, *pts):
    return [p for p in S if p not in pts]


def main():
    assert len(H) == 13 and len(E1) == len(E2) == 16 and len(F) == 15
    in16 = {key(c) for E in (E1, E2) for c in combinations(E, 14)}

    # deleting a point of F
    classes = {}
    for p in F:
        classes.setdefault(key(minus(F, p)), []).append(p)
    print(f'F minus a point: {len(classes)} congruence classes')
    for k, pts in classes.items():
        print(f'  delete one of {pts}: contained in E1 or E2: {k in in16}')
    assert len(classes) == 5 and all(len(v) == 3 for v in classes.values())
    shared = [k for k in classes if k in in16]
    assert len(shared) == 1 and sorted(classes[shared[0]]) == [(-2, 2), (1, -2), (2, 1)]
    assert key(minus(E1, (1, -2), (2, -1))) == shared[0]
    print('  F minus (2,1) is congruent to E1 minus (1,-2), (2,-1)')
    sym = sum(1 for p in F if key(minus(F, p)) == key(minus(F, F[0])))
    print(f'  (each class has {sym} deletions; |Sym F| = 3)')

    # the 81 lattice sets
    data = json.load(open(os.path.join(HERE, 'result.json')))
    lattice = []
    for s in data['sets']:
        assert (s['A'], s['B'], s['C']) == ('1', '1', '1/2')
        lattice.append(key([(int(Fraction(a)), int(Fraction(b))) for a, b in s['points']]))
    assert len(set(lattice)) == 81
    n16 = sum(k in in16 for k in lattice)
    nF = sum(k in classes for k in lattice)
    onlyF = sum(k in classes and k not in in16 for k in lattice)
    neither = sum(k not in classes and k not in in16 for k in lattice)
    print(f'81 lattice sets: {n16} in E1 or E2, {nF} are F minus a point, {onlyF} only in F, {neither} in neither')
    assert (n16, nF, onlyF, neither) == (77, 5, 4, 0)

    # regular polygons: ratio of the two smallest squared chords is 4 cos^2(pi/m)
    x = sp.Symbol('x')
    for m in (13, 14, 15):
        mp = sp.minimal_polynomial(4 * sp.cos(sp.pi / m) ** 2, x)
        print(f'R{m}: |d2|/|d1|^2 = 4cos^2(pi/{m}), minimal polynomial {mp}')
        assert sp.degree(mp, x) > 1

    print('Split of the 84 classes: 77 extend to 16; 5 to 15 but not 16; 2 not at all.')


if __name__ == '__main__':
    main()
