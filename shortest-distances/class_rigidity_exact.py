"""Exact version of the class test of Section 6 for the sets with 8 distances and 14 to 17 points.

Uses the exact machinery of ../eight-distances/ranks/rigid.py (each set rebuilt in a lattice or on a regular
polygon, Jacobian rank modulo a prime, which can only lower the rank).  The rows are the equations "the pairs of
one class stay equal", restricted to a set S of classes; rank 2N - 4 modulo p proves that the classes of S
determine the set to first order.

For N = 14, ..., 17 points it finds the least number (1, 2 or 3) of classes that determine each set.

Run: python3 class_rigidity_exact.py        (standard library; a few minutes; output class_rigidity_exact.log)
"""
import json, os, sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
RANKS = os.path.join(HERE, '..', 'eight-distances', 'ranks')
sys.path.insert(0, RANKS)
import rigid  # noqa: E402


def jacobian(model, P, allowed):
    first = {}
    for i, j in combinations(range(len(P)), 2):
        k = model.key(P[i], P[j])
        if k not in allowed:
            continue
        g, h = model.gradient(P[i], P[j])
        row = [0] * (2 * len(P))
        row[2*i:2*i+2], row[2*j:2*j+2] = (g, h), (-g, -h)
        if k in first:
            yield [x - y for x, y in zip(row, first[k])]
        else:
            first[k] = row


def determines(model, P, keys, S):
    N = len(P)
    return rigid.rank(jacobian(model, P, {keys[r] for r in S}), model.p, 2 * N - 4) == 2 * N - 4


def main():
    for N in (17, 16, 15, 14):
        sets = json.load(open(os.path.join(RANKS, f'sets-{N}.json')))
        need = {1: 0, 2: 0, 3: 0, 'more than 3': 0}
        shortest = two = pair = 0
        for ratios, ranks, name in sets:
            model, keys = rigid.model_and_keys(ratios, name)
            R = [[None] * N for _ in range(N)]
            for (i, j), r in zip(combinations(range(N), 2), ranks):
                R[i][j] = R[j][i] = r
            P = rigid.rebuild(model, keys, R)
            for m in (1, 2, 3):
                good = [S for S in combinations(range(8), m) if determines(model, P, keys, S)]
                if good:
                    need[m] += 1
                    shortest += m == 1 and (0,) in good
                    two += m == 2 and (0, 1) in good
                    pair += m == 2 and any(S[0] == 0 for S in good)
                    break
            else:
                need['more than 3'] += 1
        print(f'{N} points, 8 distances, {len(sets)} sets. Least number of classes that determine the set: {need}. '
              f'Of those with 1: the shortest class does it in {shortest}. Of those with 2: the shortest and one other '
              f'class in {pair}, the two shortest in {two}.', flush=True)


main()
