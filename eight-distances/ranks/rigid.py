"""The listed sets with 14 to 17 points and eight distances are infinitesimally rigid and pairwise not similar.  Exact; standard library only.

Every set of sets-N.json is rebuilt from its matrix of ranks: in the triangular lattice, in the square lattice, or on the vertices of a regular
M-gon with its centre.  The Jacobian of the equations "equal distances stay equal" has 2N columns, and the similarities give a kernel of dimension
4, so its rank is at most 2N - 4.  It is computed modulo a prime p, which can only lower it:
  lattices   the entries are integers, p = 2^31 - 1;
  M-gon      with u = x + iy, v = x - iy the vertices are (z^k, z^-k), z = e^(2 pi i/M), the squared distance is uv, and the entries are in Z[z].
             An element of order M in F_p is a zero of the M-th cyclotomic polynomial, so z can be sent to it.
Which distances are equal, and their order, is decided before the reduction, by integers.  For the second claim, each point has a vector: how often
each of the eight distances occurs at it, the distances in increasing order.  The sorted list of the N vectors does not change under similarities.
The approach (minors modulo a prime, roots of unity in F_p, the lists of vectors) was proposed by ChatGPT, with a program for N = 14; this program is new.
    python3 rigid.py [N ...]"""
import json, os, sys
from itertools import combinations
from math import isqrt, pi, sin

HERE = os.path.dirname(os.path.abspath(__file__))


def is_prime(p):
    return p > 1 and all(p % q for q in range(2, isqrt(p) + 1))


class Lattice:
    """points (a, b) with squared length a^2 + c a b + b^2"""
    def __init__(self, c):
        self.c, self.p = c, 2**31 - 1
        self.places = [(a, b) for a in range(-6, 7) for b in range(-6, 7)]
        self.start = [(0, 0)]

    def key(self, s, t):
        a, b = s[0] - t[0], s[1] - t[1]
        return a * a + self.c * a * b + b * b

    size = staticmethod(float)                      # the squared distance that belongs to a key

    def gradient(self, s, t):
        a, b = s[0] - t[0], s[1] - t[1]
        return 2 * a + self.c * b, 2 * b + self.c * a


class Polygon:
    """vertices 0, ..., M-1 of the regular M-gon with radius 1, and None for the centre"""
    def __init__(self, M):
        self.M = M
        self.p = next(p for p in range(10**6 // M * M + 1, 10**8, M) if is_prime(p))
        self.z = next(z for z in (pow(g, (self.p - 1) // M, self.p) for g in range(2, self.p)) if all(pow(z, k, self.p) != 1 for k in range(1, M)))
        assert pow(self.z, M, self.p) == 1
        self.places = self.start = list(range(M)) + [None]

    def key(self, s, t):
        """the chord over k steps is 2 sin(pi k/M), and the radius is the chord over M/6 steps: 6k and M are in the order of the distances"""
        if s is None or t is None:
            return 0 if s is t else self.M
        k = abs(s - t)
        return 6 * min(k, self.M - k)

    def size(self, key):
        return 4 * sin(pi * key / (6 * self.M))**2

    def gradient(self, s, t):
        (u, v), (u1, v1) = ((0, 0) if x is None else (pow(self.z, x, self.p), pow(self.z, -x, self.p)) for x in (s, t))
        return v - v1, u - u1


def rebuild(model, keys, R):
    """points of the model whose distances have the ranks R"""
    P = []

    def go():
        if len(P) == len(R):
            return True
        for x in model.places if P else model.start:
            if all(model.key(x, y) == keys[R[len(P)][i]] for i, y in enumerate(P)):
                P.append(x)
                if go():
                    return True
                P.pop()
        return False
    assert go(), 'not in the model'
    return P


def rank(rows, p, enough):
    """rank modulo p; stops at enough, which is known to be an upper bound"""
    basis = {}
    for r in rows:
        r = [x % p for x in r]
        for c in range(len(r)):
            if r[c]:
                if c in basis:
                    f = r[c]
                    r = [(x - f * y) % p for x, y in zip(r, basis[c])]
                else:
                    inv = pow(r[c], -1, p)
                    basis[c] = [x * inv % p for x in r]
                    break
        if len(basis) == enough:
            break
    return len(basis)


def jacobian(model, P):
    first = {}
    for i, j in combinations(range(len(P)), 2):
        g, h = model.gradient(P[i], P[j])
        row = [0] * (2 * len(P))
        row[2*i:2*i+2], row[2*j:2*j+2] = (g, h), (-g, -h)
        k = model.key(P[i], P[j])
        if k in first:
            yield [x - y for x, y in zip(row, first[k])]
        else:
            first[k] = row


MODELS = {'triangular': Lattice(1), 'square': Lattice(0), **{str(M): Polygon(M) for M in (14, 15, 16, 17)}}


def model_and_keys(ratios, name):
    if 'lattice' in name:
        assert all(x == int(x) for x in ratios)
        return MODELS[name.split()[0]], [int(x) for x in ratios]
    m = MODELS[name.split()[1].split('-')[0]]
    keys = [6 * k for k in range(1, m.M // 2 + 1)] + ([m.M] if 'centre' in name else [])
    return m, sorted(keys)


def check(N):
    vectors = set()
    sets = json.load(open(os.path.join(HERE, f'sets-{N}.json')))
    for ratios, ranks, name in sets:
        model, keys = model_and_keys(ratios, name)
        assert len(keys) == 8 and keys == sorted(set(keys)) and set(ranks) == set(range(8)) and len(ranks) == N * (N - 1) // 2
        assert all(abs(model.size(k) / model.size(keys[0]) - x) < 2e-6 for k, x in zip(keys, ratios))
        R = [[None] * N for _ in range(N)]
        for (i, j), r in zip(combinations(range(N), 2), ranks):
            R[i][j] = R[j][i] = r
        P = rebuild(model, keys, R)
        assert len(set(P)) == N and rank(jacobian(model, P), model.p, 2 * N - 4) == 2 * N - 4, (N, name)
        vectors.add(tuple(sorted(tuple(row.count(r) for r in range(8)) for row in R)))
    assert len(vectors) == len(sets)
    print(f'{N} points: {len(sets)} sets, all with rank {2 * N - 4}, no two similar', flush=True)


if __name__ == '__main__':
    assert is_prime(2**31 - 1)
    print('polygons:', ', '.join(f'M = {M}: p = {MODELS[str(M)].p}, z = {MODELS[str(M)].z}' for M in (14, 15, 16, 17)))
    for N in map(int, sys.argv[1:] or (14, 15, 16, 17)):
        check(N)
