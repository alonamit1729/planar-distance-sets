"""Model sets of Z[zeta_5] (pentagonal sets): the graph G of shortest distances has girth at least 5.

X(P, Q) = { v in Z[zeta_5] : |v|^2 <= P, |v*|^2 <= Q }, where v -> v* is the conjugation zeta_5 -> zeta_5^2.
Write s = phi^k for the largest power of the golden ratio phi below 2 sqrt(Q). The note proves: the shortest
distance of X is phi^-k (if P is large), G has no 3-cycle and no 4-cycle, it has 5-cycles when s < 1.902 sqrt(Q),
and it is a matching when s > 1.902 sqrt(Q).

1. Small sets, checked directly: for several ratios s / sqrt(Q) builds X, finds the shortest distance by a
   nearest-neighbour search (floating point; the candidates differ by a factor phi), and prints edges, degrees, girth.
2. Two sets with n >= 2d + 2, counted by pentagonal.c (build: gcc -O2 -o pentagonal pentagonal.c -lm):
   n exactly, and an upper bound for d, the number of relative norms |v|^2 of the vectors v != 0 of the doubled window.
   For each, exhibits a pair at the shortest distance and (first set) a 5-cycle inside X.

Run: python3 pentagonal.py   (pip install numpy scipy; about a minute). Output: pentagonal.log
"""
import collections, math, os, subprocess
import numpy as np
from scipy.spatial import cKDTree

PHI = (1 + 5 ** 0.5) / 2
Z = np.exp(2j * np.pi / 5)
PHYS = np.array([1, Z, Z ** 2, Z ** 3]); INT = np.array([1, Z ** 2, Z ** 4, Z ** 6])
HERE = os.path.dirname(os.path.abspath(__file__))


def norms(a):
    a0, a1, a2, a3 = a.T
    A = a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3; B1 = a0 * a1 + a1 * a2 + a2 * a3; B2 = a0 * a2 + a1 * a3 + a0 * a3
    x = A - B1; y = B1 - B2
    return x + y * PHI, x + y * (1 - PHI)          # |v|^2, |v*|^2


def model_set(P, Q):
    B = int(math.sqrt((P + Q) / 1.25)) + 2; r = np.arange(-B, B + 1)
    a = np.stack(np.meshgrid(r, r, r, r, indexing='ij'), -1).reshape(-1, 4)
    nu, nup = norms(a)
    return a[(nu <= P) & (nup <= Q)]


def graph(P, Q):
    a = model_set(P, Q); v = a @ PHYS; n = len(a); pts = np.c_[v.real, v.imag]; T = cKDTree(pts)
    m = T.query(pts, k=2)[0][:, 1].min()
    adj = collections.defaultdict(list)
    pairs = T.query_pairs(m * (1 + 1e-9))
    for i, j in pairs:
        adj[i].append(j); adj[j].append(i)
    best = 0
    for s in list(adj):
        dist = {s: 0}; par = {s: -1}; q = [s]
        for x in q:
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1; par[y] = x; q.append(y)
                elif par[x] != y and (best == 0 or dist[x] + dist[y] + 1 < best):
                    best = dist[x] + dist[y] + 1
    deg = collections.Counter(len(adj[i]) for i in range(n))
    return n, m, len(pairs), best, dict(sorted(deg.items()))


def unit(k):
    """Coefficients of phi^-k in the basis 1, zeta, zeta^2, zeta^3; 1/phi = zeta + zeta^4 = -1 - zeta^2 - zeta^3."""
    def mul(p, q):
        r = [0] * 7
        for i in range(4):
            for j in range(4):
                r[i + j] += p[i] * q[j]
        for e in (6, 5, 4):                         # zeta^4 = -1 - zeta - zeta^2 - zeta^3
            c = r[e]; r[e] = 0
            for t in range(4):
                r[e - 4 + t] -= c
        return r[:4]
    u = [1, 0, 0, 0]
    for _ in range(k):
        u = mul(u, [-1, 0, -1, -1])
    return np.array(u)


def witness(P, Q, k, pentagon):
    """A point p of X with p + u in X (u = phi^-k), and if asked a 5-cycle p, p+u, p+u+u zeta, ... in X."""
    u = unit(k); assert abs(abs(u @ PHYS) - PHI ** -k) < 1e-9
    zeta = lambda a: np.array([-a[3], a[0] - a[3], a[1] - a[3], a[2] - a[3]])        # multiplication by zeta
    steps = [u]
    for _ in range(4):
        steps.append(zeta(steps[-1]))              # u, u zeta, ..., u zeta^4: sum 0; a regular pentagon in the
    assert not np.any(sum(steps))                  # plane, a pentagram after zeta -> zeta^2
    r = np.arange(-14, 15)
    a = np.stack(np.meshgrid(r, r, r, r, indexing='ij'), -1).reshape(-1, 4)
    ok = np.ones(len(a), bool); offs = [np.zeros(4, int)]
    for st in (steps[:4] if pentagon else steps[:1]):
        offs.append(offs[-1] + st)
    for o in offs:
        nu, nup = norms(a + o); ok &= (nu <= P - 1e-6) & (nup <= Q - 1e-6)
    if not ok.any():
        return None
    p0 = a[np.argmax(ok)]
    return [tuple(int(t) for t in p0 + o) for o in offs]


if __name__ == '__main__':
    out = ['1. Small sets: k, s/sqrt(Q), P: n, shortest distance (phi^-k), edges, girth (0 = no cycle), degrees']
    for k, ratio, P in [(3, 1.3, 60.5), (3, 1.5, 60.5), (3, 1.7, 60.5), (3, 1.95, 60.5), (4, 1.5, 40.5), (2, 1.5, 150.5)]:
        n, m, e, g, deg = graph(P, (PHI ** k / ratio) ** 2)
        assert abs(m - PHI ** -k) < 1e-9
        out.append('   k=%d s/sqrt(Q)=%.2f P=%.1f: n=%d, shortest %.6f (%.6f), edges %d, girth %d, degrees %s'
                   % (k, ratio, P, n, m, PHI ** -k, e, g, deg))
    out.append('2. Sets with n >= 2d + 2 (k = 7):')
    for ratio, P, pent in [(1.5, 450.5, True), (1.95, 760.5, False)]:
        Q = (PHI ** 7 / ratio) ** 2
        res = subprocess.run([os.path.join(HERE, 'pentagonal'), repr(P), repr(Q)], capture_output=True, text=True).stdout.strip()
        out.append('   s/sqrt(Q)=%.2f: %s' % (ratio, res))
        out.append('      %s in X (coefficients in 1, zeta, zeta^2, zeta^3): %s'
                   % ('5-cycle of G' if pent else 'edge of G', witness(P, Q, 7, pent)))
    open(os.path.join(HERE, 'pentagonal.log'), 'w').write('\n'.join(out) + '\n'); print('\n'.join(out))
