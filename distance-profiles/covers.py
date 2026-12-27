"""Section 6 of the note: the constraints that hold for every planar set, checked on the sets with exactly g(d) points
(d = 3..8, the Fixed Distances table).

For each set: the least slack in m_p(r) <= 2 d_q + 1 over all p != q (two-point table), the least product d_p d_q
against (n - 2)/2, the largest entry at a vertex of the convex hull against d + 1, and for every k the least vertex
cover of the union of k distance graphs against the deletion bound g(d) - g(d - k) (Proposition "Deletion").

Run: python3 covers.py > covers.log   (seconds; needs the website checkout, as ../shortest-distances/graphs.py)
"""
import itertools, os, sys
import numpy as np
from scipy.spatial import ConvexHull

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shortest-distances'))
from graphs import sets, classes  # noqa: E402

G = {0: 1, 1: 3, 2: 4, 3: 7, 4: 9, 5: 12, 6: 13, 7: 16, 8: 19}


def vertex_cover(n, edges):
    """Least vertex cover, by branching on an uncovered edge."""
    best = [n]

    def rec(E, k):
        if k >= best[0]:
            return
        if not E:
            best[0] = k; return
        u, v = E[0]
        rec([e for e in E if u not in e], k + 1)
        rec([e for e in E if v not in e], k + 1)
    rec(edges, 0)
    return best[0]


def main():
    print('set | least slack of m_p(r) <= 2 min_{q != p} d_q + 1 | min d_p d_q vs (n-2)/2 | max entry at hull vertex vs d+1 | '
          'tau_k / (g(d) - g(d-k)) for k = 1..d')
    for n, d, dim, card, z, lab in sets():
        if dim or d not in G or n != G[d]:
            continue
        R, _, _ = classes(z, d)
        M = np.array([[int(np.sum(R[i] == k)) for k in range(1, d + 1)] for i in range(n)])
        dp = (M > 0).sum(1)
        E = {k: [(i, j) for i in range(n) for j in range(i + 1, n) if R[i, j] == k] for k in range(1, d + 1)}
        taus = []
        for k in range(1, d + 1):
            t = min(vertex_cover(n, sum((E[r] for r in S), [])) for S in itertools.combinations(range(1, d + 1), k))
            assert t >= G[d] - G[d - k]
            taus.append('%d/%d' % (t, G[d] - G[d - k]))
        H = ConvexHull(np.c_[z.real, z.imag]).vertices
        slack = min(2 * min(dp[q] for q in range(n) if q != p) + 1 - M[p].max() for p in range(n))
        assert slack >= 0
        print('(%d,%d) #%d %s | %d | %d vs %.1f | %d vs %d | %s' % (
            n, d, card, lab[:50], slack, min(dp[i] * dp[j] for i in range(n) for j in range(i + 1, n)),
            (n - 2) / 2, max(M[i].max() for i in H), d + 1, ' '.join(taus)))


if __name__ == '__main__':
    main()
