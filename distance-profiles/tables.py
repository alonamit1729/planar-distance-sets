"""Two-point tables. For p != q in X and t = |pq|, T_pq(r, s) = #{x in X - {p, q}: |xp| = r, |xq| = s}; its entries are
0, 1, 2 (2 = a pair of mirror images in the line pq). Per set, over all pairs p != q:

  fill      occupied cells / (d_p d_q)          (Erdos's bound n - 2 <= 2 d_p d_q is tight only when this is near 1)
  adm       occupied cells / admissible cells   (admissible: r in D_p, s in D_q with |r - s| <= t <= r + s)
  twos      mirror pairs / (n - 2)              (mean over pairs, and the largest: the line pq is then an axis of
                                                 near-symmetry)
  bis       mean number of points of X on the perpendicular bisector of a pair, against (n - 1)/d - 1 (Cauchy-Schwarz)
  line      k = the largest number of collinear points, and k n / d^2 (a line with k points forces n <= k + C(d^2/k + d),
            Proposition "rich line" of the note)

Sets: the sets with g(d) points of the table (d = 3..8), the best lattice sets of ../shortest-distances (d <= 48, every
fourth), lattice discs with R^2 <= 100. Squared distances are exact integers for lattice sets.

Run: python3 tables.py > tables.log   (about a minute; needs the website checkout, as profiles.py)
"""
import json, math, os, sys
import numpy as np
from profiles import sets, classes, disc, G, HERE


def max_collinear(z):
    n = len(z); best = 2
    for p in range(n):
        w = np.delete(z, p) - z[p]
        ang = np.round(np.mod(np.angle(w), np.pi) * 1e7).astype(np.int64)
        _, c = np.unique(ang, return_counts=True); best = max(best, int(c.max()) + 1)
    return best


def table_stats(K, name, z):
    """K: n x n matrix of distance classes (0 on the diagonal, positive integers, equal = same distance); also the
    actual distances via the global array dist[class]."""
    C, dist = K
    n = len(C); d = len(np.unique(C[C > 0]))
    fill = adm = twos = 0.0; best = 0; npairs = 0
    seen = [set(C[i][C[i] > 0].tolist()) for i in range(n)]
    I = 0
    for i in range(n):
        vals, cnt = np.unique(C[i][C[i] > 0], return_counts=True); I += int((cnt * (cnt - 1)).sum())
    for p in range(n):
        for q in range(p + 1, n):
            t = dist[C[p, q]]
            mask = np.ones(n, bool); mask[[p, q]] = False
            cells = C[p][mask] * 100000 + C[q][mask]
            u, c = np.unique(cells, return_counts=True)
            tw = int((c == 2).sum()); occ = len(u)
            Dp = np.array([dist[k] for k in seen[p]]); Dq = np.array([dist[k] for k in seen[q]])
            A = int(((np.abs(Dp[:, None] - Dq[None, :]) <= t + 1e-9) & (Dp[:, None] + Dq[None, :] >= t - 1e-9)).sum())
            fill += occ / (len(seen[p]) * len(seen[q])); adm += occ / A; twos += tw / (n - 2)
            best = max(best, tw); npairs += 1
    k = max_collinear(z)
    print('%-34s n=%4d d=%3d  fill %.3f  adm %.3f  twos mean %.3f max %.3f  bis %.2f vs %.2f  line k=%d kn/d^2=%.2f' % (
        name, n, d, fill / npairs, adm / npairs, twos / npairs, best / (n - 2), I / (n * (n - 1)), (n - 1) / d - 1,
        k, k * n / d ** 2))


def from_coords(z, d):
    R, _, _ = classes(z, d)
    Dm = np.abs(z[:, None] - z[None, :])
    dist = {k: float(Dm[R == k].mean()) for k in range(1, d + 1)}
    return R, dist


def from_lattice(a, b, sign):
    da = a[:, None] - a[None, :]; db = b[:, None] - b[None, :]; N = da * da + sign * da * db + db * db
    dist = {int(v): math.sqrt(v) for v in np.unique(N[N > 0])}
    return N, dist


def main():
    print('== sets with g(d) points (table) ==')
    for n, d, dim, card, z, lab in sets():
        if not dim and d in G and n == G[d]:
            table_stats(from_coords(z, d), '(%d,%d) %s' % (n, d, lab[:24]), z)
    print('\n== best lattice sets ==')
    B = json.load(open(os.path.join(HERE, '..', 'shortest-distances', 'lattice_best.json')))
    for k in sorted(B, key=int)[::4]:
        P = np.array(B[k]['points'])
        table_stats(from_lattice(P[:, 0], P[:, 1], -1), 'best set, %s distances' % k, P[:, 0] + P[:, 1] * np.exp(2j * np.pi / 3))
    print('\n== discs ==')
    for R2 in (7, 13, 31, 49, 100):
        a, b = disc(R2)
        table_stats(from_lattice(a, b, 1), 'disc |z|^2 <= %d' % R2, a + b * np.exp(1j * np.pi / 3))


if __name__ == '__main__':
    main()
