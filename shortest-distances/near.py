"""Sets close to the maximum: the graph G of the shortest distance and the graph G* of the typical nearest-neighbour
distance, for every rigid set of the Fixed Distances table with n >= 0.75 g(d) points (d = 3..8).

G* joins the pairs at the distance delta*, the most common value of "distance from a point to its nearest neighbour"
(ties: the smaller value). G = G* unless most points have their nearest neighbour farther away than the shortest distance.

For each cell: how many sets have G* different from G (all sets of the cell); how many have no triangle (regular polygons with 2d or 2d+1
vertices, with or without the centre, and their relatives: for small d these still have 0.75 g(d) points); and over
the sets with a triangle, the least number of triangles and of edges of G, the largest degree and the largest
component. "bound" is T - 6 (g(d) - n), where T is the largest number of triangles (edges) of a set with g(d) points:
each missing point costs at most 6.

Run: python3 near.py > near.log   (about 20 seconds); writes near.json
"""
import collections, json, os
import numpy as np
from graphs import sets, classes, components, HERE

G = {3: 7, 4: 9, 5: 12, 6: 13, 7: 16, 8: 19}


def tri(A):
    n = len(A)
    return sum(1 for i in range(n) for j in range(i + 1, n) if A[i, j] for k in range(j + 1, n) if A[i, k] and A[j, k])


def main():
    S = collections.defaultdict(lambda: collections.defaultdict(list))
    for n, d, dim, card, z, lab in sets():
        if d not in G or 4 * n < 3 * G[d] or dim:
            continue
        R, lo, hi = classes(z, d)
        nn = np.where(R > 0, R, 99).min(axis=1)                    # class of the nearest-neighbour distance of each point
        c = collections.Counter(nn.tolist()); star = min(k for k in c if c[k] == max(c.values()))
        A = R == 1; s = S[(n, d)]
        s['star'].append(star)
        if tri(A) == 0:
            s['none'].append(card); continue
        s['t'].append(tri(A)); s['e'].append(int(A.sum()) // 2)
        deg = A.sum(axis=1); s['maxdeg'].append(int(deg.max())); s['mindeg'].append(int(deg.min()))
        s['big'].append(max(components(A)))
        s['tstar'].append(tri(R == star)); s['card'].append(card)
    out = {}
    print(' n  d   sets  no triangle  G*!=G   triangles: least  bound   edges: least  bound   max degree (least, most)   largest component (least)')
    for d in sorted(G):
        top = S[(G[d], d)]; T = max(top['t']); E = max(top['e'])
        for n in range(G[d], 0, -1):
            if (n, d) not in S or not S[(n, d)]['t']:
                continue
            s = S[(n, d)]; m = G[d] - n
            o = dict(sets=len(s['t']) + len(s['none']), no_triangle=len(s['none']), star_differs=sum(x != 1 for x in s['star']), triangles_least=min(s['t']),
                     triangles_bound=T - 6 * m, edges_least=min(s['e']), edges_bound=E - 6 * m,
                     maxdeg=[min(s['maxdeg']), max(s['maxdeg'])], largest_component_least=min(s['big']),
                     triangles_star_least=min(s['tstar']),
                     least_triangle_cards=[c for c, t in zip(s['card'], s['t']) if t == min(s['t'])][:5])
            out['%d,%d' % (n, d)] = o
            print('%2d %2d %6d %10d %8d %17d %6d %14d %6d %14d %2d %22d' % (n, d, o['sets'], o['no_triangle'], o['star_differs'], o['triangles_least'],
                  o['triangles_bound'], o['edges_least'], o['edges_bound'], o['maxdeg'][0], o['maxdeg'][1], o['largest_component_least']))
    json.dump(out, open(os.path.join(HERE, 'near.json'), 'w'), indent=1)




def discs():
    """How often each distance occurs in a disc of the triangular lattice: the shortest is not the most frequent."""
    print('\ndiscs of the triangular lattice: squared radius, points, distances, pairs at distance 1, the three most frequent squared distances')
    for R2 in (4, 7, 9, 12, 16, 25, 49, 100, 400):
        m = int(2 * np.sqrt(R2) / np.sqrt(3)) + 2
        P = np.array([(a, b) for a in range(-m, m + 1) for b in range(-m, m + 1) if a * a - a * b + b * b <= R2])
        x = P[:, None, 0] - P[None, :, 0]; y = P[:, None, 1] - P[None, :, 1]
        c = collections.Counter((x * x - x * y + y * y)[np.triu_indices(len(P), 1)].tolist())
        print('%4d %5d %4d %6d   %s' % (R2, len(P), len(c), c[1], ', '.join('%d: %d' % kv for kv in c.most_common(3))))


if __name__ == '__main__':
    main()
    discs()
