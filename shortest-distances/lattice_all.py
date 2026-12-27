"""All largest subsets of the triangular lattice for a set of norms, not just one (Section 5.6 of the note).

For d = 3..DMAX and every norm set of the family searched by lattice_best.py (d of the first d + 4 Loeschian
numbers, the omitted ones among the last 12) that attains the best size recorded in lattice_best.json, the program
enumerates every maximum clique and reduces modulo translations and the 12 symmetries of the lattice. It reports the
number of classes of sets, how many are filled (all lattice points of their convex hull), how many have a connected
graph G, how many attain Harborth's bound h(n), the least number of edges, and the smallest degrees that occur.

Run: python3 lattice_all.py 32 > lattice_all.log   (about 2 minutes)
"""
import itertools, json, sys
from lattice_best import graph, loeschian, maxclique


def allcliques(adj, cand, size):
    """All cliques with exactly `size` vertices (bitsets), by branch and bound with a greedy colouring."""
    out = []

    def expand(R, P):
        order = []; colours = []; Pc = P; k = 0
        while Pc:
            k += 1; Q = Pc
            while Q:
                v = (Q & -Q).bit_length() - 1
                Pc &= ~(1 << v); Q &= ~(1 << v); Q &= ~adj[v]
                order.append(v); colours.append(k)
        for i in range(len(order) - 1, -1, -1):
            if len(R) + colours[i] < size:
                return
            v = order[i]; newP = P & adj[v]
            if len(R) + 1 == size:
                out.append(R + [v])
            elif newP:
                expand(R + [v], newP)
            P &= ~(1 << v)
    expand([], cand)
    return out


SYM = [lambda a, b: (a, b), lambda a, b: (a - b, a), lambda a, b: (-b, a - b), lambda a, b: (-a, -b),
       lambda a, b: (b - a, -a), lambda a, b: (b, b - a)]


def canon(P):
    best = None
    for f in SYM:
        for refl in (0, 1):
            Q = [f(a, b) for a, b in P]
            if refl:
                Q = [(b, a) for a, b in Q]
            m = min(Q); Q = tuple(sorted((a - m[0], b - m[1]) for a, b in Q))
            if best is None or Q < best:
                best = Q
    return best


def main(dmax, extra=4, window=12):
    J = json.load(open('lattice_best.json')); L = loeschian(dmax + extra + 5)
    print(' d   n  norm sets  classes  filled  connected  e=h(n)  least e  h(n)  min degrees')
    for d in range(3, dmax + 1):
        n = J[str(d)]['best']; classes = set(); hits = 0
        fams = [L[:d]]
        for drop in itertools.combinations(range(d + extra), extra):
            if min(drop) < d + extra - window or drop == tuple(range(d, d + extra)):
                continue
            fams.append([L[k] for k in range(d + extra) if k not in drop])
        for norms in fams:
            S = set(norms); r = int(max(norms) ** 0.5 * 1.2) + 2
            V = [(a, b) for a in range(0, r + 1) for b in range(-r, r + 1)
                 if (a > 0 or b > 0) and a * a - a * b + b * b in S]
            adj = [sum(1 << j for j, (c, e) in enumerate(V) if (a - c, b - e) != (0, 0)
                       and (a - c) ** 2 - (a - c) * (b - e) + (b - e) ** 2 in S) for a, b in V]
            w, arg = maxclique(adj, (1 << len(V)) - 1, n - 2)
            assert w <= n - 1
            if arg is None:
                continue
            hits += 1
            for c in allcliques(adj, (1 << len(V)) - 1, n - 1):
                classes.add(canon([(0, 0)] + [V[i] for i in c]))
        G = [graph([list(p) for p in c]) for c in classes]
        G = [g for g in G if g['edges'] > 0]          # a set without the norm 1 is a scaled copy of a smaller one
        assert all(g['d'] <= d for g in G)
        print('%2d %4d %8d %8d %7d %9d %8d %8d %5d   %s' % (d, n, hits, len(G), sum(g['filled'] for g in G),
              sum(g['components'] == 1 for g in G), sum(g['edges'] == g['harborth'] for g in G),
              min(g['edges'] for g in G), G[0]['harborth'], sorted({g['min_degree'] for g in G}))
              + ''.join('   exactly %d distances: %d' % (k, sum(g['d'] == k for g in G)) for k in sorted({g['d'] for g in G})), flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 24)
