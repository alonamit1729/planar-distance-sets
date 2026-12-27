"""All subsets of the triangular lattice with d distances and n >= 2d + 1 points in the norm families of
lattice_best.py, for d = DMIN..DMAX: are they determined by their two shortest classes?  (Section 6 of the note.)

For every norm set of the family (d of the first d + 4 Loeschian numbers, the omitted ones among the last 12) the
program enumerates every clique with at least 2d + 1 points (not only the maximum ones), reduces modulo
translations and the 12 symmetries, keeps the sets that contain the distance 1 (the others are scaled copies of
sets with fewer distances), and tests each set with the exact certificate of attach.py; a set that is not
certified is tested with the exact rank of cut_line.py for 2 and 3 classes.  d is counted in the set itself.

Run: python3 lattice_2d1.py 9 10   (output lattice_2d1_9_10.log)
"""
import collections, itertools, json, sys
from lattice_best import loeschian
from lattice_all import allcliques, canon
from attach import certified, nrm

env = {}
exec(open('cut_line.py').read().split("best = json.load")[0], env)
determined = env['determined']


def main(dmin, dmax, extra=4, window=12):
    J = json.load(open('lattice_best.json')); L = loeschian(dmax + extra + 5)
    out = open(f'lattice_2d1_{dmin}_{dmax}.log', 'w')
    for d in range(dmin, dmax + 1):
        best = J[str(d)]['best']; classes = set()
        fams = [L[:d]]
        for drop in itertools.combinations(range(d + extra), extra):
            if min(drop) < d + extra - window or drop == tuple(range(d, d + extra)):
                continue
            fams.append([L[k] for k in range(d + extra) if k not in drop])
        for norms in fams:
            if 1 not in norms:
                continue
            S = set(norms); r = int(max(norms) ** 0.5 * 1.2) + 2
            V = [(a, b) for a in range(0, r + 1) for b in range(-r, r + 1)
                 if (a > 0 or b > 0) and a * a - a * b + b * b in S]
            adj = [sum(1 << j for j, (c, e) in enumerate(V) if (a - c, b - e) != (0, 0)
                       and (a - c) ** 2 - (a - c) * (b - e) + (b - e) ** 2 in S) for a, b in V]
            for n in range(2 * d + 1, best + 1):
                for c in allcliques(adj, (1 << len(V)) - 1, n - 1):
                    classes.add(canon([(0, 0)] + [V[i] for i in c]))
        st = collections.defaultdict(collections.Counter)
        for P in classes:
            ds = {nrm(a, b) for a, b in itertools.combinations(P, 2)}
            if 1 not in ds or len(P) < 2 * len(ds) + 1:
                continue
            key = (len(ds), len(P)); st[key]['sets'] += 1
            if certified(P):
                st[key]['certified'] += 1
            else:
                two, three = determined(list(P), 2), determined(list(P), 3)
                st[key]['not certified: two classes determine' if two else
                        'two classes do NOT determine, three do' if three else 'three classes do not determine'] += 1
        for key in sorted(st):
            line = f"family d = {d}: sets with {key[0]} distances and {key[1]} points: {dict(st[key])}"
            print(line, flush=True); out.write(line + '\n'); out.flush()


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
