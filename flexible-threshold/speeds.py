"""Angular speeds of the segments of a flex (Corollary 9 of the note).

For a segment e = (i,j) let omega_e(t) be its angular velocity.  Two segments of one colour have the same omega (as a
function of t) iff the comparison is direct, and omega_e + omega_e' = -2 psi iff it is mirror in the frame turning at
angular velocity psi.  k_c = number of distinct omega functions in colour class c; k_c(psi) = number of distinct
|omega + psi|.  Corollary 9: sum_c k_c(psi) >= n/(32 J0) for every frame, when d <= c0 n.
Prints, per cell, d, the mean of sum_c k_c, and the mean of min over frames psi of sum_c k_c(psi)."""
import json, glob, os, itertools
import numpy as np
from symmetric import CELLS, normalize, trace

def components(m, edges):
    parent = list(range(m))
    def f(a):
        while parent[a] != a: parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for a, b in edges: parent[f(a)] = f(b)
    return len({f(a) for a in range(m)})

def speed_counts(zs, classes, tol=1e-6):
    K = 0; mirrors = {}; per = []
    for c in classes:
        D = np.array([[z[j] - z[i] for z in zs] for (i, j) in c])
        direct, mir = [], []
        for a, b in itertools.combinations(range(len(c)), 2):
            u = D[b] / D[a]
            if np.abs(u - u[0]).max() < tol: direct.append((a, b)); continue
            mu = D[b] / np.conj(D[a]); m = mu / mu[0]
            for key, val in mirrors.items():
                if np.abs(val - m).max() < tol: break
            else: key = len(mirrors); mirrors[key] = m
            mir.append((a, b, key))
        per.append((len(c), direct, mir))
        K += components(len(c), direct)
    best = K
    for key in mirrors:
        s = sum(components(m, direct + [(a, b) for a, b, k in mir if k == key]) for m, direct, mir in per)
        best = min(best, s)
    return K, best

if __name__ == '__main__':
    rows = {}
    for f in sorted(glob.glob(os.path.join(CELLS, 'fam_*.json'))):
        n, d = map(int, os.path.basename(f)[4:-5].split('_'))
        pairs = list(itertools.combinations(range(n), 2))
        for e in json.load(open(f)):
            if e['dim'] != 1: continue
            classes = [[p for p, c in zip(pairs, e['col']) if c == k] for k in sorted(set(e['col']))]
            zs, ok = trace(normalize(np.array(e['point'])), n, classes, steps=4, h=0.03)
            rows.setdefault((n, d), []).append(speed_counts(zs, classes))
    print('cell    fams   d   mean sum k_c   max sum k_c   mean min_psi sum k_c(psi)   max')
    for (n, d), R in sorted(rows.items()):
        K = [r[0] for r in R]; B = [r[1] for r in R]
        print(f'({n},{d}) {len(R):5d} {d:3d}   {np.mean(K):8.2f}   {max(K):8d}   {np.mean(B):12.2f}   {max(B):8d}')
