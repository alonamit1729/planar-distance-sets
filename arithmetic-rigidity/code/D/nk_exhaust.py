#!/usr/bin/env python3
"""NK by exhaustive branch-and-bound.  G = product of local factors, A a subset of G containing 0.
NK:  mu(A - A) := nu(types met by A - A) >= |A|/|G|.
DFS over subsets (elements in fixed order, 0 forced in); a subtree is cut when
nu(types so far) * |G| > |A| + (number of elements still undecided)   [then NK holds strictly in the subtree],
so every set with mu(A-A) <= |A|/|G| is visited: the search is EXHAUSTIVE for violations and equality cases.
Usage: python3 nk_exhaust.py split:2:1 split:3:1 [--limit seconds]
"""
import sys, time
from fractions import Fraction as Fr
from nk_local import Local, Glob
sys.setrecursionlimit(10000)

def run(spec, limit=540, verbose=True):
    locs = [Local(k, int(p), int(e)) for k, p, e in (s.split(':') for s in spec)]
    G = Glob(locs)
    n, den = G.n, G.den
    sub, tmask, meas = G.subtab, G.tmask, G.meas
    zero = G.index[tuple(L.index[(0, 0)] for L in locs)]
    order = [zero] + [i for i in range(n) if i != zero]
    t0 = time.time()
    stats = dict(nodes=0, viol=[], eq=[], timeout=False)
    A = [zero]
    def dfs(pos, T, mT):
        stats['nodes'] += 1
        if stats['nodes'] % 4096 == 0 and time.time() - t0 > limit:
            stats['timeout'] = True; return
        # current set A: record
        sz = len(A)
        if mT * n < sz * den: stats['viol'].append(list(A))
        elif mT * n == sz * den: stats['eq'].append(list(A))
        for j in range(pos, n):
            # can a superset using elements order[j:] still violate or reach equality?  need mT*n <= (sz + n - j)*den
            if mT * n > (sz + n - j) * den: return
            a = order[j]
            T2 = T
            row = sub[a]
            for b in A: T2 |= tmask[row[b]]
            m2 = mT if T2 == T else meas(T2)
            if m2 * n > (sz + 1 + n - j - 1) * den: continue
            A.append(a)
            dfs(j + 1, T2, m2)
            A.pop()
            if stats['timeout']: return
    T0 = tmask[zero]
    dfs(1, T0, meas(T0))
    return G, stats, time.time() - t0

def is_coset_of_ideal(G, A):
    """A contains 0: is A an ideal of the product ring (closed under + and under the O-action)?
    Tested as: A - A = A and N-type saturation: A is a union... we test closure under addition and under
    multiplication by ring elements of each local factor (generators (1,0),(0,1) for split; 'i'/'omega' otherwise)."""
    S = set(A)
    for a in A:
        for b in A:
            if G.subtab[a][b] not in S: return False
    # multiplication
    for a in A:
        ea = G.elts[a]
        for li, L in enumerate(G.locs):
            q = L.p**L.k
            x, y = L.elts[ea[li]]
            if L.kind == 'split': imgs = [(x, 0), (0, y)]
            elif L.nf(0, 1) == 1 and L.nf(1, 1) == 2: imgs = [((-y) % q, x)]          # times i
            elif L.nf(1, 1) == 3: imgs = [((-y) % q, (x + y) % q)]                     # w^2 = w - 1 ... times w (N = a^2+ab+b^2 with w = e^{2 pi i/3}: (a+bw)w = -b + (a-b)w)
            else: imgs = []
            for im in imgs:
                e2 = list(ea); e2[li] = L.index[im]
                if G.index[tuple(e2)] not in S: return False
    return True

if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    limit = 540
    for a in sys.argv[1:]:
        if a.startswith('--limit='): limit = float(a.split('=')[1])
    G, st, dt = run(args, limit)
    print(f"### G = {' x '.join(args)}: |G| = {G.n}, atoms = {G.natoms}, nodes = {st['nodes']}, time = {dt:.1f}s, "
          f"{'TIMEOUT (not exhaustive)' if st['timeout'] else 'EXHAUSTIVE'}")
    print(f"   violations of NK (mu(A-A) < |A|/|G|): {len(st['viol'])}")
    for A in st['viol'][:5]: print("     VIOLATION", G.describe(A), G.mu(A), Fr(len(A), G.n))
    eq = st['eq']
    ni = [A for A in eq if not is_coset_of_ideal(G, A)]
    print(f"   equality cases containing 0: {len(eq)}; of these NOT ideals: {len(ni)}")
    for A in ni[:8]: print("     non-ideal equality:", G.describe(A))
