"""Run last: are the lists L5, L6, L7 of patterns.cpp the published ones (../certificates/L*.json)?  python3 compare_patterns.py WORKDIR"""
import json, itertools, os, sys
import numpy as np
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "certificates")
def canonical(pats, order, n):          # smallest relabelling, as an integer
    pos = {p: i for i, p in enumerate(order)}
    P = np.array([[pos[tuple(sorted((s[i], s[j])))] for i, j in itertools.combinations(range(n), 2)] for s in itertools.permutations(range(n))])
    w = np.int64(7)**np.arange(P.shape[1], dtype=np.int64)[::-1]; out = set()
    for c in pats:
        M = np.array(c)[P]; first = np.stack([(M == k).argmax(1) for k in range(max(c)+1)], 1)
        out.add(int((np.take_along_axis(first.argsort(1).argsort(1), M, 1)@w).min()))
    return out
for n in (5, 6, 7):
    mine = [list(map(int, l)) for l in open(f"{sys.argv[1]}/L{n}.txt").read().split()]
    pub = json.load(open(f"{H}/L{n}.json")); pub = pub["patterns"] if isinstance(pub, dict) else pub
    pub = [list(map(int, p)) for p in pub]
    a = canonical(mine, [(i, j) for j in range(n) for i in range(j)], n)
    b = canonical(pub, list(itertools.combinations(range(n), 2)), n)
    print(f"n={n}: {len(mine)} patterns here, {len(pub)} published, same up to renumbering: {a == b and len(a) == len(mine) == len(pub)}", flush=True)
