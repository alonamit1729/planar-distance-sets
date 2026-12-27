#!/usr/bin/env python3
"""Exchange test for the best lattice sets of lattice_best.json.

For each set S (n points, d distances) and each small set Y of points that
carries k(Y) >= 1 private distances (distances all of whose occurrences meet Y,
|Y| <= 3), try to add |Y|+1 lattice points to S - Y with at most k(Y) new
distances.  Success would give a lattice set with n+1 points and d distances.
Also reports, per set: whether a free point exists (S not maximal), the
cheapest single addition, the number of runs r_u in the three directions, and
checks the inequality k(Y) < (|Y|+1) r_u(S - Y) of the note.

Usage: python3 local_search.py [DMAX]
"""
import json, sys, itertools

def N(a, b):
    return a * a - a * b + b * b

def norms_from(q, pts):
    return {N(q[0] - p[0], q[1] - p[1]) for p in pts}

def runs(S, u):
    return sum(1 for p in S if (p[0] - u[0], p[1] - u[1]) not in S)

def covers(edges, kmax):
    """all minimal vertex covers of size <= kmax (edges: list of pairs)"""
    out = set()
    def rec(rest, chosen):
        rest = [e for e in rest if e[0] not in chosen and e[1] not in chosen]
        if not rest:
            out.add(frozenset(chosen)); return
        if len(chosen) == kmax:
            return
        a, b = rest[0]
        rec(rest, chosen | {a}); rec(rest, chosen | {b})
    rec(edges, frozenset())
    return out

def extend(S, D, sites, need, budget):
    """can we add `need` points from sites to S with at most `budget` new distances?"""
    if need == 0:
        return []
    cand = []
    for q in sites:
        if q in S:
            continue
        new = norms_from(q, S) - D
        if len(new) <= budget:
            cand.append((len(new), q, new))
    cand.sort()
    for c, q, new in cand[:12]:
        r = extend(S | {q}, D | new, sites, need - 1, budget - c)
        if r is not None:
            return [q] + r
    return None

def main():
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 48
    data = json.load(open('lattice_best.json'))
    U = [(1, 0), (0, 1), (1, 1)]
    for key in sorted(data, key=int):
        d = int(key)
        if d > dmax:
            break
        S = {tuple(p) for p in data[key]['points']}
        n = len(S)
        occ = {}
        for p, q in itertools.combinations(sorted(S), 2):
            occ.setdefault(N(p[0] - q[0], p[1] - q[1]), []).append((p, q))
        D = set(occ)
        lo = min(min(p) for p in S) - 2; hi = max(max(p) for p in S) + 2
        sites = [(a, b) for a in range(lo, hi + 1) for b in range(lo, hi + 1) if (a, b) not in S]
        costs = sorted(len(norms_from(q, S) - D) for q in sites)
        r = [runs(S, u) for u in U]
        cand = {}
        for nu, e in occ.items():
            if len(e) <= 3 * (n - 1):
                for Y in covers(e, 3):
                    cand.setdefault(Y, set()).add(nu)
        # private distances of each candidate Y (all norms covered by Y)
        best = None; viol = 0; tested = 0
        for Y in cand:
            k = sum(1 for nu, e in occ.items() if all(p in Y or q in Y for p, q in e))
            S2 = S - Y
            if k >= (len(Y) + 1) * min(runs(S2, u) for u in U):
                viol += 1
            D2 = {nu for nu, e in occ.items() if not all(p in Y or q in Y for p, q in e)}
            tested += 1
            res = extend(S2, D2, sites + sorted(Y), len(Y) + 1, k)
            if res is not None:
                best = (sorted(Y), res); break
        print(f"d={d:2d} n={n:3d} |D|={len(D):2d} runs={r} cheapest additions={costs[:3]} "
              f"min occurrences={min(len(e) for e in occ.values())} carriers tested={tested} "
              f"inequality violations={viol} improvement={'none' if best is None else best}", flush=True)

main()
