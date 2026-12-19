import sys, random, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from nk import *
random.seed(17)

def all_pairs(G):
    n = G.n; bad = 0; eq = 0; cnt = 0; eqmin = 0
    subs = [subsets_from_mask(n, m) for m in range(1, 1 << n)]
    for X in subs:
        for Y in subs:
            Mn, diff = G.check_pair(X, Y); cnt += 1
            if diff < 0: bad += 1
            if diff == 0: eq += 1
    print("%-40s ALL pairs: %d pairs, violations of geometric mean: %d, equalities: %d" % (G.name, cnt, bad, eq)); sys.stdout.flush()
    return bad

def rand_pairs(G, trials, structured=True):
    n = G.n; bad = 0; best = None
    for t in range(trials):
        mode = random.random()
        if mode < 0.4:
            px, py = random.random(), random.random()
            X = [i for i in range(n) if random.random() < px] or [random.randrange(n)]
            Y = [i for i in range(n) if random.random() < py] or [random.randrange(n)]
        else:
            # structured: unions of a few "cylinders": fix some coordinates
            def cyl():
                e0 = G.elems[random.randrange(n)]
                # choose which scalar coordinates to fix
                flat0 = [c for part in e0 for c in part]
                fix = [random.random() < 0.5 for _ in flat0]
                return [i for i, e in enumerate(G.elems)
                        if all((not f) or a == b for f, a, b in zip(fix, [c for part in e for c in part], flat0))]
            X = sorted(set(sum([cyl() for _ in range(random.randint(1, 3))], [])))
            Y = sorted(set(sum([cyl() for _ in range(random.randint(1, 3))], [])))
        Mn, diff = G.check_pair(X, Y)
        ratio2 = (Mn*Mn*G.n*G.n) / (len(X)*len(Y)*G.den*G.den)
        if best is None or ratio2 < best: best = ratio2
        if diff < 0:
            bad += 1
            print("VIOLATION", G.name, X, Y)
    print("%-40s random pairs: %d, violations: %d, min M^2/(|X||Y|) = %.4f" % (G.name, trials, bad, best)); sys.stdout.flush()
    return bad

def climb(G, starts, steps):
    """local search minimising M^2/(|X||Y|)"""
    n = G.n; bad = 0; glob = 9
    for s in range(starts):
        X = set(random.sample(range(n), random.randint(1, n)))
        Y = set(random.sample(range(n), random.randint(1, n)))
        def val(X, Y):
            Mn = G.M(X, Y)
            return (Mn*Mn*G.n*G.n) / (len(X)*len(Y)*G.den*G.den), Mn
        cur, _ = val(X, Y)
        for it in range(steps):
            Z = random.choice([X, Y]); i = random.randrange(n)
            if i in Z and len(Z) == 1: continue
            Z ^= {i}
            v, Mn = val(X, Y)
            if v <= cur: cur = v
            else: Z ^= {i}
            if cur < 1 - 1e-12:
                _, d = G.check_pair(sorted(X), sorted(Y))
                if d < 0:
                    bad += 1; print("VIOLATION", G.name, sorted(X), sorted(Y)); break
        glob = min(glob, cur)
    print("%-40s hill climbing: %d starts x %d steps, violations: %d, min ratio^2 found = %.6f" % (G.name, starts, steps, bad, glob)); sys.stdout.flush()
    return bad

tot = 0
# exhaustive over all pairs, small groups
tot += all_pairs(Prod([Split(2, 1)]))
tot += all_pairs(Prod([Split(3, 1)]))
tot += all_pairs(Prod([gauss(2, 1)]))
tot += all_pairs(Prod([gauss(3, 1)]))
tot += all_pairs(Prod([eis(2, 1), Split(2, 1)])) if False else 0
# 8-element products: all pairs 255^2
tot += all_pairs(Prod([Split(2, 1), Quad(2, 1, 0, 1, pi_ratio=(0, 1), name="Z2[i]/2")])) if False else 0
# random + hill climbing in larger groups
for fac in ([Split(2, 2)], [Split(2, 1), Split(2, 1)], [Split(2, 1), Split(3, 1)], [Split(5, 1)],
            [Split(2, 2), Split(3, 1)], [gauss(2, 1), Split(2, 1)], [gauss(2, 1), gauss(2, 1)],
            [gauss(2, 1), gauss(3, 1)], [gauss(2, 2), Split(5, 1)], [eis(3, 1), eis(2, 1), Split(7, 1)] if False else [eis(3, 1), eis(2, 1)],
            [sqrtd2(-2, 2)], [sqrtd2(-2, 1), Split(3, 1)], [Split(2, 1), Split(2, 1), Split(2, 1)],
            [gauss(2, 1), Split(2, 1), Split(3, 1)], [Split(3, 2)]):
    G = Prod(fac)
    tot += rand_pairs(G, 4000 if G.n <= 64 else 1200)
    tot += climb(G, 12 if G.n <= 64 else 5, 1500 if G.n <= 64 else 800)
print("TOTAL VIOLATIONS", tot)
