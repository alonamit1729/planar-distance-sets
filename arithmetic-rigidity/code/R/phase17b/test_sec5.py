import sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from nk import *

def span(F, gens):
    S = {(0, 0)}
    frontier = [(0, 0)]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = ((x[0]+g[0]) % F.q, (x[1]+g[1]) % F.q)
                if y not in S: S.add(y); new.append(y)
        frontier = new
    return S

def R_index(F):
    S = span(F, F.U1)
    return len(F.elems)//len(S), S

print("Index of R (Z_p-span of norm-one units) in Lambda, computed in Lambda/p^k:")
for F in [gauss(2, 3), gauss(2, 4), gauss(3, 2), gauss(7, 1), eis(2, 3), eis(3, 2), eis(5, 1), eis(3, 3)]:
    print("  %-22s |U1 image| = %3d  index = %d" % (F.name, len(F.U1), R_index(F)[0]))
for d in [3, 7, 11, 15, -1, -5, 19, 23, 2, 6, 10, 14, -2, -6, -10, -14]:
    for k in (3, 4):
        F = sqrtd2(d, k)
        ind, S = R_index(F)
        extra = ""
        if d % 2 == 0:
            Rclaim = set((a, b) for a in range(F.q) for b in range(0, F.q, 2))
            extra = " R == Z_2 + 2 Lambda: %s" % (S == Rclaim)
            extra += " ; all norm-one images have b even: %s" % all(u[1] % 2 == 0 for u in F.U1)
        print("  %-22s |U1 image| = %3d  index = %d%s" % (F.name, len(F.U1), ind, extra))
# odd ramified, general Z_p[sqrt d], v_p(d) = 1
for (p, d) in [(3, 3), (3, -3), (3, 6), (5, 5), (5, 10), (7, -7)]:
    F = Quad(p, 2, 0, -d, pi_ratio=(-1, 0), name="Z%d[sqrt(%d)]/%d^2" % (p, d, p))
    print("  %-22s |U1 image| = %3d  index = %d" % (F.name, len(F.U1), R_index(F)[0]))

print("\nSaturated (U1-stable) open subgroups containing 2^k Lambda, d even: all of the form xR or x Lambda?")
for d in (-2, 2, 6, -6):
    for k in (2, 3):
        F = sqrtd2(d, k)
        R = span(F, F.U1)
        Lam = set(F.elems)
        subs = set()
        for g1 in F.elems:
            for g2 in F.elems:
                gens = set()
                for g in (g1, g2):
                    for u in F.U1: gens.add(F.mul(u, g))
                subs.add(frozenset(span(F, gens)))
        forms = set()
        for x in F.elems:
            forms.add(frozenset(F.mul(x, r) for r in R)); forms.add(frozenset(F.mul(x, r) for r in Lam))
        # note: x ranges over classes mod 2^k, so xR, xLambda here are taken modulo 2^k Lambda
        nonideal = [S for S in subs if any(F.mul(r, s) not in S for r in F.elems for s in S)]
        print("  %-20s saturated subgroups: %d ; equal to some xR or xLambda (mod 2^k): %s ; non-ideals among them: %d"
              % (F.name, len(subs), subs <= forms, len(nonideal)))
print("\nSame enumeration for rings where the note claims R = Lambda (all saturated subgroups should be ideals):")
for F in [gauss(2, 2), gauss(2, 3), sqrtd2(3, 3), sqrtd2(7, 3), eis(2, 2), eis(3, 2), gauss(3, 2)]:
    subs = set()
    for g1 in F.elems:
        for g2 in F.elems:
            gens = set()
            for g in (g1, g2):
                for u in F.U1: gens.add(F.mul(u, g))
            subs.add(frozenset(span(F, gens)))
    nonideal = [S for S in subs if any(F.mul(r, s) not in S for r in F.elems for s in S)]
    print("  %-20s saturated subgroups: %d, non-ideals: %d" % (F.name, len(subs), len(nonideal)))
