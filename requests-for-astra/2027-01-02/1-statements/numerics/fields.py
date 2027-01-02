"""Numerical test of the four statements about all number fields that the Lean project assumes.

  S16  h_F 2^(r+e) <= 2 h_K [U_F : U_F cap N K^*]          (Chevalley, for K/F quadratic)
  S17  sqrt|d_F| rho_F/(2 pi)^r2 <= 2|d_F| zeta_F(2)/(pi^r1 (2 pi)^(2 r2))
  S18  zeta_F(2) <= (pi^2/6)^[F:Q]
  S19  product of the norms of the ramified primes of K/F <= |d_K|/d_F^2

S17 and S18 are tested for number fields F given by polynomials with small coefficients, and S16 and S19 for
quadratic extensions K = F(sqrt a), where F has a real place at which a is negative. Class groups and units
are computed by PARI's bnfinit, whose output is correct under GRH. The unit index of S16 is computed with
Hilbert symbols: a unit u is a norm from K if and only if (u, a)_v = 1 at all places v of F (Hasse).

Run: python3 fields.py            (needs the Python package cypari; takes a few minutes)
"""
import itertools, math, random, sys, time
from cypari import pari
pari.allocatemem(2 * 10**9)
pari('default(realprecision, 38)')
t0 = time.time()
random.seed(20270102)


def polys(deg, bound, count):
    """Distinct fields of degree deg, as reduced polynomials, from monic polynomials with small coefficients."""
    seen = {}
    box = range(-bound, bound + 1)
    allc = list(itertools.product(box, repeat=deg)) if (2 * bound + 1) ** deg <= 60000 else None
    it = allc if allc is not None else ([random.choice(list(box)) for _ in range(deg)] for _ in range(60000))
    for c in it:
        f = 'x^%d' % deg + ''.join('%+d*x^%d' % (c[i], i) for i in range(deg))
        P = pari(f)
        if not P.polisirreducible():
            continue
        d = abs(int(P.nfdisc()))
        r1 = int(P.polsturm())
        seen.setdefault((r1, d), P.polredabs())
    out = sorted((d, r1, str(P)) for (r1, d), P in seen.items())
    return out[:count], len(out)


# ---------------------------------------------------------------- S17 and S18
worst = {}
n17 = 0
for deg, bound, count in [(2, 12, 400), (3, 4, 400), (4, 3, 400), (5, 2, 300), (6, 2, 200), (7, 1, 120)]:
    L, total = polys(deg, bound, count)
    # all signatures: also the smallest discriminants of each signature
    for d, r1, f in L:
        r2 = (deg - r1) // 2
        b = pari('bnfinit(%s,1)' % f)
        h = int(b.bnf_get_no()) if hasattr(b, 'bnf_get_no') else int(b[7][0][0])
        R = float(b[7][1])
        w = int(b[7][3][0])
        lam = 2 ** r1 * h * R / w
        z2 = float(pari('lfun(%s,2)' % f))
        rhs = 2 * d * z2 / (math.pi ** r1 * (2 * math.pi) ** (2 * r2))
        n17 += 1
        q = lam / rhs
        key = (deg, r1)
        if key not in worst or q > worst[key][0]:
            worst[key] = (q, d, f)
        if not lam <= rhs * (1 + 1e-12):
            print('S17 FAILS', f, d, lam, rhs); sys.exit(1)
        if not z2 <= (math.pi ** 2 / 6) ** deg * (1 + 1e-12):
            print('S18 FAILS', f, z2); sys.exit(1)
    print('degree %d: %d fields tested of %d found (%.0f s)' % (deg, len(L), total, time.time() - t0), flush=True)
q0 = 3 / math.pi
print('S17, S18: %d fields, and F = Q; no exception' % n17)
print('largest quotient left side / right side of S17 (1 would be equality); for F = Q it is %.4f' % q0)
for key in sorted(worst):
    q, d, f = worst[key]
    print('  degree %d, %d real places: %.4f at |d_F| = %d, %s' % (key[0], key[1], q, d, f))

# ---------------------------------------------------------------- S16 and S19
pari('''
test(f, a) = {
  my(fy = subst(f, 'x, 'y), B = bnfinit(fy, 1), nf = B.nf, ay, rel, K, D, ram, rts, real, e, u, M, rk, N, dK, dF);
  ay = subst(lift(Mod(a, f)), 'x, 'y);
  rel = 'x^2 - ay;
  if (#nffactor(nf, rel)[, 1] == 2, return(0));
  K = polredbest(rnfequation(nf, rel));
  D = rnfdisc(nf, rel)[1];
  ram = idealfactor(nf, D)[, 1]~;
  rts = nf.roots;
  real = [i | i <- [1 .. nf.r1], subst(ay, 'y, rts[i]) < 0];
  e = #real;
  if (e == 0, return(0));
  u = concat([B.tu[2]], B.fu);
  M = matrix(#ram + e, #u, i, j,
    if (i <= #ram, (1 - nfhilbert(nf, u[j], ay, ram[i])) / 2,
                   subst(lift(u[j]), 'y, rts[real[i - #ram]]) < 0));
  rk = matrank(Mod(1, 2) * M);
  dK = abs(nfdisc(K)); dF = abs(nf.disc);
  N = prod(i = 1, #ram, idealnorm(nf, ram[i]));
  [B.no, bnfinit(K, 1).no, #ram, e, rk, N, dK / dF^2]
}''')
n16 = eq16 = eq19 = minre = 0
minre = 99
by = {}
unram = 0
bad = 0
for deg, bound, count, per, size in [(1, 0, 1, 400, 0), (2, 6, 60, 14, 9), (3, 2, 40, 10, 4), (4, 2, 30, 6, 3)]:
    if deg == 1:
        fields = [(1, 1, 'x')]
    else:
        L, total = polys(deg, bound, 4000)
        fields = [t for t in L if t[1] > 0][:count]
    done = 0
    for d, r1, f in fields:
        tried = set()
        while len(tried) < per:
            if deg == 1:
                a = -(len(tried) + 1)
                tried.add(a)
                sa = str(a)
            else:
                c = tuple(random.randint(-size, size) for _ in range(deg))
                if c in tried or not any(c):
                    continue
                tried.add(c)
                sa = '+'.join('(%d)*x^%d' % (c[i], i) for i in range(deg))
            r = pari('test(%s, %s)' % (f, sa))
            if r == 0:
                continue
            hF, hK, ram, e, rk, N, Dn = (int(r[i]) for i in range(7))
            n16 += 1
            done += 1
            minre = min(minre, ram + e)
            if ram == 0:
                unram += 1
            if not hF * 2 ** (ram + e) <= 2 * hK * 2 ** rk:
                print('S16 FAILS', f, sa, r); bad = 1
            if hF * 2 ** (ram + e) == 2 * hK * 2 ** rk:
                eq16 += 1
            if not N <= Dn:
                print('S19 FAILS', f, sa, r); bad = 1
            if N == Dn:
                eq19 += 1
    by[deg] = (len(fields), done)
    print('F of degree %d: %d fields F, %d extensions (%.0f s)' % (deg, len(fields), done, time.time() - t0), flush=True)
if bad:
    sys.exit(1)
print('S16, S19: %d quadratic extensions K/F; no exception' % n16)
print('  equality in S16 in %d cases, equality in S19 in %d cases' % (eq16, eq19))
print('  smallest r + e that occurs: %d; extensions with no ramified finite prime: %d' % (minre, unram))
