#!/usr/bin/env python3
"""Referee sanity test for Price--Astra Prop. 'A bound using both orientations' (Sec. 9, eq. two-motions-7).
For lattice patches P, sample equal-length comparisons (x,y,x',y') uniformly (uniform segment, then uniform
segment of the same length), compute k_g (direct motion) and k_h (reversing motion), and report the
fraction with max(k_g,k_h) <= c*sqrt(n) and with few collinear points.  The proposition predicts this
fraction is O((B+log F)/log n) of all comparisons, i.e. NOT a positive proportion growing like log n.
Also checks the duality identity Re(ad-bc)=0 <=> g,h agree on a line, on random parameters."""
import sys, math, random, cmath
from collections import defaultdict

def patch(kind, m):
    pts = []
    if kind == 'Zi':
        pts = [complex(a, b) for a in range(m) for b in range(m)]
    elif kind == 'Zw':
        w = complex(-0.5, math.sqrt(3) / 2)
        pts = [a + b * w for a in range(m) for b in range(m)]
    elif kind == 'Zs2':
        pts = [complex(a, b * math.sqrt(2)) for a in range(int(m * 1.19)) for b in range(int(m / 1.19))]
    elif kind == 'Q23':  # non-principal ideal (2,(1+sqrt(-23))/2): no reflection symmetry class
        t = complex(0.5, math.sqrt(23) / 2)
        R = m * 1.3
        pts = [2 * a + b * t for a in range(-m, m) for b in range(-m, m) if abs(2 * a + b * t) <= R]
    elif kind == 'ngon':
        pts = [cmath.exp(2j * math.pi * k / (m * m)) * m * m for k in range(m * m)]
    elif kind == 'twolines':
        pts = [complex(a, 0) for a in range(m * m // 2)] + [complex(a, 7.3) for a in range(m * m // 2)]
    return pts

def key(z, s=1e5):
    return (round(z.real * s), round(z.imag * s))

def run(kind, m, samples, rng):
    P = patch(kind, m)
    n = len(P)
    S = set(key(z) for z in P)
    bylen = defaultdict(list)
    for i, x in enumerate(P):
        for j, y in enumerate(P):
            if i != j:
                d = x - y
                bylen[round((d.real ** 2 + d.imag ** 2) * 1e4)].append((i, j))
    lens = list(bylen.keys())
    wts = [len(bylen[l]) for l in lens]
    Q = sum(w * w for w in wts)
    out = []
    for _ in range(samples):
        l = rng.choices(lens, weights=[w * w for w in wts])[0]  # uniform comparison
        (i, j), (k, q) = rng.choice(bylen[l]), rng.choice(bylen[l])
        x, y, xp, yp = P[i], P[j], P[k], P[q]
        u = (xp - yp) / (x - y)
        kg = sum(1 for z in P if key(u * (z - x) + xp) in S)
        up = (xp - yp) / (x - y).conjugate()
        kh = sum(1 for z in P if key(up * (z - x).conjugate() + xp) in S)
        d = (y - x) / abs(y - x)
        col = sum(1 for z in P if abs(((z - x) / d).imag) < 1e-7)
        out.append((kg, kh, col))
    rt = math.sqrt(n)
    f = lambda c, B: sum(1 for kg, kh, col in out if max(kg, kh) <= c * rt and col <= B) / len(out)
    med = sorted(kg * kh / n for kg, kh, _ in out)[len(out) // 2]
    print(f"{kind:9s} n={n:5d} Q/n^3={Q / n ** 3:6.2f} log n={math.log(n):.2f} "
          f"frac[max(kg,kh)<=sqrt n /2, col<=10]={f(0.5, 10):.3f}  <=sqrt n:{f(1, 10):.3f}  <=2 sqrt n:{f(2, 10):.3f} "
          f"median kg*kh/n={med:.2f}  min kg*kh/n={min(kg * kh / n for kg, kh, _ in out):.3f}")

def duality(rng):
    bad = 0
    for _ in range(2000):
        a, c = complex(rng.gauss(0, 1), rng.gauss(0, 1)), complex(rng.gauss(0, 1), rng.gauss(0, 1))
        x, xp = complex(rng.random(), rng.random()), complex(rng.random(), rng.random())
        # g on the match line of (x,x') ; h on the dual line of (x,x')
        b = a * xp - a.conjugate() * x
        d = c * xp - c.conjugate() * x.conjugate()
        if abs((a * d - b * c).real) > 1e-9: bad += 1
        g = lambda z: (a.conjugate() * z + b) / a
        h = lambda z: (c.conjugate() * z.conjugate() + d) / c
        if abs(g(x) - xp) > 1e-9 or abs(h(x) - xp) > 1e-9: bad += 1
    print("duality/match-line identity failures:", bad)

if __name__ == '__main__':
    rng = random.Random(20)
    duality(rng)
    for kind, m in [('Zi', 20), ('Zi', 34), ('Zw', 20), ('Zw', 34), ('Zs2', 20), ('Zs2', 34), ('Q23', 12), ('Q23', 19),
                    ('ngon', 20), ('twolines', 20)]:
        run(kind, m, int(sys.argv[1]) if len(sys.argv) > 1 else 400, rng)
