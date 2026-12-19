#!/usr/bin/env python3
"""Sanity checks for the block sieve (Lemmas 4.1, 4.2 of paper/dense-subsets-cm.tex).

(1) Pointwise: for random block structures and every subset D of the primes,
    0 <= theta_plus(D) - 1[D empty] <= E(D).
(2) Main terms: V <= sum c+ g <= V(1+Lam e^Lam), 0 <= sum cE g <= V Lam e^Lam,
    with Lam = sum_j e_j/V_j  (exact e_j) for random densities g in [0,1).
(3) Level exponent sum_{j>=1} (b+2j-1) 2^{-(j-1)} = 2b+6.
(4) The tail Lam_g(b) = e^{3g} sum_{n>b} (2g)^n/n! for g = 1..4.
(5) Sieve in Z[i]: sifted proportion of Gaussian integers in a disc versus V_Q.
"""
import itertools, math, random
from math import comb

def u(omega, k):            # truncated inclusion-exclusion
    return sum((-1) ** i * comb(omega, i) for i in range(k + 1))

def check_pointwise(trials=300):
    random.seed(1)
    bad = 0
    for _ in range(trials):
        r = random.randint(1, 4)
        sizes = [random.randint(0, 5) for _ in range(r)]
        ks = [2 * random.randint(0, 2) for _ in range(r)]
        for om in itertools.product(*[range(s + 1) for s in sizes]):
            us = [u(o, k) for o, k in zip(om, ks)]
            tp = math.prod(us)
            rho = 1 if sum(om) == 0 else 0
            E = sum(comb(om[l], ks[l] + 1) * math.prod(us[j] for j in range(r) if j != l)
                    for l in range(r))
            if not (0 <= tp - rho <= E) or min(us) < 0:
                bad += 1
    return bad

def esym(gs, k):
    e = [1.0] + [0.0] * k
    for x in gs:
        for i in range(k, 0, -1):
            e[i] += x * e[i - 1]
    return e

def check_main(trials=2000):
    random.seed(2)
    bad = 0
    worst = 0.0
    for _ in range(trials):
        r = random.randint(1, 4)
        blocks = [[random.random() * 0.6 for _ in range(random.randint(0, 6))] for _ in range(r)]
        ks = [2 * random.randint(0, 2) for _ in range(r)]
        V, U, ee = [], [], []
        for gs, k in zip(blocks, ks):
            e = esym(gs, k + 1)
            V.append(math.prod(1 - x for x in gs))
            U.append(sum((-1) ** i * e[i] for i in range(k + 1)))
            ee.append(e[k + 1])
            G = sum(gs)
            if e[k + 1] > G ** (k + 1) / math.factorial(k + 1) + 1e-12:
                bad += 1
        Vt = math.prod(V)
        Lam = sum(a / b for a, b in zip(ee, V))
        plus = math.prod(U)
        Esum = sum(ee[l] * math.prod(U[j] for j in range(r) if j != l) for l in range(r))
        tol = 1e-12
        if not (Vt - tol <= plus <= Vt * (1 + Lam * math.exp(Lam)) + tol):
            bad += 1
        if not (-tol <= Esum <= Vt * Lam * math.exp(Lam) + tol):
            bad += 1
        if any(not (v - tol <= uu <= v + e + tol) for v, uu, e in zip(V, U, ee)):
            bad += 1
        if Lam > 0:
            worst = max(worst, Esum / (Vt * Lam * math.exp(Lam)))
    return bad, worst

def level(b, J=200):
    return sum((b + 2 * j - 1) * 2.0 ** (-(j - 1)) for j in range(1, J))

def tail(g, b):
    return math.exp(3 * g) * sum((2 * g) ** n / math.factorial(n) for n in range(b + 1, b + 400))

def gaussian_sieve(R=400, primes=(5, 13, 17, 29, 37, 41)):
    cnt = tot = 0
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            n = x * x + y * y
            if 0 < n <= R * R:
                tot += 1
                if all(n % p for p in primes):
                    cnt += 1
    V = math.prod((1 - 1 / p) ** 2 for p in primes)
    return cnt / tot, V

if __name__ == "__main__":
    print("(1) pointwise violations:", check_pointwise())
    b, w = check_main()
    print("(2) main-term violations:", b, " max ratio Esum/(V Lam e^Lam):", round(w, 4))
    for bb in (2, 4, 10):
        print("(3) b =", bb, " level exponent:", round(level(bb), 10), " 2b+6 =", 2 * bb + 6)
    for g in (1, 2, 3, 4):
        row = [(bb, "%.2e" % tail(g, bb)) for bb in (10, 20, 40, 60, 80)]
        print("(4) g =", g, " Lam_g(b):", row)
    p, V = gaussian_sieve()
    print("(5) Z[i], R=400, Q={5,13,17,29,37,41}: sifted proportion %.5f, V_Q %.5f" % (p, V))
