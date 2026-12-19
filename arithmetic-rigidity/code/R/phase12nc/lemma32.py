#!/usr/bin/env python3
# R phase 12: exhaustive check of Lemma 3.2 and of the geometry of the two-prime move (Prop. R), torus (R/Z)^k.
import itertools, random
def check(N, k):
    G = list(itertools.product(range(N), repeat=k))
    neg = lambda a: tuple((-x) % N for x in a)
    free = [a for a in G if a < neg(a)]          # one of each pair {a,-a}, a != -a
    bad = 0; tot = 0; one_family_bad = 0
    def images(bits):
        D = {a for a in G if a == neg(a)}
        for a, b in zip(free, bits):
            # delta(a) in {a,-a}, delta(-a) in {a,-a}: 4 choices -> image contains a, -a, or both
            D |= {a} if b == 0 else ({neg(a)} if b == 1 else {a, neg(a)})
        return D
    allD = [images(bits) for bits in itertools.product(range(2), repeat=len(free))]  # minimal images suffice
    for D1 in allD:
        S1 = {tuple((x + y) % N for x, y in zip(a, b)) for a in D1 for b in D1 if a != b or True}
        # one family, two DISTINCT primes of the same family, distinct grid points:
        S1d = {tuple((x + y) % N for x, y in zip(a, b)) for a in D1 for b in D1 if a != b}
        if len(S1d) < len(G): one_family_bad += 1
        for D2 in allD:
            tot += 1
            S = {tuple((x + y) % N for x, y in zip(a, b)) for a in D1 for b in D2}
            if len(S) < len(G): bad += 1
    return tot, bad, one_family_bad, len(allD)
for N, k in [(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(9,1),(2,2),(3,2),(4,2),(2,3)]:
    tot, bad, ofb, nD = check(N, k)
    print(f"N={N} k={k}: pairs (D1,D2) tested {tot}, failures of Lemma 3.2: {bad}; one family with two distinct grid points fails for {ofb} of {nD} choices")
# geometry: random Theta in windows, adversarial choice of sign, random target; k=1,2
random.seed(1)
worst = 0.0
for trial in range(20000):
    k = random.choice([1, 2]); N = random.choice([1, 2, 3, 4, 5]); eta = 1/(4*N)
    G = list(itertools.product(range(N), repeat=k))
    th = {}
    for al, (lo, hi) in ((1, (-eta, -eta/2)), (2, (-eta/2, 0))):
        for a in G:
            w = [a[0]/N + random.uniform(lo, hi)] + [a[i]/N + random.uniform(-eta, eta) for i in range(1, k)]
            sgn = random.choice([1, -1])        # which of P, tau P divides B: Theta or -Theta
            th[(al, a)] = [sgn*x for x in w]
    tgt = [random.random() for _ in range(k)]   # p(d0) - c
    best = 9
    for a in G:
        for b in G:
            v = [(tgt[i] - th[(1, a)][i] - th[(2, b)][i]) % 1 for i in range(k)]
            best = min(best, max(min(x, 1-x) for x in v))
    worst = max(worst, best*N)
print(f"two-prime move, 20000 random instances (k=1,2; N<=5): max over instances of N * (distance to target after best move) = {worst:.4f}  (Prop. R claims <= 1)")
