#!/usr/bin/env python3
"""Two-set inequalities.  For X, Y subsets of G (product of local factors):
   (L)   nu(N(X - Y)) >= min(|X|,|Y|)/|G|        [proved for ONE local factor: Lemma L]
   (MAX) nu(N(X - Y)) >= max(|X|,|Y|)/|G|        [false already for one split prime]
   (STAR) exists z0 in X with nu(N(X - z0)) >= |X|/|G|   [true for one split prime; in general?]
Exhaustive over all pairs for |G| <= 9, exhaustive over X for STAR when |G| <= 16, random otherwise.
"""
import sys, random
from fractions import Fraction as Fr
from nk_local import Local, Glob
random.seed(5)

def typesXY(G, X, Y):
    T = 0
    for a in X:
        row = G.subtab[a]
        for b in Y: T |= G.tmask[row[b]]
    return T

def test(spec, nrand=200000):
    G = Glob([Local(k, int(p), int(e)) for k, p, e in (s.split(':') for s in spec)])
    n = G.n
    # pairwise type masks for single differences
    res = dict(L=None, MAX=None, STAR=None)
    cntL = cntMAX = 0
    worstL = (Fr(10), None)
    def check(X, Y):
        nonlocal cntL, cntMAX, worstL
        m = Fr(G.meas(typesXY(G, X, Y)), G.den)
        lo, hi = Fr(min(len(X), len(Y)), n), Fr(max(len(X), len(Y)), n)
        if m < lo:
            cntL += 1
            if m/lo < worstL[0]: worstL = (m/lo, (list(X), list(Y)))
        if m < hi: cntMAX += 1
    if n <= 9:
        subs = [[i for i in range(n) if s >> i & 1] for s in range(1, 1 << n)]
        for X in subs:
            for Y in subs: check(X, Y)
        mode = f"exhaustive, {len(subs)**2} pairs"
    else:
        for it in range(nrand):
            kx = random.choice([1, 2, 3, 4, n//4, n//3, n//2]); ky = random.choice([1, 2, 3, 4, n//4, n//3, n//2])
            X = random.sample(range(n), max(1, kx)); Y = random.sample(range(n), max(1, ky))
            if random.random() < 0.5:   # structured: unions of cosets of random 'lines'
                X = list({G.subtab[x][G.subtab[0][0]] for x in X} | set(random.sample(range(n), 2)))
            check(X, Y)
        mode = f"random, {nrand} pairs"
    print(f"### {' x '.join(spec)} (|G| = {n}), {mode}: violations of (L) min: {cntL}; of (MAX): {cntMAX}")
    if worstL[1]:
        X, Y = worstL[1]
        print(f"    worst (L): ratio {worstL[0]} X = {G.describe(X)} Y = {G.describe(Y)}")
    # STAR
    viol = 0; ex = None; tot = 0
    def star(X):
        nonlocal viol, ex, tot
        tot += 1
        best = max(G.meas(typesXY(G, X, [z])) for z in X)
        if Fr(best, G.den) < Fr(len(X), n):
            viol += 1
            if ex is None or len(X) < len(ex): ex = list(X)
    if n <= 16:
        for s in range(1, 1 << n):
            star([i for i in range(n) if s >> i & 1])
        mode = "exhaustive"
    else:
        for it in range(nrand//4):
            star(random.sample(range(n), random.randint(2, n-1)))
        mode = "random"
    print(f"    STAR ({mode}, {tot} sets): violations {viol}" + (f"; e.g. X = {G.describe(ex)}" if ex else ""))

if __name__ == '__main__':
    for spec in [["split:2:1"], ["split:3:1"], ["inert:2:1"], ["inert:3:1"], ["ramZi:2:1"], ["ramZw:3:1"], ["split:2:2"], ["ramZi:2:2"],
                 ["split:2:1", "split:2:1"], ["split:2:1", "inert:2:1"], ["split:2:1", "split:3:1"], ["split:5:1"], ["split:3:1", "split:3:1"]]:
        test(spec, 60000)
