"""Which distance classes already make a rigid set rigid?  (Last item of the note's assessment.)

For every rigid set X of the Fixed Distances table with n >= 2d - SLACK points (default SLACK = 1) and each set S
of 1, 2 or 3 of its d distance classes, test whether the equalities inside the classes of S alone determine X up
to similarity, to first order: the linear system
        (p_i - p_j).(v_i - v_j) = lambda_k     for every pair {i, j} of class k, k in S
in the unknowns v (2n velocities) and lambda (one rate per class) must have only the 4-dimensional space of
similarities as solutions, that is, rank 2n + |S| - 4.  Also: is one class rigid as a bar framework (rank 2n - 3
of its rigidity matrix; this is the hypothesis of the note's proposition on rigid classes)?

Output: class_rigidity.log (per cell: number of sets; how many have a bar-rigid class; how many are determined by
1, 2, 3 classes or need more; which single classes do it, 1 = shortest, d = diameter) and class_rigidity.json.
Ranks are floating-point ranks (coordinates scaled to diameter 1, relative tolerance 1e-7).

Input and requirements as for graphs.py.   Run: python3 class_rigidity.py [SLACK]
"""
import collections, itertools, json, sys
import numpy as np
from graphs import sets, classes


def rank(M):
    if M.size == 0:
        return 0
    s = np.linalg.svd(M, compute_uv=False)
    return int((s > 1e-7 * s[0]).sum())


def rows(z, R, k):
    n = len(z); E = [(i, j) for i in range(n) for j in range(i + 1, n) if R[i, j] == k]
    M = np.zeros((len(E), 2 * n))
    for r, (i, j) in enumerate(E):
        v = z[i] - z[j]
        M[r, 2 * i], M[r, 2 * i + 1], M[r, 2 * j], M[r, 2 * j + 1] = v.real, v.imag, -v.real, -v.imag
    return M


def main():
    slack = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    stat = collections.defaultdict(lambda: collections.Counter())
    which = collections.defaultdict(lambda: collections.Counter())
    examples = collections.defaultdict(list)
    for n, d, dim, card, z, label in sets():
        if dim != 0 or n < 2 * d - slack:
            continue
        z = z / np.abs(z[:, None] - z[None, :]).max()
        R, lo, hi = classes(z, d)
        M = {k: rows(z, R, k) for k in range(1, d + 1)}
        key = (n, d); st = stat[key]; st['sets'] += 1
        full = np.block([[np.c_[M[k], np.zeros((len(M[k]), k - 1)), -np.ones((len(M[k]), 1)),
                                np.zeros((len(M[k]), d - k))]] for k in range(1, d + 1)])
        if rank(full) != 2 * n + d - 4:
            st['not infinitesimally rigid'] += 1
            continue
        bar = [k for k in range(1, d + 1) if rank(M[k]) == 2 * n - 3]
        if bar:
            st['a bar-rigid class'] += 1
        need = None
        for m in (1, 2, 3):
            good = []
            for S in itertools.combinations(range(1, d + 1), m):
                if sum(len(M[k]) for k in S) < 2 * n + m - 4:
                    continue
                A = np.block([[np.c_[M[k], np.zeros((len(M[k]), a)), -np.ones((len(M[k]), 1)),
                                     np.zeros((len(M[k]), m - 1 - a))]] for a, k in enumerate(S)])
                if rank(A) == 2 * n + m - 4:
                    good.append(S)
            if good:
                need = m
                if m == 1:
                    for S in good:
                        which[key][S[0]] += 1
                if m == 2:
                    st['2 needed, and a pair with the shortest class suffices'] += any(S[0] == 1 for S in good)
                    st['2 needed, and the two shortest classes suffice'] += (1, 2) in good
                    st['2 needed, and shortest + longest suffice'] += (1, d) in good
                break
        st['classes needed: %s' % (need if need else 'more than 3')] += 1
        if need != 1 and len(examples[key]) < 3:
            examples[key].append((card, label, need))
    out = {}
    with open('class_rigidity.log' if slack == 1 else 'class_rigidity_%d.log' % slack, 'w') as f:
        for key in sorted(stat, key=lambda t: (t[1], t[0])):
            n, d = key
            line = f"(n, d) = ({n}, {d}), n - 2d = {n - 2 * d:+d}: " + ', '.join(f"{a}: {b}" for a, b in sorted(stat[key].items()))
            line += f"; single classes that suffice (1 = shortest): {dict(sorted(which[key].items()))}"
            if examples[key]:
                line += f"; sets that need more than 1 class (card, label, classes needed): {examples[key]}"
            print(line); f.write(line + '\n')
            out['%d,%d' % key] = {'counts': dict(stat[key]), 'single': dict(which[key]), 'examples': examples[key]}
    if slack == 1:
        json.dump(out, open('class_rigidity.json', 'w'), indent=1)


main()
