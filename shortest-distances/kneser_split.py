"""Can a set of residue classes modulo a split prime save distances cheaply? (Section 5.4 of the note.)

q is a prime that splits in Z[w] (q = 7, 13, 19), so O/q = F_q x F_q with norm (a, b) -> ab. For a set Y of classes,
the norms of the lattice points whose difference lies in a class of Y - Y have measure
    mu(Y - Y) = (number of nonzero products ab over (a, b) in Y - Y) / q  +  1/q  if Y - Y meets an axis outside 0
(and + 1/q^2 instead of 1/q if it does not), while Y has density |Y| / q^2. Equality mu = density holds for one class,
for a line parallel to an axis (a coset of an ideal) and for everything. A set "saves" if Y - Y is not inside an axis
and yet mu(Y - Y) < 1. The question is how small mu / density can be for a saving set; at the nonsplit primes the
answer is 3/2 (the proposition on nonsplit primes in Section 5.4 of the note).

For every set C of allowed nonzero products (up to scaling) the program finds the largest set Y, by an exact
maximum-clique search, all of whose differences lie on the axes or on the hyperbolas ab = c, c in C. A saving set
with products C and an axis difference has mu / density = q (|C| + 1) / |Y| >= q (|C| + 1) / clique(C).
(Sets without an axis difference have at most q points, and at most 3 if all products are equal, so their ratio is
at least 2; see the note.) With a second argument 0 the search stops where Hoffman's eigenvalue bound
|Y| <= 2 q^2.5 / (q - 1 + 2 sqrt q) already gives the ratio 3/2.

Run: python3 kneser_split.py 7; python3 kneser_split.py 13 (9 minutes); python3 kneser_split.py 19 0 (2 minutes).
Output of these three runs: kneser_split.log
"""
import itertools, sys


def maxclique(adj, cand):
    """Size of the largest clique containing vertex 0, where cand = neighbours of 0 (bitsets)."""
    best = [1]

    def expand(size, P):
        order = []; colours = []; Pc = P; k = 0
        while Pc:                                   # greedy colouring gives the bound
            k += 1; Q = Pc
            while Q:
                v = (Q & -Q).bit_length() - 1
                Pc &= ~(1 << v); Q &= ~(1 << v); Q &= ~adj[v]
                order.append(v); colours.append(k)
        for i in range(len(order) - 1, -1, -1):
            if size + colours[i] <= best[0]:
                return
            v = order[i]; newP = P & adj[v]
            if newP:
                expand(size + 1, newP)
            elif size + 1 > best[0]:
                best[0] = size + 1
            P &= ~(1 << v)
    expand(1, cand)
    return best[0]


def run(q, full):
    units = range(1, q); seen = set()
    hoffman = 2 * q ** 2.5 / (q - 1 + 2 * q ** 0.5)
    for k in range(1, q - 1):
        if not full and q * (k + 1) / hoffman >= 1.5:
            print('q=%d |C|>=%d: Hoffman bound %.1f gives ratio >= %.3f' % (q, k, hoffman, q * (k + 1) / hoffman))
            break
        mx = 0
        for C in itertools.combinations(units, k):
            key = min(tuple(sorted(t * c % q for c in C)) for t in units)
            if key in seen:
                continue
            seen.add(key); Cs = set(C)
            allowed = [(a, b) for a in range(q) for b in range(q) if (a, b) != (0, 0) and (a * b % q in Cs or a == 0 or b == 0)]
            adj = [sum(1 << ((x + a) % q * q + (y + b) % q) for a, b in allowed) for x in range(q) for y in range(q)]
            mx = max(mx, maxclique(adj, adj[0]))
        print('q=%d |C|=%d: largest set %d, so mu/density >= %.3f' % (q, k, mx, q * (k + 1) / mx), flush=True)


if __name__ == '__main__':
    run(int(sys.argv[1]), len(sys.argv) < 3 or sys.argv[2] != '0')
