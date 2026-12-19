import sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from nk import *
from fractions import Fraction as Fr

# --- sanity: reproduce values of the paper (Section 4.4 table, Example 4.9) ---
G = Prod([gauss(2, 1)])
X = [G.idx[((0, 0),)], G.idx[((1, 0),)]]
print("Z[i], A={0,1} mod 2: mu =", Fr(G.M(X, X), G.den), "(paper 3/4)")
X = [G.idx[((0, 0),)], G.idx[((1, 0),)], G.idx[((0, 1),)]]
print("Z[i], A={0,1,i} mod 2: mu =", Fr(G.M(X, X), G.den), "(paper 1)")
G = Prod([gauss(3, 1)])
X = [G.idx[((0, b),)] for b in range(3)]
print("Z[i], A={0,i,2i} mod 3: mu =", Fr(G.M(X, X), G.den), "(paper 5/9)")
G = Prod([Split(5, 1)])   # 5Z+iZ mod 5: Z[i]/5 = F5 x F5 via i -> (2,3); {bi} = {(2b,3b)}
X = [G.idx[(((2*b) % 5, (3*b) % 5),)] for b in range(5)]
print("Z[i], A={0,i,..,4i} mod 5: mu =", Fr(G.M(X, X), G.den), "(paper 11/25)")
G = Prod([sqrtd2(-2, 1)])
X = [G.idx[((0, 0),)], G.idx[((1, 0),)]]
print("Z[sqrt-2], A={0,1} mod 2: mu =", Fr(G.M(X, X), G.den), "(paper 1/2)")

def is_subgroup(G, S):
    Ss = set(S)
    return all(G.subt[a][b] in Ss for a in S for b in S)

def classify(G, verbose=True):
    """all X with M(X,X)=|X|; check each is a coset of H x I (H U1-saturated subgroup of the
    nonsplit block, I an ideal of the split block), and conversely."""
    n = G.n
    ns = [j for j, F in enumerate(G.f) if F.kind == "nonsplit"]
    sp = [j for j, F in enumerate(G.f) if F.kind == "split"]
    def good_form(S):
        if not is_subgroup(G, S): return False, "not a coset of a subgroup"
        E = [G.elems[i] for i in S]
        H = set(tuple(e[j] for j in ns) for e in E)
        I = set(tuple(e[j] for j in sp) for e in E)
        if len(H)*len(I) != len(E): return False, "subgroup, not a product H x I"
        # I ideal of split block: stable under all multipliers
        for j_i, j in enumerate(sp):
            F = G.f[j]
            for x in I:
                for r in F.elems:
                    y = list(x); y[j_i] = F.mul(r, x[j_i])
                    if tuple(y) not in I: return False, "I not an ideal"
        # H saturated: stable under U1 in each coordinate (given subgroup)
        for j_i, j in enumerate(ns):
            F = G.f[j]
            for x in H:
                for u in F.U1:
                    y = list(x); y[j_i] = F.mul(u, x[j_i])
                    if tuple(y) not in H: return False, "H not saturated"
        # is H an ideal of the nonsplit block?
        ideal = True
        for j_i, j in enumerate(ns):
            F = G.f[j]
            for x in H:
                for r in F.elems:
                    y = list(x); y[j_i] = F.mul(r, x[j_i])
                    if tuple(y) not in H: ideal = False
        return True, ("ideal" if ideal else "saturated non-ideal")
    neq = 0; stats = {}; viol = 0; examples = {}
    eqsets = set()
    for m in range(1, 1 << n):
        X = subsets_from_mask(n, m)
        Mn = G.M(X, X)
        d = Mn*n - len(X)*G.den
        if d < 0: viol += 1
        if d == 0:
            neq += 1; eqsets.add(m)
            S = sorted(set(G.subt[x][X[0]] for x in X))
            ok, why = good_form(S)
            stats[(ok, why)] = stats.get((ok, why), 0) + 1
            examples.setdefault((ok, why), [G.elems[i] for i in S])
    # converse: every coset of a good-form subgroup gives equality
    conv_bad = 0; ngood = 0
    for m in range(1, 1 << n):
        if not (m & 1): continue          # contains 0 = elems[0]
        S = subsets_from_mask(n, m)
        if len(S) & (len(S)-1) and n & (n-1) == 0: continue
        if n % len(S): continue
        ok, why = good_form(S)
        if ok:
            ngood += 1
            if m not in eqsets: conv_bad += 1
    print("%-34s subsets %d, violations %d, equality sets %d: %s ; good-form subgroups %d, of which not equality: %d"
          % (G.name, (1 << n)-1, viol, neq, stats, ngood, conv_bad))
    for key, ex in examples.items():
        if key[1] != "ideal": print("     example", key, ex)
    sys.stdout.flush()

for fac in ([Split(2, 2)], [Split(2, 1), Split(2, 1)], [gauss(2, 1), Split(2, 1)],
            [gauss(2, 1), gauss(2, 1)], [gauss(2, 2)], [sqrtd2(-2, 2)], [sqrtd2(-2, 1), Split(2, 1)],
            [sqrtd2(-2, 1), sqrtd2(-2, 1)], [eis(2, 1), eis(2, 1)], [eis(2, 1), Split(2, 1)],
            [gauss(2, 1), sqrtd2(-2, 1)], [Split(3, 1)], [gauss(3, 1)], [eis(3, 1)],
            [Split(2, 1), Split(2, 1)]):
    classify(Prod(fac))

# --- the note's counterexample to Prop 3.5(b), last sentence ---
G = Prod([gauss(2, 1), gauss(2, 1)])
par = lambda z: (z[0]+z[1]) % 2          # residue mod (1+i)
H = [i for i, e in enumerate(G.elems) if par(e[0]) == par(e[1])]
print("counterexample H={x=y mod 1+i} in Z2[i]^2: |H| =", Fr(len(H), G.n), " nu(N(H)) =", Fr(G.M(H, H), G.den),
      " subgroup:", is_subgroup(G, H), " contains (1,1):", G.idx[((1, 0), (1, 0))] in H, " contains (1,0):", G.idx[((1, 0), (0, 0))] in H)
# --- the note's two-set example in the split factor at 2 ---
G = Prod([Split(2, 1)])
X = [i for i, e in enumerate(G.elems) if (e[0][0]-e[0][1]) % 2 == 0]
Y = [i for i, e in enumerate(G.elems) if (e[0][0]-e[0][1]) % 2 == 1]
print("split 2: X={x=y}, Y={x!=y}: |X|=|Y|=1/2, M(X,Y) =", Fr(G.M(X, Y), G.den), " M(X,X) =", Fr(G.M(X, X), G.den))
# --- section 8 remark: the two classes mod 1+i in Z2[i] ---
G = Prod([gauss(2, 1)])
X = [i for i, e in enumerate(G.elems) if par(e[0]) == 0]; Y = [i for i, e in enumerate(G.elems) if par(e[0]) == 1]
print("Z2[i]: classes mod 1+i: M(X,Y) =", Fr(G.M(X, Y), G.den))
