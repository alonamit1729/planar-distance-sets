# N phase 13b (resumed): auxiliary functions with a PARTITION of the Euclidean range, F totally real (s=0).
# t=u+1/u in O_F, u in U^1 non-torsion: t_i in (-2,2) at the e Euclidean places, |t_j|>2 at the l Lorentzian places.
# For admissible P in Z[x] (P(t)!=0): prod_i |P(t_i)| prod_j |P(t_j)| >= 1.  Fix a cell C = I_1 x ... x I_e of [-2,2]^e
# (I_k from a partition).  If t_i in I_i and  f = sum c_k log|P_k|, c_k>=0,
#     arcosh(|x|/2) - f(x) >= m  (Lorentzian range),   f <= M_i on I_i,
# then sum_j a_j >= l*m - sum_i M_i =: S(C).   Every nonzero point of the lattice has l^1 norm >= S = min_C S(C).
# "plus": u>0 at all Lorentzian places (lattice Lambda_+, index <= 2^(l-1)), Lorentzian range x>2 only.
# The LP is solved on a grid (floating point); the result is then CERTIFIED by certify(): coefficients rounded to
# 5 decimals, rigorous cell-by-cell bounds (mean value bound for each |P_k| on each cell), tail x>X0 analytic.
import numpy as np, math, sys, json, itertools
from scipy.optimize import linprog

def pool(R, lo, Rc=5):
    """monic integer polynomials of degree 1,2,3, irreducible, all roots real in [lo,R] (cubics: in [max(lo,-Rc),Rc])"""
    out = []
    for c in range(-R, R + 1):
        if lo <= -c <= R: out.append((np.array([1., c]), np.array([-float(c)])))
    for a in range(-2 * R, 2 * R + 1):
        for b in range(-R * R, R * R + 1):
            D = a * a - 4 * b
            if D <= 0: continue
            sq = math.isqrt(D)
            if sq * sq == D: continue            # reducible
            r = np.array([(-a - math.sqrt(D)) / 2, (-a + math.sqrt(D)) / 2])
            if r[0] < lo or r[1] > R: continue
            out.append((np.array([1., a, b]), r))
    lo2 = max(lo, -Rc)
    a, b, c = np.meshgrid(np.arange(-3 * Rc, 3 * Rc + 1), np.arange(-3 * Rc * Rc, 3 * Rc * Rc + 1),
                          np.arange(-Rc ** 3, Rc ** 3 + 1), indexing="ij")
    a = a.ravel().astype(float); b = b.ravel().astype(float); c = c.ravel().astype(float)
    D = 18 * a * b * c - 4 * a ** 3 * c + a * a * b * b - 4 * b ** 3 - 27 * c * c
    ok = (D > 0) & ((Rc ** 3 + a * Rc * Rc + b * Rc + c) > 0) & ((lo2 ** 3 + a * lo2 * lo2 + b * lo2 + c) < 0) & (-a / 3 < Rc) & (-a / 3 > lo2)
    for A, B, C in zip(a[ok], b[ok], c[ok]):
        p = np.array([1., A, B, C]); r = np.roots(p)
        if np.max(np.abs(r.imag)) > 1e-9: continue
        r = np.sort(r.real)
        if r[0] < lo2 or r[-1] > Rc: continue
        if any(abs(np.polyval(p, k)) < 1e-9 for k in range(-Rc - 2, Rc + 3)): continue   # integer root: reducible
        out.append((p, r))
    return out

def admissible(r, e, l):
    """P irreducible with real roots r.  P can be the minimal polynomial of t only if its degree is g/k with
    k | gcd(e,l), with exactly e/k roots in (-2,2) and l/k>=1 roots outside [-2,2]."""
    d = len(r); g = e + l
    ins = sum(1 for x in r if abs(x) < 2); outs = sum(1 for x in r if abs(x) > 2)
    for k in range(1, math.gcd(e, l) + 1):
        if e % k or l % k: continue
        if d == g // k and ins == e // k and outs == l // k: return False
    return True

def certify(P, cs, plus, ivs, X0=400.0):
    """P: list of integer coefficient lists (monic), cs: nonnegative floats (5 decimals), ivs: list of intervals [y0,y1].
    Returns rigorous (m, [M_i]) with arcosh(|x|/2)-f>=m on the Lorentzian range and f<=M_i on ivs[i]."""
    P = [np.array(p, dtype=float) for p in P]
    degsum = sum(c * (len(p) - 1) for p, c in zip(P, cs))
    assert degsum < 0.95
    rootb = max(1 + max(abs(p[1:])) for p in P)             # Cauchy bound for the roots
    def upper_f(a, b):          # upper bound of f on each cell [a,b] (arrays)
        mid = (a + b) / 2; h = (b - a) / 2; big = np.maximum(np.abs(a), np.abs(b))
        tot = np.zeros_like(mid)
        for p, c in zip(P, cs):
            dp = np.polyder(p)
            D = sum(abs(co) * big ** (len(dp) - 1 - k) for k, co in enumerate(dp))
            ub = np.abs(np.polyval(p, mid)) + h * D
            tot += c * np.log(ub)
        return tot
    # Lorentzian range (2, X0]: geometric cells in x-2
    edges = 2 + np.concatenate([[0.0], np.exp(np.linspace(math.log(1e-13), math.log(X0 - 2), 600001))])
    a, b = edges[:-1], edges[1:]
    low = np.arccosh(a / 2) - upper_f(a, b)
    m = float(low.min())
    if not plus:
        low2 = np.arccosh(a / 2) - upper_f(-b, -a)
        m = min(m, float(low2.min()))
    # tail x >= X0: arcosh(x/2) >= log x + log(1-2/x^2);  log|P(x)| <= deg*(log x + log(1+rootb/x))
    tail = (1 - degsum) * math.log(X0) + math.log(1 - 2 / X0 ** 2) - degsum * math.log(1 + rootb / X0)
    m = min(m, tail)
    Ms = []
    for (y0, y1) in ivs:
        n = max(2000, int((y1 - y0) * 200000))
        ed = np.linspace(y0, y1, n + 1)
        Ms.append(float(upper_f(ed[:-1], ed[1:]).max()))
    return m - 1e-9, [M + 1e-9 for M in Ms]

class Solver:
    def __init__(self, e, l, plus, R=7, D=1.0, special='b'):
        self.e, self.l, self.plus = e, l, plus
        self.P = [(p, r) for (p, r) in pool(R, -2.5 if plus else -R) if admissible(r, e, l)]
        # special element: P = x^2-4, N(t^2-4) = N((u-1/u)^2) >= N(d_{K/F}) >= D  (Lemma 9.6); bonus c*log D
        # variants: special="m": P=x-2 (u = 1 mod the ramified prime P: N(t-2) >= N(p));  "p": P=x+2 (u = -1 mod P)
        sp = {"b": [1., 0., -4.], "m": [1., -2.], "p": [1., 2.]}[special]
        self.P.append((np.array(sp), np.roots(sp).real)); self.D = D
        xs = np.concatenate([2 + np.logspace(-6, 0, 500), np.linspace(3, 60, 700)])
        if not plus: xs = np.concatenate([xs, -xs])
        self.xs = xs
        self.Lx = self.logs(xs)
        self.deg = np.array([[len(p) - 1 for p, _ in self.P]], dtype=float)
    def logs(self, z):
        return np.array([np.log(np.maximum(np.abs(np.polyval(p, z)), 1e-300)) for p, _ in self.P]).T
    def solve(self, ivs):
        """ivs: list of e intervals. maximize l*m - sum M_i"""
        n = len(self.P); e = len(ivs); xs = self.xs
        rows = [np.hstack([self.Lx, np.ones((len(xs), 1)), np.zeros((len(xs), e))])]
        rhs = [np.arccosh(np.abs(xs) / 2)]
        for i, (y0, y1) in enumerate(ivs):
            ys = np.linspace(y0, y1, 121)
            Z = np.zeros((len(ys), e + 1)); Z[:, 1 + i] = -1
            rows.append(np.hstack([self.logs(ys), Z])); rhs.append(np.zeros(len(ys)))
        rows.append(np.hstack([self.deg, np.zeros((1, e + 1))])); rhs.append([0.9])
        A = np.vstack(rows); b = np.concatenate(rhs)
        c = np.concatenate([np.zeros(n), [-self.l], np.ones(e)]); c[n - 1] = -math.log(self.D)
        res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * n + [(None, None)] * (e + 1), method="highs")
        cs = res.x[:n]; keep = [i for i in range(n) if cs[i] > 2e-5 or i == n - 1]
        Pk = [list(map(int, self.P[i][0])) for i in keep]; ck = [math.floor(cs[i] * 1e5) / 1e5 for i in keep]
        m, Ms = certify(Pk, ck, self.plus, ivs)
        bonus = ck[-1] * math.log(self.D)          # the special element is last
        return self.l * m - sum(Ms) + bonus, m, Ms, Pk, ck

def partition(N):
    ed = [-2 + 4 * k / N for k in range(N + 1)]
    return [(ed[k], ed[k + 1]) for k in range(N)]

if __name__ == "__main__":
    e = int(sys.argv[1]); ls = [int(v) for v in sys.argv[2].split(",")]; N = int(sys.argv[3])
    modes = sys.argv[4] if len(sys.argv) > 4 else "plus"
    D = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
    special = sys.argv[6] if len(sys.argv) > 6 else "b"
    PsiLow = {4: 16.38}
    for l in ls:
        g = e + l
        pref = (1 / math.pi) * (8 / math.pi) ** e * 2.0 ** (-l) * 0.5 * (6 / math.pi) ** g
        out = {}
        for mode in modes.split(","):
            plus = (mode == "plus")
            sv = Solver(e, l, plus, D=D, special=special)
            cells = list(itertools.combinations_with_replacement(range(N), e))
            ivs = partition(N); worst = None; certs = []
            for cell in cells:
                if not plus and e == 1 and cell[0] < N // 2 and N % 2 == 0: continue     # symmetry x -> -x
                S, m, Ms, Pk, ck = sv.solve([ivs[i] for i in cell])
                certs.append({"cell": [ivs[i] for i in cell], "S": S, "m": m, "M": Ms, "P": Pk, "c": ck})
                if worst is None or S < worst[0]: worst = (S, cell, m, Ms)
            out[mode] = worst[0]
            json.dump(certs, open(f"/home/user/planar-distance-sets/arithmetic-rigidity/code/N/phase13b/cert_{e}_{l}_{mode}_N{N}_D{D:g}{special}.json", "w"))
            print(f"  ({e},{l}) {mode}: N={N} cells={len(certs)}  S=min S(C)={worst[0]:.4f} at cell {worst[1]} m={worst[2]:.4f} M={['%.4f'%x for x in worst[3]]}")
        R = 0
        if "all" in out: R = max(R, out["all"] ** l / math.factorial(l))
        if "plus" in out: R = max(R, 2 * (out["plus"] / 2) ** l / math.factorial(l))
        Bn = pref * R
        print(f"{e} {l:2d} N={N} D={D:g} special={special} | Reg1 >= {R:.5f} | m_K^2 >= {Bn:.4f} (with Psi_F >= (1/2)(6/pi)^g) | 0.9467: {Bn>=0.9467}  0.6127: {Bn>=0.6127}")
        sys.stdout.flush()
