#!/usr/bin/env python3
"""Phase 3, Task 1(a): subsets of the model set of K = Q(zeta_12) (smallest quartic constant, c_K = 1.551).
z = a0 + a1 z + a2 z^2 + a3 z^3, z = zeta_12; relative norm N(z) = z zbar = u + v sqrt3 in Z[sqrt3],
u = sum a_k^2 + a0 a2 + a1 a3, v = a0 a1 + a1 a2 + a2 a3.  Model set: |z| <= R and |sigma z| <= R, sigma: zeta -> zeta^5.
S-S exactly by 4-dimensional FFT autocorrelation; D(S) = number of distinct nonzero (u,v) on S-S.
Run: python3 p3_quartic.py > p3_quartic.log   (about 2 minutes, 1.5 GB of memory)
"""
import numpy as np, math, sys
from scipy import fft as sfft
rng = np.random.default_rng(20261219)
z1 = np.exp(1j*math.pi/6); z5 = z1**5

def D_of(A):
    """A: (n,4) integer array"""
    A = A - A.min(axis=0)
    shape = tuple(int(1 << int(2*int(A[:, k].max())+1).bit_length()) for k in range(4))
    ind = np.zeros(shape, dtype=np.float32)
    ind[A[:, 0], A[:, 1], A[:, 2], A[:, 3]] = 1.0
    f = sfft.rfftn(ind, workers=4)
    ac = sfft.irfftn(f*np.conj(f), s=shape, workers=4)
    idx = np.nonzero(ac > 0.5)
    d = [np.where(i > s//2, i - s, i).astype(np.int64) for i, s in zip(idx, shape)]
    u = d[0]**2 + d[1]**2 + d[2]**2 + d[3]**2 + d[0]*d[2] + d[1]*d[3]
    v = d[0]*d[1] + d[1]*d[2] + d[2]*d[3]
    key = np.unique(u*(1 << 30) + v)
    return int(len(key)) - 1          # remove the zero difference

def model_set(R):
    m = int(1.25*R) + 2
    r = np.arange(-m, m+1)
    a = np.stack(np.meshgrid(r, r, r, r, indexing='ij'), axis=-1).reshape(-1, 4)
    w1 = a[:, 0] + a[:, 1]*z1 + a[:, 2]*z1**2 + a[:, 3]*z1**3
    w5 = a[:, 0] + a[:, 1]*z5 + a[:, 2]*z5**2 + a[:, 3]*z5**3
    k = (np.abs(w1) <= R) & (np.abs(w5) <= R)
    assert np.abs(a[k]).max() < m, "enumeration box too small"
    return a[k], w1[k], w5[k]

def rep(name, A, ref=None):
    n = len(A); D = D_of(A); y = D*math.sqrt(math.log(n))/n
    extra = '' if ref is None else f"   ratio to M-curve at same n: {y/ref(n):.3f}"
    print(f"  {name:62s} n={n:6d} D={D:7d}  D sqrt(log n)/n = {y:.4f}{extra}"); sys.stdout.flush()
    return n, y

print("K = Q(zeta_12): full model sets (baseline curve); formula limit c_K = 1.5513, n ~ (pi^2/3) R^4")
pts = []
for R in [3, 4, 5, 6, 7, 8, 9.5]:
    A, w1, w5 = model_set(R)
    n, y = rep(f"model set R = {R}  (volume count {math.pi**2/3*R**4:.0f})", A)
    pts.append((math.log(n), y))
xs = np.array([p[0] for p in pts]); ys = np.array([p[1] for p in pts])
ref = lambda n: float(np.interp(math.log(n), xs, ys))

R = 9.5
A, w1, w5 = model_set(R)
print(f"\nSubsets of the model set with R = {R}:")
rep("sub-window |z|,|sz| <= R/sqrt2", A[(np.abs(w1) <= R/2**.5) & (np.abs(w5) <= R/2**.5)], ref)
rep("unbalanced sub-window |z| <= R, |sz| <= R/2", A[np.abs(w5) <= R/2], ref)
rep("ideal above 13: a0+2a1+4a2+8a3 = 0 mod 13", A[(A @ np.array([1, 2, 4, 8])) % 13 == 0], ref)
rep("ideal (1+i) (norm 4): a1=a2, a0+a3=a1 mod 2", A[((A[:, 1]+A[:, 2]) % 2 == 0) & ((A[:, 0]+A[:, 1]+A[:, 3]) % 2 == 0)], ref)
rep("ideal (2): all a_k even", A[(A % 2 == 0).all(axis=1)], ref)
rep("random subset density 1/2", A[rng.random(len(A)) < 0.5], ref)
rep("non-ideal sublattice Z[w] + 2i Z[w] (a1, a3 even)", A[(A[:, 1] % 2 == 0) & (A[:, 3] % 2 == 0)], ref)
rep("non-ideal sublattice Z[i] + 2w Z[i] (a1 even, a2 even)", A[(A[:, 1] % 2 == 0) & (A[:, 2] % 2 == 0)], ref)
rep("union of two cosets of the ideal above 13", A[(A @ np.array([1, 2, 4, 8])) % 13 <= 1], ref)
rep("half window Re z >= 0", A[w1.real >= 0], ref)
rep("N(z) totally small: |z|^2 + |sz|^2 <= R^2 (ball window)", A[np.abs(w1)**2 + np.abs(w5)**2 <= R*R], ref)

print("\nSubfield sets and their thickenings (not of positive density in a model set; compare with c_0 = 0.7045):")
def eis_disc(r):
    m = int(1.16*r) + 2
    a, b = np.meshgrid(np.arange(-m, m+1), np.arange(-m, m+1), indexing='ij')
    a = a.ravel(); b = b.ravel()
    k = a*a - a*b + b*b <= r*r     # |a + b zeta^2|^2 = a^2 + ab + b^2 with zeta^2 = e^{i pi/3}: a^2+ab+b^2
    k = a*a + a*b + b*b <= r*r
    return a[k], b[k]
for RA in [20, 40]:
    a, b = eis_disc(RA)
    Z = np.zeros_like(a)
    base = np.stack([a, Z, b, Z], axis=1)        # a + b zeta^2 in Z[zeta^2] = Z[w]
    nA, yA = rep(f"A = Z[w]-disc radius {RA} (subfield set, a1 = a3 = 0)", base)
    for rB in [1, 2, 3]:
        ba, bb = eis_disc(rB)
        # i*(b0 + b2 zeta^2) = b0 zeta^3 + b2 zeta^5 = -b2 zeta + (b0+b2) zeta^3
        parts = [base + np.array([0, -b2, 0, b0+b2]) for b0, b2 in zip(ba, bb)]
        rep(f"A + i B, B = Z[w]-disc radius {rB} ({len(ba)} points)", np.concatenate(parts))
    parts = [base, base + np.array([0, 0, 0, 1])]
    rep("A + i{0,1}", np.concatenate(parts))
    parts = [base + np.array([0, -b2, 0, b0+b2]) for b0, b2 in [(0, 0), (3, 0), (0, 3), (3, 3)] ]
    rep("A + 3i{0,1,w',1+w'} (sparse thickening)", np.concatenate(parts))
