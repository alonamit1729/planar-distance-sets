#!/usr/bin/env python3
"""D phase 7: fibre sums in the quartic CM field K = Q(zeta_12), F = Q(sqrt 3), a = O_K = Z[zeta].
usage: cm_quartic_fibres.py R1 R2
Lattice points z with |sigma_1 z| <= 2 R1, |sigma_2 z| <= 2 R2 (differences of the model set of radii R1, R2), grouped by the
relative norm nu = z zbar in Z[sqrt 3] (totally positive).  S_nu(theta) = sum_{d: N(d) = nu} e(<theta, d>),
<theta, d> = 2 Re(theta_1 conj(sigma_1 d)) + 2 Re(theta_2 conj(sigma_2 d)), theta in C^2.
Prints E_1(theta) = mean over norms of |S_nu|/r(nu) and the mean of |S_nu|^2/r(nu) by r, for frequencies that test the
definition of the major arcs: |theta_j - sigma_j(t)| <= K/(2R_j) in EVERY coordinate j, t in K of bounded denominator."""
import sys, numpy as np, math, cmath
R1 = float(sys.argv[1]); R2 = float(sys.argv[2])
X1, X2 = 2 * R1, 2 * R2
zeta = cmath.exp(1j * math.pi / 6)
s1 = np.array([zeta ** k for k in range(4)]); s2 = np.array([zeta ** (5 * k) for k in range(4)])
Mat = np.array([s1.real, s1.imag, s2.real, s2.imag]); Inv = np.linalg.inv(Mat)
B = [int(math.ceil(abs(Inv[i, 0]) * X1 + abs(Inv[i, 1]) * X1 + abs(Inv[i, 2]) * X2 + abs(Inv[i, 3]) * X2)) for i in range(4)]
Z1 = []; Z2 = []
g01 = np.mgrid[-B[0]:B[0] + 1, -B[1]:B[1] + 1].reshape(2, -1)
base1 = g01[0] * s1[0] + g01[1] * s1[1]; base2 = g01[0] * s2[0] + g01[1] * s2[1]
for c2 in range(-B[2], B[2] + 1):
    for c3 in range(-B[3], B[3] + 1):
        a1 = base1 + c2 * s1[2] + c3 * s1[3]; a2 = base2 + c2 * s2[2] + c3 * s2[3]
        k = (np.abs(a1) <= X1) & (np.abs(a2) <= X2)
        if k.any(): Z1.append(a1[k]); Z2.append(a2[k])
z1 = np.concatenate(Z1); z2 = np.concatenate(Z2)
nz = (np.abs(z1) > 1e-9); z1, z2 = z1[nz], z2[nz]
n1 = np.abs(z1) ** 2; n2 = np.abs(z2) ** 2
a = np.rint((n1 + n2) / 2).astype(np.int64); b = np.rint((n1 - n2) / (2 * math.sqrt(3))).astype(np.int64)
assert np.abs(a + b * math.sqrt(3) - n1).max() < 1e-6
key = a * (4 * int(X1 * X1 + X2 * X2) + 7) + b
uniq, inv, r = np.unique(key, return_inverse=True, return_counts=True)
vol = (2 * math.pi) ** 2 * (X1 * X2) ** 2 / 12
print(f"K=Q(zeta_12): radii of the difference box {X1}, {X2}; lattice points {len(z1)} (volume count {vol:.0f}); distinct relative norms {len(uniq)}")
print(f"   r(nu): min {r.min()}, mean {r.mean():.1f}, max {r.max()};  w = 12")
K = 1.0
tests = [("generic, generic", (0.3183 + 0.2718j, 0.1414 + 0.4142j)),
         ("0, 0", (0j, 0j)),
         ("0, generic            [minor: one coordinate off]", (0j, 0.1414 + 0.4142j)),
         ("generic, 0            [minor: one coordinate off]", (0.3183 + 0.2718j, 0j)),
         ("0.05/X1, 0.05/X2      [major, q=1]", (0.05 / X1, 0.05 / X2)),
         ("5/X1, 5/X2            [minor: far in both]", (5 / X1, 5 / X2)),
         ("0.05/X1, 5/X2         [minor: far in one]", (0.05 / X1, 5 / X2)),
         ("5/X1, 0.05/X2         [minor: far in one]", (5 / X1, 0.05 / X2)),
         ("sigma(1/3)/sqrt12-ish [major, denominator 3]", (1 / 6, 1 / 6)),
         ("sigma(1/2)            [major, denominator 2]", (1 / 4, 1 / 4)),
         ("sigma(sqrt3)/22       [denominator 11 (inert in F)]", (math.sqrt(3) / 22, -math.sqrt(3) / 22)),
         ("sigma(1/(2+zeta)...)  [denominator of norm 13]", (1 / (2 * (4 + zeta + zeta ** 11 + 0j)), 1 / (2 * (4 + zeta ** 5 + zeta ** 7 + 0j))))]
print("   theta                                                   E_1     E_1(r>=96)   |S|^2/r at r=24,48,96,192")
for name, (t1, t2) in tests:
    ph = 2 * (t1 * np.conj(z1)).real + 2 * (t2 * np.conj(z2)).real
    S = np.bincount(inv, weights=np.cos(2 * np.pi * ph), minlength=len(uniq))
    q = np.abs(S) / r
    row = [(S[r == k] ** 2 / k).mean() if (r == k).any() else float('nan') for k in (24, 48, 96, 192)]
    big = r >= 96
    print(f"   {name:55s} {q.mean():.4f}  {q[big].mean() if big.any() else float('nan'):.4f}     " + ", ".join(f"{v:.2f}" for v in row))
