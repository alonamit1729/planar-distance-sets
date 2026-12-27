"""How large must a triangular-lattice disc be to have fewer than n/10 distances?

The disc X_R = {z in Z[w] : |z| <= R} has n = (2 pi / sqrt 3) R^2 + O(R) points, and its distances are the square roots of
the Loeschian numbers N = a^2 + ab + b^2 up to about 4R^2: every Loeschian N <= (2R - 2)^2 occurs (the lens
X_R-disc intersected with its translate by z contains a lattice point) and none above 4R^2. So d = L(4R^2)(1 + o(1)), where
L(x) = #{Loeschian N <= x} ~ b x / sqrt(log x), b = 0.638909... (the constant of Landau-Ramanujan type for Q(sqrt -3)).

This script counts L(x) exactly for x <= 4*10^8 (a byte array of that length), prints L(4R^2)/n for R^2 = 10..10^8,
fits L(x) = b x / sqrt(log x) * (1 + c / log x) with b fixed, and solves L(4R^2)/n = 1/10 with that fit.

Run: python3 disc_ratio.py > disc_ratio.log    (about 1 minute, 0.5 GB of memory)
"""
import math
import numpy as np

B = 0.638909416
X = 4 * 10 ** 8


def main():
    ok = np.zeros(X + 1, bool)
    for b in range(0, int(math.sqrt(X / 3)) + 2):
        amax = int((-b + math.sqrt(max(0, 4 * X - 3 * b * b))) / 2) + 1
        a = np.arange(b, amax + 1, dtype=np.int64); N = a * a + a * b + b * b; ok[N[N <= X]] = True
    ok[0] = False
    L = np.cumsum(ok, dtype=np.int64)
    area = 2 * math.pi / math.sqrt(3)
    print('R^2          n ~ (2pi/sqrt3) R^2     L(4R^2)      L(4R^2)/n    L(x) sqrt(log x)/x  (x = 4R^2; tends to b = %.6f)' % B)
    cs = []
    for e in range(1, 9):
        for m in (1, 3):
            R2 = m * 10 ** e
            if 4 * R2 > X:
                continue
            x = 4 * R2; l = int(L[x]); n = area * R2; t = l * math.sqrt(math.log(x)) / x
            print('%-12d %-22.4g %-12d %-12.4f %.4f' % (R2, n, l, l / n, t))
            if x >= 10 ** 5:
                cs.append((t / B - 1) * math.log(x))
    c = sum(cs[-4:]) / 4
    print('\nsecond-order fit L(x) = b x/sqrt(log x) (1 + c/log x): c = %.3f (mean of the last four values of (L sqrt(log x)/(b x) - 1) log x: %s)'
          % (c, ', '.join('%.3f' % v for v in cs[-4:])))
    # L(4R^2)/n = (4 b / area) (1 + c/l)/sqrt(l), l = log(4R^2)
    f = lambda l: 4 * B / area * (1 + c / l) / math.sqrt(l) - 0.1
    lo, hi = 10.0, 200.0
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    l = (lo + hi) / 2; R2 = math.exp(l) / 4
    print('d/n = 1/10 at log(4R^2) = %.1f, i.e. R^2 = %.2g and n = %.2g points (leading term alone: n = %.2g)'
          % (l, R2, area * R2, area * math.exp((4 * B / area / 0.1) ** 2) / 4))


if __name__ == '__main__':
    main()
