"""Numeric checks of exponent bookkeeping in Part IV (TeX Sections 26-32) of Hexagon 2612.03581v1
and of the constants behind the campaign's readings (B'), (C_theta). Reads nothing from the manuscript."""
from math import log, exp

ln2 = log(2)
# Sec. 28.1 (l. 7947-7954): Chernoff cut J < alpha mu*
h, alpha = 0.005, 0.495
lam = 1 - exp(-h) / 2
print("lambda - h*alpha - 1/2 =", lam - h * alpha - 0.5, "(must be > 0)")
# Sec. 28.1 (l. 7958-7966): line cut-off exponent of L
print("line cut exponent:", -0.17 + 0.5 - alpha * ln2, "(must be < -0.00002 = -(0.02*0.001))")
# Sec. 28.7 (l. 8190-8195)
print("small-small exponent:", 0.17 + 1.5 - 2 * alpha * ln2, "(must be < 0.985)")
# (rectangles-2): 341 + 900 <= 1300 ; prefactor T^650 <= S^0.001 = T^(1e5)
print("mu* deficit exponent:", 341 + 900, "<= 1300;  prefactor 650 <=", 0.001 * 1e8)
# conclusion: eta^(1/5) >> S^-0.04 / S^0.001  => eta >> S^-0.205 > S^-0.60
print("eta exponent:", 5 * (0.04 + 0.001), "< 0.60")
# terminal: 116 - 50 = 66 ; mu >= log L - 2*170 log T
print("terminal:", 116 - 50, 2 * 170)
# Sec. 31-32 parameters
a = 1e-4; nu = a / 1e5; xi = nu / 1e6
print("7*xi <= nu/100:", 7 * xi <= nu / 100, "; nu/100 <", 0.005 * a, ":", nu / 100 < 0.005 * a,
      "; nu/16 <= 0.005a:", nu / 16 <= 0.005 * a)
print("R^20 exponent in T:", 20 * a, "< 1/2")
# first box (Sec. 25.6, l. 7441-7453): colours 2^(K eta W) <= R^0.04 = L^(0.04 a'), eta = a'/1e5
Kmax = 0.04 * 1e5 / ln2
print("K max with eta = a/1e5:", Kmax, "-> c0 = 1 - 1/K =", 1 - 1 / 5770)
cQi = 0.97304
print("headline, c0 = 0.9      :", 0.9 * cQi)
print("headline, c0 = 1-1/5770 :", (1 - 1 / 5770) * cQi)
# size of thresholds: colours 2^(2/theta) <= R^0.04 with theta < eps0/10 = 1e-7, R = T^a
theta = 1e-7
logT = (2 / theta) * ln2 / (0.04 * a)
print("log T needed for 2^(2/theta) <= R^0.04: >= %.3g ; degree bound (log T)^3 >= %.3g" % (logT, logT ** 3))
