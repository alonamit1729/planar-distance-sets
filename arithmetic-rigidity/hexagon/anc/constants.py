#!/usr/bin/env python3
"""Rigorous enclosures of the two lattice constants of Part I.

    c_tri^2 = 2*sqrt(3)*P_3/pi^2,   c_sq^2 = 8*P_4/pi^2,
    P_m = prod over primes p = -1 mod m of (1 - p^-2)^-1      (m = 3, 4).

(These are Theorem "The gap" (a) of Part I: c_tri = (2 sqrt3/pi) C_3 with
C_3^2 = P_3/(2 sqrt3), and c_sq = (4/pi) b with b^2 = P_4/2.)

The partial products over p <= N are computed in integer arithmetic, in units
of 1/S, rounded outward: lo/S <= prod_{p<=N} <= hi/S.  The omitted factors are
bounded by the product over all integers j > N of (1 - j^-2)^-1 = (N+1)/N
(telescoping).  So  lo/S <= P_m <= (hi/S)(1 + 1/N).

The script is the certificate proposed in the referee report of 19 December
2026 (ChatGPT, OpenAI), p. 10, with the final interval arithmetic added, also
in integers.  It uses no floating point.  Run time: between a few seconds and a minute.

Output of the run of 19 December 2026 (recorded in the paper):
  m=3  lo=1414064386748067680  hi=1414064386748400064
  m=4  lo=1168075581987510146  hi=1168075581987842541
  0.70449843 < c_tri < 0.70449847
  0.97303977 < c_sq  < 0.97303983
  0.87573579 < 0.9 c_sq < 0.87573585
  0.72401807 < c_tri/c_sq < 0.7241
  c_tri/0.805 < 0.87516 < 0.9 c_sq
"""
from math import isqrt

N, S = 10**7, 10**18

prime = bytearray([1]) * (N + 1)
prime[0] = prime[1] = 0
for p in range(2, isqrt(N) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((N - p*p)//p + 1)

P = {}
for m in (3, 4):
    lo = hi = S
    for p in range(2, N + 1):
        if prime[p] and p % m == m - 1:
            d = p*p - 1
            lo += lo//d                 # multiply by p^2/(p^2-1), rounded down
            hi += (hi + d - 1)//d       # rounded up
    hi_full = hi + (hi + N - 1)//N      # times (N+1)/N, rounded up
    P[m] = (lo, hi_full)
    print(f"m={m}  lo={lo}  hi={hi}  (with tail: P_{m} <= {hi_full}/S)")

# Enclosures of pi and sqrt(3) in units of 10^-10, checked below in integers.
U = 10**10
PI_LO, PI_HI = 31415926535, 31415926536
R3_LO, R3_HI = 17320508075, 17320508076
assert R3_LO**2 < 3*U*U < R3_HI**2
# pi: Machin's formula with rational interval arithmetic in units of 1/T.
T = 10**30


def arctan_inv(q):
    """Enclosure (lo, hi), in units of 1/T, of arctan(1/q) by the alternating series."""
    lo = hi = 0
    k, sign, power = 0, 1, q            # term = 1/((2k+1) q^(2k+1))
    while True:
        t_lo = T//((2*k + 1)*power)
        t_hi = t_lo + 1
        if sign > 0:
            lo += t_lo; hi += t_hi
        else:
            lo -= t_hi; hi -= t_lo
        if t_lo == 0:
            # the remainder of an alternating series is at most the first omitted term
            return lo - 1, hi + 1
        k += 1; sign = -sign; power *= q*q


a_lo, a_hi = arctan_inv(5)
b_lo, b_hi = arctan_inv(239)
pi_lo, pi_hi = 16*a_lo - 4*b_hi, 16*a_hi - 4*b_lo
assert PI_LO*(T//U) < pi_lo and pi_hi < PI_HI*(T//U)

# c_tri^2 = 2 sqrt3 P_3/pi^2 and c_sq^2 = 8 P_4/pi^2 as fractions num/den (lower, upper).
lo3, hi3 = P[3]
lo4, hi4 = P[4]
tri2_lo = (2*R3_LO*lo3*U, PI_HI**2*S)       # value = num/den
tri2_hi = (2*R3_HI*hi3*U, PI_LO**2*S)
sq2_lo = (8*lo4*U*U, PI_HI**2*S)
sq2_hi = (8*hi4*U*U, PI_LO**2*S)


def gt(frac, x8):
    """frac > (x8/10^8)^2 ?"""
    num, den = frac
    return num*10**16 > x8*x8*den


def lt(frac, x8):
    num, den = frac
    return num*10**16 < x8*x8*den


assert gt(tri2_lo, 70449843) and lt(tri2_hi, 70449847)
assert gt(sq2_lo, 97303977) and lt(sq2_hi, 97303983)
print("0.70449843 < c_tri < 0.70449847")
print("0.97303977 < c_sq  < 0.97303983")

# Consequences used in the paper (c_tri, c_sq in units of 10^-8, enclosures as above).
TL, TH, QL, QH = 70449843, 70449847, 97303977, 97303983
assert 9*QL > 10*87573579            # 0.9 c_sq > 0.87573579 > 0.8757
assert 9*QH < 10*87573585            # 0.9 c_sq < 0.87573585
assert TL*10**8 > 72401807*QH        # c_tri/c_sq > 0.72401807
assert TH*10**4 < 7241*QL            # c_tri/c_sq < 0.7241
assert TH*1000 < 805*87516*10**3     # c_tri/0.805 < 0.87516
assert 87516*10**3*10 < 9*QL         # 0.87516 < 0.9 c_sq
assert TH*10**7 < 8995*805*QL         # c_tri/(0.805 c_sq) < 0.8995
print("0.87573579 < 0.9 c_sq < 0.87573585")
print("0.72401807 < c_tri/c_sq < 0.7241")
print("c_tri/0.805 < 0.87516 < 0.9 c_sq")
