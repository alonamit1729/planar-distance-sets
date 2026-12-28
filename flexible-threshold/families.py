"""The flexible families of the note, as functions t -> list of labelled points (complex numbers)."""
import cmath, math
W = cmath.exp(2j*math.pi/3)                      # omega
def eis_disc(R2):
    """points a+b*omega of the triangular lattice with norm a^2-ab+b^2 <= R2, as integer pairs"""
    M = int(2*math.isqrt(R2)) + 2
    return [(a, b) for a in range(-M, M+1) for b in range(-M, M+1) if a*a - a*b + b*b <= R2]
def z(p): return p[0] + p[1]*W
T = [(0, 0), (1, 0), (1, 1)]                     # 0, 1, 1+omega = -omega^2: an equilateral triangle
def polygons(m):                                 # two regular m-gons on one circle, one turned by t
    return lambda t: [cmath.exp(2j*math.pi*k/m) for k in range(m)] + [cmath.exp(1j*(2*math.pi*k/m + t)) for k in range(m)]
def nine(t):                                     # T + t*iT: 9 points, 5 distances
    return [z(x) + t*1j*z(y) for y in T for x in T]
def three_discs(R2):                             # U_R + t*T: three translating discs
    U = eis_disc(R2)
    return lambda t: [z(x) + t*z(v) for v in T for x in U]
def disc_and_point(R2):                          # U_R plus one point t*i... on the mirror line Re z = 0 (through 0)
    U = eis_disc(R2)
    return lambda t: [z(x) for x in U] + [1j*t]
