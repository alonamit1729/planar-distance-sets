#!/usr/bin/env python3
"""P2 audit, Section 19.1 (eq:products-1) of 89-proof.tex.

Checks the perturbed Macaulay determinant construction on a system with
positive-dimensional components AND an isolated point:
   f1 = x (y-2) (x-1),  f2 = x (y-2) (y-3),  f3 = x (y-2) (x+y-4)
Zero set: line x=0, line y=2, isolated point (1,3).
Claim under test: the coefficient of the lowest power of s in
   det(Macaulay matrix of  a-combos + s z_i^4,  Y z_0 - z_j)
vanishes at Y = j-th coordinate of the isolated point (for generic a),
and the coefficient of s^{r1} Y^{r2} is exactly 1.
m = 2 unknowns, degree 4 homogenization, monomials of degree 3m+1 = 7.
"""
import itertools, random, sys
from fractions import Fraction
from sympy import symbols, Poly, QQ, interpolate, expand, factor
from sympy.polys.matrices import DomainMatrix

m = 2
z = symbols('z0:3')
x, y = z[1], z[2]
z0 = z[0]

def homog(expr_xy):
    """homogenize polynomial in (x,y)=(z1,z2) to degree 4 with z0"""
    p = Poly(expr_xy, x, y)
    out = 0
    for (i, j), c in p.terms():
        out += c * x**i * y**j * z0**(4 - i - j)
    return out

f = [x*(y-2)*(x-1), x*(y-2)*(y-3), x*(y-2)*(x+y-4)]
F = [homog(e) for e in f]

deg = 3*m + 1
monos = [e for e in itertools.product(range(deg+1), repeat=m+1) if sum(e) == deg]
idx = {e: k for k, e in enumerate(monos)}
assert len(monos) == 36

def build(a, sval, Yval, j):
    """numeric Macaulay matrix; a = m x 3 integer matrix"""
    combos = []
    for i in range(m):
        g = sum(a[i][l]*F[l] for l in range(3)) + sval*z[i+1]**4
        combos.append(Poly(g, *z))
    lin = Poly(Yval*z0 - z[j], *z)
    rows = []
    kinds = []
    for e in monos:
        row = [Fraction(0)]*len(monos)
        chosen = None
        for i in range(1, m+1):
            if e[i] >= 4:
                chosen = i
                break
        if chosen is not None:
            shift = list(e); shift[chosen] -= 4
            pol = combos[chosen-1]
            kinds.append(1)
        else:
            assert e[0] >= 1
            shift = list(e); shift[0] -= 1
            pol = lin
            kinds.append(2)
        for mon, c in pol.terms():
            t = tuple(mon[k]+shift[k] for k in range(m+1))
            row[idx[t]] += Fraction(int(c.p), int(c.q)) if hasattr(c, 'p') else Fraction(c)
        rows.append(row)
    return rows, kinds

def det(rows):
    M = DomainMatrix([[QQ(r.numerator, r.denominator) for r in row] for row in rows],
                     (len(rows), len(rows)), QQ)
    return M.det()

random.seed(1)
s_sym, Y_sym = symbols('s Y')
for j, target in ((1, 1), (2, 3)):
    a = [[random.randint(-9, 9) for _ in range(3)] for _ in range(m)]
    _, kinds = build(a, 1, 1, j)
    r1, r2 = kinds.count(1), kinds.count(2)
    # det as polynomial in s for several Y: interpolate in s
    def det_poly_s(Yv):
        pts = [(sv, det(build(a, sv, Yv, j)[0])) for sv in range(0, r1+1)]
        return Poly(interpolate(pts, s_sym), s_sym)
    # find lowest s-power e with nonzero coefficient for generic Y
    polys = {Yv: det_poly_s(Yv) for Yv in range(-3, r2 - 2)}
    lows = []
    for Yv, p in polys.items():
        coeffs = p.all_coeffs()[::-1]
        low = next((k for k, c in enumerate(coeffs) if c != 0), None)
        lows.append(low)
    e = min(l for l in lows if l is not None)
    # coefficient c_e(Y) by interpolation in Y
    pts = []
    for Yv, p in polys.items():
        coeffs = p.all_coeffs()[::-1]
        pts.append((Yv, coeffs[e] if e < len(coeffs) else 0))
    ce = Poly(interpolate(pts, Y_sym), Y_sym)
    # top coefficient check: coefficient of s^r1 in det at Y is Y^r2 * 1 + lower
    top = []
    for Yv, p in polys.items():
        coeffs = p.all_coeffs()[::-1]
        top.append((Yv, coeffs[r1] if r1 < len(coeffs) else 0))
    topY = Poly(interpolate(top, Y_sym), Y_sym)
    print(f"coordinate j={j}: rows type1={r1}, type2={r2}; lowest s power e={e}")
    print("   c_e(Y) =", factor(ce.as_expr()))
    print("   c_e(target=%d) = %s  (claim: 0)" % (target, ce.eval(target)))
    print("   coefficient of s^r1: degree in Y =", topY.degree(), " leading coeff =", topY.LC(),
          "(claim: degree r2, coeff 1)")
