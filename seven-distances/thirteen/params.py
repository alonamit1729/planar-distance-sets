"""The squared lengths of each flexible pattern as rational functions of s, checked against its prime ideal."""
from sym import *
import json
xs = sp.symbols('x1:6'); s_ = sp.Symbol('s'); loc = {str(x): x for x in xs}
SOL = os.path.join(HERE, 'families7.json')
PLANE = {   # rational parametrisations (x4, x5, denominator) from Singular's paraPlaneCurve, t = 1
 ('567', 0): ('s**4+8*s**3+18*s**2+8*s+1', 's**4+5*s**3+15*s**2+5*s+1', '3*s**4+3*s**3+3*s**2'),
 ('502', 0): ('s**4+8*s**3+18*s**2+8*s+1', '9*s**4+18*s**3+9*s**2', 's**4-s**3-s+1'),
 ('4408', 1): ('32*s**5+240*s**4+720*s**3+1080*s**2+810*s+243', '2*s**5+103*s**4+1420*s**3+2405*s**2+800*s+75', '45*s**5+618*s**4+2030*s**3-684*s**2-315*s+98'),
 ('4516', 0): ('-s**4', 's**5', '-25*s**4-50*s**3-35*s**2-10*s-1')}
def to_rf(e):
    n, d = sp.fraction(sp.cancel(sp.together(e)))
    f = lambda q: [int(c) for c in reversed(sp.Poly(q, s_).all_coeffs())]
    n, d = sp.Poly(n, s_), sp.Poly(d, s_); k = sp.ilcm(*[c.q for c in n.all_coeffs() + d.all_coeffs()])
    return RF(fmpz_poly(f((n * k).as_expr())), fmpz_poly(f((d * k).as_expr())))
def rest(B, val):
    """Solve for the other unknowns one at a time by elements of the basis that are linear in one unknown."""
    val = dict(val)
    while len(val) < len({v for g in B for v in g.free_symbols}):
        for g in B:
            fr = g.free_symbols - set(val)
            if len(fr) == 1:
                v, = fr; e = sp.Poly(sp.expand(g), v)
                if e.degree() == 1:
                    l = sp.cancel(e.nth(1).subs(val))
                    if l != 0: val[v] = sp.cancel(-e.nth(0).subs(val) / l); break
        else: raise ValueError('not solved')
    return val
def curve(i, j, primes):
    B = [sp.sympify(b.replace('^', '**'), locals=loc) for b in primes[j][1]]
    if (i, j) in PLANE: a, c, z = map(sp.sympify, PLANE[i, j]); val = {xs[3]: a / z, xs[4]: c / z}
    else:
        nl = [g for g in B if sp.Poly(g).total_degree() > 1]
        if not nl: v = max((v for g in B for v in g.free_symbols), key=str); val = {v: s_}
        else:
            g, = nl; pv, qv = sorted(g.free_symbols, key=str); base = None
            for den in range(1, 60):
                for num in range(-150, 151):
                    q0 = sp.Rational(num, den)
                    for r in sp.Poly(g.subs(qv, q0), pv).ground_roots(): base = (r, q0); break
                    if base: break
                if base: break
            t = sp.Symbol('t'); h = sp.expand(g.subs({pv: base[0] + t, qv: base[1] + s_ * t}))
            tt = sp.cancel(-h.coeff(t, 1) / h.coeff(t, 2)); val = {pv: base[0] + tt, qv: base[1] + s_ * tt}
    val = rest(B, {k: sp.cancel(v) for k, v in val.items()})
    for g in B: assert sp.cancel(g.subs(val)) == 0
    return val
def lengths(pattern, val):
    _, vs = fd.length_symbols(pattern); return [RF.of(1) if v == 1 else to_rf(val[v]) for v in vs]
def at_infinity(pattern, val):
    """The point of the curve that s = oo gives (the only affine point the parametrisation can miss), or None."""
    _, vs = fd.length_symbols(pattern); out = []
    for v in vs:
        if v == 1: out.append(Fraction(1)); continue
        n, d = (sp.Poly(q, s_) for q in sp.fraction(val[v]))
        if n.degree() > d.degree(): return None
        r = n.LC() / d.LC() if n.degree() == d.degree() else sp.Integer(0); out.append(Fraction(int(r.p), int(r.q)))
    return out if len(set(out)) == len(out) and 0 not in out else None
