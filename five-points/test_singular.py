"""Run from five-points with python -m unittest -v test_singular."""
import unittest
from itertools import combinations

import sympy as sp

import degenerate as d
from patterns import EDGES, PERMS, classes, normalize, orbit_reps

O, E, I = map(sp.Matrix, [(0, 0), (1, 0), (0, 1)])
TYPES = (20, 57, 60, 63, 71, 73)


def reflect(p, a, b):
    v = b - a
    return a + 2*v.dot(p-a)/v.dot(v)*v - (p-a)


def sheets(i, h):
    """Two rational arcs per type. First arc is on the published family."""
    if i == 20:
        c, s = (1-h*h)/(1+h*h), 2*h/(1+h*h)
        return [(-c*E+s*I, (1+c)*E+k*s*I, 6*E+I) for k in (1, -1)]
    if i == 57:
        return [(I, 4*E+h*I, -3*E-k*h*I) for k in (1, -1)]
    if i == 60:
        return [(I, -2*E+h*I, 3*I-k*h*E) for k in (1, -1)]
    if i in (63, 71):
        a, b, p4 = (O, E, 4*E+h*I) if i == 63 else (E, I, -3*E+4*I+h*(E+I))
        w = p4+b-a
        return [(I, z, p4) for z in (w, reflect(w, b, p4))]
    if i == 73:
        p3 = 4*E+h*I
        return [(p2, p3, sp.Matrix([[0, -1], [1, 0]])*(p3-p2))
                for p2 in (-3*E-h*I, -3*E+h*I)]
    raise ValueError(i)


class SingularTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reps = orbit_reps(7)

    def check_point(self, i, pts, rank):
        p = (O, E, *pts)
        ds = [(p[a]-p[b]).dot(p[a]-p[b]) for a, b in EDGES]
        self.assertTrue(all(v > 0 for v in ds))
        self.assertEqual(len(set(ds)), 7)
        self.assertEqual(normalize(ds), self.reps[i])
        _, jac = d.system(self.reps[i])
        self.assertEqual(jac.subs(dict(zip(d.X, sp.Matrix.vstack(*pts)))).rank(), rank)
        return ds

    def test_both_inclusions(self):
        x, y, u, v, w, z = d.X
        circle = x*x + y*y - 1
        simple = {
            20: [x+1, y, u-2, v],
            57: [circle, u+w-1, v, z],
            60: [circle, v, w-(1-u)*x, z-(1-u)*y],
            63: [circle, u-w-1, v, z],
            71: [circle, u-w-x+1, v-z-y, (x-1)*z-y*(w-1),
                 (x+1)*(w-1)+y*z],  # closure at p2=p1
            73: [u+x-1, y, v, w*w+z*z-(2*u-1)**2],
        }
        self.assertEqual({self.reps[i] for i in TYPES}, set(d.FAMILIES))
        for i in TYPES:
            with self.subTest(i=i):
                lab = self.reps[i]
                basis = d.deficient_locus(lab)
                # Equality of ideals, including the algebraic closure at excluded points.
                compact = sp.groebner(simple[i], *d.X, order='grevlex', domain=sp.QQ)
                actual = sp.groebner(basis.exprs, *d.X, order='grevlex', domain=sp.QQ)
                self.assertEqual(compact.exprs, actual.exprs)
                forward, minor = d.check_family(lab, basis)
                self.assertTrue(forward)
                self.assertIsNotNone(minor)
                self.assertTrue(d.check_reverse(i, lab, basis))

    def test_missing_collinearity_is_detected(self):
        # The forward check alone accepts this strictly larger locus.
        x, y, u, v, w, z = d.X
        weak = sp.groebner([x*x+y*y-1, u-w-x+1, v-z-y], *d.X)
        lab = self.reps[71]
        self.assertTrue(d.check_family(lab, weak)[0])
        self.assertFalse(d.check_reverse(71, lab, weak))

    def test_two_sheets(self):
        h = sp.Symbol('h')
        for i in TYPES:
            with self.subTest(i=i):
                arcs = [sp.Matrix.vstack(*pts) for pts in sheets(i, h)]
                self.assertEqual(arcs[0].subs(h, 0), arcs[1].subs(h, 0))
                self.check_point(i, sheets(i, sp.S.Zero)[0], 2)
                velocities = []
                f, _ = d.system(self.reps[i])
                for arc in arcs:
                    sub = dict(zip(d.X, arc))
                    self.assertTrue(all(sp.cancel(g.xreplace(sub)) == 0 for g in f))
                    velocities.append(arc.diff(h).subs(h, 0))
                self.assertEqual(sp.Matrix.hstack(*velocities).rank(), 2)
                for value in (sp.Rational(1, 50), -sp.Rational(1, 50)):
                    for pts in sheets(i, value):
                        self.check_point(i, pts, 3)

    def test_type_60_triples(self):
        pts = (I, -2*E, 3*I)
        self.assertEqual(set(self.check_point(60, pts, 2)), {1, 2, 4, 5, 9, 10, 13})
        p = (O, E, *pts)
        triples = {t for t in combinations(range(5), 3) for a, b, c in [t]
                   if sp.Matrix.hstack(p[b]-p[a], p[c]-p[a]).det() == 0}
        self.assertEqual(triples, {(0, 1, 3), (0, 2, 4)})

    def test_all_collinear_and_negative_scale(self):
        for i, xs in [(20, (-1, 2, 7)), (57, (-1, 6, -5)), (71, (-1, -11, -9))]:
            self.check_point(i, tuple(x*E for x in xs), 2)
        self.check_point(73, (4*E, -3*E, -7*I), 2)

    def test_no_nontrivial_distance_preserving_permutation(self):
        for i in TYPES:
            blocks = classes(self.reps[i])
            fixed = [p for p in PERMS if all(
                {tuple(sorted((p[a], p[b]))) for a, b in block} == set(block)
                for block in blocks)]
            self.assertEqual(fixed, [tuple(range(5))])


if __name__ == '__main__':
    unittest.main()
