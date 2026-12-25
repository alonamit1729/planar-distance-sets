"""Run from eleven/ with python -m unittest -v test_certified_extensions."""
import collections, json, unittest, random
from unittest.mock import patch
from rigid import *
import core
from certified_extensions import *
from fractions import Fraction as Q

class TestCertified(unittest.TestCase):
    def test_closed_intervals_and_precision(self):
        self.assertEqual(stabbing([(0,2),(2,4)]),1)
        self.assertEqual(stabbing([(0,1),(2,3),(3,4)]),2)
        # Distinct integer endpoints that are indistinguishable in binary64.
        t=2**100
        self.assertEqual(stabbing([(t,t),(t+1,t+1)]),2)
        D=Dyadic(12)
        a=Q(-2,3); b=Q(7,11)
        for interval,x in [(D.mul(D.point(a),D.point(b)),a*b),(D.square(D.point(a)),a*a)]:
            self.assertLessEqual(Q(interval[0],D.S),x)
            self.assertGreaterEqual(Q(interval[1],D.S),x)
        l,h=D.sqrt(D.point(Q(2)))
        self.assertLessEqual(l*l,2*D.S**2); self.assertGreaterEqual(h*h,2*D.S**2)

    def test_multiquadratic_canonicalization(self):
        self.assertEqual(radical(Q(8,9)),scale(radical(Q(2)),Q(2,3)))
        self.assertEqual(mul(radical(Q(2)),radical(Q(3))),radical(Q(6)))
        self.assertEqual(mul(radical(Q(6)),radical(Q(15))),scale(radical(Q(10)),3))
        self.assertNotEqual(radical(Q(2)),radical(Q(3)))
        self.assertEqual(add(radical(Q(2)),neg(radical(Q(2)))),())

    def test_close_distinct_points_kept(self):
        # Normalized core: first squared distance 1. Both additions are
        # genuine, but their mutual squared distance is 8e-12 < 1e-9.
        K=fd.Configuration([(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1))],Q(1),Q(1),Q(0))
        irr=[((Q(0),Q(0)),(Q(1),Q(0)),Q(2,10**12))]
        ch=rational_choices(K,5,{},irr,2)
        self.assertEqual(len(ch),1)
        d=mq_d2(K,*ch[0]); self.assertEqual(d,mq(Q(8,10**12)))
        self.assertEqual(len(rational_shape(K,ch[0],fd,ff)[0]),7)
        self.assertLess(float(dict(d)[1]),1e-9)  # original would reject this genuine pair

    def test_mixed_quadratic_shape(self):
        K=fd.Configuration([(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1))],Q(1),Q(1),Q(0))
        self.assertEqual(len(rational_shape(K,((radical(Q(2)),radical(Q(3))),),fd,ff)[0]),5)

    def test_base_residue_fallback(self):
        # Deliberately force a noninjective palette-difference reduction.
        # Mock only descriptor generation, not the modular/exact count logic.
        # This isolates the base-residue branch; it is not a seven-point core.
        K=fd.Configuration([(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(2))],Q(1),Q(1),Q(0))
        # p=7: old={1,4,5}, differences collide (e.g. -3 and 4).
        # Synthetic linear descriptor accepted by count_new.
        desc=('m',(0,1),(0,2))
        def make_mock(conf,vals,d):
            if isinstance(conf.A,core.nmod): return core.nmod(0,7),core.nmod(0,7)
            return Q(7),Q(0)
        with patch.object(core,'primes_with_root',return_value=iter([(7,None)])),patch.object(core,'constructions',return_value=iter([desc])),patch.object(core,'make',side_effect=make_mock):
            good,irr,_=core.candidates(K,4,None)
        self.assertIn((Q(7),Q(0)),good)

    def test_nonrational_interval_no_close_rejection(self):
        F=fd.NumberField([-2,0,1]); e=lambda v:F.one*v
        K=fd.Configuration([(e(0),e(0)),(e(1),e(0)),(e(0),e(1))],e(1),e(1),e(0))
        irr=[((e(0),e(0)),(e(1),e(0)),e(Q(3,10**12)))]
        ch=interval_choices(K,5,F,1,{},irr,2)
        self.assertEqual(len(ch),1)

    def test_actual_pattern_zero(self):
        with open(T13+'/solutions7.json') as f: S=json.load(f)
        s,=list(r13.sols(r13.L7[0],S['0'])); self.assertIsNone(s.field)
        K=fd.place(s.pattern,s.lengths); good,irr,red=core.candidates(K,4,None)
        ch=rational_choices(K,4,good,irr,4)
        self.assertEqual(len(ch),15)
        self.assertTrue(all(r in (1,3) for pts in ch for p in pts for x in p for r,q in x))
        ks={rational_shape(K,x,fd,ff) for x in ch}
        self.assertEqual(len(ks),3); self.assertEqual({len(k[0]) for k in ks},{6})

if __name__=='__main__': unittest.main()
