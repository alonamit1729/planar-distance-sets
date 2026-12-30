import unittest,random
from catalog import *
from generate import chart

class Tests(unittest.TestCase):
    def test_gcd_and_close(self):
        f=(t*t-2)*(t-3)
        r=isolate(f)
        self.assertEqual(len(r),3)
        self.assertEqual([x.sgn(t*t-2) for x in r],[0,0,1])
        self.assertEqual(tarski(f,t*t-2),1)
        self.assertEqual(tarski(f,P([])),0)
        self.assertEqual(r[1].sgn(t*t-2-Q(1,10**250)),-1)
        self.assertEqual(r[1].sgn(t*t-2+Q(1,10**250)),1)
        self.assertEqual(r[1].sgn(t-Q(14142135623730950488016887242096980785696718753769480731766797379907324784621070388503875343276415727,10**100)),1)
        self.assertEqual(Root(t-1,Q(1),Q(1)).sgn(t-1),0)
    def test_same_number_different_parameter(self):
        a=t*t-2;b=t*t-8
        x,y=isolate(a);u,v=isolate(b)
        self.assertEqual(number_key(a,t,y),number_key(b,t/2,v))
        self.assertNotEqual(number_key(a,t,x),number_key(b,t/2,v))
        self.assertEqual(number_key(a,t*t,x),number_key(a,t*t,y))
        self.assertNotEqual(number_key(a,t,y),number_key(a,t+Q(1,10**30),y))
    def test_schur(self):
        # C = [[2,x^T],[x,(xx^T+S)/2]] with S rank 0,1 or 2.
        x=[2,4,6,8];v=[1,2,3,4]
        for s in (-1,0,1):
            B=[[(x[i]*x[j]+s*v[i]*v[j])*Q(1,2)for j in range(4)]for i in range(4)]
            C=fmpq_mat([[2]+x]+[[x[i]]+B[i]for i in range(4)])
            H=sum(2*C[i,i]-C[0,i]**2 for i in range(1,5))
            self.assertEqual(C.rank(),1+bool(s))
            self.assertEqual(sign(H),s)
        # trace >0 is insufficient without the rank hypothesis
        C=fmpq_mat([[2,0,0],[0,2,0],[0,0,-1]])
        self.assertGreater(2*(C[1,1]+C[2,2]),0)
        self.assertGreater(C.rank(),2)
    def test_minors(self):
        rng=random.Random(7789)
        for p in ['000121234505605','001123045420601','000123402513556','000000000123456']:
            for _ in range(4):
                S=[1]+[rng.randrange(-20,21)for i in X]
                C=mat(p,S)
                D=[int(fmpq_mat([[C[i][j] for j in J]for i in I]).det()) for I,J in
                   it.combinations_with_replacement(it.combinations(range(5),3),2)]
                def val(m):
                    v=1
                    for s,a in zip(S[1:],exps(m)):v*=s**a
                    return v
                L=[sum(c*val(m)for m,c in f.items())for f in build(p)]
                self.assertEqual([i for i in L if i],[i for i in D if i])
    def test_derived_replay(self):
        p='001123045420601'
        with open('proof.jsonl') as src:
            row=next(r for r in map(json.loads,src) if r[1]==p)
        q,_=chart(p,row[2][-1][0]);pr,r=row[-1]
        _,_,f,W=eliminate(q,pr,r)
        counts,A,_=catalogue(q,r[1],f,W)
        self.assertEqual(len(A),2)
        self.assertEqual(A[0][1],A[1][1])
        self.assertNotEqual(A[0][0],A[1][0])
        with self.assertRaises(ValueError):eliminate(q,[[0,99]]+pr,r)
        with self.assertRaises(ValueError):validate(q,r[1],f,W[:-1]+[W[1]])
        with open('release.txt') as src:rows=[l.split()[1:] for l in src if l.startswith(p)]
        self.assertTrue(compare(A,rows)[0])
        self.assertFalse(compare(A,[v[:-1]+['-'] for v in rows])[0])
    def test_group_kernel(self):
        p='000000000123456'
        self.assertEqual(len(actions(p)),24)
        stab=sum(all(p[k]==p[j]for k,j in enumerate(v)) for v in VP)
        self.assertEqual(stab,2)
    def test_collinear(self):
        # Six points with exactly seven distances on the line, H=0.
        X0=[0,1,2,3,4,7]
        d=[(X0[i]-X0[j])**2 for i,j in E]
        val=list(dict.fromkeys(d));self.assertEqual(len(val),7)
        p=''.join(str(val.index(v))for v in d);W=[P([v]) for v in val]
        f=t-sum(v*2**j for j,v in enumerate(val[1:]))
        self.assertEqual(validate(p,2,f,W),0)

if __name__=='__main__':unittest.main()
