"""Exact accelerated sweeps, including grazing contacts missed by sampling."""
from fractions import Fraction as F
import math,random,unittest
import pm

def check_band(test,answer,bits,duration=1):
    test.assertEqual(answer['status'],'bracket')
    lo,hi=map(F,[answer['lower'],answer['upper']])
    test.assertTrue(0<=lo<=hi<=duration)
    test.assertLessEqual(hi-lo,F(duration)/2**bits)
    return lo,hi

class Isolation(unittest.TestCase):
    def test_irrational_graze(self):
        w=pm.load(pm.ROOT/'examples/graze.json')
        lo,hi=check_band(self,pm.run(w),w['bits'])
        self.assertLess(2*lo*lo,1)
        self.assertGreater(2*hi*hi,1)
        # The squared distance gap is (2 t²−1)². It *never* goes negative.
        for sec in range(1,10):
            req={**w,'duration':sec}
            lo,hi=check_band(self,pm.run(req),w['bits'],sec)
            self.assertLess(2*lo*lo,1)
            self.assertGreater(2*hi*hi,1)
        self.assertEqual(pm.run({**w,'duration':'7/10'}),dict(status='clear'))
        miss={**w,'radius_b':str(F(1,2)-F(1,10**20))}
        hit={**w,'radius_b':str(F(1,2)+F(1,10**20))}
        self.assertEqual(pm.run(miss),dict(status='clear'))
        self.assertEqual(pm.run({**miss,'bits':12}),dict(status='unresolved'))
        self.assertLess(F(pm.run(hit)['upper']),lo)
        old={**w,'op':'balls','depth':16}
        del old['bits']
        self.assertEqual(pm.run(old)['verdict']['status'],'unresolved')

    def test_multiple_contacts(self):
        # x(t)=(5t−1)(5t−4) has two interior roots. The first is 1/5.
        w=dict(op='arc_first',points=[[4,0,0],['-17/2',0,0],[4,0,0]],radius=0,bits=35)
        lo,hi=check_band(self,pm.run(w),35)
        self.assertTrue(lo<=F(1,5)<=hi)
        # A single root of multiplicity four in the distance polynomial.
        # x=(3t−1)^2 has Bézier control points 1,−2,4.
        w.update(points=[[1,0,0],[-2,0,0],[4,0,0]])
        lo,hi=check_band(self,pm.run(w),35)
        self.assertTrue(lo<=F(1,3)<=hi)
        for x,r in [(1,0),(1,1),(0,0),(-1,2)]:
            k=pm.run({**w,'points':[[x,0,0]]*3,'radius':r})
            self.assertEqual(k,dict(status='clear') if abs(x)>r else dict(status='bracket',lower='0',upper='0'))
        w.update(points=[[2,0,0],[1,0,0],[0,0,0]],bits=16)
        self.assertEqual(pm.run(w)['upper'],'1')
        self.assertEqual(pm.run({**w,'radius':1})['upper'],'1/2')
        for change in [dict(bits=97),dict(bits=-1),dict(radius=-1),dict(points=[])]:
            with self.assertRaises(pm.Invalid):pm.run({**w,**change})

    def test_independent_random_quadratic_oracle(self):
        # Physical x(t)=a*t^2+b*t+c, y=z=0. Solve x=±radius
        # analytically, then compare the earliest admissible root.
        rng=random.Random(130215)
        hit=miss=0
        for _ in range(96):
            a,b,c=(rng.randint(-10,10) for _ in range(3))
            r=rng.randint(0,4)
            dt=rng.randint(1,5)
            w=pm.load(pm.ROOT/'examples/graze.json')
            w.update(a=dict(position=[c,0,0],velocity=[b,0,0]),
                     field_a=[2*a,0,0],duration=dt,bits=31,radius_a=r,radius_b=0)
            roots=[0] if abs(c)<=r else []
            for target in (-r,r):
                disc=b*b-4*a*(c-target)
                if a and disc>=0:
                    roots.extend((-b+k*math.sqrt(disc))/(2*a) for k in (-1,1))
                if not a and b:roots.append((target-c)/b)
            valid=[t for t in roots if 0<=t<=dt]
            q=pm.run(w)
            if valid:
                hit+=1
                lo,hi=check_band(self,q,31,dt)
                self.assertTrue(float(lo)-1e-14<=min(valid)<=float(hi)+1e-14,(w,q,valid))
            else:
                miss+=1
                self.assertEqual(q,dict(status='clear'),w)
        self.assertGreater(min(hit,miss),24)

if __name__=='__main__': unittest.main()
