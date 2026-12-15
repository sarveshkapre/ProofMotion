"""Independent cubic curve sampling, adversarial timing, and saved Blender controls."""
from fractions import Fraction as F
import random,unittest
import pm

def cubic(xs,u):
    # Use de Casteljau evaluation to avoid the kernel's direct formula.
    row=list(map(F,xs))
    while len(row)>1:
        row=[a*(1-u)+b*u for a,b in zip(row,row[1:])]
    return row[0]

def deviation(w,ctrl,u):
    t=cubic([p[0] for p in ctrl],u)
    p=cubic([p[1] for p in ctrl],u)
    expected=F(w['position'])+F(w['velocity'])*t+F(w['acceleration'])*t*t/2
    return t,p,p-expected

class Channel(unittest.TestCase):
    def test_real_blender_keyframes(self):
        def load(name):return pm.load(pm.ROOT/f'examples/{name}.json')
        bad,ok=load('eased'),load('physical')
        self.assertEqual([bad['controls'][i] for i in (0,1,3)],[ok['controls'][i] for i in (0,1,3)])
        for k in (0,1):
            self.assertLess(abs(deviation(bad,bad['controls'],F(k))[2]),F(bad['tolerance']))
        a,b=pm.run(bad),pm.run(ok)
        self.assertEqual(a['status'],'violated')
        self.assertEqual(a['witness']['time'],'1/60')
        self.assertLess(F(a['witness']['error']),-F(1,1000))
        self.assertEqual(F(a['witness']['error']),deviation(bad,bad['controls'],F(1,2))[2])
        self.assertEqual(b['status'],'certified')
        self.assertLess(F(b['bound']),F(12,10**9))
        self.assertEqual(a['ideal'],b['ideal'])
        self.assertEqual(a['ideal'],pm.run(load('drop'))['ideal'])
        self.assertEqual(pm.run({**ok,'controls':b['ideal'],'tolerance':0})['bound'],'0')

    def test_nonuniform_clock(self):
        q=dict(op='curve',position=4,velocity=-3,acceleration=0,duration=1,tolerance=0,
               controls=[[0,4],[0,4],['1/4','13/4'],[1,1]])
        self.assertEqual(pm.run(q)['status'],'certified')
        q['controls'][1][0]='1/5'
        self.assertEqual(pm.run(q)['status'],'violated')
        for ctrl in ([[0,4],[1,4],[0,4],[1,1]],[[1,4],[1,4],[1,4],[1,1]],
                     [[0,4],[0,4],[0,4],[2,1]],[[0,4],[0,4],[0,4]],['a']*4):
            with self.assertRaises(pm.Invalid):pm.run({**q,'controls':ctrl})
        for change in [dict(duration=0),dict(tolerance=-1)]:
            with self.assertRaises(pm.Invalid):pm.run({**q,**change})

    def test_loose_bound(self):
        q=dict(op='curve',position=1,velocity=0,acceleration=-2,duration=1,tolerance='3/10',
               controls=[[0,1],['1/3',1],['2/3',0],[1,0]])
        a=pm.run(q)
        self.assertEqual(a['status'],'unresolved')
        self.assertIsNone(a['witness'])
        self.assertEqual(pm.run({**q,'tolerance':a['bound']})['status'],'certified')

    def test_independent_curve_oracle(self):
        rng=random.Random(12304)
        for _ in range(32):
            times=[0,*sorted([rng.randint(0,60),rng.randint(0,60)]),60]
            ctrl=[[str(F(t,30)),str(F(rng.randint(-90,90),17))] for t in times]
            w=dict(op='curve',position=rng.randint(-2,2),velocity=rng.randint(-3,5),
                   acceleration=rng.randint(-10,10),duration=2,
                   tolerance=str(F(rng.randint(1,20),3)),controls=ctrl)
            r=pm.run(w)
            last=F(-1)
            for i in range(49):
                u=F(i,48)
                t,p,err=deviation(w,ctrl,u)
                self.assertGreater(t,last)
                last=t
                self.assertLessEqual(abs(err),F(r['bound']))
                self.assertEqual(deviation(w,r['ideal'],u)[2],0)
            if r['witness']:
                u=F(r['witness']['parameter'])
                t,p,err=deviation(w,ctrl,u)
                self.assertGreater(abs(err),F(w['tolerance']))
                self.assertEqual([str(t),str(p),str(err)],[r['witness'][k] for k in ('time','value','error')])

if __name__=='__main__':unittest.main()
