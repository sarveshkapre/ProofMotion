"""Bridge, film-byte layout, rational time-grid and negative-input tests."""
from fractions import Fraction as F
import math,random,struct,unittest
import pm
from tools import track,replay_tape
from tools.tape_codegen import unpack

class Timeline(unittest.TestCase):
    def test_grid(self):
        cases=[(0,30),(1,30),('400/981',48000),('1765/3924',48000),
               ('1/4',1),('49/4',1),('49/16',2),('1/1000000',500),('9/4',60)]
        g=random.Random(4901)
        cases.extend((str(F(g.randrange(10**24),g.randrange(1,10**25))),g.randrange(1,250001)) for _ in range(36))
        for s,k in cases:
            actual=pm.run(dict(op='grid',event_s=s,rate=k))
            x=F(s)*k*k
            floor=math.isqrt(x.numerator//x.denominator)
            self.assertEqual(actual,{'before':floor,'at_or_after':floor+(floor*floor!=x),
                                     'nearest':floor+(x>=F(2*floor+1,2)**2)})
        for s,k in [(1,0),(-2,1),(1,-1),(1,False),('0.1',250001)]:
            with self.assertRaises(pm.Invalid):pm.run(dict(op='grid',event_s=s,rate=k))

    def test_camera_layout(self):
        # Distinct values in every word detect an extra five triples, even
        # when a guide coincides with a body in a held establishing shot.
        row=list(range(68))
        for i in range(5):
            row[19+4*i]=.061
            row[39+4*i]=.009
        data=struct.pack('<68f',*row)
        actors,radii,markers=replay_tape.split(data)
        for code,base in [(actors,16),(markers,36)]:
            expected=b''.join(struct.pack('<fff',*row[i:i+3]) for i in range(base,base+20,4))
            self.assertEqual(unpack(code,5),expected)
            with self.assertRaises(ValueError):unpack(code,10)
        self.assertEqual(unpack(radii,2),struct.pack('<6f',0,0,15,0,1,58))
        self.assertEqual(replay_tape.camera_rows(data*2),[(actors,radii,markers)]*2)
        for wrong in [data+b'\0',data[:-4],data[:76]+b'\0'*4+data[80:],data[:220]+b'\0'*4+data[224:]]:
            with self.assertRaises(ValueError):replay_tape.camera_rows(wrong)

    def test_unrelated_three_dimensional_clip(self):
        req=pm.load(pm.ROOT/'examples/tilted.json')
        spec,ans,positions=track.evaluate(req)
        self.assertEqual(len(set(ans['events_s'])),3)
        raw=track.serialize(positions)
        self.assertEqual(len(raw),61*3*12)
        words,peak=track.compare(positions,raw)
        self.assertTrue(0<peak<F(1,10**7))
        src=track.theorem(spec,ans,words,10**7)
        self.assertIn('Strip 10000000 world clock 61',src)
        self.assertNotIn('BrokenCircle',src)
        self.assertNotIn('sorry',src)
        for bad in [raw[12:],raw+b'\0',raw[12:24]+raw[:12]+raw[24:],
                    raw[36:72]+raw[:36]+raw[72:],
                    *(struct.pack('<f',x)+raw[4:] for x in [1.,math.inf,-math.inf,math.nan])]:
            with self.assertRaises(pm.Invalid):track.compare(positions,bad)
        with self.assertRaises(pm.Invalid):track.compare(positions,raw,10**10)
        with self.assertRaises(pm.Invalid):track.compare(positions,raw,0)
        with self.assertRaises(pm.Invalid):track.theorem(spec,ans,words[1:],10**7)
        different_clock=track.evaluate({**req,'offset':'1/100'})[2]
        with self.assertRaises(pm.Invalid):track.compare(different_clock,raw)
        for change in [dict(count=0),dict(scene=pm.load(pm.ROOT/'examples/crossing.json')['scene'])]:
            with self.assertRaises(pm.Invalid):track.evaluate({**req,**change})

    def test_holds_and_signed_zero(self):
        req=pm.load(pm.ROOT/'examples/tilted.json')
        spec,ans,positions=track.evaluate({**req,'step':0,'offset':1,'count':5})
        words,err=track.compare(positions,track.serialize(positions))
        self.assertEqual(len(set(words)),1)
        self.assertIn('Tape.constant',track.theorem(spec,ans,words,10**7))
        _,x=track.compare([[[0,0,0]]],struct.pack('<fff',-0.,0.,0.))
        self.assertEqual(x,0)

    def test_cut_regression(self):
        for name in ('control','changed','restored'):
            req=pm.load(pm.ROOT/f'examples/{name}.json')
            self.assertEqual(pm.receipt(req),pm.load(pm.ROOT/f'artifacts/{name}.receipt.json'))
        first=lambda name:pm.load(pm.ROOT/f'examples/{name}.json')['scene']['guides'][0]['start']
        c,d,r=[list(map(F,first(k))) for k in ('control','changed','restored')]
        self.assertEqual([p-q for p,q in zip(c,d)],[F(1,20),0,0])
        self.assertEqual(sum((p-q)**2 for p,q in zip(d,r)),F(1089,141200))
        self.assertEqual(d[0]*r[2],r[0]*d[2])

if __name__=='__main__':unittest.main()
