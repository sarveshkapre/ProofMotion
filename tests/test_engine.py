"""End-to-end native and named API tests. The oracle uses Python fractions."""
from fractions import Fraction as F
from pathlib import Path
import copy, json, math, random, struct, subprocess, sys, unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import pm
from tools.tape_codegen import pack,unpack,plans

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def scale(t,x): return tuple(t*v for v in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def sq(x): return dot(x,x)
def vec(x): return tuple(map(F,x))
def lane(a,b,r=0): return dict(start=a,stop=b,radius=r)
def scene(*lanes,g=(0,0,-8)):
    return dict(field=list(g),guides=list(lanes))
def guides(w): return pm.run(dict(op='guides',scene=w))
def body(p,v): return dict(position=p,velocity=v)

class API(unittest.TestCase):
    def test_public_examples(self):
        s=json.loads(subprocess.check_output([ROOT/'.lake/build/bin/emit']))
        for name in ('control','changed'):
            req=pm.load(ROOT/f'examples/{name}.json')
            self.assertEqual(pm.wire(req)[1],s[name])
            report=pm.run(req)
            self.assertTrue(report['safe'])
            self.assertEqual(len(report['pairs']),10)
            self.assertTrue(all(q['first_s'] is None for q in report['pairs']))
            self.assertTrue(all(F(q['minimum2'])>=F('49/625') for q in report['pairs']))
            self.assertEqual(report['events_s'][1:],[s['early']]*4)
            self.assertEqual(report['tied'],name=='control')
        self.assertEqual(report['events_s'][0],s['late'])
        self.assertEqual(F(s['late']),F(1765,3924))
        self.assertAlmostEqual(1000*(math.sqrt(F(s['late']))-math.sqrt(F(s['early']))),32.1175608124,8)
        row=pm.run(dict(op="at",scene=req["scene"],times_s=[s['early']]))[0]
        self.assertEqual(row[0],['-561/7060','-14/25','66/1765'])
        self.assertEqual(sq(sub(vec(row[0]),vec([0,'-14/25',0]))),F(1089,141200))
        self.assertTrue(all(v[0]=='0' and v[2]=='0' for v in row[1:]))
    def test_physics_not_assigned(self):
        w=pm.load(ROOT/'examples/changed.json')['scene']
        times=[]
        for x in ['-3/4','-4/5','-17/20']:
            w['guides'][0]['start'][0]=x
            events=list(map(F,guides(w)['events_s']))
            times.append(events[0])
            self.assertEqual(events[1:],[F(400,981)]*4)
        self.assertLess(times[0],times[1])
        self.assertLess(times[1],times[2])
    def test_first_different_from_closest(self):
        r=pm.run(pm.load(ROOT/'examples/crossing.json'))
        self.assertFalse(r['safe'])
        self.assertTrue(r['tied'])
        p=r['pairs'][0]
        self.assertEqual(p['closest_s'],'5/8')
        self.assertEqual(p['first_s'],dict(offset='5/8',radicand='1/256'))
        self.assertEqual(math.sqrt(5/8-math.sqrt(1/256)),.75)
    def test_contact_during_second_phase(self):
        a=lane([0,0,1],[0,0,0])
        b=lane([0,0,3],[0,0,-1])
        for order in [(a,b),(b,a)]:
            p=guides(scene(*order))['pairs'][0]
            self.assertFalse(p['clear'])
            self.assertEqual(p['minimum2'],'0')
            self.assertEqual(p['closest_s'],'3/4')
            self.assertEqual(p['first_s'],{'offset':'3/4','radicand':'0'})
    def test_touch_and_epsilon(self):
        a=lane([0,0,1],[0,0,0],"1/2")
        for s,ok in [("1",False),("1.0000000000000000000000001",True),("0.9999999999999999999",False)]:
            r=guides(scene(a,lane([0,s,1],[0,s,0],"1/2")))
            self.assertEqual(r['safe'],ok)
            self.assertEqual(r['pairs'][0]['first_s'],None if ok else {'offset':'0','radicand':'0'})
    def test_inverse_and_frames(self):
        w=pm.load(ROOT/'examples/changed.json')['scene']
        new=pm.run(dict(op="retime",scene=w,finish_s="1/2"))
        self.assertEqual(new['report']['events_s'],['1/2']*5)
        self.assertTrue(new['report']['safe'])
        self.assertEqual(new['report']['accelerations'],guides(w)['accelerations'])
        frames=pm.run(dict(op='frames',scene=new['scene'],unit_s='1/2',offset=0,step='1/6',count=8))
        self.assertEqual(frames['s'][6],'1/2')
        self.assertEqual(frames['positions'][6],frames['positions'][7])
        self.assertEqual(frames['positions'][0],[v['start'] for v in new['scene']['guides']])
        self.assertEqual(frames['positions'][6],[v['stop'] for v in new['scene']['guides']])
        self.assertEqual(frames['positions'],pm.run(dict(op="at",scene=new['scene'],times_s=frames['s'])))
    def test_pose(self):
        w=pm.load(ROOT/'examples/changed.json')['scene']
        old=guides(w)
        r=pm.run(dict(op='pose',scene=w,pose=dict(normal_a=[1,2,3],normal_b=[-2,0,1],offset=[34,-1,5])))
        self.assertNotEqual(r['scene']['field'],w['field'])
        for key in ('pairs','events_s','finish_s','safe'):
            self.assertEqual(old[key],r['report'][key])
    def test_ray(self):
        def probe(o,d,**kv):
            p=dict(op='ray',a=[0,0,0],b=[1,0,0],c=[0,1,0],origin=o,direction=d)
            return pm.run({**p,**kv})
        d=[0,0,-2]
        self.assertEqual(probe(['0.5','1/2',2],d)['status'],'hit')
        self.assertEqual(probe([0,0,0],d)['time'],'0')
        self.assertEqual(probe([0,0,-1],d)['status'],'miss')
        self.assertEqual(probe([1,1,1],d)['status'],'miss')
        self.assertEqual(probe([0,0,1],[1,0,0])['status'],'parallel')
        self.assertEqual(probe([0,0,1],d,c=[2,0,0])['status'],'degenerate')
        self.assertEqual(probe([0,'1/2',1],d,b=[0,1,0],c=[1,0,0])['status'],'hit')
        with self.assertRaises(pm.Invalid): probe([0,0,1],[0,0,0])
    def test_point_queries(self):
        a=[1,0,0]
        self.assertEqual(pm.run(dict(op='segment',start=a,end=a,point=[4,4,0]))['distance2'],'25')
        self.assertEqual(pm.run(dict(op='orient',a=[0,0,0],b=a,c=[0,1,0],d=[0,0,1]))['volume6'],'1')
    def test_acceleration(self):
        s=body([2,3,5],[0,1,2])
        g=[0,0,-10]
        a=pm.run(dict(op="step",body=s,field=g,time="1/3"))
        b=pm.run(dict(op="step",body=body(a['position'],a['velocity']),field=g,time="2/3"))
        self.assertEqual(b,pm.run(dict(op="step",body=s,field=g,time=1)))
        self.assertEqual(b['specific_energy'],a['specific_energy'])
        self.assertEqual(b['position'],['2','4','2'])
    def test_impact(self):
        req=pm.load(ROOT/'examples/elastic.json')
        x=pm.run(req)
        self.assertEqual((x["out_a"][0],x["out_b"][0]),("-3","3"))
        self.assertEqual(x['energy_before'],x['energy_after'])
        for t in ['499/1000','501/1000','-1/2']:
            with self.assertRaises(pm.Invalid): pm.run({**req,"time":t})
        data=dict(op="impact",velocity_a=[2,3,0],velocity_b=[-1,4,0],normal=[-7,0,0],
                  mass_a=2,mass_b=3,restitution="1/4")
        x=pm.run(data)
        self.assertEqual(F(x['energy_before'])-F(x['energy_after']),F(x['loss']))
        self.assertGreater(F(x['loss']),0)
        a,b=vec(x['out_a']),vec(x['out_b'])
        self.assertEqual(add(scale(2,a),scale(3,b)),(1,18,0))
        self.assertEqual((a[1],b[1]),(3,4))
        self.assertEqual(b[0]-a[0],F(3,4))
        for bad in [dict(normal=[0,0,0]),dict(normal=[1,0,0]),dict(restitution="1.01"),dict(mass_b=0)]:
            with self.assertRaises(pm.Invalid): pm.run({**data,**bad})
    def test_drift_grazes(self):
        req=pm.load(ROOT/'examples/flyby.json')
        self.assertEqual(pm.run(req)['verdict']['status'],'clear')
        req.update(a=body([-1,0,0],[3,0,0]),b=body([0,1,0],[0,0,0]),field_b=req['field_a'],
                   radius_a="1/2",radius_b="1/2",duration=1)
        r=pm.run(req)
        self.assertEqual(r['first'],{'offset':'1/3','radicand':'0'})
        self.assertEqual(r['witness_time'],'1/3')
        req['b']['position']=[0,2,0]
        self.assertEqual(pm.run(req)['verdict']['status'],'clear')
    def test_subdivision(self):
        def arc(y,r,n):
            return pm.run(dict(op="arc",radius=r,depth=n,points=[[-1,y,0],["1/2",y,0],[2,y,0]]))
        self.assertEqual(arc(0,0,7)['status'],'unresolved') # non-dyadic tangency
        self.assertEqual(arc('1/100','1/1000',0)['status'],'unresolved')
        self.assertEqual(arc('1/100','1/1000',10)['status'],'clear')
        q=arc(0,"1/100",10)
        self.assertEqual(q['status'],'contact')
        self.assertLessEqual(abs(-1+3*F(q['fraction'])),F(1,100))
    def test_different_fields(self):
        p=dict(op="balls",a=body([0,0,1],[0,0,0]),b=body([0,0,0],[0,0,0]),
               field_a=[0,0,-8],field_b=[0,0,0],radius_a=0,radius_b=0,duration=1,depth=0)
        r=pm.run(p)
        self.assertEqual(r['verdict'],dict(status="contact",fraction="1/2"))
        self.assertEqual(r['witness_time'],"1/2")
        self.assertIsNone(r['first'])
    def test_invalid(self):
        for a in ['{"op":1,"op":2}', '{"x":0.5}', '[NaN]', '[Infinity]']:
            with self.assertRaises(pm.Invalid): pm.parse(a)
        for x in [True,"-1/0","a",0.2,"1/00","1; unsafe",float(F(1,3)),"1"*257]:
            with self.assertRaises(pm.Invalid): pm.rat(x)
        for w in [scene(),scene(lane([0,0,1],[0,0,1])),scene(lane([0,0,0],[0,0,1])),
                  scene(lane([1,0,2],[0,0,2])),scene(lane([0,0,1],[0,0,0],-1))]:
            with self.assertRaises(pm.Invalid): guides(w)
        for x in [dict(op="unknown"),dict(op="guides",scene={},ignore=True),dict(op="step",body=3)]:
            with self.assertRaises(pm.Invalid): pm.run(x)
    def test_receipt_adversaries(self):
        x=pm.load(ROOT/'examples/crossing.json')
        c=pm.receipt(x)
        self.assertFalse(pm.replay(c,x)['safe'])
        forged=copy.deepcopy(c)
        forged["answer"]["safe"]=True
        with self.assertRaises(pm.Invalid): pm.replay(forged,x)
        forged['sha256']=pm.digest({k:v for k,v in forged.items() if k!='sha256'})
        with self.assertRaises(pm.Invalid): pm.replay(forged,x)
        with self.assertRaises(pm.Invalid): pm.replay(c,pm.load(ROOT/'examples/changed.json'))
        with self.assertRaises(pm.Invalid): pm.replay({**c,"proof":"sorry"},x)
    def test_tape_encoding(self):
        data=struct.pack('<6f',-0.,1.,1.1754944e-38,0.,0.,0.)
        self.assertEqual(unpack(pack(data),2),data)
        with self.assertRaises(ValueError): unpack(pack(data),3)
        with self.assertRaises(ValueError): pack(data[1:])
        with self.assertRaises(ValueError): plans([[],[]],[1],[1,0,0])

class Differential(unittest.TestCase):
    """Independent reference minimizes on the two finite endpoint segments."""
    def test_random_worlds(self):
        rng=random.Random(215331)
        tested=0
        for n in [2,3,4,5,6,7,8,9,10,12,15]:
            g=(rng.randint(-2,2),rng.randint(-2,2),-10)
            items=[]
            for k in range(n):
                stop=[rng.randint(-4,4) for _ in range(3)]
                start=list(add(stop,(rng.randint(-4,4),rng.randint(-4,4),rng.randint(2,6))))
                items.append(lane(start,stop,str(F(rng.randint(0,8),10))))
            report=guides(scene(*items,g=g))
            ds=[sub(it['stop'],it['start']) for it in items]
            end=[F(2*sq(d),dot(g,d)) for d in ds]
            self.assertEqual(end,list(map(F,report['events_s'])))
            self.assertEqual(max(end),F(report['finish_s']))
            self.assertEqual(len(report['pairs']),n*(n-1)//2)
            def position(i,s): return add(items[i]['start'],scale(min(F(1),s/end[i]),ds[i]))
            for r in report['pairs']:
                i,j=r['pair']
                def gap(s): return sub(position(i,s),position(j,s))
                def minimum(a,b):
                    x=gap(a)
                    v=sub(gap(b),x)
                    h=max(F(0),min(F(1),-dot(x,v)/sq(v))) if sq(v) else F(0)
                    return sq(add(x,scale(h,v)))
                lo,hi=sorted([end[i],end[j]])
                expect=min(minimum(F(0),lo),minimum(lo,hi))
                self.assertEqual(F(r['minimum2']),expect)
                self.assertEqual(sq(gap(F(r['closest_s']))),expect)
                r2=(F(items[i]['radius'])+F(items[j]['radius']))**2
                self.assertEqual(r['clear'],expect>r2)
                self.assertEqual(r['first_s'] is None,expect>r2)
                if r['first_s']:
                    u=F(r['first_s']['offset'])
                    q=F(r['first_s']['radicand'])
                    self.assertGreaterEqual(q,0)
                    key=float(u)-math.sqrt(q)
                    self.assertGreaterEqual(key,-1e-12)
                    self.assertLessEqual(key,float(hi)+1e-12)
                    self.assertLessEqual(float(sq(gap(key))),float(r2)+1e-10)
                    if key>1e-7:
                        self.assertGreater(float(sq(gap(key-1e-7))),float(r2)-1e-13)
                tested+=1
            self.assertEqual(report['safe'],all(r['clear'] for r in report['pairs']))
        self.assertEqual(tested,336)

if __name__=='__main__': unittest.main()
