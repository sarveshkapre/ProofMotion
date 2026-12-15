"""An exact motion editor for a free vertical bounce and an air-table shot.

Host proposes event times. ProofMotion checks/solves the flows, impacts and
channel fits. The companion Lean check verifies the event schedules, bounds
and the actual captured cubic controls. No source curve is overwritten.
"""
from fractions import Fraction as Q
from pathlib import Path
from decimal import Decimal
from math import isqrt
from itertools import pairwise
import argparse,hashlib,json,sys,struct

ROOT=Path(__file__).resolve().parents[1]
E=ROOT.parent
D=ROOT/'build'
T=ROOT/'takes'
sys.path.insert(0,str(E))
import pm

TOL=Q(1,1000000)  # one micrometre per axis
CLOCK=Q(1,1000000)
SPEED=Q(1,1000000)
def check(b,msg):
    if not b: raise ValueError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def no_dupes(pairs):
    out={}
    for k,v in pairs:
        check(k not in out,f'Duplicate key {k}')
        out[k]=v
    return out
def read(p):
    return json.loads(p.read_text(),parse_float=Decimal,object_pairs_hook=no_dupes,
                      parse_constant=lambda k: (_ for _ in ()).throw(ValueError(k)))
def atom(v):
    if isinstance(v,Q) or isinstance(v,Decimal):return str(v)
    if isinstance(v,dict):return {k:atom(x) for k,x in v.items()}
    if isinstance(v,(tuple,list)):return [atom(x) for x in v]
    return v
def save(p,v):p.write_text(json.dumps(atom(v),indent=2,ensure_ascii=False,allow_nan=False)+'\n')
def roots(x):
    check(x>=0,'Negative discriminant')
    s=Q(isqrt(x.numerator),isqrt(x.denominator))
    check(s*s==x,'An irrational event needs a separate algebraic clock')
    return s
def Qs(items):return [Q(x) for x in items]
def require_frozen():
    seen=set()
    for line in (T/'SHA256SUMS').read_text().splitlines():
        h,name=line.split('  ')
        p=ROOT/name
        check(p.resolve().is_relative_to(T) and sha(p)==h and name not in seen, 'Input differs '+name)
        seen.add(name)
    check(seen=={'takes/'+s+'/'+f+'.json' for s in ['bank','drop'] for f in ['physics','animation']},'Incomplete input set')

class Recorder:
    def __init__(self):self.records={}
    def call(self,name,**kw):
        check(name not in self.records,'Duplicate receipt '+name)
        cert=pm.receipt(atom(kw))
        self.records[name]=cert
        return cert['answer']
    def step(self,name,pos,vel,g,dt):
        r=self.call(name,op='step',body=dict(position=pos,velocity=vel),time=dt,field=g)
        return Qs(r['position']),Qs(r['velocity'])
    def curve(self,name,start,vel,acc,dt,ctrl,tol=TOL):
        return self.call(name,op='curve',position=start,velocity=vel,acceleration=acc,
                         duration=dt,tolerance=tol,controls=ctrl)
def drop_plan(physical,rec):
    b,=physical['bodies']
    g=Qs(physical['field']);p,v=Qs(b['position']),Qs(b['velocity'])
    e=Q(physical['rail']);contact=Q(physical['floor'])+Q(b['radius'])
    end=Q(physical['duration'])
    check(g[:2]==v[:2]==[0,0] and g[2]<0 and 0<e<=1 and p[2]>contact and end>0,'Unsupported bounce setup')
    d=-g[2];t=Q(0);plan=[]
    while t<end:
        check(len(plan)<128,'Event budget or accumulating bounces')
        until=(v[2]+roots(v[2]**2+2*d*(p[2]-contact)))/d
        check(until>0,'No forward event')
        dt=min(until,end-t)
        if 0<v[2]/d<dt:dt=v[2]/d
        stop=t+dt
        a,u=rec.step(f'fall_{len(plan)}',p,v,g,dt)
        hit=dt==until
        check(a[2]>=contact and ((a[2]==contact)==hit),'Invalid event')
        w=u.copy()
        if hit:
            check(u[2]<0,'Resting contact needs a different model')
            w[2]=-e*u[2]
        plan.append(dict(at=t,dt=dt,x=p[2],v=v[2],a=g[2],end=a[2],arrival=u[2],out=w[2],hit=hit))
        p,v,t=a,w,stop
    return plan

def assess_drop(plan,raw,rec,tag):
    check(len(raw['spans'])==len(plan),'Re-keying required, refusing to silently change poses')
    findings=[];patch=[]
    for j,(s,k) in enumerate(zip(plan,raw['spans'],strict=True)):
        check(Q(k['at'])==s['at'] and Q(k['duration'])==s['dt'],'Unexpected authored clock')
        controls=[Qs(p) for p in k['controls']]
        check(abs(controls[0][1]-s['x'])<=TOL and abs(controls[-1][1]-s['end'])<=TOL,
              'A pose itself differs from the law. Handle-only repair unavailable.')
        r=rec.curve(tag+'_'+str(j),s['x'],s['v'],s['a'],s['dt'],controls)
        check(r['status']!='unresolved','No decision from current bound and probes')
        w=r['witness']
        findings.append(dict(span=j,status=r['status'],bound_m=r['bound'],
                 witness=None if w is None else dict(at=s['at']+Q(w['time']),error_m=w['error'],u=w['parameter'])))
        if r['status']=='violated':
            patch.append(dict(span=j,controls=r['ideal']))
    return findings,patch

def table_plan(spec,rec):
    """Exact common-field encounter and rail scheduler for two coasting discs.

    Simultaneous contacts and non-rational first events are unsupported.
    A detector verdict may report insufficient precision. Never treat it as a miss.
    """
    bodies=spec['bodies']
    check(len(bodies)==2 and Qs(spec['field'])==[0,0,0],'Two free discs with zero field required')
    p=[Qs(b['position']) for b in bodies];v=[Qs(b['velocity']) for b in bodies]
    r=[Q(b['radius']) for b in bodies];m=[Q(b['mass']) for b in bodies]
    horizon=Q(spec['duration']);ew=Q(spec['rail']);e=Q(spec['coefficient'])
    bounds=[[Q(a),Q(b)] for a,b in spec['walls']]
    check(horizon>0 and all(z>0 for z in m+r) and 0<ew<=1 and 0<=e<=1,'Bad material data')
    check(all(z[-1]==0 for z in p+v),'Motion must be planar')
    time=Q(0);rounds=[];events=[]
    paths={b['name']:[] for b in bodies}
    starts=[Q(0),Q(0)]
    lastp=[x.copy() for x in p]
    while time<horizon:
        k=len(rounds)
        check(k<128,'Contact budget exceeded')
        states=[dict(position=u,velocity=w) for u,w in zip(p,v)]
        candidate=[]
        for i in range(2):
            for a,(lo,hi) in enumerate(bounds):
                x=p[i][a];w=v[i][a]
                check(lo+r[i]<=x<=hi-r[i],'Disc outside the rail')
                if w!=0:
                    dt=((hi-r[i] if w>0 else lo+r[i])-x)/w
                    check(dt>0,'Contact at current instant needs preprocessing')
                    if dt<=horizon-time:candidate.append((dt,'rail',i,a))
        gap=sum((a-b)**2 for a,b in zip(*p))-(r[0]+r[1])**2
        dot=sum((a-b)*(c-d) for (a,b),(c,d) in zip(zip(*p),zip(*v)))
        check(gap>0 or gap==0 and dot>=0,'Initial overlap or new collision at an ambiguous origin')
        inquiry=dict(a=states[0],b=states[1],radius_a=r[0],radius_b=r[1])
        g=[0,0,0]
        if gap>0:
            f=rec.call(f'horizon_{k}',op='balls',**inquiry,field_a=g,field_b=g,duration=horizon-time,depth=0)
            if f['first'] is not None:
                t=Q(f['first']['offset'])-roots(Q(f['first']['radicand']))
                check(0<t<=horizon-time,'Invalid first contact')
                candidate.append((t,'pair',0,0))
            else: check(f['verdict']['status']=='clear','Unresolved first contact')
        dt,kind,i,axis=min(candidate,default=(horizon-time,'end',0,0))
        check(sum(c[0]==dt for c in candidate)<=1,'Simultaneous contacts require a different model')
        q=[rec.step(f'table_{k}_{a}',p[a],v[a],g,dt)[0] for a in range(2)]
        w=[z.copy() for z in v]
        at=time+dt
        if kind=='pair':
            b=rec.call(f'pair_{k}',op='bounce',**inquiry,time=dt,field=g,mass_a=m[0],mass_b=m[1],restitution=e)
            w=[Qs(b['out_a']),Qs(b['out_b'])]
            events.append(dict(at=at,kind=kind,energy_before=b['energy_before'],energy_after=b['energy_after']))
        if kind=='rail':
            w[i][axis]=-ew*w[i][axis]
            events.append(dict(at=at,kind=kind,body=bodies[i]['name'],axis='xy'[axis],
                               speed_in=v[i][axis],speed_out=w[i][axis]))
        rounds.append(dict(at=time,dt=dt,x=p,v=v,end=q,out=w,event=kind,index=i,axis=axis))
        for a in range(2):
            if kind=='pair' or kind=='rail' and i==a or at==horizon:
                paths[bodies[a]['name']].append(dict(start=starts[a],end=at,x=lastp[a],velocity=v[a]))
                starts[a]=at;lastp[a]=q[a].copy()
        p,v,time=q,w,at
    return dict(paths=paths,rounds=rounds,events=events)

def analyze_track(raw,ref,rec,label):
    # Compare each cubic with the physical extension of its corresponding
    # segment. Bound clock mismatch at impacts with the velocity jump.
    check(len(raw)==len(ref) and len(raw)>0,'Different impact count')
    check(Q(raw[0][0])==ref[0]['start'] and Q(raw[-1][1])==ref[-1]['end'],'Track duration mismatch')
    for a,b in pairwise(raw):
        check(a[1]==b[0] and a[-1]==b[2],'Gapped animation')
    rows=[];maxpos=Q(0);maxvel=Q(0);maxdt=Q(0)
    for i,(segment,law) in enumerate(zip(raw,ref)):
        t0,t1=map(Q,segment[:2]);dt=t1-t0
        p=[Qs(a) for a in segment[2:]]
        check(len(p)==4 and dt>0 and all(len(z)==2 for z in p),'Malformed cubic')
        x0=law['start'];x1=law['end']
        skew=max(abs(x0-t0),abs(x1-t1))
        check((i==0 or t0>=ref[i-1]['start']) and (i+1==len(ref) or t1<=ref[i+1]['end']),'More than one adjacent contact displaced')
        maxdt=max(maxdt,skew)
        for j in range(2):
            v=law['velocity'][j]
            r=law['x'][j]+(t0-x0)*v
            ctrl=[[dt*k/3,x[j]] for k,x in enumerate(p)]
            c=rec.curve(f'{label}_{i}_{j}',r,v,0,dt,ctrl)
            # A shifted event changes the exact position by at most the
            # time shift times the jump in slope across the two segments.
            left=(max(Q(0),x0-t0)*abs(v-ref[i-1]['velocity'][j]) if i else Q(0))
            right=(max(Q(0),t1-x1)*abs(v-ref[i+1]['velocity'][j]) if i+1<len(ref) else Q(0))
            bound=Q(c['bound'])+max(left,right)
            # All three derivative control values bound the entire phase.
            dbound=max(abs(3*(b[j]-a[j])/dt-v) for a,b in pairwise(p))
            rows.append(dict(i=i,axis=j,position_bound=bound,speed_bound_same_phase=dbound,
                              event_error=skew,local_bound=c['bound'],clock_allowance=max(left,right),
                              verdict=c['status']))
            maxpos=max(bound,maxpos);maxvel=max(dbound,maxvel)
    ok=maxpos<=TOL and maxvel<=SPEED and maxdt<=CLOCK
    return dict(keep=ok,position_bound_m=maxpos,velocity_bound_same_phase_mps=maxvel,
                event_bound_s=maxdt,analysis=rows)
def analyze_bank(rec):
    bank=read(T/'bank/animation.json')
    base=table_plan(read(T/'bank/physics.json'),rec)
    check(set(bank.keys())=={'title','lighting','red','ivory'},'Unexpected take data')
    ref=base['paths']
    checks={name:analyze_track(bank[name],ref[name],rec,name) for name in ref}
    check(all(c['keep'] for c in checks.values()),'A table path requires a new edit')
    return dict(schedule=base,results=checks,decision='keep original')

def detect():
    require_frozen()
    D.mkdir(exist_ok=True)
    rec=Recorder()
    plan=drop_plan(read(T/'drop/physics.json'),rec)
    before=read(D/'before.json')
    findings,patch=assess_drop(plan,before,rec,'before')
    bank=analyze_bank(rec)
    save(D/'repair.json',dict(source=sha(D/'before.json'),plan=plan,findings=findings,patch=patch))
    save(D/'bank.json',bank)
    print('Poses',len(before['keys']),'intervals that need correction',len(patch))
    for i in findings:
        w=i['witness']
        print(i['span'],i['status'],'no witness' if not w else (float(Q(w['at'])),float(Q(w['error_m']))))
    for n,c in bank['results'].items():
        print(n,c['keep'],'position bound',float(c['position_bound_m']),'clock',float(c['event_bound_s']),
              'phase speed',float(c['velocity_bound_same_phase_mps']))
    return rec

if __name__=='__main__':detect()
