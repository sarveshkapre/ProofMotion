"""The edit decision list. One simulation clock per shot, shared across both panes.
All displayed drop positions index the saved Blender tape exactly, even in slow motion.
"""
from fractions import Fraction as Q
from pathlib import Path
from decimal import Decimal
import hashlib, struct, json, math

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'build'
def read(name):
    return json.loads((ROOT/name).read_text(),parse_float=Decimal)
def check(b,why):
    if not b: raise ValueError(why)
def sha(name):return hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
FPS=60
HZ=2400
# name, first frame, past last, release frame, first tick, last tick, slowdown
STORY=[
 ('first',     0, 204,  24,   0,6216,1),
 ('fall',    204, 552, 216,   0, 768,5),
 ('resume',  552, 660, 552, 768,1536,5),
 ('contact', 660,1032, 660,1200,1536,20),
 ('curves', 1032,1812,1032,   0,6216,5),
 ('measure',1812,2010,1824,   0,6216,1),
 ('blind',  2010,2592,2100,   0,4800,4),
 ('answer', 2592,2820,2604,   0,4800,1),
]
LOOP=[('loop',2820,3597,2820,0,6216,5)]
CUTS=STORY+LOOP
MAIN=STORY[-1][2]
END=LOOP[-1][2]
def ease(x):
    x=min(1,max(0,x))
    return x*x*(3-2*x)
def ramp(f,l,h):return ease((f-l)/(h-l))
def window(f,l,h,n=12):return ramp(f,l,l+n)*(1-ramp(f,h-n,h))
def cue(t,at,length=.16):
    if t<at:return 0
    return math.exp(-(t-at)/length)
def clock(f):
    name,lo,end,start,first,last,slow=next(c for c in CUTS if c[1]<=f<c[2])
    tick=first+((f-start)*(HZ//(FPS*slow)))
    clamped=min(last,max(first,tick))
    return name,clamped,slow, tick<first or tick>=last
def appearance(f):
    for at,length in [(204,9),(660,6),(1032,8),(1812,5),(2010,12),(2592,6)]:
        if abs(f-at)<length:return .05+.95*ease(abs(f-at)/length)
    if 2793<=f<2820:return 1-ramp(f,2793,2820)
    return 1.
def camera(name,f):
    if name in ['blind','answer']:return 205,493
    if name=='contact':
        move=ramp(f,660,828)
        return 543+92*move,808-7*move
    return 300,857
def sample(raw,path,t):
    """Local cubic is evaluated in rationals. The second view uses only the solver."""
    def make(k):
        a,b,*control=next(x for x in raw[k] if Q(x[0])<=t<=Q(x[1]))
        u=(t-Q(a))/(Q(b)-Q(a))
        p=[tuple(Q(x) for x in pt) for pt in control]
        while len(p)>1:
            p=[tuple(a+(b-a)*u for a,b in zip(l,r,strict=True)) for l,r in zip(p,p[1:])]
        return p[0]
    def model(k):
        seg=next(s for s in path[k] if Q(s['start'])<=t<=Q(s['end']))
        return [Q(p)+(t-Q(seg['start']))*Q(v) for p,v in zip(seg['x'][:2],seg['velocity'][:2],strict=True)]
    source=[*make('red'),*make('ivory')]
    target=[*model('red'),*model('ivory')]
    gap=max(abs(l-r) for l,r in zip(source,target,strict=True))
    check(gap<=Q(1,10**6),'A puck drifted beyond tolerance')
    return source,target,gap
def events():
    result=[]
    impacts=[Q(s['at'])+Q(s['dt']) for s in read('build/repair.json')['plan'] if s['hit']]
    contacts=read('build/bank.json')['schedule']['events']
    for name,lo,end,start,a,b,slow in CUTS:
        def log(when,what,correction=0):
            frame=start+(when-Q(a,HZ))*slow*FPS
            if lo<=frame<end and a<=when*HZ<=b:
                result.append(dict(sequence=name,kind=what,seconds=str(when),onset=str(frame/FPS)))
        if name in ['blind','answer']:
            for hit in contacts:
                log(Q(hit['at']),hit.get('body','pair')+hit.get('axis',''))
        else:
            for i,t in enumerate(impacts):log(t,'plate'+str(i))
    return result
def captures():
    data=read('build/drop-capture.json')
    check(sha('build/drop.f32')==data['track_sha256'] and data['cadence']==HZ,'Changed capture')
    tape=list(struct.iter_unpack('<ff',(OUT/'drop.f32').read_bytes()))
    check(len(tape)==6217 and b''.join(struct.pack('<f',a) for a,b in tape)==(OUT/'before.f32').read_bytes(),'Original changed')
    check(len(read('build/repair.json')['patch'])==6,'Expected six corrected spans')
    check(read('build/before.json')['keys']==read('build/after.json')['keys'],'Poses changed')
    return tape
def facts(tape):
    plan=read('build/repair.json')['plan']
    err=[[],[]]
    for i,pair in enumerate(tape):
        t=Q(i,HZ)
        s=next(s for s in plan if Q(s['at'])<=t<=Q(s['at'])+Q(s['dt']))
        dt=t-Q(s['at'])
        truth=Q(s['x'])+dt*Q(s['v'])+dt*dt*Q(s['a'])/2
        for k,z in enumerate(pair):err[k].append(abs(Q(z)-truth))
    values={}
    for k,tag in enumerate(['before','after']):
        j=err[k].index(max(err[k]))
        values[tag+'_peak_m']=str(err[k][j])
        values[tag+'_tick']=j
        p0,p1,p2,p3=[[Q(x) for x in p] for p in read('build/'+tag+'.json')['spans'][0]['controls']]
        values[tag+'_incoming_m_per_s']=str(abs((p3[1]-p2[1])/(p3[0]-p2[0])))
    values['gap_m']=str(Q(tape[768][1])-Q(tape[768][0]))
    values['incoming_exact_m_per_s']=str(abs(Q(plan[0]['arrival'])))
    values['key_ticks']=[int(Q(s['at'])*HZ) for s in plan]+[len(tape)-1]
    values['count']=len(tape)
    check(max(err[1])<Q(1,10**6) and max(err[0])>Q(1,2),'Unexpected peak error')
    check(abs(Q(values['after_incoming_m_per_s'])-Q(values['incoming_exact_m_per_s']))<Q(1,10**5),'Bad slope')
    return values
def dump(name,x):
    (OUT/name).write_text(json.dumps(x,indent=2,allow_nan=False,ensure_ascii=False)+'\n')
if __name__=='__main__':print(facts(captures()),events())
