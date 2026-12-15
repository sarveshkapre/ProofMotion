"""Shot design. The only source of slider positions is the native Lean tape."""
from fractions import Fraction
from pathlib import Path
from functools import lru_cache
import json,math

ROOT=Path(__file__).resolve().parents[1]
D=ROOT/'build'
DOC=json.loads((D/'motion.json').read_text())
CFG=DOC['setup']
FPS=CFG['fps']
COUNT=CFG['count']
B=.061
BORE=.011
AXLE=.009
CAP=.060
LAG=math.sqrt(float(Fraction(CFG['late'])))-math.sqrt(float(Fraction(CFG['early'])))
TA=math.sqrt(float(Fraction(CFG['early'])))
TB=TA+LAG
AUDIO_LATE=62+LAG*30/TA
def clamp(t):return min(1.,max(0.,t))
def smooth(t):
    x=clamp(t);return x*x*(3-2*x)
def ramp(t,a,b):return smooth((t-a)/(b-a))
def pulse(t,x,w=.34):
    return 0. if t<x else math.exp(-((t-x)/w)**2)
def mix(x,y,u):return x+(y-x)*u
def add(a,b,f=1.):return tuple(x+f*y for x,y in zip(a,b))
def lerp(a,b,f):return tuple(mix(x,y,f) for x,y in zip(a,b))
def coord(p):return tuple(float(Fraction(x)) for x in p)
START={name:[coord(v[0]) for v in CFG[name][1]] for name in ('control','changed','restored')}
FIRST=START['control'][0]
EDIT=START['changed'][0]
FIX=START['restored'][0]
def orbit(az,el):
    a,e=map(math.radians,(az,el))
    ca,sa,ce,se=math.cos(a),math.sin(a),math.cos(e),math.sin(e)
    return (ca,sa,0),(-se*sa,se*ca,ce),(ce*sa,-ce*ca,se)

def frame(f):
    j,i,s,beads,gauges=DOC['records'][f]
    name=CFG['clips'][j]['take']
    pos=[coord(p) for p in beads]
    radii=[float(Fraction(p[2])) for p in gauges]
    return name,pos,radii,math.sqrt(float(Fraction(s)))

@lru_cache(maxsize=COUNT)
def shot(f):
    name,P,(r1,r2),dt=frame(f)
    t=f/FPS
    # All offsets are fractions of frame width. Positive moves the subject right/up.
    gold=cyan=0.; diagram=0.; flashA=flashB=0.; dx=dr=diff=0.
    off=rise=0.;blur=0.
    if t<4.25:
        u=t/4.25
        focus=P[0]; w=.259+.104*u; az=49-28*u; el=13-19*u; off=.211; rise=-.015
        blur=14
    elif t<10.8:
        u=ramp(t,4.25,10.8)
        focus=(0,0,1-.095*ramp(t,8,10.8)); w=4.94-.27*u
        az=el=0;off=.171-.048*ramp(t,8.9,10.8)
        gold=ramp(t,4.28,5.52)
    elif t<16:
        u=(t-10.8)/5.2
        v=ramp(t,10.8,13.38)
        focus=(0,0,.62-.572*v); w=3.06-.94*v+.15*u
        az=45+33*u; el=26-14*u; rise=-.039-.026*v
        blur=.29;flashA=flashB=pulse(t,13)
    elif t<23.5:
        u=ramp(t,16,18.87)
        focus=lerp(FIRST,EDIT,.5); w=.482-.047*u+.012*ramp(t,20.6,23.5)
        az=el=0;off=-.177;rise=-.019;blur=0
        dx=ramp(t,16.9,18.4)*(1-ramp(t,22.72,23.5))
        gold=.29*(1-ramp(t,22.69,23.5))
    elif t<32.4:
        u=ramp(t,23.5,32.4)
        focus=(0,0,1.-.054*u);w=4.93-.64*u;az=34-46*u;el=14-11*u
        off=.178*(1-ramp(t,27,30.5));blur=.32
    elif t<36.5:
        u=(t-32.4)/4.1
        focus=P[0]; w=.56+.28*u; az=40-33*u;el=16-19*u;off=-.205
        rise=.003;blur=13
    elif t<61.7:
        v=ramp(t,36.5,39.5)
        az=36*(1-v);el=12*(1-v)
        off=.168-.168*ramp(t,45.9,48.2)+.17*ramp(t,48.55,50.7)-.17*ramp(t,54.65,56.75)
        u=ramp(t,38,45)
        r=r2
        focus=(0,0,r+.045*(1-u))
        w=max(.52,4.52*r+.22)+.64*(1-v)
        # Keep the scale and the entire frame fixed for the radius comparison.
        lock=ramp(t,49.05,50.4)*(1-ramp(t,55.27,57.92))
        off+=.172*ramp(t,58.02,58.72)
        w=mix(w,2.76,lock)
        focus=lerp(focus,(0.,0.,.54),lock)
        gold=ramp(t,39.52,40.85)
        cyan=ramp(t,43.81,45.5)
        diagram=ramp(t,49.9,51.95)
        diff=ramp(t,51.18,52.05)*(1-ramp(t,54.7,55.67))
        flashA=pulse(t,58,.26)
    elif t<64.33:
        u=(t-61.7)/2.63
        focus=(0,-.381,.023)
        az=40+8*u;el=15-7*u
        w=.685+.085*u
        rise=-.045
        blur=.66
        flashB=pulse(t,AUDIO_LATE,.27)
    elif t<68:
        u=(t-58.55)/9.45
        v=ramp(t,62,67.4)
        focus=(0.,-.037,.027)
        w=2.115-.31*ramp(t,58.55,63.55)+.64*v
        az=62+27*u;el=11+7*u
        rise=-.064;blur=.34
        flashB=pulse(t,AUDIO_LATE,.27)
    elif t<74:
        u=(t-68)/6
        focus=(0,0,1-.16*ramp(t,70.4,73.8));w=5.17-.42*u;az=37+10*u;el=20-5*u
        off=.153;rise=.002;blur=.27
        flashA=pulse(t,70+TA,.16); flashB=pulse(t,70+TB,.16)
    elif t<77.6:
        u=(t-74)/3.6
        focus=P[0];w=.75+.3*u;az=-32+22*u;el=19-12*u
        off=.211;blur=10
    elif t<84:
        focus=lerp(EDIT,FIX,.5)
        w=.54-.025*ramp(t,77.6,79.98)+.08*ramp(t,82,84)
        az=el=0;off=-.172;rise=-.019
        dr=ramp(t,77.68,79.17)*(1-ramp(t,83.31,84))
        gold=.56*ramp(t,80,81.55)
    elif t<88.4:
        u=ramp(t,84,88.4)
        focus=(0,0,1-.257*u); w=4.97-.87*u;az=el=0
        off=.163*(1-ramp(t,86.7,88.4));gold=1
    elif t<92:
        u=(t-88.4)/3.6
        v=ramp(t,88.4,90.1)
        focus=(0,0,.37-.295*v);w=2.87-.85*v+.31*u;az=58+28*u;el=20-9*u
        rise=-.032-.018*v;blur=.26
        flashA=flashB=pulse(t,90,.39)
    else:
        u=(t-92)/4
        focus=P[0]; w=.336+.063*u;az=-43-22*u;el=-9+20*u;off=.262;rise=.005;blur=16.
    right,up,back=orbit(az,el)
    focus=add(add(focus,right,-w*off),up,-w*rise)
    eye=add(focus,back,8.)
    kind={'control':0,'changed':1,'restored':2}[name]
    assert w>0 and ((gold==cyan==0) or az==el==0)
    return dict(name=name,positions=P,eye=eye,focus=focus,width=w,blur=blur,gold=gold,cyan=cyan,
                r1=r1,r2=r2,dt=dt,kind=kind,diagram=diagram,flashA=flashA,flashB=flashB,
                dx=dx,dr=dr,diff=diff,starts=START[name])

if __name__=='__main__':
    for f in range(COUNT):shot(f)
    print(COUNT,'frames. Late accent at',AUDIO_LATE,'real-time lag',LAG)
