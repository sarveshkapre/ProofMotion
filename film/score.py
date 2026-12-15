"""Two radii. A deterministic, original electroacoustic score for The Broken Circle.
Modal keys, a bowed ensemble, air and five tuned stop signals. No samples or speech.
"""
import sys, math, json, wave
from pathlib import Path
from fractions import Fraction
import numpy as np
root=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(root),str(root/'film')]
import pm
from stage import CFG,D,COUNT,FPS,TA,TB,AUDIO_LATE
S=48000
DURATION=COUNT//FPS
N=DURATION*S
rng=np.random.default_rng(535320)
TWOPI=2*math.pi
FULL=np.zeros((N,2),dtype=np.float64)
HITS=np.zeros_like(FULL)
timeline=[];markers={}

def nearest(s):
    return pm.run(dict(op='grid',event_s=str(s),rate=S))['nearest']

ea=Fraction(CFG['early']); eb=Fraction(CFG['late'])
A=nearest(ea);B=nearest(eb);slowB=32*S+nearest(900*eb/ea)
assert (A,B,slowB)==(30650,32192,3048429)
assert abs(slowB/S-AUDIO_LATE)<.5/S

def time(d):return np.arange(int(round(S*d)),dtype=np.float64)/S
def smooth(t):
    x=np.clip(t,0,1)
    return x*x*(3.-2.*x)
def hz(m):return 440.*2**((m-69)/12)
def pan(v):return math.sqrt((1-v)*.5),math.sqrt((1+v)*.5)
def add_at(buf,i,x,p=0):
    length=min(N-i,len(x))
    if length<=0:return
    a,b=pan(p)
    buf[i:i+length,0]+=x[:length]*a
    buf[i:i+length,1]+=x[:length]*b
def play(s,x,p=0):add_at(FULL,round(S*s),x,p)
def noise(t,low,high):
    count=len(t)
    size=1<<(count-1).bit_length()
    f=np.fft.rfftfreq(size,1/S)
    shape=np.exp(-(f/high)**2)*(1.-np.exp(-(f/low)**2))
    x=np.fft.irfft(np.fft.rfft(rng.standard_normal(size))*shape,n=size)[:count]
    return x/max(1.e-8,x.std())

def felt(s,note,level,p=0,tau=1,metal=.0):
    f=hz(note)
    d=min(5.,3.9*tau)
    t=time(d)
    sig=np.zeros_like(t)
    for k,l,h in [(1,1,1),(2,.38,.69),(3,.21,.46),(4,.075,.46),(5,.033,.21),(6.1,.023,.15),(2.761,metal*.18,.42),(5.42,metal*.09,.28)]:
        if not l:continue
        w=TWOPI*f*k*math.sqrt(1.+.00012*k*k)
        a=t*w+.011*np.exp(-t*4.)+(.05 if k!=1 else 0.)
        x=np.sin(a)+.35*np.sin(a*1.0017)+.31*np.sin(a*.9984)
        sig+=x*l*np.exp(-t/(h*tau))*.64
    touch=noise(t,680,3400)*np.exp(-t*83)*.09
    env=smooth(t/.005)*smooth((d-t)/.19)
    play(s,(sig+touch)*level*env,p)

def bowed(s,d,notes,level,attack=1.9,swell=.21):
    t=time(d)
    onset=max(.18,min(attack,d*.45))
    env=smooth(t/onset)*smooth((d-t)/min(2.25,d*.44))
    for i,note in enumerate(notes):
        f=hz(note)
        bright=i!=0
        # Each pair breathes independently. The first voice is a centered cello.
        for j in [-1,1]:
            drift=1.+j*(.00065 if i==0 else .0019)
            phi=TWOPI*f*t*drift+.031*np.sin(TWOPI*(4.7+rng.uniform(-.43,.43))*t+rng.random()*6.)
            phi+=rng.random()*TWOPI+.14*np.sin(TWOPI*.23*t)
            sig=np.sin(phi)+.47*np.sin(2*phi+.08)+.178*np.sin(3*phi+.3)
            sig+=(.031 if bright else .072)*np.sin(4*phi+.21)
            mod=1-swell+swell*np.sin(TWOPI*(.12+rng.uniform(0,.17))*t+rng.random()*TWOPI)
            play(s,sig*env*level*mod*(.33 if bright else .61),j*.68 if bright else j*.07)

def bloom(s,level,f=55):
    t=time(2.2)
    b=np.sin(TWOPI*(f*t+2.12*(1-np.exp(-t*22))))*np.exp(-t*2.9)
    play(s,level*np.tanh(1.35*b)*smooth(t/.006)*smooth((t[-1]-t)/.3))

def air(s,d,level,high=850,attack=.58):
    t=time(d)
    for p in [-.73,.73]:
        env=smooth(t/(d*attack))*smooth((d-t)/(d*(1-attack)))
        play(s,noise(t,high*.21,high)*env*level,p)

def mechanism(s,level,p=0):
    for offset,f,a,tau in [(0,1820,1.,.016),(.011,827,.67,.021),(.047,367,.82,.043)]:
        t=time(.31)
        b=np.sin(TWOPI*f*t)*np.exp(-t/tau)+.31*np.sin(TWOPI*f*2.71*t)*np.exp(-t*117)
        tap=noise(t,1650,10500)*np.exp(-t*224)*.92
        play(s+offset,(b+tap)*level*a*smooth(t/.00047)*smooth((t[-1]-t)/.046),p)

def rise(s,d,notes,gain):
    t=time(d)
    for j,m in enumerate(notes):
        f=hz(m)
        phase=TWOPI*(f*t+.18*t*t/d)
        p=(j-(len(notes)-1)/2)*.25
        play(s,gain*np.sin(phase)*smooth(t/(d-.41))*smooth((d-t)/.54),p)

# The five-toned arrival instrument. Spatial order matches the camera's finish view.
def accent(index,kind,gain,tag):
    assert kind in ('four','fifth')
    fifth=kind=='fifth'
    notes=[86] if fifth else [62,69,74,78]
    stereo=[-.66] if fifth else [-.31,0,.31,.63]
    t=time(5.8)
    for pitch,pos in zip(notes,stereo):
        f=hz(pitch)
        sig=np.zeros_like(t)
        for ratio,amp,tau in [(1,1,1.49),(2.002,.31,1.33),(2.753,.24,.65),(4.03,.12,.53),(5.42,.076,.34),(6.81,.051,.23)]:
            phase=TWOPI*f*ratio*t
            sig+=amp*np.exp(-t/tau)*(.83*np.sin(phase)+.17*np.sin(phase*1.0018))
        env=smooth(t/.0017)*smooth((t[-1]-t)/.32)
        add_at(HITS,index,sig*gain*(.85 if fifth else .44)*env,pos)
    # A very short, tuned metal transient permits independent decoded timing measurements.
    g=time(.025)
    f=5429 if fifth else 3611
    phase=TWOPI*(g*f+2.6*(1.-np.exp(-g*430)))
    sig=.54*np.sin(phase)+.41*np.sin(phase*1.36)+.47*noise(g,3200,10500)
    attack=(sig*np.exp(-g*178)*smooth(g/.00025)*smooth((g[-1]-g)/.003))
    add_at(HITS,index,attack*gain*1.42,-.72 if fifth else .42)
    markers[tag]=attack
    timeline.append({'cue':tag,'voices':notes,'sample':index,'time_s':index/S})

def chord(index,gain,tag):
    accent(index,'four',gain,tag+'_A')
    accent(index,'fifth',gain*.92,tag+'_B')

print("Composing",flush=True)
# 1. Five quiet notes. The moving timebase first sounds as a single chord.
air(0,9.4,.004,410,.5)
bowed(.04,6.1,[38,45,57,64],.086)
bowed(3.6,6.3,[34,41,50,57,64],.078)
for s,m,p in [(.84,74,-.32),(2.02,69,.31),(3.20,62,-.18),(4.38,64,.22),(5.56,65,-.29)]:
    felt(s,m,.132,p,1.23,.67)
air(3.18,1.82,.013,970)
for i in range(3):mechanism(6.5+i*.5,.022+.014*i,.28-i*.28)
mechanism(8,.184);bloom(8,.19,73.42)
bowed(7.92,5.21,[38,45,50,57,65],.093)
for i,m in enumerate([50,57,62,64,65,69,74,76]):
    felt(8.05+i*.536,m,.066+.026*(i%2==0),(-1)**i*.38,.72,.43)
rise(10.1,2.78,[50,57,62,69],.059)
air(10.20,2.74,.027,1060,.84)
chord(13*S,.199,'control');bloom(13,.16,73.42)
bowed(12.94,4.4,[38,45,54,62],.076,1.22)

# 2. Move the pin. The figure detunes and acquires an uneven 3 + 2 accent.
mechanism(16.03,.11,-.33)
felt(16.35,69,.071,.25,1.37,.19)
air(17.75,1.28,.017,2350,.91)
mechanism(19,.20,-.57);bloom(19,.14,55)
felt(19.02,75,.084,-.56,1.9,.96)
bowed(18.28,6.6,[35,42,50,57,63],.072,1.76)
bowed(22.32,6.6,[33,45,52,58,64],.087)
for i,(s,m) in enumerate([(20.7,69),(22.08,63),(23.46,62),(24.84,58),(26.22,57)]):
    felt(s,m,.121,.27*(-1)**i,1.35,.51)
air(22.49,1.7,.013,1420)
for i in range(3):mechanism(26.5+i*.5,.022+.017*i,.24-.24*i)

# A descending bass line in ten three-second cells. A two-note answer rises.
mechanism(28,.21);bloom(28,.232,73.42)
harmonies=[
 (38,45,50,57,64,65),(36,43,52,55,60,64),(34,41,50,53,57,62),(33,40,49,57,62,64),
 (31,43,50,53,58,62),(34,41,50,57,62,65),(36,43,52,55,62,67),
 (38,45,50,57,64,69),(34,41,50,57,65,69),(33,45,52,57,62,64)]
for j,ch in enumerate(harmonies):
    base=28+3*j
    dur=min(5.81,58.13-base+.66)
    bowed(base-.68,dur,ch,.080+.0025*j,1.91)
    for i,k in enumerate((2,4,3,5,4)):
        level=(.063,.052,.045,.067,.043)[i]*(1-.4*(j==9))
        place=base+i*.6+.04
        if place<56.2:felt(place,ch[k]+(12 if j==8 and i>=3 else 0),level,(-1)**i*.33,.83,.46)
    if j in (0,2,4,6,8):bloom(base,.104+(.061 if j==4 else 0),hz(ch[0]))
for s,m in [(31,65),(32.5,64),(34,62),(35.5,69),(37,70),(38.5,74),(40,77),(41.5,81),
            (43,79),(44.5,86),(46,81),(47.5,77),(49,76),(50.5,74),(52,77),(53.5,81),(55,83)]:
    felt(s,m,.084 if s<54 else .061,.23*math.sin(s*1.5),1.53,.41)
for s in (32.4,36.5,39.65,43.85,49.95,55.4):
    air(s-1.15,1.91,.015 if s!=43.85 else .024,1050 if s<40 else 2100,.61)
air(52.73,5.16,.024,1670,.87)
rise(53.25,4.6,[50,57,62,64,69],.044)

# 3. The short guide misses its chord. The missing pitch lands on its own.
accent(58*S,'four',.215,'interrupted_A')
bloom(58,.25,73.42)
air(58.16,3.52,.004,690,.32)
bowed(58.03,4.66,[38,45,52,57],.047,1.7)
felt(60.27,69,.037,.54,1.03,.31)
air(61.31,2.14,.014,860,.81)
accent(slowB,'fifth',.243,'interrupted_B')
bloom(slowB/S,.096,73.42)
bowed(63.47,4.6,[38,45,54,57,64],.067,1.1)
felt(65.75,78,.061,.33,1.1,.44)
# Real time. Time between the two acoustic attack markers is 1542 samples.
mechanism(70,.11)
accent(70*S+A,'four',.222,'real_A')
accent(70*S+B,'fifth',.222,'real_B')

# 4. Same line. The missing distance. D minor resolves to D major.
air(73.25,2.54,.014,560)
mechanism(74,.081,-.38)
bowed(73.64,6.01,[34,41,50,53,60],.076)
bowed(77.28,6.51,[36,43,52,55,62],.082,1.66)
for i,(s,m) in enumerate([(74.38,74),(75.62,69),(76.86,65),(78.10,64),(79.34,62)]):
    felt(s,m,.115,(-1)**i*.27,1.38,.54)
air(79.05,.98,.018,2100,.90)
mechanism(80,.187,-.58);bloom(80,.141,65.4)
felt(80,74,.107,-.34,1.5,.72)
felt(80.71,76,.076,.13,1.2,.75)
felt(81.38,78,.103,.42,1.42,.68)
bowed(80.48,5.,[33,45,52,57,64],.085)
for i in range(3):mechanism(82.50+i*.50,.025+.013*i,.29-i*.29)
mechanism(84,.181);bloom(84,.221,73.42)
bowed(83.35,6.93,[38,45,50,54,62,69],.088)
for i,m in enumerate((50,57,62,66,69,74,76,78,81,86)):
    felt(84.05+.55*i,m,.088*(1-.45*(i>7)),.37*(-1)**i,1.,.46)
air(87,2.95,.028,1200,.80)
rise(86.64,3.20,[50,57,62,66,69],.057)
chord(90*S,.215,'restored');bloom(90,.248,73.42)
bowed(89.81,6.1,[38,45,54,62,64],.093,1.49)
for s,m in [(92.14,74),(93.01,69),(93.84,62)]:
    felt(s,m,.099,-.27,1.84,.72)

# Leave space before impacts. Early reflections are sparse, so the two real-time
# attacks stay separately identifiable after downmixing and AAC encoding.
for t in (13.,58.,90.):
    a=round((t-.60)*S);b=round(t*S)
    f=np.arange(a,b)/S
    FULL[a:b]*=(.072+.928*smooth((t-.070-f)/.44))[:,None]
FULL+=HITS
np.savez(D/'attacks.npz',**markers)
(D/'cues.json').write_text(json.dumps(timeline,indent=2)+'\n')
print('Mixing',flush=True)
DRY=FULL.copy()
# Mid-side concert chamber generated deterministically. Long block FFT to avoid wrap.
for ch in (0,1):
    t=time(3.12)
    ir=noise(t,140,4100)*np.exp(-2.72*t)*smooth(t/.038)*smooth((t[-1]-t)/.46)
    ir*=.24/np.linalg.norm(ir)
    for s,a in [(.0174,.068),(.043,.079),(.069,.052),(.108,.039),(.157,.025)]:
        ir[round((s+.005*ch)*S)]+=a
    sig=.79*DRY[:,ch]+.21*DRY[:,1-ch]
    size=1<<(len(sig)+len(ir)-2).bit_length()
    wet=np.fft.irfft(np.fft.rfft(sig,n=size)*np.fft.rfft(ir,n=size),n=size)
    FULL[:,ch]+=wet[:N]
FULL*=smooth((DURATION-np.arange(N)/S)/1.62)[:,None]
FULL=np.tanh(FULL*1.88)
FULL*=.865/np.abs(FULL).max()
print('RMS dBFS',20*np.log10(np.sqrt(np.mean(FULL**2))),'peak',np.abs(FULL).max(),flush=True)
with wave.open(str(D/'score.wav'),'wb') as out:
    out.setparams((2,2,S,0,'NONE','NONE'))
    out.writeframes(np.rint(FULL*32767).astype('<i2').tobytes())
