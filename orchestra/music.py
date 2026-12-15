"""Original stereo score. One clock for contact, chime and reference pulse."""
import json, math, wave
from pathlib import Path
import numpy as np
from score import *

RATE=48000
N=RATE//FPS
OUT=Path('build')
T=np.arange(RATE*12)/RATE
mix=np.zeros((LENGTH*N,2))
hall=mix.copy()
rng=np.random.default_rng(702416)
keys=json.loads((OUT/'tape.json').read_text())
pi=np.pi
twopi=2*pi
def hz(midi):
    return 440*2**((midi-69)/12)

def place(frame,track,level,pan=0,wet=.29):
    j=int(frame*N)
    dur=min(len(track),len(mix)-j)
    st=np.column_stack((track[:dur]*math.sqrt(1-pan),track[:dur]*math.sqrt(1+pan)))*level
    mix[j:j+dur]+=st
    hall[j:j+dur]+=st*wet

def bell(pitch,i):
    t=T[:RATE*4]
    f=hz(pitch)
    y=np.zeros_like(t)
    for factor,weight,tau in [(1,1,1.31),(1.0027,.24,.82),(2.001,.33,.64),(2.69,.12,.36),
             (3.998,.08,.34),(4.18,.1,.20),(5.43,.06,.073),(8.32,.046,.05)]:
        y+=weight*np.exp(-t/tau)*np.sin(twopi*f*factor*t+.062*i)
    y+=.24*np.sin(twopi*t*f*.5)*np.exp(-t/.83)
    y+=.32*np.sin(twopi*t*(240+75*np.exp(-t/.01)))*np.exp(-t/.033)
    y+=.073*rng.normal(size=len(t))*np.exp(-t/.008)
    return y*(1-np.exp(-t/.0008))*np.clip((4-t)*4,0,1)

def pad(frame,duration,notes,level):
    t=T[:duration*N]
    env=np.sin(pi*t/(duration/FPS))**1.28
    for i,n in enumerate(notes):
        f=hz(n)
        y=np.zeros_like(t)
        for j in range(3):
            w=(1+(j-1)*.003)*twopi*f*t+.14*np.sin(twopi*t*(.24+i*.1)+j)
            y+=np.sin(w)+.19*np.sin(2*w)+.07*np.sin(3*w)
        place(frame,y*env,level/(3+i*.95),(.4 if i%2 else -.4),.55)

def pluck(frame,note,level,pan=0):
    t=T[:RATE*2]
    f=hz(note)
    u=twopi*f*t
    base=np.sin(u)+.35*np.sin(u*2.001)+.13*np.sin(3*u+.42)
    place(frame,base*(1-np.exp(-t/.009))*np.exp(-t/.38),level,pan,.48)

def clock(frame,level,pitch=1600):
    t=T[:RATE//8]
    sound=np.sin(twopi*t*pitch)*np.exp(-t/.011)+.45*rng.normal(size=len(t))*np.exp(-t/.003)
    place(frame,sound*(1-np.exp(-t/.0004)),level,0,.16)

def swell(frame,secs,level):
    t=T[:int(RATE*secs)]
    n=rng.normal(size=len(t))
    wind=np.convolve(n,np.hanning(200)/38,'same')-.7*np.convolve(n,np.hanning(320)/75,'same')
    y=wind+.46*np.sin(twopi*146.83*t)+.33*np.sin(twopi*220*t)
    place(frame,y*np.sin(pi*t/secs)**2.2,level,.13,.7)

pad(0,418,[38,45,53,64,69],.16)
swell(0,4.5,.085)
for i,m in enumerate([50,57,64,65,69]):
    pluck(48+i*28,m,.081,i*.22-.44)
swell(692,2,.06)
swell(1265,3.6,.10)
pad(1260,290,[33,40,52,62],.095)
for i,note in enumerate([45,52,57,62,64,69]):
    pluck(1368+12*i,note,.072,i*.135-.42)
refs={}
events=[]
for k,(_,_,offset) in enumerate(TAKES):
    beats=sorted(set(d['beat'] for d in keys[k]))
    for beat in beats:
        clock(offset+beat,.093 if k==1 else .038,1280 if beat%30==18 else 1020)
    for i,d in enumerate(keys[k]):
        clock(offset+d['start'],.038,740)
        hit=offset+d['hit']
        note=d['midi']
        impact=bell(note,i)
        refs[str(k*12+i)]=impact[:4800].astype('f')
        level=(.36 if i>=9 else .49)*(1 if i not in (0,4,8) else 1.12)*(440/hz(note))**.24
        place(hit,impact,level,d['x']*.108,.48)
        events.append(dict(take=k,note=i,midi=note,frame=hit,sample=hit*N))
    if k==1:
        pad(offset,518,[38,50,57],.067)
        continue
    intensity=[.095,.03,.11,.135,.148][k]
    pad(offset,340,[[38,45,53,60],[38],[34,41,50,57],[31,38,46,53],[38,45,53,60]][k],intensity)
    pad(offset+232,260,[33,40,48,55],intensity*.8)
    pad(offset+310,240 if k!=4 else 374,[38,45,53,60,69],intensity)
    for j,n in enumerate([38,45,43,41,33,36,38]):
        pluck(offset+78+j*46,n,intensity*.95,(-1)**j*.14)
    if k>=2:
        for j,n in enumerate([50,57,62,65,64,60,57,62,53,60,65,69,55,62,67,69,50,57,65,62]):
            pluck(offset+18+j*15,n,.046 if k==2 else .067,.37*(-1)**j)
    if k>=3:
        for j in range(6):
            t=T[:RATE]
            pitch=48.999 if k==3 else 73.416
            y=np.sin(twopi*(t*pitch+.39*(1-np.exp(-t/.014))))*np.exp(-t/.18)
            place(offset+78+60*j,y,.142,0,.25)
swell(2690,2.05,.072)
# Stereo hall with a sparse early reflection field and diffuse tail.
for i in range(2):
    t=T[:int(2.85*RATE)]
    impulse=rng.standard_normal(len(t))*np.exp(-t/.58)
    impulse[:1330]=0
    impulse=np.convolve(impulse,[.17,.24,.31,.19,.09],'same')
    impulse*=.68/np.linalg.norm(impulse)
    for j,m in enumerate([.035,.057,.094,.161,.233]):
        impulse[int((m+i*.003)*RATE)]+=.35*(.71**j)
    nfft=1<<(len(mix)+len(t)-1).bit_length()
    signal=hall[:,i]+.29*hall[:,1-i]
    mix[:,i]+=np.fft.irfft(np.fft.rfft(signal,nfft)*np.fft.rfft(impulse,nfft),nfft)[:len(mix)]

mix=np.tanh(mix*.55)
mix*=min(.84/np.max(abs(mix)),.14/np.std(mix))
mix[-RATE*2:]*=np.linspace(1,0,2*RATE)[:,None]**1.6
np.savez(OUT/'onsets.npz',**refs)
(OUT/'events.json').write_text(json.dumps(events,indent=2)+'\n')
def wav(path,track):
    with wave.open(str(path),'wb') as out:
        out.setnchannels(2)
        out.setsampwidth(2)
        out.setframerate(RATE)
        out.writeframes(np.rint(track*32767).astype('<i2').tobytes())
wav(OUT/'score.wav',mix)
for k,(_,_,offset) in enumerate(TAKES):
    wav(OUT/f'take{k}.wav',mix[offset*N:(offset+(540 if k==1 else 480))*N])
