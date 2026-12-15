"""Drive the camera and legible overlays from the saved stage."""
from pathlib import Path
import struct,json,math
from score import *
OUT=Path("build")
def check(ok,msg):
    if not ok: raise ValueError(msg)
from PIL import Image, ImageDraw, ImageFont
from functools import lru_cache
import sys
WHITE='#fff6e5'
SILVER='#c5dadd'
CYAN='#8ef1df'
GOLD='#ffd08a'
DARK='#070f12'
BASE=Path('/System/Library/Fonts')
FONTS={'roman':('Supplemental/Baskerville.ttc',0),'italic':('Supplemental/Baskerville.ttc',2),
       'bold':('Supplemental/Baskerville.ttc',4),'body':('Avenir Next.ttc',5),
       'label':('Avenir Next.ttc',2),'number':('Menlo.ttc',0)}
def nearest(x):return int(round(x))
@lru_cache(None)
def font(name,px):
    file,idx=FONTS[name]
    return ImageFont.truetype(str(BASE/file),size=int(px*2),index=idx)
class Atlas:
    def __init__(self):
        self.pix=bytearray()
        self.lines=bytearray()
        self.index=bytearray()
        self.start=0
        self.used=[]
        self.table={}
    def add(self,im,cx,cy):
        x,y,r,b=im.getbbox()
        check(x>0 and y>0 and r<im.width and b<im.height,'Clipped sprite')
        im=im.crop((x-1,y-1,r+1,b+1))
        el=(len(self.pix)//4,im.width,im.height,x-1-cx,y-1-cy)
        self.pix+=im.tobytes()
        return el
    @lru_cache(None)
    def letters(self,txt,face,px,color,spacing):
        f=font(face,px)
        if spacing:
            widths=[f.getlength(c) for c in txt]
            total=sum(widths)+(len(txt)-1)*2*spacing
        else:total=f.getlength(txt)
        im=Image.new('RGBA',(nearest(total)+8*px,px*6))
        cx,cy=im.width//2,px*4
        g=ImageDraw.Draw(im)
        if spacing:
            x=cx-total/2
            for c,w in zip(txt,widths,strict=True):
                g.text((x,cy),c,fill=color,anchor='ls',font=f);x+=w+2*spacing
        else:g.text((cx,cy),txt,fill=color,font=f,anchor='ms')
        el=self.add(im,cx,cy)
        self.table[el[0]]=txt
        return el
    def show(self,element,x,y,op=1):
        if op<=.0001:return
        offset,w,h,a,b=element
        l,t=nearest(2*x+a),nearest(2*y+b)
        check(l>=10 and t>=10 and l+w<=3830 and t+h<=2150,('Outside frame',l,t,w,h,self.table.get(offset)))
        self.lines+=struct.pack('<5if',offset,w,h,l,t,min(1.,op))
        if offset in self.table:self.used.append(self.table[offset])
    def text(self,x,y,txt,face='body',px=30,color=WHITE,op=1,spacing=0):
        if op>0:self.show(self.letters(txt,face,px,color,spacing),x,y,op)
    def finish(self):
        end=len(self.lines)//24
        check(end-self.start<=32,'Too many sprites')
        self.index+=struct.pack('<ii',self.start,end-self.start)
        self.start=end
        labels=self.used
        self.used=[]
        return labels
    def write(self):
        (OUT/'titles.rgba').write_bytes(self.pix)
        (OUT/'layers.bin').write_bytes(self.lines)
        (OUT/'index.bin').write_bytes(self.index)
        print(len(self.table),'labels',len(self.pix)//10**6,'MB',len(self.lines)//24,'layers')

def ease(u):
    u=min(1,max(0,u))
    return u*u*(3-2*u)

def window(t,a,b,n=22):
    return ease((t-a)/n)*ease((b-t)/n)

def key(t,start,end):
    return [x+(y-x)*t for x,y in zip(start,end)]

# camera origin, vertical focal length in screen heights, aim, background field
def camera(f,k,t):
    if f<270:
        return key(f/270,[-3.6,-4,3.55,1.55,-1.2,.35,3.7],[.7,-6,3,1.55,-.30,.35,3.43])
    if f>=2910:
        return key((f-2910)/210,[3.8,-4,2.6,1.42,1,.35,1.67],[.8,-5,2.82,1.42,.2,.35,1.7])
    if 1290<=f<1470:
        return key((f-1290)/180,[-2.75,-3.9,5.85,1.62,-1.53,0,5.3],[-1.93,-3,5.62,1.50,-1.52,0,5.3])
    q=t/480
    if k==0:
        return key(q,[-2.0,-16.9,5.1,1.74,0,.68,3.00],[2.1,-15.9,4.15,1.72,0,.64,2.94])
    if k==1:
        return key(q,[1.4,-15.9,4.3,1.71,0,.63,3],[-1.9,-16.65,5.5,1.70,0,.65,3])
    if k==2:
        return key(q,[-1.6,-17.0,4.6,1.73,0,.7,3.0],[1.15,-16,4.15,1.70,0,.67,2.94])
    if k==3:
        if t<194:
            return key(t/194,[-6.7,-9.65,5.7,1.33,1.18,.6,3.12],[-3.4,-10.4,4.4,1.3,1.42,.54,3.16])
        return key((t-194)/286,[5.5,-14,4.76,1.52,-.8,.65,2.9],[2.2,-16.1,5.8,1.68,-.24,.65,2.78])
    return key(q,[2,-17.65,3.8,1.71,0,.7,3.55],[-2,-18.4,6.0,1.69,0,.7,3.36])

def frame(f):
    k=max([i for i,(_,_,begin) in enumerate(TAKES) if begin<=f] or [0])
    t=f-TAKES[k][2]
    if 1290<=f<1470:
        k=2
        t=f-1470
    cam=camera(f,k,t)
    dim=1
    op=window(f,0,LENGTH,38)
    if f<270:
        dim=1-.77*window(f,8,270,42)
        a=window(f,20,260,43)
        atlas.text(960,410,'A   S T U D Y   I N   G R A V I T Y','label',20,GOLD,a,2)
        atlas.text(960,562,'The Impossible Orchestra','roman',124,WHITE,a)
        atlas.text(960,660,'Twelve glass marbles.  One melody.','italic',44,WHITE,a)
    elif 1290<=f<1470:
        dim=.30
        a=window(f,1290,1470,17)
        atlas.text(960,458,'P R O O F M O T I O N','label',23,CYAN,a,3)
        atlas.text(960,566,'Keep the heights and the beat.','roman',75,WHITE,a)
        atlas.text(960,642,'Solve for each launch velocity.','italic',54,GOLD,a)
    elif f>=2910:
        dim=.23
        a=window(f,2910,3110,32)
        atlas.text(960,420,'T H E   I M P O S S I B L E   O R C H E S T R A','label',19,GOLD,a,2)
        atlas.text(960,540,'ProofMotion   ×   Blender','roman',84,WHITE,a)
        atlas.text(960,620,'AI-assisted film and score   /   60 flights checked in Lean 4','body',29,SILVER,a)
    else:
        a=window(t,0,540 if k==1 else 480,20)
        labels=['EARTH','MOON','MOON','MARS','DOUBLE GRAVITY']
        titles=['Release from rest','Same releases. A different rhythm.','Back on the beat','Same score, new velocities','Launch upward to land on time']
        accent=[GOLD,'#ffb28a',CYAN,'#ffb78d',GOLD][k]
        atlas.text(960,70,f'{labels[k]}    /    {TAKES[k][1]:.2f} m/s²','label',22,accent,a,3)
        atlas.text(960,138,titles[k],'roman',53,WHITE,a)
        hits=sum(d['hit']<=t and d['hit']==d['beat'] for d in data[k])
        if k==1:
            n=sum(d['hit']<=t for d in data[k])
            line=(f'{n} of 12 late' if t<430 else 'All 12 late by 0.63 to 1.27 seconds')
        else:
            line=f'{hits} of 12 on time'
        atlas.text(960,1024,line,'body',29,WHITE,a)
        atlas.text(415,916,'SCORE','label',15,SILVER,a,2)
        atlas.text(415,956,'CHIMES','label',15,accent,a,2)
    vals=[*cam,k,f/60,t,dim,op,0,0,0,0]
    for d in sorted(data[k],key=lambda d:d['lane']):
        v=d['samples'][min(max(t,0),len(d['samples'])-1)]
        vals.extend([d['x'],d['y'],v,d['z'],d['top'],d['hit'],d['beat'],d['start']])
    atlas.finish()
    return struct.pack('<112f',*vals)

atlas=Atlas()
data=json.loads((OUT/'tape.json').read_text())
(OUT/'shots.bin').write_bytes(b''.join(frame(i) for i in range(LENGTH)))
atlas.write()
