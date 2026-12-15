"""A pixel-only falsification test, independent of Blender, the solver and the right pane.

Each subprocess crops its assigned chamber before emitting RGB. The only prior scene
geometry here is a stationary camera and a 48-pixel radius in the 1080p replay.
Detect successive turning points in that pane, then sample strictly within them.
No gravity constant, source motion, reference movie or scene scale is read.
"""
from pathlib import Path
import argparse, hashlib, json, subprocess, statistics

R=48
P=Path(__file__).resolve().parents[1]
def ensure(b,msg):
    if not b:raise ValueError(msg)
def measure(file,side):
    import numpy as np
    meta=json.loads(subprocess.check_output(['ffprobe','-v','error','-select_streams','v:0',
        '-show_entries','stream=width,height,nb_frames,r_frame_rate,avg_frame_rate','-of','json',file]))
    mp,=meta['streams']
    ensure((mp['width'],mp['height'])==(1920,1080),'Use the 1080p replay')
    ensure(mp['r_frame_rate']==mp['avg_frame_rate']=='60/1','Need constant cadence')
    # A fixed vertical strip. Median top-tangent estimates reject specular highlights,
    # the brass plate, the shadow below the ball and isolated compressed pixels.
    half=64
    left=480+960*side-half
    start=130
    W=half*2;H=748
    filt=f'crop={W}:{H}:{left}:{start},scale=in_color_matrix=bt709:out_range=full,format=rgb24'
    cmd=['ffmpeg','-nostdin','-xerror','-v','error','-threads','4','-i',str(file),
         '-an','-filter_threads','2','-vf',filt,'-fps_mode','passthrough','-f','rawvideo','pipe:1']
    proc=subprocess.Popen(cmd,stdout=subprocess.PIPE)
    xs=np.arange(half-31,half+31)
    center_offset=np.sqrt(R**2-(xs+.5-half)**2)
    result=[]
    try:
        for i in range(int(mp['nb_frames'])):
            packet=proc.stdout.read(H*W*3)
            ensure(len(packet)==W*H*3,'Truncated replay')
            rgb=np.frombuffer(packet,np.uint8).reshape(H,W,3)
            r,g,b=rgb[:,half-31:half+31].astype(np.int16).transpose(2,0,1)
            hot=(r>=117)&(r*5>8*g)&(r>2*b)
            okay=hot.sum(axis=1)>=12
            ensure(okay.any(),f'No object in frame {i}')
            # First contiguous coloured edge in each column.
            begin=max(0,int(okay.argmax())-4)
            hits=hot[begin:begin+48]
            good=hits.any(axis=0)
            ensure(good.sum()>=45,'Insufficient red silhouette')
            top=hits.argmax(axis=0)+begin+start
            centers=(top+center_offset)[good]
            y=float(np.median(centers))
            residual=float(np.median(abs(y-centers)))
            ensure(residual<1.8 and ((abs(centers-y)<3).sum()>=39),'Ambiguous fit in frame '+str(i))
            result.append(round(y*100))
        ensure(not proc.stdout.read(1) and proc.wait()==0,'Undecodable video')
    finally:
        if proc.poll() is None:proc.kill();proc.wait()
    return result
def turns(measured):
    # Noise-resistant reversal detector. No expected bounce times or number of bounces.
    ensure(len(measured)>=3,'Insufficient observations')
    padded=[measured[0]]*2+list(measured)+[measured[-1]]*2
    smooth=[sum(padded[i:i+5])/5 for i in range(len(measured))]
    direction=1;best=0;marker=0
    marks=[0]
    for j,y in enumerate(smooth):
        if (y-smooth[best])*direction>0:best=j
        elif (smooth[best]-y)*direction>R*100*.31:
            zone=[k for k in range(max(marker,best-12),min(best+13,len(measured)))
                  if abs(smooth[k]-smooth[best])<=135]
            marks.append(round(statistics.median(zone)))
            direction=-direction;marker=j;best=j
    marks.append(len(measured)-1)
    return marks
def witnesses(y,epsilon=3):
    marks=turns(y)
    data=[]
    for a,b in zip(marks,marks[1:]):
        padding=4
        h=(b-a-2*padding)//3
        ensure(h>=2,'Insufficient temporal resolution')
        first=(a+b-3*h)//2
        idx=[first+j*h for j in range(4)]
        levels=[y[k] for k in idx]
        q0,q1,q2,q3=levels
        jerk=q3-3*q2+3*q1-q0
        data.append(dict(frames=idx,center_centi_px=levels,third_difference_px=jerk/100,
                         threshold_px=8*epsilon,violation=abs(jerk)>8*epsilon*100))
    return dict(centers_centi_px=y,estimated_turns=marks,tests=data)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('clip',type=Path)
    ap.add_argument('--out',type=Path,default=P/'build/screen.json')
    a=ap.parse_args()
    report=dict(video_sha256=hashlib.sha256(a.clip.read_bytes()).hexdigest(),
      frame_rate=60,assumed_center_error_px=3,
      assumptions=['Stationary orthographic camera','Equal frame intervals','One free-flight interval per test','Red sphere projects to a 48 px radius'])
    for i,name in enumerate(['before','after']):
        ys=measure(a.clip,i)
        r=witnesses(ys)
        report[name]=r
        print(name,r['estimated_turns'],[(s['third_difference_px'],s['violation']) for s in r['tests']],flush=True)
    a.out.write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
