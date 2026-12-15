"""Decode each master and measure the flare and the corresponding chime onset."""
import subprocess as sp
from pathlib import Path
import math,json
from fractions import Fraction
import numpy as np
from score import *

folder=Path('build')
notes=json.loads((folder/'events.json').read_text())
tape=json.loads((folder/'tape.json').read_text())
shots=np.fromfile(folder/'shots.bin',dtype='<f4').reshape(-1,28,4)
refs=np.load(folder/'onsets.npz')
def output(args):
    return sp.check_output(args,stderr=sp.PIPE)
def check(path,width):
    def info(args):
        return json.loads(output(['ffprobe','-v','error',*args,'-of','json',path]))
    streams=info(['-show_streams'])['streams']
    v,a,s=streams
    assert (v['width'],v['height'])==(width,width*9//16)
    assert int(a['sample_rate'])==48000 and a['channels']==2 and s['codec_name']=='mov_text'
    clock=Fraction(v['time_base'])
    pts=info(['-select_streams','v','-show_packets','-show_entries','packet=pts'])['packets']
    assert sorted(int(p['pts'])*clock*FPS for p in pts)==list(range(LENGTH))
    data=output(['ffmpeg','-v','error','-xerror','-i',path,'-map','0:a:0','-ac','1','-f','f32le','-'])
    y=np.frombuffer(data,dtype='<f4').astype(float)
    assert LENGTH*800<=len(y)<LENGTH*800+1024
    cue=[]
    for ix,n in enumerate(notes):
        z=n['sample']
        # Narrow attack window. Whiten once to give the percussive onset weight.
        w=np.diff(refs[str(ix)][:2000])
        u=np.diff(y[z-400:z+2400])
        cross=np.correlate(u,w,mode='valid')
        lag=int(np.argmax(cross))-400
        cue.append(lag)
    print(path,'audio lags',cue,flush=True)
    groups={}
    for ix,n in enumerate(notes):
        for delta in [-2,-1,0,1]:
            groups.setdefault(n['frame']+delta,[]).append((ix,n))
    cmd=['ffmpeg','-nostdin','-v','error','-xerror','-i',path,'-map','0:v:0','-filter_threads','5',
         '-vf','scale=960:540:flags=area,format=gray','-f','rawvideo','-']
    p=sp.Popen(cmd,stdout=sp.PIPE)
    samples=[[] for _ in notes]
    for f in range(LENGTH):
        image=np.frombuffer(p.stdout.read(960*540),np.uint8).reshape(540,960)
        if f not in groups: continue
        eye=shots[f,0,:3]
        forward=shots[f,1,:3]-eye
        forward/=np.linalg.norm(forward)
        right=np.cross(forward,[0,0,1])
        right/=np.linalg.norm(right)
        up=np.cross(right,forward)
        for ix,n in groups[f]:
            d=tape[n['take']][n['note']]
            ray=np.array([d['x'],d['y'],d['z']-RADIUS])-eye
            scale=540*shots[f,0,3]/np.dot(forward,ray)
            x=round(480+scale*np.dot(right,ray))
            y=round(270-scale*np.dot(up,ray))
            assert 0<x<960 and 0<y<540
            side=round(.47*scale)
            # Direct flare light just beyond each mallet rim.
            l=image[y-4:y+4,x-side-3:x-side+2]
            r=image[y-4:y+4,x+side-2:x+side+3]
            samples[ix].append(float((l.mean()+r.mean())/2))
    assert not p.stdout.read(1)
    assert p.wait()==0
    contrast=np.diff(np.array(samples),axis=1)
    correct=np.argmax(contrast,axis=1)==1
    print(path,'Contact flares on correct frames',sum(correct),'minimum jump',np.min(contrast[:,1]))
    report=dict(frames=LENGTH,fps=FPS,audio_offset_samples=cue,luma=samples,
                on_time_flares=int(sum(correct)),minimum_flash_luma_delta=float(np.min(contrast[:,1])))
    (folder/(str(width)+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    assert np.all(correct) and np.min(contrast[:,1])>6
    assert max(map(abs,cue))<=1

if __name__=='__main__':
    check('The-Impossible-Orchestra.mp4',1920)
    check('The-Impossible-Orchestra-4K.mp4',3840)
