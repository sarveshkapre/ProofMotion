#!/usr/bin/env python3
"""Independent measurement of both finished movie editions.

Requires NumPy and FFmpeg. No Blender, Metal, Lean, fonts or network access.
Always use the decoded planes at the film's own resolution. These empirical
tests are independent of the mathematical proof and cannot establish it.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse, hashlib, json, math, subprocess
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
S=48000
FRAMES=2880

def require(pred,*info):
    if not pred: raise ValueError(' '.join(map(str,info)))

def sha(path):
    with path.open('rb') as stream: return hashlib.file_digest(stream,'sha256').hexdigest()

def ffprobe(path,*args):
    return json.loads(subprocess.check_output(['ffprobe','-v','error',*args,'-of','json',path]))

def describe(path):
    streams=ffprobe(path,'-show_streams')['streams']
    require(len(streams)==2,'expected two streams')
    v,a=streams
    w,h=v['width'],v['height']
    require((w,h,v['codec_name'],v['pix_fmt'],v['codec_tag_string']) in
            [(1920,1080,'h264','yuv420p','avc1'),(3840,2160,'hevc','yuv420p10le','hvc1')],'video format')
    require(v['r_frame_rate']==v['avg_frame_rate']=='30/1' and int(v['nb_frames'])==FRAMES and
            v['color_space']==v['color_primaries']==v['color_transfer']=='bt709','cadence or color space')
    require(a['codec_name']=='aac' and a['channels']==2 and a['sample_rate']=='48000' and
            F(a['duration'])==F(v['duration'])==96,'audio format or duration')
    require(F(v['start_time'])==F(a['start_time'])==0,'track offset')
    packets=ffprobe(path,'-select_streams','v:0','-show_packets','-show_entries','packet=pts,duration')['packets']
    dt=F(v['time_base'])
    pts=sorted(F(int(p['pts']))*dt for p in packets)
    require(pts==[F(i,30) for i in range(FRAMES)] and all(int(p['duration'])*dt==F(1,30) for p in packets),
            'missing, off-clock or repeated presentation time')
    return {'width':w,'height':h,'codec':v['codec_name'],'pixel_format':v['pix_fmt'],
            'fps':30,'duration_s':96,'verified_video_timestamps':len(pts),'audio':'AAC 48 kHz stereo'}

def acoustics(path,data):
    x=np.frombuffer(subprocess.check_output(['ffmpeg','-nostdin','-xerror','-v','error','-i',path,
        '-map','0:a','-f','f32le','-']),'<f4').reshape(-1,2)
    require(x.shape==(S*96,2) and np.isfinite(x).all() and np.max(np.abs(x))<.92,'bad audio')
    templates=np.load(data/'attacks.npz',allow_pickle=False)
    expected=dict(control_A=13*S,control_B=13*S,interrupted_A=58*S,interrupted_B=3048429,
                  real_A=70*S+30650,real_B=70*S+32192,restored_A=90*S,restored_B=90*S)
    require({m['cue']:m['sample'] for m in json.loads((data/'cues.json').read_text())}==expected,'cue sheet')
    detail={}
    for key,i in expected.items():
        # Matched-filter measurement of the metal transient in the louder ear.
        # A second difference suppresses the unrelated low strings and notes.
        t=np.diff(templates[key],2)
        chunk=x[i-2400:i+2400+len(t)+2,int(key.endswith('_A'))]
        c=np.diff(chunk.astype(float),2)
        z=np.correlate(c,t,'valid')
        peak=int(z.argmax())
        sample=i+peak-2400
        quality=z[peak]/np.linalg.norm(c[peak:peak+len(t)])/np.linalg.norm(t)
        require(quality>.74 and sample==i,key,sample,'expected',i,'correlation',quality)
        detail[key]={'sample':sample,'correlation':round(float(quality),6)}
    delta=detail['real_B']['sample']-detail['real_A']['sample']
    return {'samples_per_channel':len(x),'cue_matches':detail,'separation_samples':delta,
            'separation_ms':1000*delta/S,'model_ms':1000*(math.sqrt(1765/3924)-math.sqrt(400/981)),
            'pcm_sha256':hashlib.sha256(x.tobytes()).hexdigest()}

def expected(f):
    """Direct derivation from specified initial points and cut, using fractions."""
    scale=F(400,981)
    t2=F(0)
    if 240<=f<480: t2=scale*F(f-240,150)**2
    if 840<=f<1740: t2=scale*F(f-840,900)**2
    if 1740<=f<1860: t2=scale
    if 1860<=f<2040: t2=scale*F(f-960,900)**2
    if 2100<=f<2220: t2=F(f-2100,30)**2
    if 2520<=f<2760: t2=scale*F(f-2520,180)**2
    lane=0 if f<570 else 1 if f<2400 else 2
    p=([(F(-4,5),F(2,5)),(F(-17,20),F(2,5)),(F(-272,353),F(128,353))][lane],
       (F(-24,25),F(32,25)),(F(0),F(2)),(F(4,5),F(8,5)),(F(24,25),F(18,25)))
    points=[];starts=[];radii=[]
    for i,(x,h) in enumerate(p):
        y=F(7*i-14,25)
        r=(x*x+h*h)/(2*h)
        c=max(0,r-F(981,400)*t2)
        points.append([x*c/r,y,h*c/r])
        starts.append([x,y,h])
        radii.append(c)
    return np.array(points,float),np.array(starts,float),[float(radii[1]),float(radii[0])],math.sqrt(t2),lane

def readings(data):
    raw=data/'camera.bin'
    info=json.loads((data/'camera.json').read_text())
    require(sha(raw)==info['camera_sha256'],'camera digest mismatch')
    camera=np.fromfile(raw,dtype='<f4').reshape(FRAMES,17,4).astype(float)
    require(np.all(np.isfinite(camera)) and np.all(camera[:,0,3]>.2),'camera')
    require(np.max(abs(camera[:,4:9,3]-.061))<1.e-8 and np.max(abs(camera[:,9:14,3]-.009))<1.e-8,
            'bead or axle radii')
    rot=camera[:,1:4,:3]
    require(np.max(abs(rot@rot.transpose(0,2,1)-np.eye(3)))<2.e-6 and
            np.min(np.linalg.det(rot))>.99999,'camera frame')
    active=(camera[:,2,3]+camera[:,14,3])>0
    require(np.max(abs(rot[active,2]-[0,-1,0]))<2.e-6,'rings need a front view')
    ideal=[expected(f) for f in range(FRAMES)]
    points,bases,radii,times,lane=map(np.asarray,zip(*ideal))
    d=points-camera[:,4:9,:3]
    e=bases-camera[:,9:14,:3]
    r=radii-camera[:,[3,14],[3,2]]
    require(max(abs(d).max(),abs(e).max(),abs(r).max())<=1.e-7,'trajectory or gauge error')
    require(abs(times-camera[:,14,1]).max()<2.e-7 and np.array_equal(lane,camera[:,15,0]),'cut')
    require(abs(camera[:,14,0]-np.arange(FRAMES)/30).max()<4.e-6,'display clock')
    # All 5 locations coincide in the projection only after all 5 have arrived.
    counts=(camera[:,4:9,2]==0).sum(axis=1)
    boundary={389:0,390:5,1739:0,1740:4,1860:4,1905:4,1906:5,2119:0,2120:4,2121:5,2699:0,2700:5}
    require(all(counts[k]==v for k,v in boundary.items()),'arrival frames')
    lock=camera[1521:1640,:4,:3]
    require(abs(lock-lock[0]).max()<1.e-6 and abs(camera[1521:1640,0,3]-2.76).max()<2.e-7,
            'scale of radius comparison')
    require(abs((radii[840:1741,1]-radii[840:1741,0])-.103125).max()<1.e-12,'radius difference')
    return camera,points,radii,dict(sha256=sha(raw),center_samples=FRAMES*5,marker_samples=FRAMES*5,
        radius_samples=FRAMES*2,max_center_component_m=float(abs(d).max()),
        max_center_norm_m=float(np.linalg.norm(d,axis=2).max()),max_marker_component_m=float(abs(e).max()),
        max_radius_m=float(abs(r).max()),stopped_beads_at_index=boundary)

def sample(a,xy):
    x,y=xy[...,0]-.5,xy[...,1]-.5
    i,j=x.astype(np.int32),y.astype(np.int32)
    dx=x-i;dy=y-j
    return (1-dy)*((1-dx)*a[j,i]+dx*a[j,i+1])+dy*((1-dx)*a[j+1,i]+dx*a[j+1,i+1])

def directions(count):
    theta=np.arange(count)*(2*math.pi/count)
    return np.stack([np.cos(theta),np.sin(theta)],axis=1)

U=directions(96)
V=directions(224)

def project(c,p,w):
    return (np.asarray(p)-c[0,:3])@c[1:3,:3].T*[w/c[0,3],-w/c[0,3]]+[w/2,w*9/32]

def inset(coords,w,margin):
    return np.all((coords>margin)&(coords<[w-margin,w*9/16-margin]),axis=-1)

def uncovered(xy,box,margin):
    if box is None: return True
    return np.any((xy<box[:2]-margin)|(xy>box[2:]+margin),axis=-1)

def edge_measure(f,Y,c,centers,box,w):
    # Metallic highlights and the axial hole corrupt some directions.
    # Evaluate entire disks that fit and are clear of other disks and text.
    ratio=w/1920
    radius=.061*w/c[0,3]
    margin=radius+8*ratio
    if c[15,1]>.001 or c[1,3]>1 or c[16,0]+c[16,1]>.001 or max(c[15,2:])>.05: return []
    ok=inset(centers,w,margin)&uncovered(centers,box,margin)
    ok&=np.min(np.linalg.norm(centers[None,:,:]-centers[:,None,:],axis=2)+w*np.eye(5),axis=1)>2*margin
    ids=np.where(ok)[0]
    if not len(ids): return []
    # Probe the radial gradient in HD pixel units at the actual native resolution.
    r=radius+ratio*np.arange(-5,5.01,.5)
    xy=centers[ids,None,None,:]+U[None,:,None,:]*r[None,None,:,None]
    y=sample(Y,xy)
    slopes=y[:,:,:-4]-y[:,:,4:]
    offset=np.abs((slopes.argmax(2)-8)*.5)
    med=np.median(offset,axis=1)
    contrast=np.median(slopes.max(2),axis=1)
    return [(f,int(i),float(a),float(b)) for i,a,b in zip(ids,med,contrast)]

def ring_measure(f,Y,B,R,c,centers,rs,box,w):
    results=[]
    ratio=w/1920
    scale=w/c[0,3]
    for j,a in enumerate((c[2,3],c[14,3])):
        if a<.9999 or rs[j]*scale<39*ratio or max(c[15,2:])>.06: continue
        center=project(c,[0,0,rs[j]],w)
        rad=rs[j]*scale
        xy=center+rad*V
        clearance=24*ratio if c[15,1]>.999 else .061*scale+16*ratio
        valid=inset(xy,w,17*ratio)&uncovered(xy,box,18*ratio)
        valid&=np.min(np.linalg.norm(xy[:,None,:]-centers,axis=2),axis=1)>clearance
        if c[14,3]>.001:
            second=project(c,[0,0,rs[1-j]],w)
            valid&=abs(np.linalg.norm(xy-second,axis=1)-rs[1-j]*scale)>25*ratio
        if valid.sum()<35: continue
        # Symmetric dark references at ±12 HD pixels, plus a centerline peak.
        offsets=np.r_[-12.,np.arange(-3,3.01,.5),12.]
        coords=center+V[valid,None,:]*(rad+ratio*offsets[None,:,None])
        y=sample(Y,coords)
        peak=np.median(y[:,7])
        delta=np.median(y[:,7]-(y[:,0]+y[:,-1])*.5)
        off=np.median(abs(offsets[1:-1][y[:,1:-1].argmax(1)]))
        # In 4:2:0 chroma use the shoulders of the hot white line for hue.
        p=center+V[valid,None,:]*(rad+ratio*np.array([-3,3])[None,:,None])
        tint=np.median((sample(R,p*.5)-sample(B,p*.5))*(1-2*j))
        results.append((f,j,float(peak),float(delta),float(off),float(tint)))
    return results

def dimension(f,Y,c,w):
    # Four independent length marks. The radius bracket spans the centers,
    # the original change is horizontal and the final correction follows the guide.
    s,e=None,None
    if c[16,0]>.999:
        key='horizontal';s=np.array([-.8,.484]);e=np.array([-.85,.484])
    elif c[16,1]>.999:
        key='repair';s=np.array([-.85,.4]);e=np.array([-272/353,128/353])
        n=np.array([-(e-s)[1],(e-s)[0]])
        s,e=[x+n*.09/np.linalg.norm(n) for x in (s,e)]
    elif c[16,2]>.999:
        key='radii';s=np.array([39*c[0,3]/1920,c[3,3]]);e=np.array([s[0],c[14,2]])
    elif 59<=f/30<=61.35:
        key='residual';e=c[4,[0,2]];s=np.zeros(2)
        n=np.array([-e[1],e[0]])
        s,e=[x+n*.016/np.linalg.norm(n) for x in (s,e)]
    else: return []
    xy=project(c,[[s[0],0,s[1]],[e[0],0,e[1]]],w)
    v=xy[1]-xy[0];L=np.linalg.norm(v)
    normal=np.array([-v[1],v[0]])/L
    line=xy[0]+np.linspace(.15,.85,91)[:,None]*v
    require(inset(line,w,9*w/1920).all(),'dimension out of frame',f)
    y=sample(Y,line[:,None,:]+normal*np.array([-6,0,6])[None,:,None]*w/1920)
    return [(f,key,float(np.median(y[:,1])),float(np.median(y[:,1]-.5*(y[:,0]+y[:,2]))),float(L))]

def prepare_text(build):
    cards=json.loads((build/'cards.json').read_text())
    for i,c in enumerate(cards):
        x,y,u,v=c['bbox']
        a=np.fromfile(build/f'card{i}.rgba','u1').reshape((v-y)//1,u-x,4)
        # Select 4K sample locations where a full 2x2 square is opaque.
        yy,xx=np.where(a[:-1,:-1,3]>.99*255)
        keep=(yy+y)%2==0
        keep&=(xx+x)%2==0
        for k,j in [(0,1),(1,0),(1,1)]:keep&=a[yy+k,xx+j,3]>.97*255
        xy=np.stack([xx[keep]+x,yy[keep]+y],axis=1)
        require(len(xy)>100,'insufficient text samples')
        c['ink4k']=xy[np.linspace(0,len(xy)-1,160,dtype=np.int32)].tolist()
    (build/'plates.json').write_text(json.dumps(cards,separators=(',',':'))+'\n')

def picture(path,data,camera,ideal,radii,w,diagnostic):
    cards=json.loads((data/'plates.json').read_text())
    boxes={f:np.array(c['bbox'])*w/3840 for c in cards for f in range(c['first'],c['last'])}
    text_frames={(c['first']+c['last'])//2:c for c in cards}
    edges=[];rings=[];dims=[];ink=[];light=[];changes=[];prev=None
    h=w*9//16
    size=w*h
    depth=2 if w==3840 else 1
    dtype='<u2' if depth==2 else 'u1'
    mul=.25 if depth==2 else 1.
    nbytes=size*3//2*depth
    command=['ffmpeg','-nostdin','-nostats','-v','error','-xerror','-threads','6','-i',path,
             '-map','0:v:0','-fps_mode','passthrough','-threads','1','-f','rawvideo','-']
    with subprocess.Popen(command,stdout=subprocess.PIPE,bufsize=nbytes) as p:
        try:
            for f in range(FRAMES):
                raw=p.stdout.read(nbytes)
                require(len(raw)==nbytes,'incomplete video frame',f)
                planes=np.frombuffer(raw,dtype)
                Y=planes[:size].reshape(h,w)
                B,R=planes[size:].reshape(2,h//2,w//2)
                # Only sampled pixels are converted to float. 10-bit values have
                # four times the range. All tests use Rec.709 studio levels.
                stride=16*depth
                down=Y[::stride,::stride].astype(float)*mul
                if prev is not None: changes.append(float(np.mean(abs(down-prev))))
                previous=down
                prev=previous
                light.append(float(np.percentile(down,99.9)))
                c=camera[f]
                centers=project(c,ideal[f],w)
                edges.extend(edge_measure(f,Y,c,centers,boxes.get(f),w))
                rings.extend(ring_measure(f,Y,B,R,c,centers,radii[f],boxes.get(f),w))
                dims.extend(dimension(f,Y,c,w))
                if f in text_frames:
                    xy=(np.array(text_frames[f]['ink4k'])+1)*w/3840
                    ink.append((f,float(np.median(sample(Y,xy)))*mul))
                if (f+1)%480==0: print(w,'decoded',f+1,flush=True)
            require(not p.stdout.read(1) and p.wait()==0,'surplus frames or decoder failure')
        finally:
            if p.poll() is None: p.kill()
    for items,indexes in [(edges,[3]),(rings,[2,3,5]),(dims,[2,3])]:
        for k,row in enumerate(items): items[k]=tuple(a*mul if i in indexes else a for i,a in enumerate(row))
    if diagnostic:
        diagnostic.write_text(json.dumps(dict(edges=edges,rings=rings,dimensions=dims,ink=ink,
                                                light=light,changes=changes),separators=(',',':')))
    return assess(edges,rings,dims,ink,light,changes)

def assess(edges,rings,dimensions,ink,light,changes):
    require(min(light[20:-27])>70,'black frame during film')
    require(len(ink)==22 and min(v for _,v in ink)>145,'title legibility',min(ink,key=lambda z:z[1]))
    shape=max(edges,key=lambda x:x[2])
    contrast=min(edges,key=lambda x:x[3])
    require(len(edges)>2000 and shape[2]<=2 and contrast[3]>15,'disk location or contrast',shape,contrast)
    summary={}
    for j,key in enumerate(['gold','cyan']):
        rows=[r for r in rings if r[1]==j]
        lo,sep,worst,hue=(test(rows,key=lambda r:r[k]) for k,test in [(2,min),(3,min),(4,max),(5,min)])
        require(len(rows)>180 and lo[2]>150 and sep[3]>28 and worst[4]<=1.5 and hue[5]>5,
                'ring location, light or hue',key,lo,sep,worst,hue)
        summary[key]={'frames':len(rows),'min_luma':round(lo[2],2),'min_contrast':round(sep[3],2),
                      'min_chroma_difference':round(hue[5],2),'max_median_offset_hd_px':worst[4]}
    dim={}
    for key in ('horizontal','radii','residual','repair'):
        rows=[r for r in dimensions if r[1]==key]
        worst=min(rows,key=lambda z:z[3])
        require(len(rows)>35 and worst[3]>35,'missing dimension mark',key,worst)
        dim[key]={'frames':len(rows),'min_contrast':round(worst[3],2)}
    return dict(decoded_frames=len(light),title_cards=len(ink),isolated_disks=len(edges),
        max_median_rim_error_hd_px=shape[2],min_median_rim_contrast=round(contrast[3],2),
        rings=summary,dimension_marks=dim,
        largest_visual_changes_at_frames=(np.argsort(changes)[-16:][::-1]+1).tolist())

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('video',type=Path,nargs='?')
    p.add_argument('--data',type=Path,default=ROOT/'artifacts')
    p.add_argument('--report',type=Path)
    p.add_argument('--diagnostic',type=Path)
    p.add_argument('--prepare-text',action='store_true')
    args=p.parse_args()
    if args.prepare_text: prepare_text(args.data)
    camera,ideal,radii,audit=readings(args.data)
    print('Motion',audit,flush=True)
    if args.video is None: return
    path=args.video
    meta=describe(path)
    audio=acoustics(path,args.data)
    print('Sound',audio,flush=True)
    metrics=picture(path,args.data,camera,ideal,radii,meta['width'],args.diagnostic)
    print('Decoded picture',metrics,flush=True)
    doc=dict(file=path.name,sha256=sha(path),video=meta,camera=audit,pixels=metrics,sound=audio)
    if args.report: args.report.write_text(json.dumps(doc,indent=2)+'\n')

if __name__=='__main__': main()
