#!/usr/bin/env python3
"""Produce or verify renderer-independent little-endian XYZ tracks, optionally in Lean.

A track contains one binary32 triple per guide per sample, frame-major. The
separate JSON 'frames' request fixes the order, timebase and safety contract.
No code supplied in a request or observed file is evaluated.
"""
from __future__ import annotations
import argparse, hashlib, json, math, os, struct, sys, subprocess, tempfile
from fractions import Fraction as F
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import pm
from tools.tape_codegen import pack,plans,render_strip

LIMIT=10_000_000
AXIOMS='[propext, Classical.choice, Quot.sound]'

def evaluate(request):
    spec=pm.wire(request)
    pm.check(spec[0]=='frames','a frames request is required')
    _,world,u,o,b,n=spec
    pm.check(int(n)>0,'a strip needs at least one frame')
    report=pm.execute(['guides',world])
    pm.check(report['safe'],'guide system failed the continuous clearance check')
    data=pm.execute(spec)
    pm.check(len(data['positions'])==int(n),'incomplete engine output')
    return spec,report,data['positions']

def serialize(positions):
    return b''.join(struct.pack('<fff',*(float(F(x)) for x in p)) for row in positions for p in row)

def compare(positions,raw,precision=LIMIT):
    pm.check(type(precision) is int and 1<=precision<=10**12,'invalid precision')
    n=len(positions[0])
    stride=12*n
    pm.check(n>0 and len(raw)==stride*len(positions),'wrong track length')
    peak=F(0)
    words=[]
    for i,expected in enumerate(positions):
        row=raw[i*stride:(i+1)*stride]
        words.append(pack(row))
        for j,(values,p) in enumerate(zip(struct.iter_unpack('<fff',row),expected,strict=True)):
            for axis,(v,x) in enumerate(zip(values,p,strict=True)):
                where=f'frame {i}, guide {j}, {"xyz"[axis]}'
                pm.check(math.isfinite(v),'nonfinite value at '+where)
                err=abs(F.from_float(v)-F(x))
                pm.check(err*precision<=1,f'tolerance exceeded at {where} ({float(err):.8g})')
                peak=max(err,peak)
    return words,peak

def theorem(spec,report,words,precision):
    _,w,u,o,b,n=spec
    pm.check(type(precision) is int and 1<=precision<=10**12,'invalid precision')
    pm.check(len(w[1])<=12 and int(n)<=5000 and int(n)*len(w[1])<=25000,
             'kernel track budget is 12 guides, 5000 frames and 25000 positions')
    pm.check(len(words)==int(n),'frame count mismatch')
    tick,tracks=plans(w,report['events_s'],[u,o,b])
    guides=pm.lean_list(f'⟨{pm.lean_vec(a)},{pm.lean_vec(q)},{pm.lean_rat(r)}⟩' for a,q,r in w[1])
    clock=','.join(pm.lean_rat(x) for x in [u,o,b])
    ans=render_strip('observed','world','clock',str(int(n)),[u,o,b],tick,tracks,words,
                     max(6,min(30,120//len(w[1]))),'(System.safe_iff _).mp (by decide +kernel)',precision)
    return f"""/- Data-only motion replay. File order is frame / guide / x,y,z. -/
import ProofMotion.Reel
open ProofMotion ProofMotion.Tape
namespace ProofMotion.Track
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 4096
def world : ProofMotion.System := ⟨{pm.lean_vec(w[0])},{guides}⟩
def clock : Clock := ⟨{clock}⟩
{ans}
#print axioms observedVerified
end ProofMotion.Track
"""

def kernel(src):
    build=ROOT/'build'
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        f=Path(tmp)/'Observed.lean'
        f.write_text(src)
        p=subprocess.run(['lake','env','lean','-j','3','-s','65536',f],cwd=ROOT,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=3600)
        msg=p.stdout.strip()
        pm.check(p.returncode==0 and msg==f"'ProofMotion.Track.observedVerified' depends on axioms: {AXIOMS}",
                 'the track did not pass the kernel check\n'+msg[:1700])
    return msg

def blender(executable,spec,positions,destination,fps):
    # Use the installed Blender executable. It sees only data and a script
    # from this project. The bridge never opens a third-party blend file.
    pm.check(1<=fps<=240,'fps must be in 1–240')
    destination=destination.resolve()
    pm.check(destination.suffix=='.blend','the scene destination must end in .blend')
    pm.check(not destination.exists(),'choose a new destination for the blend')
    destination.parent.mkdir(parents=True,exist_ok=True)
    build=ROOT/'build'
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        temp=Path(tmp)
        data=temp/'job.json'
        data.write_text(pm.compact(dict(world=spec[1],positions=positions,fps=fps,clock=spec[2:5])))
        scene=temp/'Generated.blend'
        raw=temp/'Observed.f32'
        env={k:str(temp/k) for k in ['HOME','BLENDER_USER_CONFIG','BLENDER_USER_SCRIPTS','XDG_CACHE_HOME']}
        for path in env.values(): Path(path).mkdir()
        env['PATH']=os.defpath
        p=subprocess.run([executable,'-b','--factory-startup','-noaudio','--disable-autoexec',
            '--offline-mode','--python-exit-code','1','--python',ROOT/'tools/blender_track.py',
            '--',data,scene,raw],env=env,cwd=temp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
            text=True,timeout=1800)
        pm.check(p.returncode==0,'Blender failed\n'+p.stdout[-1400:])
        body=scene.read_bytes()
        tape=raw.read_bytes()
    return tape,body

def main():
    p=argparse.ArgumentParser(description=__doc__)
    s=p.add_subparsers(dest='mode',required=True)
    for mode in ('sample','blend','verify'):
        b=s.add_parser(mode)
        b.add_argument('request',type=Path)
        b.add_argument('track',type=Path)
        b.add_argument('--kernel',action='store_true',help='check the film-independent Lean theorem')
        b.add_argument('--theorem',type=Path,help='write the reconstructed Lean source in a new file')
        b.add_argument('--precision',type=int,default=LIMIT,help='allowed absolute error is 1/N per component')
        if mode=='blend':
            b.add_argument('--scene',required=True,type=Path)
            b.add_argument('--blender',default=os.getenv('BLENDER','blender'))
            b.add_argument('--fps',default=30,type=int,help='presentation fps, independent of the physical clock')
    a=p.parse_args()
    request=pm.load(a.request)
    spec,report,positions=evaluate(request)
    dest=a.track
    if a.mode=='verify':
        with dest.open('rb') as stream:
            raw=stream.read(12*len(positions)*len(positions[0])+1)
    else:
        pm.check(not dest.exists(),'choose a new output track')
        if a.mode=='sample': raw=serialize(positions)
        else: raw,body=blender(a.blender,spec,positions,a.scene,a.fps)
    words,peak=compare(positions,raw,a.precision)
    result=dict(mode=a.mode,frames=len(words),guides=len(positions[0]),continuous_clear=True,
                max_component_error=float(peak),tolerance=str(F(1,a.precision)),
                request_sha256=pm.digest(request),track_sha256=hashlib.sha256(raw).hexdigest(),kernel=False)
    if a.kernel or a.theorem:
        src=theorem(spec,report,words,a.precision)
        result['theorem_sha256']=hashlib.sha256(src.encode()).hexdigest()
        if a.kernel: result.update(evidence=kernel(src),kernel=True)
        if a.theorem:
            a.theorem.parent.mkdir(parents=True,exist_ok=True)
            with a.theorem.open('x') as out: out.write(src)
    if a.mode=='verify':
        with dest.open('rb') as stream:
            pm.check(stream.read(len(raw)+1)==raw,'track changed during verification')
    else:
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open('xb') as stream: stream.write(raw)
        if a.mode=='blend':
            with a.scene.open('xb') as stream: stream.write(body)
            result['scene_sha256']=hashlib.sha256(body).hexdigest()
            result['presentation_fps']=a.fps
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=='__main__':
    try: main()
    except (ValueError,KeyError,TypeError,RecursionError,OverflowError,OSError,subprocess.TimeoutExpired) as e:
        sys.exit('track: '+str(e)[:2000])
