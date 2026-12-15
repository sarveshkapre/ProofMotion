#!/usr/bin/env python3
"""Bind the actual camera data to every component of all three recorded strips.

Only numeric natural and signed integer terms from the specified format
are put into the replay. Commands and theorem source are never accepted.
"""
import argparse, hashlib, json, os, struct, subprocess, sys, time
from pathlib import Path
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import pm
from tools.tape_codegen import pack,plans,render_strip
D=ROOT/'build'
N=10_000_000
NFLOATS=68
STRIDE=4*NFLOATS

def split(row):
    if len(row)!=STRIDE:
        raise ValueError("bad camera row")
    def triples(start):
        return b''.join(row[j:j+12] for j in range(start,start+80,16))
    body=triples(64)
    markers=triples(144)
    for i in range(5):
        if row[76+i*16:80+i*16]!=struct.pack('<f',.061) or row[156+i*16:160+i*16]!=struct.pack('<f',.009):
            raise ValueError('unexpected slider or rail radius')
    # Channel tags 0,1 go into the middle coordinates of two abstract meter needles.
    dial=struct.pack('<ff',0,0)+row[60:64]+struct.pack('<ff',0,1)+row[232:236]
    return pack(body),pack(dial),pack(markers)

def camera_rows(raw):
    if len(raw)%STRIDE:
        raise ValueError('incomplete camera')
    return [split(raw[i:i+STRIDE]) for i in range(0,len(raw),STRIDE)]

def synthetic(doc):
    """Unit test input. Production replays read only camera.bin."""
    rows=[]
    for j,_,_,ps,rs in doc['records']:
        def encode(points):
            return pack(b''.join(struct.pack("<fff",*(float(F(x)) for x in p)) for p in points))
        name=doc['setup']['clips'][j]['take']
        markers=[p[0] for p in doc['setup'][name][1]]
        rows.append((encode(ps),encode(rs),encode(markers)))
    return rows

def header(synthetic=False):
    return f"""/- Automatically reconstructed from {'SYNTHETIC TEST DATA' if synthetic else 'saved Blender center and radius words'}.
   Little-endian binary32 xyz, followed by a 0x01 marker. -/
import BrokenCircle.Profile
open ProofMotion ProofMotion.Tape BrokenCircle
namespace FilmProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 2048
def scene (i : Nat) : Clip := cut[i]?.getD ⟨.control,hold,0⟩
"""

def segment(i,clip,cfg,answers,rows,block=24):
    """The generator proposes evidence. Lean links it to cut[i] directly."""
    n=clip['count']
    if n!=len(rows) or n<=0:
        raise ValueError(f"shot {i} incomplete")
    defs=[]
    name=f'clip{i}'
    for column,unit in enumerate(('body','dial','base')):
        k=name+unit
        track=clip["take"] if unit!='dial' else 'gauge_'+clip['take']
        clock=clip['clock'] if unit!='base' else ['1','0','0']
        tick,tracks=plans(cfg[track],answers[track]['events_s'],clock)
        times=f'(scene {i}).clock' if unit!='base' else 'hold'
        world=f"(scene {i}).take."+("world" if unit!='dial' else "indicators")
        words=[p[column] for p in rows]
        safety="take_safe _" if unit!='dial' else "clock_safe _"
        defs.append(render_strip(k,world,times,f'(scene {i}).count',clock,tick,tracks,
                                 words,block,safety))
    return '\n'.join(defs)

def source(cfg,rows,synthetic_test=False,block=24):
    if len(rows)!=cfg['count']:
        raise ValueError('wrong number of frames')
    out=[header(synthetic_test)]
    answers={name:pm.execute(['guides',cfg[name]]) for name in ('control','changed','restored',
           'gauge_control','gauge_changed','gauge_restored')}
    packets=[]
    proof=[]
    first=0
    for i,clip in enumerate(cfg['clips']):
        count=clip['count']
        out.append(segment(i,clip,cfg,answers,rows[first:first+count],block))
        packets.append(f'(clip{i}body,clip{i}dial,clip{i}base)')
        proof.extend([f'clip{i}bodyVerified', f'clip{i}dialVerified', f'clip{i}baseVerified'])
        first+=count
    if len(rows)!=first:
        raise ValueError("shot lengths do not cover file")
    out.append(f"""
def recording : List Packet := [{','.join(packets)}]
theorem complete : Covers cut recording :=
  ⟨{', '.join(proof)}, True.intro⟩
theorem projected : Projected cut recording := all_projected complete
theorem counts :
    (recording.map fun p => p.1.length).sum = 2880 ∧
    (recording.map fun p => p.2.1.length).sum = 2880 ∧
    (recording.map fun p => p.2.2.length).sum = 2880 := by
  have h := no_dropped_frames complete
  change _ = frameCount ∧ _ = frameCount ∧ _ = frameCount at h
  rw [runtime] at h
  exact h
#print axioms complete
#print axioms counts
#print axioms projected
end FilmProof
""")
    return '\n'.join(out)

def run_lean(path,log):
    start=time.monotonic()
    # Bounding parallelism caps peak memory for a long list of checkable lemmas.
    with log.open('w') as out:
        p=subprocess.run(['lake','env','lean','-j','3','-s','65536',path],cwd=ROOT,
                        stdout=out,stderr=subprocess.STDOUT,timeout=3600)
    seconds=time.monotonic()-start
    print(f'Lean replay in {seconds:.1f}s',flush=True)
    msg=log.read_text()
    if p.returncode or 'sorry' in msg or 'warning:' in msg or 'ofReduceBool' in msg:
        print(msg[:2200],file=sys.stderr)
        raise RuntimeError(f'Lean rejected the replay, see {log.name}')
    print(msg.strip())

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,default=D/'camera.bin')
    p.add_argument('--pilot',action='store_true',help='synthetic block timing test only')
    p.add_argument('--block',type=int,default=24)
    p.add_argument('--emit-only',action='store_true')
    a=p.parse_args()
    if not 1<=a.block<=90:
        raise ValueError('block size must be 1–90')
    D.mkdir(exist_ok=True)
    cfg=json.loads(subprocess.check_output([ROOT/'.lake/build/bin/emit']))
    if a.pilot:
        doc=json.loads((D/'motion.json').read_text())
        rows=synthetic(doc)
        chunks=segment(1,cfg['clips'][1],cfg,doc['reports'],rows[240:480],a.block)
        src=header(True)+chunks+'\n#print axioms clip1bodyVerified\n#print axioms clip1dialVerified\nend FilmProof\n'
        name='Pilot'
    else:
        raw=a.input.read_bytes()
        rows=camera_rows(raw)
        src=source(cfg,rows,False,a.block)
        name='Recording'
        print('camera',hashlib.sha256(raw).hexdigest(),flush=True)
    path=D/(name+'.lean')
    path.write_text(src)
    print('theorem source',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    if not a.emit_only:
        log=D/(name+'.log')
        run_lean(path,log)
        if not a.pilot:
            for ax in ('complete','counts','projected'):
                if f"'FilmProof.{ax}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in log.read_text():
                    raise RuntimeError("unexpected axiom output")
            if raw!=a.input.read_bytes():
                raise RuntimeError("camera data changed while replaying")
            print("All clips checked against the current camera words.")

if __name__=='__main__':
    main()
