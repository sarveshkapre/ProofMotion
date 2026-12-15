"""Emit proof terms from the two supplied animations without accepting code in data."""
import math,subprocess,re
from solve import *
R=pm.lean_rat

def cubic(seq):
    return '⟨'+','.join(f'⟨{R(x)},{R(y)}⟩' for x,y in seq)+'⟩'
def fmt(seq):return '['+','.join(seq)+']'
def receipts(rec):
    lines=['import ProofMotion']
    for name,c in rec.records.items():
        check(re.fullmatch('[a-z0-9_]+',name),'Invalid certificate identifier')
        pm.replay(c,c['request'])
        src=pm.theorem_file(c).replace('ProofMotion.Receipt','ProofMotion.Takes_'+name)
        lines.extend(s for s in src.splitlines() if not s.startswith('import '))
    save(D/'receipts.json',rec.records)
    (D/'Receipts.lean').write_text('\n'.join(lines)+'\n')

def fitting(s,hz):
    coeff=[s['x'],s['v']/hz,s['a']/(2*hz*hz)]
    d=math.lcm(*(x.denominator for x in coeff))
    return '⟨'+','.join(map(str,[d]+[int(f*d) for f in coeff]))+'⟩'
def drop(rec):
    raw=read(D/'before.json');fix=read(D/'after.json')
    cert=read(D/'repair.json')
    spec=read(T/'drop/physics.json');b=spec['bodies'][0]
    plan=drop_plan(spec,Recorder())
    check(cert['plan']==atom(plan) and raw['keys']==fix['keys'],'Changed poses or schedule')
    check(len(cert['patch'])==len(plan),'Expected the six measured violations')
    assess,patch=assess_drop(plan,fix,rec,'after')
    check(not patch and all(c['status']=='certified' for c in assess),'Patch failed')
    record=read(D/'drop-capture.json')
    check(record['scene_sha256']==sha(D/'Hang-Time-Comparison.blend') and record['track_sha256']==sha(D/'drop.f32'),'Stale recording')
    hz=record['cadence']
    words=list(struct.iter_unpack('<II',(D/'drop.f32').read_bytes()))
    check(len(words)==record['count']==1+Q(spec['duration'])*hz and hz==2400,'Bad cadence')
    check((D/'before.f32').read_bytes()==b''.join(struct.pack('<I',a) for a,_ in words),'Changed original')
    out=['import MotionLab.Kinematics','open ProofMotion MotionLab MotionLab.Captured','namespace HangTime',
        'set_option maxHeartbeats 48000000','set_option maxRecDepth 60000','set_option synthInstance.maxSize 4000',
        f'def floor : Rat := {R(Q(spec["floor"])+Q(b["radius"]))}',f'def e : Rat := {R(spec["rail"])}',
        f'def total : Rat := {R(spec["duration"])}',f'def tol : Rat := {R(TOL)}',
        f'def initial : AxisLaw := ⟨{R(b["position"][2])},{R(b["velocity"][2])},{R(spec["field"][2])}⟩']
    append=out.append
    tracks=[];edits=[];rows=[];claims=[];start=0
    for j,s in enumerate(plan):
        name=f's{j}'
        tracks.append(name)
        edits.append(f'edit{j}')
        dt=s['dt']
        append(f'def {name} : Flight := ⟨⟨{R(s["x"])},{R(s["v"])},{R(s["a"])}⟩,{R(dt)},{str(s["hit"]).lower()}⟩')
        orig=cubic(raw['spans'][j]['controls']);after=cubic(fix['spans'][j]['controls'])
        w=R(cert['findings'][j]['witness']['u'])
        append(f'def edit{j} : Edit := ⟨{name},{orig},{after},{w}⟩')
        append(f'theorem repaired{j} : edit{j}.Correct tol := Edit.sound (by decide +kernel)')
        append(f'def k{j} : Scale := {fitting(s,hz)}')
        append(f'theorem fit{j} : k{j}.fit {name}.law {hz} = true := by decide +kernel')
        check(dt*hz==int(dt*hz) and s['at']*hz==start,'Off-grid breakpoint')
        count=int(dt*hz)+(j+1==len(plan))
        parts=[]
        for n in range(0,count,72):
            key=f'f{j}b{n}';parts.append(key)
            ns=words[start+n:start+min(n+72,count)]
            append(f'def {key} : List Nat := '+fmt([str(x[1]) for x in ns]))
            append(f'theorem {key}ok : All 1000000 {name}.law {hz} {n} {key} :=\n'
                   f'  Captured.sound (by decide) fit{j} (by decide +kernel)')
        stop=start+count;start=stop
        row=f'row{j}';rows.append(row)
        append(f'def {row} : List Nat := '+' ++ '.join(parts))
        append(f'theorem row{j}ok : All 1000000 {name}.law {hz} 0 {row} := by')
        append(f'  unfold {row}')
        # The ++ notation is left associative. Peel the last block first.
        for key in reversed(parts[1:]):
            append(f'  refine Captured.append ?_ {key}ok')
        append(f'  exact {parts[0]}ok')
        claims.extend(['by decide +kernel',f'row{j}ok'])
    check(start==len(words),'Incorrect number of rows')
    append('def flights : List Flight := '+fmt(tracks))
    append('def changes : List Edit := '+fmt(edits))
    append('def captured : List (List Nat) := '+fmt(rows))
    append('theorem path : Flight.Follows floor e initial flights total := Flight.follows (by decide +kernel)')
    append('theorem connected : changes.map Edit.flight = flights := rfl')
    append('theorem preserved : ∀ p ∈ changes, p.Correct tol := by\n  simp only [changes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const, and_true]\n  exact ⟨'+','.join(f'repaired{i}' for i in range(len(plan)))+', fun _ => True.intro⟩')
    append('theorem reading : Whole 1000000 2400 flights captured :=\n  ⟨'+', '.join(claims+['True.intro'])+'⟩')
    append('theorem counts : (captured.map List.length).sum = 6217 := by decide +kernel')
    append('theorem half_metre : edit0.before.error edit0.flight.law edit0.witness < -1/2 := by decide +kernel')
    append('theorem dynamics : ∀ p ∈ changes, Kinematics.Motion p (5/1000000) (15/1000000) :=\n  Kinematics.checked (by decide +kernel)')
    append('theorem first_speed : edit0.flight.incoming = -3924/625 ∧ edit0.flight.out e = 2943/625 := by decide +kernel')
    for k in ['path','connected','preserved','reading','counts','half_metre','dynamics','first_speed']:append('#print axioms '+k)
    append('end HangTime')
    (D/'HangTime.lean').write_text('\n'.join(out)+'\n')
    return assess

def run_lean(label,expected=()):
    f=D/(label+'.lean');log=D/(label+'.log')
    with log.open('w') as dest:
        p=subprocess.run(['lake','env','lean','-j','3','-s','65536',f],cwd=E,stdout=dest,stderr=subprocess.STDOUT,timeout=2700)
    text=log.read_text()
    if p.returncode or not text or any(s in text for s in ['sorryAx','warning:','error:','ofReduceBool']):
        raise RuntimeError('Proof check failed. See '+log.name)
    for ln in text.splitlines():
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",ln)
        check(m and (m[2] is None or set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'}),'Unexpected output '+ln[:120])
    for name in expected: check("'"+name+"' " in text,'Missing theorem '+name)
    print(label,sha(f),len(text.splitlines()),'axiom reports',flush=True)
def main():
    rec=detect()
    results=drop(rec)
    print('Saved controls, largest certified bound in metres',max(float(Q(c['bound_m'])) for c in results))
    receipts(rec)
    run_lean('Receipts',[f'ProofMotion.Takes_{n}.{k}' for n in rec.records for k in ['checked','continuous']])
    run_lean('HangTime',['HangTime.'+n for n in ['path','connected','preserved','reading','counts','half_metre','dynamics','first_speed']])
if __name__=='__main__':main()
