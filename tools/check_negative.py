#!/usr/bin/env python3
"""Negative controls, including an intentionally bypassed host-side comparison.

Lean must reject the changed numbers at a decision, independent of the normal
receipt hash check and the Python floating-point preflight. Uses no input code.
"""
from pathlib import Path
import struct,subprocess,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import pm
from tools import track
from tools.tape_codegen import pack

def fail_at_decision(title,src):
    path=ROOT/'build'/f'Reject{title}.lean'
    path.parent.mkdir(exist_ok=True)
    path.write_text(src)
    p=subprocess.run(['lake','env','lean','-s','65536',path],cwd=ROOT,timeout=330,
                     text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (ROOT/'build'/f'Reject{title}.txt').write_text(p.stdout)
    if title=='UnsafeAsSafe':
        evidence=[s for s in p.stdout.splitlines() if s.startswith("'ProofMotion.Receipt.conflict'")]
        match=(len(evidence)==1 and 'sorry' not in evidence[0] and
               ('depends on axioms: [propext]' in evidence[0] or 'does not depend on any axioms' in evidence[0])
               and 'w.safe = true' in p.stdout)
    else:
        match=('replay 10000000 observedTick observedTracks 0 observedPart0 = true' in p.stdout
               and 'is false' in p.stdout)
    if p.returncode==0 or "tactic 'decide'" not in p.stdout or not match or 'error:' not in p.stdout:
        sys.exit(f'{title} did not fail for the expected reason\n{p.stdout[:800]}')
    print('Rejected by kernel reduction:',title)

def main():
    cert=pm.receipt(pm.load(ROOT/'examples/crossing.json'))
    cert['answer']['safe']=True
    # Require a kernel-checked proof of the complement as well as the
    # rejection of the forged claim, even if the diagnostic says "stuck".
    src=pm.theorem_file(cert).replace('theorem checked :',
        'theorem conflict : w.safe = false := by decide +kernel\n#print axioms conflict\ntheorem checked :')
    fail_at_decision('UnsafeAsSafe',src)
    req=pm.load(ROOT/'examples/tilted.json')
    spec,answer,rows=track.evaluate({**req,'count':3})
    raw=bytearray(track.serialize(rows))
    stride=12*len(rows[0])
    struct.pack_into('<f',raw,stride+8,2.0)
    words=[pack(raw[i:i+stride]) for i in range(0,len(raw),stride)]
    fail_at_decision('WrongHeight',track.theorem(spec,answer,words,track.LIMIT))

if __name__=='__main__': main()
