#!/usr/bin/env python3
"""Batch-test every typed receipt template, including adverse verdicts."""
import json,sys,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import pm

def requests():
    example=lambda f:pm.load(ROOT/f'examples/{f}.json')
    world=example('tilted')['scene']
    yield example('crossing')
    c=dict(op='curve',position=1,velocity=0,acceleration=-2,duration=1,tolerance=0,controls=None)
    yield c
    yield {**c,'controls':[[0,1],['1/3',1],['2/3',0],[1,0]]}
    yield {**c,'controls':[[0,1],['1/3',1],['2/3',0],[1,0]],'tolerance':'3/10'}
    yield dict(op='guides',scene=world)
    yield dict(op='grid',event_s='1/4',rate=1)
    yield dict(op='grid',event_s=0,rate=24)
    yield dict(op='grid',event_s='400/981',rate=48000)
    yield dict(op='at',scene=world,times_s=[0,'3/5',1])
    yield dict(op='retime',scene=world,finish_s='5/9')
    yield dict(op='pose',scene=world,pose=dict(normal_a=[1,0,1],normal_b=[2,-1,1],offset=[-3,4,2]))
    yield {**example('tilted'),'count':4}
    yield dict(op='step',body=example('elastic')['a'],field=[0,1,-4],time='5/8')
    yield example('elastic')
    yield dict(op='impact',velocity_a=[2,3,0],velocity_b=[-1,4,0],normal=[-7,0,0],mass_a=2,
               mass_b=3,restitution='1/4')
    yield dict(op='orient',a=[0,0,0],b=[0,1,0],c=[1,0,0],d=[0,0,1])
    yield dict(op='segment',start=[0,0,0],end=[1,1,1],point=[2,0,0])
    ray=dict(op='ray',a=[0,0,0],b=[1,0,0],c=[0,1,0],origin=[0,0,1],direction=[0,0,-2])
    yield ray
    yield {**ray,'origin':[2,1,1]}
    yield {**ray,'direction':[0,1,0]}
    yield {**ray,'c':[0,0,0]}
    arc=dict(op='arc',points=[[-1,0,0],['1/2',0,0],[2,0,0]],radius=0,depth=2)
    yield arc
    yield {**arc,'radius':'3/5'}
    yield dict(op='arc_first',points=arc['points'],radius=0,bits=8)
    yield example('flyby')
    ball={**example('graze'),'op':'balls','depth':3}
    del ball['bits']
    yield ball
    yield {**ball,'field_a':[0,0,0],'a':dict(position=[-1,1,0],velocity=[2,0,0])}
    yield {**example('graze'),'bits':9}
    yield {**example('graze'),'bits':4,'radius_b':'1/4'}
    yield {**example('graze'),'bits':2,'radius_b':'499999/1000000'}

def main():
    dest=ROOT/'build'
    dest.mkdir(exist_ok=True)
    seen=set();expected=[]
    lines=['import ProofMotion']
    for i,req in enumerate(requests()):
        label=f"ProofMotion.Case{i}_{req['op']}"
        cert=pm.receipt(req)
        pm.replay(cert,req)
        source=pm.theorem_file(cert).replace('ProofMotion.Receipt',label)
        seen.add(req['op'])
        expected.append(label)
        lines.extend(line for line in source.splitlines() if not line.startswith('import '))
    if seen!=set(pm.OPS): raise ValueError("incomplete test suite")
    src=dest/'ReceiptTests.lean'
    src.write_text('\n'.join(lines)+'\n')
    log=dest/'receipt-tests.log'
    with log.open('w') as f:
        p=subprocess.run(['lake','env','lean','-j','3','-s','65536',src],cwd=ROOT,
                         stdout=f,stderr=subprocess.STDOUT,timeout=1500)
    output=log.read_text()
    if p.returncode or 'sorryAx' in output or 'warning:' in output:
        sys.exit(f'failed. Inspect {log.name}')
    for name in expected:
        matched='\n'.join(line for line in output.splitlines() if line.startswith("'"+name+"."))
        if not pm.audit_messages(matched,name):
            sys.exit('unexpected axiom set in '+name)
    print(f'Kernel checked {len(expected)} receipts across {len(seen)} operations.')
if __name__=='__main__': main()
