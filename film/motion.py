"""Generate the complete shoot from Lean. No Python kinematic keyframes."""
from pathlib import Path
from fractions import Fraction as F
import json, math, subprocess, sys, hashlib
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import pm
D=ROOT/'build'
D.mkdir(exist_ok=True)

def native():
    return json.loads(subprocess.check_output([ROOT/'.lake/build/bin/emit'],cwd=ROOT))

def encode(v):
    return (pm.compact(v)+'\n').encode()

def generate():
    data=native()
    expected=sum(c["count"] for c in data["clips"])
    assert data['count']==expected and expected==2880 and data['fps']==30
    outcomes={}
    for name in ('control','changed','restored','gauge_control','gauge_changed','gauge_restored'):
        outcomes[name]=pm.execute(['guides',data[name]])
        assert outcomes[name]["safe"], (name,outcomes[name])
        if not name.startswith('gauge_'):
            req=pm.load(ROOT/f'examples/{name}.json')
            assert pm.wire(req)==['guides',data[name]]
            assert pm.load(ROOT/f'artifacts/{name}.receipt.json')==pm.receipt(req)
    assert set(outcomes['changed']['events_s'])=={data['early'],data['late']}
    assert pm.execute(['retime',data['changed'],data['early']])["system"]==data['restored']
    records=[]
    for ci,clip in enumerate(data['clips']):
        name=clip['take']
        req=lambda w: ['frames',data[w],*clip['clock'],str(clip['count'])]
        block=pm.execute(req(name))
        dials=pm.execute(req('gauge_'+name))
        assert block["s"]==dials["s"]
        for i,(s,p,d) in enumerate(zip(block['s'],block['positions'],dials['positions'],strict=True)):
            assert len(p)==5 and len(d)==2
            assert d[0][:2]==['0','0'] and d[1][:2]==['0','1']
            records.append([ci,i,s,p,d])
    assert len(records)==expected
    document=dict(format='proofmotion/shot/1',setup=data,reports=outcomes,records=records)
    (D/'motion.json').write_bytes(encode(document))
    (D/'setups.json').write_bytes(encode(data))
    print('Native Lean frames', len(records),'sha256',hashlib.sha256(encode(document)).hexdigest())
    return document

def verify(doc):
    """Independent full-fraction check of time, motion, ring geometry and cuts."""
    cfg=doc['setup']
    e0,e1=map(F,(cfg['early'],cfg['late']))
    count=0
    for index,(j,i,s,xyz,d) in enumerate(doc['records']):
        shot=cfg['clips'][j]
        u,o,b=map(F,shot['clock'])
        assert s==str(u*(o+b*i)**2)
        key=F(s)
        assert index==sum(x['count'] for x in cfg['clips'][:j])+i
        name=shot['take']
        g,parts=cfg[name]
        assert g==['0','0','-981/100']
        for k,((p,q,r),row) in enumerate(zip(parts,xyz,strict=True)):
            x,y,z=map(F,p)
            assert F(r)==F(61,1000) and q==['0',p[1],'0']
            accel=F(981,100)*z/(x*x+z*z)
            # Each acceleration is the projection of g on that guide.
            frac=max(0,1-key*accel/2)
            X,Y,Z=map(F,row)
            assert (X,Y,Z)==(x*frac,y,z*frac)
            e=e1 if k==0 and name=='changed' else e0
            rad=F(d[int(k==0)][2])
            assert rad==max(0,F(981,400)*(e-key))
            assert X*X+(Z-rad)**2==rad*rad
            if key<e0 and name=='changed':
                assert F(d[1][2])-F(d[0][2])==F(33,320)
            count+=1
    def stops(f):
        return [k for k,(x,_,z) in enumerate(doc['records'][f][3]) if F(x)==F(z)==0]
    for f,expected in [(389,[]),(390,range(5)),(1739,[]),(1740,range(1,5)),(1860,range(1,5)),
                       (1905,range(1,5)),(1906,range(5)),(2119,[]),(2120,range(1,5)),
                       (2121,range(5)),(2699,[]),(2700,range(5))]:
        assert stops(f)==list(expected),(f,stops(f))
    print('Exact orbital checks',count,'positions and',len(doc['records'])*2,'radii')
    print('At four',doc['records'][1740][3][0],'restored',cfg['restored'][1][0][0])

if __name__=='__main__': verify(generate())
