"""An independent rational oracle for every entry produced by tools/Catalog.lean."""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from pathlib import Path
import json, re

ROOT = Path(__file__).resolve().parents[1]
reference = json.loads((ROOT / "evidence/catalog.json").read_text())
assert __debug__, "Run with normal assertions"
assert reference['engine'] == 'ProofMotion 0.1.0'
assert reference['field'] == ['981/100','81/50','371/100']
assert reference['rates'] == [2,4,8,12,24,30,60,120,240,1000]
assert len(reference['guides']) == 201 and len(reference['targets']) == 101
field, bodies = reference['start']
assert field == ['0','0','-981/100'] and len(bodies) == 5
# Use vertical drop and projected rail length to derive each travel time.
def travel(x,h,g):
    return 2*(x*x+h*h)/(h*g)
for ((x,y,h),(u,v,z),r) in bodies:
    assert y==v and F(u)==F(z)==0 and F(r)==F(61,1000)
    assert F(x)**2 + (F(h)-1)**2 == 1
for one,two in combinations(bodies,2):
    # Rail planes alone suffice for clearance throughout each motion.
    assert abs(F(one[0][1])-F(two[0][1])) > F(one[2])+F(two[2])
assert bodies[0][0] == ['-4/5','-14/25','2/5']
n=0
for mm, (start, solved_x, solved_h, events) in enumerate(reference['guides'],-100):
    h=F(2,5)
    x=F(-4,5)+F(mm,1000)
    rx,rh=F(solved_x),F(solved_h)
    assert x==F(start) and rh>0 and rx*h==rh*x and rx**2+(rh-1)**2==1
    assert len(events)==3
    for (ts,tb,clear), gravity in zip(events,reference['field']):
        g=F(gravity)
        assert clear is True
        assert F(tb)==travel(x,h,g)
        assert F(ts)==travel(rx,rh,g)==4/g
        assert all(travel(F(p[0]),F(p[2]),g)==F(ts) for p,_,_ in bodies)
        assert (F(tb)==F(ts))==(mm==0) and (F(tb)>F(ts))==(mm<0)
        n+=1
assert n==603

m=0
for cm,(s,rows) in enumerate(reference['targets'],-50):
    t2=(1+F(cm,100))/2
    assert F(s)==t2
    assert len(rows)==len(reference['rates'])
    for hz,(before,after,nearest,k,px) in zip(reference['rates'],rows):
        pos=t2*hz*hz
        low=isqrt(pos.numerator//pos.denominator)
        assert low**2<=pos<(low+1)**2
        assert before==low and after==low+int(low**2!=pos)
        assert nearest==low+int((2*low+1)**2<=4*pos)
        assert (before==after)==(F(nearest,hz)**2==t2)
        if cm==0: assert before!=after
        # Exhaustive valid frame interval in the travel range of the gold ball.
        assert hz<=2*k and 4*k*k<=3*hz*hz
        assert F(px)==2*F(k,hz)**2-1
        if nearest!=k:
            assert 2*nearest<hz or 4*nearest**2>3*hz**2
            assert abs(nearest-k)==1
        m+=1
assert m==1010
b=reference['graze']
assert b['status']=='bracket'
lo,hi=map(F,(b['lower'],b['upper']))
assert 0<lo<hi and lo**2<F(1,2)<hi**2 and hi-lo<=F(1,2**40)
# Sanity checks on the saved transcript. Re-run tools/recheck.sh to recheck Lean.
proof=(ROOT/'tools/Verify.lean').read_text()
log=(ROOT/'evidence/Verify.log').read_text().splitlines()
names=re.findall(r'^#print axioms ([\w.]+)$',proof,re.MULTILINE)
assert len(names)==len(log)==18
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',proof)
for name,line in zip(names,log):
    name=name if '.' in name else 'Exhibit.'+name
    assert line==f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
print(f"Exact rational checks passed for {n} races plus their repairs and {m} camera settings.")
print(f"40-bit graze bracket verified. The saved log matches the {len(names)} requested declarations.")
