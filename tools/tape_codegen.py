"""Untrusted preparer for ProofMotion.Tape. Kernels recheck coefficients."""
from fractions import Fraction as F
import math

def pack(payload):
    """Only raw triples of little-endian binary32 components."""
    if not payload or len(payload)%12:
        raise ValueError("bad tape row")
    return int.from_bytes(payload+b'\x01','little')

def unpack(code, count):
    b=code.to_bytes(count*12+1,'little')
    if b[-1]!=1:
        raise ValueError("invalid length marker")
    return b[:-1]

def plans(system, events, clock):
    k,a,b=map(F,clock)
    coefs=[k*a*a,2*k*a*b,k*b*b]
    finish=list(map(F,events))
    D=math.lcm(*(f.denominator for f in coefs+finish))
    def as_nat(x):
        if x<0 or F(x).denominator!=1:
            raise ValueError("bad clock")
        return str(int(x))
    tick='⟨'+','.join(as_nat(v) for v in [D]+[D*x for x in coefs])+'⟩'
    tracks=[]
    for (p,q,_),e in zip(system[1],finish,strict=True):
        d=math.lcm(*(F(v).denominator for v in p+q))
        def point(vs):
            return '⟨'+','.join(str(int(F(x)*d)) for x in vs)+'⟩'
        tracks.append(f"⟨{as_nat(e*D)},{d},{point(p)},{point(q)}⟩")
    return tick,'['+','.join(tracks)+']'

def grouped(xs, combine):
    if len(xs)==1:
        return xs[0]
    m=len(xs)//2
    return combine(grouped(xs[:m],combine),grouped(xs[m:],combine))

def render_strip(k,world,times,size,clock,tick,tracks,words,block,safety,precision=10_000_000):
    """Source generator for a typed strip. Identifiers and syntax must be internal constants.
    Only natural numbers from checked chunks are allowed as external input.
    """
    defs=[]
    n=len(words)
    if n==0 or not 1<=block<=90 or any(type(w) is not int or w<0 for w in words):
        raise ValueError("empty or invalid strip")
    constant=F(clock[2])==0 and len(set(words))==1
    if constant:
        words=words[:1]
    defs.append(f"""
def {k}Tick : Tick := {tick}
def {k}Tracks : List Track := {tracks}
theorem {k}Clock : {k}Tick.valid {times} = true := by decide +kernel
theorem {k}Data : validate {world}.field {k}Tick.d {k}Tracks {world}.guides = true :=
  by decide +kernel""")
    names=[]
    for j in range(0,len(words),block):
        local=f"{k}Part{j}"
        part=words[j:j+block]
        names.append(local)
        defs.append(f"""
def {local} : List Nat := {part}
theorem {local}Ok : Matches {precision} {world} {times} {j} {local} :=
  replay_sound (k:={k}Tick) (vs:={k}Tracks) (by decide) {k}Clock {k}Data
    (by decide +kernel)""")
    if constant:
        data=f'List.replicate {n} {words[0]}'
        proof=f'ProofMotion.Tape.constant (p:={words[0]}) {names[0]}Ok (by decide +kernel) {n}'
    else:
        data=grouped(names,lambda a,b:f'({a} ++ {b})')
        proof=grouped([z+'Ok' for z in names],lambda a,b:f'(ProofMotion.Tape.join {a} {b})')
    defs.append(f"""
def {k} : List Nat := {data}
theorem {k}Verified : Strip {precision} {world} {times} {size} {k} where
  certified := {safety}
  unit := by decide +kernel
  offset := by decide +kernel
  step := by decide +kernel
  length := by decide +kernel
  fidelity := {proof}
""")
    return '\n'.join(defs)
