#!/usr/bin/env python3
"""ProofMotion. Named, exact data in and out. Python standard library only."""
from __future__ import annotations
from fractions import Fraction as Q
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent
BIN = ROOT / ".lake" / "build" / "bin" / "proofmotion"
FORMAT = "proofmotion/guides/1"
ANSWER = "proofmotion/answer/1"
MAX_BYTES = 4 * 1024 * 1024

class Invalid(ValueError):
    pass

def check(ok, message):
    if not ok:
        raise Invalid(message)

def reject(value):
    raise Invalid(f"write real values as exact strings, not bare JSON floats ({value!s:.30s})")

def unique_pairs(xs):
    obj = {}
    for k, v in xs:
        check(k not in obj, f"duplicate key {k[:50]!r}")
        obj[k] = v
    return obj

def parse(data):
    check(len(data) <= MAX_BYTES, "input exceeds 4 MiB")
    return json.loads(data, object_pairs_hook=unique_pairs, parse_float=reject, parse_constant=reject)

def load(path):
    if str(path) == "-":
        return parse(sys.stdin.buffer.read(MAX_BYTES+1))
    with Path(path).open("rb") as f:
        return parse(f.read(MAX_BYTES+1))

def compact(v):
    return json.dumps(v, ensure_ascii=True, sort_keys=True, separators=(",",":"), allow_nan=False)

def digest(value):
    return hashlib.sha256(compact(value).encode()).hexdigest()

def fields(x, names):
    check(type(x) is dict, "expected a JSON object")
    required = names.split()
    diff = set(x) ^ set(required)
    check(not diff, "missing or unexpected field(s) " + str(sorted(diff))[:160])
    return [x[k] for k in required]

def array(x, size=None):
    check(type(x) is list and (size is None or len(x)==size), f"expected array of {size or 'variable'} items")
    return x

def rat(x):
    if type(x) in (int,Q):
        x = str(x)
    check(type(x) is str and len(x) <= 256 and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*|\.[0-9]+)?", x),
          "expected an integer, an exact decimal string, or a fraction with positive denominator (≤256 characters)")
    return str(Q(x))

def natural(x):
    check(type(x) is int and 0 <= x <= 250000, "expected nonnegative integer within budget")
    return str(x)

def vector(x):
    return [rat(v) for v in array(x,3)]

def state(x):
    return [vector(v) for v in fields(x,"position velocity")]

def guide(x):
    a,b,r = fields(x,"start stop radius")
    return [vector(a),vector(b),rat(r)]

def surface(x):
    return [vector(a) for a in array(x,3)]

def pose(x):
    return [vector(v) for v in fields(x,"normal_a normal_b offset")]

def world(x):
    g, bodies = fields(x,"field guides")
    return [vector(g), [guide(b) for b in array(bodies)]]

def named(w):
    field, guides = array(w,2)
    return {"field":field,"guides":[dict(start=a,stop=b,radius=r) for a,b,r in guides]}

def controls(x):
    if x is None: return None
    return [[rat(t),rat(v)] for t,v in (array(k,2) for k in array(x,4))]

def times(x):
    return [rat(t) for t in array(x)]

OPS = {
    "curve": ("position velocity acceleration duration tolerance controls", (rat,rat,rat,rat,rat,controls)),
    "grid": ("event_s rate", (rat,natural)),
    "guides": ("scene", (world,)),
    "retime": ("scene finish_s", (world,rat)),
    "pose": ("scene pose", (world,pose)),
    "at": ("scene times_s", (world,times)),
    "frames": ("scene unit_s offset step count", (world,rat,rat,rat,natural)),
    "step": ("body field time", (state,vector,rat)),
    "balls": ("a b field_a field_b radius_a radius_b duration depth",
              (state,state,vector,vector,rat,rat,rat,natural)),
    "arc": ("points radius depth", (surface,rat,natural)),
    "isolate": ("a b field_a field_b radius_a radius_b duration bits",
                (state,state,vector,vector,rat,rat,rat,natural)),
    "arc_first": ("points radius bits", (surface,rat,natural)),
    "impact": ("velocity_a velocity_b mass_a mass_b normal restitution",
               (vector,vector,rat,rat,vector,rat)),
    "bounce": ("a b field radius_a radius_b mass_a mass_b restitution time",
               (state,state,vector,rat,rat,rat,rat,rat,rat)),
    "ray": ("a b c origin direction", (vector,)*5),
    "segment": ("start end point", (vector,)*3),
    "orient": ("a b c d", (vector,)*4)
}

def wire(x):
    op = x.get("op") if type(x) is dict else None
    check(type(op) is str and op in OPS, "unknown operation")
    keys, parsers = OPS[op]
    values = fields(x,"op "+keys)[1:]
    return [op]+[f(v) for f,v in zip(parsers,values,strict=True)]

def execute(req):
    check(BIN.is_file(),"build from a local working copy with lake build first")
    line = compact(req)+"\n"
    check(len(line) <= MAX_BYTES,"request exceeds the wire budget")
    p = subprocess.run([str(BIN)],input=line,text=True,capture_output=True,cwd=ROOT,timeout=90)
    check(p.returncode==0, p.stderr.strip()[:500] or "engine returned no answer")
    return json.loads(p.stdout)

def run(x):
    request = wire(x)
    out = execute(request)
    if x["op"] in ("pose","retime"):
        out["scene"] = named(out.pop("system"))
    return out

def receipt(x):
    answer=run(x)
    payload = {"format":FORMAT if x["op"]=="guides" else ANSWER,"request":x,"answer":answer}
    cert = {**payload,"sha256":digest(payload)}
    check(len(json.dumps(cert,indent=2,sort_keys=True))+1<=MAX_BYTES,
          "receipt exceeds 4 MiB, use a smaller request or tools/track.py")
    return cert

def lean_rat(x):
    # Only reduced integers and denominators ever enter a Lean term.
    # Computed numerators may be longer than the 256-character input budget.
    if type(x) is str and len(x)<=4096 and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?",x):
        r=Q(x)
    elif type(x) is Q:
        r=x
    else:
        r=Q(rat(x))
    return f"({r.numerator}/{r.denominator} : Rat)"

def lean_vec(p):
    return "⟨"+",".join(map(lean_rat,array(p,3)))+"⟩"

def lean_list(xs):
    return "["+",".join(xs)+"]"

def lean_bool(x):
    check(type(x) is bool,"expected truth value")
    return "true" if x else "false"

def theorem_file(cert):
    """Called after exact replay. Never parse user-provided theorem source."""
    req=wire(cert["request"])
    ans=cert["answer"]
    if req[0]!="guides":
        from tools.claims import claim
        return claim(req,ans)
    return guide_file(req[1],ans)

def guide_file(scene,ans,derivation=""):
    g,bodies=scene
    check(0<len(bodies)<=12, "kernel receipt budget is 1–12 guides")
    guides=lean_list(f"⟨{lean_vec(a)},{lean_vec(b)},{lean_rat(r)}⟩" for a,b,r in bodies)
    exact=lean_list(map(lean_rat,ans["events_s"]))
    acc=lean_list(map(lean_vec,ans["accelerations"]))
    measures=[]
    for item in ans["pairs"]:
        i,j=item["pair"]
        check(type(i) is int and type(j) is int and 0<=i<j<len(bodies),"invalid pair")
        first=item["first_s"]
        root="none" if first is None else "some ⟨"+lean_rat(first["offset"])+","+lean_rat(first["radicand"])+"⟩"
        measures.append(f"({i},{j},{lean_rat(item['minimum2'])},{lean_rat(item['closest_s'])},{root},{lean_bool(item['clear'])})")
    statement="w.Certified" if ans["safe"] else "¬ w.Certified"
    proof="(System.safe_iff w).mp checked.2.1" if ans["safe"] else "fun h => Bool.noConfusion (checked.2.1.symm.trans ((System.safe_iff w).mpr h))"
    return f"""import ProofMotion.First
import ProofMotion.Clock
import ProofMotion.Transforms
import ProofMotion.DesignProof
namespace ProofMotion.Receipt
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 32000000
def w : ProofMotion.System := ⟨{lean_vec(g)},{guides}⟩
{derivation}
abbrev Pair := Nat × Nat × Rat × Rat × Option Surd × Bool
def pairs (g : Q3) : List Guide → Nat → List Pair
  | [],_ => []
  | a::xs,i => (xs.enumFrom (i+1)).map (fun (j,b) =>
      (i,j,a.minDist2 b g,a.closestSqTime b g,a.firstSq b g,a.clear b g)) ++ pairs g xs (i+1)
theorem checked : w.valid = true ∧ w.safe = {lean_bool(ans['safe'])} ∧
    w.lastEvent = {lean_rat(ans['finish_s'])} ∧ w.allAt w.lastEvent = {lean_bool(ans['tied'])} ∧
    w.guides.map (fun a => a.event w.field) = {exact} ∧
    w.guides.map (fun a => V3.scale 2 (a.rate w.field)) = {acc} ∧
    pairs w.field w.guides 0 = {lean_list(measures)} := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
theorem continuous : {statement} := {proof}
#print axioms checked
#print axioms continuous
end ProofMotion.Receipt
"""

def audit_messages(s,ns):
    seen=set()
    for line in s.splitlines():
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
        if m is None or not m.group(1).startswith(ns+"."): return False
        if m.group(2) and set(m.group(2).split(", "))-{"propext","Quot.sound","Classical.choice"}:
            return False
        seen.add(m.group(1))
    return {ns+".checked",ns+".continuous"}<=seen

def kernel_check(source):
    build=ROOT/"build"
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        f=Path(tmp)/"Receipt.lean"
        f.write_text(source)
        proc=subprocess.run(["lake","env","lean","-s","65536",str(f)],cwd=ROOT,text=True,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=360)
        s=proc.stdout
        check(proc.returncode==0 and audit_messages(s,"ProofMotion.Receipt"),
              "Lean did not confirm receipt\n"+s[-2200:])
        return s.strip()

def replay(cert, reference=None, kernel=False):
    version,request,answer,sha=fields(cert,"format request answer sha256")
    check(version in (FORMAT,ANSWER),"wrong receipt format")
    if reference is not None:
        check(compact(request)==compact(reference),"input mismatch")
    payload={"format":version,"request":request,"answer":answer}
    check(sha==digest(payload),"receipt digest mismatch")
    fresh=receipt(request)
    check(compact(fresh)==compact(cert),"receipt disagrees with exact recomputation")
    out={"matched":True,"op":request["op"],"sha256":sha,"kernel":False}
    if type(answer) is dict:
        report=answer.get("report",answer)
        if "safe" in report: out["safe"]=report["safe"]
        if "status" in report: out["status"]=report["status"]
        if "verdict" in report: out["status"]=report["verdict"]["status"]
    if kernel:
        out.update(kernel=True,evidence=kernel_check(theorem_file(fresh)))
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__)
    modes=p.add_subparsers(dest="cmd",required=True)
    for mode in ("run","seal","replay","theorem"):
        s=modes.add_parser(mode)
        s.add_argument("file",help="JSON file, or - for stdin")
        if mode in ("replay","theorem"):
            s.add_argument("--against",required=True,help="intended input JSON")
        if mode=="replay":
            s.add_argument("--kernel",action="store_true",help="also check the reconstructed theorem in Lean")
    args=p.parse_args()
    x=load(args.file)
    if args.cmd=="run":
        result=run(x)
    elif args.cmd=="seal":
        result=receipt(x)
    else:
        result=replay(x,load(args.against),getattr(args,"kernel",False))
        if args.cmd=="theorem":
            print(theorem_file(x),end="")
            return
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=="__main__":
    try:
        main()
    except (ValueError,TypeError,KeyError,RecursionError,OverflowError,OSError,subprocess.TimeoutExpired) as err:
        sys.exit("proofmotion: "+str(err)[:2300])
