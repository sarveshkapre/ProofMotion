import ProofMotion.Isolate
import ProofMotion.Cubic
import ProofMotion.Grid
import ProofMotion.Entry
import ProofMotion.Design
import ProofMotion.Frame
import Lean.Data.Json

/-! Minimal wire format for native evaluation. The public named JSON schema
in pm.py converts values to fixed-arity vectors of rational strings.
No evaluation of user-provided code. -/
namespace ProofMotion.Wire
open Lean (Json toJson)
open V3
abbrev E := Except String

def rat (j : Json) : E Rat := do
  let s ← j.getStr?
  if s.length > 513 then throw "rational out of range"
  let (num,den) ← match s.splitOn "/" with
    | [n,d] => pure (n,d)
    | [n] => pure (n,"1")
    | _ => throw "expected p/q"
  let some n := num.toInt? | throw "invalid numerator"
  let some d := den.toNat? | throw "invalid denominator"
  if d == 0 then throw "denominator must be positive"
  return mkRat n d

def nat (j : Json) (cap : Nat) : E Nat := do
  let some n := (← j.getStr?).toNat? | throw "expected natural number"
  if n > cap then throw "request exceeds size limit"
  return n

def items (j : Json) : E (List Json) := return (← j.getArr?).toList
def vec (j : Json) : E Q3 := do
  let [x,y,z] ← items j | throw "expected three coordinates"
  return ⟨← rat x,← rat y,← rat z⟩
def state (j : Json) : E State := do
  let [p,v] ← items j | throw "expected position and velocity"
  return ⟨← vec p,← vec v⟩
def guide (j : Json) : E Guide := do
  let [p,q,r] ← items j | throw "expected start, stop, radius"
  return ⟨← vec p,← vec q,← rat r⟩
def system (j : Json) : E ProofMotion.System := do
  let [g,xs] ← items j | throw "expected field and guide list"
  let as ← items xs
  if as.length > 128 then throw "at most 128 guides"
  let w : ProofMotion.System := ⟨← vec g,← as.mapM guide⟩
  if !w.valid then throw "empty system or invalid guide (check delta, field direction and radius)"
  return w
def pose (j : Json) : E Pose := do
  let [n,m,o] ← items j | throw "expected two normals and translation"
  let p : Pose := ⟨← vec n,← vec m,← vec o⟩
  if !p.valid then throw "zero mirror normal"
  return p
def arc (j : Json) : E Arc := do
  let [a,b,c] ← items j | throw "expected three control points"
  return ⟨← vec a,← vec b,← vec c⟩
def radius (j : Json) : E Rat := do
  let r ← rat j
  if r < 0 then throw "negative radius"
  return r
def duration (j : Json) : E Rat := do
  let t ← rat j
  if t ≤ 0 then throw "duration must be positive"
  return t

def q (s : Rat) : Json := .str (toString s)
def xyz (v : Q3) : Json := .arr #[q v.x,q v.y,q v.z]
def many {α : Type} (f : α → Json) (xs : List α) : Json := .arr (xs.map f).toArray
def encGuide (a : Guide) : Json := .arr #[xyz a.start,xyz a.stop,q a.radius]
def enc (w : ProofMotion.System) : Json := .arr #[xyz w.field,many encGuide w.guides]
def obj := Json.mkObj

def root : Option Surd → Json
  | none => .null
  | some r => obj [("offset",q r.offset),("radicand",q r.radicand)]
def result : Verdict → Json
  | .clear => obj [("status",.str "clear")]
  | .unknown => obj [("status",.str "unresolved")]
  | .contact s => obj [("status",.str "contact"),("fraction",q s)]
def enclosure (dt : Rat) : Enclosure → Json
  | .unresolved => obj [("status",.str "unresolved")]
  | .clear => obj [("status",.str "clear")]
  | .bracket l h => obj [("status",.str "bracket"),("lower",q (l*dt)),("upper",q (h*dt))]

def response (c : Impact) : Json :=
  obj [("out_a",xyz c.outA),("out_b",xyz c.outB),("impulse",xyz c.impulse),
       ("loss",q c.lost),("energy_before",q (c.kinetic c.va c.vb)),
       ("energy_after",q (c.kinetic c.outA c.outB)),("normal",xyz c.normal)]

def pair (g : Q3) (a b : Guide) (i j : Nat) : Json :=
  obj [("pair",.arr #[toJson i,toJson j]),("clear",.bool (a.clear b g)),
    ("minimum2",q (a.minDist2 b g)),("closest_s",q (a.closestSqTime b g)),
    ("first_s",root (a.firstSq b g))]
def pairs (g : Q3) : List Guide → Nat → List Json
  | [],_ => []
  | a::xs,i => (xs.enumFrom (i+1)).map (fun (j,b) => pair g a b i j) ++ pairs g xs (i+1)

def report (w : ProofMotion.System) : Json :=
  obj [("safe",.bool w.safe),("finish_s",q w.lastEvent),("tied",.bool (w.allAt w.lastEvent)),
       ("events_s",many (fun a => q (a.event w.field)) w.guides),
       ("accelerations",many (fun a => xyz (scale 2 (a.rate w.field))) w.guides),
       ("pairs",.arr (pairs w.field w.guides 0).toArray)]
def design (w : ProofMotion.System) : Json := obj [("system",enc w),("report",report w)]

def track (w : ProofMotion.System) (c : Clock) (n : Nat) : Json :=
  obj [("s",many (fun i => q (c.stamp i)) (List.range n)),
       ("positions",many (many xyz) (c.frames w n))]

def key (j : Json) : E Key := do
  let [t,x] ← items j | throw "expected [time, value]"
  return ⟨← rat t,← rat x⟩

def encKey (k : Key) : Json := .arr #[q k.time,q k.pos]
def encCurve (p : Cubic) : Json := .arr #[encKey p.a,encKey p.b,encKey p.c,encKey p.d]

def channel (s : AxisLaw) (dt tol : Rat) (j : Json) : E Json := do
  let fit := s.fit dt
  let p ← if j == .null then pure fit else do
    let [a,b,c,d] ← items j | throw "expected four Bezier controls"
    pure (Cubic.mk (← key a) (← key b) (← key c) (← key d))
  if !p.valid dt then throw "time controls must be ordered from zero to duration"
  let (status,witness) := match p.assess s tol with
    | .certified => ("certified",Json.null)
    | .violated u => ("violated",obj [("parameter",q u),("time",q (p.sample u).time),
        ("value",q (p.sample u).pos),("error",q (p.error s u))])
    | .unresolved => ("unresolved",Json.null)
  return obj [("status",.str status),("witness",witness),("bound",q (p.bound s)),("ideal",encCurve fit)]

def run (j : Json) : E Json := do
  match ← items j with
  | .str "curve"::[x,v,a,t,tol,c] => channel ⟨← rat x,← rat v,← rat a⟩ (← duration t) (← radius tol) c
  | .str "grid"::[s,freq] =>
    let e ← radius s
    let hz ← nat freq 10000000
    if hz == 0 then throw "rate must be positive"
    return obj [("before",toJson (Grid.before e hz)),("nearest",toJson (Grid.nearest e hz)),
      ("at_or_after",toJson (Grid.atOrAfter e hz))]
  | .str "guides"::[w] => return report (← system w)
  | .str "retime"::[w,s] => return design ((← system w).synchronize (← duration s))
  | .str "pose"::[w,p] => return design ((← pose p).scene (← system w))
  | .str "frames"::[w,u,o,d,n] =>
    let w ← system w
    let n ← nat n 50000
    if n*w.guides.length > 250000 then throw "frame budget exceeded"
    let c : Clock := ⟨← duration u,← radius o,← radius d⟩
    return track w c n
  | .str "at"::[w,ts] =>
    let w ← system w
    let ts ← items ts
    if ts.length*w.guides.length > 250000 then throw "frame budget exceeded"
    return many (fun t => many xyz (w.atSq t)) (← ts.mapM radius)
  | .str "step"::[s,g,t] =>
    let a ← state s
    let f ← vec g
    let b := a.step f (← rat t)
    return obj [("position",xyz b.pos),("velocity",xyz b.vel),("specific_energy",q (b.energy f))]
  | .str "balls"::[sa,sb,fg,fh,ar,br,dt,limit] =>
    let a ← state sa
    let b ← state sb
    let g ← vec fg
    let h ← vec fh
    let ra ← radius ar
    let rb ← radius br
    let d ← duration dt
    let v := Arc.balls a b g h ra rb d (← nat limit 16)
    let witness := match v with
      | .contact s => q (s*d)
      | _ => Json.null
    return obj [("verdict",result v),("witness_time",witness),
      ("method",.str (if g == h then "linear" else "bernstein")),
      ("first",if g == h then root (firstBall a b ra rb d) else .null)]
  | .str "isolate"::[sa,sb,fg,fh,ar,br,dt,bits] =>
    let d ← duration dt
    return enclosure d (firstAccelerated (← state sa) (← state sb) (← vec fg) (← vec fh)
      (← radius ar) (← radius br) d (← nat bits 96))
  | .str "arc_first"::[p,r,bits] =>
    let d ← radius r
    return enclosure 1 ((← arc p).isolate (d*d) (← nat bits 96))
  | .str "arc"::[p,r,n] =>
    let d ← radius r
    return result ((← arc p).certify (d*d) (← nat n 16))
  | .str "impact"::[a,b,ma,mb,n,e] =>
    let c : Impact := ⟨← vec a,← vec b,← rat ma,← rat mb,← vec n,← rat e⟩
    if !c.admissible then throw "inadmissible impact"
    return response c
  | .str "bounce"::[a,b,g,ra,rb,ma,mb,e,t] =>
    let some c := bounce (← state a) (← state b) (← vec g) (← radius ra) (← radius rb)
      (← rat ma) (← rat mb) (← rat e) (← rat t) | throw "no approaching contact at proposed time"
    return response c
  | .str "ray"::[a,b,c,o,v] =>
    let f : Triangle := ⟨← vec a,← vec b,← vec c⟩
    let r : Ray := ⟨← vec o,← vec v⟩
    if r.vector.sq == 0 then throw "zero ray direction"
    match f.rayHit r with
    | none => return obj [("status",.str (if f.normal.sq == 0 then "degenerate" else "parallel"))]
    | some hit =>
      let x := f.crossing r
      return obj [("status",.str (if hit then "hit" else "miss")),
        ("time",q x.time),("u",q x.u),("v",q x.v),("point",xyz (r.origin.along r.vector x.time))]
  | .str "segment"::[a,b,x] =>
    let x ← vec x
    let p := segmentFoot (← vec a) (← vec b) x
    return obj [("foot",xyz p),("distance2",q (p.dist2 x))]
  | .str "orient"::[a,b,c,d] =>
    return obj [("volume6",q (orient (← vec a) (← vec b) (← vec c) (← vec d)))]
  | _ => throw "unknown operation or wrong number of fields"
end ProofMotion.Wire
