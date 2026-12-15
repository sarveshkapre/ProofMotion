"""Typed Lean 4 claim generators for the public operations.

Input and output numbers are reduced before printing. Names, proof scripts,
imports and constructors come only from these program templates. The verifier
ignores arbitrary scripts in data and requires exact agreement with a fresh
execution before any template is run.
"""
from fractions import Fraction as F
from math import isqrt
import pm
from pm import lean_rat as R, lean_vec as V, lean_list as L, check

def state(x): return f"⟨{V(x[0])},{V(x[1])}⟩"
def system(w):
    lanes=L(f"⟨{V(a)},{V(b)},{R(r)}⟩" for a,b,r in w[1])
    return f"⟨{V(w[0])},{lanes}⟩"

def surd(x):
    if x is None: return "none"
    return f"some ⟨{R(x['offset'])},{R(x['radicand'])}⟩"

def verdict(x):
    if x['status']=='contact': return f".contact {R(x['fraction'])}"
    return {'clear':'.clear','unresolved':'.unknown'}[x['status']]

def enclosure(x,dt):
    if x['status']=='bracket':
        return f".bracket {R(F(x['lower'])/F(dt))} {R(F(x['upper'])/F(dt))}"
    return {'clear':'.clear','unresolved':'.unresolved'}[x['status']]

def N(s):
    check(type(s) in (str,int) and str(s).isdigit() and len(str(s))<=4096,"bad natural")
    return str(int(s))

def block(defs,checked,continuous,proof="by decide +kernel",extra=""):
    lines="\n".join(f"def {key} : {kind} := {val}" for key,kind,val in defs)
    return f"""import ProofMotion
namespace ProofMotion.Receipt
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
{lines}
{extra}
theorem checked : {checked} := {proof}
theorem continuous : {continuous}
#print axioms checked
#print axioms continuous
end ProofMotion.Receipt
"""

def design(op,req,out):
    w,v=req
    before=f"def original : ProofMotion.System := {system(w)}"
    if op=='pose':
        expr=f"""def transform : Pose := ⟨{V(v[0])},{V(v[1])},{V(v[2])}⟩
theorem derivation : original.valid = true ∧ transform.valid = true ∧ transform.scene original = w :=
  by decide +kernel"""
    else:
        expr=f"""theorem derivation : original.valid = true ∧ 0 < {R(v)} ∧ original.synchronize {R(v)} = w :=
  by decide +kernel"""
    scene=out['scene']
    target=[scene['field'],[[b[k] for k in ('start','stop','radius')] for b in scene['guides']]]
    return pm.guide_file(target,out['report'],before+'\n'+expr+'\n#print axioms derivation')

def grid(req,out):
    s,k=req
    sq=F(s)*(2*int(k))**2
    mid=isqrt(sq.numerator//sq.denominator)
    floor,ceil,nearest=map(N,[out['before'],out['at_or_after'],out['nearest']])
    extra=f"""private theorem base (rate j : Nat)
    (h : let t := instant*rate*rate
         j^2 ≤ t.num.natAbs / t.den ∧ t.num.natAbs / t.den < (j+1)^2) :
    Grid.before instant rate = j := (Nat.eq_sqrt'.mpr h).symm
theorem low : Grid.before instant hz = {floor} := base hz {floor} (by decide +kernel)
theorem doubled : Grid.before instant (2*hz) = {mid} := base _ {mid} (by decide +kernel)"""
    return block([('instant','Rat',R(s)),('hz','Nat',N(k))],
       f"""0 ≤ instant ∧ 0 < hz ∧ Grid.before instant hz = {floor} ∧
    Grid.nearest instant hz = {nearest} ∧ Grid.atOrAfter instant hz = {ceil}""",
       f"""(∀ j : Nat, {ceil} ≤ j ↔ Real.sqrt instant*hz ≤ (j:ℝ)) ∧
    (∀ j : Nat, |Real.sqrt instant*hz-({nearest}:ℝ)| ≤ |Real.sqrt instant*hz-(j:ℝ)|) := by
  rw [← checked.2.2.2.2]
  constructor
  · exact Grid.first_grid_point checked.1 hz
  · intro j
    simpa only [checked.2.2.2.1, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using
      Grid.nearest_minimizes checked.1 hz j""",
       """by
  rw [Grid.nearest,Grid.atOrAfter,low,doubled]
  decide +kernel""",extra)

def frames(op,req,out):
    w=req[0]
    rows=out['positions'] if op=='frames' else out
    check(len(rows)<=250 and len(w[1])<=12 and len(rows)*len(w[1])<=600,
          'use tools/track.py for longer strips')
    defs=[('scene','ProofMotion.System',system(w)),('rows','List (List Q3)',L(L(map(V,row)) for row in rows))]
    if op=='frames':
        _,u,o,b,n=req
        defs+=[('clock','Clock',f"⟨{R(u)},{R(o)},{R(b)}⟩"),('count','Nat',N(n)),
               ('times','List Rat',L(map(R,out['s'])))]
        return block(defs,"""scene.valid = true ∧ 0 < clock.unitSq ∧ 0 ≤ clock.offset ∧
    0 ≤ clock.step ∧ (List.range count).map clock.stamp = times ∧ clock.frames scene count = rows""",
           """rows.map (List.map real) = (List.range count).map (fun i => scene.positions (clock.time i)) := by
  rw [← checked.2.2.2.2.2]
  exact Clock.frames_exact checked.2.1.le scene count""")
    defs.append(('instants','List Rat',L(map(R,req[1]))))
    return block(defs,"""scene.valid = true ∧ (∀ s ∈ instants, 0 ≤ s) ∧ instants.map scene.atSq = rows""",
        """rows.map (List.map real) = instants.map (fun s : Rat => scene.positions (Real.sqrt s)) := by
  rw [← checked.2.2,List.map_map]
  apply List.map_congr_left
  intro s h
  exact scene.atSq_exact (checked.2.1 _ h)""")

def motion(op,req,out):
    if op=='step':
        a,g,t=req
        return block([('body','State',state(a)),('field','Q3',V(g)),('time','Rat',R(t)),
                      ('after','State',state([out['position'],out['velocity']]))],
           f"body.step field time = after ∧ after.energy field = {R(out['specific_energy'])}",
           """after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..""")
    if op=='bounce':
        a,b,g,ra,rb,ma,mb,e,t=req
        defs=[('left','State',state(a)),('right','State',state(b)),('field','Q3',V(g)),
              ('ra','Rat',R(ra)),('rb','Rat',R(rb)),('time','Rat',R(t))]
        incoming='(left.step field time).vel,(right.step field time).vel'
        normal=V(out['normal'])
        term=f"bounce left right field ra rb {R(ma)} {R(mb)} {R(e)} time = some impact"
        continuous=f"BounceSpec left right field ra rb {R(ma)} {R(mb)} {R(e)} time impact := bounce_spec checked.1"
    else:
        a,b,ma,mb,n,e=req
        defs=[]
        incoming=V(a)+','+V(b)
        normal=V(n)
        term="impact.admissible = true"
        continuous="""scale impact.massA impact.outA + scale impact.massB impact.outB =
    scale impact.massA impact.va + scale impact.massB impact.vb ∧
    impact.kinetic impact.outA impact.outB ≤ impact.kinetic impact.va impact.vb :=
  ⟨Impact.momentum checked.1,Impact.passive checked.1⟩"""
    defs.append(('impact','Impact',f"⟨{incoming},{R(ma)},{R(mb)},{normal},{R(e)}⟩"))
    return block(defs,term+f""" ∧
    impact.outA = {V(out['out_a'])} ∧ impact.outB = {V(out['out_b'])} ∧
    impact.impulse = {V(out['impulse'])} ∧ impact.normal = {V(out['normal'])} ∧
    impact.kinetic impact.va impact.vb = {R(out['energy_before'])} ∧
    impact.kinetic impact.outA impact.outB = {R(out['energy_after'])} ∧
    impact.lost = {R(out['loss'])}""",continuous)

def arcs(op,req,out):
    if op in ('arc','arc_first'):
        (a,b,c),radius,depth=req
        defs=[('curve','Arc',f"⟨{V(a)},{V(b)},{V(c)}⟩"),('radius','Rat',R(radius)),('depth','Nat',N(depth))]
        if op=='arc':
            defs.append(('result','Verdict',verdict(out)))
            return block(defs,"curve.certify (radius*radius) depth = result",
                """curve.Sound (radius*radius) result := by
  rw [← checked]
  exact Arc.certify_sound ..""")
        defs.append(('result','Enclosure',enclosure(out,1)))
        return block(defs,"curve.isolate (radius*radius) depth = result",
                """curve.Encloses (radius*radius) depth result := by
  rw [← checked]
  exact Arc.isolate_sound ..""")
    a,b,g,h,ra,rb,dt,n=req
    defs=[('left','State',state(a)),('right','State',state(b)),('g','Q3',V(g)),('h','Q3',V(h)),
          ('ra','Rat',R(ra)),('rb','Rat',R(rb)),('dt','Rat',R(dt)),('depth','Nat',N(n))]
    if op=='isolate':
        defs.append(('result','Enclosure',enclosure(out,dt)))
        return block(defs,"""0 < dt ∧ 0 ≤ ra ∧ 0 ≤ rb ∧
    firstAccelerated left right g h ra rb dt depth = result""",
           """Timed (fun t => ((left.flow g).path t).dist2 ((right.flow h).path t))
    (((ra:ℝ)+rb)^2) dt depth result := by
  rw [← checked.2.2.2]
  exact firstAccelerated_sound _ _ _ _ _ _ _ _ checked.1""")
    defs.append(('result','Verdict',verdict(out['verdict'])))
    same=out['method']=='linear'
    if same:
        cond=f"g = h ∧ firstBall left right ra rb dt = {surd(out['first'])}"
    else:
        check(out['method']=='bernstein' and out['first'] is None,'invalid acceleration method')
        cond="g ≠ h"
    if out['verdict']['status']=='contact':
        check(F(out['witness_time'])==F(out['verdict']['fraction'])*F(dt),'bad contact time')
        cond+=f" ∧ {R(out['verdict']['fraction'])}*dt = {R(out['witness_time'])}"
    else:
        check(out['witness_time'] is None,'bad contact time')
    return block(defs,f"""0 < dt ∧ Arc.balls left right g h ra rb dt depth = result ∧ {cond}""",
        """Arc.BallsSound left right g h ra rb dt result := by
  rw [← checked.2.1]
  exact Arc.balls_sound _ _ _ _ _ _ _ checked.1 _""")

def geometry(op,req,out):
    if op=='orient':
        defs=[(name,'Q3',V(v)) for name,v in zip('abcd',req)]
        defs.append(('volume6','Rat',R(out['volume6'])))
        return block(defs,"orient a b c d = volume6",
            """orient a.real b.real c.real d.real = (volume6:ℝ) := by
  rw [← checked]
  simp [orient]""")
    if op=='segment':
        defs=[(name,'Q3',V(v)) for name,v in zip('abx',req)]
        defs.append(('point','Q3',V(out['foot'])))
        return block(defs,f"segmentFoot a b x = point ∧ point.dist2 x = {R(out['distance2'])}",
            """∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ point.real = a.real.along (b.real-a.real) u ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      point.real.dist2 x.real ≤ (a.real.along (b.real-a.real) t).dist2 x.real := by
  rw [← checked.1]
  exact foot_correct a b x""")
    a,b,c,o,d=req
    defs=[('face','Triangle',f"⟨{V(a)},{V(b)},{V(c)}⟩"),('ray','Ray',f"⟨{V(o)},{V(d)}⟩")]
    status=out['status']
    if status in ('parallel','degenerate'):
        cmp='=' if status=='degenerate' else '≠'
        return block(defs,f"face.rayHit ray = none ∧ face.normal.sq {cmp} 0 ∧ 0 < ray.vector.sq",
           "face.det ray = 0 := (Triangle.rayHit_parallel _ _).mp checked.1")
    check(status in ('hit','miss'),'unexpected ray status')
    hit=status=='hit'
    defs.append(('crossing','Crossing',f"⟨{R(out['time'])},{R(out['u'])},{R(out['v'])}⟩"))
    return block(defs,f"""face.det ray ≠ 0 ∧ face.rayHit ray = some {pm.lean_bool(hit)} ∧
    face.crossing ray = crossing ∧ ray.origin.along ray.vector crossing.time = {V(out['point'])}""",
    "face.Hits ray := (Triangle.rayHit_iff checked.1).mp checked.2.1" if hit else
    """¬ face.Hits ray := by
  intro e
  have h := (Triangle.rayHit_iff checked.1).mpr e
  rw [checked.2.1] at h
  contradiction""")

def channel(req,out):
    x,v,a,t,tol,ctrl=req
    def cubic(row): return '⟨'+','.join(f'⟨{R(t)},{R(x)}⟩' for t,x in row)+'⟩'
    defs=[('law','AxisLaw',f'⟨{R(x)},{R(v)},{R(a)}⟩'),('dt','Rat',R(t)),('tol','Rat',R(tol)),
          ('shape','Cubic',cubic(ctrl) if ctrl is not None else 'law.fit dt'),
          ('ideal','Cubic',cubic(out['ideal']))]
    if out['status']=='violated':
        w=out['witness']
        u=R(w['parameter'])
        result=f'.violated {u}'
        more=f" ∧ (shape.sample {u}).time = {R(w['time'])} ∧ (shape.sample {u}).pos = {R(w['value'])} ∧ shape.error law {u} = {R(w['error'])}"
    else:
        check(out['witness'] is None,'unexpected witness')
        result={'unresolved':'.unresolved','certified':'.certified'}[out['status']]
        more=''
    defs.append(('result','Cubic.Result',result))
    return block(defs,f"""shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = {R(out['bound'])} ∧ shape.assess law tol = result{more}""",
        f"""Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2{'.1' if more else ''}]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2""")

def claim(req,out):
    op,*xs=req
    if op=="curve": return channel(xs,out)
    if op in ('pose','retime'): return design(op,xs,out)
    if op=='grid': return grid(xs,out)
    if op in ('at','frames'): return frames(op,xs,out)
    if op in ('step','impact','bounce'): return motion(op,xs,out)
    if op in ('arc','arc_first','isolate','balls'): return arcs(op,xs,out)
    if op in ('segment','ray','orient'): return geometry(op,xs,out)
    raise pm.Invalid("no claim template for operation")
