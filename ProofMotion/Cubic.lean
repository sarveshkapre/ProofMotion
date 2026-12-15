import ProofMotion.Core

/-! Validate one cubic Bézier position channel in physical time. Time
handles can be nonuniform. The input time origin is the first key.
Use one channel per axis. The bound covers every real parameter. -/
namespace ProofMotion

structure AxisLaw where
  pos : Rat
  vel : Rat
  accel : Rat
  deriving Repr, DecidableEq

structure Key where
  time : Rat
  pos : Rat
  deriving Repr, DecidableEq

structure Cubic where
  a : Key
  b : Key
  c : Key
  d : Key
  deriving Repr, DecidableEq

def AxisLaw.atTime (s : AxisLaw) (t : Rat) := s.pos + t*s.vel + t*t*s.accel/2

/-- Degree elevation of a uniform-clock parabola into four cubic controls. -/
def AxisLaw.fit (s : AxisLaw) (dt : Rat) : Cubic :=
  ⟨⟨0,s.pos⟩,⟨dt/3,s.pos+s.vel*dt/3⟩,
   ⟨2*dt/3,s.pos+2*s.vel*dt/3+s.accel*dt*dt/6⟩,⟨dt,s.atTime dt⟩⟩

namespace Cubic

def valid (p : Cubic) (dt : Rat) : Bool :=
  decide (0 < dt ∧ p.a.time = 0 ∧ 0 ≤ p.b.time ∧ p.b.time ≤ p.c.time ∧
          p.c.time ≤ dt ∧ p.d.time = dt)

def blend (a b c d u : Rat) : Rat :=
  let v := 1-u
  a*v*v*v + 3*b*v*v*u + 3*c*v*u*u + d*u*u*u

def sample (p : Cubic) (u : Rat) : Key :=
  ⟨blend p.a.time p.b.time p.c.time p.d.time u,blend p.a.pos p.b.pos p.c.pos p.d.pos u⟩

def error (p : Cubic) (s : AxisLaw) (u : Rat) : Rat :=
  (p.sample u).pos - s.atTime (p.sample u).time

def residual (s : AxisLaw) (a b : Key) : Rat :=
  (a.pos+b.pos-s.vel*(a.time+b.time)-s.accel*a.time*b.time)/2-s.pos

/-- Seven Bernstein controls of the degree-six residual. Combining
the cross terms before taking absolute values preserves exact cancellation. -/
def coefficients (p : Cubic) (s : AxisLaw) : List Rat :=
  let e := residual s
  [e p.a p.a,e p.a p.b,(2*e p.a p.c+3*e p.b p.b)/5,
    (e p.a p.d+9*e p.b p.c)/10,(2*e p.b p.d+3*e p.c p.c)/5,e p.c p.d,e p.d p.d]

def magnitude (x : Rat) : Rat := if 0 ≤ x then x else -x

def cap : List Rat → Rat
  | [] => 0
  | v::vs => let m := cap vs; if m < magnitude v then magnitude v else m

def bound (p : Cubic) (s : AxisLaw) := cap (p.coefficients s)
def probes : List Rat := [0,1,1/2,1/4,3/4,1/6,5/6]

inductive Result
  | certified
  | violated (parameter : Rat)
  | unresolved
  deriving Repr, DecidableEq

def assess (p : Cubic) (s : AxisLaw) (tol : Rat) : Result :=
  if p.bound s ≤ tol then .certified
  else match probes.find? fun u => decide (tol < magnitude (p.error s u)) with
    | some u => .violated u
    | none => .unresolved

end Cubic
end ProofMotion
