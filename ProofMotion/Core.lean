import Batteries.Data.Rat.Basic

/-!
Exact, executable primitives. This file and Kernel build without importing
the real-analysis library. Proof modules refer to these very definitions.
-/
namespace ProofMotion

structure V3 (α : Type) where
  x : α
  y : α
  z : α
  deriving DecidableEq, Inhabited, Repr

abbrev Q3 := V3 Rat

namespace V3

variable {α : Type}
instance [Add α] : Add (V3 α) := ⟨fun a b => ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩⟩
instance [Sub α] : Sub (V3 α) := ⟨fun a b => ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩⟩
instance [Neg α] : Neg (V3 α) := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩
instance [Zero α] : Zero (V3 α) := ⟨⟨0,0,0⟩⟩

def scale [Mul α] (s : α) (p : V3 α) : V3 α := ⟨s*p.x,s*p.y,s*p.z⟩

def dot [Add α] [Mul α] (p q : V3 α) : α := p.x*q.x + p.y*q.y + p.z*q.z
def sq [Add α] [Mul α] (p : V3 α) : α := p.dot p

def cross [Sub α] [Mul α] (p q : V3 α) : V3 α :=
  ⟨p.y*q.z - p.z*q.y, p.z*q.x - p.x*q.z, p.x*q.y - p.y*q.x⟩

def along [Add α] [Mul α] (p v : V3 α) (s : α) := p + scale s v
def dist2 [Add α] [Sub α] [Mul α] (p q : V3 α) : α := (p-q).sq

def project (x n : Q3) : Q3 := scale (x.dot n / n.sq) n
def mirror (x n : Q3) : Q3 := x - scale 2 (project x n)

/-- Signed six times the volume of the oriented tetrahedron. -/
def orient [Sub α] [Add α] [Mul α] (a b c d : V3 α) : α :=
  ((b-a).cross (c-a)).dot (d-a)
end V3

open V3

/-- Minimize the squared length of p + u*v on a closed interval.
Constant paths return the left endpoint, including a singleton window. -/
def closest (p v : Q3) (lo hi : Rat) : Rat :=
  if 0 < v.sq then
    let u := -(p.dot v) / v.sq
    if u ≤ lo then lo else if hi ≤ u then hi else u
  else lo

def segmentFoot (a b x : Q3) : Q3 := a.along (b-a) (closest (a-x) (b-a) 0 1)

def sphereClear (a b : Q3) (ra rb : Rat) : Bool :=
  decide ((ra+rb)*(ra+rb) < a.dist2 b)

/-- Exact constant-acceleration flow with a physical time argument. -/
structure State where
  pos : Q3
  vel : Q3
  deriving DecidableEq, Repr

def State.step (b : State) (field : Q3) (t : Rat) : State :=
  ⟨(b.pos.along b.vel t).along field (t*t/2), b.vel.along field t⟩

def State.energy (b : State) (field : Q3) : Rat := b.vel.sq/2 - field.dot b.pos

/-- For two freely moving balls with the same acceleration, relative
acceleration is zero. Time is ordinary elapsed seconds here. -/
def driftClosest (a b : State) (duration : Rat) : Rat :=
  closest (a.pos-b.pos) (a.vel-b.vel) 0 duration

structure Impact where
  va : Q3
  vb : Q3
  massA : Rat
  massB : Rat
  normal : Q3
  restitution : Rat
  deriving DecidableEq, Repr

namespace Impact

def incoming (c : Impact) : Rat := (c.va-c.vb).dot c.normal

def admissible (c : Impact) : Bool :=
  decide (0 < c.massA ∧ 0 < c.massB ∧ 0 < c.normal.sq ∧
    0 ≤ c.restitution ∧ c.restitution ≤ 1 ∧ c.incoming < 0)

/-- Smooth, frictionless instantaneous two-body impact. The caller
provides the contact normal pointing from B to A. It need not be unit. -/
def impulse (c : Impact) : Q3 :=
  scale (-((1+c.restitution)*c.incoming*c.massA*c.massB) /
    ((c.massA+c.massB)*c.normal.sq)) c.normal

def outA (c : Impact) : Q3 := c.va + scale (1/c.massA) c.impulse
def outB (c : Impact) : Q3 := c.vb - scale (1/c.massB) c.impulse

def kinetic (c : Impact) (a b : Q3) : Rat := (c.massA*a.sq+c.massB*b.sq)/2

def lost (c : Impact) : Rat :=
  (1-c.restitution*c.restitution)*c.massA*c.massB*c.incoming*c.incoming /
  (2*(c.massA+c.massB)*c.normal.sq)

end Impact

end ProofMotion
