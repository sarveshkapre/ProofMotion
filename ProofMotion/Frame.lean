import ProofMotion.Kernel

namespace ProofMotion

/-- Rotation specified by two nonzero mirror normals, followed by an
arbitrary translation. Rational normals produce rational coordinates.
The identity rotation uses equal normals. -/
structure Pose where
  n : Q3
  m : Q3
  offset : Q3
  deriving DecidableEq, Repr

namespace Pose
def valid (p : Pose) := decide (0 < p.n.sq ∧ 0 < p.m.sq)
def rotate (p : Pose) (v : Q3) : Q3 := (v.mirror p.n).mirror p.m
def point (p : Pose) (v : Q3) : Q3 := p.offset + p.rotate v
def inverse (p : Pose) : Pose :=
  ⟨p.m,p.n,-((p.offset.mirror p.m).mirror p.n)⟩
def guide (p : Pose) (a : Guide) : Guide := ⟨p.point a.start,p.point a.stop,a.radius⟩
def state (p : Pose) (a : State) : State := ⟨p.point a.pos,p.rotate a.vel⟩
def scene (p : Pose) (w : System) : System :=
  ⟨p.rotate w.field,w.guides.map p.guide⟩
end Pose

/-- A triangle and a directed line in 3D. The scalar ray parameter need
not be world distance, so no normalization or approximation is required. -/
structure Triangle where
  a : Q3
  b : Q3
  c : Q3
  deriving DecidableEq, Repr

structure Ray where
  origin : Q3
  vector : Q3
  deriving DecidableEq, Repr

structure Crossing where
  time : Rat
  u : Rat
  v : Rat
  deriving DecidableEq, Repr

namespace Triangle
def edge1 (f : Triangle) := f.b-f.a
def edge2 (f : Triangle) := f.c-f.a
def normal (f : Triangle) := f.edge1.cross f.edge2
def det (f : Triangle) (r : Ray) := f.normal.dot r.vector

def crossing (f : Triangle) (r : Ray) : Crossing :=
  let b := r.origin-f.a
  let d := f.det r
  ⟨-f.normal.dot b / d,(b.cross f.edge2).dot r.vector / d,
    (f.edge1.cross b).dot r.vector / d⟩

/-- Closed triangle, nonnegative half-ray, edges and vertices included.
Split out parallel and degenerate cases instead of trusting a zero division. -/
def rayHit (f : Triangle) (r : Ray) : Option Bool :=
  if f.det r = 0 then none else
  let e := f.crossing r
  some (decide (0 ≤ e.time ∧ 0 ≤ e.u ∧ 0 ≤ e.v ∧ e.u+e.v ≤ 1))

end Triangle
end ProofMotion
