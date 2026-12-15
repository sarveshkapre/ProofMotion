import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Rat.Defs

/-! Coordinates use a single positive denominator per mesh. The integer numerator
representation is exact for evaluated binary coordinates and their affine images. -/
namespace ProofMesh

structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr, Inhabited

inductive Axis | x | y | z deriving DecidableEq, Repr, Inhabited

def V3.coord (p : V3) : Axis → Int
  | .x => p.x | .y => p.y | .z => p.z

structure Face where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr, Inhabited

structure Mesh where
  denominator : Nat
  vertices : Array V3
  faces : List Face
  deriving DecidableEq, Repr

def Face.ids (f : Face) := [f.a, f.b, f.c]

def Mesh.point (m : Mesh) (i : Nat) : V3 := m.vertices[i]?.getD default

def edge (a b : Nat) : Nat × Nat := (min a b, max a b)

def Face.edges (f : Face) := [edge f.a f.b, edge f.b f.c, edge f.c f.a]

def Face.linkAt (v : Nat) (f : Face) : List (Nat × Nat) :=
  if v = f.a then [edge f.b f.c] else if v = f.b then [edge f.c f.a]
  else if v = f.c then [edge f.a f.b] else []

def cycleEdges (order : List Nat) : List (Nat × Nat) :=
  order.zipWith edge (order.drop 1 ++ order.take 1)

def link (m : Mesh) (v : Nat) := m.faces.flatMap (Face.linkAt v)

def neighbors (edges : List (Nat × Nat)) := (edges.flatMap fun (a,b) => [a,b]).eraseDups

namespace Spec

abbrev ValidIndices (m : Mesh) : Prop :=
  ∀ f ∈ m.faces, ∀ i ∈ f.ids, i < m.vertices.size

/-- Nonzero cross product of the displacement vectors; precisely affine rank two. -/
def independent (p q r : V3) : Prop :=
  (q.y-p.y)*(r.z-p.z) ≠ (q.z-p.z)*(r.y-p.y) ∨
  (q.z-p.z)*(r.x-p.x) ≠ (q.x-p.x)*(r.z-p.z) ∨
  (q.x-p.x)*(r.y-p.y) ≠ (q.y-p.y)*(r.x-p.x)

instance (p q r : V3) : Decidable (independent p q r) := by
  unfold independent
  infer_instance

abbrev Nondegenerate (m : Mesh) : Prop :=
  ∀ f ∈ m.faces, independent (m.point f.a) (m.point f.b) (m.point f.c)

/-- Each vertex link must be one simple polygon, including every incident face
with its multiplicity. This detects pinched vertices with disconnected links. -/
abbrev CircularLink (es : List (Nat × Nat)) : Prop :=
  ∃ order ∈ (neighbors es).permutations, 3 ≤ order.length ∧ (cycleEdges order).Perm es

abbrev ClosedManifold (m : Mesh) : Prop :=
  m.faces ≠ [] ∧
  (∀ f ∈ m.faces, f.ids.Nodup) ∧
  (∀ e ∈ m.faces.flatMap Face.edges, (m.faces.flatMap Face.edges).count e = 2) ∧
  (∀ v ∈ List.range m.vertices.size, CircularLink (link m v))

/-- Allowed interval for the full axis-aligned extent, measured in Blender units. -/
structure Dimension where
  axis : Axis
  lower : Rat
  upper : Rat
  deriving Repr

def coordinate (m : Mesh) (axis : Axis) (p : V3) : Rat :=
  (p.coord axis : Rat) / (m.denominator : Rat)

abbrev ExtentWithin (m : Mesh) (d : Dimension) : Prop :=
  0 < m.denominator ∧ 0 ≤ d.lower ∧ d.lower ≤ d.upper ∧
  (∀ p ∈ m.vertices.toList, ∀ q ∈ m.vertices.toList,
    coordinate m d.axis p - coordinate m d.axis q ≤ d.upper) ∧
  (∃ p ∈ m.vertices.toList, ∃ q ∈ m.vertices.toList,
    d.lower ≤ coordinate m d.axis p - coordinate m d.axis q)

end Spec
end ProofMesh
