import ProofMesh.Spec.Mesh

namespace ProofMesh.Algorithm

structure Plane where
  nx : Int
  ny : Int
  nz : Int
  offset : Int
  deriving Repr

def Plane.atPoint (p : Plane) (v : V3) : Int :=
  p.nx*v.x + p.ny*v.y + p.nz*v.z + p.offset

def Plane.flip (p : Plane) : Plane := ⟨-p.nx,-p.ny,-p.nz,-p.offset⟩

abbrev Side (m : Mesh) (p : Plane) (f g : Face) :=
  ∀ i ∈ f.ids, 0 ≤ p.atPoint (m.point i) ∧ (i ∉ g.ids → 0 < p.atPoint (m.point i))

def planeChecks (m : Mesh) (p : Plane) (f g : Face) : Bool :=
  decide (Side m p f g ∧ Side m p.flip g f)

end ProofMesh.Algorithm

namespace ProofMesh.Algorithm

def rowChecks (m : Mesh) (f : Face) : List Face → List Plane → Bool
  | [], [] => true
  | g :: gs, p :: ps => planeChecks m p f g && rowChecks m f gs ps
  | _, _ => false

def tableChecks (m : Mesh) : List Face → List (List Plane) → Bool
  | [], [] => true
  | f :: fs, row :: rest => rowChecks m f fs row && tableChecks m fs rest
  | _, _ => false

end ProofMesh.Algorithm
