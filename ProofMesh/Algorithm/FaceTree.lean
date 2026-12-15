import Mathlib.Data.Nat.Pairing
import ProofMesh.Algorithm.Plane
import ProofMesh.Algorithm.Contact

namespace ProofMesh.Algorithm

/-- The verifier checks the permutation against the input, so a builder is free
to choose a spatially efficient ordering. Duplicate faces cannot be dropped. -/
inductive FaceTree
  | leaf (face : Face)
  | branch (left right : FaceTree)
  deriving Repr

def FaceTree.faces : FaceTree → List Face
  | .leaf f => [f]
  | .branch l r => l.faces ++ r.faces

def faceNumber (f : Face) := Nat.pair f.a (Nat.pair f.b f.c)

inductive CrossEvidence
  | gap (plane : Plane)
  | pair (plane : Plane)
  | exactPair
  | left (a b : CrossEvidence)
  | right (a b : CrossEvidence)
  deriving Repr

inductive InternalEvidence
  | leaf
  | branch (left right : InternalEvidence) (between : CrossEvidence)
  deriving Repr

abbrev StrictSide (m : Mesh) (p : Plane) (t : FaceTree) :=
  ∀ f ∈ t.faces, ∀ i ∈ f.ids, 0 < p.atPoint (m.point i)

def crossChecks (m : Mesh) : CrossEvidence → FaceTree → FaceTree → Bool
  | .gap p, a, b => decide (StrictSide m p a ∧ StrictSide m p.flip b)
  | .pair p, .leaf a, .leaf b => planeChecks m p a b
  | .exactPair, .leaf a, .leaf b => proper m a b
  | .left x y, .branch a b, c => crossChecks m x a c && crossChecks m y b c
  | .right x y, a, .branch b c => crossChecks m x a b && crossChecks m y a c
  | _, _, _ => false

def internalChecks (m : Mesh) : InternalEvidence → FaceTree → Bool
  | .leaf, .leaf _ => true
  | .branch a b c, .branch l r =>
    internalChecks m a l && internalChecks m b r && crossChecks m c l r
  | _, _ => false

end ProofMesh.Algorithm
