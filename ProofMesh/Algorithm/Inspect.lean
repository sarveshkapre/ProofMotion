import ProofMesh.Spec.Mesh

namespace ProofMesh.Algorithm
open Spec

def indices (m : Mesh) : Bool := decide (ValidIndices m)
def nondegenerate (m : Mesh) : Bool := decide (Nondegenerate m)
def closedManifold (m : Mesh) : Bool := decide (ClosedManifold m)
def extent (m : Mesh) (d : Dimension) : Bool := decide (ExtentWithin m d)

end ProofMesh.Algorithm
