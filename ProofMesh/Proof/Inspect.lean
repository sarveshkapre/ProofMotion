import ProofMesh.Algorithm.Inspect

namespace ProofMesh.Proof
open Spec Algorithm

theorem indices_correct (m : Mesh) : indices m = true ↔ ValidIndices m := decide_eq_true_iff
theorem nondegenerate_correct (m : Mesh) : nondegenerate m = true ↔ Nondegenerate m := decide_eq_true_iff
theorem closedManifold_correct (m : Mesh) : closedManifold m = true ↔ ClosedManifold m := decide_eq_true_iff
theorem extent_correct (m : Mesh) (d : Dimension) : extent m d = true ↔ ExtentWithin m d := decide_eq_true_iff

end ProofMesh.Proof
