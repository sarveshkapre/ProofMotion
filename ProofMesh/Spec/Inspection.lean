import ProofMesh.Spec.Contact
namespace ProofMesh.Spec

structure Certified (m : Mesh) (dimensions : List Dimension) : Prop where
  positiveDenominator : 0 < m.denominator
  indices : ValidIndices m
  nondegenerate : Nondegenerate m
  manifold : ClosedManifold m
  embedded : Embedded m
  dimensionsSatisfied : ∀ d ∈ dimensions, ExtentWithin m d

abbrev CycleWitness (es : List (Nat × Nat)) (order : List Nat) :=
  order.Perm (neighbors es) ∧ 3 ≤ order.length ∧ (cycleEdges order).Perm es

abbrev TopologyEvidence (m : Mesh) (cycles : Array (List Nat)) :=
  m.faces ≠ [] ∧ (∀ f ∈ m.faces, f.ids.Nodup) ∧
  (∀ e ∈ m.faces.flatMap Face.edges, (m.faces.flatMap Face.edges).count e = 2) ∧
  (∀ v ∈ List.range m.vertices.size, CycleWitness (link m v) (cycles[v]?.getD []))

end ProofMesh.Spec
