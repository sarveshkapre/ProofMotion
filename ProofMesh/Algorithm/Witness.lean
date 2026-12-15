import ProofMesh.Spec.Mesh

namespace ProofMesh.Algorithm

def mass (w : V3) := w.x + w.y + w.z

def moment (m : Mesh) (f : Face) (w : V3) (k : Axis) : Int :=
  w.x * (m.point f.a).coord k + w.y * (m.point f.b).coord k + w.z * (m.point f.c).coord k

abbrev PositiveOutside (f g : Face) (w : V3) :=
  (f.a ∉ g.ids ∧ 0 < w.x) ∨ (f.b ∉ g.ids ∧ 0 < w.y) ∨ (f.c ∉ g.ids ∧ 0 < w.z)

abbrev ValidMass (w : V3) := 0 ≤ w.x ∧ 0 ≤ w.y ∧ 0 ≤ w.z ∧ 0 < mass w

abbrev CrossingWitness (m : Mesh) (f g : Face) (u v : V3) :=
  ValidMass u ∧ ValidMass v ∧ mass u = mass v ∧
  moment m f u .x = moment m g v .x ∧ moment m f u .y = moment m g v .y ∧
  moment m f u .z = moment m g v .z ∧ (PositiveOutside f g u ∨ PositiveOutside g f v)

end ProofMesh.Algorithm
