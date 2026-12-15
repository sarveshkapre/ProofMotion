import ProofMesh.Spec.Mesh
import Mathlib.Data.Real.Basic

namespace ProofMesh
namespace Spec

/-- Real barycentric coordinates quantify over the entire triangle, including its boundary. -/
structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ

abbrev Weights.InSimplex (w : Weights) :=
  0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ w.a + w.b + w.c = 1

def mix (w : Weights) (x y z : ℝ) := w.a*x + w.b*y + w.c*z

def location (m : Mesh) (f : Face) (w : Weights) (k : Axis) : ℝ :=
  mix w ((m.point f.a).coord k) ((m.point f.b).coord k) ((m.point f.c).coord k)

/-- On a common point, only weights on shared *indexed* vertices may be nonzero.
For nondegenerate triangles this says precisely that their geometric intersection
is their common simplex. Multiplication by the common positive denominator merely
changes units; hence the equality below is in numerator space. -/
abbrev SupportedOn (f g : Face) (w : Weights) : Prop :=
  (f.a ∉ g.ids → w.a = 0) ∧ (f.b ∉ g.ids → w.b = 0) ∧ (f.c ∉ g.ids → w.c = 0)

def ProperContact (m : Mesh) (f g : Face) : Prop :=
  ∀ u v : Weights, u.InSimplex → v.InSimplex →
    (∀ k, location m f u k = location m g v k) →
    SupportedOn f g u ∧ SupportedOn g f v

def Embedded (m : Mesh) : Prop := m.faces.Pairwise (ProperContact m)

end Spec
end ProofMesh
