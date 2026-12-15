import ProofMesh.Spec.Contact
namespace ProofMesh.Spec

structure Shift where
  x : Rat
  y : Rat
  z : Rat
  deriving Repr

def Shift.component (d : Shift) : Axis → Rat
  | .x => d.x | .y => d.y | .z => d.z

structure Sweep where
  moving : Mesh
  fixed : Mesh
  travel : Shift
  tolerance : Rat

/-- Surface proximity within a Cartesian tolerance cube, in world Blender units.
At zero tolerance this is boundary contact. The moving part translates uniformly
through the entire closed interval; the fixed part is stationary. -/
def CloseDuring (q : Sweep) (a b : Face) : Prop :=
  ∃ (u v : Weights) (t : ℝ), u.InSimplex ∧ v.InSimplex ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ∀ k, |location q.moving a u k / q.moving.denominator + t * q.travel.component k -
          location q.fixed b v k / q.fixed.denominator| ≤ (q.tolerance : ℝ)

/-- A contact at the particular travel fraction displayed in the viewport. -/
def ContactAt (q : Sweep) (a b : Face) (t : ℝ) : Prop :=
  ∃ u v : Weights, u.InSimplex ∧ v.InSimplex ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ∀ k, |location q.moving a u k / q.moving.denominator + t * q.travel.component k -
          location q.fixed b v k / q.fixed.denominator| ≤ (q.tolerance : ℝ)

abbrev SweepClear (q : Sweep) :=
  ∀ a ∈ q.moving.faces, ∀ b ∈ q.fixed.faces, ¬ CloseDuring q a b

end ProofMesh.Spec
