import ProofMotion.Mesh

/-! A valid tetrahedral surface, and two sweep certificates. A horizontal
triangle starts at z=2, slides to z=0, and crosses another triangle when
the square of elapsed time equals 1. A lower plane is provably clear. -/
namespace MeshDemo
open ProofMesh ProofMesh.Spec ProofMesh.Algorithm
open ProofMotion.Surface
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000

def tetra : Mesh := ⟨1,#[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩],
  [⟨0,1,2⟩,⟨0,1,3⟩,⟨0,2,3⟩,⟨1,2,3⟩]⟩
def cycles : Array (List Nat) := #[[1,2,3],[0,2,3],[0,1,3],[0,1,2]]
def planes : List (List Plane) := [
  [⟨0,1,-1,0⟩,⟨1,0,-1,0⟩,⟨-1,-1,-2,1⟩],
  [⟨1,-1,0,0⟩,⟨-1,-2,-1,1⟩],[⟨-2,-1,-1,1⟩],[]]

theorem unit_tetra : Certified tetra [⟨.z,1,1⟩] :=
  Proof.accepts_sound _ _ cycles planes (by decide +kernel)
theorem wrong_extent : Proof.accepts tetra [⟨.z,0,1/2⟩] cycles planes = false := by decide +kernel
theorem open_surface : Proof.accepts {tetra with faces := tetra.faces.tail} [] cycles planes = false :=
  by decide +kernel
theorem degenerate : readable ⟨1,#[⟨0,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩],[⟨0,1,2⟩]⟩ = false := by decide +kernel
theorem bad_index : readable {tetra with faces := [⟨0,1,4⟩]} = false := by decide +kernel
theorem bad_grid : readable {tetra with denominator := 0} = false := by decide +kernel

def face : Face := ⟨0,1,2⟩
def triangle (z : Int) : Mesh := ⟨1,#[⟨0,0,z⟩,⟨1,0,z⟩,⟨0,1,z⟩],[face]⟩
def slider : ProofMotion.Guide := ⟨⟨0,0,2⟩,⟨0,0,0⟩,0⟩
def field : ProofMotion.Q3 := ⟨0,0,-2⟩
theorem valid : slider.valid field = true := by decide +kernel
def collision : Fin 7 → Rat := ![1,0,0,1,0,0,1/2]
def weights : List Rat := [0,0,0,0,0,0,0,2,2,0,1,0,0,0,0,0,0,1]

theorem crosses : let t := Real.sqrt ((collision 6:ℝ)*slider.event field)
    0 ≤ t ∧ Near (triangle 2) (triangle 1) face face
      (slider.position field t - slider.start.real) 0 :=
  evidence_contact valid (x:=collision) (by simp [triangle]) (by simp [triangle]) (by decide +kernel)

theorem contact_time : Real.sqrt ((collision 6:ℝ)*slider.event field) = 1 := by
  have h : collision 6 * slider.event field = 1 := by decide +kernel
  rw [← Rat.cast_mul,h,Rat.cast_one,Real.sqrt_one]

theorem clears : Clear (triangle 2) (triangle (-1)) (1/2)
    (fun t => slider.position field t - slider.start.real) :=
  evidence_clear valid (es:=[[weights]]) (by decide +kernel)

theorem forged_clear :
    sweepEvidenceClear (sweep (triangle 2) (triangle 1) slider.delta 0) [[weights]] = false :=
  by decide +kernel

#print axioms unit_tetra
#print axioms crosses
#print axioms contact_time
#print axioms clears
end MeshDemo
