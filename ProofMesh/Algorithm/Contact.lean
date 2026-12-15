import ProofMesh.Algorithm.Linear
import ProofMesh.Spec.Contact
import Mathlib.Data.Fin.VecNotation

namespace ProofMesh.Algorithm
open Linear

def outside (f g : Face) : Fin 6 → Bool :=
  ![decide (f.a ∉ g.ids),decide (f.b ∉ g.ids),decide (f.c ∉ g.ids),
    decide (g.a ∉ f.ids),decide (g.b ∉ f.ids),decide (g.c ∉ f.ids)]

def unitRow (i : Fin 6) (constant : Rat := 0) : Row 6 :=
  ⟨fun j => if j = i then 1 else 0,constant⟩

def opposite (r : Row 6) : Row 6 := ⟨fun i => -r.coef i, -r.bias⟩

def balanceRow : Row 6 := ⟨![1,1,1,-1,-1,-1],0⟩

def positionRow (m : Mesh) (f g : Face) (k : Axis) : Row 6 :=
  let coord (i : Nat) : Rat := ((m.point i).coord k : Rat)
  ⟨![coord f.a,coord f.b,coord f.c,-coord g.a,-coord g.b,-coord g.c],0⟩

/-- Homogeneous barycentric variables. A positive coefficient on a non-shared
vertex can be rescaled to at least one. No epsilon or floating-point arithmetic. -/
def badSystem (m : Mesh) (f g : Face) (i : Fin 6) : List (Row 6) :=
  (List.ofFn (fun j : Fin 6 => unitRow j)) ++ [unitRow i (-1)] ++
  ([balanceRow,positionRow m f g .x,positionRow m f g .y,positionRow m f g .z].flatMap
    fun r => [r,opposite r])

def proper (m : Mesh) (f g : Face) : Bool :=
  (List.ofFn (fun i : Fin 6 => !outside f g i || !feasible (badSystem m f g i))).all id

end ProofMesh.Algorithm
