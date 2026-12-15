import ProofMesh.Spec.Sweep
import ProofMesh.Algorithm.Linear
import Mathlib.Data.Fin.VecNotation
namespace ProofMesh.Algorithm
open Linear Spec

def sweepUnit (i : Fin 7) : Row 7 := ⟨fun j => if j=i then 1 else 0,0⟩
def sweepFlip (r : Row 7) (b : Rat) : Row 7 := ⟨fun i => -r.coef i,b-r.bias⟩
def sweepSumA : Row 7 := ⟨![1,1,1,0,0,0,0],-1⟩
def sweepSumB : Row 7 := ⟨![0,0,0,1,1,1,0],-1⟩

def spread (q : Sweep) (a b : Face) (k : Axis) : Row 7 :=
  let v (m : Mesh) (i : Nat) : Rat := ((m.point i).coord k : Rat) / m.denominator
  ⟨![v q.moving a.a,v q.moving a.b,v q.moving a.c,-v q.fixed b.a,-v q.fixed b.b,-v q.fixed b.c,
     q.travel.component k],0⟩

def sweepSystem (q : Sweep) (a b : Face) : List (Row 7) :=
  List.ofFn (fun i => sweepUnit i) ++ [sweepFlip (sweepUnit 6) 1] ++
    [sweepSumA,sweepFlip sweepSumA 0,sweepSumB,sweepFlip sweepSumB 0] ++
    ([Axis.x,.y,.z].flatMap fun k =>
      let r := spread q a b k
      [{r with bias := q.tolerance},sweepFlip r q.tolerance])

def sweepClear (q : Sweep) := q.moving.faces.all fun a =>
  q.fixed.faces.all fun b => !(feasible (sweepSystem q a b))

end ProofMesh.Algorithm
