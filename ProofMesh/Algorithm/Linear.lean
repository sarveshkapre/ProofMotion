import ProofMesh.Spec.Linear
namespace ProofMesh.Linear

def Row.tail {n : Nat} (r : Row (n+1)) : Row n :=
  ⟨fun i => r.coef i.succ, r.bias⟩

/-- Cancel the first coordinate of a lower and an upper supporting half-space. -/
def combine {n : Nat} (a b : Row (n+1)) : Row n :=
  ⟨fun i => -(b.coef 0)*a.coef i.succ + a.coef 0*b.coef i.succ,
   -(b.coef 0)*a.bias + a.coef 0*b.bias⟩

def eliminate {n : Nat} (rs : List (Row (n+1))) : List (Row n) :=
  ((rs.filter fun r => r.coef 0 == 0).map Row.tail) ++
  ((rs.filter fun r => 0 < r.coef 0).flatMap fun a =>
    (rs.filter fun r => r.coef 0 < 0).map fun b => combine a b)

def feasible : {n : Nat} → List (Row n) → Bool
  | 0, rs => rs.all fun r => 0 ≤ r.bias
  | _+1, rs => feasible (eliminate rs)

end ProofMesh.Linear
