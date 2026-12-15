import ProofMesh.Spec.Linear
namespace ProofMesh.Linear

def weighted {n : Nat} (s : Rat) (r : Row n) : Row n :=
  ⟨fun i => s*r.coef i,s*r.bias⟩
def plus {n : Nat} (a b : Row n) : Row n :=
  ⟨fun i => a.coef i + b.coef i,a.bias + b.bias⟩
def foldWeights {n : Nat} : List (Row n × Rat) → Row n
  | [] => ⟨fun _ => 0,0⟩
  | (r,s)::rest => plus (weighted s r) (foldWeights rest)

def combinationInvalidates {n : Nat} (rs : List (Row n)) (w : List Rat) : Bool :=
  let r := foldWeights (rs.zip w)
  decide ((∀ s ∈ w, 0 ≤ s) ∧ (∀ i, r.coef i = 0) ∧ r.bias < 0)

def assignmentWorks {n : Nat} (rs : List (Row n)) (x : Fin n → Rat) : Bool :=
  rs.all fun r => decide (0 ≤ r.bias + ∑ i, r.coef i * x i)

end ProofMesh.Linear
