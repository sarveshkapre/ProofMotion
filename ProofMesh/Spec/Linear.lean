import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

namespace ProofMesh.Linear

/-- Closed rational affine half-space with exact real semantics. -/
structure Row (n : Nat) where
  coef : Fin n → Rat
  bias : Rat

noncomputable def Row.value {n : Nat} (r : Row n) (x : Fin n → ℝ) : ℝ :=
  (r.bias : ℝ) + ∑ i, (r.coef i : ℝ) * x i

def Feasible {n : Nat} (rows : List (Row n)) : Prop :=
  ∃ x : Fin n → ℝ, ∀ r ∈ rows, 0 ≤ r.value x

end ProofMesh.Linear
