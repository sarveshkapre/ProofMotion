import ProofMesh.Algorithm.Sweep
import ProofMesh.Algorithm.LinearEvidence

namespace ProofMesh.Algorithm
open Spec Linear

/-- Consume exactly one evidence item per input. Reject incomplete and extra rows. -/
def checkEvidence {α β : Type} (check : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => check a b && checkEvidence check as bs
  | _, _ => false

def sweepEvidenceClear (q : Sweep) (evidence : List (List (List Rat))) : Bool :=
  checkEvidence (fun a row => checkEvidence
    (fun b weights => combinationInvalidates (sweepSystem q a b) weights)
    q.fixed.faces row) q.moving.faces evidence

end ProofMesh.Algorithm
