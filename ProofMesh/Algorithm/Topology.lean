import ProofMesh.Spec.Inspection
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Pairing

namespace ProofMesh.Algorithm
abbrev EdgeKey := Nat × Nat
abbrev Incidence := Nat × EdgeKey

def edgeNumber (e : EdgeKey) := Nat.pair e.1 e.2
def incidentNumber (i : Incidence) := Nat.pair i.1 (edgeNumber i.2)

/-- Sorting permits one multiset comparison for every face incidence in a mesh. -/
def sameBag {α : Type} [DecidableEq α] (code : α → Nat) (a b : List α) : Bool :=
  let le := fun x y => decide (code x ≤ code y)
  decide (a.mergeSort le = b.mergeSort le)

def faceIncidences (f : Face) : List Incidence :=
  [(f.a,edge f.b f.c),(f.b,edge f.c f.a),(f.c,edge f.a f.b)]

def fanIncidences (vs : List Nat) (fan : Nat → List EdgeKey) : List Incidence :=
  vs.flatMap fun v => (fan v).map fun e => (v,e)

def doubleEdges (edges : List EdgeKey) := edges.flatMap fun e => [e,e]

def increasing : List Nat → Bool
  | a :: b :: rest => decide (a < b) && increasing (b :: rest)
  | _ => true

def topologyFast (m : Mesh) (cycles : Array (List Nat)) (keys : List EdgeKey) : Bool :=
  let vs := List.range m.vertices.size
  let order := fun v => cycles[v]?.getD []
  let fan := fun v => cycleEdges (order v)
  decide (m.faces ≠ [] ∧ (∀ f ∈ m.faces, f.ids.Nodup)) &&
    increasing (keys.map edgeNumber) &&
    sameBag edgeNumber (m.faces.flatMap Face.edges) (doubleEdges keys) &&
    sameBag incidentNumber (m.faces.flatMap faceIncidences) (fanIncidences vs fan) &&
    decide (∀ v ∈ vs, Spec.CycleWitness (fan v) (order v))

end ProofMesh.Algorithm
