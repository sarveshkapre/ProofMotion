import ProofMotion.Wire
import BrokenCircle.Setup
import ProofMotion.Grid

/-! Generate the reference data with ProofMotion. This producer is separate
from the mathematical proofs. It writes integer indices and rational strings. -/
open ProofMotion ProofMotion.Wire BrokenCircle
open Lean (Json toJson)
namespace Exhibit

def gravities : List Rat := [981/100,162/100,371/100]
def rates : List Nat := [2,4,8,12,24,30,60,120,240,1000]

def guideRow (i : Nat) : Json := Id.run do
  let edited := lane (((i:Rat)-900)/1000) (-14/25) (2/5)
  let world : ProofMotion.System := ⟨gravity,edited::unchanged⟩
  let synchronized := world.synchronize early
  let corrected := edited.retime gravity early
  let values := gravities.map fun g =>
    let f : Q3 := ⟨0,0,-g⟩
    let w := { world with field := f }
    let r := { synchronized with field := f }
    Json.arr #[q (original.event f),q (edited.event f),.bool (w.safe && r.safe &&
      r.allAt (original.event f) && (w.allAt (original.event f) == (i==100)))]
  return .arr #[q edited.start.x,q corrected.start.x,q corrected.start.z,.arr values.toArray]

def gridRow (s : Rat) (fps : Nat) : Json :=
  let left := Grid.before s fps
  let right := Grid.atOrAfter s fps
  let nearest := Grid.nearest s fps
  let k := min (Grid.before (3/4) fps) (max (Grid.atOrAfter (1/4) fps) nearest)
  let newTarget : Rat := 2*((k:Rat)/fps)*((k:Rat)/fps)-1
  .arr #[toJson left, toJson right, toJson nearest, toJson k, q newTarget]

def collisionRow (s : Rat) : Json :=
  .arr #[q s,many (gridRow s) rates]

def catalog : Json :=
  let a : State := ⟨⟨-1,1,0⟩,0⟩
  let b : State := ⟨0,0⟩
  obj [("engine",.str "ProofMotion 0.1.0"),
       ("start",enc control),("field",many q gravities),
       ("guides",many guideRow (List.range 201)),
       ("rates",many toJson rates),
       ("targets",many (fun (i : Nat) => collisionRow (((i:Rat)+50)/200)) (List.range 101)),
       ("graze",enclosure 1 (firstAccelerated a b ⟨4,0,0⟩ 0 (1/2) (1/2) 1 40))]

end Exhibit
def main : IO Unit := IO.println Exhibit.catalog.compress
