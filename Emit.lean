import ProofMotion.Wire
import BrokenCircle.Cut

open ProofMotion.Wire BrokenCircle
open Lean (Json toJson)

def encodeClip (s : Clip) : Json :=
  obj [("take",.str s.take.label),("count",toJson s.count),
    ("clock",.arr #[q s.clock.unitSq,q s.clock.offset,q s.clock.step])]

def main : IO Unit := IO.println <| (obj
  [("control",enc control),("changed",enc changed),("restored",enc restored),
   ("early",q early),("late",q late),("fps",toJson fps),("count",toJson frameCount),
   ("gauge_control",enc Take.control.indicators),("gauge_changed",enc Take.changed.indicators),
   ("gauge_restored",enc Take.restored.indicators),("clips",many encodeClip cut)]).compress
