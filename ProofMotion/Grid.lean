import ProofMotion.Kernel
import Batteries.Data.Nat.Basic

/-! Rounding an event with squared time s onto a regular sampling grid.
Use the floor of twice the index. Ties are rounded upward. -/
namespace ProofMotion.Grid

def rootFloor (s : Rat) : Nat := Nat.sqrt (s.num.natAbs / s.den)

def before (s : Rat) (hz : Nat) : Nat := rootFloor (s*hz*hz)

def nearest (s : Rat) (hz : Nat) : Nat := (before s (2*hz)+1)/2

def atOrAfter (s : Rat) (hz : Nat) : Nat :=
  let i := before s hz
  if (i:Rat)*i = s*hz*hz then i else i+1

end ProofMotion.Grid
