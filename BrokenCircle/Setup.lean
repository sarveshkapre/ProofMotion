import ProofMotion.Design

/-! All lengths in metres, times in seconds. The y coordinate labels
the five distinct parallel planes. No timing offsets are assigned. -/
namespace BrokenCircle
open ProofMotion

def gravity : Q3 := ⟨0,0,-(981/100)⟩

def lane (x y h : Rat) : Guide := ⟨⟨x,y,h⟩, ⟨0,y,0⟩, 61/1000⟩
def original := lane (-4/5) (-14/25) (2/5)
def displaced := lane (-17/20) (-14/25) (2/5)
def unchanged := [lane (-24/25) (-7/25) (32/25), lane 0 0 2,
                  lane (4/5) (7/25) (8/5), lane (24/25) (14/25) (18/25)]
def control : ProofMotion.System := ⟨gravity, original::unchanged⟩
def changed : ProofMotion.System := ⟨gravity, displaced::unchanged⟩
def early := control.lastEvent
def late := changed.lastEvent
def fixed := displaced.retime gravity early
def restored : ProofMotion.System := ⟨gravity, fixed::unchanged⟩
end BrokenCircle
