import BrokenCircle.Setup

/-! Source of truth for every edit and playback speed. 30 fps. A field
of half strength turns a vertical guide into a radius readout. These two
indicators are geometry for overlays, not additional physical beads. -/
namespace BrokenCircle
open ProofMotion

inductive Take | control | changed | restored deriving DecidableEq, Repr

def Take.world : Take → ProofMotion.System
  | .control => BrokenCircle.control
  | .changed => BrokenCircle.changed
  | .restored => BrokenCircle.restored

def Take.label : Take → String
  | .control => "control"
  | .changed => "changed"
  | .restored => "restored"

def gauge (y r : Rat) : Guide := ⟨⟨0,y,r⟩,⟨0,y,0⟩,0⟩
def Take.indicators (v : Take) : ProofMotion.System :=
  ⟨⟨0,0,-(981/200)⟩,[gauge 0 1,gauge 1 (if v = .changed then 353/320 else 1)]⟩

structure Clip where
  take : Take
  clock : Clock
  count : Nat
  deriving Repr, DecidableEq

def hold : Clock := ⟨1,0,0⟩
def slow (n : Nat) (o : Rat := 0) : Clock := ⟨early,o,1/(n:Rat)⟩
def freeze : Clock := ⟨early,1,0⟩
def realtime : Clock := ⟨1,0,1/30⟩

def cut : List Clip := [
  ⟨.control,hold,240⟩,           --  0, the ensemble
  ⟨.control,slow 150,240⟩,       --  8, five together at 13
  ⟨.control,hold,90⟩,            -- 16, reset
  ⟨.changed,hold,270⟩,           -- 19, the 5 cm edit
  ⟨.changed,slow 900,900⟩,       -- 28, uninterrupted release
  ⟨.changed,freeze,120⟩,         -- 58, stop time at four arrivals
  ⟨.changed,slow 900 1,180⟩,     -- 62, resume from the identical instant
  ⟨.changed,hold,60⟩,            -- 68, reset
  ⟨.changed,realtime,120⟩,       -- 70, actual speed
  ⟨.changed,hold,180⟩,           -- 74, start at the new angle
  ⟨.restored,hold,120⟩,          -- 80, move down the same line
  ⟨.restored,slow 180,240⟩,      -- 84, a new tie at 90
  ⟨.restored,hold,120⟩]          -- 92, end title

def fps : Nat := 30
def frameCount := (cut.map Clip.count).sum
end BrokenCircle
