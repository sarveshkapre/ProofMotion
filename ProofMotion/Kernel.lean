import ProofMotion.Core

/-!
A gravity slide is a straight constrained translation, released at rest.
The clock 's' is the square of elapsed time, measured in seconds².
At the stop a perfectly inelastic catch holds the slider. There is no
post-impact free flight. The system checks inter-slider collisions apart
from the catches. It never silently resolves an inter-slider collision.
-/
namespace ProofMotion
open V3

structure Guide where
  start : Q3
  stop : Q3
  radius : Rat
  deriving DecidableEq, Repr

namespace Guide

def delta (a : Guide) : Q3 := a.stop-a.start
def drive (a : Guide) (g : Q3) : Rat := g.dot a.delta
def valid (a : Guide) (g : Q3) : Bool :=
  decide (0 < a.delta.sq ∧ 0 < a.drive g ∧ 0 ≤ a.radius)

/-- Square of the first-arrival time. Positive on valid guides. -/
def event (a : Guide) (g : Q3) : Rat := 2*a.delta.sq / a.drive g

/-- Displacement per elapsed second squared, half the constrained acceleration. -/
def rate (a : Guide) (g : Q3) : Q3 := scale (1/a.event g) a.delta

def sample (a : Guide) (g : Q3) (s : Rat) : Q3 :=
  if a.event g ≤ s then a.stop else a.start.along (a.rate g) s

def remaining2 (a : Guide) (g : Q3) (s : Rat) : Rat := (a.sample g s).dist2 a.stop

/-- Closest approach for two tracks with ordered squared stop times.
Each piece is affine in s, so the whole infinite time range costs at most
two segment minima, including the portion after only one slider stopped. -/
def orderedClosest (a b : Guide) (g : Q3) : Rat :=
  let first := closest (a.start-b.start) (a.rate g-b.rate g) 0 (a.event g)
  let second := closest (a.stop-b.start) (-(b.rate g)) (a.event g) (b.event g)
  if (a.sample g first).dist2 (b.sample g first) ≤
      (a.sample g second).dist2 (b.sample g second) then first else second

def closestSqTime (a b : Guide) (g : Q3) : Rat :=
  if a.event g ≤ b.event g then a.orderedClosest b g else b.orderedClosest a g

def minDist2 (a b : Guide) (g : Q3) : Rat :=
  let s := a.closestSqTime b g
  (a.sample g s).dist2 (b.sample g s)

def clear (a b : Guide) (g : Q3) : Bool :=
  decide ((a.radius+b.radius)*(a.radius+b.radius) < a.minDist2 b g)

end Guide

structure System where
  field : Q3
  guides : List Guide
  deriving DecidableEq, Repr

namespace System

def valid (w : System) : Bool := !w.guides.isEmpty && w.guides.all (·.valid w.field)

def clearPairs (g : Q3) : List Guide → Bool
  | [] => true
  | a::bs => bs.all (fun b => a.clear b g) && clearPairs g bs

def safe (w : System) : Bool := w.valid && clearPairs w.field w.guides

def atSq (w : System) (s : Rat) : List Q3 := w.guides.map (·.sample w.field s)

def allAt (w : System) (s : Rat) : Bool :=
  w.guides.all fun a => decide (a.event w.field = s)

def lastEvent (w : System) : Rat :=
  w.guides.foldl (fun prev a => if prev < a.event w.field then a.event w.field else prev) 0
end System

/-- Exact frame time (a + b*i) times a fixed square root. The
renderer gets the square, so no time approximation affects the physics. -/
structure Clock where
  unitSq : Rat
  offset : Rat
  step : Rat
  deriving DecidableEq, Repr

def Clock.stamp (c : Clock) (i : Nat) : Rat :=
  let u := c.offset+c.step*(i:Rat)
  c.unitSq*u*u

def Clock.frames (c : Clock) (w : System) (count : Nat) : List (List Q3) :=
  (List.range count).map fun i => w.atSq (c.stamp i)

end ProofMotion
