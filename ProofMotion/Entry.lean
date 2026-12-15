import ProofMotion.Kernel

/-! An exact time of first contact. Keeping the inner square root symbolic
avoids rounding it, including for the squared-time clock of a guide. -/
namespace ProofMotion
open V3

/-- The real number offset - sqrt(radicand). -/
structure Surd where
  offset : Rat
  radicand : Rat
  deriving Repr, DecidableEq

def firstIn (p v : Q3) (d2 lo hi : Rat) : Option Surd :=
  if (p.along v lo).sq ≤ d2 then some ⟨lo,0⟩
  else if d2 < (p.along v (closest p v lo hi)).sq then none
  else
    let u := -(p.dot v)/v.sq
    some ⟨u,(d2-(p.along v u).sq)/v.sq⟩

def firstBall (a b : State) (ra rb dt : Rat) :=
  firstIn (a.pos-b.pos) (a.vel-b.vel) ((ra+rb)*(ra+rb)) 0 dt

def Guide.orderedFirst (a b : Guide) (g : Q3) : Option Surd :=
  let d := (a.radius+b.radius)*(a.radius+b.radius)
  let first := firstIn (a.start-b.start) (a.rate g-b.rate g) d 0 (a.event g)
  first.orElse fun _ => firstIn (a.stop-b.start) (-(b.rate g)) d (a.event g) (b.event g)

/-- Exact first touching key s. Physical seconds are sqrt(s). -/
def Guide.firstSq (a b : Guide) (g : Q3) :=
  if a.event g ≤ b.event g then a.orderedFirst b g else b.orderedFirst a g

/-- Optional rational contact impulse. Checks the distance and incoming
speed at a proposed instant under a common field before responding. -/
def bounce (a b : State) (g : Q3) (ra rb ma mb e t : Rat) : Option Impact :=
  let u := a.step g t
  let v := b.step g t
  let c : Impact := ⟨u.vel,v.vel,ma,mb,u.pos-v.pos,e⟩
  if 0 ≤ t ∧ 0 ≤ ra ∧ 0 ≤ rb ∧ u.pos.dist2 v.pos = (ra+rb)*(ra+rb) ∧ c.admissible = true
    then some c else none
end ProofMotion
