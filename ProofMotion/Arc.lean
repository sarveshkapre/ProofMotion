import ProofMotion.Core

/-! Quadratic Bézier sweeps. Handles relative acceleration, including
pairs of balls in different fields. No floating-point root finder. -/
namespace ProofMotion
open V3

structure Arc where
  a : Q3
  b : Q3
  c : Q3
  deriving Repr, DecidableEq

inductive Verdict
  | clear
  | contact (u : Rat)
  | unknown
  deriving Repr, DecidableEq

namespace Arc

def flight (s : State) (g : Q3) (dt : Rat) : Arc :=
  ⟨s.pos,s.pos.along s.vel (dt/2),(s.step g dt).pos⟩
def relative (p q : Arc) : Arc := ⟨p.a-q.a,p.b-q.b,p.c-q.c⟩
def half (p q : Q3) := scale (1/2) (p+q)
def mid (p : Arc) := half (half p.a p.b) (half p.b p.c)
def left (p : Arc) : Arc := ⟨p.a,half p.a p.b,p.mid⟩
def right (p : Arc) : Arc := ⟨p.mid,half p.b p.c,p.c⟩

def sample (p : Arc) (u : Rat) : Q3 :=
  scale ((1-u)*(1-u)) p.a + scale (2*u*(1-u)) p.b + scale (u*u) p.c

/-- Bernstein coefficients for |p(u)|² - d². Sufficient for strict
separation before subdivision. The middle coefficient is scaled by 3. -/
def separated (p : Arc) (d2 : Rat) : Bool :=
  decide (d2 < p.a.sq ∧ d2 < p.a.dot p.b ∧ 3*d2 < p.a.dot p.c+2*p.b.sq ∧
    d2 < p.b.dot p.c ∧ d2 < p.c.sq)

def merge : Verdict → Verdict → Verdict
  | .contact s,_ => .contact (s/2)
  | _,.contact s => .contact ((1+s)/2)
  | .clear,.clear => .clear
  | _,_ => .unknown

/-- Search in increasing dyadic depth. A contact is a concrete witness,
not necessarily the first instant. Unknown is never treated as clear. -/
def certify (p : Arc) (d2 : Rat) (depth : Nat) : Verdict :=
  if p.separated d2 then .clear
  else if p.a.sq ≤ d2 then .contact 0
  else if p.c.sq ≤ d2 then .contact 1
  else if p.mid.sq ≤ d2 then .contact (1/2)
  else match depth with
    | 0 => .unknown
    | n+1 => merge (p.left.certify d2 n) (p.right.certify d2 n)

/-- Equal fields admit a complete, constant-cost closest-point test. -/
def balls (a b : State) (g h : Q3) (ra rb dt : Rat) (depth : Nat) : Verdict :=
  let d2 := (ra+rb)*(ra+rb)
  if g = h then
    let t := driftClosest a b dt
    if d2 < (a.step g t).pos.dist2 (b.step h t).pos then .clear else .contact (t/dt)
  else ((flight a g dt).relative (flight b h dt)).certify d2 depth
end Arc
end ProofMotion
