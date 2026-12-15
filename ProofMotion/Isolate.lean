import ProofMotion.Arc

/-! Sound first-contact enclosures for accelerated motion. A rational GCD
suggests a factor of the distance quartic that can change sign at a graze.
The algorithm uses the suggestion only after multiplying it back exactly.
No correctness theorem for a Euclidean algorithm is a premise of the test.
This executable file does not depend on a computer algebra system. -/

namespace ProofMotion

/-- Coefficients in increasing order. A normalized zero is the empty list. -/
abbrev Coeffs := List Rat

namespace Coeffs

def eval : Coeffs → Rat → Rat
  | [], _ => 0
  | a::p, x => a + x*eval p x

def tidy : Coeffs → Coeffs
  | [] => []
  | a::p =>
    let q := tidy p
    if a = 0 ∧ q = [] then [] else a::q

def plus : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

def times (p : Coeffs) (s : Rat) := p.map (fun a => s*a)

def mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::p, q => plus (times q a) (0::mul p q)

/-- These three routines propose a factorization. They have bounded fuel. -/
private def divide (q : Coeffs) (n : Nat) (p : Coeffs) : Coeffs × Coeffs :=
  match n with
  | 0 => ([],p)
  | k+1 =>
    if q.isEmpty || p.length < q.length then ([],p)
    else
      let s := (p.getLast?.getD 0) / (q.getLast?.getD 0)
      let z := List.replicate (p.length-q.length) (0:Rat)
      let r := tidy (plus p (z ++ times q (-s)))
      let (u,v) := divide q k r
      (plus (z++[s]) u,v)

private def gcd : Nat → Coeffs → Coeffs → Coeffs
  | 0, _, _ => [1]
  | n+1, p, q =>
    if q.isEmpty then p else gcd n q (divide q p.length p).2

def suggest (p : Coeffs) : Coeffs × Coeffs :=
  let a := tidy p
  let d := a.tail.enum.map fun (i,c) => ((i+1:Nat):Rat)*c
  let g := gcd (a.length+1) a (tidy d)
  ((divide g a.length a).1,g)

/-- Checked candidate. A failed proposal can only lose precision. -/
def checkedFactor (p : Coeffs) (proposal : Coeffs × Coeffs) : Coeffs :=
  if tidy (mul proposal.1 proposal.2) = tidy p then proposal.1 else p

end Coeffs

open V3
def Arc.gapPoly (p : Arc) (d : Rat) : Coeffs :=
  let v := scale 2 (p.b-p.a)
  let w := (p.c-p.b)-(p.b-p.a)
  [p.a.sq-d, 2*p.a.dot v, v.sq+2*p.a.dot w, 2*v.dot w, w.sq]

structure Probe where
  factor : Coeffs
  lo : Rat
  hi : Rat
  deriving Repr

def Probe.left (q : Probe) : Probe := ⟨q.factor,q.lo,(q.lo+q.hi)/2⟩
def Probe.right (q : Probe) : Probe := ⟨q.factor,(q.lo+q.hi)/2,q.hi⟩
def Probe.straddles (q : Probe) : Bool :=
  decide (Coeffs.eval q.factor q.lo * Coeffs.eval q.factor q.hi ≤ 0)

def Arc.probe (p : Arc) (d : Rat) : Probe :=
  let f := p.gapPoly d
  ⟨Coeffs.checkedFactor f (Coeffs.suggest f),0,1⟩

/-- A bracket contains the first contact. Neither endpoint has to be a
contact on its own. Unresolved intervals carry no geometric claim. -/
inductive Enclosure
  | clear
  | bracket (lo hi : Rat)
  | unresolved
  deriving Repr, DecidableEq

def Enclosure.twice (b : Rat) : Enclosure → Enclosure
  | .clear => .clear
  | .bracket l h => .bracket ((b+l)/2) ((b+h)/2)
  | .unresolved => .unresolved

def Arc.search (p : Arc) (d : Rat) (q : Probe) (bits : Nat) : Enclosure :=
  if p.separated d then .clear
  else if p.a.sq ≤ d then .bracket 0 0
  else match bits with
  | 0 =>
    if p.c.sq ≤ d ∨ q.straddles = true then .bracket 0 1 else .unresolved
  | n+1 =>
    match p.left.search d q.left n with
    | .clear => (p.right.search d q.right n).twice 1
    | x => x.twice 0

def Arc.isolate (p : Arc) (d : Rat) (bits : Nat) : Enclosure :=
  p.search d (p.probe d) bits

def firstAccelerated (a b : State) (g h : Q3) (ra rb dt : Rat) (bits : Nat) :=
  ((Arc.flight a g dt).relative (Arc.flight b h dt)).isolate ((ra+rb)*(ra+rb)) bits
end ProofMotion
