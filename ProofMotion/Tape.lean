import ProofMesh.PLY
import ProofMotion.Clock

/-! Check finite binary32 observations against the exact real solution.
A packed row is the natural number whose little-endian bytes are a
sequence of xyz triples followed by one byte 0x01. The marker enforces
the exact number of coordinates, even for positive zero at the end. -/
namespace ProofMotion.Tape
open V3

def base : Nat := 4294967296
def den : Int := 2^149
def word (p : Nat) := p % base
def next (p : Nat) := p / base
def rest (p : Nat) := next (next (next p))

/-- Exact integer comparison. 1/N is an absolute error per component. -/
def checkScalar (N p : Nat) (x : Rat) : Bool :=
  match ProofMesh.PLY.scaledBinary32 (word p) with
  | none => false
  | some z =>
    let err : Int := (z * x.den - x.num * den) * N
    let limit : Int := den * x.den
    decide (-limit ≤ err ∧ err ≤ limit)

def checkVec (N p : Nat) (x : Q3) : Bool :=
  checkScalar N p x.x && checkScalar N (next p) x.y &&
    checkScalar N (next (next p)) x.z

def checkRow (N : Nat) : Nat → List Q3 → Bool
  | p, [] => decide (p = 1)
  | p, x::xs => checkVec N p x && checkRow N (rest p) xs

def check (N : Nat) (w : System) (c : Clock) : Nat → List Nat → Bool
  | _, [] => true
  | i, p::ps => checkRow N p (w.atSq (c.stamp i)) && check N w c (i+1) ps

def Accurate (N p : Nat) (x : ℝ) : Prop :=
  ∃ z : Int, ProofMesh.PLY.scaledBinary32 (word p) = some z ∧
    |(z:ℝ)/(den:ℝ)-x| ≤ 1/(N:ℝ)

def Point (N p : Nat) (x : R3) : Prop :=
  Accurate N p x.x ∧ Accurate N (next p) x.y ∧ Accurate N (next (next p)) x.z

def Row (N : Nat) : Nat → List R3 → Prop
  | p, [] => p = 1
  | p, x::xs => Point N p x ∧ Row N (rest p) xs

def Matches (N : Nat) (w : System) (c : Clock) : Nat → List Nat → Prop
  | _, [] => True
  | i, p::ps => Row N p (w.positions (c.time i)) ∧ Matches N w c (i+1) ps

theorem scalar_sound {N p : Nat} {x : Rat} (hn : 0 < N)
    (h : checkScalar N p x = true) : Accurate N p x := by
  unfold checkScalar at h
  split at h
  next => contradiction
  next z hz =>
    refine ⟨z,hz,?_⟩
    have hb : (0:ℝ) < den := by unfold den; positivity
    have hd : (0:ℝ) < x.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero x.den_nz)
    have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
    simp only [decide_eq_true_eq] at h
    have h' : -((den:ℝ)*x.den) ≤ ((z:ℝ)*x.den - x.num*(den:ℝ))*N ∧
        ((z:ℝ)*x.den - x.num*(den:ℝ))*N ≤ (den:ℝ)*x.den := by exact_mod_cast h
    rw [abs_le,Rat.cast_def]
    constructor
    · field_simp
      rw [div_le_div_iff₀ hp (mul_pos hb hd)]
      linarith
    · field_simp
      rw [div_le_div_iff₀ (mul_pos hb hd) hp]
      linarith

theorem vector_sound {N p : Nat} {x : Q3} (hn : 0 < N)
    (h : checkVec N p x = true) : Point N p x.real := by
  simp only [checkVec,Bool.and_eq_true] at h
  exact ⟨scalar_sound hn h.1.1,scalar_sound hn h.1.2,scalar_sound hn h.2⟩

theorem row_sound {N p : Nat} {xs : List Q3} (hn : 0 < N)
    (h : checkRow N p xs = true) : Row N p (xs.map real) := by
  induction xs generalizing p with
  | nil => simpa [Row,checkRow] using h
  | cons a xs ih =>
    rw [checkRow,Bool.and_eq_true] at h
    exact ⟨vector_sound hn h.1,ih h.2⟩

/-- The accepted machine words represent the mathematical positions
at each exact shot time, coordinate by coordinate, in the correct order. -/
theorem sound {N i : Nat} {w : System} {c : Clock} {frames : List Nat}
    (hn : 0 < N) (hc : 0 ≤ c.unitSq) (ok : check N w c i frames = true) :
    Matches N w c i frames := by
  induction frames generalizing i with
  | nil => trivial
  | cons p ps ih =>
    rw [check,Bool.and_eq_true] at ok
    rw [Matches,← Clock.sample_exact hc]
    exact ⟨row_sound hn ok.1,ih ok.2⟩

theorem matches_at {N i : Nat} {w : System} {c : Clock} {fs : List Nat}
    (ok : Matches N w c i fs) (j : Fin fs.length) :
    Row N (fs.get j) (w.positions (c.time (i+j.val))) := by
  induction fs generalizing i with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    cases j using Fin.cases with
    | zero => exact ok.1
    | succ k =>
      have a := ih ok.2 k
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using a

end ProofMotion.Tape
