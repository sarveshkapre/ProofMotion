import ProofMotion.CubicProof
import ProofMotion.Packed

/-!
A vertical free-flight channel terminated by either a split or an instantaneous
impact on a fixed plane. All lengths in world units. At a split the velocity is
continuous. At impact the law reverses it with a passive coefficient e.
-/
namespace MotionLab
open ProofMotion

structure Flight where
  law : AxisLaw
  dt : Rat
  impact : Bool
  deriving Repr, DecidableEq

namespace Flight

def arrive (s : Flight) := s.law.atTime s.dt
def incoming (s : Flight) := s.law.vel + s.dt*s.law.accel
def out (s : Flight) (e : Rat) := if s.impact then -e*s.incoming else s.incoming
def nextLaw (s : Flight) (e : Rat) : AxisLaw := ⟨s.arrive,s.out e,s.law.accel⟩

def ok (s : Flight) (floor e : Rat) : Bool :=
  decide (0 < s.dt ∧ s.law.accel < 0 ∧ 0 ≤ e ∧ e ≤ 1 ∧
    floor ≤ s.law.pos ∧ floor ≤ s.arrive ∧
    (s.impact = true ↔ s.arrive = floor) ∧ (s.impact = true → s.incoming < 0))

theorem exact_end (s : Flight) : (s.arrive:ℝ) = s.law.position s.dt := by
  simp [arrive,AxisLaw.atTime,AxisLaw.position,pow_two]

/-- Strict concavity rules out a missed impact anywhere in the open span. -/
theorem above {s : Flight} {floor e : Rat} (hs : s.ok floor e = true)
    (t : ℝ) (ht : 0 < t) (hx : t < s.dt) : (floor:ℝ) < s.law.position t := by
  simp only [ok,decide_eq_true_eq] at hs
  obtain ⟨hd,ha,_,_,h₀,h₁,_⟩ := hs
  have a := (Rat.cast_lt_zero (K:=ℝ)).mpr ha
  have b : (floor:ℝ) ≤ s.law.pos := Rat.cast_le.mpr h₀
  have c : (floor:ℝ) ≤ s.law.position s.dt := (Rat.cast_le.mpr h₁).trans_eq (exact_end s)
  have d : (0:ℝ) < s.dt := Rat.cast_pos.mpr hd
  have u := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr hx.le)
  have v := mul_nonneg (sub_nonneg.mpr c) ht.le
  have w := mul_pos (mul_pos (mul_pos (neg_pos.mpr a) ht) d) (sub_pos.mpr hx)
  apply lt_of_mul_lt_mul_left _ d.le
  unfold AxisLaw.position at v ⊢
  linarith

theorem impulse {s : Flight} {floor e : Rat} (hs : s.ok floor e = true)
    (h : s.impact = true) :
    s.arrive = floor ∧ s.incoming < 0 ∧ s.out e = -e*s.incoming ∧
    0 ≤ s.out e ∧ s.out e ^ 2 ≤ s.incoming ^ 2 := by
  simp only [ok,decide_eq_true_eq] at hs
  obtain ⟨_,_,h0,h1,_,_,he,hi⟩ := hs
  have hc := hi h
  rw [out,if_pos h]
  refine ⟨he.mp h,hc,rfl,mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h0) hc.le,?_⟩
  rw [mul_pow,neg_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

def chain (floor e : Rat) (s : AxisLaw) : List Flight → Rat → Bool
  | [],t => decide (t = 0)
  | a::tail,t => decide (a.law = s) && a.ok floor e && chain floor e (a.nextLaw e) tail (t-a.dt)

def Follows (floor e : Rat) (law : AxisLaw) : List Flight → Rat → Prop
  | [],t => t = 0
  | a::tail,t => a.law = law ∧ a.ok floor e = true ∧
      (∀ u : ℝ, 0 < u → u < a.dt → (floor:ℝ) < a.law.position u) ∧
      (a.impact = true → a.arrive = floor ∧ a.incoming < 0 ∧ a.out e = -e*a.incoming ∧
       0 ≤ a.out e ∧ a.out e ^ 2 ≤ a.incoming ^ 2) ∧ Follows floor e (a.nextLaw e) tail (t-a.dt)

theorem follows {floor e t : Rat} {law : AxisLaw} {xs : List Flight}
    (h : chain floor e law xs t = true) : Follows floor e law xs t := by
  induction xs generalizing t law with
  | nil => simpa [chain,Follows] using h
  | cons a b ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,above h.1.2,impulse h.1.2,ih h.2⟩
end Flight

/-- A bad subframe is witnessed, endpoints survive, the saved patched curve
is checked over its entire real clock, and the ideal fit is exact. -/
structure Edit where
  flight : Flight
  before : Cubic
  after : Cubic
  witness : Rat
  deriving Repr

namespace Edit
def check (s : Edit) (tol : Rat) : Bool :=
  decide (s.before.valid s.flight.dt = true ∧ s.after.valid s.flight.dt = true ∧
    s.before.a = s.after.a ∧ s.before.d = s.after.d ∧
    s.before.assess s.flight.law tol = .violated s.witness ∧
    s.after.assess s.flight.law tol = .certified)

def Correct (s : Edit) (tol : Rat) : Prop :=
    s.before.a = s.after.a ∧ s.before.d = s.after.d ∧
    s.before.Sound s.flight.law tol (.violated s.witness) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ s.flight.dt → ∃! u : ℝ,
      u ∈ Set.Icc 0 1 ∧ s.after.clock u = t ∧
      |s.after.value u - s.flight.law.position t| ≤ (tol:ℝ)) ∧
    ∀ u : ℝ, (s.flight.law.fit s.flight.dt).clock u = u*s.flight.dt ∧
    (s.flight.law.fit s.flight.dt).value u = s.flight.law.position (u*s.flight.dt)

theorem sound {s : Edit} {tol : Rat} (h : s.check tol = true) : s.Correct tol := by
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨_,hv,l,r,w,ok⟩ := h
  have hp := Cubic.sound s.before s.flight.law tol
  rw [w] at hp
  have k := hv
  simp only [Cubic.valid,decide_eq_true_eq] at k
  exact ⟨l,r,hp,fun _ a b => Cubic.at_every_time hv ok a b,
    (AxisLaw.fit_exact _ k.1).2⟩
end Edit

/-! Check observed, rounded binary32 heights against the physical flight.
A proposed integer quadratic in sample index is validated coefficient by
coefficient. This removes all division from the inner reduction loop. -/
namespace Captured
open ProofMotion.Tape

structure Scale where
  d : Nat
  a : Int
  b : Int
  c : Int
  deriving Repr

def Scale.fit (k : Scale) (s : AxisLaw) (hz : Nat) : Bool :=
  decide (0 < k.d ∧ 0 < hz ∧ (k.a:Rat)/k.d = s.pos ∧
    (k.b:Rat)/k.d = s.vel/hz ∧ (k.c:Rat)/k.d = s.accel/(2*hz*hz))

def Scale.num (k : Scale) (i : Nat) : Int := k.a+i*(k.b+i*k.c)

theorem Scale.eval {k : Scale} {s : AxisLaw} {hz : Nat} (h : k.fit s hz = true) (i : Nat) :
    (k.num i:ℝ)/k.d = s.position ((i:ℝ)/hz) := by
  simp only [fit,decide_eq_true_eq] at h
  obtain ⟨hd,hh,a,b,c⟩ := h
  have a' : (k.a:ℝ)/k.d = s.pos := by exact_mod_cast a
  have b' : (k.b:ℝ)/k.d = (s.vel:ℝ)/hz := by exact_mod_cast b
  have c' : (k.c:ℝ)/k.d = (s.accel:ℝ)/(2*hz*hz) := by exact_mod_cast c
  simp only [num,Int.cast_add,Int.cast_mul,Int.cast_natCast,AxisLaw.position]
  rw [add_div, mul_div_assoc,add_div,mul_div_assoc,a',b',c']
  field_simp
  ring

def scan (N : Nat) (k : Scale) : Nat → List Nat → Bool
  | _,[] => true
  | i,p::ps => checkInt N p k.d (k.num i) && scan N k (i+1) ps

def All (N : Nat) (s : AxisLaw) (hz : Nat) : Nat → List Nat → Prop
  | _,[] => True
  | i,p::ps => Accurate N p (s.position ((i:ℝ)/hz)) ∧ All N s hz (i+1) ps

theorem sound {N i hz : Nat} {k : Scale} {s : AxisLaw} {ps : List Nat}
    (hn : 0 < N) (hk : k.fit s hz = true) (h : scan N k i ps = true) :
    All N s hz i ps := by
  have hd := hk
  simp only [Scale.fit,decide_eq_true_eq] at hd
  induction ps generalizing i with
  | nil => trivial
  | cons p ps ih =>
    rw [scan,Bool.and_eq_true] at h
    have a := int_sound hn hd.1 h.1
    rw [Scale.eval hk i] at a
    exact ⟨a,ih h.2⟩

theorem append {N i hz : Nat} {s : AxisLaw} {ps qs : List Nat}
    (h : All N s hz i ps) (t : All N s hz (i+ps.length) qs) :
    All N s hz i (ps++qs) := by
  induction ps generalizing i with
  | nil => simpa using t
  | cons p ps ih =>
    rw [All] at h
    exact ⟨h.1,ih h.2 (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using t)⟩

/-- The same clock is used across every flight. Include the final sample
only on the last flight. Earlier impacts are the first word of the next row. -/
def Whole (N hz : Nat) : List Flight → List (List Nat) → Prop
  | [],[] => True
  | a::tail, p::ps =>
    ((p.length:Rat) = a.dt*hz + if tail.isEmpty then 1 else 0) ∧
    All N a.law hz 0 p ∧ Whole N hz tail ps
  | _,_ => False

end Captured
end MotionLab
