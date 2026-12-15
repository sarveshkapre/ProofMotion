import ProofMotion.Tape

/-! A fast replay path. An untrusted producer can compile a shot into
integer coefficients once. Lean checks the compilation against the
specified scene and clock. The per-frame kernel work is then reduction
of integer polynomials, clamps and exact inequalities alone. -/
namespace ProofMotion.Tape
open V3

structure Tick where
  d : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving Repr, DecidableEq

def Tick.eval (k : Tick) (i : Nat) : Nat := k.a + i*(k.b+i*k.c)

def Tick.valid (k : Tick) (c : Clock) : Bool :=
  decide (0 < k.d ∧ 0 < c.unitSq ∧ 0 ≤ c.offset ∧ 0 ≤ c.step ∧
    (k.a:Rat) = k.d*c.unitSq*c.offset*c.offset ∧
    (k.b:Rat) = 2*k.d*c.unitSq*c.offset*c.step ∧
    (k.c:Rat) = k.d*c.unitSq*c.step*c.step)

theorem Tick.exact {k : Tick} {c : Clock} (ok : k.valid c = true) (i : Nat) :
    (k.eval i:ℝ) = k.d*(c.time i)^2 := by
  simp only [valid,decide_eq_true_eq] at ok
  obtain ⟨_,hu,_,_,ha,hb,hc⟩ := ok
  rw [← Clock.stamp_exact hu.le]
  have hq : (k.eval i:Rat) = k.d * c.stamp i := by
    simp only [eval,Nat.cast_add,Nat.cast_mul,ha,hb,hc,Clock.stamp]
    ring
  simpa only [Rat.cast_natCast,Rat.cast_mul] using congrArg (fun x : Rat => (x:ℝ)) hq

abbrev I3 := V3 Int

def unpack (p : I3) (d : Nat) : Q3 := ⟨p.x/(d:Rat),p.y/(d:Rat),p.z/(d:Rat)⟩
noncomputable def asReal (p : I3) (d : Nat) : R3 := ⟨p.x/(d:ℝ),p.y/(d:ℝ),p.z/(d:ℝ)⟩

@[simp] theorem unpack_real (p : I3) (d : Nat) :
    (unpack p d).real = asReal p d := by ext <;> simp [unpack,asReal]

structure Track where
  key : Nat
  d : Nat
  start : I3
  stop : I3
  deriving Repr, DecidableEq

def Track.valid (v : Track) (g : Q3) (d : Nat) (a : Guide) : Bool :=
  decide (0 < v.key ∧ 0 < v.d ∧ a.valid g = true ∧
    (v.key:Rat) = d*a.event g ∧ unpack v.start v.d = a.start ∧ unpack v.stop v.d = a.stop)

def Track.atKey (v : Track) (s : Nat) : I3 :=
  let r := min s v.key
  scale ((v.key:Int)-r) v.start + scale (r:Int) v.stop

def Track.divisor (v : Track) : Nat := v.key*v.d

theorem Track.exact {v : Track} {g : Q3} {k : Tick} {c : Clock} {a : Guide}
    (hk : k.valid c = true) (ok : v.valid g k.d a = true) (i : Nat) :
    asReal (v.atKey (k.eval i)) v.divisor = a.position g (c.time i) := by
  have hi := Tick.exact hk i
  simp only [Tick.valid,Track.valid,decide_eq_true_eq] at hk ok
  obtain ⟨hp,hd,ha,he,hs,ht⟩ := ok
  have hE : (v.key:ℝ) = k.d*(a.event g:ℝ) := by
    simpa using congrArg (fun x : Rat => (x:ℝ)) he
  have hK : (0:ℝ) < k.d := Nat.cast_pos.mpr hk.1
  have hV : (0:ℝ) < v.key := Nat.cast_pos.mpr hp
  have hD : (0:ℝ) < v.d := Nat.cast_pos.mpr hd
  have hT := Guide.event_pos_real ha
  have h₁ : a.start.real = asReal v.start v.d := by rw [← hs,unpack_real]
  have h₂ : a.stop.real = asReal v.stop v.d := by rw [← ht,unpack_real]
  rcases le_total (k.eval i) v.key with h|h
  · have ht' : c.time i ^ 2 ≤ (a.event g:ℝ) := by
      apply le_of_mul_le_mul_left _ hK
      rw [← hE,← hi]
      exact_mod_cast h
    rw [Guide.position,Guide.center_left ha ht',Track.atKey,Guide.rate,real_scale,Guide.delta,real_sub]
    simp only [min_eq_left h,divisor,along,h₁,h₂]
    ext <;> simp [asReal,hE,hi] <;> field_simp <;> ring
  · have ht' : (a.event g:ℝ) ≤ c.time i ^ 2 := by
      apply le_of_mul_le_mul_left _ hK
      rw [← hE,← hi]
      exact_mod_cast h
    rw [Guide.position,Guide.center_right ht',h₂,Track.atKey]
    simp only [min_eq_right h,divisor]
    ext <;> simp [asReal] <;> field_simp <;> ring

def validate (g : Q3) (d : Nat) : List Track → List Guide → Bool
  | [], [] => true
  | v::vs, a::as => v.valid g d a && validate g d vs as
  | _,_ => false

def checkInt (N p d : Nat) (x : Int) : Bool :=
  match ProofMesh.PLY.scaledBinary32 (word p) with
  | none => false
  | some z =>
    let err : Int := (z * d - x * den) * N
    let limit : Int := den * d
    decide (-limit ≤ err ∧ err ≤ limit)

def checkI3 (N p d : Nat) (x : I3) : Bool :=
  checkInt N p d x.x && checkInt N (next p) d x.y && checkInt N (next (next p)) d x.z

def packedRow (N s : Nat) : Nat → List Track → Bool
  | p, [] => decide (p = 1)
  | p, v::vs => checkI3 N p v.divisor (v.atKey s) && packedRow N s (rest p) vs

def replay (N : Nat) (k : Tick) (vs : List Track) : Nat → List Nat → Bool
  | _, [] => true
  | i, p::ps => packedRow N (k.eval i) p vs && replay N k vs (i+1) ps

theorem int_sound {N p d : Nat} {x : Int} (hn : 0 < N) (hd' : 0 < d)
    (h : checkInt N p d x = true) : Accurate N p ((x:ℝ)/d) := by
  unfold checkInt at h
  split at h
  next => contradiction
  next z hz =>
    refine ⟨z,hz,?_⟩
    have hb : (0:ℝ) < den := by unfold den; positivity
    have hd : (0:ℝ) < d := Nat.cast_pos.mpr hd'
    have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
    simp only [decide_eq_true_eq] at h
    have h' : -((den:ℝ)*d) ≤ ((z:ℝ)*d - x*(den:ℝ))*N ∧
        ((z:ℝ)*d - x*(den:ℝ))*N ≤ (den:ℝ)*d := by exact_mod_cast h
    rw [abs_le]
    constructor
    · field_simp
      rw [div_le_div_iff₀ hp (mul_pos hb hd)]
      linarith
    · field_simp
      rw [div_le_div_iff₀ (mul_pos hb hd) hp]
      linarith

theorem point_sound {N p d : Nat} {x : I3} (hn : 0 < N) (hd : 0 < d)
    (h : checkI3 N p d x = true) : Point N p (asReal x d) := by
  simp only [checkI3,Bool.and_eq_true] at h
  exact ⟨int_sound hn hd h.1.1,int_sound hn hd h.1.2,int_sound hn hd h.2⟩

theorem packedRow_sound {N p i : Nat} {vs : List Track} {as : List Guide} {g : Q3}
    {k : Tick} {c : Clock} (hn : 0 < N) (hk : k.valid c = true)
    (hv : validate g k.d vs as = true) (ok : packedRow N (k.eval i) p vs = true) :
    Row N p (as.map fun a => a.position g (c.time i)) := by
  induction vs generalizing as p with
  | nil =>
    cases as
    · simpa [packedRow,Row] using ok
    · contradiction
  | cons v vs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      rw [validate,Bool.and_eq_true] at hv
      rw [packedRow,Bool.and_eq_true] at ok
      rw [List.map_cons,Row,← Track.exact hk hv.1]
      have hd : 0 < v.divisor := by
        have hh := hv.1
        simp only [Track.valid,decide_eq_true_eq] at hh
        exact Nat.mul_pos hh.1 hh.2.1
      exact ⟨point_sound hn hd ok.1,ih hv.2 ok.2⟩

theorem replay_sound {N i : Nat} {w : System} {k : Tick} {c : Clock}
    {vs : List Track} {frames : List Nat} (hn : 0 < N) (hk : k.valid c = true)
    (hv : validate w.field k.d vs w.guides = true)
    (ok : replay N k vs i frames = true) : Matches N w c i frames := by
  induction frames generalizing i with
  | nil => trivial
  | cons p ps ih =>
    rw [replay,Bool.and_eq_true] at ok
    exact ⟨packedRow_sound hn hk hv ok.1,ih ok.2⟩

end ProofMotion.Tape
