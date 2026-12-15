import ProofMotion.Arc
import ProofMotion.Dynamics

/-! Rigorous separation over a closed real interval. A checked positive
answer covers every real time. Contact always carries a rational parameter
and an inequality. Unresolved intervals stay unresolved. -/
namespace ProofMotion.Arc
open V3
noncomputable section

def eval (p : Arc) (u : ℝ) : R3 :=
  scale ((1-u)^2) p.a.real + scale (2*u*(1-u)) p.b.real + scale (u^2) p.c.real

theorem sample_exact (p : Arc) (u : Rat) : (p.sample u).real = p.eval u := by
  simp [sample,eval,pow_two]

theorem flight_exact (s : State) (g : Q3) (dt : Rat) (t : ℝ) :
    (flight s g dt).eval t = (s.flow g).path (t*dt) := by
  ext <;> simp [flight,State.step,eval,State.flow,Flow.path,along] <;> ring

theorem relative_exact (p q : Arc) (u : ℝ) :
    (p.relative q).eval u = p.eval u - q.eval u := by
  ext <;> simp [relative,eval] <;> ring

theorem subdivide_left (p : Arc) (u : ℝ) : p.left.eval u = p.eval (u/2) := by
  ext <;> simp [left,eval,mid,half] <;> ring

theorem subdivide_right (p : Arc) (u : ℝ) : p.right.eval u = p.eval ((1+u)/2) := by
  ext <;> simp [right,eval,mid,half] <;> ring

theorem middle (p : Arc) : p.mid.real = p.eval (1/2) := by
  ext <;> simp [eval,mid,half] <;> ring

@[simp] theorem at_zero (p : Arc) : p.eval 0 = p.a.real := by ext <;> simp [eval]
@[simp] theorem at_one (p : Arc) : p.eval 1 = p.c.real := by ext <;> simp [eval]

private theorem sum3 (a b c : R3) (s t u : ℝ) :
    (scale s a + scale t b + scale u c).sq =
      s^2*a.sq+t^2*b.sq+u^2*c.sq+2*s*t*a.dot b+2*s*u*a.dot c+2*t*u*b.dot c := by
  have add_dot (p q r : R3) : (p+q).dot r = p.dot r+q.dot r := by
    rw [dot_symm,dot_add,dot_symm r p,dot_symm r q]
  simp only [sq_add,sq_scale,add_dot,dot_scale,scale_dot]
  ring

theorem bernstein (p : Arc) (d u : ℝ) :
    (p.eval u).sq-d =
    (1-u)^4*(p.a.real.sq-d) +
    4*u*(1-u)^3*(p.a.real.dot p.b.real-d) +
    2*u^2*(1-u)^2*(p.a.real.dot p.c.real+2*p.b.real.sq-3*d) +
    4*u^3*(1-u)*(p.b.real.dot p.c.real-d) +
    u^4*(p.c.real.sq-d) := by
  rw [eval,sum3]
  ring

theorem separated_sound {p : Arc} {d : Rat} (h : p.separated d = true) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (d:ℝ) < (p.eval t).sq := by
  have h' : (d:ℝ) < p.a.real.sq ∧ (d:ℝ) < p.a.real.dot p.b.real ∧
      3*(d:ℝ) < p.a.real.dot p.c.real+2*p.b.real.sq ∧
      (d:ℝ) < p.b.real.dot p.c.real ∧ (d:ℝ) < p.c.real.sq := by
    simp only [separated,decide_eq_true_eq] at h
    rw [← real_sq,← real_dot,← real_dot,← real_sq,← real_dot,← real_sq]
    exact_mod_cast h
  obtain ⟨a,b,c,e,f⟩ := h'
  intro t ht hu
  rcases lt_or_eq_of_le hu with hl|rfl
  · have A := sub_pos.mpr a
    have B := sub_pos.mpr b
    have C := sub_pos.mpr c
    have E := sub_pos.mpr e
    have F := sub_pos.mpr f
    have hs := sub_pos.mpr hl
    rw [← sub_pos,bernstein]
    positivity
  · simpa using f

def Sound (p : Arc) (d : Rat) : Verdict → Prop
  | .clear => ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (d:ℝ) < (p.eval t).sq
  | .contact s => 0 ≤ s ∧ s ≤ 1 ∧ (p.eval s).sq ≤ (d:ℝ)
  | .unknown => True

private theorem both {p : Arc} {d : Rat} (a : p.left.Sound d .clear)
    (b : p.right.Sound d .clear) : p.Sound d .clear := by
  intro t ht hu
  rcases le_total t (1/2) with h|h
  · have k := a (2*t) (by linarith) (by linarith)
    rwa [subdivide_left,show 2*t/2 = t by ring] at k
  · have k := b (2*t-1) (by linarith) (by linarith)
    rwa [subdivide_right,show (1+(2*t-1))/2 = t by ring] at k

private theorem lc {p : Arc} {d s : Rat} (a : p.left.Sound d (.contact s)) :
    p.Sound d (.contact (s/2)) := by
  obtain ⟨h,k,v⟩ := a
  refine ⟨by linarith,by linarith,?_⟩
  rw [Rat.cast_div,Rat.cast_ofNat]
  rwa [subdivide_left] at v

private theorem rc {p : Arc} {d s : Rat} (b : p.right.Sound d (.contact s)) :
    p.Sound d (.contact ((1+s)/2)) := by
  obtain ⟨h,k,v⟩ := b
  refine ⟨by linarith,by linarith,?_⟩
  rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one]
  rwa [subdivide_right] at v

theorem merge_sound {p : Arc} {d : Rat} {x y : Verdict}
    (a : p.left.Sound d x) (b : p.right.Sound d y) : p.Sound d (merge x y) := by
  cases x <;> cases y <;> simp only [merge] <;>
    first | exact both a b | exact lc a | exact rc b | exact True.intro

theorem certify_sound (p : Arc) (d : Rat) (n : Nat) : p.Sound d (p.certify d n) := by
  induction n generalizing p with
  | zero | succ _ =>
    rw [certify]
    split
    next h => exact separated_sound h
    split
    next h =>
      exact ⟨le_rfl,zero_le_one,by simpa using (Rat.cast_le (K:=ℝ)).mpr h⟩
    split
    next h =>
      exact ⟨zero_le_one,le_rfl,by simpa using (Rat.cast_le (K:=ℝ)).mpr h⟩
    split
    next h =>
      refine ⟨by norm_num,by norm_num,?_⟩
      simpa only [real_sq,middle,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
        (Rat.cast_le (K:=ℝ)).mpr h
    first | exact True.intro | apply merge_sound <;> solve_by_elim

/-- A fractional witness refers to physical time t = u*dt. -/
def BallsSound (a b : State) (g h : Q3) (ra rb dt : Rat) : Verdict → Prop
  | .clear => ∀ t : ℝ, 0 ≤ t → t ≤ dt →
    ((ra:ℝ)+rb)^2 < ((a.flow g).path t).dist2 ((b.flow h).path t)
  | .contact u => 0 ≤ u ∧ u ≤ 1 ∧
    ((a.flow g).path (u*dt)).dist2 ((b.flow h).path (u*dt)) ≤ ((ra:ℝ)+rb)^2
  | .unknown => True

theorem balls_sound (a b : State) (g h : Q3) (ra rb dt : Rat) (hd : 0 < dt) (n : Nat) :
    BallsSound a b g h ra rb dt (balls a b g h ra rb dt n) := by
  have hr : (0:ℝ) < dt := Rat.cast_pos.mpr hd
  have he : (((ra+rb)*(ra+rb) : Rat):ℝ) = ((ra:ℝ)+rb)^2 := by simp [pow_two]
  rw [balls]
  dsimp only
  split
  next eq =>
    subst h
    obtain ⟨hl,hu,k⟩ := State.drift_minimum a b g hd.le
    split
    next ok =>
      intro t ht hb
      have hh := (Rat.cast_lt (K:=ℝ)).mpr ok
      rw [he,real_dist2] at hh
      exact hh.trans_le (k t ht hb)
    next hn =>
      refine ⟨div_nonneg hl hd.le,(div_le_one hd).mpr hu,?_⟩
      have hh := (Rat.cast_le (K:=ℝ)).mpr (le_of_not_gt hn)
      rw [he,real_dist2,(State.step_exact ..).1,(State.step_exact ..).1] at hh
      simpa only [Rat.cast_mul,div_mul_cancel₀ _ hd.ne',Rat.cast_div,div_mul_cancel₀ _ hr.ne'] using
        (show ((a.flow g).path (driftClosest a b dt)).dist2 ((b.flow g).path (driftClosest a b dt)) ≤
          ((ra:ℝ)+rb)^2 from hh)
  next _ =>
    have v := certify_sound ((flight a g dt).relative (flight b h dt)) ((ra+rb)*(ra+rb)) n
    cases hh : certify ((flight a g dt).relative (flight b h dt)) ((ra+rb)*(ra+rb)) n with
    | clear =>
      rw [hh] at v
      intro t ht hb
      have ht' := v (t/dt) (div_nonneg ht hr.le) ((div_le_one hr).mpr hb)
      rwa [he,relative_exact,flight_exact,flight_exact,div_mul_cancel₀ _ hr.ne'] at ht'
    | contact u =>
      rw [hh] at v
      obtain ⟨hl,hu,w⟩ := v
      rw [relative_exact,flight_exact,flight_exact,he] at w
      exact ⟨hl,hu,w⟩
    | unknown => trivial
end
end ProofMotion.Arc
