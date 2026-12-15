import MotionLab.Flight
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
A clock-aware, executable certificate of speed and acceleration for an arbitrary
cubic time-position channel. A tiny position error alone need not imply either
derivative is close. Differentiate both polynomials and clear the strictly
positive clock rate before bounding their residuals.
-/
namespace MotionLab.Kinematics
open ProofMotion
abbrev Coeff := List Rat

def plus : Coeff → Coeff → Coeff
  | [],q => q
  | x::xs,[] => x::xs
  | x::xs,y::ys => (x+y)::plus xs ys

def scale (s : Rat) : Coeff → Coeff
  | [] => []
  | x::xs => s*x :: scale s xs

def times : Coeff → Coeff → Coeff
  | [],_ => []
  | x::xs,q => plus (scale x q) (0::times xs q)

def minus (p q : Coeff) := plus p (scale (-1) q)

def diff : Coeff → Coeff
  | [] => []
  | _::xs => plus xs (0::diff xs)

def radius : Coeff → Rat
  | [] => 0
  | x::xs => Cubic.magnitude x + radius xs

noncomputable def eval : Coeff → ℝ → ℝ
  | [],_ => 0
  | x::xs,u => (x:ℝ)+u*eval xs u

@[simp] theorem add_val (p q : Coeff) (u : ℝ) :
    eval (plus p q) u = eval p u + eval q u := by
  induction p generalizing q with
  | nil => simp [eval,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [eval,plus]
    | cons b q => simp only [plus,eval,ih,Rat.cast_add]; ring

@[simp] theorem scale_val (a : Rat) (p : Coeff) (u : ℝ) :
    eval (scale a p) u = (a:ℝ) * eval p u := by
  induction p with
  | nil => simp [scale,eval]
  | cons x p ih => simp only [scale,eval,ih,Rat.cast_mul]; ring

@[simp] theorem times_val (p q : Coeff) (u : ℝ) :
    eval (times p q) u = eval p u * eval q u := by
  induction p with
  | nil => simp [eval,times]
  | cons a p ih =>
    rw [times,add_val,scale_val,eval,ih,eval,Rat.cast_zero]
    ring

@[simp] theorem sub_val (p q : Coeff) (u : ℝ) :
    eval (minus p q) u = eval p u - eval q u := by
  rw [minus,add_val,scale_val,Rat.cast_neg,Rat.cast_one];ring

@[simp] theorem singleton (a : Rat) (u : ℝ) : eval [a] u = (a:ℝ) := by simp [eval]

theorem derivative (p : Coeff) (u : ℝ) : HasDerivAt (eval p) (eval (diff p) u) u := by
  induction p with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 u
    exact hasDerivAt_const _ _
  | cons x xs ih =>
    have m := ((hasDerivAt_id' u).mul ih).const_add (x:ℝ)
    rw [diff,add_val,eval,Rat.cast_zero,zero_add]
    simpa only [one_mul] using m

theorem estimate (p : Coeff) {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1) :
    |eval p u| ≤ (radius p:ℝ) := by
  induction p with
  | nil => simp [eval,radius]
  | cons x xs ih =>
    rw [eval,radius,Rat.cast_add,Cubic.magnitude_exact]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg a]
    exact (mul_le_of_le_one_left (abs_nonneg _) b).trans ih

def power (a b c d : Rat) : Coeff :=
  [a,3*(b-a),3*(c-2*b+a),d-3*c+3*b-a]

def clock (p : Cubic) := power p.a.time p.b.time p.c.time p.d.time
def height (p : Cubic) := power p.a.pos p.b.pos p.c.pos p.d.pos

theorem representation (a b c d : Rat) (t : ℝ) :
    eval (power a b c d) t = Cubic.blendR a b c d t := by
  simp only [power,eval,Cubic.blendR,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
  ring

theorem clock_eq (p : Cubic) : eval (clock p) = p.clock := by
  funext u
  exact representation .. 
theorem height_eq (p : Cubic) : eval (height p) = p.value := by
  funext u
  exact representation ..

def rate (p : Cubic) := diff (clock p)
def rise (p : Cubic) := diff (height p)
noncomputable def velocity (p : Cubic) (u : ℝ) := eval (rise p) u / eval (rate p) u
noncomputable def acceleration (p : Cubic) (u : ℝ) :=
  (eval (diff (rise p)) u * eval (rate p) u - eval (rise p) u * eval (diff (rate p)) u) /
   (eval (rate p) u)^3

def vResidual (p : Cubic) (s : AxisLaw) : Coeff :=
  minus (rise p) (times (rate p) (plus [s.vel] (scale s.accel (clock p))))
def aResidual (p : Cubic) (s : AxisLaw) : Coeff :=
  let r := rate p
  minus (minus (times (diff (rise p)) r) (times (rise p) (diff r)))
        (scale s.accel (times r (times r r)))

def lower (p : Cubic) (duration : Rat) := duration - radius (minus (rate p) [duration])
def valid (p : Cubic) (s : AxisLaw) (duration ev ea : Rat) : Bool :=
  let d := lower p duration
  decide (0 < d ∧ 0 ≤ ev ∧ 0 ≤ ea ∧ radius (vResidual p s) ≤ ev*d ∧
      radius (aResidual p s) ≤ ea*d^3)

def Accurate (p : Cubic) (s : AxisLaw) (ev ea : Rat) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    let speed := eval (rate p) u
    0 < speed ∧ HasDerivAt p.clock speed u ∧
    HasDerivAt p.value (velocity p u * speed) u ∧
    HasDerivAt (velocity p) (acceleration p u * speed) u ∧
    |velocity p u - ((s.vel:ℝ)+s.accel*p.clock u)| ≤ (ev:ℝ) ∧
    |acceleration p u - s.accel| ≤ (ea:ℝ)

theorem derivatives {p : Cubic} {u : ℝ} (hr : 0 < eval (rate p) u) :
    HasDerivAt p.clock (eval (rate p) u) u ∧
    HasDerivAt p.value (velocity p u * eval (rate p) u) u ∧
    HasDerivAt (velocity p) (acceleration p u * eval (rate p) u) u := by
  have t := derivative (clock p) u
  have z := derivative (height p) u
  rw [clock_eq] at t
  rw [height_eq] at z
  refine ⟨t,?_,?_⟩
  · rw [velocity,div_mul_cancel₀ _ hr.ne']
    exact z
  · have h := (derivative (rise p) u).div (derivative (rate p) u) hr.ne'
    have eq : acceleration p u * eval (rate p) u =
        (eval (diff (rise p)) u * eval (rate p) u - eval (rise p) u * eval (diff (rate p)) u) /
          (eval (rate p) u)^2 := by
      unfold acceleration
      field_simp
      ring
    rw [eq]
    exact h

theorem error_ratio {a b x y e : ℝ} (h : 0 < x) (lo : x ≤ y) (hn : 0 ≤ e)
    (r : |a-y*b| ≤ e*x) : |a/y-b| ≤ e := by
  have hy := h.trans_le lo
  rw [show a/y-b = (a-y*b)/y by field_simp,abs_div,abs_of_pos hy]
  exact (div_le_iff₀ hy).mpr (r.trans (mul_le_mul_of_nonneg_left lo hn))

theorem sound {p : Cubic} {s : AxisLaw} {duration ev ea : Rat}
    (ok : valid p s duration ev ea = true) : Accurate p s ev ea := by
  simp only [valid,decide_eq_true_eq] at ok
  obtain ⟨positive,vn,an,vb,ab⟩ := ok
  intro u hu hv
  let d := lower p duration
  have hd : 0 < (d:ℝ) := Rat.cast_pos.mpr positive
  have m := (abs_le.mp (estimate (minus (rate p) [duration]) hu hv)).1
  rw [sub_val,singleton] at m
  have lo : (d:ℝ) ≤ eval (rate p) u := by
    simp only [d,lower,Rat.cast_sub]
    linarith
  have hr := hd.trans_le lo
  obtain ⟨r,z,v⟩ := derivatives hr
  refine ⟨hr,r,z,v,?_,?_⟩
  · apply error_ratio hd lo (Rat.cast_nonneg.mpr vn)
    have h := (estimate (vResidual p s) hu hv).trans (Rat.cast_le.mpr vb)
    rw [vResidual,sub_val,times_val,add_val,singleton,scale_val,clock_eq,Rat.cast_mul] at h
    exact h
  · apply error_ratio (pow_pos hd 3) (pow_le_pow_left₀ hd.le lo 3) (Rat.cast_nonneg.mpr an)
    have h := (estimate (aResidual p s) hu hv).trans (Rat.cast_le.mpr ab)
    simp only [aResidual,sub_val,times_val,scale_val,Rat.cast_mul,Rat.cast_pow] at h
    rw [show eval (rate p) u ^ 3 * (s.accel:ℝ) =
      (s.accel:ℝ) * (eval (rate p) u * (eval (rate p) u * eval (rate p) u)) by ring]
    exact h

/-- A flat approach to the plate is an exact, testable defect. -/
theorem flat_end {p : Cubic} (flat : p.c.pos = p.d.pos) (progress : p.c.time < p.d.time) :
    0 < eval (rate p) 1 ∧ HasDerivAt p.value 0 1 ∧ velocity p 1 = 0 := by
  have last (a b c d : Rat) :
      eval (diff (power a b c d)) 1 = 3*((d:ℝ)-c) := by
    simp only [power,diff,add_val,eval,Rat.cast_mul,Rat.cast_sub,Rat.cast_zero,
      Rat.cast_add,Rat.cast_ofNat]
    ring
  have t : 0 < eval (rate p) 1 := by
    rw [rate,clock,last]
    exact mul_pos (by norm_num) (sub_pos.mpr (Rat.cast_lt.mpr progress))
  have a : velocity p 1 = 0 := by rw [velocity,rise,height,last,flat,sub_self,mul_zero,zero_div]
  have b := (derivatives t).2.1
  rw [a,zero_mul] at b
  exact ⟨t,b,a⟩

def Motion (q : Edit) (ev ea : Rat) : Prop :=
  (0 < eval (rate q.before) 1 ∧ HasDerivAt q.before.value 0 1 ∧ velocity q.before 1 = 0) ∧
  Accurate q.after q.flight.law ev ea

def check (q : Edit) (ev ea : Rat) : Bool :=
  decide (q.before.c.pos = q.before.d.pos ∧ q.before.c.time < q.before.d.time) &&
  valid q.after q.flight.law q.flight.dt ev ea

theorem checked {qs : List Edit} {ev ea : Rat} (h : qs.all (fun q => check q ev ea) = true) :
    ∀ q ∈ qs, Motion q ev ea := by
  simp only [List.all_eq_true,check,Bool.and_eq_true,decide_eq_true_eq] at h
  intro q hq
  obtain ⟨⟨z,t⟩,b⟩ := h q hq
  exact ⟨flat_end z t,sound b⟩

end MotionLab.Kinematics
