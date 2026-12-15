import ProofMotion.Guides
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! Continuous dynamics and exact evaluation. Newton's equation is stated
on each Cartesian component. The catch is a separate terminal event,
not a claim that velocity is differentiable across an impact. -/
namespace ProofMotion
open V3

inductive Axis | x | y | z deriving DecidableEq, Repr

def V3.coord {α : Type} (p : V3 α) : Axis → α
  | .x => p.x | .y => p.y | .z => p.z

theorem V3.coord_ext {α : Type} {p q : V3 α} (h : ∀ k, p.coord k = q.coord k) :
    p = q := V3.ext (h .x) (h .y) (h .z)

namespace State
theorem compose (b : State) (g : Q3) (s t : Rat) :
    (b.step g s).step g t = b.step g (s+t) := by
  simp only [step,State.mk.injEq]
  constructor <;> ext <;> simp [along] <;> ring

theorem mechanical_energy (b : State) (g : Q3) (s : Rat) :
    (b.step g s).energy g = b.energy g := by
  simp only [step,energy,sq_along]
  simp only [along,dot_add,dot_scale,dot_symm g b.vel,V3.sq]; ring
end State

noncomputable section

structure Flow where
  p : R3
  v : R3
  a : R3

namespace Flow

def path (f : Flow) (t : ℝ) := (f.p.along f.v t).along f.a (t*t/2)
def speed (f : Flow) (t : ℝ) := f.v.along f.a t

def Evolves (f : Flow) (r v : ℝ → R3) : Prop :=
  r 0 = f.p ∧ v 0 = f.v ∧ ∀ (t : ℝ) (k : Axis),
    HasDerivAt (fun u => (r u).coord k) ((v t).coord k) t ∧
    HasDerivAt (fun u => (v u).coord k) (f.a.coord k) t

theorem path_coord (f : Flow) (t : ℝ) (k : Axis) :
    (f.path t).coord k = f.p.coord k + t*f.v.coord k + t*t/2*f.a.coord k := by
  cases k <;> rfl

theorem speed_coord (f : Flow) (t : ℝ) (k : Axis) :
    (f.speed t).coord k = f.v.coord k + t*f.a.coord k := by
  cases k <;> rfl

theorem solves (f : Flow) : f.Evolves f.path f.speed := by
  refine ⟨?_,?_,?_⟩
  · ext <;> simp [path,along]
  · ext <;> simp [speed,along]
  intro t k
  simp only [path_coord,speed_coord]
  have h := hasDerivAt_id' t
  constructor
  · convert ((h.mul_const (f.v.coord k)).const_add (f.p.coord k)).add
      (((h.mul h).div_const 2).mul_const (f.a.coord k)) using 1
    ring
  · simpa using ((h.mul_const (f.a.coord k)).const_add (f.v.coord k))

private theorem same {u v a : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (a t) t)
    (hv : ∀ t, HasDerivAt v (a t) t) (zero : u 0 = v 0) (t : ℝ) : u t = v t := by
  have h (s : ℝ) : HasDerivAt (fun x => u x - v x) 0 s := by
    simpa using (hu s).sub (hv s)
  have k := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t 0
  simpa [zero,sub_eq_zero] using k

/-- Uniqueness for the freely continued constant-acceleration motion. -/
theorem unique {f : Flow} {r v : ℝ → R3} (h : f.Evolves r v) :
    r = f.path ∧ v = f.speed := by
  have hv : v = f.speed := by
    funext t
    apply coord_ext
    intro k
    apply same (a := fun _ => f.a.coord k)
      (u := fun u => (v u).coord k) (v := fun u => (f.speed u).coord k)
      (fun s => (h.2.2 s k).2) (fun s => (f.solves.2.2 s k).2)
    rw [h.2.1,f.solves.2.1]
  refine ⟨?_,hv⟩
  subst v
  funext t
  apply coord_ext
  intro k
  apply same (a := fun s => (f.speed s).coord k)
    (u := fun u => (r u).coord k) (v := fun u => (f.path u).coord k)
    (fun s => (h.2.2 s k).1) (fun s => (f.solves.2.2 s k).1)
  rw [h.1,f.solves.1]

theorem energy (f : Flow) (t : ℝ) :
    (f.speed t).sq/2 - f.a.dot (f.path t) = f.v.sq/2 - f.a.dot f.p := by
  simp only [path,speed,sq_along]
  simp only [along,dot_add,dot_scale,dot_symm f.a f.v,V3.sq]; ring

end Flow

namespace State

def flow (b : State) (g : Q3) : Flow := ⟨b.pos.real,b.vel.real,g.real⟩

theorem step_exact (b : State) (g : Q3) (t : Rat) :
    (b.step g t).pos.real = (b.flow g).path t ∧
    (b.step g t).vel.real = (b.flow g).speed t := by
  simp [step,flow,Flow.path,Flow.speed]

theorem relative (a b : State) (g : Q3) (t : ℝ) :
    (a.flow g).path t - (b.flow g).path t =
    (a.pos-b.pos).real.along (a.vel-b.vel).real t := by
  ext <;> simp [flow,Flow.path,along] <;> ring

theorem drift_minimum (a b : State) (g : Q3) {duration : Rat} (hd : 0 ≤ duration) :
    let u := driftClosest a b duration
    0 ≤ u ∧ u ≤ duration ∧ ∀ t : ℝ, 0 ≤ t → t ≤ duration →
      (a.step g u).pos.real.dist2 (b.step g u).pos.real ≤
      ((a.flow g).path t).dist2 ((b.flow g).path t) := by
  have hm := closest_correct (a.pos-b.pos) (a.vel-b.vel) hd
  refine ⟨(Rat.cast_nonneg (K:=ℝ)).mp (by simpa using hm.1),Rat.cast_le.mp hm.2.1,?_⟩
  intro t h0 ht
  rw [(step_exact ..).1,(step_exact ..).1,dist2,dist2,relative,relative]
  exact hm.2.2 t (by simpa) ht

end State

namespace Guide
variable {a : Guide} {g : Q3}

def free (a : Guide) (g : Q3) : Flow :=
  ⟨a.start.real,0,scale 2 (a.rate g).real⟩

theorem projected_accel (ha : a.valid g = true) :
    (a.free g).a = (project g a.delta).real := by
  obtain ⟨hs,hg,_⟩ := valid_iff.mp ha
  simp only [free,project,rate,real_scale,scale_scale,event,drive]
  have he : 2 * (1 / ((2*a.delta.sq / g.dot a.delta:Rat):ℝ)) =
      ((g.dot a.delta / a.delta.sq:Rat):ℝ) := by
    norm_cast
    change 0 < g.dot a.delta at hg
    field_simp
    ring
  rw [Rat.cast_div (p:=1),Rat.cast_one,he]

theorem normal_reaction (ha : a.valid g = true) :
    (g.real - (a.free g).a).dot a.delta.real = 0 := by
  rw [projected_accel ha,← real_sub,← real_dot]
  simp [project_orthogonal _ _ (valid_iff.mp ha).1]

theorem in_flight (ha : a.valid g = true) {t : ℝ} (ht : t^2 ≤ a.event g) :
    a.position g t = (a.free g).path t := by
  rw [position,center_left ha ht]
  ext <;> simp [free,Flow.path,along] <;> ring

theorem energy_balance (ha : a.valid g = true) {t : ℝ} (ht : t^2 ≤ a.event g) :
    ((a.free g).speed t).sq / 2 = g.real.dot (a.position g t - a.start.real) := by
  have h := normal_reaction ha
  rw [dot_symm,dot_sub,dot_symm,dot_symm _ (a.free g).a] at h
  have he := (a.free g).energy t
  rw [in_flight ha ht]
  have hv : (a.free g).v = 0 := rfl
  have hp : (a.free g).p = a.start.real := rfl
  rw [hv,hp] at he
  have hd : (a.free g).path t - a.start.real =
      scale (t^2 / (a.event g:ℝ)) a.delta.real := by
    ext <;> simp [Flow.path,free,rate,along] <;> ring
  rw [hd,dot_scale]
  rw [sub_eq_zero.mp h,← dot_scale,← hd,dot_sub]
  have hzero : (0:R3).sq = 0 := by simp [V3.sq,dot]
  rw [hzero] at he
  linarith
end Guide
end
end ProofMotion
